//! Transferable edits: a stage edit captured as a value diff and replayed on a
//! stage.
//!
//! A [`Diff`] is an ordered list of [`Edit`] operations (a spec created with
//! its fields, a field set or erased, a spec removed, children relisted or
//! reordered) plus the namespace mapping of the edit target the edit was
//! authored through. Everything in it is plain value data, so a diff can
//! cross a process or machine boundary and be rebuilt on the other side.
//!
//! A diff is produced by observing a [`Stage`]'s commits:
//! [`ReplayStage`](super::ReplayStage) records the forward diff of each
//! committed edit — its new authored values — for replay or cross-stage
//! mirroring, and [`UndoStage`](super::UndoStage) records the inverse — the
//! old values, for undo. The derivation of a forward or inverse diff from a
//! committed edit lives here ([`forward_edits`], [`inverse_diff`]).
//!
//! [`Stage::apply_diff`] is the consume half. [`ApplyMode`] names the two
//! replication flavors:
//!
//! - [`ExactLayer`](ApplyMode::ExactLayer) writes the recorded spec records
//!   as they are, at their layer-namespace paths, onto an explicitly named
//!   layer of the consuming stage — the same-asset mirror. A redo replays a
//!   recorded diff back onto the layer it came from this way, and an undo
//!   restores its records the same way, each children field rebased onto the
//!   list the layer holds by then.
//! - [`CurrentEditTarget`](ApplyMode::CurrentEditTarget) retargets the
//!   edit semantically: each operation path is lifted to composed stage
//!   namespace through the diff's own mapping, then mapped into the consuming
//!   stage's current edit target, so one diff can replay into a variant or
//!   across a reference arc. Embedded path values and time-sample keys are
//!   translated through the same mappings.
//!
//! # Example
//!
//! ```
//! use openusd::usd::{ApplyMode, ReplayStage, Stage};
//!
//! # fn main() -> openusd::Result<()> {
//! // Producer: record every committed edit as a transferable diff.
//! let producer = ReplayStage::from(Stage::builder().in_memory("producer.usda")?);
//! producer.define_typed_prim("/World", "Xform")?;
//!
//! // Consumer: replay each recorded diff through its own edit target.
//! let mirror = Stage::builder().in_memory("mirror.usda")?;
//! for diff in producer.diff() {
//!     mirror.apply_diff(&diff, ApplyMode::CurrentEditTarget)?;
//! }
//! assert_eq!(mirror.prim("/World")?.type_name()?.as_deref(), Some("Xform"));
//! # Ok(())
//! # }
//! ```
use std::borrow::Cow;
use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::Hash;

use crate::{Result, pcp, sdf, tf, vt};

use super::sink::PendingChange;
use super::stage::{EditTarget, Stage, StageAuthoringError};

/// A transferable diff of one stage edit, produced by a diff recorder
/// ([`ReplayStage`](super::ReplayStage), [`UndoStage`](super::UndoStage)) and
/// replayed by [`Stage::apply_diff`].
///
/// `edits` is the operation list describing the edit — paths, field names, and
/// field values inline — and `mapping` ties the operation paths back to
/// composed stage namespace. Everything is plain value data with nothing
/// process-local.
#[derive(Debug, Clone, PartialEq)]
pub struct Diff {
    /// The layer the edit landed on, which [`ApplyMode::SourceLayer`]
    /// replays the diff onto.
    pub layer: sdf::LayerKey,
    /// The operations describing the edit, an owner's before those of the
    /// specs it lists. Every spec record the edit created, removed or
    /// replaced appears, the ancestors and variant chains it materialized
    /// among them; a retargeting replay leaves the variant sets to the
    /// destination, which materializes its own as the operations apply.
    pub edits: Vec<Edit>,
    /// Namespace mapping (edited layer source to composed stage target) of the
    /// edit target the diff was extracted through, or `None` when the edit used
    /// an identity target and the diff's paths are already composed stage
    /// paths. [`Stage::apply_diff`] lifts the diff's layer-namespace paths to
    /// stage namespace through it before re-mapping them into the consuming
    /// stage's own edit target. Plain value data like the other fields — path
    /// pairs, the root-identity flag, and a time offset.
    pub mapping: Option<pcp::MapFunction>,
}

/// One operation of a [`Diff`], in the edited layer's namespace.
///
/// A diff is captured once and replayed by one of three executors, each
/// reading the operations its own way: an exact mirror
/// ([`ApplyMode::ExactLayer`], [`ApplyMode::SourceLayer`]) writes the records
/// as they are; an undo ([`UndoStage`](super::UndoStage)) does the same,
/// with each children field rebased onto the list the layer holds now
/// ([`Relist`](Edit::Relist)); a retargeting replay
/// ([`ApplyMode::CurrentEditTarget`]) authors the opinions through the typed
/// constructors and leaves the destination's structure to them.
#[derive(Debug, Clone, PartialEq)]
pub enum Edit {
    /// The edit created the spec at `path`, of any kind; `fields` is its
    /// complete record, children fields included. An exact replay creates
    /// the record as it is; a retargeting replay authors its opinions.
    Create {
        /// The created spec's path.
        path: sdf::Path,
        /// The kind of spec to create.
        spec_type: sdf::SpecType,
        /// Every field of the new spec, with its value.
        fields: Vec<FieldValue>,
        /// Where the spec goes among its siblings in its owner's children
        /// field, which a retargeting replay registers it in.
        place: Option<Place>,
        /// The kind of the spec the edit replaced at `path`, `None` for a
        /// spec created where none was. A retargeting replay replaces a
        /// destination spec of that kind; it refuses one of another kind
        /// it cannot author over.
        replaces: Option<sdf::SpecType>,
        /// How the edit weighed its removal of the spec it replaced, where
        /// it erased that spec before the create ([`sdf::Patch::Created`]).
        /// An exact replay erases the spec it replaces with this weight; a
        /// retargeting replay ignores it.
        removal: Option<sdf::Removal>,
    },
    /// The edit authored one field of a pre-existing spec, a children field
    /// among them. An exact replay writes it as it is, onto a spec the
    /// layer must hold; a retargeting replay writes an opinion and leaves a
    /// children field to the specs it lists.
    SetField {
        /// The owning spec's path.
        path: sdf::Path,
        /// The kind of spec the field belongs to, letting a retargeting replay
        /// materialize the spec when the destination does not hold it.
        /// Materializing an attribute requires its `typeName`, which a single
        /// field edit does not carry, so an attribute `SetField` replays only
        /// onto a destination that holds the spec (or whose field is the
        /// `typeName` itself); otherwise the replay fails.
        spec_type: sdf::SpecType,
        /// The field's name.
        field: tf::Token,
        /// The authored value.
        value: vt::Value,
    },
    /// The edit erased one field while its spec survives (e.g. clearing an
    /// attribute's connections); a replay applies it with
    /// [`sdf::AbstractData::erase_field`].
    EraseField {
        /// The owning spec's path.
        path: sdf::Path,
        /// The erased field's name.
        field: tf::Token,
    },
    /// The edit removed the spec record at `path`. An exact replay erases
    /// that one record with the edit's weight, `removal`: a removal of a
    /// subtree lists each spec it removed. A retargeting replay removes the
    /// destination's spec of `spec_type` and leaves one of another kind; a
    /// prim's removal that lands on a variant, and a variant's own removal,
    /// erase only the opinions `fields` names.
    RemoveSpec {
        /// The removed spec's path.
        path: sdf::Path,
        /// The kind of the removed spec.
        spec_type: sdf::SpecType,
        /// The names of the opinions a removed prim or variant held, its
        /// children fields aside, read from its record before the edit.
        /// Empty for a spec of another kind.
        fields: Vec<tf::Token>,
        /// How the edit weighed the removal, with the subtree it took away
        /// ([`sdf::Patch::Tombstone`]). An undo's inverse records
        /// [`Alone`](sdf::Removal::Alone) and weighs the removal as it
        /// applies.
        removal: sdf::Removal,
    },
    /// The edit changed the children field `field` of a spec it kept, as
    /// `change` records it. An exact replay applies the change to the list
    /// the layer holds now ([`ListChange::apply`]): onto the list the edit
    /// began from it writes the list the edit left, and an entry another
    /// editor added since stays. A retargeting replay applies a path list's
    /// change the same way to the destination's list, and the order of a
    /// list of names the edit moved to the entries the destination lists.
    Relist {
        /// The owning spec's path.
        path: sdf::Path,
        /// The children field.
        field: tf::Token,
        /// What the edit removed from the list and added to it.
        change: ListChange,
    },
    /// A write to a spec that leaves no value to replay: a field the edit
    /// put back, which C++ `SdfChangeList` reports changed with its old and
    /// new values equal, or a children list a write reordered. A
    /// `primChildren` or `propertyChildren` field stands for a write that
    /// permuted the list or changed its order field, whether or not the edit
    /// kept the change. A replay records the write on the spec it lands on
    /// ([`sdf::AbstractData::restore_field`]) and leaves the field's value
    /// as it is. It lands on a spec of the recorded kind, a prim's or a
    /// variant's on either of the two, and a replay leaves it where the layer
    /// holds no such spec.
    RestoreField {
        /// The owning spec's path.
        path: sdf::Path,
        /// The kind of the spec.
        spec_type: sdf::SpecType,
        /// The field's name.
        field: tf::Token,
    },
}

impl Edit {
    /// The place a [`Create`](Edit::Create) gives its spec among its siblings.
    pub fn place(&self) -> Option<&Place> {
        match self {
            Edit::Create { place, .. } => place.as_ref(),
            _ => None,
        }
    }

    /// The spec path this edit applies to.
    pub fn path(&self) -> &sdf::Path {
        match self {
            Edit::Create { path, .. }
            | Edit::SetField { path, .. }
            | Edit::EraseField { path, .. }
            | Edit::RemoveSpec { path, .. }
            | Edit::Relist { path, .. }
            | Edit::RestoreField { path, .. } => path,
        }
    }

    /// The kind of spec this edit creates, writes or removes, where it
    /// records one.
    pub fn spec_type(&self) -> Option<sdf::SpecType> {
        match self {
            Edit::Create { spec_type, .. }
            | Edit::SetField { spec_type, .. }
            | Edit::RemoveSpec { spec_type, .. }
            | Edit::RestoreField { spec_type, .. } => Some(*spec_type),
            Edit::EraseField { .. } | Edit::Relist { .. } => None,
        }
    }
}

/// An edit's change to a children list, as an [`Edit::Relist`] carries it:
/// the entries it removed and added, each placed by its neighbours, and the
/// whole list it left when it moved entries it kept. Applied to the list it
/// began from ([`apply`](Self::apply)), it gives the list the edit left.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListChange {
    /// Each entry the edit removed, with which of its occurrences in the
    /// list before the edit it was, the first being 0.
    pub removed: Vec<(sdf::ChildEntry, usize)>,
    /// Each entry the edit added, in order, with the entry before it in the
    /// list the edit left and which of that entry's occurrences it is, or
    /// `None` for the first entry.
    pub added: Vec<(sdf::ChildEntry, Option<(sdf::ChildEntry, usize)>)>,
    /// The list the edit left, when the entries it kept come in another
    /// order there.
    pub order: Option<Vec<sdf::ChildEntry>>,
    /// Whether the edit left the field authored, an empty list included.
    pub authored: bool,
}

impl ListChange {
    /// The change from the list `from` to the list `to`, `None` for an
    /// absent field and a value of another kind read as an empty list. The
    /// lists' shared ends are compared in place, so a change near one end of
    /// a long list costs one pass over it.
    pub fn between(from: Option<&vt::Value>, to: Option<&vt::Value>) -> ListChange {
        let authored = to.is_some();
        let (removed, added, order) = match (from, to) {
            (from, Some(vt::Value::PathVec(to))) => {
                let from = match from {
                    Some(vt::Value::PathVec(from)) => from.as_slice(),
                    _ => &[],
                };
                list_delta(from, to, sdf::ChildEntry::Path)
            }
            (Some(vt::Value::PathVec(from)), _) => list_delta(from, &[], sdf::ChildEntry::Path),
            (from, to) => {
                /// The names a list value holds, none for another value.
                fn names(list: Option<&vt::Value>) -> &[tf::Token] {
                    match list {
                        Some(vt::Value::TokenVec(names)) => names.as_slice(),
                        _ => &[],
                    }
                }
                list_delta(names(from), names(to), sdf::ChildEntry::Name)
            }
        };
        ListChange {
            removed,
            added,
            order,
            authored,
        }
    }

    /// The list `held` with this change applied to it: each removed entry's
    /// occurrence dropped (its first, when `held` holds fewer), each added
    /// entry put back after its neighbour's occurrence (after the last
    /// entry, when `held` holds no such neighbour), and, for a change that
    /// moved entries, the entries [`order`](Self::order) lists put in its
    /// order in the places they fill. An entry another editor added stays.
    /// Applied to the list the change began from, it gives the list the edit
    /// left; `None` for an empty result of a change that left the field
    /// absent. A value of another kind than a list reads as an empty list.
    pub fn apply(&self, field: &str, held: Option<&vt::Value>) -> Option<vt::Value> {
        let mut list: Vec<sdf::ChildEntry> = match held {
            Some(vt::Value::TokenVec(names)) => names.iter().cloned().map(sdf::ChildEntry::Name).collect(),
            Some(vt::Value::PathVec(targets)) => targets.iter().cloned().map(sdf::ChildEntry::Path).collect(),
            _ => Vec::new(),
        };
        let mut removed: Vec<&(sdf::ChildEntry, usize)> = self.removed.iter().collect();
        // The later occurrences of one entry go first, so the earlier keep
        // their indices.
        removed.sort_by_key(|(_, k)| Reverse(*k));
        for (entry, k) in removed {
            if let Some(at) = occurrence(&list, entry, *k).or_else(|| occurrence(&list, entry, 0)) {
                list.remove(at);
            }
        }
        for (entry, after) in &self.added {
            let at = match after {
                None => 0,
                Some((before, k)) => occurrence(&list, before, *k)
                    .or_else(|| list.iter().rposition(|held| held == before))
                    .map_or(list.len(), |at| at + 1),
            };
            list.insert(at, entry.clone());
        }
        if let Some(order) = &self.order {
            reorder_by(&mut list, order);
        }
        if list.is_empty() && !self.authored {
            return None;
        }
        sdf::ChildrenKey::from_name(field).map(|key| key.list(list))
    }

    /// This change with each target path its entries name mapped by `map`.
    fn map_paths(&self, map: &impl Fn(&sdf::Path) -> sdf::Path) -> ListChange {
        let entry = |entry: &sdf::ChildEntry| match entry {
            sdf::ChildEntry::Path(path) => sdf::ChildEntry::Path(map(path)),
            name @ sdf::ChildEntry::Name(_) => name.clone(),
        };
        ListChange {
            removed: self.removed.iter().map(|(e, k)| (entry(e), *k)).collect(),
            added: self
                .added
                .iter()
                .map(|(e, after)| (entry(e), after.as_ref().map(|(b, k)| (entry(b), *k))))
                .collect(),
            order: self.order.as_ref().map(|order| order.iter().map(entry).collect()),
            authored: self.authored,
        }
    }

    /// Each target path the change's entries name.
    fn paths(&self) -> impl Iterator<Item = &sdf::Path> {
        let removed = self.removed.iter().map(|(e, _)| e);
        let added = self
            .added
            .iter()
            .flat_map(|(e, after)| std::iter::once(e).chain(after.as_ref().map(|(b, _)| b)));
        let order = self.order.iter().flatten();
        removed.chain(added).chain(order).filter_map(|entry| match entry {
            sdf::ChildEntry::Path(path) => Some(path),
            sdf::ChildEntry::Name(_) => None,
        })
    }
}

/// The parts of a [`ListChange`] from `from` to `to`, entries wrapped by
/// `wrap`: the removed and added occurrences, and the list `to` when the
/// entries both keep come in another order.
#[allow(clippy::type_complexity)] // The three parts of a `ListChange`.
fn list_delta<T: Eq + Hash + Clone>(
    from: &[T],
    to: &[T],
    wrap: impl Fn(T) -> sdf::ChildEntry,
) -> (
    Vec<(sdf::ChildEntry, usize)>,
    Vec<(sdf::ChildEntry, Option<(sdf::ChildEntry, usize)>)>,
    Option<Vec<sdf::ChildEntry>>,
) {
    let prefix = from.iter().zip(to).take_while(|(a, b)| a == b).count();
    let suffix = from[prefix..]
        .iter()
        .rev()
        .zip(to[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let (from_mid, to_mid) = (&from[prefix..from.len() - suffix], &to[prefix..to.len() - suffix]);
    /// How many times `list` holds each entry.
    fn counts<T: Eq + Hash>(list: &[T]) -> HashMap<&T, usize> {
        let mut counts: HashMap<&T, usize> = HashMap::new();
        for entry in list {
            *counts.entry(entry).or_default() += 1;
        }
        counts
    }
    let (from_counts, to_counts) = (counts(from_mid), counts(to_mid));
    let index_in = |list: &[T], at: usize| list[..at].iter().filter(|held| **held == list[at]).count();
    // The occurrences of an entry past those `to` keeps were removed, and
    // those past the ones `from` held were added.
    let mut seen: HashMap<&T, usize> = HashMap::new();
    let mut removed = Vec::new();
    for (at, entry) in from_mid.iter().enumerate() {
        let k = seen.entry(entry).or_default();
        if *k >= to_counts.get(entry).copied().unwrap_or(0) {
            removed.push((wrap(entry.clone()), index_in(from, prefix + at)));
        }
        *k += 1;
    }
    seen.clear();
    let mut added = Vec::new();
    for (at, entry) in to_mid.iter().enumerate() {
        let k = seen.entry(entry).or_default();
        if *k >= from_counts.get(entry).copied().unwrap_or(0) {
            let before = (prefix + at)
                .checked_sub(1)
                .map(|before| (wrap(to[before].clone()), index_in(to, before)));
            added.push((wrap(entry.clone()), before));
        }
        *k += 1;
    }
    let kept = |list: &[T], other: &HashMap<&T, usize>| -> Vec<T> {
        list.iter().filter(|entry| other.contains_key(entry)).cloned().collect()
    };
    let moved = kept(from_mid, &to_counts) != kept(to_mid, &from_counts);
    let order = moved.then(|| to.iter().cloned().map(&wrap).collect());
    (removed, added, order)
}

/// The index in `list` of the `k`-th occurrence of `entry`, the first
/// being 0.
fn occurrence(list: &[sdf::ChildEntry], entry: &sdf::ChildEntry, k: usize) -> Option<usize> {
    list.iter()
        .enumerate()
        .filter(|(_, held)| *held == entry)
        .nth(k)
        .map(|(at, _)| at)
}

/// Put the entries of `list` that `order` lists in `order`'s order, in the
/// places they fill, matching occurrence for occurrence.
fn reorder_by(list: &mut [sdf::ChildEntry], order: &[sdf::ChildEntry]) {
    let mut ranks: HashMap<&sdf::ChildEntry, Vec<usize>> = HashMap::new();
    for (index, entry) in order.iter().enumerate() {
        ranks.entry(entry).or_default().push(index);
    }
    let mut seen: HashMap<&sdf::ChildEntry, usize> = HashMap::new();
    let mut ranked = Vec::new();
    for (slot, entry) in list.iter().enumerate() {
        let k = seen.entry(entry).or_default();
        if let Some(&rank) = ranks.get(entry).and_then(|ranks| ranks.get(*k)) {
            ranked.push((slot, rank));
        }
        *k += 1;
    }
    let mut sorted = ranked.clone();
    sorted.sort_by_key(|&(_, rank)| rank);
    let moved: Vec<sdf::ChildEntry> = sorted.iter().map(|&(slot, _)| list[slot].clone()).collect();
    for ((slot, _), entry) in ranked.into_iter().zip(moved) {
        list[slot] = entry;
    }
}

/// A field and its authored value, as carried by [`Edit::Create`].
#[derive(Debug, Clone, PartialEq)]
pub struct FieldValue {
    /// The field's name.
    pub field: tf::Token,
    /// The authored value.
    pub value: vt::Value,
}

/// Where an [`Edit::Create`] puts its spec in its owner's children field, as
/// C++ `Sdf_ChildrenUtils::InsertChild` takes an index into it. A retargeting
/// replay places a spec it newly registers there; one after a sibling the
/// destination does not hold stays after its siblings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Place {
    /// Before every sibling.
    First,
    /// Right after the sibling with this entry: its name, or its target path
    /// in a field that lists targets.
    After(sdf::ChildEntry),
    /// Listed in no children field of its owner.
    Unlisted,
}

/// How [`Stage::apply_diff`] interprets a [`Diff`]'s paths.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApplyMode<'a> {
    /// Mirror the edit exactly onto the stage layer named by this identifier,
    /// at the recorded layer-namespace paths (variant paths included): each
    /// record is created, written or erased as it is, children fields
    /// included, as the producer held it. The current edit target plays no
    /// part; naming a layer not
    /// in the stage fails with [`StageAuthoringError::LayerNotFound`], and a
    /// field written on a spec the layer does not hold fails too.
    ///
    /// The mode presumes the consuming layer matches the producing layer's
    /// state before the edit — the same-asset mirror. The diff's
    /// [`mapping`](Diff::mapping) translates the resulting change
    /// notice's paths to stage namespace under that assumption; a consumer
    /// whose composition reaches the layer differently sees notice paths in
    /// the producer's namespace, not its own.
    ExactLayer(&'a str),
    /// [`ExactLayer`](Self::ExactLayer) onto the layer the diff names
    /// ([`Diff::layer`]): the stage's layer at its location, which tells it
    /// apart from another layer sharing its identifier, else the one its
    /// identifier names, for a stage that reads the layer from elsewhere.
    SourceLayer,
    /// Retarget the edit through the stage's current edit target: every
    /// operation path is lifted to composed stage namespace through the
    /// diff's own [`Diff::mapping`], then mapped into the target layer's
    /// namespace through [`EditTarget::map_to_spec_path`], so the same diff
    /// replays into a variant or across a composition arc. Replays just the
    /// edit's opinions through the typed constructors: on a spec the
    /// destination already holds, only the fields the edit touched are
    /// written, leaving the destination's unrelated opinions intact, and its
    /// children fields follow the specs created and removed.
    CurrentEditTarget,
}

/// Derive the forward edits of the staged edit `change` to one layer — the
/// operations that reproduce it — while it is pending, reading the new
/// values from its overlay and the old ones from its
/// [`base`](PendingChange::base). Used by [`ReplayStage`](super::ReplayStage)
/// as each layer of a transaction commits; it pairs them with the layers'
/// keys and the edit target's mapping once the transaction lands.
///
/// The operations are in the layer's namespace: for an edit authored
/// through an arc or variant edit target they carry the arc source layer's
/// paths (e.g. a `{set=sel}` variant segment), not the composed stage paths.
///
/// Each spec the edit created, removed or replaced
/// ([`specs`](sdf::ChangeList::specs)), of whatever kind, is captured whole: a
/// created or replacing spec with its complete record, its place among its
/// siblings and the kind it replaced, a removed one as the removal of its one
/// record, with its kind and the names of the opinions it held. A spec the
/// edit only edited is captured at each field the edit changed and did not
/// put back ([`field_edits`]). A created or replacing spec also carries a
/// restoration of each field a write changed that its record holds as
/// unstored, and of each children list a write reordered
/// ([`push_restorations`]); a variant the edit erased and created again
/// carries those of the erased one before its creation, and any other spec
/// those of both with its own.
/// The edits are ordered so an owner comes before what it lists
/// ([`owners_first`]).
pub(super) fn forward_edits(change: &PendingChange<'_>) -> Result<Vec<Edit>> {
    let (base, staged) = (change.base, change.staged);
    let mut edits = Vec::new();
    let mut places = Places::default();
    // The change entry at each path, read where the edit created or replaced
    // a spec.
    let made = (change.change_list.specs().iter()).any(|(_, spec_change)| *spec_change != sdf::SpecChange::Removed);
    let entries: HashMap<&sdf::Path, &sdf::ChangeEntry, sdf::PathHasher> = match made {
        true => change
            .change_list
            .entries()
            .iter()
            .map(|(path, entry)| (path, entry))
            .collect(),
        false => HashMap::default(),
    };
    for (path, spec_change) in change.change_list.specs() {
        match spec_change {
            sdf::SpecChange::Created | sdf::SpecChange::Replaced => {
                let Some(sdf::Patch::Created { spec, removal, .. }) = change.overlay.get(path) else {
                    continue;
                };
                let replaces = match spec_change {
                    sdf::SpecChange::Replaced => base.spec_type(path),
                    _ => None,
                };
                // A variant the edit erased and created again in two lifetimes
                // restores the erased one, at the kind it held, with the
                // writes made to it before the creation. The new one restores
                // the writes of its own lifetime, the last of a longer history.
                // TODO: carry the lifetimes between, and those of a spec the
                // layer did not hold before the edit, as ordered lifetime
                // boundaries: their writes do not travel.
                let lifetimes = change.change_list.replaced(path).unwrap_or_default();
                let (erased, last) = match (lifetimes, replaces.filter(|_| removal.is_some())) {
                    ([removed, created], Some(held)) => (Some((removed, held)), Some(created)),
                    (lifetimes, _) => (None, lifetimes.last()),
                };
                let entry = entries.get(path);
                if let (Some(entry), Some((removed, held))) = (entry, erased) {
                    let fields = entry.written_fields().filter(|field| removed.fields.contains(field));
                    push_restorations(&mut edits, path, held, fields, removed.flags);
                }
                let fields = spec
                    .fields
                    .iter()
                    .map(|(field, value)| FieldValue {
                        field: tf::Token::from(field.as_str()),
                        value: value.clone(),
                    })
                    .collect();
                edits.push(Edit::Create {
                    path: path.clone(),
                    spec_type: spec.ty,
                    fields,
                    place: places.of(&|owner, key| staged.try_field(owner, key), path, spec.ty)?,
                    replaces,
                    removal: *removal,
                });
                // The new spec restores each field a write changed that its
                // record holds as unstored: none, or the fallback a required
                // field reads as.
                if let Some(entry) = entry {
                    let unstored = |field: &&tf::Token| {
                        let fallback = sdf::required_fallback(field.as_str(), || Some(spec.ty));
                        sdf::reads_alike(fallback.as_ref(), spec.get(field.as_str()), None)
                    };
                    let fields = entry.written_fields().filter(unstored);
                    let fields = fields.filter(|field| last.is_none_or(|last| last.fields.contains(field)));
                    let flags = last.map_or(entry.flags, |last| last.flags);
                    push_restorations(&mut edits, path, spec.ty, fields, flags);
                }
            }
            sdf::SpecChange::Removed => {
                if let Some(spec_type) = base.spec_type(path) {
                    edits.push(Edit::RemoveSpec {
                        path: path.clone(),
                        spec_type,
                        fields: opinions(spec_type, base.list_fields(path).unwrap_or_default().iter()),
                        removal: change
                            .overlay
                            .get(path)
                            .and_then(sdf::Patch::removal)
                            .unwrap_or_default(),
                    });
                }
            }
        }
    }
    field_edits(
        change,
        &|path| staged.spec_type(path),
        &|path, field| staged.try_field(path, field),
        &|path, field| base.try_field(path, field),
        &mut edits,
    )?;
    edits.sort_by_cached_key(owners_first);
    Ok(edits)
}

/// Push to `edits` a [`RestoreField`](Edit::RestoreField) of the spec of
/// kind `spec_type` at `path` for each of `fields`, then for each children
/// list `flags` names reordered.
fn push_restorations<'e>(
    edits: &mut Vec<Edit>,
    path: &sdf::Path,
    spec_type: sdf::SpecType,
    fields: impl Iterator<Item = &'e tf::Token>,
    flags: sdf::ChangeFlags,
) {
    let restore = |field| Edit::RestoreField {
        path: path.clone(),
        spec_type,
        field,
    };
    edits.extend(fields.cloned().map(restore));
    edits.extend(flags.reorder_lists().map(|key| restore(tf::Token::from(key.as_str()))));
}

/// A reader of one field of one spec, before or after an edit.
type FieldRead<'r, 'a> = dyn Fn(&sdf::Path, &str) -> Result<Option<Cow<'a, vt::Value>>, sdf::DataError> + 'r;

/// Push to `edits` the operations that take each field the edit `change`
/// changed on a spec it kept, and did not put back, from its value in `old`
/// to its value in `new`: a [`Relist`](Edit::Relist) for a children field,
/// else a [`SetField`](Edit::SetField) where `new` holds the field and an
/// [`EraseField`](Edit::EraseField) where it does not. A field whose storage
/// alone the edit changed ([`stored`](sdf::ChangeList::stored)) is one it
/// changed. A field a write changed and the edit put back
/// ([`restored_writes`](sdf::ChangeEntry::restored_writes)) is a
/// [`RestoreField`](Edit::RestoreField). So is each reorder a write raised
/// ([`reorder_lists`](sdf::ChangeFlags::reorder_lists)), as the children
/// list it reorders, beside any edit of the list or its order field: a
/// replay onto a list already in the new order reorders nothing by that
/// edit, and the restoration reports the reorder there.
/// `kind` gives the spec's type in `new`. Shared by
/// [`forward_edits`] and [`inverse_diff`], which read the two states the
/// other way round: a restoration is its own inverse.
fn field_edits(
    change: &PendingChange<'_>,
    kind: &dyn Fn(&sdf::Path) -> Option<sdf::SpecType>,
    new: &FieldRead<'_, '_>,
    old: &FieldRead<'_, '_>,
    edits: &mut Vec<Edit>,
) -> Result<()> {
    let whole: sdf::PathSet = change
        .change_list
        .specs()
        .iter()
        .map(|(path, _)| path.clone())
        .collect();
    let edit_of = |path: &sdf::Path, spec_type: sdf::SpecType, field: tf::Token| -> Result<Edit> {
        let value = new(path, field.as_str())?;
        if sdf::is_children_field(field.as_str()) {
            let from = old(path, field.as_str())?;
            return Ok(Edit::Relist {
                path: path.clone(),
                field,
                change: ListChange::between(from.as_deref(), value.as_deref()),
            });
        }
        Ok(match value {
            Some(value) => Edit::SetField {
                path: path.clone(),
                spec_type,
                field,
                value: value.into_owned(),
            },
            None => Edit::EraseField {
                path: path.clone(),
                field,
            },
        })
    };
    for (path, entry) in change.change_list.entries() {
        if whole.contains(path) {
            continue;
        }
        let Some(spec_type) = kind(path) else {
            continue;
        };
        for (field, field_change) in entry.fields() {
            if field_change != sdf::FieldChange::Restored {
                edits.push(edit_of(path, spec_type, field.clone())?);
            }
        }
        push_restorations(edits, path, spec_type, entry.restored_writes(), entry.flags);
    }
    for (path, field) in change.change_list.stored() {
        if let Some(spec_type) = kind(path) {
            edits.push(edit_of(path, spec_type, tf::Token::from(field.as_str()))?);
        }
    }
    Ok(())
}

/// The names of the opinions among `fields` that a spec of `spec_type`
/// holds, as [`Edit::RemoveSpec`] records them: a prim's or variant's, its
/// children fields aside, and none for a spec of another kind.
fn opinions<S: AsRef<str>>(spec_type: sdf::SpecType, fields: impl Iterator<Item = S>) -> Vec<tf::Token> {
    if !spec_type.is_prim_or_variant() {
        return Vec::new();
    }
    fields
        .filter(|field| !sdf::is_children_field(field.as_ref()))
        .map(|field| tf::Token::from(field.as_ref()))
        .collect()
}

/// The key that sorts the edits of a diff so an owner comes before the specs
/// it lists, and a removed owner before them too: the path's
/// [`depth`](sdf::Path::depth), a variant set's spec before the variants it
/// lists, which share its depth. The sort is stable: operations on one spec
/// keep their recorded order.
fn owners_first(edit: &Edit) -> (usize, bool) {
    (edit.path().depth(), edit.spec_type() == Some(sdf::SpecType::Variant))
}

/// Derive the inverse of the staged edit `change` — the diff that, replayed onto
/// the same layer, restores it to the state its [`base`](PendingChange::base)
/// holds. Used by [`UndoStage`](super::UndoStage) as the layer commits, the one
/// moment the pre-edit values are still readable.
///
/// The undo counterpart of [`forward_edits`]: where the forward edits capture
/// the edit's new values, this reads the old values off the pre-edit base. A
/// field the edit set inverts to its base value (or an erase when the base
/// lacked it); a spec the edit created inverts to the removal of its record; a
/// spec the edit removed or replaced inverts to a re-creation of its complete
/// base record, of whatever kind it is ([`specs`](sdf::ChangeList::specs)). A
/// children field the edit changed inverts to a [`Relist`](Edit::Relist) from
/// the list the edit left to the base list. An undo keeps the entries
/// another editor added since.
///
/// Returns the inverse edits for one layer, owners first ([`owners_first`]).
/// A read error propagates rather than silently dropping a spec or field, so a
/// partial — and therefore unsafe — inverse is never recorded. The caller
/// attaches the transaction's mapping once (all its layers share one).
pub(super) fn inverse_diff(change: &PendingChange<'_>) -> Result<Vec<Edit>> {
    let (base, staged) = (change.base, change.staged);
    let mut edits = Vec::new();
    let mut places = Places::default();
    for (path, spec_change) in change.change_list.specs() {
        let created = match change.overlay.get(path) {
            Some(sdf::Patch::Created { spec, .. }) => Some(spec),
            _ => None,
        };
        match (spec_change, base.spec_type(path)) {
            (sdf::SpecChange::Created, _) => {
                if let Some(spec) = created {
                    edits.push(Edit::RemoveSpec {
                        path: path.clone(),
                        spec_type: spec.ty,
                        fields: opinions(spec.ty, spec.fields.iter().map(|(field, _)| field)),
                        removal: sdf::Removal::Alone,
                    });
                }
            }
            (sdf::SpecChange::Removed | sdf::SpecChange::Replaced, Some(spec_type)) => {
                let replaces = created.map(|spec| spec.ty);
                edits.push(spec_create_edit(base, &mut places, path, spec_type, replaces)?);
            }
            _ => {}
        }
    }
    field_edits(
        change,
        &|path| base.spec_type(path),
        &|path, field| base.try_field(path, field),
        &|path, field| staged.try_field(path, field),
        &mut edits,
    )?;
    edits.sort_by_cached_key(owners_first);
    Ok(edits)
}

/// An [`Edit::Create`] capturing the complete record of the spec at `path` in
/// `data` — every field, children fields included, with its value — and its
/// place among the siblings `data` lists, read through `places`, replacing a
/// spec of the kind `replaces` names. The inverse of an edit that removed or
/// replaced the spec restores it this way.
fn spec_create_edit(
    data: &dyn sdf::AbstractData,
    places: &mut Places,
    path: &sdf::Path,
    spec_type: sdf::SpecType,
    replaces: Option<sdf::SpecType>,
) -> Result<Edit> {
    let mut fields = Vec::new();
    for field in data.list_fields(path).unwrap_or_default() {
        if let Some(value) = data.try_field(path, &field)? {
            fields.push(FieldValue {
                field: tf::Token::from(field),
                value: value.into_owned(),
            });
        }
    }
    Ok(Edit::Create {
        path: path.clone(),
        spec_type,
        fields,
        place: places.of(&|owner, key| data.try_field(owner, key), path, spec_type)?,
        replaces,
        removal: None,
    })
}

/// The place each children field gives the specs it names, read once per
/// field that more than one spec of one edit is placed in: for each entry,
/// its place among its siblings, `None` for an only child.
#[derive(Default)]
struct Places(HashMap<(sdf::Path, sdf::ChildrenKey), Option<PlaceIndex>>);

/// The place of each entry of one children field, `None` for an only child.
type PlaceIndex = HashMap<sdf::ChildEntry, Option<Place>>;

impl Places {
    /// The place the field `read` reads gives the spec of `spec_type` at
    /// `path` among its siblings: [`Place::Unlisted`] for a spec its owner's
    /// field does not list, and `None` for the pseudo-root and for an only
    /// child, whose place says nothing about siblings the destination may
    /// hold. The first spec placed in a field finds its entry by a scan; a
    /// second indexes the field.
    fn of(
        &mut self,
        read: &FieldRead<'_, '_>,
        path: &sdf::Path,
        spec_type: sdf::SpecType,
    ) -> Result<Option<Place>, sdf::DataError> {
        let Some(slot) = sdf::Slot::of(path, spec_type) else {
            return Ok(None);
        };
        let list = (slot.owner.clone(), slot.key);
        let place = |entries: &[sdf::ChildEntry], at: usize| match at {
            _ if entries.len() == 1 => None,
            0 => Some(Place::First),
            _ => Some(Place::After(entries[at - 1].clone())),
        };
        let entries = || -> Result<Vec<sdf::ChildEntry>, sdf::DataError> {
            let held = read(&list.0, list.1.as_str())?;
            Ok(held.and_then(|held| list.1.entries(&list.0, &held)).unwrap_or_default())
        };
        match self.0.get_mut(&list) {
            None => {
                self.0.insert(list.clone(), None);
                let held = read(&list.0, list.1.as_str())?;
                let Some(held) = held else {
                    return Ok(Some(Place::Unlisted));
                };
                let Some(at) = slot.position(path, &held) else {
                    return Ok(Some(Place::Unlisted));
                };
                // A list of names gives the sibling without indexing it.
                Ok(match &*held {
                    vt::Value::TokenVec(names) => match at {
                        _ if names.len() == 1 => None,
                        0 => Some(Place::First),
                        _ => Some(Place::After(sdf::ChildEntry::Name(names[at - 1].clone()))),
                    },
                    _ => place(&list.1.entries(&list.0, &held).unwrap_or_default(), at),
                })
            }
            Some(indexed) => {
                if indexed.is_none() {
                    let entries = entries()?;
                    let mut index = HashMap::new();
                    for at in 0..entries.len() {
                        index.entry(entries[at].clone()).or_insert_with(|| place(&entries, at));
                    }
                    *indexed = Some(index);
                }
                let place = indexed.as_ref().and_then(|index| index.get(&slot.entry.owned()));
                Ok(place.cloned().unwrap_or(Some(Place::Unlisted)))
            }
        }
    }
}

impl Stage {
    /// Replay a [`Diff`] onto this stage in one transaction, the consume
    /// half of the diff producers ([`ReplayStage`](super::ReplayStage) and
    /// [`UndoStage`](super::UndoStage)). The whole replay drains as a single
    /// edit, delivering one [`CommittedChange`](super::CommittedChange) to
    /// the stage's sinks and invalidating composition for every path it
    /// touched.
    ///
    /// `mode` selects where and how the diff lands — an exact mirror of the
    /// records onto a named layer, or a retargeting replay of the edit's
    /// opinions through the current edit target; see [`ApplyMode`]. Under
    /// [`CurrentEditTarget`](ApplyMode::CurrentEditTarget), embedded path
    /// values — relationship targets, attribute connections, `inheritPaths`,
    /// `specializes`, relocates, internal reference and payload prim paths —
    /// are translated through the same mappings as the spec paths, every
    /// bracketed target included, and time-sample keys are re-keyed through
    /// the producing and consuming targets' time offsets. A diff path, spec or
    /// embedded value alike, that the target cannot express fails with
    /// [`StageAuthoringError::OutsideEditTarget`].
    ///
    /// The replay is atomic: every operation stages in the destination layer's
    /// copy-on-write overlay, and the whole batch commits only once all have
    /// applied. An operation that fails mid-batch rolls the overlay back, so the
    /// live layer — and any cached composition state — is left untouched.
    ///
    /// `apply_diff` fires this stage's own
    /// [`CommittedChange`](super::CommittedChange). A bidirectional mirror that feeds those changes back to the origin must
    /// tag or suppress the echo itself — that is an application-level concern
    /// this method does not arbitrate.
    pub fn apply_diff(&self, diff: &Diff, mode: ApplyMode<'_>) -> Result<(), StageAuthoringError> {
        self.settle()?;
        match mode {
            ApplyMode::ExactLayer(_) | ApplyMode::SourceLayer => {
                let layers = self.layers();
                let layer_id = match mode {
                    ApplyMode::ExactLayer(identifier) => layers.id_of(identifier),
                    _ => layers
                        .id_at(&diff.layer.location)
                        .or_else(|| layers.id_of(&diff.layer.identifier)),
                };
                drop(layers);
                let layer_id = layer_id.ok_or_else(|| StageAuthoringError::LayerNotFound {
                    layer: match mode {
                        ApplyMode::ExactLayer(identifier) => identifier.to_string(),
                        _ => diff.layer.identifier.clone(),
                    },
                })?;
                // The replay writes at the diff's layer-namespace paths, and
                // carries the diff's own mapping as its provenance.
                self.author_on_layer(layer_id, diff.mapping.as_ref(), |layer| {
                    apply_exact(layer, &diff.edits, Removals::Recorded)
                })
            }
            ApplyMode::CurrentEditTarget => {
                let layer_id = self.edit_target_layer_id()?;
                let target = self.edit_target();
                let translated = translate_diff(diff, &target)?;
                self.author_on_layer(layer_id, Some(target.map_function()), |layer| {
                    apply_translated_diff(layer, diff, &target, &translated)
                })
            }
        }
    }
}

/// How [`apply_exact`] weighs the removals of the records it erases.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Removals {
    /// With the weight the edit gave each removal, a diff's own
    /// ([`replay_weight`]).
    Recorded,
    /// Against the layer the edits land on, as it stands before the first
    /// of them writes ([`sdf::weigh_removals`]), the weights they record
    /// aside: an undo's, whose inverse records none.
    Weighed,
}

/// Apply `edits` to `layer` as records, at their recorded layer-namespace
/// paths: the exact mirror of [`ApplyMode::ExactLayer`], and the primitive
/// [`UndoStage`](super::UndoStage) replays a transaction's per-layer inverse
/// through inside one [`batch_edit`](Stage::batch_edit)-style transaction.
///
/// A [`Create`](Edit::Create) replaces the one record at its path
/// ([`sdf::AbstractData::create_spec`]) and writes its fields; a
/// [`RemoveSpec`](Edit::RemoveSpec) erases that one record. Each erases a
/// record with the weight `removals` gives its removal
/// ([`sdf::AbstractData::erase_spec_as`]). A field edit is
/// written as it is, children fields included, and a
/// [`Relist`](Edit::Relist) applied to the list the layer holds. A field
/// written on a spec the layer does not hold is an
/// [`InvalidPath`](sdf::AuthoringError::InvalidPath).
pub(super) fn apply_exact(
    layer: &mut sdf::LayerEdit<'_>,
    edits: &[Edit],
    removals: Removals,
) -> Result<(), sdf::AuthoringError> {
    let data = layer.data_mut();
    // Each record a removal erases, or a create replaces, that the layer
    // holds, with its weight, for an undo's.
    let mut weights = sdf::PathMap::default();
    if removals == Removals::Weighed {
        for edit in edits {
            let path = match edit {
                Edit::RemoveSpec { path, .. } => path,
                Edit::Create {
                    path,
                    replaces: Some(_),
                    ..
                } if data.has_spec(path) => path,
                _ => continue,
            };
            weights.insert(path.clone(), sdf::Removal::Alone);
        }
        sdf::weigh_removals(&*data, &mut weights);
    }
    // The weight to erase the record at `path` with, the edit having weighed
    // it `recorded`, or `None` for a record left to `create_spec`.
    let weight = |path: &sdf::Path, recorded: Option<sdf::Removal>| match removals {
        Removals::Recorded => recorded.map(replay_weight),
        Removals::Weighed => weights.get(path).copied(),
    };
    let missing = |path: &sdf::Path| sdf::AuthoringError::InvalidPath {
        path: path.clone(),
        reason: "an exact replay writes a field of a spec the layer does not hold",
    };
    for edit in edits {
        match edit {
            Edit::Create {
                path,
                spec_type,
                fields,
                removal,
                ..
            } => {
                if let Some(removal) = weight(path, *removal) {
                    data.erase_spec_as(path, removal);
                }
                data.create_spec(path.clone(), *spec_type);
                for FieldValue { field, value } in fields {
                    data.set_field(path, field.as_str(), value.clone());
                }
            }
            Edit::SetField { path, field, value, .. } => {
                if !data.has_spec(path) {
                    return Err(missing(path));
                }
                data.set_field(path, field.as_str(), value.clone());
            }
            Edit::EraseField { path, field } => data.erase_field(path, field.as_str()),
            Edit::RemoveSpec { path, removal, .. } => {
                data.erase_spec_as(path, weight(path, Some(*removal)).unwrap_or_default());
            }
            Edit::Relist { path, field, change } => {
                if !data.has_spec(path) {
                    return Err(missing(path));
                }
                relist(data, path, field.as_str(), change)?;
            }
            Edit::RestoreField {
                path, spec_type, field, ..
            } => {
                restore_onto(data, path, *spec_type, field.as_str());
            }
        }
    }
    Ok(())
}

/// The weight an exact replay erases a spec with, the edit having weighed
/// its removal `removal`. An inert removal is weighed
/// [`Alone`](sdf::Removal::Alone), and the commit judges the spec the layer
/// holds: another edit may have made it defining since. A removal that is
/// not inert, and a spec it covers, keep their weight.
fn replay_weight(removal: sdf::Removal) -> sdf::Removal {
    match removal {
        sdf::Removal::Inert => sdf::Removal::Alone,
        removal => removal,
    }
}

/// Apply `change` to the children field `field` of the spec at `path` in
/// `data` ([`ListChange::apply`]).
fn relist(
    data: &mut dyn sdf::AbstractData,
    path: &sdf::Path,
    field: &str,
    change: &ListChange,
) -> Result<(), sdf::DataError> {
    let list = change.apply(field, data.try_field(path, field)?.as_deref());
    match list {
        Some(list) => data.set_field(path, field, list),
        None => data.erase_field(path, field),
    }
    Ok(())
}

/// Move each spec in `placed`, which its creation registered after its
/// siblings, to its [`Place`], writing each children field once
/// ([`placed_order`]).
fn place_specs(
    layer: &mut sdf::LayerEdit<'_>,
    placed: &BTreeMap<&sdf::Path, Place>,
) -> Result<(), sdf::AuthoringError> {
    let mut lists: HashMap<(sdf::Path, sdf::ChildrenKey), Vec<(sdf::ChildEntry, &Place)>> = HashMap::new();
    for (path, place) in placed {
        let slot = layer
            .data()
            .spec_type(path)
            .and_then(|spec_type| sdf::Slot::of(path, spec_type));
        if let Some(slot) = slot {
            lists
                .entry((slot.owner.clone(), slot.key))
                .or_default()
                .push((slot.entry.owned(), place));
        }
    }
    for ((owner, key), specs) in lists {
        let Some(value) = layer.data().try_field(&owner, key.as_str())? else {
            continue;
        };
        let Some(entries) = key.entries(&owner, &value) else {
            continue;
        };
        let order = placed_order(&entries, &specs);
        if order != entries
            && let Some(order) = key.reordered(&owner, &value, &order)
        {
            layer.data_mut().set_field(&owner, key.as_str(), order);
        }
    }
    Ok(())
}

/// The children field `names` with each spec in `specs` moved to its
/// [`Place`]: a spec first or right after its sibling, and a chain of specs
/// each placed after the one before in the recorded order, whatever order
/// `specs` lists them in. A spec placed after an entry `names` does not hold
/// stays where it is.
fn placed_order(names: &[sdf::ChildEntry], specs: &[(sdf::ChildEntry, &Place)]) -> Vec<sdf::ChildEntry> {
    let held: HashSet<&sdf::ChildEntry> = names.iter().collect();
    let mut first = Vec::new();
    let mut after: HashMap<&sdf::ChildEntry, Vec<&sdf::ChildEntry>> = HashMap::new();
    let mut moved = HashSet::new();
    for (name, place) in specs {
        match place {
            _ if !held.contains(name) => continue,
            Place::First => first.push(name),
            Place::After(prev) if held.contains(prev) => after.entry(prev).or_default().push(name),
            Place::After(_) | Place::Unlisted => continue,
        }
        moved.insert(name);
    }
    let mut order = Vec::with_capacity(names.len());
    let mut emitted = HashSet::new();
    let roots = first
        .iter()
        .copied()
        .chain(names.iter().filter(|name| !moved.contains(name)));
    for root in roots {
        let mut stack = vec![root];
        while let Some(name) = stack.pop() {
            if emitted.insert(name) {
                order.push(name.clone());
                if let Some(next) = after.get(name) {
                    stack.extend(next.iter().rev());
                }
            }
        }
    }
    // A spec placed after another moved spec that nothing reaches keeps its
    // place in `names`.
    order.extend(names.iter().filter(|name| !emitted.contains(name)).cloned());
    order
}

/// A [`Diff`] re-keyed into an edit target's layer namespace: which diff
/// operation to apply where, and the time retiming. Built by
/// [`translate_diff`] as a pure pre-pass, so every path is validated before
/// [`apply_translated_diff`] mutates the target layer.
struct TranslatedDiff<'a> {
    /// The authoring operations as `(destination path, edit, place)` triples,
    /// ordered by destination path (parents before children). A creation's
    /// place names its sibling in the target layer, and is `None` when the
    /// target cannot express that sibling.
    edits: Vec<(sdf::Path, &'a Edit, Option<Place>)>,
    /// The removals, each with its edit and its path in the target layer's
    /// namespace, applied after the authoring operations in the edit list's
    /// order.
    removed: Vec<(&'a Edit, sdf::Path)>,
    /// Retiming from the diff's time frame to the target layer's: the
    /// producing mapping's offset lifts a sample key to stage time, the
    /// consuming target's inverse offset keys it in the target layer (the same
    /// retiming as [`EditTarget::map_to_spec_time`]).
    time_offset: sdf::LayerOffset,
}

/// Lift `path` to composed stage namespace through the diff's producing
/// `mapping`, or `None` when the mapping cannot express it. Each target in
/// its brackets (`/Model.r[/Model/T].w[/Model/U]`) is lifted too, as
/// [`EditTarget::map_to_spec_path`] maps them down. A diff with no mapping
/// already carries stage paths, so the lift passes `path` through unchanged
/// (borrowed).
fn lift_path<'a>(mapping: Option<&pcp::MapFunction>, path: &'a sdf::Path) -> Option<Cow<'a, sdf::Path>> {
    match mapping {
        Some(mapping) => path
            .map_with_targets(&|path| mapping.map_source_to_target(path))
            .map(Cow::Owned),
        None => Some(Cow::Borrowed(path)),
    }
}

/// The fields of a [`Create`](Edit::Create) a retargeting replay authors: its
/// opinions, the children fields aside.
fn opinion_fields(fields: &[FieldValue]) -> impl Iterator<Item = &FieldValue> {
    fields
        .iter()
        .filter(|field| !sdf::is_children_field(field.field.as_str()))
}

/// Whether the retargeting replay leaves `edit` to the destination: an edit
/// of a children field that lists names, which the destination's own specs
/// maintain ([`sdf::is_bookkeeping_field`]), but for the order a
/// [`Relist`](Edit::Relist) that moved its entries gives them, and a variant
/// set's creation or removal, which is scaffolding. An edit of a field
/// listing target paths, whose entries are opinions, is kept.
fn left_to_destination(edit: &Edit) -> bool {
    match edit {
        Edit::SetField { field, .. } | Edit::EraseField { field, .. } => sdf::is_bookkeeping_field(field.as_str()),
        Edit::Relist { field, change, .. } => sdf::is_bookkeeping_field(field.as_str()) && change.order.is_none(),
        Edit::Create { spec_type, .. } | Edit::RemoveSpec { spec_type, .. } => *spec_type == sdf::SpecType::VariantSet,
        Edit::RestoreField { .. } => false,
    }
}

/// Translate every edit in `diff` into `target`'s layer namespace: lift the
/// diff's layer-namespace path to composed stage namespace through the diff's
/// own [`Diff::mapping`], then map it through the target. Pure — nothing
/// is authored — so a diff path the target cannot express fails here, before
/// any mutation, with [`StageAuthoringError::OutsideEditTarget`]. Embedded
/// value paths are validated the same way: a relationship target, connection,
/// or internal reference path the mappings cannot express fails rather than
/// authoring an untranslated path that could alias an unrelated spec through
/// the arc.
///
/// Only the [`Diff::edits`] list is translated; the namespace scaffolding
/// around it stays behind, because the destination rebuilds its own and the
/// scaffolding's paths (the pseudo-root, ancestors outside an arc's subtree)
/// need not be expressible through the target at all. The edits the replay
/// leaves to the destination ([`left_to_destination`]) are dropped before
/// their paths are mapped. Variant specs and prim specs both translate — a
/// variant's prim-level opinions lift to its owning prim's stage path, and a
/// prim's opinions can land on a variant spec when the target routes them
/// into one.
fn translate_diff<'a>(diff: &'a Diff, target: &EditTarget) -> Result<TranslatedDiff<'a>, StageAuthoringError> {
    let translate = |path: &sdf::Path| -> Result<sdf::Path, StageAuthoringError> {
        lift_path(diff.mapping.as_ref(), path)
            .and_then(|scene| target.map_to_spec_path(&scene))
            .ok_or_else(|| StageAuthoringError::OutsideEditTarget { path: path.clone() })
    };
    let mut edits = Vec::new();
    let mut removed = Vec::new();
    for edit in &diff.edits {
        if left_to_destination(edit) {
            continue;
        }
        // A restoration carries no opinion, so one at a path the target
        // cannot express is left, as one at a spec the destination does not
        // hold is.
        let dst = match (edit, translate(edit.path())) {
            (_, Ok(dst)) => dst,
            (Edit::RestoreField { .. }, Err(_)) => continue,
            (_, Err(err)) => return Err(err),
        };
        match edit {
            Edit::RemoveSpec { .. } => {
                removed.push((edit, dst));
                continue;
            }
            Edit::Create {
                spec_type,
                fields,
                place,
                ..
            } => {
                for field in opinion_fields(fields) {
                    validate_value(diff, target, &field.value)?;
                }
                // A place carries over when the owner, and the sibling it
                // names, map to the destination's owner.
                let place = place.as_ref().and_then(|place| {
                    let slot = sdf::Slot::of(edit.path(), *spec_type)?;
                    let dst_slot = sdf::Slot::of(&dst, *spec_type)?;
                    match place {
                        Place::First => (translate(&slot.owner).ok()? == dst_slot.owner).then_some(Place::First),
                        Place::After(prev) => {
                            let sibling = translate(&slot.key.child(&slot.owner, prev)?).ok()?;
                            let sibling = sdf::Slot::of(&sibling, *spec_type)?;
                            (sibling.owner == dst_slot.owner).then(|| Place::After(sibling.entry.owned()))
                        }
                        Place::Unlisted => None,
                    }
                });
                edits.push((dst, edit, place));
                continue;
            }
            Edit::SetField { value, .. } => validate_value(diff, target, value)?,
            Edit::Relist { change, .. } => {
                validate_value(diff, target, &vt::Value::PathVec(change.paths().cloned().collect()))?;
            }
            Edit::EraseField { .. } | Edit::RestoreField { .. } => {}
        }
        edits.push((dst, edit, None));
    }
    // A variant spec and its owning prim can translate onto the same
    // destination; the variant's opinions are the weaker of the two, so they
    // apply first and the direct — stronger — opinions land last. The sort is
    // stable, so operations sharing a destination keep their recorded order.
    edits.sort_by(|(dst_a, edit_a, _), (dst_b, edit_b, _)| {
        let direct = |edit: &Edit| !edit.path().has_variant_selection();
        dst_a.cmp(dst_b).then_with(|| direct(edit_a).cmp(&direct(edit_b)))
    });
    let lift_offset = diff
        .mapping
        .as_ref()
        .map_or(sdf::LayerOffset::IDENTITY, |m| m.time_offset());
    let time_offset = target.map_function().time_offset().inverse().concatenate(&lift_offset);
    Ok(TranslatedDiff {
        edits,
        removed,
        time_offset,
    })
}

/// Apply a [`TranslatedDiff`] onto `layer`, the typed authoring executor of
/// the [`ApplyMode::CurrentEditTarget`] replay: each authoring operation at
/// its translated destination with values run through [`translate_value`],
/// then the edits of children fields, then the translated removals.
///
/// A creation or field edit of a spec of a kind the destination holds another
/// of, one neither authors over, fails before anything is written, unless
/// the creation replaced a spec of that kind in the producer. A creation
/// goes through [`sdf::author_spec`], which lists and validates the spec, and
/// authors the recorded opinions onto it, leaving a held spec's other fields
/// alone; a newly listed spec then moves to its [`Place`]. A creation that
/// replaced a spec replaces the destination's of that kind in its place. A
/// variant is never structure: its creation authors its opinions onto the
/// prim or variant the destination holds there, or one the path names. A
/// field edit writes an opinion. A [`Relist`](Edit::Relist) of a field
/// listing target paths applies the edit's change to the destination's list,
/// and one of a list of names puts the entries the destination lists in the
/// order the edit gave them; a field listing target paths takes the list a
/// field edit sets. A
/// removal's erased opinions leave a field the diff authors at the same
/// destination.
fn apply_translated_diff(
    layer: &mut sdf::LayerEdit<'_>,
    diff: &Diff,
    target: &EditTarget,
    translated: &TranslatedDiff<'_>,
) -> Result<(), sdf::AuthoringError> {
    let translate = |value: &vt::Value| {
        translate_value(value, diff, target, translated.time_offset).unwrap_or_else(|| value.clone())
    };
    for (dst, edit, _) in &translated.edits {
        let (spec_type, replaces) = match edit {
            Edit::Create {
                spec_type, replaces, ..
            } => (spec_type, *replaces),
            Edit::SetField { spec_type, .. } => (spec_type, None),
            _ => continue,
        };
        if !spec_type.is_prim_or_variant()
            && let Some(held) = layer.data().spec_type(dst)
            && !sdf::authors_over(held, *spec_type)
            && replaces != Some(held)
        {
            return Err(sdf::AuthoringError::InvalidPath {
                path: dst.clone(),
                reason: "the destination holds a spec of another kind",
            });
        }
    }
    // A creation registers its name anew unless the destination already held
    // a spec there, read before any edit applies: an earlier edit can
    // materialize the spec as an ancestor of its own.
    let mut placed = BTreeMap::new();
    for (dst, edit, place) in &translated.edits {
        if matches!(edit, Edit::Create { .. }) && !layer.data().has_spec(dst) {
            match place {
                Some(place) => placed.insert(dst, place.clone()),
                None => placed.remove(dst),
            };
        }
    }
    let lists_entry = |edit: &Edit| match edit {
        Edit::Relist { .. } => true,
        Edit::SetField { field, .. } | Edit::EraseField { field, .. } => sdf::is_children_field(field.as_str()),
        _ => false,
    };
    let (lists, edits): (Vec<_>, Vec<_>) = translated.edits.iter().partition(|(_, edit, _)| lists_entry(edit));
    for (dst, edit, _) in &edits {
        author_translated(layer, dst, edit, &translate)?;
    }
    place_specs(layer, &placed)?;
    for (dst, edit, _) in &lists {
        match edit {
            Edit::Relist { field, change, .. } => match &change.order {
                Some(order) if sdf::is_bookkeeping_field(field.as_str()) => {
                    if let Some(key) = sdf::ChildrenKey::from_name(field.as_str()) {
                        reorder(layer, dst, field.as_str(), key.list(order.clone()))?;
                    }
                }
                _ if layer.data().has_spec(dst) => {
                    let map =
                        |path: &sdf::Path| translate_value_path(diff, target, path).unwrap_or_else(|| path.clone());
                    relist(layer.data_mut(), dst, field.as_str(), &change.map_paths(&map))?;
                }
                _ => {}
            },
            _ => author_translated(layer, dst, edit, &translate)?,
        }
    }
    // The fields the diff authors at each destination, which a removal there
    // leaves.
    let authored: HashSet<(&sdf::Path, &str)> = edits
        .iter()
        .flat_map(|(dst, edit, _)| {
            let fields: Vec<&str> = match edit {
                Edit::Create { fields, .. } => fields.iter().map(|field| field.field.as_str()).collect(),
                Edit::SetField { field, .. } => vec![field.as_str()],
                _ => Vec::new(),
            };
            fields.into_iter().map(move |field| (dst, field))
        })
        .collect();
    for (edit, dst) in &translated.removed {
        remove_translated(layer, edit, dst, &authored)?;
    }
    Ok(())
}

/// Author one translated `edit` at `dst`, with every written value produced
/// by `translate` ([`apply_translated_diff`]).
fn author_translated(
    layer: &mut sdf::LayerEdit<'_>,
    dst: &sdf::Path,
    edit: &Edit,
    translate: &impl Fn(&vt::Value) -> vt::Value,
) -> Result<(), sdf::AuthoringError> {
    match edit {
        Edit::Create {
            spec_type,
            fields,
            replaces,
            ..
        } => {
            let opinions: Vec<(&str, vt::Value)> = opinion_fields(fields)
                .map(|f| (f.field.as_str(), translate(&f.value)))
                .collect();
            let held = layer.data().spec_type(dst);
            let kind = match spec_type {
                sdf::SpecType::Variant => match held {
                    Some(held) if held.is_prim_or_variant() => held,
                    _ if opinions.is_empty() => return Ok(()),
                    _ if dst.is_variant_selection() => sdf::SpecType::Variant,
                    _ => sdf::SpecType::Prim,
                },
                kind => *kind,
            };
            match held {
                Some(held) if *replaces == Some(held) && !sdf::authors_over(held, kind) => {
                    replace_held(layer, dst, held, kind, opinions)?;
                }
                _ => sdf::author_spec(layer.data_mut(), dst, kind, opinions)?,
            }
        }
        Edit::SetField {
            spec_type,
            field,
            value,
            ..
        } => {
            sdf::author_spec(layer.data_mut(), dst, *spec_type, [(field.as_str(), translate(value))])?;
        }
        Edit::EraseField { field, .. } => sdf::author_field(layer.data_mut(), dst, field.as_str(), None),
        Edit::RestoreField { spec_type, field, .. } => restore_onto(layer.data_mut(), dst, *spec_type, field.as_str()),
        Edit::RemoveSpec { .. } | Edit::Relist { .. } => {}
    }
    Ok(())
}

/// Record on `data`'s spec at `path` the restoration of `field` an edit
/// recorded on a spec of kind `recorded`, where the spec there authors over
/// that kind ([`sdf::authors_over`]).
fn restore_onto(data: &mut dyn sdf::AbstractData, path: &sdf::Path, recorded: sdf::SpecType, field: &str) {
    if data
        .spec_type(path)
        .is_some_and(|held| sdf::authors_over(held, recorded))
    {
        data.restore_field(path, field);
    }
}

/// Replace the destination's spec of kind `held` at `dst` with one of
/// `kind` holding `opinions`, in the place the replaced spec had among its
/// siblings, as [`sdf::copy_spec`] replaces a spec of another kind.
fn replace_held(
    layer: &mut sdf::LayerEdit<'_>,
    dst: &sdf::Path,
    held: sdf::SpecType,
    kind: sdf::SpecType,
    opinions: Vec<(&str, vt::Value)>,
) -> Result<(), sdf::AuthoringError> {
    let place = match sdf::Slot::of(dst, held) {
        Some(slot) => slot.index(layer.data(), dst)?,
        None => None,
    };
    layer.remove_spec(dst)?;
    sdf::author_spec(layer.data_mut(), dst, kind, opinions)?;
    if let Some(place) = place {
        sdf::place_at(layer.data_mut(), dst, kind, place)?;
    }
    Ok(())
}

/// Put the entries the children field `field` of the spec at `dst` lists in
/// the relative order `order` gives them, each kept as written, the entries
/// `order` does not name after them. No-op when the field is absent.
fn reorder(
    layer: &mut sdf::LayerEdit<'_>,
    dst: &sdf::Path,
    field: &str,
    order: vt::Value,
) -> Result<(), sdf::AuthoringError> {
    let Some(key) = sdf::ChildrenKey::from_name(field) else {
        return Ok(());
    };
    let Some(held) = layer.data().try_field(dst, field)?.map(Cow::into_owned) else {
        return Ok(());
    };
    let reordered = key
        .entries(dst, &order)
        .and_then(|order| key.reordered(dst, &held, &order));
    if let Some(reordered) = reordered.filter(|reordered| *reordered != held) {
        layer.data_mut().set_field(dst, field, reordered);
    }
    Ok(())
}

/// Apply the translated removal `edit` at `dst`, by the kind of spec the
/// destination holds there: one of the removed spec's kind is removed, but
/// a variant, which is never removed. A prim's or variant's removal landing
/// on a prim or variant it does not remove erases the opinions the removed
/// spec held, each but one `authored` names at `dst`; a spec of any other
/// kind is left as it is.
fn remove_translated(
    layer: &mut sdf::LayerEdit<'_>,
    edit: &Edit,
    dst: &sdf::Path,
    authored: &HashSet<(&sdf::Path, &str)>,
) -> Result<(), sdf::AuthoringError> {
    let Edit::RemoveSpec { spec_type, fields, .. } = edit else {
        return Ok(());
    };
    let Some(held) = layer.data().spec_type(dst) else {
        return Ok(());
    };
    if held == *spec_type && held != sdf::SpecType::Variant {
        layer.remove_spec(dst)?;
        return Ok(());
    }
    if !(held.is_prim_or_variant() && spec_type.is_prim_or_variant()) {
        return Ok(());
    }
    for field in fields {
        if !authored.contains(&(dst, field.as_str())) {
            layer.data_mut().erase_field(dst, field.as_str());
        }
    }
    Ok(())
}

/// Check that every embedded path in `value` — time-sampled values included —
/// is expressible through the diff and target mappings, failing with
/// [`StageAuthoringError::OutsideEditTarget`] on the first path that is not.
/// The pure validation half of [`translate_value`], run by [`translate_diff`]
/// before any mutation.
fn validate_value(diff: &Diff, target: &EditTarget, value: &vt::Value) -> Result<(), StageAuthoringError> {
    if let vt::Value::TimeSamples(samples) = value {
        for (_, sample) in samples {
            validate_value(diff, target, sample)?;
        }
        return Ok(());
    }
    if !value.has_embedded_paths() {
        return Ok(());
    }
    let failed: std::cell::Cell<Option<sdf::Path>> = std::cell::Cell::new(None);
    value.remap_paths(|path| {
        if translate_value_path(diff, target, path).is_none() {
            failed.set(Some(path.clone()));
        }
        path.clone()
    });
    match failed.take() {
        Some(path) => Err(StageAuthoringError::OutsideEditTarget { path }),
        None => Ok(()),
    }
}

/// Translate one embedded value path — a relationship target, connection,
/// inherit, specialize, relocate endpoint, or internal reference prim path —
/// from the diff's namespace into the target layer's, or `None` when the
/// mappings cannot express it (which [`translate_diff`] rejects up front).
//
// TODO: both hops use the bare prefix maps; composition translates target
// paths through the bijection-checked `MapFunction::translate_to_target`,
// which additionally refuses shadowed results. Adopting that rule here needs
// a check that tolerates edit-target mappings first — a pair plus root
// identity shadows paths the bare map translates fine.
fn translate_value_path(diff: &Diff, target: &EditTarget, path: &sdf::Path) -> Option<sdf::Path> {
    lift_path(diff.mapping.as_ref(), path).and_then(|scene| target.map_to_spec_target_path(&scene).ok())
}

/// Translate one field value for the retargeting replay, or `None` when the
/// value is correct as-is.
///
/// Embedded namespace paths are rewritten through [`translate_value_path`];
/// every time coordinate the value holds — a sample key, and a `timecode` the
/// value or a sample carries — is re-keyed through `time_offset`, so a diff
/// replayed across a composition arc with a layer offset resolves to the stage
/// values it captured.
fn translate_value(
    value: &vt::Value,
    diff: &Diff,
    target: &EditTarget,
    time_offset: sdf::LayerOffset,
) -> Option<vt::Value> {
    let holds_paths = match value {
        vt::Value::TimeSamples(samples) => samples.iter().any(|(_, sample)| sample.has_embedded_paths()),
        other => other.has_embedded_paths(),
    };

    // Only the path rewriting recurses per sample; the retiming below reaches
    // the keys and the samples in one pass, so the recursion leaves time alone.
    let translated = holds_paths.then(|| match value {
        vt::Value::TimeSamples(samples) => vt::Value::TimeSamples(
            samples
                .iter()
                .map(|(time, sample)| {
                    let sample = translate_value(sample, diff, target, sdf::LayerOffset::IDENTITY)
                        .unwrap_or_else(|| sample.clone());
                    (*time, sample)
                })
                .collect(),
        ),
        other => other.remap_paths(|path| translate_value_path(diff, target, path).unwrap_or_else(|| path.clone())),
    });
    // TODO(perf): a translated value is cloned again to be retimed.
    time_offset
        .apply_to_value(translated.as_ref().unwrap_or(value))
        .or(translated)
}

#[cfg(test)]
pub(crate) mod tests {
    use std::cell::RefCell;
    use std::fs;
    use std::rc::Rc;

    use crate::Result;

    use super::*;
    use crate::usd::{
        CommittedChange, EditTargetArc, ObjectCoverage, ObjectsChanged, ObjectsSink, PrimPredicate, StageSink,
        Subscription, TimeCode,
    };
    use sdf::AbstractData as _;

    fn in_memory_stage() -> Result<Stage> {
        Stage::builder().in_memory("anon.usda")
    }

    /// A [`ListChange`] applies by occurrence, keeps an authored empty
    /// list, and onto the list it began from gives the list it ended with.
    #[test]
    fn list_change_counts() {
        let names = |names: &[&str]| Some(vt::Value::token_vec(names.iter().copied()));
        let field = sdf::ChildrenKey::PrimChildren.as_str();
        let rebase = |held: &[&str], from: &[&str], to: &[&str]| {
            ListChange::between(names(from).as_ref(), names(to).as_ref()).apply(field, names(held).as_ref())
        };
        assert_eq!(rebase(&["x", "a"], &["a"], &["a", "a"]), names(&["x", "a", "a"]));
        // The edit removed the second `a`, which `held` holds last.
        assert_eq!(rebase(&["a", "x", "a"], &["a", "a"], &["a"]), names(&["a", "x"]));
        assert_eq!(rebase(&["b", "a"], &["a", "b"], &[]), names(&[]));
        assert_eq!(rebase(&["a", "c"], &["a"], &["a", "b"]), names(&["a", "b", "c"]));
        for (from, to) in [
            (&["a", "b"][..], &["b", "a", "a"][..]),
            (&["a", "b", "c", "d"], &["a", "c", "b", "d", "e"]),
            (&["a", "a", "b"], &["b", "a"]),
            (&[], &["a", "a"]),
        ] {
            assert_eq!(rebase(from, from, to), names(to), "{from:?} to {to:?}");
        }
        let gone = ListChange::between(names(&["a"]).as_ref(), None);
        assert_eq!(gone.apply(field, names(&["a"]).as_ref()), None);
    }

    /// An append to a long list records the one entry it added.
    #[test]
    fn list_change_append() {
        let from: Vec<String> = (0..1000).map(|i| format!("c{i}")).collect();
        let mut to = from.clone();
        to.push("new".into());
        let value = |names: &[String]| vt::Value::token_vec(names.iter().map(String::as_str));
        let change = ListChange::between(Some(&value(&from)), Some(&value(&to)));
        assert!(change.removed.is_empty() && change.order.is_none());
        assert_eq!(
            change.added,
            [(sdf::ChildEntry::from("new"), Some((sdf::ChildEntry::from("c999"), 0)))]
        );
    }

    /// Sorting by [`owners_first`] puts a variant set before its variants,
    /// and every owner before what it lists.
    #[test]
    fn owners_sort_first() -> Result<()> {
        let mut edits = [
            ("/A{v=s}B", sdf::SpecType::Prim),
            ("/A{v=s}", sdf::SpecType::Variant),
            ("/A.r[/T]", sdf::SpecType::RelationshipTarget),
            ("/A{v=}", sdf::SpecType::VariantSet),
            ("/A.r", sdf::SpecType::Relationship),
            ("/A", sdf::SpecType::Prim),
        ]
        .map(|(path, spec_type)| Edit::RemoveSpec {
            path: sdf::path(path).expect("a valid path"),
            spec_type,
            fields: Vec::new(),
            removal: sdf::Removal::Alone,
        })
        .to_vec();
        edits.sort_by_cached_key(owners_first);
        let spelled: Vec<&str> = edits.iter().map(|edit| edit.path().as_str()).collect();
        assert_eq!(spelled, ["/A", "/A{v=}", "/A.r", "/A{v=s}", "/A{v=s}B", "/A.r[/T]"]);
        Ok(())
    }

    /// Variant scaffolding a variant edit target created, replayed through
    /// an identity edit target, lands on the prim without clearing its
    /// opinions.
    #[test]
    fn replay_variant_scaffolding() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/A")?;
        let (diffs, _sink) = capture_diffs(&a);
        let root = a.edit_target().layer_identifier().to_string();
        a.set_edit_target(EditTarget::for_local_direct_variant(root, sdf::path("/A{v=s}")?)?)?;
        a.define_prim("/A/Child")?;

        let b = in_memory_stage()?;
        b.define_prim("/A")?.set_type_name("Xform")?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert_eq!(b.prim("/A")?.type_name()?.as_deref(), Some("Xform"));
        assert!(b.prim("/A/Child")?.is_valid()?);
        Ok(())
    }

    /// Variant scaffolding replayed through another variant's edit target
    /// lands on that variant without clearing its opinions.
    #[test]
    fn replay_variant_to_variant() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/A")?;
        let (diffs, _sink) = capture_diffs(&a);
        let root = a.edit_target().layer_identifier().to_string();
        a.set_edit_target(EditTarget::for_local_direct_variant(root, sdf::path("/A{v=s}")?)?)?;
        a.define_prim("/A/Child")?;

        let b = in_memory_stage()?;
        b.define_prim("/A")?;
        let root_b = b.edit_target().layer_identifier().to_string();
        let variant = sdf::path("/A{v=t}")?;
        let references = sdf::FieldKey::References.as_str();
        let held = vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
            prim_path: sdf::path("/Elsewhere")?,
            ..Default::default()
        }]));
        b.edit_layer(&root_b, |layer| {
            sdf::PrimSpec::over(layer.data_mut(), variant.clone())?;
            layer.data_mut().set_field(&variant, references, held.clone());
            Ok(())
        })?;
        b.set_edit_target(EditTarget::for_local_direct_variant(root_b, variant.clone())?)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        let layer = b.root_layer().try_borrow()?;
        assert_eq!(layer.data().try_field(&variant, references)?.as_deref(), Some(&held));
        assert!(layer.data().has_spec(&sdf::path("/A{v=t}Child")?));
        Ok(())
    }

    /// A target spec a diff carries through a reference mapping lands at the
    /// consumer's path with every bracketed target mapped too.
    #[test]
    fn replay_lifts_every_target() -> Result<()> {
        let b = in_memory_stage()?;
        b.define_prim("/Instance")?;
        b.create_relationship("/Instance.r")?;
        let root = b.root_layer().identifier().to_string();
        b.edit_layer(&root, |layer| {
            let target = sdf::path("/Instance.r[/Instance/T]")?;
            sdf::author_spec(layer.data_mut(), &target, sdf::SpecType::RelationshipTarget, [])?;
            let attr = sdf::path("/Instance.r[/Instance/T].w")?;
            let type_name = (sdf::FieldKey::TypeName.as_str(), vt::Value::token("double"));
            sdf::author_spec(layer.data_mut(), &attr, sdf::SpecType::Attribute, [type_name])
        })?;
        let mapping = pcp::MapFunction::new(vec![(sdf::path("/Model")?, sdf::path("/Instance")?)]);
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![create(
                "/Model.r[/Model/T].w[/Model/U]",
                sdf::SpecType::Connection,
                None,
            )?],
            mapping: Some(mapping),
        };
        b.apply_diff(&diff, ApplyMode::CurrentEditTarget)?;
        let layer = b.root_layer().try_borrow()?;
        let spec = sdf::path("/Instance.r[/Instance/T].w[/Instance/U]")?;
        assert_eq!(layer.data().spec_type(&spec), Some(sdf::SpecType::Connection));
        Ok(())
    }

    /// A target spec a diff carries through a reference mapping lands at the
    /// consumer's path with its bracketed target mapped too.
    #[test]
    fn replay_lifts_embedded_target() -> Result<()> {
        let b = in_memory_stage()?;
        b.define_prim("/Instance")?;
        b.create_relationship("/Instance.r")?;
        let mapping = pcp::MapFunction::new(vec![(sdf::path("/Model")?, sdf::path("/Instance")?)]);
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![create("/Model.r[/Model/T]", sdf::SpecType::RelationshipTarget, None)?],
            mapping: Some(mapping),
        };
        b.apply_diff(&diff, ApplyMode::CurrentEditTarget)?;
        let layer = b.root_layer().try_borrow()?;
        let spec = sdf::path("/Instance.r[/Instance/T]")?;
        assert_eq!(layer.data().spec_type(&spec), Some(sdf::SpecType::RelationshipTarget));
        Ok(())
    }

    /// An [`Edit::Create`] of a spec with no fields at `path`.
    pub(crate) fn create(path: &str, spec_type: sdf::SpecType, place: Option<Place>) -> Result<Edit> {
        Ok(Edit::Create {
            path: sdf::path(path)?,
            spec_type,
            fields: Vec::new(),
            place,
            replaces: None,
            removal: None,
        })
    }

    /// An [`Edit::Create`] of a prim with no fields at `path`.
    fn prim_create(path: &str, place: Option<Place>) -> Result<Edit> {
        create(path, sdf::SpecType::Prim, place)
    }

    /// A recorded change that moved the entries of a child-name list
    /// reorders the children the destination holds, keeping one it does not
    /// name.
    #[test]
    fn child_list_reorders_destination() -> Result<()> {
        let stage = in_memory_stage()?;
        for child in ["/W/a", "/W/b", "/W/c"] {
            stage.define_prim(child)?;
        }
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![Edit::Relist {
                path: sdf::path("/W")?,
                field: sdf::ChildrenKey::PrimChildren.as_str().into(),
                change: ListChange::between(
                    Some(&vt::Value::token_vec(["a", "b"])),
                    Some(&vt::Value::token_vec(["b", "a"])),
                ),
            }],
            mapping: None,
        };
        stage.apply_diff(&diff, ApplyMode::CurrentEditTarget)?;
        assert_eq!(stage.prim("/W")?.child_names()?, ["b", "a", "c"]);
        Ok(())
    }

    fn fixture_path(relative: &str) -> String {
        format!("{}/fixtures/{relative}", env!("CARGO_MANIFEST_DIR"))
    }

    /// `forward_edits` turns a whole-spec removal into a `RemoveSpec` of its
    /// record, after the change to its owner's children field.
    #[test]
    fn forward_removal() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.define_prim("/World")?;
        stage.create_attribute("/World.size", "double")?;
        let size = sdf::path("/World.size")?;
        let (diffs, _sink) = capture_diffs(&stage);
        stage.remove_property(size.clone())?;
        let diffs = diffs.borrow();
        assert_eq!(diffs.len(), 1);
        let edits = [
            Edit::Relist {
                path: sdf::path("/World")?,
                field: sdf::ChildrenKey::PropertyChildren.as_str().into(),
                change: ListChange::between(Some(&vt::Value::token_vec(["size"])), None),
            },
            Edit::RemoveSpec {
                path: size,
                spec_type: sdf::SpecType::Attribute,
                fields: Vec::new(),
                removal: sdf::Removal::Alone,
            },
        ];
        assert_eq!(diffs[0].edits, edits);
        Ok(())
    }

    /// The forward edits capture the authored value inline: setting an
    /// attribute default yields a `SetField` operation carrying it — the source
    /// half of mirroring an edit.
    #[test]
    fn forward_set_value() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.define_prim("/World")?;
        let attr = stage.create_attribute("/World.size", "double")?;
        let (diffs, _sink) = capture_diffs(&stage);
        attr.set(2.0_f64)?;
        let size = sdf::Path::new("/World.size")?;
        let value = diffs.borrow().iter().flat_map(|d| &d.edits).find_map(|e| match e {
            Edit::SetField { path, field, value, .. } if *path == size && field == sdf::FieldKey::Default.as_str() => {
                value.clone().try_as_double()
            }
            _ => None,
        });
        assert_eq!(value, Some(2.0));
        Ok(())
    }

    /// Clearing an attribute's connections erases the connectionPaths field; the
    /// diff reports it as an `EraseField` operation so a mirror can drop its
    /// stale opinion.
    #[test]
    fn forward_field_erasure() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.define_prim("/World")?;
        stage.create_attribute("/World.target", "double")?;
        let attr = stage.create_attribute("/World.size", "double")?;
        attr.set_connections([sdf::Path::new("/World.target")?])?;
        let (diffs, _sink) = capture_diffs(&stage);
        attr.clear_connections()?;
        // Field name erased on /World.size, captured from the diff's edits.
        let size = sdf::Path::new("/World.size")?;
        let erased = diffs
            .borrow()
            .iter()
            .flat_map(|d| &d.edits)
            .any(|e| matches!(e, Edit::EraseField { path, field } if *path == size && field == "connectionPaths"));
        assert!(erased);
        Ok(())
    }

    /// One change entry as a test compares it: the path, its flags and the
    /// fields C++ reports changed.
    type Row = (sdf::Path, sdf::ChangeFlags, Vec<String>);

    /// Install a sink on `stage` that records every change entry each
    /// committed layer edit reports, while the returned subscription lives.
    fn capture_rows(stage: &Stage) -> (Rc<RefCell<Vec<Row>>>, Subscription) {
        struct Rows(Rc<RefCell<Vec<Row>>>);
        impl StageSink for Rows {
            fn before_commit(&self, _: &Stage, change: &PendingChange<'_>) {
                let rows = change.change_list.entries().iter().map(|(path, entry)| {
                    let fields = entry.reported_fields().map(|field| field.as_str().to_owned()).collect();
                    (path.clone(), entry.flags, fields)
                });
                self.0.borrow_mut().extend(rows);
            }
        }
        let rows = Rc::new(RefCell::new(Vec::new()));
        let sink = stage.add_sink(Rows(rows.clone())).expect("a sink");
        (rows, sink)
    }

    /// A stage holding `/World` with children `A` and `B` and properties
    /// `p` and `q`, with `documentation` authored as `doc` where given.
    fn restorable(doc: Option<&str>) -> Result<Stage> {
        let stage = in_memory_stage()?;
        let world = stage.define_prim("/World")?;
        stage.define_prim("/World/A")?;
        stage.define_prim("/World/B")?;
        stage.create_attribute("/World.p", "float")?;
        stage.create_attribute("/World.q", "float")?;
        if let Some(doc) = doc {
            world.set_metadata(sdf::FieldKey::Documentation.as_str(), vt::Value::String(doc.into()))?;
        }
        Ok(stage)
    }

    /// A field a write changes and the edit puts back is a
    /// [`RestoreField`](Edit::RestoreField) of its spec, as is a children
    /// list a write permutes and puts back, and a replay of it reports the
    /// change entries the edit reported and leaves what the mirror holds:
    /// `documentation`, `primOrder` (which travels with the `primChildren`
    /// it reorders), a permuted `primChildren`, a `propertyOrder` (whose
    /// reorder C++ reports alone, and which travels as the
    /// `propertyChildren` it reorders), a permuted `propertyChildren`, and a
    /// root's `framesPerSecond`, whose `timeCodesPerSecond` C++ reports
    /// beside it.
    #[test]
    fn restorations_replay() -> Result<()> {
        let world = sdf::path("/World")?;
        let root = sdf::Path::abs_root();
        let names = |names: &[&str]| vt::Value::token_vec(names.iter().copied());
        type Draft = Box<dyn Fn(&mut dyn sdf::AbstractData, &sdf::Path)>;
        let cases: Vec<(Draft, (&sdf::Path, &[&str]))> = vec![
            (
                Box::new(|data, path| {
                    data.set_field(path, "documentation", vt::Value::String("draft".into()));
                    data.erase_field(path, "documentation");
                }),
                (&world, &["documentation"]),
            ),
            (
                Box::new(move |data, path| {
                    data.set_field(path, "primOrder", names(&["B", "A"]));
                    data.erase_field(path, "primOrder");
                }),
                (&world, &["primOrder", "primChildren"]),
            ),
            (
                Box::new(move |data, path| {
                    data.set_field(path, "primChildren", names(&["B", "A"]));
                    data.set_field(path, "primChildren", names(&["A", "B"]));
                }),
                (&world, &["primChildren"]),
            ),
            (
                Box::new(move |data, path| {
                    data.set_field(path, "propertyOrder", names(&["q", "p"]));
                    data.erase_field(path, "propertyOrder");
                }),
                (&world, &["propertyChildren"]),
            ),
            (
                Box::new(move |data, path| {
                    data.set_field(path, "propertyChildren", names(&["q", "p"]));
                    data.set_field(path, "propertyChildren", names(&["p", "q"]));
                }),
                (&world, &["propertyChildren"]),
            ),
            (
                Box::new(|data, path| {
                    data.set_field(path, "framesPerSecond", vt::Value::Double(12.0));
                    data.erase_field(path, "framesPerSecond");
                }),
                (&root, &["framesPerSecond"]),
            ),
        ];
        for (draft, (path, fields)) in &cases {
            let field = fields[0];
            let stage = restorable(None)?;
            let identifier = stage.root_layer().identifier().to_string();
            let (diffs, _diff_sink) = capture_diffs(&stage);
            let (heard, _row_sink) = capture_rows(&stage);
            stage.edit_layer(&identifier, |layer| {
                draft(layer.data_mut(), path);
                Ok(())
            })?;
            let diffs = diffs.take();
            let edits: Vec<&Edit> = diffs.iter().flat_map(|diff| &diff.edits).collect();
            let spec_type = stage.root_layer().borrow().data().spec_type(path).expect("a spec");
            let restores: Vec<Edit> = fields
                .iter()
                .map(|field| Edit::RestoreField {
                    path: (*path).clone(),
                    spec_type,
                    field: tf::Token::from(*field),
                })
                .collect();
            assert_eq!(edits, restores.iter().collect::<Vec<_>>(), "{field}");
            let heard = heard.take();
            assert!(!heard.is_empty(), "{field}");
            for exact in [true, false] {
                let mirror = restorable(Some("held"))?;
                let identifier = mirror.root_layer().identifier().to_string();
                let (mirrored, _sink) = capture_rows(&mirror);
                let mode = match exact {
                    true => ApplyMode::ExactLayer(&identifier),
                    false => ApplyMode::CurrentEditTarget,
                };
                for diff in &diffs {
                    mirror.apply_diff(diff, mode)?;
                }
                assert_eq!(mirrored.take(), heard, "{field}, exact: {exact}");
                let layer = mirror.root_layer();
                let guard = layer.borrow();
                let read = |field: &str| guard.data().try_field(&world, field).map(|v| v.map(Cow::into_owned));
                let doc = sdf::FieldKey::Documentation.as_str();
                assert_eq!(
                    read(doc)?,
                    Some(vt::Value::String("held".into())),
                    "{field}, exact: {exact}"
                );
                assert_eq!(read("primChildren")?, Some(names(&["A", "B"])));
            }
        }
        Ok(())
    }

    /// Replay `diffs` onto `mirror` through its edit target, returning the
    /// rows the mirror reports.
    fn mirrored(mirror: &Stage, diffs: &[Diff]) -> Result<Vec<Row>> {
        let (rows, _sink) = capture_rows(mirror);
        for diff in diffs {
            mirror.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        Ok(rows.take())
    }

    /// A spec an edit creates reports on a mirror the edit's diff creates it
    /// on what it reported on the stage the edit was made on: whose children
    /// a write permutes and puts back, or on which the edit puts fields back,
    /// a `primOrder` among them.
    #[test]
    fn created_restorations_replay() -> Result<()> {
        let x = sdf::path("/X")?;
        let names = |names: &[&str]| vt::Value::token_vec(names.iter().copied());
        type Draft = Box<dyn Fn(&mut dyn sdf::AbstractData, &sdf::Path)>;
        let drafts: Vec<(&str, Draft)> = vec![
            (
                "permuted",
                Box::new(move |data, x| {
                    data.set_field(x, "primChildren", names(&["B", "A"]));
                    data.set_field(x, "primChildren", names(&["A", "B"]));
                }),
            ),
            (
                "restored",
                Box::new(move |data, x| {
                    data.set_field(x, "documentation", vt::Value::String("draft".into()));
                    data.erase_field(x, "documentation");
                    data.set_field(x, "primOrder", names(&["B", "A"]));
                    data.erase_field(x, "primOrder");
                }),
            ),
        ];
        for (name, draft) in &drafts {
            let stage = in_memory_stage()?;
            let identifier = stage.root_layer().identifier().to_string();
            let (diffs, _diff_sink) = capture_diffs(&stage);
            let (heard, _row_sink) = capture_rows(&stage);
            stage.edit_layer(&identifier, |layer| {
                let data = layer.data_mut();
                sdf::PrimSpec::new(data, x.append_child("A")?, sdf::Specifier::Def, "")?;
                sdf::PrimSpec::new(data, x.append_child("B")?, sdf::Specifier::Def, "")?;
                draft(data, &x);
                Ok(())
            })?;
            let heard = heard.take();
            assert!(
                heard
                    .iter()
                    .any(|(path, flags, _)| *path == x && flags.contains(sdf::ChangeFlags::REORDER_CHILDREN)),
                "{name}: {heard:?}"
            );
            assert_eq!(mirrored(&in_memory_stage()?, &diffs.borrow())?, heard, "{name}");
        }
        Ok(())
    }

    /// A spec an edit replaces with one of another kind, on which it sets
    /// and erases a field the replaced spec held, reports on a mirror
    /// holding the replaced spec what it reported on the stage the edit was
    /// made on.
    #[test]
    fn replaced_restorations_replay() -> Result<()> {
        let r = sdf::path("/P.r")?;
        let doc = sdf::FieldKey::Documentation.as_str();
        let seeded = || -> Result<Stage> {
            let stage = in_memory_stage()?;
            stage.define_prim("/P")?;
            stage.create_relationship("/P.r")?;
            let identifier = stage.root_layer().identifier().to_string();
            stage.edit_layer(&identifier, |layer| {
                layer.data_mut().set_field(&r, doc, vt::Value::String("old".into()));
                Ok::<_, sdf::AuthoringError>(())
            })?;
            Ok(stage)
        };
        let stage = seeded()?;
        let identifier = stage.root_layer().identifier().to_string();
        let (diffs, _diff_sink) = capture_diffs(&stage);
        let (heard, _row_sink) = capture_rows(&stage);
        stage.edit_layer(&identifier, |layer| {
            let data = layer.data_mut();
            data.create_spec(r.clone(), sdf::SpecType::Attribute);
            data.set_field(&r, "typeName", vt::Value::Token(tf::Token::from("float")));
            data.set_field(&r, doc, vt::Value::String("draft".into()));
            data.erase_field(&r, doc);
            Ok::<_, sdf::AuthoringError>(())
        })?;
        let heard = heard.take();
        assert_eq!(mirrored(&seeded()?, &diffs.borrow())?, heard);
        Ok(())
    }

    /// A composed row: the stage path, its coverage and the fields changed
    /// there.
    type Composed = (sdf::Path, Option<ObjectCoverage>, Vec<String>);

    /// Install a sink on `stage` that records the rows each objects notice
    /// reports, while the returned subscription lives.
    fn capture_composed(stage: &Stage) -> Result<(Rc<RefCell<Vec<Composed>>>, Subscription)> {
        let rows: Rc<RefCell<Vec<Composed>>> = Rc::default();
        let sink = {
            let rows = Rc::clone(&rows);
            stage.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
                rows.borrow_mut().extend(change.objects.iter().map(|row| {
                    let fields = row.changed_fields().map(|field| field.as_str().to_owned()).collect();
                    (row.path().clone(), row.coverage(), fields)
                }));
            }))?
        };
        Ok((rows, sink))
    }

    /// A spec an edit creates or replaces composes, on a mirror replaying
    /// the edit's diff exactly, the notice it composed on the stage the edit
    /// was made on: a `def` set to `over`, its fallback, a variant removed
    /// with a `kind` and added again with a `primOrder`, and a root replaced
    /// with a `framesPerSecond`, whose diff restores no `timeCodesPerSecond`.
    #[test]
    fn made_restorations_exact() -> Result<()> {
        const CONTENT: &str = "#usda 1.0\ndef \"A\" (\n    variants = { string v = \"x\" }\n    \
                               prepend variantSets = \"v\"\n) {\n    variantSet \"v\" = {\n        \
                               \"x\" {\n        }\n        \"y\" {\n            def \"Y1\" {\n            \
                               }\n        }\n    }\n}\n";
        type Authored = Result<(), sdf::AuthoringError>;
        type Draft = fn(&mut sdf::LayerEdit<'_>) -> Authored;
        /// Writes a `kind` on the unselected variant `/A{v=y}`.
        fn kind(e: &mut sdf::LayerEdit<'_>) -> Authored {
            let kind = vt::Value::Token(tf::Token::from("group"));
            e.data_mut()
                .set_field(&sdf::path("/A{v=y}")?, sdf::FieldKey::Kind.as_str(), kind);
            Ok(())
        }
        /// Writes a `primOrder` on `/A{v=y}`.
        fn order(e: &mut sdf::LayerEdit<'_>) -> Authored {
            let order = vt::Value::token_vec(["Y1"]);
            e.data_mut()
                .set_field(&sdf::path("/A{v=y}")?, sdf::FieldKey::PrimOrder.as_str(), order);
            Ok(())
        }
        /// Removes `/A{v=y}` and adds it again, empty.
        fn readd(e: &mut sdf::LayerEdit<'_>) -> Authored {
            e.remove_spec(&sdf::path("/A{v=y}")?)?;
            e.prim_mut("/A")?.expect("/A is authored").add_variant("v", "y")?;
            Ok(())
        }
        let drafts: [(&str, Draft); 8] = [
            ("fallback", |e| {
                let x = sdf::path("/X")?;
                sdf::PrimSpec::new(e.data_mut(), x.clone(), sdf::Specifier::Def, "")?;
                let over = vt::Value::Specifier(sdf::Specifier::Over);
                e.data_mut().set_field(&x, sdf::FieldKey::Specifier.as_str(), over);
                Ok(())
            }),
            ("kind, re-add, order", |e| {
                kind(e)?;
                readd(e)?;
                order(e)
            }),
            ("order, re-add, kind", |e| {
                order(e)?;
                readd(e)?;
                kind(e)
            }),
            ("kind, re-add", |e| {
                kind(e)?;
                readd(e)
            }),
            ("re-add, kind", |e| {
                readd(e)?;
                kind(e)
            }),
            ("order, re-add", |e| {
                order(e)?;
                readd(e)
            }),
            ("kind, re-add twice, kind", |e| {
                kind(e)?;
                readd(e)?;
                readd(e)?;
                kind(e)
            }),
            ("rate", |e| {
                let root = sdf::Path::abs_root();
                e.data_mut().create_spec(root.clone(), sdf::SpecType::PseudoRoot);
                let fps = vt::Value::Double(30.0);
                e.data_mut()
                    .set_field(&root, sdf::FieldKey::FramesPerSecond.as_str(), fps);
                Ok(())
            }),
        ];
        let dir = tempfile::tempdir()?;
        let file = dir.path().join("root.usda");
        fs::write(&file, CONTENT)?;
        let file = file.to_str().expect("utf-8 path");
        let open = || -> Result<Stage> {
            let stage = Stage::builder().registry(sdf::LayerRegistry::default()).open(file)?;
            stage.traverse(PrimPredicate::DEFAULT, |_| {})?;
            Ok(stage)
        };
        let tcps = sdf::FieldKey::TimeCodesPerSecond.as_str();
        for (name, draft) in drafts {
            let stage = open()?;
            let identifier = stage.root_layer().identifier().to_string();
            let (diffs, _diff_sink) = capture_diffs(&stage);
            let (heard, _row_sink) = capture_composed(&stage)?;
            stage.edit_layer(&identifier, draft)?;
            let heard = heard.take();
            let diffs = diffs.take();
            let mut edits = diffs.iter().flat_map(|diff| &diff.edits);
            let restored = |edit: &Edit| matches!(edit, Edit::RestoreField { field, .. } if field.as_str() == tcps);
            assert!(!edits.any(restored), "{name}: {diffs:?}");
            let mirror = open()?;
            let (rows, _mirror_sink) = capture_composed(&mirror)?;
            let target = mirror.root_layer().identifier().to_string();
            for diff in &diffs {
                mirror.apply_diff(diff, ApplyMode::ExactLayer(&target))?;
            }
            assert_eq!(rows.take(), heard, "{name}");
        }
        Ok(())
    }

    /// A reorder an edit raised reorders a mirror that already holds the
    /// `primOrder` the edit wrote, which reorders nothing there: a
    /// `primOrder` kept, written in one overlay or through a nested one, or
    /// beside a children list a write permuted and put back.
    #[test]
    fn kept_order_reorders() -> Result<()> {
        let world = sdf::path("/World")?;
        let names = |names: &[&str]| vt::Value::token_vec(names.iter().copied());
        type Draft<'a> = Box<dyn Fn(&mut dyn sdf::AbstractData) + 'a>;
        let world_ref = &world;
        let order = move |data: &mut dyn sdf::AbstractData| {
            data.set_field(world_ref, "primOrder", names(&["B", "A"]));
        };
        let drafts: Vec<(&str, Draft<'_>)> = vec![
            ("kept", Box::new(order)),
            (
                "nested",
                Box::new(move |data| {
                    let mut overlay = sdf::CowData::new(data);
                    order(&mut overlay);
                    overlay.commit();
                }),
            ),
            (
                "permuted",
                Box::new(move |data| {
                    data.set_field(world_ref, "primChildren", names(&["B", "A"]));
                    data.set_field(world_ref, "primChildren", names(&["A", "B"]));
                    order(data);
                }),
            ),
        ];
        for (name, draft) in &drafts {
            let stage = restorable(None)?;
            let identifier = stage.root_layer().identifier().to_string();
            let (diffs, _diff_sink) = capture_diffs(&stage);
            stage.edit_layer(&identifier, |layer| {
                draft(layer.data_mut());
                Ok(())
            })?;
            let mirror = restorable(None)?;
            mirror.prim("/World")?.set_metadata("primOrder", names(&["B", "A"]))?;
            let rows = mirrored(&mirror, &diffs.borrow())?;
            let reordered = rows
                .iter()
                .any(|(path, flags, _)| *path == world && flags.contains(sdf::ChangeFlags::REORDER_CHILDREN));
            assert!(reordered, "{name}: {rows:?}");
        }
        Ok(())
    }

    /// A required field a write changes and puts back as its fallback,
    /// which the base did not store, changes its storage and is a
    /// restoration too: a replay reports the change the edit reported.
    #[test]
    fn restoration_beside_storage() -> Result<()> {
        let path = sdf::path("/World/A")?;
        let specifier = sdf::FieldKey::Specifier.as_str();
        let unstored = || -> Result<Stage> {
            let stage = restorable(None)?;
            let identifier = stage.root_layer().identifier().to_string();
            stage.edit_layer(&identifier, |layer| {
                layer.data_mut().erase_field(&path, specifier);
                Ok(())
            })?;
            Ok(stage)
        };
        let stage = unstored()?;
        let identifier = stage.root_layer().identifier().to_string();
        let (diffs, _diff_sink) = capture_diffs(&stage);
        let (heard, _row_sink) = capture_rows(&stage);
        stage.edit_layer(&identifier, |layer| {
            let data = layer.data_mut();
            data.set_field(&path, specifier, vt::Value::Specifier(sdf::Specifier::Def));
            data.set_field(&path, specifier, vt::Value::Specifier(sdf::Specifier::Over));
            Ok(())
        })?;
        let heard = heard.take();
        assert!(
            heard
                .iter()
                .any(|(at, _, fields)| *at == path && fields.iter().any(|f| f == specifier)),
            "{heard:?}"
        );
        let mirror = unstored()?;
        let mirror_identifier = mirror.root_layer().identifier().to_string();
        let (mirrored, _sink) = capture_rows(&mirror);
        for diff in diffs.borrow().iter() {
            mirror.apply_diff(diff, ApplyMode::ExactLayer(&mirror_identifier))?;
        }
        assert_eq!(mirrored.take(), heard);
        Ok(())
    }

    /// A children list a write permuted and put back keeps its restoration
    /// when a nested overlay later commits a write to the same spec, which
    /// closes the spec's change entry.
    #[test]
    fn restored_permutation_nested() -> Result<()> {
        let world = sdf::path("/World")?;
        let names = |names: &[&str]| vt::Value::token_vec(names.iter().copied());
        let stage = restorable(None)?;
        let identifier = stage.root_layer().identifier().to_string();
        let (diffs, _diff_sink) = capture_diffs(&stage);
        stage.edit_layer(&identifier, |layer| {
            let data = layer.data_mut();
            data.set_field(&world, "primChildren", names(&["B", "A"]));
            data.set_field(&world, "primChildren", names(&["A", "B"]));
            let mut nested = sdf::CowData::new(&mut *data);
            nested.set_field(&world, "comment", vt::Value::String("c".into()));
            nested.commit();
            Ok(())
        })?;
        let edits: Vec<Edit> = diffs.take().into_iter().flat_map(|diff| diff.edits).collect();
        let restore = Edit::RestoreField {
            path: world.clone(),
            spec_type: sdf::SpecType::Prim,
            field: tf::Token::from("primChildren"),
        };
        assert!(edits.contains(&restore), "{edits:?}");
        Ok(())
    }

    /// A retargeting replay leaves a restoration at a path its edit target
    /// cannot express, as it carries no opinion, and applies the rest of the
    /// diff.
    #[test]
    fn restoration_outside_target() -> Result<()> {
        let a = Stage::open(fixture_path("ref_external.usda"))?;
        let (diffs, _sink) = capture_diffs(&a);
        let identifier = a.root_layer().identifier().to_string();
        let root = sdf::Path::abs_root();
        a.edit_layer(&identifier, |layer| {
            let data = layer.data_mut();
            data.set_field(&root, "framesPerSecond", vt::Value::Double(12.0));
            data.erase_field(&root, "framesPerSecond");
            Ok(())
        })?;
        a.define_prim("/World/MyPrim/added")?;

        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let _ctx = b.edit_context(target)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert!(b.prim("/World/MyPrim/added")?.is_valid()?);
        Ok(())
    }

    /// A restoration lands only on a spec of its kind, a prim's on a prim
    /// or variant: every replay leaves one whose spec the layer does not
    /// hold, or holds as another kind, and reports nothing for it.
    #[test]
    fn restoration_kinds() -> Result<()> {
        let diff = |path: &str, spec_type| -> Result<Diff> {
            Ok(Diff {
                layer: sdf::LayerKey::default(),
                edits: vec![Edit::RestoreField {
                    path: sdf::path(path)?,
                    spec_type,
                    field: tf::Token::from("documentation"),
                }],
                mapping: None,
            })
        };
        let stage = restorable(None)?;
        let identifier = stage.root_layer().identifier().to_string();
        let (heard, _sink) = capture_rows(&stage);
        for mode in [ApplyMode::ExactLayer(&identifier), ApplyMode::CurrentEditTarget] {
            stage.apply_diff(&diff("/Missing", sdf::SpecType::Prim)?, mode)?;
            stage.apply_diff(&diff("/World.p", sdf::SpecType::Relationship)?, mode)?;
        }
        assert!(!stage.root_layer().borrow().data().has_spec(&sdf::path("/Missing")?));
        assert!(heard.take().is_empty());
        Ok(())
    }

    /// Install a sink on `stage` that derives a forward [`Diff`] from every
    /// committed edit, collecting them for a mirror to replay, while the
    /// returned subscription lives.
    fn capture_diffs(stage: &Stage) -> (Rc<RefCell<Vec<Diff>>>, Subscription) {
        /// Derives each layer's forward edits as the edit is pending, and
        /// pairs them with the layers by identifier as it commits.
        struct Captures {
            pending: RefCell<Vec<(String, Vec<Edit>)>>,
            diffs: Rc<RefCell<Vec<Diff>>>,
        }
        impl StageSink for Captures {
            fn before_commit(&self, _: &Stage, change: &PendingChange<'_>) {
                let edits = forward_edits(change).expect("the forward edits");
                self.pending
                    .borrow_mut()
                    .push((change.layer_identifier.to_owned(), edits));
            }

            fn after_commit(&self, _: &Stage, change: &CommittedChange<'_>) {
                let pending = self.pending.take();
                let mapping = change.provenance.mapping();
                for (key, _) in change.layer_changes {
                    let edits = pending.iter().find(|(layer, _)| *layer == key.identifier);
                    if let Some((_, edits)) = edits.filter(|(_, edits)| !edits.is_empty()) {
                        self.diffs.borrow_mut().push(Diff {
                            layer: key.clone(),
                            edits: edits.clone(),
                            mapping: mapping.cloned(),
                        });
                    }
                }
            }
        }
        let diffs: Rc<RefCell<Vec<Diff>>> = Rc::new(RefCell::new(Vec::new()));
        let sink = stage
            .add_sink(Captures {
                pending: RefCell::default(),
                diffs: diffs.clone(),
            })
            .unwrap();
        (diffs, sink)
    }

    /// Replaying every diff a listener captures from stage A onto stage B
    /// reconstructs A's edited subtree — the round trip through
    /// `forward_diff` / `apply_diff`.
    #[test]
    fn apply_diff_roundtrip() -> Result<()> {
        let a = in_memory_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/World")?.set_type_name("Xform")?;
        a.define_prim("/World/Mesh")?.set_type_name("Mesh")?;
        a.create_attribute("/World/Mesh.size", "double")?.set(2.0_f64)?;

        let b = in_memory_stage()?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert_eq!(b.prim("/World")?.child_names()?, vec![tf::Token::new("Mesh")]);
        assert_eq!(b.prim("/World")?.type_name()?.as_deref(), Some("Xform"));
        assert_eq!(b.attribute("/World/Mesh.size")?.get::<f64>()?, Some(2.0));
        Ok(())
    }

    /// A diff carries deletions as `RemoveSpec` and `EraseField` operations —
    /// and `apply_diff` replays them so stage B drops the prim and the
    /// connections, matching A.
    #[test]
    fn apply_diff_removal() -> Result<()> {
        let a = in_memory_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/World")?;
        a.define_prim("/World/Doomed")?;
        a.define_prim("/World/Target")?;
        let attr = a.create_attribute("/World.size", "double")?;
        attr.set_connections([sdf::Path::new("/World/Target.size")?])?;
        assert!(a.remove_prim("/World/Doomed")?);
        attr.clear_connections()?;

        // The deletions surface in the captured diffs as removal and erasure
        // operations.
        let edits: Vec<Edit> = diffs.borrow().iter().flat_map(|d| d.edits.clone()).collect();
        let doomed = sdf::path("/World/Doomed")?;
        assert!(
            edits
                .iter()
                .any(|e| matches!(e, Edit::RemoveSpec { path, .. } if *path == doomed))
        );
        let size = sdf::path("/World.size")?;
        assert!(
            edits
                .iter()
                .any(|e| matches!(e, Edit::EraseField { path, .. } if *path == size))
        );

        let b = in_memory_stage()?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert!(!b.prim("/World/Doomed")?.is_valid()?);
        assert!(b.prim("/World/Target")?.is_valid()?);
        assert!(b.attribute(&sdf::path("/World.size")?)?.connections()?.is_empty());
        Ok(())
    }

    /// A stage-namespace diff replayed through a variant edit target lands inside
    /// the variant: child specs gain the `{set=sel}` segment, the variant-owning
    /// prim's own opinions land on the variant spec, and connection paths stay
    /// free of variant selections.
    #[test]
    fn apply_diff_into_variant() -> Result<()> {
        let a = in_memory_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Prim")?.set_type_name("Xform")?;
        a.define_prim("/Prim/child")?;
        a.create_attribute("/Prim/child.out", "double")?
            .set_connections(["/Prim/other.in"])?;

        let b = in_memory_stage()?;
        let root = b.edit_target().layer_identifier().to_string();
        b.set_edit_target(EditTarget::for_local_direct_variant(
            root,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }

        let layer = b.root_layer().try_borrow()?;
        let data = layer.data();
        assert_eq!(
            data.spec_type(&sdf::path("/Prim{set=sel}child")?),
            Some(sdf::SpecType::Prim)
        );
        assert_eq!(
            data.spec_type(&sdf::path("/Prim{set=sel}child.out")?),
            Some(sdf::SpecType::Attribute)
        );
        assert!(!data.has_spec(&sdf::path("/Prim/child")?));
        // The variant-owning prim's own opinion routed onto the variant spec.
        let type_name = data
            .try_field(&sdf::path("/Prim{set=sel}")?, sdf::FieldKey::TypeName.as_str())?
            .expect("typeName authored on the variant spec")
            .into_owned()
            .try_as_token()
            .expect("typeName is a token");
        assert_eq!(type_name.as_str(), "Xform");
        // Connection target paths never carry variant selections.
        let connections = data
            .try_field(
                &sdf::path("/Prim{set=sel}child.out")?,
                sdf::FieldKey::ConnectionPaths.as_str(),
            )?
            .expect("connections authored")
            .into_owned()
            .try_as_path_list_op()
            .expect("connections are a path list op");
        assert_eq!(connections.explicit_items(), vec![sdf::path("/Prim/other.in")?]);
        Ok(())
    }

    /// A stage-namespace diff replayed through a reference arc target lands in the
    /// referenced layer's namespace — and composes back through the arc — with
    /// embedded connection paths translated into the arc source.
    #[test]
    fn apply_diff_into_reference_arc() -> Result<()> {
        let a = Stage::open(fixture_path("ref_external.usda"))?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/World/MyPrim/added")?;
        a.create_attribute("/World/MyPrim/added.out", "double")?
            .set_connections(["/World/MyPrim/Child.in"])?;

        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let _ctx = b.edit_context(target)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }

        // The specs landed at the arc-source paths in the referenced layer, not in
        // the root layer, and compose back through the reference.
        assert!(
            !b.root_layer()
                .borrow()
                .data()
                .has_spec(&sdf::path("/World/MyPrim/added")?)
        );
        assert!(b.prim("/World/MyPrim/added")?.is_valid()?);
        assert_eq!(
            b.attribute(&sdf::path("/World/MyPrim/added.out")?)?.connections()?,
            vec![sdf::path("/World/MyPrim/Child.in")?]
        );
        Ok(())
    }

    /// A creation keeps its place when an earlier edit in the diff already
    /// materialized its spec as an ancestor.
    #[test]
    fn apply_diff_place_ancestor() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.define_prim("/a")?;
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![prim_create("/W/child", None)?, prim_create("/W", Some(Place::First))?],
            mapping: None,
        };
        stage.apply_diff(&diff, ApplyMode::CurrentEditTarget)?;
        assert_eq!(stage.root_prims()?, ["W", "a"]);
        Ok(())
    }

    /// A property created over one of the other kind takes its recorded place,
    /// since the replacement registers its name again.
    #[test]
    fn apply_diff_place_kind_swap() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.define_prim("/P")?;
        for name in ["/P.a", "/P.b", "/P.d"] {
            stage.create_attribute(name, "double")?;
        }
        let root = stage.root_layer().identifier().to_string();
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![create(
                "/P.b",
                sdf::SpecType::Relationship,
                Some(Place::After("a".into())),
            )?],
            mapping: None,
        };
        stage.apply_diff(&diff, ApplyMode::ExactLayer(&root))?;
        let props = |stage: &Stage| -> Result<Vec<tf::Token>> {
            let layer = stage.root_layer();
            let props = layer.borrow().prim("/P")?.expect("a prim").property_children();
            Ok(props.expect("properties"))
        };
        assert_eq!(props(&stage)?, ["a", "b", "d"]);

        // One with no place keeps the place the destination gave it.
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![Edit::Create {
                path: sdf::path("/P.b")?,
                spec_type: sdf::SpecType::Attribute,
                fields: vec![FieldValue {
                    field: sdf::FieldKey::TypeName.as_str().into(),
                    value: vt::Value::token("double"),
                }],
                place: None,
                replaces: None,
                removal: None,
            }],
            mapping: None,
        };
        stage.apply_diff(&diff, ApplyMode::ExactLayer(&root))?;
        assert_eq!(props(&stage)?, ["a", "b", "d"]);
        Ok(())
    }

    /// Created specs keep their place through a reference arc target, and a
    /// place after a sibling the target cannot express is dropped.
    #[test]
    fn apply_diff_place_through_reference() -> Result<()> {
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![
                prim_create("/World/MyPrim/later", Some(Place::After("Child".into())))?,
                prim_create("/World/MyPrim/added", Some(Place::First))?,
                prim_create("/World/MyPrim", Some(Place::After("Other".into())))?,
            ],
            mapping: None,
        };
        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let _ctx = b.edit_context(target)?;
        b.apply_diff(&diff, ApplyMode::CurrentEditTarget)?;
        assert_eq!(b.prim("/World/MyPrim")?.child_names()?, ["added", "Child", "later"]);
        Ok(())
    }

    /// A diff authored through a variant edit target carries that target's
    /// mapping; replaying it through a different variant target lifts the paths
    /// out of the producer's variant and lands them in the consumer's.
    #[test]
    fn apply_diff_lifts_variant_diff() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/Prim")?;
        let root_a = a.edit_target().layer_identifier().to_string();
        a.set_edit_target(EditTarget::for_local_direct_variant(
            root_a,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_typed_prim("/Prim/child", "Scope")?;

        let b = in_memory_stage()?;
        let root_b = b.edit_target().layer_identifier().to_string();
        b.set_edit_target(EditTarget::for_local_direct_variant(
            root_b,
            sdf::path("/Prim{mirror=m}")?,
        )?)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }

        let layer = b.root_layer().try_borrow()?;
        let data = layer.data();
        assert_eq!(
            data.spec_type(&sdf::path("/Prim{mirror=m}child")?),
            Some(sdf::SpecType::Prim)
        );
        assert!(!data.has_spec(&sdf::path("/Prim{set=sel}child")?));
        let type_name = data
            .try_field(&sdf::path("/Prim{mirror=m}child")?, sdf::FieldKey::TypeName.as_str())?
            .expect("typeName carried into the consumer's variant")
            .into_owned()
            .try_as_token()
            .expect("typeName is a token");
        assert_eq!(type_name.as_str(), "Scope");
        Ok(())
    }

    /// A diff survives transfer between processes: the operations decompose
    /// into plain paths, tokens, and values, and the mapping into its path
    /// pairs, root-identity flag, and time offset — the rebuilt diff replays
    /// identically on the consumer.
    #[test]
    fn apply_diff_transferred() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/Prim")?;
        let root_a = a.edit_target().layer_identifier().to_string();
        a.set_edit_target(EditTarget::for_local_direct_variant(
            root_a,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_typed_prim("/Prim/child", "Scope")?;

        // Encode: nothing in the diff is process-local. Paths and field names
        // are strings, the mapping decomposes into path pairs, the
        // root-identity flag, and a time offset; the field values are cloned
        // in place of a wire codec.
        let mut wire = Vec::new();
        for diff in diffs.borrow().iter() {
            let mapping = diff.mapping.as_ref().map(|m| {
                let pairs: Vec<(String, String)> = m
                    .path_pairs()
                    .iter()
                    .map(|(s, t)| (s.as_str().to_owned(), t.as_str().to_owned()))
                    .collect();
                (pairs, m.has_root_identity(), m.time_offset())
            });
            wire.push((diff.edits.clone(), mapping));
        }

        // Decode on the "remote" side and replay through its own edit target.
        let b = in_memory_stage()?;
        let root_b = b.edit_target().layer_identifier().to_string();
        b.set_edit_target(EditTarget::for_local_direct_variant(
            root_b,
            sdf::path("/Prim{mirror=m}")?,
        )?)?;
        for (edits, mapping) in &wire {
            let mapping = match mapping {
                Some((pairs, root_identity, offset)) => {
                    let pairs = pairs
                        .iter()
                        .map(|(s, t)| Ok((sdf::path(s)?, sdf::path(t)?)))
                        .collect::<Result<Vec<_>>>()?;
                    let mut mapping = pcp::MapFunction::new(pairs);
                    if *root_identity {
                        mapping = mapping.with_root_identity();
                    }
                    Some(mapping.with_time_offset(*offset))
                }
                None => None,
            };
            b.apply_diff(
                &Diff {
                    layer: sdf::LayerKey::default(),
                    edits: edits.clone(),
                    mapping,
                },
                ApplyMode::CurrentEditTarget,
            )?;
        }

        let data_b = b.root_layer().try_borrow()?;
        assert_eq!(
            data_b.data().spec_type(&sdf::path("/Prim{mirror=m}child")?),
            Some(sdf::SpecType::Prim)
        );
        Ok(())
    }

    /// `ExactLayer` mode replicates a variant-produced diff verbatim onto the
    /// named layer — the exact same-layer mirror, variant scaffolding included —
    /// regardless of the consuming stage's edit target.
    #[test]
    fn apply_diff_exact_layer() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/Prim")?;
        let root = a.edit_target().layer_identifier().to_string();
        a.set_edit_target(EditTarget::for_local_direct_variant(
            root,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Prim/child")?;

        // The exact mirror replays onto the base the producer edited.
        let b = in_memory_stage()?;
        b.define_prim("/Prim")?;
        let root_b = b.root_layer().identifier().to_string();
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::ExactLayer(&root_b))?;
        }
        assert!(b.root_layer().prim("/Prim{set=sel}child")?.is_some());
        // A layer the stage does not hold is refused, not silently substituted.
        assert!(matches!(
            b.apply_diff(&diffs.borrow()[0], ApplyMode::ExactLayer("not-a-layer.usda")),
            Err(StageAuthoringError::LayerNotFound { .. })
        ));
        Ok(())
    }

    /// A diff path the consuming arc target cannot reach refuses up front, before
    /// any spec is authored.
    #[test]
    fn apply_diff_outside_arc() -> Result<()> {
        let a = Stage::open(fixture_path("ref_external.usda"))?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Elsewhere")?;

        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let _ctx = b.edit_context(target)?;
        assert!(matches!(
            b.apply_diff(&diffs.borrow()[0], ApplyMode::CurrentEditTarget),
            Err(StageAuthoringError::OutsideEditTarget { .. })
        ));
        assert!(!b.prim("/Elsewhere")?.is_valid()?);
        Ok(())
    }

    /// An authored bare `over` prim survives a translated replay: the diff
    /// records it as a `Create` operation, while namespace scaffolding never
    /// enters the edit list at all.
    #[test]
    fn apply_diff_keeps_bare_over() -> Result<()> {
        let a = Stage::open(fixture_path("ref_external.usda"))?;
        let (diffs, _sink) = capture_diffs(&a);
        a.override_prim("/World/MyPrim/bare")?;

        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let _ctx = b.edit_context(target)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        // The over landed at the arc-source path and composes back.
        assert!(
            !b.root_layer()
                .borrow()
                .data()
                .has_spec(&sdf::path("/World/MyPrim/bare")?)
        );
        assert!(b.prim("/World/MyPrim/bare")?.is_valid()?);
        Ok(())
    }

    /// Time-sample keys replayed through an arc target with a layer offset are
    /// re-keyed into the arc source's time frame, so they read back at the
    /// original stage times once composition re-applies the offset.
    #[test]
    fn apply_diff_retimes_samples() -> Result<()> {
        // `/Prim` references `/Source` with a (offset = 10) layer offset, so a
        // source-layer time `t` composes to stage time `t + 10`.
        let reference_stage = || -> Result<Stage> {
            let stage = in_memory_stage()?;
            stage.define_prim("/Source")?.create_attribute("x", "double")?;
            stage.define_prim("/Prim")?.set_metadata(
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    prim_path: sdf::path("/Source")?,
                    layer_offset: sdf::LayerOffset::new(10.0, 1.0),
                    ..Default::default()
                }])),
            )?;
            Ok(stage)
        };

        // The producer authors a sample at stage time 15 through its own arc
        // target, so the diff carries `/Source.x` keyed at source time 5 plus the
        // arc mapping with its offset.
        let a = reference_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        {
            let target = a.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference)?;
            let _ctx = a.edit_context(target)?;
            a.attribute("/Prim.x")?
                .set_at(vt::Value::Double(42.0), TimeCode::new(15.0))?;
        }

        // An identity consumer lifts the key through the producer's offset:
        // the sample lands on the local `/Prim.x` override, back at stage
        // time 15. The local attribute must exist — a field edit cannot
        // materialize an attribute spec.
        let b = reference_stage()?;
        b.create_attribute("/Prim.x", "double")?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        let local = b.attribute("/Prim.x")?.time_samples()?.expect("samples");
        assert_eq!(local, vec![(15.0, vt::Value::Double(42.0))]);

        // An arc consumer maps it back into the source's time frame: keyed at
        // source time 5, reading back at stage time 15 through the offset.
        let c = reference_stage()?;
        {
            let target = c.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference)?;
            let _ctx = c.edit_context(target)?;
            for diff in diffs.borrow().iter() {
                c.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
            }
        }
        let source = c.attribute("/Source.x")?.time_samples()?.expect("samples");
        assert_eq!(source, vec![(5.0, vt::Value::Double(42.0))]);
        assert_eq!(c.attribute("/Prim.x")?.get_at::<f64>(TimeCode::new(15.0))?, Some(42.0));
        Ok(())
    }

    /// A `timecode` value is a time coordinate like a sample key, so replaying
    /// one through an arc target with a layer offset maps the value itself into
    /// the arc source's frame and it resolves to the stage value captured.
    #[test]
    fn apply_diff_retimes_timecodes() -> Result<()> {
        // `/Prim` references `/Source` with a (offset = 10) layer offset.
        let reference_stage = || -> Result<Stage> {
            let stage = in_memory_stage()?;
            stage.define_prim("/Source")?.create_attribute("t", "timecode")?;
            stage.define_prim("/Prim")?.set_metadata(
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    prim_path: sdf::path("/Source")?,
                    layer_offset: sdf::LayerOffset::new(10.0, 1.0),
                    ..Default::default()
                }])),
            )?;
            Ok(stage)
        };
        let stage_value = Some(vt::Value::TimeCode(sdf::TimeCode(20.0)));

        // The producer authors stage value 20 through its own arc target, so
        // the diff carries `/Source.t` holding source-frame 10.
        let a = reference_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        {
            let target = a.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference)?;
            let _ctx = a.edit_context(target)?;
            a.attribute("/Prim.t")?.set(vt::Value::TimeCode(sdf::TimeCode(20.0)))?;
        }
        assert_eq!(a.attribute("/Prim.t")?.get::<vt::Value>()?, stage_value);

        // An identity consumer lifts the value through the producer's offset,
        // landing stage-frame 20 on the local `/Prim.t` override.
        let b = reference_stage()?;
        b.create_attribute("/Prim.t", "timecode")?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert_eq!(b.attribute("/Prim.t")?.get::<vt::Value>()?, stage_value);

        // An arc consumer maps it back into the source's frame, where
        // composition re-applies the offset to reach the captured value.
        let c = reference_stage()?;
        {
            let target = c.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference)?;
            let _ctx = c.edit_context(target)?;
            for diff in diffs.borrow().iter() {
                c.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
            }
        }
        assert_eq!(
            c.attribute("/Source.t")?.get::<vt::Value>()?,
            Some(vt::Value::TimeCode(sdf::TimeCode(10.0)))
        );
        assert_eq!(c.attribute("/Prim.t")?.get::<vt::Value>()?, stage_value);
        Ok(())
    }

    /// A diff that fails mid-replay leaves the stage's layer untouched: the
    /// replay dry-runs against a scratch copy before touching the live layer.
    #[test]
    fn apply_diff_atomic() -> Result<()> {
        let stage = in_memory_stage()?;
        // A prim spec at a property path is unauthorable, and it sorts after
        // `/A`, so a non-atomic replay would author `/A` before failing on it.
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![
                Edit::Create {
                    path: sdf::path("/A")?,
                    spec_type: sdf::SpecType::Prim,
                    fields: Vec::new(),
                    place: None,
                    replaces: None,
                    removal: None,
                },
                Edit::Create {
                    path: sdf::path("/B.x")?,
                    spec_type: sdf::SpecType::Prim,
                    fields: Vec::new(),
                    place: None,
                    replaces: None,
                    removal: None,
                },
            ],
            mapping: None,
        };
        assert!(matches!(
            stage.apply_diff(&diff, ApplyMode::CurrentEditTarget),
            Err(StageAuthoringError::Layer(_))
        ));
        assert!(!stage.root_layer().borrow().data().has_spec(&sdf::path("/A")?));
        Ok(())
    }

    /// A `SetField` cannot materialize an attribute spec the destination
    /// lacks — an attribute without a `typeName` is not valid scene
    /// description — so the replay fails atomically instead of authoring an
    /// unexportable spec.
    #[test]
    fn apply_diff_attr_needs_type() -> Result<()> {
        let a = in_memory_stage()?;
        a.create_attribute("/Prim.x", "double")?;
        let (diffs, _sink) = capture_diffs(&a);
        a.attribute("/Prim.x")?.set(2.0_f64)?;

        let b = in_memory_stage()?;
        assert!(matches!(
            b.apply_diff(&diffs.borrow()[0], ApplyMode::CurrentEditTarget),
            Err(StageAuthoringError::Layer(_))
        ));
        assert!(!b.root_layer().borrow().data().has_spec(&sdf::path("/Prim.x")?));
        Ok(())
    }

    /// A removal routed onto a variant spec cannot erase the scaffolding spec,
    /// so the replay clears its authored opinions instead of silently keeping
    /// what the producer deleted.
    #[test]
    fn apply_diff_removes_variant_opinions() -> Result<()> {
        let a = in_memory_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Prim")?.set_type_name("Xform")?;
        a.define_prim("/Prim/child")?;

        let b = in_memory_stage()?;
        let root = b.edit_target().layer_identifier().to_string();
        b.set_edit_target(EditTarget::for_local_direct_variant(
            root,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        let variant = sdf::path("/Prim{set=sel}")?;
        let type_name = sdf::FieldKey::TypeName.as_str();
        assert!(
            b.root_layer()
                .try_borrow()?
                .data()
                .try_field(&variant, type_name)?
                .is_some()
        );

        let replayed = diffs.borrow().len();
        a.remove_prim("/Prim")?;
        for diff in diffs.borrow().iter().skip(replayed) {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        // The variant spec survives as scaffolding, but the deleted prim's
        // opinions and children are gone.
        let layer = b.root_layer().try_borrow()?;
        let data = layer.data();
        assert!(data.try_field(&variant, type_name)?.is_none());
        assert!(!data.has_spec(&sdf::path("/Prim{set=sel}child")?));
        Ok(())
    }

    /// An embedded value path the consuming arc target cannot express fails
    /// up front instead of authoring an untranslated path into the arc's
    /// layer, where composition could map it onto an unrelated prim.
    #[test]
    fn apply_diff_value_outside_arc() -> Result<()> {
        let a = Stage::open(fixture_path("ref_external.usda"))?;
        let (diffs, _sink) = capture_diffs(&a);
        a.create_attribute("/World/MyPrim/added.out", "double")?
            .set_connections(["/Elsewhere.in"])?;

        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let _ctx = b.edit_context(target)?;
        let replay = diffs
            .borrow()
            .iter()
            .try_for_each(|diff| b.apply_diff(diff, ApplyMode::CurrentEditTarget));
        assert!(matches!(replay, Err(StageAuthoringError::OutsideEditTarget { .. })));
        Ok(())
    }

    /// A connection value naming a target through a bracket replays through a
    /// reference with the bracketed target mapped too.
    #[test]
    fn apply_diff_maps_value_brackets() -> Result<()> {
        let a = Stage::open(fixture_path("ref_external.usda"))?;
        let (diffs, _sink) = capture_diffs(&a);
        let source = "/World/MyPrim.r[/World/MyPrim/T].w";
        a.create_attribute("/World/MyPrim/added.out", "double")?
            .set_connections([source])?;

        let b = Stage::open(fixture_path("ref_external.usda"))?;
        let target = b.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let prim = target
            .map_to_spec_path(&sdf::path("/World/MyPrim")?)
            .expect("the referenced prim");
        let expected = prim
            .append_property("r")?
            .append_target(&prim.append_child("T")?)?
            .append_relational_attribute("w")?;
        let attr = target
            .map_to_spec_path(&sdf::path("/World/MyPrim/added.out")?)
            .expect("the attribute");
        let layer = b.layer(target.layer_identifier())?.expect("the referenced layer");
        let _ctx = b.edit_context(target)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        let held = layer
            .borrow()
            .data()
            .try_field(&attr, sdf::FieldKey::ConnectionPaths.as_str())?
            .map(Cow::into_owned);
        let held = held
            .and_then(|value| value.try_as_path_list_op())
            .expect("the authored connections");
        let held = format!("{held:?}");
        assert!(held.contains(expected.as_str()) && !held.contains("/World"), "{held}");
        Ok(())
    }

    /// Replaying a `Create` reproduces the created spec's whole authored
    /// state: opinions the destination already held that the producer's spec
    /// lacks are cleared rather than merged.
    #[test]
    fn apply_diff_create_replaces() -> Result<()> {
        let a = in_memory_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Prim")?;

        let b = in_memory_stage()?;
        b.define_prim("/Prim")?.set_kind("component")?;
        let root = b.root_layer().identifier().to_string();
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::ExactLayer(&root))?;
        }
        assert_eq!(b.prim("/Prim")?.kind()?, None);
        Ok(())
    }

    /// A retargeted `Create` landing on the corresponding variant spec
    /// authors its opinions there and leaves the variant's others alone.
    #[test]
    fn apply_diff_create_onto_variant() -> Result<()> {
        // The first mirror window routes a kind opinion onto the variant spec.
        let a = in_memory_stage()?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Prim")?.set_kind("component")?;

        let b = in_memory_stage()?;
        let root = b.edit_target().layer_identifier().to_string();
        b.set_edit_target(EditTarget::for_local_direct_variant(
            root,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        let variant = sdf::path("/Prim{set=sel}")?;
        let kind = sdf::FieldKey::Kind.as_str();
        assert!(b.root_layer().try_borrow()?.data().try_field(&variant, kind)?.is_some());

        // A fresh producer's create of `/Prim` carries no kind; the variant
        // keeps its own.
        let fresh = in_memory_stage()?;
        let (fresh_diffs, _fresh_sink) = capture_diffs(&fresh);
        fresh.define_prim("/Prim")?;
        for diff in fresh_diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert!(b.root_layer().try_borrow()?.data().try_field(&variant, kind)?.is_some());
        Ok(())
    }

    /// A `Create` landing on a property spec of the other kind replaces it:
    /// the destination's relationship gives way to the producer's attribute.
    #[test]
    fn apply_diff_create_replaces_kind() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/Prim")?;
        let (diffs, _sink) = capture_diffs(&a);
        a.create_attribute("/Prim.x", "double")?;

        let b = in_memory_stage()?;
        b.define_prim("/Prim")?;
        b.create_relationship("/Prim.x")?;
        let root = b.root_layer().identifier().to_string();
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::ExactLayer(&root))?;
        }
        assert!(b.root_layer().attribute("/Prim.x")?.is_some());
        Ok(())
    }

    /// A replay writes only the fields the edit touched: a consumer's
    /// unrelated opinions on the same spec survive, in both apply modes.
    #[test]
    fn apply_diff_merges_fields() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/Prim")?.set_type_name("Xform")?;
        let (diffs, _sink) = capture_diffs(&a);
        a.prim("/Prim")?.set_kind("component")?;

        // The consumer holds its own typeName opinion; replaying the kind-only
        // edit must not overwrite it.
        let b = in_memory_stage()?;
        b.define_prim("/Prim")?.set_type_name("Scope")?;
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::CurrentEditTarget)?;
        }
        assert_eq!(b.prim("/Prim")?.kind()?.as_deref(), Some("component"));
        assert_eq!(b.prim("/Prim")?.type_name()?.as_deref(), Some("Scope"));

        let c = in_memory_stage()?;
        c.define_prim("/Prim")?.set_type_name("Scope")?;
        let root_c = c.root_layer().identifier().to_string();
        for diff in diffs.borrow().iter() {
            c.apply_diff(diff, ApplyMode::ExactLayer(&root_c))?;
        }
        assert_eq!(c.prim("/Prim")?.kind()?.as_deref(), Some("component"));
        assert_eq!(c.prim("/Prim")?.type_name()?.as_deref(), Some("Scope"));
        Ok(())
    }

    /// An exact replay of a variant-produced diff reports composed stage paths
    /// in its own change notice, the prims that compose the authored variant
    /// paths, so a chained mirror sees the right namespace. The
    /// replay adds the variant set to `/Prim`, which resyncs it, as C++
    /// `DidChangePrimVariantSets` does.
    #[test]
    fn apply_diff_exact_notice_paths() -> Result<()> {
        let a = in_memory_stage()?;
        a.define_prim("/Prim")?;
        let root_a = a.edit_target().layer_identifier().to_string();
        a.set_edit_target(EditTarget::for_local_direct_variant(
            root_a,
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        let (diffs, _sink) = capture_diffs(&a);
        a.define_prim("/Prim/child")?;

        let b = in_memory_stage()?;
        b.define_prim("/Prim")?;
        let root_b = b.root_layer().identifier().to_string();
        let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
        let _id = {
            let resynced = resynced.clone();
            b.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
                resynced.borrow_mut().extend(change.resynced.iter().cloned());
            }))?
        };
        for diff in diffs.borrow().iter() {
            b.apply_diff(diff, ApplyMode::ExactLayer(&root_b))?;
        }
        let resynced = resynced.borrow();
        assert!(resynced.contains(&sdf::path("/Prim")?), "{resynced:?}");
        assert!(
            !resynced.iter().any(|p| p.has_variant_selection()),
            "the authored variant path must not leak into stage namespace"
        );
        Ok(())
    }

    /// An operation that cannot be applied surfaces as a layer-authoring
    /// error, not a composition error: the replay is a `Layer`-tier operation,
    /// so its failure lands in `StageAuthoringError::Layer`.
    #[test]
    fn apply_diff_author_error() -> Result<()> {
        let stage = in_memory_stage()?;
        let root = stage.root_layer().identifier().to_string();
        // An exact field write on a spec the layer does not hold is refused.
        let diff = Diff {
            layer: sdf::LayerKey::default(),
            edits: vec![Edit::SetField {
                path: sdf::path("/Missing")?,
                spec_type: sdf::SpecType::Prim,
                field: sdf::FieldKey::Kind.as_str().into(),
                value: vt::Value::token("group"),
            }],
            mapping: None,
        };
        assert!(matches!(
            stage.apply_diff(&diff, ApplyMode::ExactLayer(&root)),
            Err(StageAuthoringError::Layer(_))
        ));
        Ok(())
    }
}
