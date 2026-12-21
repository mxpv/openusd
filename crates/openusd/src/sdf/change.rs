//! Per-layer change records and the derivation that produces them.
//!
//! A [`ChangeList`] records the edits made to a layer and is handed to
//! `pcp::Changes` so the composition cache can invalidate surgically instead of
//! dropping every cached prim index.
//!
//! Mirroring C++ `SdfChangeList`, the list is produced natively from a layer's
//! staged edits: [`ChangeList::from_overlay`] walks a
//! [`CowData`] overlay against its still-pristine base and
//! classifies each staged [`Patch`] into the shape flags and
//! authored-field set composition needs. A [`Layer`](super::Layer) calls it
//! before committing the overlay, so any author — not just `Stage` — yields an
//! authoritative record.
//
// TODO: add `old_path: Option<Path>` and a `RenameChanges` channel, so
// composition can carry a renamed prim's cached indices to its new path.
// C++ `SdfChangeList::Entry::oldPath` + `PcpChanges::_renameChanges` are the
// reference shape. The overlay records its moves (`CowData::moves`), which
// the list weighs as a removal and an add that resync both roots.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashSet};
use std::hash::Hash;
use std::sync::Arc;
use std::{iter, mem};

use bitflags::bitflags;

use super::data::{Entry, History};
use super::{
    AbstractData, ChildrenKey, CowData, DataError, FieldKey, Patch, Path, PathMap, PathSet, SpecData, SpecType,
    Specifier,
};
use crate::tf;
use crate::vt::Value;

/// Per-layer ordered list of authoring changes.
///
/// Each `(Path, ChangeEntry)` pair describes one logical edit at a single
/// scene-graph path. Repeated edits at the same path collapse into one
/// entry via [`entry_mut`](Self::entry_mut).
///
/// An empty list means no mutation happened — for example, an authoring
/// closure that returned `ReadOnly` before touching layer state.
#[derive(Debug, Default, Clone)]
pub struct ChangeList {
    /// The entries and spec changes, which every copy of the list shares: a
    /// copy costs a reference count, and a write to a shared list copies
    /// them first.
    body: Arc<Body>,
    /// Whether the edit reloaded the layer's content from its asset
    /// ([`did_reload_content`](Self::did_reload_content)).
    reloaded: bool,
    /// Whether a package the layer lies in changed what it holds
    /// ([`did_change_package`](Self::did_change_package)).
    package_changed: bool,
}

/// What a [`ChangeList`] records per path and per spec.
#[derive(Debug, Default, Clone)]
struct Body {
    entries: Vec<(Path, ChangeEntry)>,
    /// Each spec the edit created, removed or replaced
    /// ([`specs`](ChangeList::specs)).
    specs: Vec<(Path, SpecChange)>,
    /// The lifetimes of each variant the edit removed and created again
    /// ([`replaced`](ChangeList::replaced)).
    replaced: PathMap<Vec<Lifetime>>,
    /// Each field whose storage alone the edit changed
    /// ([`stored`](ChangeList::stored)).
    stored: Vec<(Path, String)>,
}

/// Per-path summary of changes.
///
/// Flag fields name shape changes (spec added/removed). `info_changed`
/// names which metadata fields were authored. The combination drives the
/// three-tier classification in `pcp::Changes`.
#[derive(Debug, Default, Clone)]
pub struct ChangeEntry {
    /// Shape changes — adds/removes of specs and relationship/connection edits.
    pub flags: ChangeFlags,
    /// Each field this edit authored at the path, and how it changed. Interned
    /// as [`tf::Token`] so [`ChangeList::from_overlay`] can note any field name
    /// — schema `FieldKey`s and custom metadata alike — from the borrowed
    /// `&str` it reads off a staged patch.
    ///
    /// One entry per field, so a field cannot record a presence change without
    /// also being a changed field. Read through
    /// [`info_changed`](Self::info_changed) and
    /// [`presence_changed`](Self::presence_changed); written through
    /// [`note`](Self::note).
    ///
    /// These are the raw touched fields, including non-composition metadata like
    /// `customData`, the child-name lists and the fields a removed spec held;
    /// deciding which are significant is the consumer's job — `pcp::Changes`
    /// filters them against its own structural-field list, so appearing here
    /// does not by itself imply a composition change.
    fields: Fields,
    /// Whether the spec came and went within the edit, its add and its
    /// removal on record. C++ keeps the removal as an entry of its own,
    /// with no field.
    pub(crate) transient: bool,
    /// Whether a namespace move carried the spec: installed it, its fields
    /// coming with it, or took it from beneath the moved spec's old path.
    /// C++ records a move as an entry of the moved root alone. Also set on a
    /// property whose targets went with the removal of a property above it,
    /// which C++ records at the removed root alone.
    pub(crate) carried: bool,
    /// What a rename in place made of the entry, which C++
    /// `SdfChangeList::_MoveEntry` carries from the old name to the new one.
    pub(crate) rename: Option<Rename>,
}

/// What a rename in place made of a [`ChangeEntry`]: a property's, or for
/// a prim the empty entry its add leaves.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rename {
    /// Each property at the path left it by a rename in place, which carried
    /// its entry away.
    Away,
    /// The spec at the path arrived there by renames in place, with no add
    /// or removal of its own: a property the base held, any property removed
    /// there having left by a rename, or a prim whose entry a rename carried.
    /// C++ reports the renamed entry as info.
    In,
    /// A prim or property the edit added was renamed away from the path, its
    /// first rename: C++ `SdfChangeList::_MoveEntry` keeps an empty entry
    /// there.
    Marker,
}

/// What the writes of one lifetime of a spec did: the flags they raised and
/// the fields they changed.
#[derive(Debug, Clone, Default)]
pub(crate) struct Lifetime {
    /// The flags the writes raised, a reorder of the spec's children among
    /// them.
    pub(crate) flags: ChangeFlags,
    /// The fields the writes changed.
    pub(crate) fields: Vec<tf::Token>,
}

impl Lifetime {
    /// The lifetime whose writes raised `flags` and changed `fields`. It
    /// reorders the spec's children by a list it permuted, among `flags`, or
    /// by an order it wrote among `fields`.
    fn new<'a>(flags: ChangeFlags, fields: impl IntoIterator<Item = &'a String>) -> Lifetime {
        let fields: Vec<tf::Token> = fields
            .into_iter()
            .map(|field| tf::Token::from(field.as_str()))
            .collect();
        let flags = fields
            .iter()
            .fold(flags, |flags, field| flags | order_flag(field.as_str()));
        Lifetime { flags, fields }
    }
}

/// The fields a [`ChangeEntry`] records, sorted by name. An entry holding
/// one field, as the `specifier` of a created `def` alone, keeps it inline.
#[derive(Debug, Clone, Default)]
enum Fields {
    #[default]
    Empty,
    One(tf::Token, Noted),
    Many(BTreeMap<tf::Token, Noted>),
}

impl Fields {
    fn is_empty(&self) -> bool {
        matches!(self, Fields::Empty)
    }

    /// Each field and how it is noted, sorted by name.
    fn iter(&self) -> impl Iterator<Item = (&tf::Token, &Noted)> {
        let (one, many) = match self {
            Fields::Empty => (None, None),
            Fields::One(field, noted) => (Some((field, noted)), None),
            Fields::Many(fields) => (None, Some(fields.iter())),
        };
        one.into_iter().chain(many.into_iter().flatten())
    }

    fn get(&self, field: &str) -> Option<&Noted> {
        match self {
            Fields::One(held, noted) if held.as_str() == field => Some(noted),
            Fields::Many(fields) => fields.get(field),
            _ => None,
        }
    }

    fn get_mut(&mut self, field: &str) -> Option<&mut Noted> {
        match self {
            Fields::One(held, noted) if held.as_str() == field => Some(noted),
            Fields::Many(fields) => fields.get_mut(field),
            _ => None,
        }
    }

    /// Adds `field`, which the entry does not hold.
    fn insert(&mut self, field: tf::Token, noted: Noted) {
        match mem::take(self) {
            Fields::Empty => *self = Fields::One(field, noted),
            Fields::One(held, held_noted) => {
                *self = Fields::Many(BTreeMap::from([(held, held_noted), (field, noted)]));
            }
            Fields::Many(mut fields) => {
                fields.insert(field, noted);
                *self = Fields::Many(fields);
            }
        }
    }
}

/// One field of a [`ChangeEntry`]: how it changed ([`FieldChange`]), and
/// whether a write changed it, as opposed to the removal of the spec that
/// held it, in one byte. A prim's `variantSetChildren` counts as written
/// only by a write that changed its variant sets, as C++ reports no other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Noted {
    /// A write flipped the field's presence.
    Presence,
    /// A write changed the field's value.
    Value,
    /// A write reordered the child list.
    Order,
    /// A write changed the field and the edit put it back.
    Restored,
    /// The edit changed a field this one falls back on, and C++ reports
    /// this one changed too: a root's `timeCodesPerSecond` beside its
    /// `framesPerSecond`.
    Derived,
    /// The field came or went with its spec, no write changing it.
    UnwrittenPresence,
    /// A [`Value`](Self::Value) change no write reported.
    UnwrittenValue,
    /// An [`Order`](Self::Order) change no write reported.
    UnwrittenOrder,
    /// A [`Restored`](Self::Restored) change no write reported.
    UnwrittenRestored,
}

/// How an authored field changed at a site.
///
/// C++ keeps both sides of every edit on `SdfChangeList::Entry::infoChanged` and
/// lets each consumer compare them; this records the one comparison its
/// consumers make.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldChange {
    /// The field was authored where the base held none, or removed — its
    /// authored/unauthored state flipped.
    Presence,
    /// The field was authored before and after, and now holds a different value.
    Value,
    /// A `primChildren` or `propertyChildren` list holds the names it shares
    /// with the base in another order, whether or not names were added or
    /// removed. Only a list holding the same names (C++ `_IsOrderChangeOnly`)
    /// also raises a reorder flag.
    Order,
    /// The edit changed the field and then put it back: it ends holding what
    /// the base held, or stays unauthored. C++ `SdfChangeList` keeps such a
    /// field among an entry's `infoChanged`, its old and new values equal.
    Restored,
}

/// What an edit did to the spec at a path as a whole, read from the staged
/// overlay: the spec's own record, of every spec type alike, apart from the
/// [`ChangeFlags`] that tell a consumer what composition must redo. A
/// transaction's inverse and its replay re-create or remove each spec it
/// names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecChange {
    /// The edit created the spec where the base held none.
    Created,
    /// The edit removed the spec the base held.
    Removed,
    /// The edit removed the spec the base held and created one in its place.
    Replaced,
}

/// How the change list weighs the removal of one spec. A removal weighs the
/// subtree it takes away as one, before it erases a spec of it (C++
/// `SdfLayer::_DeleteSpec` with `_IsInertSubtree`), and the overlay carries
/// the answer to the commit on each spec's tombstone.
///
/// The variants are ordered by how much a removal takes from the scene. A
/// spec removed, recreated and removed again in one edit keeps the greater
/// weight.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Removal {
    /// A spec below the root of a removal that is not inert. C++ reports the
    /// root alone, so the spec raises no removal flag.
    Covered,
    /// Weighed at commit from the spec the base holds, on its own: a raw
    /// [`AbstractData::erase_spec`], and the removal of a property that lists
    /// nothing beneath it.
    #[default]
    Alone,
    /// A spec of an inert subtree, each of which reports its own inert
    /// removal.
    Inert,
    /// The root of a removal that is not inert.
    NonInert,
}

bitflags! {
    /// Shape-change bits mirroring `SdfChangeList::Entry`'s bitfield.
    ///
    /// "Inert" matches C++ usage: an inert prim spec brings nothing into the
    /// scene, so adding or removing it leaves the composition graph topology
    /// unchanged. A created prim is inert when it is an `over` with no type
    /// name (C++ `SdfPrimSpec::_New`); the other fields it authors are
    /// reported as changed fields. A removed prim is inert as the removal
    /// that took it weighed it with its subtree ([`Removal`]).
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct ChangeFlags: u16 {
        /// Untyped `over` spec created at a previously-unspecified path.
        const ADD_INERT_PRIM = 1 << 0;
        /// `def`/`class` or typed spec created.
        const ADD_NON_INERT_PRIM = 1 << 1;
        /// Inert prim spec removed.
        const REMOVE_INERT_PRIM = 1 << 2;
        /// Prim spec removed that was not inert.
        const REMOVE_NON_INERT_PRIM = 1 << 3;
        /// Property spec (attribute or relationship) created.
        const ADD_PROPERTY = 1 << 4;
        /// Property spec removed.
        const REMOVE_PROPERTY = 1 << 5;
        /// Relationship targets were edited (added/removed/reordered).
        const CHANGE_RELATIONSHIP_TARGETS = 1 << 6;
        /// Attribute connection targets were edited.
        const CHANGE_ATTRIBUTE_CONNECTION = 1 << 7;
        /// A prim's child prims were reordered: its `primOrder` changed, or its
        /// `primChildren` lists the same names in another order (C++
        /// `didReorderChildren`).
        const REORDER_CHILDREN = 1 << 8;
        /// A prim's properties were reordered: its `propertyOrder` changed, or
        /// its `propertyChildren` lists the same names in another order (C++
        /// `didReorderProperties`).
        const REORDER_PROPERTIES = 1 << 9;
        /// A layer's effective `timeCodesPerSecond` changed: the authored
        /// rate, or the `framesPerSecond` it falls back on without one. C++
        /// reports this as a `timeCodesPerSecond` info change whose old and
        /// new values are the computed rates
        /// (`Sdf_ChangeManager::DidChangeField`).
        const CHANGE_TIME_RATE = 1 << 10;
        /// A prim's variant sets changed (C++ `didChangePrimVariantSets`): a
        /// write changed its `variantSetNames`, or created, rewrote or
        /// erased its `variantSetChildren` list, or removed a set from it. A
        /// set appended to a list the spec already holds raises none, as
        /// C++ `SdfLayer::_PrimPushChild` extends the list without a field
        /// change.
        const CHANGE_VARIANT_SETS = 1 << 11;

        /// Set bit when the change adds or removes a non-inert prim spec
        /// (anything that may shift composition graph topology).
        const NON_INERT_PRIM = Self::ADD_NON_INERT_PRIM.bits() | Self::REMOVE_NON_INERT_PRIM.bits();
        /// Set bit when the change adds or removes an inert prim spec.
        const INERT_PRIM = Self::ADD_INERT_PRIM.bits() | Self::REMOVE_INERT_PRIM.bits();
        /// Set bit when the change creates a prim or property spec outright.
        const ADD = Self::ADD_NON_INERT_PRIM.bits() | Self::ADD_INERT_PRIM.bits() | Self::ADD_PROPERTY.bits();
        /// Set bit when the change removes a prim or property spec outright.
        const REMOVE =
            Self::REMOVE_NON_INERT_PRIM.bits() | Self::REMOVE_INERT_PRIM.bits() | Self::REMOVE_PROPERTY.bits();
    }
}

impl ChangeFlags {
    /// The children list each reorder flag among these names: `primChildren`
    /// for [`REORDER_CHILDREN`](Self::REORDER_CHILDREN), `propertyChildren`
    /// for [`REORDER_PROPERTIES`](Self::REORDER_PROPERTIES).
    pub fn reorder_lists(self) -> impl Iterator<Item = ChildrenKey> {
        [
            (Self::REORDER_CHILDREN, ChildrenKey::PrimChildren),
            (Self::REORDER_PROPERTIES, ChildrenKey::PropertyChildren),
        ]
        .into_iter()
        .filter(move |(flag, _)| self.contains(*flag))
        .map(|(_, key)| key)
    }
}

impl Noted {
    /// The record of `change`, a write's as `written` says.
    fn new(change: FieldChange, written: bool) -> Self {
        match (change, written) {
            (FieldChange::Presence, true) => Self::Presence,
            (FieldChange::Value, true) => Self::Value,
            (FieldChange::Order, true) => Self::Order,
            (FieldChange::Restored, true) => Self::Restored,
            (FieldChange::Presence, false) => Self::UnwrittenPresence,
            (FieldChange::Value, false) => Self::UnwrittenValue,
            (FieldChange::Order, false) => Self::UnwrittenOrder,
            (FieldChange::Restored, false) => Self::UnwrittenRestored,
        }
    }

    /// How the field changed.
    fn change(self) -> FieldChange {
        match self {
            Self::Presence | Self::UnwrittenPresence => FieldChange::Presence,
            Self::Value | Self::UnwrittenValue => FieldChange::Value,
            Self::Order | Self::UnwrittenOrder => FieldChange::Order,
            Self::Restored | Self::Derived | Self::UnwrittenRestored => FieldChange::Restored,
        }
    }

    /// Whether a write changed the field.
    fn written(self) -> bool {
        matches!(
            self,
            Self::Presence | Self::Value | Self::Order | Self::Restored | Self::Derived
        )
    }
}

impl ChangeEntry {
    /// Whether this entry records no change at all: no shape flags, no
    /// authored fields, and no rename in place, whose empty entry C++ keeps.
    pub fn is_empty(&self) -> bool {
        self.flags.is_empty() && self.fields.is_empty() && self.rename.is_none()
    }

    /// The fields this edit changed at the path, those a removal took and
    /// those it put back ([`FieldChange::Restored`]) among them;
    /// [`net_fields`](Self::net_fields) leaves out those it put back, and
    /// [`reported_fields`](Self::reported_fields) keeps those C++ reports.
    pub fn info_changed(&self) -> impl Iterator<Item = &tf::Token> {
        self.fields.iter().map(|(field, _)| field)
    }

    /// The fields whose authored/unauthored state flipped, as opposed to fields
    /// re-authored in place.
    pub fn presence_changed(&self) -> impl Iterator<Item = &tf::Token> {
        self.fields()
            .filter(|(_, change)| *change == FieldChange::Presence)
            .map(|(field, _)| field)
    }

    /// Each field this edit changed, paired with how it changed.
    pub fn fields(&self) -> impl Iterator<Item = (&tf::Token, FieldChange)> {
        self.fields.iter().map(|(field, noted)| (field, noted.change()))
    }

    /// The fields C++ reports as this entry's changed info
    /// (`SdfChangeList::Entry::infoChanged`), sorted: each field a write
    /// changed, the internal child-name lists and `propertyOrder` aside
    /// (C++ `Sdf_ChangeManager::DidChangeField`). A field a removed spec
    /// held is not one unless the edit wrote it first. A prim's
    /// `variantSetChildren` is one when a write changed its variant sets
    /// ([`CHANGE_VARIANT_SETS`](ChangeFlags::CHANGE_VARIANT_SETS)).
    pub fn reported_fields(&self) -> impl Iterator<Item = &tf::Token> {
        self.fields
            .iter()
            .filter(|(field, noted)| noted.written() && reports(field.as_str()))
            .map(|(field, _)| field)
    }

    /// The fields [`reported_fields`](Self::reported_fields) lists, less the
    /// `timeCodesPerSecond` C++ reports beside a root's `framesPerSecond`.
    pub(crate) fn written_fields(&self) -> impl Iterator<Item = &tf::Token> {
        self.reported_fields()
            .filter(|field| self.fields.get(field.as_str()) != Some(&Noted::Derived))
    }

    /// The fields a write changed that the edit put back
    /// ([`FieldChange::Restored`]), less one C++ reports for a field it
    /// falls back on.
    pub fn restored_writes(&self) -> impl Iterator<Item = &tf::Token> {
        self.fields
            .iter()
            .filter(|(_, noted)| **noted == Noted::Restored)
            .map(|(field, _)| field)
    }

    /// Whether this edit changed `field` at the path, putting it back
    /// ([`FieldChange::Restored`]) among the changes.
    pub fn changed(&self, field: &str) -> bool {
        self.fields.get(field).is_some()
    }

    /// Whether this edit changed `field` at the path and did not put it back:
    /// [`changed`](Self::changed) less a [`FieldChange::Restored`] field.
    pub fn net_changed(&self, field: &str) -> bool {
        self.fields()
            .any(|(held, change)| held == field && change != FieldChange::Restored)
    }

    /// Records that `field` changed at this path.
    ///
    /// [`Presence`](FieldChange::Presence) wins over
    /// [`Value`](FieldChange::Value) when two records for one field combine: it
    /// is the stronger statement, and a consumer that invalidates only on
    /// presence must not lose it to a weaker record of the same field. Any
    /// record wins over [`Restored`](FieldChange::Restored), the one that
    /// leaves the value as it was.
    pub fn note(&mut self, field: &str, change: FieldChange) {
        self.record(field, change, true);
    }

    /// Records that `field` changed with a field it falls back on
    /// ([`Noted::Derived`]).
    fn note_derived(&mut self, field: &str) {
        self.fields.insert(field_token(field), Noted::Derived);
    }

    /// Records that `field` went with the spec the edit removed, or replaced
    /// without authoring it again: a [`Presence`](FieldChange::Presence)
    /// change no write made.
    fn note_torn(&mut self, field: &str) {
        self.record(field, FieldChange::Presence, false);
    }

    /// Records `change` of `field`, a write's as `written` says. A field
    /// is written when any of its records is, but a prim's
    /// `variantSetChildren`, which only the writes that change its variant
    /// sets write ([`ChangeList::update`] marks them).
    fn record(&mut self, field: &str, change: FieldChange, written: bool) {
        let written = written && field != ChildrenKey::VariantSetChildren.as_str();
        match self.fields.get_mut(field) {
            Some(held) => {
                let prior = held.change();
                let merged = if change == FieldChange::Presence || prior == FieldChange::Restored {
                    change
                } else {
                    prior
                };
                *held = Noted::new(merged, held.written() || written);
            }
            None => self.fields.insert(field_token(field), Noted::new(change, written)),
        }
        // The shape flag a target/connection write implies travels with the
        // field, so a consumer reading the flag and one reading the field name
        // cannot disagree. A write of `variantSetNames` changes the prim's
        // variant sets; the names a removed spec held change none.
        self.flags |= flag_for_field(field);
        if written && field == FieldKey::VariantSetNames.as_str() {
            self.flags |= ChangeFlags::CHANGE_VARIANT_SETS;
        }
    }

    /// Whether this entry records only child-name bookkeeping: no structural
    /// flags, and every authored field a child-name list (`primChildren`,
    /// `propertyChildren`, or the variant-chain registration a descendant edit
    /// stamps on its ancestors). Such an entry marks a spec whose own opinions
    /// did not change. A write that changes the prim's variant sets raises
    /// [`CHANGE_VARIANT_SETS`](ChangeFlags::CHANGE_VARIANT_SETS), and a
    /// rename in place records one, so neither entry is one.
    pub fn is_child_bookkeeping(&self) -> bool {
        self.flags.is_empty() && self.rename.is_none() && self.authored_fields().next().is_none()
    }

    /// The opinion fields this edit changed —
    /// [`info_changed`](Self::info_changed) without the structural child-name
    /// lists.
    pub fn authored_fields(&self) -> impl Iterator<Item = &tf::Token> {
        self.info_changed().filter(|f| !super::is_bookkeeping_field(f.as_str()))
    }

    /// The [`authored_fields`](Self::authored_fields) whose value the edit
    /// changed, leaving out each one it put back
    /// ([`FieldChange::Restored`]).
    pub fn net_fields(&self) -> impl Iterator<Item = &tf::Token> {
        self.fields()
            .filter(|(field, change)| *change != FieldChange::Restored && !super::is_bookkeeping_field(field.as_str()))
            .map(|(field, _)| field)
    }

    /// The child-name lists this entry reordered ([`FieldChange::Order`]).
    pub fn reordered_children(&self) -> impl Iterator<Item = &tf::Token> {
        self.fields()
            .filter(|(_, change)| *change == FieldChange::Order)
            .map(|(field, _)| field)
    }
}

impl ChangeList {
    /// Creates an empty change list.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` if the edit did not change the layer's content
    /// ([`changes_content`](Self::changes_content)), the layer was not
    /// reloaded, and no package it lies in changed.
    pub fn is_empty(&self) -> bool {
        !self.changes_content() && !self.reloaded && !self.package_changed
    }

    /// Whether the edit changed the layer's content: it recorded an entry,
    /// created, removed or replaced a spec, or changed how a field is stored.
    pub fn changes_content(&self) -> bool {
        !self.body.entries.is_empty() || !self.body.specs.is_empty() || !self.body.stored.is_empty()
    }

    /// Each spec the edit created, removed or replaced, with what it did:
    /// every spec type alike, one holding no field among them, in no
    /// particular order. A spec the edit created and removed again is not
    /// listed.
    pub fn specs(&self) -> &[(Path, SpecChange)] {
        &self.body.specs
    }

    /// Each lifetime of the variant at `path`, where the edit removed one
    /// there and created one again, or the other way round, as C++
    /// `SdfChangeList` keeps an entry for each (`DidAddPrim`).
    pub(crate) fn replaced(&self, path: &Path) -> Option<&[Lifetime]> {
        match self.body.replaced.is_empty() {
            true => None,
            false => self.body.replaced.get(path).map(Vec::as_slice),
        }
    }

    /// Whether the edit reloaded the layer's content from its asset (C++
    /// `SdfChangeList::Entry::flags.didReloadContent`): its entries are the
    /// specs the reload changed, and anything derived from the layer as a
    /// whole may have moved.
    pub fn did_reload_content(&self) -> bool {
        self.reloaded
    }

    /// Sets whether the edit is a reload of the layer's content.
    pub(crate) fn set_reloaded(&mut self, reloaded: bool) {
        self.reloaded = reloaded;
    }

    /// Whether a package the layer lies in, or one its package's root
    /// layer descends through, changed what it holds: an asset path the
    /// layer authors may name another entry than before, whether or not the
    /// layer's own content changed.
    pub fn did_change_package(&self) -> bool {
        self.package_changed
    }

    /// Sets whether a package the layer lies in changed what it holds.
    pub(crate) fn set_package_changed(&mut self, changed: bool) {
        self.package_changed = changed;
    }

    /// Each field of a spec the edit kept whose storage alone the edit
    /// changed: a field the spec requires, which reads as its fallback where
    /// the spec stores none (C++ `SdfSchema`'s required fields), written as
    /// that fallback where it stored none or erased where it stored it. It
    /// reads as it did, so nothing composed from it changed. A field the edit
    /// also wrote to another value and put back, such as `def` written over a
    /// stored `over` and then erased, is listed here and noted
    /// [`FieldChange::Restored`] on its entry too.
    pub fn stored(&self) -> &[(Path, String)] {
        &self.body.stored
    }

    /// Returns the authored entries in insertion order.
    pub fn entries(&self) -> &[(Path, ChangeEntry)] {
        &self.body.entries
    }

    /// Returns an iterator over `(path, entry)` pairs.
    pub fn iter(&self) -> std::slice::Iter<'_, (Path, ChangeEntry)> {
        self.body.entries.iter()
    }

    /// Get or insert the entry at `path`, allowing the caller to set flags
    /// or extend `info_changed`. Linear scan; the entry count is bounded
    /// by the number of distinct paths in one authoring call.
    pub fn entry_mut(&mut self, path: &Path) -> &mut ChangeEntry {
        let entries = &mut Arc::make_mut(&mut self.body).entries;
        if let Some(pos) = entries.iter().position(|(p, _)| p == path) {
            return &mut entries[pos].1;
        }
        entries.push((path.clone(), ChangeEntry::default()));
        &mut entries.last_mut().expect("just pushed").1
    }

    /// Discard all recorded entries and spec changes and the reload and
    /// package marks, retaining the backing allocation where no copy of the
    /// list shares it.
    pub fn clear(&mut self) {
        self.empty();
        self.reloaded = false;
        self.package_changed = false;
    }

    /// Drops the entries and spec changes, keeping their allocation when no
    /// copy of the list shares it and leaving a shared one to its copies, and
    /// returns the emptied body, which the list alone holds.
    fn empty(&mut self) -> &mut Body {
        if Arc::get_mut(&mut self.body).is_none() {
            self.body = Arc::default();
        }
        let body = Arc::make_mut(&mut self.body);
        body.entries.clear();
        body.specs.clear();
        body.replaced.clear();
        body.stored.clear();
        body
    }

    /// Derive a composition-invalidation record from `cow`'s staged overlay,
    /// reading each [`Patch`] against the still-pristine
    /// [`base`](super::CowData::base). Call it before
    /// [`CowData::commit`](super::CowData::commit), while the base still holds
    /// the pre-edit values the idempotence and field-surfacing checks compare
    /// against.
    ///
    /// A write of the value a field already holds records nothing, as C++
    /// `SdfLayer::SetField` records nothing for one. A field a write changed
    /// that the edit then put back, set back to its base value or added and
    /// erased, records [`FieldChange::Restored`], as C++ `SdfChangeList` keeps
    /// such a field among its changed info.
    pub fn from_overlay<T: AbstractData>(cow: &CowData<T>) -> ChangeList {
        let mut changes = ChangeList::new();
        changes.update(cow);
        changes
    }

    /// Refresh this list from `cow`'s staged overlay, clearing it first and reusing
    /// its buffer. The in-place counterpart of [`from_overlay`](Self::from_overlay):
    /// a layer keeps one record and refreshes it on each commit, and a commit
    /// whose observers keep the record hands it on and starts the next anew.
    pub(crate) fn update<T: AbstractData>(&mut self, cow: &CowData<T>) {
        let body = self.empty();
        let base = cow.base();
        let history = cow.history();
        for (path, patch) in cow.overlay() {
            let mut entry = ChangeEntry::default();
            let spec = match patch {
                Patch::Created { .. } if base.has_spec(path) => Some(SpecChange::Replaced),
                Patch::Created { .. } => Some(SpecChange::Created),
                Patch::Tombstone { .. } => Some(SpecChange::Removed),
                Patch::Edited { .. } => None,
            };
            if let Some(spec) = spec {
                body.specs.push((path.clone(), spec));
            }
            match patch {
                Patch::Created {
                    spec,
                    changed,
                    removal,
                    raised,
                    moved,
                    implicit,
                    ..
                } => {
                    entry.flags |= *raised;
                    entry.carried = *moved;
                    // A create over a pre-existing spec replaces it. Its removal
                    // flag records the tear-down, but the fields are the net of
                    // what the base held against what the new spec authors —
                    // the same base-versus-final-overlay model every other patch
                    // uses, so a field the replacement retains reads as a value
                    // change rather than as one that appeared.
                    let base_type = base.spec_type(path);
                    let replaced = base_type.is_some();
                    let base_fields = match replaced {
                        true => base.list_fields(path).unwrap_or_default(),
                        false => Vec::new(),
                    };
                    if let Some(ty) = base_type {
                        let removal = settle_covered(cow, path, removal.unwrap_or_default());
                        entry.flags |= remove_flag(base, path, ty, removal);
                    }
                    match spec.ty {
                        SpecType::Prim
                        | SpecType::Variant
                        | SpecType::VariantSet
                        | SpecType::Attribute
                        | SpecType::Relationship => {
                            // A created prim, variant or property carries its
                            // shape in the add flag; record every field but one
                            // holding what the spec reads as without it, as the
                            // `over` a create stamps. Over a fresh path every field
                            // is new, so only a replacement diffs against the base.
                            // Only a spec the edit authored wrote the fields it
                            // holds.
                            entry.flags |= add_flag(spec);
                            for (field, value) in &spec.fields {
                                let fallback =
                                    super::required_fallback(field, || Some(spec.ty)).as_ref() == Some(value);
                                if replaced {
                                    let written = *implicit && !fallback;
                                    let reorder = note_field_change(&mut entry, base, path, field, value, written);
                                    entry.flags |= reorder;
                                } else if !fallback {
                                    note_presence(&mut entry, field, *implicit);
                                }
                            }
                        }
                        _ => {
                            // The pseudo-root and the specs held beneath a
                            // property get no add flag; record each authored
                            // field that differs from the base — all of them on a
                            // fresh create.
                            for (field, value) in &spec.fields {
                                let reorder = note_field_change(&mut entry, base, path, field, value, *implicit);
                                entry.flags |= reorder;
                            }
                        }
                    }
                    // The other half of the net: what the base held and the new
                    // spec does not re-author is gone. A replacement keeps the
                    // spec, so every base field counts here — unlike a removal,
                    // which surfaces only what a consumer must see torn down.
                    // The removal took it, so no write changed it. A required
                    // field the new spec leaves unstored reads as its fallback.
                    for field in &base_fields {
                        if !spec.fields.iter().any(|(authored, _)| authored == field) {
                            match super::required_fallback(field, || Some(spec.ty)) {
                                Some(fallback) => match base.try_field(path, field) {
                                    Ok(Some(held)) if *held == fallback => {}
                                    Ok(_) => note_presence(&mut entry, field, false),
                                    Err(_) => entry.record(field, FieldChange::Value, false),
                                },
                                None => note_presence(&mut entry, field, false),
                            }
                        }
                    }
                    // A replacement writes every field into a spec the removal
                    // emptied, as C++ does, so each it authors is changed,
                    // one holding the base's value among them, but one holding
                    // what an empty spec reads as.
                    let authored = spec
                        .fields
                        .iter()
                        .filter(|(field, value)| {
                            replaced
                                && *implicit
                                && super::required_fallback(field, || Some(spec.ty)).as_ref() != Some(value)
                        })
                        .map(|(field, _)| field);
                    note_restored(&mut entry, changed.iter().chain(authored));
                }
                Patch::Tombstone { removal, carried } => {
                    entry.carried = *carried;
                    let removal = settle_covered(cow, path, *removal);
                    note_removal(&mut entry, base, path, removal);
                }
                Patch::Edited {
                    set,
                    erased,
                    changed,
                    raised,
                    ..
                } => {
                    // A replaced spec's child-name list reorders as it ends
                    // against the base. An edited one reorders for each write
                    // that permuted it (`raised`), whatever later writes
                    // did to it, as C++ `SdfChangeList` `DidReorderPrims` and
                    // `DidReorderProperties` set their flag for each such
                    // write.
                    entry.flags |= *raised;
                    // A field the spec requires reads alike stored as its
                    // fallback and unstored: a write or erase moving it
                    // between the two changes its storage alone.
                    let fallback = |field: &str| super::required_fallback(field, || base.spec_type(path));
                    for (field, value) in set {
                        let held = base.try_field(path, field);
                        if matches!(held, Ok(None)) && fallback(field).is_some_and(|fallback| fallback == *value) {
                            body.stored.push((path.clone(), field.clone()));
                        } else {
                            note_held_change(&mut entry, base, path, field, held, value, true);
                        }
                    }
                    // CowData only tombstones a field the base actually held, so
                    // every erased field is a real removal, one the spec
                    // requires reading as its fallback once erased.
                    for field in erased {
                        match fallback(field) {
                            Some(fallback) => match base.try_field(path, field) {
                                Ok(Some(held)) if *held == fallback => {
                                    body.stored.push((path.clone(), field.clone()));
                                }
                                Ok(Some(_)) => note_presence(&mut entry, field, true),
                                _ => entry.record(field, FieldChange::Value, true),
                            },
                            None => note_presence(&mut entry, field, true),
                        }
                    }
                    note_restored(&mut entry, changed);
                }
            }
            let mut raised = patch.raised();
            if let Some(history) = history.get(path) {
                raised |= note_history(&mut entry, path, history);
                // A variant lives more than once where its history closed an
                // entry before the latest.
                if path.is_variant_selection() && !history.prior.is_empty() {
                    let latest = patch.pending(base, path, None);
                    body.replaced.insert(path.clone(), lifetimes(history, &latest));
                }
            }
            // Only a write that changed the prim's variant sets wrote its
            // `variantSetChildren`.
            note_variant_sets(&mut entry, raised);
            if path.is_abs_root() {
                note_time_rate(&mut entry, path, cow);
            }
            // Each overlay path is distinct, so the derived entry is new — push it
            // directly (a patch that nets to nothing leaves an empty entry to drop).
            if !entry.is_empty() {
                body.entries.push((path.clone(), entry));
            }
        }
        // A path the edit left no patch at, a spec it created and removed
        // again or renamed away, reports the entries it closed there.
        for (path, history) in history {
            if cow.overlay().contains_key(path) {
                continue;
            }
            let mut entry = ChangeEntry::default();
            let raised = note_history(&mut entry, path, history);
            note_variant_sets(&mut entry, raised);
            if path.is_variant_selection() && !history.prior.is_empty() {
                body.replaced
                    .insert(path.clone(), lifetimes(history, &Entry::default()));
            }
            if path.is_abs_root() {
                note_time_rate(&mut entry, path, cow);
            }
            if !entry.is_empty() {
                body.entries.push((path.clone(), entry));
            }
        }
        if !cow.moves().is_empty() {
            Self::note_moves(&mut body.entries, cow.moves(), history);
        }
    }

    /// Weighs the namespace `moves` an edit made by the roots they leave, as
    /// C++ `Sdf_ChangeManager::DidMoveSpec` records each whatever the spec
    /// held: a moved prim is removed from its old path and added at its new
    /// one, both not inert. A rename hands the path it renames its role, so
    /// renames chained in one edit leave the first path and the last, while
    /// a reparent leaves the path it moved from as a root of its own. A root
    /// keeps its role's weight whatever the edit did there after, as C++
    /// keeps the move on the root's entry beside a later add or removal of
    /// its own weight. `history` holds the entries the edit closed at each
    /// path.
    fn note_moves(entries: &mut [(Path, ChangeEntry)], moves: &[(Path, Path)], history: &PathMap<History>) {
        // A spec a property's move carried, a relational attribute beneath a
        // moved relationship among them, came and went with the property,
        // whose entry alone records the move. An add or removal the edit
        // made there itself is closed in the path's history, and stays.
        let ends = ChangeFlags::ADD_PROPERTY | ChangeFlags::REMOVE_PROPERTY;
        let mut properties: Option<PathSet> = None;
        for (path, entry) in entries.iter_mut() {
            if !entry.carried || !entry.flags.intersects(ends) {
                continue;
            }
            let properties = properties.get_or_insert_with(|| {
                moves
                    .iter()
                    .filter(|(from, _)| from.is_property())
                    .flat_map(|(from, to)| [from.clone(), to.clone()])
                    .collect()
            });
            if iter::successors(path.parent(), Path::parent).any(|up| properties.contains(&up)) {
                let made = history.get(path).map_or(ChangeFlags::empty(), |history| {
                    history
                        .entries()
                        .fold(ChangeFlags::empty(), |flags, entry| flags | entry.flags)
                });
                entry.flags.remove(ends - made);
            }
        }
        // The weights are a prim's; a property's move leaves them as they are.
        if moves.iter().all(|(from, _)| from.is_property()) {
            return;
        }
        let mut added = PathSet::default();
        let mut removed = PathSet::default();
        // The roots a rename left, whose entry carries no add of its own.
        let mut renamed_to = PathSet::default();
        for (from, to) in moves {
            let renamed = from.parent() == to.parent();
            if !(renamed && added.remove(from)) {
                removed.insert(from.clone());
            }
            renamed_to.remove(from);
            if renamed {
                renamed_to.insert(to.clone());
            } else {
                renamed_to.remove(to);
            }
            added.insert(to.clone());
        }
        for (path, entry) in entries {
            // A root a rename left that the edit then erased lost its add with
            // the spec, and keeps the move's weight on the removal, which
            // C++ folds into the renamed entry. A reparent's add is an entry
            // of its own, and the removal after it keeps its own weight. A
            // rename's entry takes the removal of the spec it brought.
            let erased = renamed_to.contains(path)
                && history.get(path).is_some_and(|history| {
                    history
                        .entries()
                        .any(|entry| entry.renamed && entry.flags.intersects(ChangeFlags::REMOVE))
                });
            let add = added.contains(path) && !erased;
            let remove = removed.contains(path) || erased;
            for (role, inert, live) in [
                (add, ChangeFlags::ADD_INERT_PRIM, ChangeFlags::ADD_NON_INERT_PRIM),
                (
                    remove,
                    ChangeFlags::REMOVE_INERT_PRIM,
                    ChangeFlags::REMOVE_NON_INERT_PRIM,
                ),
            ] {
                if role && entry.flags.contains(inert) {
                    entry.flags.remove(inert);
                    entry.flags.insert(live);
                }
            }
        }
    }
}

/// Notes in `entry`, that of the pseudo-root `root`, what a change to the
/// layer's rate reports. C++ reports a `framesPerSecond` change as a
/// `timeCodesPerSecond` one too on a layer that authors no rate of its own,
/// since the rate falls back on it. That field stays unauthored, so it is
/// recorded as one the edit leaves as it was
/// ([`note_derived`](ChangeEntry::note_derived)), and
/// [`CHANGE_TIME_RATE`](ChangeFlags::CHANGE_TIME_RATE) says whether the
/// rate moved.
fn note_time_rate<T: AbstractData>(entry: &mut ChangeEntry, root: &Path, cow: &CowData<T>) {
    let fps = entry.changed(FieldKey::FramesPerSecond.as_str());
    let tcps = FieldKey::TimeCodesPerSecond.as_str();
    let tcps_changed = entry.changed(tcps);
    if fps && !tcps_changed && !cow.has_field(root, tcps) {
        entry.note_derived(tcps);
    }
    // Compare the effective rate before and after the edit, read
    // as composition reads it to retime arcs.
    if (fps || tcps_changed)
        && super::effective_time_codes_per_second(cow.base()) != super::effective_time_codes_per_second(cow)
    {
        entry.flags |= ChangeFlags::CHANGE_TIME_RATE;
    }
}

/// Notes in `entry`, at `path`, the change entries `history` closed there:
/// the flags they raised and the fields they wrote, whether a spec there
/// came and went, and what a property's rename in place made of the path.
/// Returns the flags they raised.
fn note_history(entry: &mut ChangeEntry, path: &Path, history: &History) -> ChangeFlags {
    let mut raised = ChangeFlags::empty();
    let mut added = false;
    for closed in history.entries() {
        raised |= closed.flags;
        // A spec added in one entry and removed in a later one came and went.
        added |= closed.flags.intersects(ChangeFlags::ADD);
        entry.transient |= added && closed.flags.intersects(ChangeFlags::REMOVE);
        note_restored(entry, &closed.writes);
    }
    entry.flags |= raised;
    if path.is_property() {
        let ends = ChangeFlags::ADD_PROPERTY | ChangeFlags::REMOVE_PROPERTY;
        // An earlier entry that removed a property keeps the path's removal,
        // which C++ reports whatever a rename made of the latest entry.
        let removed = history
            .prior
            .iter()
            .any(|closed| closed.flags.contains(ChangeFlags::REMOVE_PROPERTY));
        // A property arrived by renames in place, where no property was
        // removed, is the renamed one: C++ reports its entry as info.
        let arrived = history
            .current
            .as_ref()
            .is_some_and(|latest| latest.renamed && !latest.flags.intersects(ends));
        entry.rename = match (removed, arrived) {
            (true, _) => None,
            (false, true) => Some(Rename::In),
            (false, false) => history.left,
        };
    } else {
        // A prim arrived by a rename in place with no add of its own keeps
        // the renamed entry, which C++ reports as info.
        let arrived = history
            .current
            .as_ref()
            .is_some_and(|latest| latest.renamed && !latest.flags.intersects(ChangeFlags::ADD | ChangeFlags::REMOVE));
        entry.rename = match history.left {
            Some(Rename::Marker) => Some(Rename::Marker),
            _ => arrived.then_some(Rename::In),
        };
    }
    raised
}

/// Each lifetime of the spec at a path, the entries `history` closed there
/// and `latest`, the writes the path's patch stages, which join the last.
fn lifetimes(history: &History, latest: &Entry) -> Vec<Lifetime> {
    let mut lifetimes: Vec<Lifetime> = history
        .prior
        .iter()
        .map(|closed| Lifetime::new(closed.flags, &closed.writes))
        .collect();
    let current = history.current.as_ref();
    let earlier = current.map(|current| &current.writes);
    let later = (latest.writes.iter()).filter(|field| earlier.is_none_or(|earlier| !earlier.contains(*field)));
    let flags = current.map_or(latest.flags, |current| current.flags | latest.flags);
    lifetimes.push(Lifetime::new(flags, earlier.into_iter().flatten().chain(later)));
    lifetimes
}

/// Notes in `entry` the `variantSetChildren` of a spec whose writes raised
/// `flags` as written when one changed the prim's variant sets. The appends
/// that extend the list are silent, as C++ `SdfLayer::_PrimPushChild` makes
/// them.
fn note_variant_sets(entry: &mut ChangeEntry, flags: ChangeFlags) {
    if flags.contains(ChangeFlags::CHANGE_VARIANT_SETS) {
        let sets = ChildrenKey::VariantSetChildren.as_str();
        match entry.fields.get_mut(sets) {
            Some(held) => *held = Noted::new(held.change(), true),
            None => entry.fields.insert(field_token(sets), Noted::Restored),
        }
    }
}

/// Notes in `entry` how staging `value` at `path`.`field` changes the base,
/// by a write as `written` says, and returns the reorder flag a child-name
/// list holding the base's names in another order raises. Re-authoring an
/// unchanged value records no change, nor does one a field the base's spec
/// requires reads as unstored ([`required_fallback`](super::required_fallback)),
/// where the base stores none.
fn note_field_change(
    entry: &mut ChangeEntry,
    base: &dyn AbstractData,
    path: &Path,
    field: &str,
    value: &Value,
    written: bool,
) -> ChangeFlags {
    note_held_change(entry, base, path, field, base.try_field(path, field), value, written)
}

/// Notes in `entry` how staging `value` at `path`.`field` changes the base,
/// as [`note_field_change`] does, given `held`, the base's read of the field.
fn note_held_change(
    entry: &mut ChangeEntry,
    base: &dyn AbstractData,
    path: &Path,
    field: &str,
    held: Result<Option<Cow<'_, Value>>, DataError>,
    value: &Value,
    written: bool,
) -> ChangeFlags {
    let change = match &held {
        Ok(None) => match super::required_fallback(field, || base.spec_type(path)) {
            Some(fallback) if fallback == *value => return ChangeFlags::empty(),
            _ => FieldChange::Presence,
        },
        Ok(Some(held)) if **held != *value => FieldChange::Value,
        Ok(Some(_)) => return ChangeFlags::empty(),
        // A backend that cannot read the old value cannot say the field is
        // appearing. Reporting the weaker change keeps a read failure from
        // invalidating more than the edit itself would.
        Err(_) => FieldChange::Value,
    };
    let held = held.ok().flatten();
    let (moved, reorder) = children_change(field, held.as_deref(), value);
    entry.flags |= order_flag(field);
    entry.record(field, if moved { FieldChange::Order } else { change }, written);
    reorder
}

/// Notes in `entry` that `field` appeared or was removed, with the reorder it
/// makes, by a write as `written` says.
fn note_presence(entry: &mut ChangeEntry, field: &str, written: bool) {
    entry.flags |= order_flag(field);
    entry.record(field, FieldChange::Presence, written);
}

/// The token naming `field`, a static one for `specifier`, which every
/// created `def` records.
fn field_token(field: &str) -> tf::Token {
    const SPECIFIER: tf::Token = tf::Token::new(FieldKey::Specifier.as_str());
    if field == SPECIFIER.as_str() {
        SPECIFIER
    } else {
        tf::Token::from(field)
    }
}

/// The reorder flag any change to `primOrder` or `propertyOrder` raises, its
/// removal included (C++ `Sdf_ChangeManager::DidChangeField`).
fn order_flag(field: &str) -> ChangeFlags {
    if field == FieldKey::PrimOrder.as_str() {
        ChangeFlags::REORDER_CHILDREN
    } else if field == FieldKey::PropertyOrder.as_str() {
        ChangeFlags::REORDER_PROPERTIES
    } else {
        ChangeFlags::empty()
    }
}

/// Notes in `entry` each field of `changed`, those a write changed, as
/// written, and each it records no change of as put back
/// ([`Restored`](FieldChange::Restored)), a `primOrder` with its reorder. A
/// `propertyOrder` put back raises its reorder alone, as C++
/// `Sdf_ChangeManager::DidChangeField` reports no changed info for one. Of
/// the child-name lists only `variantSetChildren` and `mapperArgChildren`
/// are changed info there ([`reports`]): a prim or property child, or a
/// variant, added and removed again leaves its parent as it was.
fn note_restored<'a>(entry: &mut ChangeEntry, changed: impl IntoIterator<Item = &'a String>) {
    for field in changed {
        if super::is_bookkeeping_field(field) && !reports(field) {
            continue;
        }
        let written = entry.fields.get(field.as_str()).is_some_and(|noted| noted.written());
        if !written && field != FieldKey::PropertyOrder.as_str() {
            entry.note(field, FieldChange::Restored);
        }
        entry.flags |= order_flag(field);
    }
}

/// The reorder flag a permutation of the child-name list `field` raises:
/// `primChildren` reorders children, `propertyChildren` properties.
pub(super) fn children_flag(field: &str) -> ChangeFlags {
    if field == ChildrenKey::PrimChildren.as_str() {
        ChangeFlags::REORDER_CHILDREN
    } else if field == ChildrenKey::PropertyChildren.as_str() {
        ChangeFlags::REORDER_PROPERTIES
    } else {
        ChangeFlags::empty()
    }
}

/// Whether staging `new` over `old` in a child-name list only permutes it:
/// the same names in another order (C++ `_IsOrderChangeOnly`). The lists are
/// hashed only where their lengths and the first names they differ in allow
/// it.
pub(super) fn permutes(old: &Value, new: &Value) -> bool {
    let (Value::TokenVec(old), Value::TokenVec(new)) = (old, new) else {
        return false;
    };
    if old.len() != new.len() {
        return false;
    }
    let Some((was, now)) = old.iter().zip(new.iter()).find(|(was, now)| was != now) else {
        return false;
    };
    new.contains(was) && old.contains(now) && old.iter().collect::<HashSet<_>>() == new.iter().collect::<HashSet<_>>()
}

/// How staging `new` over a different `old` in a children field orders it:
/// whether the entries both lists hold come in another order, whatever
/// entries were added or removed, and the reorder flag that raises. Only a
/// `primChildren` or `propertyChildren` list holding the same names in
/// another order raises the flag (C++ `_IsOrderChangeOnly`); a child spec
/// that comes or goes reports itself through its own entry.
fn children_change(field: &str, old: Option<&Value>, new: &Value) -> (bool, ChangeFlags) {
    match (old, new) {
        (Some(Value::TokenVec(old)), Value::TokenVec(new)) if ChildrenKey::from_name(field).is_some() => {
            list_change(old, new, children_flag(field))
        }
        (Some(Value::PathVec(old)), Value::PathVec(new)) if ChildrenKey::from_name(field).is_some() => {
            list_change(old, new, children_flag(field))
        }
        _ => (false, ChangeFlags::empty()),
    }
}

/// [`children_change`] over the entries of one list, raising `flag` for a
/// permutation.
fn list_change<T: Eq + Hash>(old: &[T], new: &[T], flag: ChangeFlags) -> (bool, ChangeFlags) {
    // A list that only grew at its end keeps its order. TODO(perf): every
    // other change hashes both lists.
    if new.starts_with(old) {
        return (false, ChangeFlags::empty());
    }
    let (old_names, new_names) = (old.iter().collect::<HashSet<_>>(), new.iter().collect::<HashSet<_>>());
    let moved = !old
        .iter()
        .filter(|name| new_names.contains(name))
        .eq(new.iter().filter(|name| old_names.contains(name)));
    let permuted = old.len() == new.len() && old_names == new_names;
    (moved, if moved && permuted { flag } else { ChangeFlags::empty() })
}

/// Record the removal of the spec currently at `path` in `data` into `entry`:
/// OR in its removal flag and surface the authored fields the classifier needs to
/// see torn down, so a structural removal reaches it with the same `info_changed`
/// signal the matching add carries.
///
/// A prim, variant or variant set removal surfaces every authored field
/// (except the auto-stamped `specifier`) — an `over` or a variant that
/// carried `references` / `active` must reach the significant-tier
/// classifier. A property removal surfaces only a torn-down `targetPaths` /
/// `connectionPaths`, which restales the composed targets a query memoized; an
/// attribute's value fields are not info changes on removal, so surfacing them
/// would misreport the removal as a changed-info edit on a property that no
/// longer exists. The pseudo-root and the specs held beneath a property carry
/// no removal flag and no fields, and neither does a spec a significant
/// removal of an ancestor covers, but for a relational attribute's torn-down
/// targets, on an entry marked [`carried`](ChangeEntry::carried).
//
// TODO(perf): the prim path's `list_fields` allocates a `Vec<String>` and clones
// every field name on the `Data` backend, and `note_field` re-interns each
// survivor; a borrowing field-name iterator on `AbstractData` would drop the Vec
// and the clones (the token intern stays, since the backend keys are `String`).
fn note_removal(entry: &mut ChangeEntry, data: &dyn AbstractData, path: &Path, removal: Removal) {
    let ty = data.spec_type(path);
    if removal == Removal::Covered {
        if path.as_str().contains('[') && matches!(ty, Some(SpecType::Attribute | SpecType::Relationship)) {
            note_torn_targets(entry, data, path);
            entry.carried |= !entry.fields.is_empty();
        }
        return;
    }
    match ty {
        Some(ty @ (SpecType::Prim | SpecType::Variant | SpecType::VariantSet)) => {
            let fields = data.list_fields(path).unwrap_or_default();
            entry.flags |= remove_flag(data, path, ty, removal);
            for field in fields.iter().filter(|field| *field != FieldKey::Specifier.as_str()) {
                entry.note_torn(field);
            }
        }
        Some(SpecType::Attribute | SpecType::Relationship) => {
            entry.flags |= ChangeFlags::REMOVE_PROPERTY;
            note_torn_targets(entry, data, path);
        }
        _ => {}
    }
}

/// Records the targets and connections that went with the property `data`
/// holds at `path`.
fn note_torn_targets(entry: &mut ChangeEntry, data: &dyn AbstractData, path: &Path) {
    for field in [FieldKey::TargetPaths, FieldKey::ConnectionPaths] {
        if data.has_field(path, field.as_str()) {
            entry.note_torn(field.as_str());
        }
    }
}

/// The add flag a created `spec` implies, by its final type, specifier and
/// type name: an untyped `over` prim, variant or variant set is an inert add,
/// any other a non-inert one (C++ `SdfPrimSpec::_New`, and
/// `Sdf_ChangeManager::DidAddSpec`, which reports a variant selection path as
/// a prim), an attribute/relationship a property add. The pseudo-root and the
/// specs held beneath a property imply no add flag.
//
// TODO: C++ weighs a prim's add by the specifier and type name it is
// created with, and reports a later write of either as a field change. A
// spec the edit authored is weighed here as it stands when its entry
// closes, so a `def` written to `over` before a removal reads as an inert
// add. Weighing at creation needs the constructor's fields at `create_spec`.
pub(super) fn add_flag(spec: &SpecData) -> ChangeFlags {
    add_flag_by(spec.ty, |key| spec.get(key.as_str()).map(Cow::Borrowed))
}

/// The add flag of the spec at `path` in `data`, as [`add_flag`] weighs a
/// created one, or none where `data` holds no spec there.
pub(super) fn add_flag_at(data: &dyn AbstractData, path: &Path) -> ChangeFlags {
    match data.spec_type(path) {
        Some(ty) => add_flag_by(ty, |key| data.try_field(path, key.as_str()).ok().flatten()),
        None => ChangeFlags::empty(),
    }
}

/// The add flag of a spec of type `ty` whose fields `field` reads, as
/// [`add_flag`] weighs it.
fn add_flag_by<'a>(ty: SpecType, field: impl Fn(FieldKey) -> Option<Cow<'a, Value>>) -> ChangeFlags {
    match ty {
        SpecType::Prim | SpecType::Variant | SpecType::VariantSet => {
            let over = !defining(field(FieldKey::Specifier).as_deref());
            let typed = matches!(field(FieldKey::TypeName).as_deref(), Some(Value::Token(name)) if !name.is_empty());
            match over && !typed {
                true => ChangeFlags::ADD_INERT_PRIM,
                false => ChangeFlags::ADD_NON_INERT_PRIM,
            }
        }
        SpecType::Attribute | SpecType::Relationship => ChangeFlags::ADD_PROPERTY,
        _ => ChangeFlags::empty(),
    }
}

/// `removal` of the spec at `path` as the commit weighs it: a
/// [`Covered`](Removal::Covered) spec stays covered while the not-inert
/// removal of an owner above it stands in `cow`'s overlay, every owner
/// between them removed too. A root that never reached the base leaves no
/// patch, and a spec it covered reports its own removal,
/// [`Alone`](Removal::Alone).
fn settle_covered<T: AbstractData>(cow: &CowData<T>, path: &Path, removal: Removal) -> Removal {
    if removal != Removal::Covered {
        return removal;
    }
    let mut owner = owner(path);
    while let Some(path) = owner {
        match cow.overlay().get(&path).and_then(Patch::removal) {
            Some(Removal::NonInert) => return Removal::Covered,
            Some(_) => owner = self::owner(&path),
            None => break,
        }
    }
    Removal::Alone
}

/// The spec whose children field lists the spec at `path`: a variant's
/// variant set (`/A{v=x}` to `/A{v=}`), and any other spec's namespace
/// parent.
fn owner(path: &Path) -> Option<Path> {
    match path.variant_selection() {
        Some((set, selection)) if !selection.is_empty() => path.parent()?.append_variant_selection(set, "").ok(),
        _ => path.parent(),
    }
}

/// The removal flag for the spec of type `ty` at `path` in `data`, which the
/// edit removed as `removal` weighs it. A prim, variant or variant set
/// removal the edit weighed is inert or not as it says
/// (`Sdf_ChangeManager::DidRemoveSpec` reports a variant selection path as a
/// prim). One weighed [`Alone`](Removal::Alone) is inert as the spec is,
/// the children of a prim or variant set aside (C++ `SdfLayer::_IsInert`),
/// and one that fails to decode is not. The pseudo-root, the specs held
/// beneath a property and a [`Covered`](Removal::Covered) spec carry no
/// removal flag.
pub(super) fn remove_flag(data: &dyn AbstractData, path: &Path, ty: SpecType, removal: Removal) -> ChangeFlags {
    match ty {
        SpecType::Prim | SpecType::Variant | SpecType::VariantSet => {
            let inert = match removal {
                Removal::Covered => return ChangeFlags::empty(),
                Removal::Alone => super::is_inert(data, path, Some(ty), true).unwrap_or(false),
                Removal::Inert => true,
                Removal::NonInert => false,
            };
            match inert {
                true => ChangeFlags::REMOVE_INERT_PRIM,
                false => ChangeFlags::REMOVE_NON_INERT_PRIM,
            }
        }
        SpecType::Attribute | SpecType::Relationship if removal != Removal::Covered => ChangeFlags::REMOVE_PROPERTY,
        _ => ChangeFlags::empty(),
    }
}

/// Whether a `specifier` field holding `value` makes its prim a `def` or a
/// `class`. As C++ reads one, any other value falls back on `over`.
fn defining(value: Option<&Value>) -> bool {
    matches!(value, Some(Value::Specifier(Specifier::Def | Specifier::Class)))
}

/// The shape flag a field write implies. Target/connection edits set a
/// dedicated bit; ordinary metadata sets none.
///
/// `CHANGE_RELATIONSHIP_TARGETS` routes a `targetPaths` write to the property
/// branch of `pcp::Changes::effects_of`, which drops the memoized resolved
/// targets of the affected prims: the owner and each dependent that reads the
/// site through an arc. The next query recomposes them.
fn flag_for_field(field: &str) -> ChangeFlags {
    if field == FieldKey::TargetPaths.as_str() {
        ChangeFlags::CHANGE_RELATIONSHIP_TARGETS
    } else if field == FieldKey::ConnectionPaths.as_str() {
        ChangeFlags::CHANGE_ATTRIBUTE_CONNECTION
    } else {
        ChangeFlags::empty()
    }
}

/// Whether C++ reports a write of `field` as changed info: every field but
/// `propertyOrder` and the child-name lists other than `variantSetChildren`
/// and the mapper lists (C++ `Sdf_ChangeManager::DidChangeField`).
fn reports(field: &str) -> bool {
    // Every child-name list is named `...Children`.
    if !field.ends_with("Children") {
        return field != FieldKey::PropertyOrder.as_str();
    }
    match ChildrenKey::from_name(field) {
        Some(key) => matches!(
            key,
            ChildrenKey::VariantSetChildren | ChildrenKey::MapperChildren | ChildrenKey::MapperArgChildren
        ),
        None => field != FieldKey::PropertyOrder.as_str(),
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    use crate::sdf::spec::remove_spec;
    use crate::sdf::{self, copy_spec_within, move_spec};
    use crate::sdf::{
        AttributeSpec, ChildEntry, ChildrenKey, Data, PathListOp, PrimSpec, PrimSpecMut, ReferenceListOp,
        RelationshipSpec, StringListOp, Variability, copy_spec,
    };

    /// The flags that reorder a prim's children or its properties.
    const REORDERS: ChangeFlags = ChangeFlags::REORDER_CHILDREN.union(ChangeFlags::REORDER_PROPERTIES);

    fn p(s: &str) -> Path {
        Path::new(s).expect("valid path")
    }

    /// The derived entry at `path`.
    fn entry_at<'a>(cl: &'a ChangeList, path: &str) -> &'a ChangeEntry {
        cl.iter()
            .find_map(|(pp, e)| (pp == &p(path)).then_some(e))
            .expect("an entry at the path")
    }

    /// Whether the derived entry at `path` carries `flag`.
    fn has_flag(cl: &ChangeList, path: &str, flag: ChangeFlags) -> bool {
        cl.iter().any(|(pp, e)| pp == &p(path) && e.flags.contains(flag))
    }

    /// An entry lists its fields sorted and once each, whether it holds one
    /// or several: a field noted again merges into the one held, and fields
    /// added on either side of the first keep their order.
    #[test]
    fn entry_fields_sorted() {
        let mut entry = ChangeEntry::default();
        entry.note("kind", FieldChange::Restored);
        entry.note("kind", FieldChange::Value);
        assert_eq!(
            entry.fields().collect::<Vec<_>>(),
            [(&tf::Token::from("kind"), FieldChange::Value)]
        );
        entry.note("typeName", FieldChange::Presence);
        entry.note("active", FieldChange::Value);
        entry.note("kind", FieldChange::Presence);
        let fields: Vec<_> = entry.fields().map(|(field, change)| (field.as_str(), change)).collect();
        assert_eq!(
            fields,
            [
                ("active", FieldChange::Value),
                ("kind", FieldChange::Presence),
                ("typeName", FieldChange::Presence),
            ]
        );
        assert!(entry.changed("typeName") && !entry.changed("specifier"));
    }

    /// Whether the derived entry at `path` records a removal of any kind.
    fn removes(cl: &ChangeList, path: &str) -> bool {
        cl.iter()
            .any(|(pp, e)| pp == &p(path) && e.flags.intersects(ChangeFlags::REMOVE))
    }

    fn references(field: &str) -> bool {
        field == FieldKey::References.as_str()
    }

    fn specifier(field: &str) -> bool {
        field == FieldKey::Specifier.as_str()
    }

    /// Stage `author`'s edits in a fresh [`CowData`] overlay over `base`, then
    /// derive the change record from the staged overlay — the path a layer takes
    /// at commit, before flushing the overlay into the backend.
    fn derive(base: Data, author: impl FnOnce(&mut CowData<Data>)) -> ChangeList {
        let mut cow = CowData::new(base);
        author(&mut cow);
        ChangeList::from_overlay(&cow)
    }

    /// Each spec an edit creates, removes or replaces is recorded with what
    /// happened to it, whatever its type, one holding no field included, so
    /// an edit of such specs alone is no empty record.
    /// A copy of a change list shares its entries, and a write to either
    /// copy, or a clear of it, leaves the other as it was.
    #[test]
    fn copy_shares_entries() {
        let mut cl = ChangeList::new();
        cl.entry_mut(&p("/A")).flags |= ChangeFlags::ADD_INERT_PRIM;
        let copy = cl.clone();
        assert!(Arc::ptr_eq(&cl.body, &copy.body));
        cl.entry_mut(&p("/B"));
        assert_eq!(cl.entries().len(), 2);
        assert_eq!(copy.entries().len(), 1);
        let kept = cl.clone();
        cl.clear();
        assert!(cl.is_empty());
        assert_eq!(kept.entries().len(), 2);
    }

    #[test]
    fn spec_lifecycle() {
        let mut base = Data::rooted();
        base.create_spec(p("/A.r[/Gone]"), SpecType::RelationshipTarget);
        base.create_spec(p("/A.r[/Kept]"), SpecType::RelationshipTarget);
        let changes = derive(base, |cow| {
            cow.create_spec(p("/A.r[/New]"), SpecType::RelationshipTarget);
            cow.erase_spec(&p("/A.r[/Gone]"));
            cow.create_spec(p("/A.r[/Kept]"), SpecType::Connection);
            cow.create_spec(p("/A.r[/Brief]"), SpecType::RelationshipTarget);
            cow.erase_spec(&p("/A.r[/Brief]"));
        });
        assert!(changes.entries().is_empty());
        assert!(!changes.is_empty() && changes.changes_content());
        let mut specs: Vec<_> = changes
            .specs()
            .iter()
            .map(|(path, change)| (path.as_str(), *change))
            .collect();
        specs.sort_by_key(|(path, _)| *path);
        assert_eq!(
            specs,
            [
                ("/A.r[/Gone]", SpecChange::Removed),
                ("/A.r[/Kept]", SpecChange::Replaced),
                ("/A.r[/New]", SpecChange::Created),
            ]
        );
    }

    /// A child list that gains or loses names does not only permute it, and
    /// says so before hashing either list.
    #[test]
    fn permutes_same_names() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|&name| tf::Token::from(name)).collect());
        assert!(permutes(&names(&["a", "b"]), &names(&["b", "a"])));
        assert!(!permutes(&names(&["a", "b", "c"]), &names(&["b", "a"])));
        assert!(!permutes(&names(&["a", "b"]), &names(&["a", "b"])));
        assert!(!permutes(&names(&["a", "b"]), &names(&["c", "a"])));
        assert!(!permutes(&names(&["a", "b", "c"]), &names(&["b", "a", "d"])));
        assert!(permutes(&names(&["a", "b", "a"]), &names(&["b", "b", "a"])));
    }

    /// `presence_changed` separates a field appearing or disappearing from one
    /// re-authored in place. The mechanism is field-agnostic, so any field with
    /// two distinct values exercises it.
    #[test]
    fn presence_split_from_value() {
        let field = FieldKey::Kind.as_str();
        let mut base = Data::rooted();
        base.create_spec(p("/P"), SpecType::Prim);

        // Authoring the field where the base held none is a presence change.
        let added = derive(base.clone(), |cow| {
            cow.set_field(&p("/P"), field, Value::token("component"));
        });
        let entry = entry_at(&added, "/P");
        assert!(entry.changed(field));
        assert!(entry.presence_changed().any(|f| f == field));

        // Re-authoring it with a different value is not.
        base.set_field(&p("/P"), field, Value::token("component"));
        let edited = derive(base.clone(), |cow| {
            cow.set_field(&p("/P"), field, Value::token("assembly"));
        });
        let entry = entry_at(&edited, "/P");
        assert!(entry.changed(field));
        assert!(
            entry.presence_changed().next().is_none(),
            "a value edit leaves presence alone: {:?}",
            entry.presence_changed().collect::<Vec<_>>()
        );

        // Erasing it is a presence change again.
        let erased = derive(base, |cow| {
            cow.erase_field(&p("/P"), field);
        });
        assert!(entry_at(&erased, "/P").presence_changed().any(|f| f == field));
    }

    /// A root entry raises `CHANGE_TIME_RATE` when the edit moves the
    /// effective rate, read as composition reads it. A `framesPerSecond` edit
    /// beside an authored rate or one that lands on the 24 default moves
    /// nothing, and neither does an authored rate set and put back in the
    /// same edit.
    #[test]
    fn time_rate_flag() {
        let (tcps, fps) = (
            FieldKey::TimeCodesPerSecond.as_str(),
            FieldKey::FramesPerSecond.as_str(),
        );
        let root = Path::abs_root();
        let rate = Value::Double(24.0);
        let unreadable = [(tcps, Value::Int(24)), (fps, Value::Double(12.0))];
        /// Root fields, each with the value it holds or is set to.
        type Fields<'a, T> = &'a [(&'a str, T)];
        let cases: [(Fields<'_, Value>, Fields<'_, f64>, bool); 5] = [
            (&[], &[(fps, 30.0)], true),
            (&[], &[(fps, 24.0)], false),
            (&[(tcps, rate.clone())], &[(fps, 30.0)], false),
            (&[(tcps, rate)], &[(tcps, 48.0), (tcps, 24.0), (fps, 30.0)], false),
            (&unreadable, &[(fps, 30.0)], true),
        ];
        for (held, edits, moves) in cases {
            let mut base = Data::rooted();
            for (field, value) in held {
                base.set_field(&root, field, value.clone());
            }
            let changes = derive(base, |cow| {
                for (field, value) in edits {
                    cow.set_field(&root, field, Value::Double(*value));
                }
            });
            let flags = entry_at(&changes, "/").flags;
            assert_eq!(
                flags.contains(ChangeFlags::CHANGE_TIME_RATE),
                moves,
                "{held:?} {edits:?}"
            );
        }
    }

    /// Replacing a spec nets the base against the final overlay: a field the
    /// replacement retains changed value at most, so it must not be left looking
    /// like it appeared, while one the replacement drops did disappear.
    #[test]
    fn replacement_nets_presence() {
        let kept = FieldKey::Kind.as_str();
        let dropped = FieldKey::Documentation.as_str();
        let mut base = Data::rooted();
        base.create_spec(p("/P"), SpecType::Prim);
        base.set_field(&p("/P"), kept, Value::token("component"));
        base.set_field(&p("/P"), dropped, Value::String("gone".into()));

        // Re-create the spec carrying a new value for `kept` and nothing else.
        let cl = derive(base, |cow| {
            cow.create_spec(p("/P"), SpecType::Prim);
            cow.set_field(&p("/P"), kept, Value::token("assembly"));
        });

        let entry = entry_at(&cl, "/P");
        let presence: Vec<_> = entry.presence_changed().map(tf::Token::as_str).collect();
        assert_eq!(presence, [dropped], "only the dropped field flipped presence");
        assert!(entry.changed(kept), "the retained field still changed value");
    }

    /// A property replacement nets every field the base held, not just the
    /// subset a genuine removal surfaces: re-creating an attribute wipes its
    /// `typeName`, and a consumer told only about the value fields would hear
    /// nothing at all.
    #[test]
    fn property_replacement_nets_all() {
        let mut base = Data::rooted();
        base.create_spec(p("/P"), SpecType::Prim);
        base.create_spec(p("/P.attr"), SpecType::Attribute);
        base.set_field(&p("/P.attr"), FieldKey::TypeName.as_str(), Value::token("float"));
        base.set_field(&p("/P.attr"), FieldKey::Default.as_str(), Value::Double(1.0));

        // Re-create the attribute carrying the same `default` and no type.
        let cl = derive(base, |cow| {
            cow.create_spec(p("/P.attr"), SpecType::Attribute);
            cow.set_field(&p("/P.attr"), FieldKey::Default.as_str(), Value::Double(1.0));
        });

        let entry = entry_at(&cl, "/P.attr");
        assert!(
            entry.changed(FieldKey::TypeName.as_str()),
            "the wiped type is a change: {:?}",
            entry.info_changed().collect::<Vec<_>>()
        );
        assert!(entry.presence_changed().any(|f| f == FieldKey::TypeName.as_str()));
    }

    /// Authors an `over` carrying a `references` opinion into `cow` in one
    /// window, the way `define_prim` / `override_prim` + `add_reference` do.
    fn create_over_with_reference(cow: &mut impl AbstractData, path: &Path) {
        cow.create_spec(path.clone(), SpecType::Prim);
        cow.set_field(path, FieldKey::Specifier.as_str(), Value::Specifier(Specifier::Over));
        cow.set_field(
            path,
            FieldKey::References.as_str(),
            Value::ReferenceListOp(ReferenceListOp::default()),
        );
    }

    #[test]
    fn created_over_records_arc_not_specifier() {
        let cl = derive(Data::new(), |c| create_over_with_reference(c, &p("/X")));
        let entry = &cl.entries()[0].1;
        assert!(entry.flags.contains(ChangeFlags::ADD_INERT_PRIM));
        assert!(entry.info_changed().any(|t| references(t)));
        assert!(!entry.info_changed().any(|t| specifier(t)));
    }

    /// A created `over` with only its auto-stamped `specifier` records the add
    /// and no spurious `specifier` change — the auto-created-ancestor case.
    #[test]
    fn created_over_suppresses_specifier() {
        let cl = derive(Data::new(), |c| {
            c.create_spec(p("/X"), SpecType::Prim);
            c.set_field(
                &p("/X"),
                FieldKey::Specifier.as_str(),
                Value::Specifier(Specifier::Over),
            );
        });
        let entry = &cl.entries()[0].1;
        assert!(entry.flags.contains(ChangeFlags::ADD_INERT_PRIM));
        assert!(entry.info_changed().next().is_none());
    }

    /// A created `def`/`class` is a non-inert add; an attribute or relationship
    /// is a property add.
    #[test]
    fn add_flag_by_kind() {
        let cl = derive(Data::new(), |c| {
            c.create_spec(p("/D"), SpecType::Prim);
            c.set_field(&p("/D"), FieldKey::Specifier.as_str(), Value::Specifier(Specifier::Def));
            c.create_spec(p("/D.attr"), SpecType::Attribute);
        });
        let prim = cl.iter().find(|(path, _)| path == &p("/D")).expect("prim entry");
        assert!(prim.1.flags.contains(ChangeFlags::ADD_NON_INERT_PRIM));
        let attr = cl.iter().find(|(path, _)| path == &p("/D.attr")).expect("attr entry");
        assert!(attr.1.flags.contains(ChangeFlags::ADD_PROPERTY));
    }

    /// Erasing an `over` surfaces its authored fields (except `specifier`), so a
    /// structural removal carries the same signal as the matching add. One
    /// holding an arc is not an inert removal (C++ `SdfLayer::_IsInert`).
    #[test]
    fn erased_over_records_fields() {
        let mut base = Data::new();
        base.create_spec(p("/X"), SpecType::Prim);
        base.set_field(
            &p("/X"),
            FieldKey::Specifier.as_str(),
            Value::Specifier(Specifier::Over),
        );
        base.set_field(
            &p("/X"),
            FieldKey::References.as_str(),
            Value::ReferenceListOp(ReferenceListOp::default()),
        );

        let cl = derive(base, |c| c.erase_spec(&p("/X")));
        let entry = &cl.entries()[0].1;
        assert!(entry.flags.contains(ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(entry.info_changed().any(|t| references(t)));
        assert!(!entry.info_changed().any(|t| specifier(t)));
    }

    /// Erasing a relationship spec surfaces its `targetPaths` (and the
    /// relationship-target shape flag), so removing the strongest opinion
    /// restales the composed targets a query memoized — symmetric with the add.
    #[test]
    fn erased_relationship_records_targets() {
        let mut base = Data::new();
        base.create_spec(p("/P.rel"), SpecType::Relationship);
        base.set_field(
            &p("/P.rel"),
            FieldKey::TargetPaths.as_str(),
            Value::PathListOp(PathListOp::default()),
        );

        let cl = derive(base, |c| c.erase_spec(&p("/P.rel")));
        let entry = &cl.entries()[0].1;
        assert!(entry.flags.contains(ChangeFlags::REMOVE_PROPERTY));
        assert!(entry.flags.contains(ChangeFlags::CHANGE_RELATIONSHIP_TARGETS));
        assert!(entry.info_changed().any(|t| t == FieldKey::TargetPaths.as_str()));
    }

    /// Replacing an existing `over` (which carried a composition arc) by
    /// re-creating it as a plain `over` surfaces the dropped `references` field,
    /// so the teardown is not lost — a create-over-base is symmetric with an
    /// erase.
    #[test]
    fn recreated_over_records_dropped_field() {
        let mut base = Data::new();
        base.create_spec(p("/X"), SpecType::Prim);
        base.set_field(
            &p("/X"),
            FieldKey::Specifier.as_str(),
            Value::Specifier(Specifier::Over),
        );
        base.set_field(
            &p("/X"),
            FieldKey::References.as_str(),
            Value::ReferenceListOp(ReferenceListOp::default()),
        );

        // Re-create /X as a plain `over` with no references, in one window.
        let cl = derive(base, |c| {
            c.create_spec(p("/X"), SpecType::Prim);
            c.set_field(
                &p("/X"),
                FieldKey::Specifier.as_str(),
                Value::Specifier(Specifier::Over),
            );
        });
        let entry = &cl.entries()[0].1;
        assert!(
            entry
                .flags
                .contains(ChangeFlags::REMOVE_NON_INERT_PRIM | ChangeFlags::ADD_INERT_PRIM)
        );
        assert!(entry.info_changed().any(|t| references(t)));
    }

    /// A spec created (with field writes) and erased in the same window never
    /// reaches the base, and reports its add, its removal and the fields it
    /// held, each put back, as C++ keeps an entry for the add and one for the
    /// removal.
    #[test]
    fn created_then_erased() {
        let cl = derive(Data::new(), |c| {
            create_over_with_reference(c, &p("/X"));
            c.erase_spec(&p("/X"));
        });
        assert!(cl.specs().is_empty());
        let [(path, entry)] = cl.entries() else {
            panic!("one entry: {:?}", cl.entries());
        };
        assert_eq!(*path, p("/X"));
        assert!(
            entry
                .flags
                .contains(ChangeFlags::ADD_INERT_PRIM | ChangeFlags::REMOVE_NON_INERT_PRIM)
        );
        assert!(entry.info_changed().any(|t| references(t)));
        assert!(entry.fields().all(|(_, change)| change == FieldChange::Restored));
    }

    /// A reorder of a spec's children before its erase stands with the
    /// removal, as C++ keeps it on the removal's entry.
    #[test]
    fn reorder_then_erase() {
        let mut base = Data::new();
        base.create_spec(p("/A"), SpecType::Prim);
        let children = Value::TokenVec(vec![tf::Token::from("B"), tf::Token::from("C")].into());
        base.set_field(&p("/A"), ChildrenKey::PrimChildren.as_str(), children);
        let cl = derive(base, |c| {
            let reversed = Value::TokenVec(vec![tf::Token::from("C"), tf::Token::from("B")].into());
            c.set_field(&p("/A"), ChildrenKey::PrimChildren.as_str(), reversed);
            c.erase_spec(&p("/A"));
        });
        assert!(has_flag(&cl, "/A", ChangeFlags::REORDER_CHILDREN));
    }

    /// Writes a nested overlay made to a spec it created and erased reach
    /// the overlay it commits into, which reports them at its own commit.
    #[test]
    fn nested_created_then_erased() {
        let mut outer = CowData::new(Data::new());
        let mut inner = CowData::new(&mut outer);
        create_over_with_reference(&mut inner, &p("/X"));
        inner.erase_spec(&p("/X"));
        inner.commit();
        let cl = ChangeList::from_overlay(&outer);
        assert!(cl.specs().is_empty());
        assert!(has_flag(
            &cl,
            "/X",
            ChangeFlags::ADD_INERT_PRIM | ChangeFlags::REMOVE_NON_INERT_PRIM
        ));
        assert!(cl.entries()[0].1.info_changed().any(|t| references(t)));
    }

    /// Re-creating (replacing) a pre-existing spec and then erasing it in one
    /// window still records the removal: the overlay tombstones the base spec,
    /// unlike a fresh create+erase that leaves no trace.
    #[test]
    fn recreated_then_erased_records_removal() {
        let mut base = Data::new();
        base.create_spec(p("/X"), SpecType::Prim);
        base.set_field(
            &p("/X"),
            FieldKey::Specifier.as_str(),
            Value::Specifier(Specifier::Over),
        );

        let cl = derive(base, |c| {
            c.create_spec(p("/X"), SpecType::Prim);
            c.erase_spec(&p("/X"));
        });
        assert!(cl.entries()[0].1.flags.contains(ChangeFlags::REMOVE_INERT_PRIM));
    }

    /// A typed `over` is not inert: creating or erasing it records a
    /// non-inert prim change (C++ `SdfPrimSpec::_New`, `SdfLayer::_IsInert`).
    #[test]
    fn typed_over_non_inert() {
        let added = derive(Data::rooted(), |c| {
            PrimSpec::new(c, "/X", Specifier::Over, "Xform").unwrap();
        });
        assert!(has_flag(&added, "/X", ChangeFlags::ADD_NON_INERT_PRIM));
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/X", Specifier::Over, "Xform").unwrap();
        let removed = derive(base, |c| {
            remove_spec(c, &p("/X")).unwrap();
        });
        assert!(has_flag(&removed, "/X", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(entry_at(&removed, "/X").changed(FieldKey::TypeName.as_str()));
    }

    /// A removed prim is weighed with its subtree (C++ `SdfLayer::_DeleteSpec`
    /// with `_IsInertSubtree`). A defining or valued spec beneath an `over`
    /// makes its removal significant, and the root records it alone. An
    /// inert subtree records each spec's removal, a property holding only
    /// the fields it requires among them. A `kind` makes an `over` alone
    /// significant, and so does a `custom` property beneath it.
    #[test]
    fn removal_weighs_subtree() {
        let mut base = Data::rooted();
        PrimSpec::over(&mut base, "/A/B").unwrap();
        AttributeSpec::new(&mut base, "/A/B.x", "double", Variability::Varying, false).unwrap();
        PrimSpec::new(&mut base, "/A/C", Specifier::Def, "").unwrap();
        PrimSpec::over(&mut base, "/K").unwrap();
        base.set_field(&p("/K"), FieldKey::Kind.as_str(), Value::token("component"));
        PrimSpec::over(&mut base, "/M/N").unwrap();
        AttributeSpec::new(&mut base, "/M/N.x", "double", Variability::Varying, false).unwrap();
        PrimSpec::over(&mut base, "/U/V").unwrap();
        AttributeSpec::new(&mut base, "/U/V.y", "double", Variability::Varying, true).unwrap();
        let cl = derive(base, |c| {
            for path in ["/A", "/K", "/M", "/U"] {
                remove_spec(c, &p(path)).unwrap();
            }
        });
        let mut removals: Vec<(&str, ChangeFlags)> = cl
            .iter()
            .filter(|(_, e)| e.flags.intersects(ChangeFlags::REMOVE))
            .map(|(path, e)| (path.as_str(), e.flags))
            .collect();
        removals.sort_unstable_by_key(|(path, _)| *path);
        assert_eq!(
            removals,
            [
                ("/A", ChangeFlags::REMOVE_NON_INERT_PRIM),
                ("/K", ChangeFlags::REMOVE_NON_INERT_PRIM),
                ("/M", ChangeFlags::REMOVE_INERT_PRIM),
                ("/M/N", ChangeFlags::REMOVE_INERT_PRIM),
                ("/M/N.x", ChangeFlags::REMOVE_PROPERTY),
                ("/U", ChangeFlags::REMOVE_NON_INERT_PRIM),
            ]
        );
        // Every spec removed is recorded, those a significant removal
        // covers among them.
        assert!(
            cl.specs()
                .iter()
                .any(|(path, change)| *path == p("/A/B.x") && *change == SpecChange::Removed)
        );
    }

    /// The weight follows the removals the edit made, in order, as C++
    /// records each `_DeleteSpec`. A defining child removed first records its
    /// own removal and leaves its parent's inert. A spec removed, recreated
    /// and removed again keeps the greater weight.
    #[test]
    fn removal_weight_history() {
        let mut base = Data::rooted();
        PrimSpec::over(&mut base, "/A").unwrap();
        PrimSpec::new(&mut base, "/A/C", Specifier::Def, "").unwrap();
        let cl = derive(base.clone(), |c| {
            remove_spec(c, &p("/A/C")).unwrap();
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&cl, "/A/C", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(has_flag(&cl, "/A", ChangeFlags::REMOVE_INERT_PRIM));
        assert!(!has_flag(&cl, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));

        let cl = derive(base, |c| {
            remove_spec(c, &p("/A")).unwrap();
            PrimSpec::over(c, "/A").unwrap();
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&cl, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(cl.iter().all(|(path, _)| *path != p("/A/C")));
    }

    /// A spec erased raw, recreated and then removed keeps the weight of the
    /// first removal, settled from the base spec. Erasing a spec erased
    /// already changes nothing. A covered spec whose covering root never
    /// reached the base reports its own removal.
    #[test]
    fn removal_weight_merge() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/A", Specifier::Def, "").unwrap();
        PrimSpec::new(&mut base, "/A/B", Specifier::Def, "").unwrap();
        let cl = derive(base.clone(), |c| {
            c.erase_spec(&p("/A"));
            PrimSpec::over(c, "/A").unwrap();
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&cl, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));

        let cl = derive(base, |c| {
            remove_spec(c, &p("/A")).unwrap();
            c.erase_spec(&p("/A/B"));
        });
        assert!(!removes(&cl, "/A/B"));

        // `/O/B`, an `over` holding the `def` `/O/B/C`, stands in the base
        // with no `/O` above it.
        let mut base = Data::rooted();
        base.create_spec(p("/O/B"), SpecType::Prim);
        base.set_field(&p("/O/B"), "primChildren", Value::TokenVec(vec!["C".into()].into()));
        base.create_spec(p("/O/B/C"), SpecType::Prim);
        let def = Value::Specifier(Specifier::Def);
        base.set_field(&p("/O/B/C"), FieldKey::Specifier.as_str(), def);
        let cl = derive(base, |c| {
            PrimSpec::over(c, "/O").unwrap();
            c.set_field(&p("/O"), "primChildren", Value::TokenVec(vec!["B".into()].into()));
            remove_spec(c, &p("/O")).unwrap();
        });
        assert!(has_flag(&cl, "/O/B", ChangeFlags::REMOVE_INERT_PRIM));
        assert!(has_flag(&cl, "/O/B/C", ChangeFlags::REMOVE_NON_INERT_PRIM));
    }

    /// A covered spec records no removal of its own. A write made to it
    /// before the removal stands, as C++ records each write.
    #[test]
    fn covered_writes_kept() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/A", Specifier::Def, "").unwrap();
        AttributeSpec::new(&mut base, "/A.x", "double", Variability::Varying, false).unwrap();
        base.set_field(&p("/A.x"), FieldKey::Default.as_str(), Value::Double(1.0));
        let cl = derive(base, |c| {
            c.set_field(&p("/A.x"), FieldKey::Default.as_str(), Value::Double(2.0));
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&cl, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(!removes(&cl, "/A.x"));
        assert!(entry_at(&cl, "/A.x").changed(FieldKey::Default.as_str()));
    }

    /// A prim's variant sets are reached as prim children of their name (C++
    /// `SdfLayer::_IsInertSubtree`), so a defining prim in a variant leaves
    /// the prim's removal inert, and every spec reports an inert removal. A
    /// variant set removed on its own is weighed with its variants.
    #[test]
    fn variant_set_unweighed() {
        let mut base = Data::rooted();
        PrimSpec::over(&mut base, "/A").unwrap();
        PrimSpec::new(&mut base, "/A{v=x}C", Specifier::Def, "").unwrap();
        let removed = derive(base.clone(), |c| {
            remove_spec(c, &p("/A")).unwrap();
        });
        for path in ["/A", "/A{v=x}", "/A{v=x}C"] {
            assert!(has_flag(&removed, path, ChangeFlags::REMOVE_INERT_PRIM), "{path}");
        }
        let removed = derive(base, |c| {
            remove_spec(c, &p("/A{v=}")).unwrap();
        });
        assert!(has_flag(&removed, "/A{v=}", ChangeFlags::REMOVE_NON_INERT_PRIM));
        for path in ["/A{v=x}", "/A{v=x}C"] {
            assert!(!removes(&removed, path), "{path}");
        }
    }

    /// A prim spec named as a variant set is weighed with its subtree where
    /// its owner's `primChildren` leaves it out (C++
    /// `SdfLayer::_IsInertSubtree`), so a `def` beneath it makes the removal
    /// not inert.
    #[test]
    fn variant_set_named_prim() {
        let mut base = Data::rooted();
        PrimSpec::over(&mut base, "/A").unwrap();
        PrimSpec::new(&mut base, "/A{v=x}C", Specifier::Over, "").unwrap();
        base.create_spec(p("/A/v"), SpecType::Prim);
        base.set_field(&p("/A/v"), "primChildren", Value::TokenVec(vec!["D".into()].into()));
        base.create_spec(p("/A/v/D"), SpecType::Prim);
        let def = Value::Specifier(Specifier::Def);
        base.set_field(&p("/A/v/D"), FieldKey::Specifier.as_str(), def);
        let removed = derive(base, |c| {
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&removed, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(!removes(&removed, "/A{v=x}C"));

        // The set's name finds the prim where no variant set spec stands.
        let mut base = Data::rooted();
        PrimSpec::over(&mut base, "/A").unwrap();
        base.set_field(&p("/A"), "variantSetChildren", Value::TokenVec(vec!["v".into()].into()));
        base.create_spec(p("/A/v"), SpecType::Prim);
        let def = Value::Specifier(Specifier::Def);
        base.set_field(&p("/A/v"), FieldKey::Specifier.as_str(), def);
        let removed = derive(base.clone(), |c| {
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&removed, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));
        // The prim found is weighed, not removed.
        assert!(!removes(&removed, "/A/v"));

        // An `over` found by the set's name leaves the removal inert.
        base.set_field(
            &p("/A/v"),
            FieldKey::Specifier.as_str(),
            Value::Specifier(Specifier::Over),
        );
        let removed = derive(base.clone(), |c| {
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&removed, "/A", ChangeFlags::REMOVE_INERT_PRIM));

        // A prim `/A` lists is weighed as its prim child, a `def` beneath it
        // included.
        base.set_field(&p("/A"), "primChildren", Value::TokenVec(vec!["v".into()].into()));
        base.set_field(&p("/A/v"), "primChildren", Value::TokenVec(vec!["D".into()].into()));
        base.create_spec(p("/A/v/D"), SpecType::Prim);
        base.set_field(
            &p("/A/v/D"),
            FieldKey::Specifier.as_str(),
            Value::Specifier(Specifier::Def),
        );
        let removed = derive(base, |c| {
            remove_spec(c, &p("/A")).unwrap();
        });
        assert!(has_flag(&removed, "/A", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(!removes(&removed, "/A/v"));
    }

    /// An exact copy weighs each destination child it drops with its
    /// subtree, as `remove_spec` does (C++ `SdfCopySpec` through
    /// `Sdf_ChildrenUtils::RemoveChild`). An entry naming no spec is dropped
    /// with no removal.
    #[test]
    fn copy_prune_weighed() {
        let mut src = Data::rooted();
        PrimSpec::new(&mut src, "/S", Specifier::Def, "").unwrap();
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/P", Specifier::Def, "").unwrap();
        PrimSpec::over(&mut base, "/P/A").unwrap();
        PrimSpec::new(&mut base, "/P/A/C", Specifier::Def, "").unwrap();
        PrimSpec::over(&mut base, "/P/I").unwrap();
        PrimSpec::over(&mut base, "/P/I/J").unwrap();
        let mut children = base.field(&p("/P"), "primChildren").unwrap().into_owned();
        children
            .try_as_token_vec_mut()
            .expect("names")
            .make_mut()
            .push("Gone".into());
        base.set_field(&p("/P"), "primChildren", children);
        let cl = derive(base, |c| {
            copy_spec(&src, &p("/S"), c, &p("/P")).unwrap();
        });
        assert!(has_flag(&cl, "/P/A", ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert!(!removes(&cl, "/P/A/C"));
        for path in ["/P/I", "/P/I/J"] {
            assert!(has_flag(&cl, path, ChangeFlags::REMOVE_INERT_PRIM), "{path}");
        }
        assert!(!removes(&cl, "/P/Gone"));
    }

    /// Editing relationship targets / attribute connections sets the dedicated
    /// shape flag, keyed off the field name.
    #[test]
    fn target_and_connection_flags() {
        let mut base = Data::new();
        base.create_spec(p("/P.rel"), SpecType::Relationship);
        base.create_spec(p("/P.attr"), SpecType::Attribute);

        let cl = derive(base, |c| {
            c.set_field(
                &p("/P.rel"),
                FieldKey::TargetPaths.as_str(),
                Value::PathListOp(PathListOp::default()),
            );
            c.set_field(
                &p("/P.attr"),
                FieldKey::ConnectionPaths.as_str(),
                Value::PathListOp(PathListOp::default()),
            );
        });
        let rel = cl.iter().find(|(path, _)| path == &p("/P.rel")).expect("rel entry");
        assert!(rel.1.flags.contains(ChangeFlags::CHANGE_RELATIONSHIP_TARGETS));
        let attr = cl.iter().find(|(path, _)| path == &p("/P.attr")).expect("attr entry");
        assert!(attr.1.flags.contains(ChangeFlags::CHANGE_ATTRIBUTE_CONNECTION));
    }

    /// Re-authoring a field with the value the base already holds records no
    /// change, as C++ `SdfLayer::SetField` records none.
    #[test]
    fn idempotent_set_no_change() {
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);
        base.set_field(
            &p("/P"),
            FieldKey::TypeName.as_str(),
            Value::Token(tf::Token::from("Xform")),
        );

        let cl = derive(base, |c| {
            c.set_field(
                &p("/P"),
                FieldKey::TypeName.as_str(),
                Value::Token(tf::Token::from("Xform")),
            );
        });
        assert!(cl.is_empty());
    }

    /// Adding a field the base lacks and erasing it in the same window
    /// records it restored: changed, with no net field.
    #[test]
    fn add_then_erase_restored() {
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);

        let cl = derive(base, |c| {
            c.set_field(
                &p("/P"),
                FieldKey::TypeName.as_str(),
                Value::Token(tf::Token::from("Xform")),
            );
            c.erase_field(&p("/P"), FieldKey::TypeName.as_str());
        });
        let [(path, entry)] = cl.entries() else {
            panic!("one entry: {cl:?}");
        };
        assert_eq!(*path, p("/P"));
        assert_eq!(
            entry.fields().collect::<Vec<_>>(),
            [(&tf::Token::from("typeName"), FieldChange::Restored)]
        );
        assert_eq!(entry.net_fields().count(), 0);
    }

    /// A field set to another value and back records it restored, while a
    /// field changed beside it records its change; a second write of a value
    /// already staged changes nothing more.
    #[test]
    fn set_back_restored() {
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);
        let doc = FieldKey::Documentation.as_str();
        let comment = FieldKey::Comment.as_str();
        base.set_field(&p("/P"), doc, Value::String("kept".into()));
        base.set_field(&p("/P"), comment, Value::String("kept".into()));

        let cl = derive(base, |c| {
            c.set_field(&p("/P"), doc, Value::String("draft".into()));
            c.set_field(&p("/P"), doc, Value::String("kept".into()));
            c.set_field(&p("/P"), comment, Value::String("new".into()));
            c.set_field(&p("/P"), comment, Value::String("new".into()));
        });
        let [(_, entry)] = cl.entries() else {
            panic!("one entry: {cl:?}");
        };
        let mut fields: Vec<_> = entry.fields().collect();
        fields.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        assert_eq!(
            fields,
            [
                (&tf::Token::from(comment), FieldChange::Value),
                (&tf::Token::from(doc), FieldChange::Restored),
            ]
        );
        assert_eq!(entry.net_fields().collect::<Vec<_>>(), [&tf::Token::from(comment)]);
    }

    /// A field noted restored and then changed is changed.
    #[test]
    fn note_change_over_restored() {
        let mut a = ChangeList::new();
        a.entry_mut(&p("/P")).note("documentation", FieldChange::Restored);
        a.entry_mut(&p("/P")).note("documentation", FieldChange::Value);
        let [(_, entry)] = a.entries() else {
            panic!("one entry: {a:?}");
        };
        assert_eq!(
            entry.fields().collect::<Vec<_>>(),
            [(&tf::Token::from("documentation"), FieldChange::Value)]
        );
    }

    /// A `primOrder` reordered and put back records it restored with its
    /// reorder flag, as C++ raises one for each write; a child-name list
    /// that gains a child and loses it again records nothing.
    #[test]
    fn restored_order_and_children() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        let order = FieldKey::PrimOrder.as_str();
        let children = ChildrenKey::PrimChildren.as_str();
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);
        base.set_field(&p("/P"), order, names(&["a", "b"]));
        base.set_field(&p("/P"), children, names(&["a"]));

        let cl = derive(base, |c| {
            c.set_field(&p("/P"), order, names(&["b", "a"]));
            c.set_field(&p("/P"), order, names(&["a", "b"]));
            c.set_field(&p("/P"), children, names(&["a", "c"]));
            c.set_field(&p("/P"), children, names(&["a"]));
        });
        let [(_, entry)] = cl.entries() else {
            panic!("one entry: {cl:?}");
        };
        assert_eq!(
            entry.fields().collect::<Vec<_>>(),
            [(&tf::Token::from(order), FieldChange::Restored)]
        );
        assert!(entry.flags.contains(ChangeFlags::REORDER_CHILDREN));
    }

    /// A `primChildren` or `propertyChildren` list permuted and put back, or a
    /// `propertyOrder` put back, raises its reorder flag alone: no field is
    /// changed info (C++ `Sdf_ChangeManager::DidChangeField`).
    #[test]
    fn restored_reorder_flags_only() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        for (field, flag) in [
            (ChildrenKey::PrimChildren.as_str(), ChangeFlags::REORDER_CHILDREN),
            (ChildrenKey::PropertyChildren.as_str(), ChangeFlags::REORDER_PROPERTIES),
            (FieldKey::PropertyOrder.as_str(), ChangeFlags::REORDER_PROPERTIES),
        ] {
            let mut base = Data::new();
            base.create_spec(p("/P"), SpecType::Prim);
            base.set_field(&p("/P"), field, names(&["a", "b"]));
            let cl = derive(base, |c| {
                c.set_field(&p("/P"), field, names(&["b", "a"]));
                c.set_field(&p("/P"), field, names(&["a", "b"]));
            });
            let [(_, entry)] = cl.entries() else {
                panic!("one entry for {field}: {cl:?}");
            };
            assert_eq!(entry.flags, flag, "{field}");
            assert_eq!(entry.fields().count(), 0, "{field}");
        }
    }

    /// A child list one write permutes and a later one grows still raises the
    /// reorder its permutation raised.
    #[test]
    fn reorder_then_grow_flagged() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        let children = ChildrenKey::PrimChildren.as_str();
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);
        base.set_field(&p("/P"), children, names(&["a", "b"]));
        let cl = derive(base, |c| {
            c.set_field(&p("/P"), children, names(&["b", "a"]));
            c.set_field(&p("/P"), children, names(&["b", "a", "c"]));
        });
        let [(_, entry)] = cl.entries() else {
            panic!("one entry: {cl:?}");
        };
        assert!(entry.flags.contains(ChangeFlags::REORDER_CHILDREN));
    }

    /// A child-name-only edit is bookkeeping: no shape flags, and its only
    /// authored field is a child-name list.
    #[test]
    fn child_name_only_is_bookkeeping() {
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);

        let cl = derive(base, |c| {
            c.set_field(
                &p("/P"),
                ChildrenKey::PrimChildren.as_str(),
                Value::TokenVec(vec![tf::Token::from("Child")].into()),
            );
        });
        assert!(cl.entries()[0].1.is_child_bookkeeping());
    }

    /// A copy replacing a spec with one of another type puts the new spec in
    /// the replaced one's place and reports no reorder, as C++ 26.08's copy
    /// over a spec of another type reorders nothing.
    #[test]
    fn replace_keeps_order() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/P", Specifier::Def, "").unwrap();
        AttributeSpec::new(&mut base, "/P.a", "double", Variability::Varying, false).unwrap();
        AttributeSpec::new(&mut base, "/P.b", "double", Variability::Varying, false).unwrap();
        PrimSpec::new(&mut base, "/R", Specifier::Def, "").unwrap();
        RelationshipSpec::new(&mut base, "/R.a", Variability::Uniform, true).unwrap();
        let mut cow = CowData::new(base);
        assert!(copy_spec_within(&mut cow, &p("/R.a"), &p("/P.a")).unwrap());
        let props = cow.field(&p("/P"), ChildrenKey::PropertyChildren.as_str()).unwrap();
        let listed = Value::TokenVec(vec![tf::Token::from("a"), tf::Token::from("b")].into());
        assert_eq!(props.as_ref(), &listed);
        let cl = ChangeList::from_overlay(&cow);
        assert!(
            !cl.iter()
                .any(|(_, entry)| entry.flags.contains(ChangeFlags::REORDER_PROPERTIES))
        );
    }

    /// Replacing an entry of a child list records what writing the list with
    /// that entry changed does, over a base list, one the overlay already
    /// holds, a permuted one and a created spec's. Replacing an entry with
    /// itself records nothing, a variant-set list's included.
    #[test]
    fn replace_child_as_set() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        let children = ChildrenKey::PrimChildren.as_str();
        let sets = ChildrenKey::VariantSetChildren.as_str();
        let mut base = Data::rooted();
        for path in ["/P", "/S", "/E"] {
            base.create_spec(p(path), SpecType::Prim);
        }
        base.set_field(&p("/P"), children, names(&["a", "b"]));
        base.set_field(&p("/S"), children, names(&["x", "y"]));
        base.set_field(&p("/E"), sets, names(&["v"]));
        // Each write replaces the entry at the index with the name.
        type Write = (&'static str, &'static str, &'static [&'static str], usize, &'static str);
        let writes: [Write; 6] = [
            ("/P", children, &["c", "b"], 0, "c"),
            ("/P", children, &["c", "d"], 1, "d"),
            ("/S", children, &["y", "z"], 1, "z"),
            ("/N", children, &["n", "o"], 1, "o"),
            ("/E", sets, &["v"], 0, "v"),
            ("/P", children, &["c", "d"], 1, "d"),
        ];
        let record = |replace: bool| {
            let mut cow = CowData::new(base.clone());
            cow.set_field(&p("/S"), children, names(&["y", "x"]));
            cow.create_spec(p("/N"), SpecType::Prim);
            cow.set_field(&p("/N"), children, names(&["n", "m"]));
            for (path, field, list, at, name) in writes {
                if replace {
                    cow.replace_child(&p(path), field, at, ChildEntry::from(name))
                        .expect("replaces");
                } else {
                    cow.set_field(&p(path), field, names(list));
                }
            }
            let mut entries: Vec<String> = ChangeList::from_overlay(&cow)
                .entries()
                .iter()
                .map(|entry| format!("{entry:?}"))
                .collect();
            entries.sort();
            cow.commit();
            let lists: Vec<_> = writes
                .iter()
                .map(|(path, field, ..)| {
                    cow.base()
                        .try_field(&p(path), field)
                        .expect("decodes")
                        .map(|v| v.into_owned())
                })
                .collect();
            (entries, lists)
        };
        assert_eq!(record(true), record(false));
        let mut cow = CowData::new(base.clone());
        cow.replace_child(&p("/E"), sets, 0, ChildEntry::from("v"))
            .expect("replaces");
        assert!(ChangeList::from_overlay(&cow).is_empty());
    }

    /// Appending to a child list records what writing the longer list does,
    /// over a base list, an absent one, an erased one, a list the overlay
    /// already holds, a permuted one and a created spec's.
    #[test]
    fn push_child_as_set() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        let children = ChildrenKey::PrimChildren.as_str();
        let mut base = Data::rooted();
        for path in ["/P", "/Q", "/R", "/S"] {
            base.create_spec(p(path), SpecType::Prim);
        }
        base.set_field(&p("/P"), children, names(&["a"]));
        base.set_field(&p("/R"), children, names(&["r"]));
        base.set_field(&p("/S"), children, names(&["x", "y"]));
        type Write = (&'static str, &'static [&'static str], &'static str);
        // Each write appends the last name to the path's list.
        let author = |cow: &mut CowData<Data>, push: bool| {
            cow.erase_field(&p("/R"), children);
            cow.set_field(&p("/S"), children, names(&["y", "x"]));
            cow.create_spec(p("/N"), SpecType::Prim);
            let writes: [Write; 7] = [
                ("/P", &["a", "b"], "b"),
                ("/P", &["a", "b", "c"], "c"),
                ("/Q", &["q"], "q"),
                ("/R", &["s"], "s"),
                ("/S", &["y", "x", "z"], "z"),
                ("/N", &["n"], "n"),
                ("/N", &["n", "m"], "m"),
            ];
            for (path, list, name) in writes {
                if push {
                    cow.push_child(&p(path), children, ChildEntry::from(name))
                        .expect("pushes");
                } else {
                    cow.set_field(&p(path), children, names(list));
                }
            }
            cow.set_field(&p("/N"), "kind", Value::token("group"));
        };
        let record = |push: bool| {
            let mut cow = CowData::new(base.clone());
            author(&mut cow, push);
            let mut entries: Vec<String> = ChangeList::from_overlay(&cow)
                .entries()
                .iter()
                .map(|entry| format!("{entry:?}"))
                .collect();
            entries.sort();
            cow.commit();
            let lists: Vec<_> = ["/P", "/Q", "/R", "/S", "/N"]
                .into_iter()
                .map(|path| {
                    cow.base()
                        .try_field(&p(path), children)
                        .expect("decodes")
                        .map(|value| value.into_owned())
                })
                .collect();
            (entries, lists)
        };
        let (pushed, pushed_lists) = record(true);
        let (set, set_lists) = record(false);
        assert_eq!(pushed, set);
        assert_eq!(pushed_lists, set_lists);
    }

    /// A write to a prim's variant-set list raises a variant-set change as
    /// C++ reports one. An append to a list the spec holds raises none,
    /// whatever the field holds, though the list it leaves is recorded all
    /// the same, and an append staged over another overlay stays one when
    /// it lands. The append that creates the list raises one, and so do a
    /// rewrite, an erase, a removal, one the list puts back included, and a
    /// write of `variantSetNames`. A change made before the spec is erased,
    /// or erased and created again, stays raised. A replacement raises one
    /// only for the list it writes.
    #[test]
    fn variant_set_raise() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        let sets = ChildrenKey::VariantSetChildren.as_str();
        let mut base = Data::rooted();
        for path in ["/A", "/B", "/C"] {
            base.create_spec(p(path), SpecType::Prim);
        }
        base.set_field(&p("/A"), sets, names(&["v"]));
        base.set_field(&p("/C"), sets, Value::String("v".into()));
        let op = StringListOp::prepended(["v".to_string()]);
        base.set_field(&p("/C"), FieldKey::VariantSetNames.as_str(), Value::StringListOp(op));
        type Author<'a> = &'a dyn Fn(&mut CowData<Data>);
        let push = |c: &mut CowData<Data>, path: &str, name: &str| {
            c.push_child(&p(path), sets, ChildEntry::from(name)).expect("pushes");
        };
        // A copy stages its writes over the layer's overlay and commits them.
        let staged = |c: &mut CowData<Data>, write: &dyn Fn(&mut CowData<&mut CowData<Data>>)| {
            let mut stage = CowData::new(c);
            write(&mut stage);
            stage.commit();
        };
        let cases: [(&str, &str, Author<'_>, bool); 17] = [
            ("append", "/A", &|c| push(c, "/A", "w"), false),
            ("create", "/B", &|c| push(c, "/B", "v"), true),
            ("retype", "/C", &|c| push(c, "/C", "v"), false),
            (
                "names",
                "/A",
                &|c| {
                    let op = StringListOp::prepended(["v".to_string()]);
                    c.set_field(&p("/A"), FieldKey::VariantSetNames.as_str(), Value::StringListOp(op));
                },
                true,
            ),
            (
                "staged append",
                "/A",
                &|c| {
                    staged(c, &|s| {
                        s.push_child(&p("/A"), sets, ChildEntry::from("w")).expect("pushes");
                    });
                },
                false,
            ),
            (
                "staged restore",
                "/A",
                &|c| {
                    staged(c, &|s| {
                        s.set_field(&p("/A"), sets, names(&["w"]));
                        s.set_field(&p("/A"), sets, names(&["v"]));
                    });
                },
                true,
            ),
            (
                "staged rewrite",
                "/A",
                &|c| staged(c, &|s| s.set_field(&p("/A"), sets, names(&["v", "w"]))),
                true,
            ),
            (
                "rewrite",
                "/A",
                &|c| c.set_field(&p("/A"), sets, names(&["v", "w"])),
                true,
            ),
            ("erase", "/A", &|c| c.erase_field(&p("/A"), sets), true),
            (
                "remove",
                "/A",
                &|c| c.remove_child(&p("/A"), sets, 0).expect("removes"),
                true,
            ),
            (
                "restore",
                "/A",
                &|c| {
                    push(c, "/A", "w");
                    c.remove_child(&p("/A"), sets, 1).expect("removes");
                },
                true,
            ),
            (
                "removed",
                "/B",
                &|c| {
                    push(c, "/B", "v");
                    c.erase_spec(&p("/B"));
                },
                true,
            ),
            (
                "recreated",
                "/B",
                &|c| {
                    push(c, "/B", "v");
                    c.erase_spec(&p("/B"));
                    c.create_spec(p("/B"), SpecType::Prim);
                },
                true,
            ),
            ("replaced", "/A", &|c| c.create_spec(p("/A"), SpecType::Prim), false),
            (
                "names replaced",
                "/C",
                &|c| c.create_spec(p("/C"), SpecType::Prim),
                false,
            ),
            ("names removed", "/C", &|c| c.erase_spec(&p("/C")), false),
            (
                "replaced listing",
                "/A",
                &|c| {
                    c.create_spec(p("/A"), SpecType::Prim);
                    push(c, "/A", "v");
                },
                true,
            ),
        ];
        for (case, path, author, raised) in cases {
            let cl = derive(base.clone(), author);
            let (_, entry) = cl
                .entries()
                .iter()
                .find(|(at, _)| *at == p(path))
                .unwrap_or_else(|| panic!("{case}: an entry"));
            assert_eq!(entry.flags.contains(ChangeFlags::CHANGE_VARIANT_SETS), raised, "{case}");
        }
    }

    /// An entry reports the fields its writes changed, as C++
    /// `Sdf_ChangeManager::DidChangeField` reports changed info: not the
    /// fields a removed or replaced spec held, not `propertyOrder` or the
    /// internal child lists, and `variantSetChildren` only for a write that
    /// changes the prim's variant sets.
    #[test]
    fn reported_fields_cases() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect());
        let sets = ChildrenKey::VariantSetChildren.as_str();
        let doc = FieldKey::Documentation.as_str();
        let mut base = Data::rooted();
        for path in ["/A", "/B"] {
            base.create_spec(p(path), SpecType::Prim);
        }
        base.create_spec(p("/A{v=}"), SpecType::VariantSet);
        base.set_field(&p("/A"), FieldKey::Kind.as_str(), Value::Token("component".into()));
        base.set_field(&p("/A"), doc, Value::String("a".into()));
        base.set_field(&p("/A"), ChildrenKey::PropertyChildren.as_str(), names(&["x"]));
        base.set_field(&p("/A"), sets, names(&["v"]));
        type Author<'a> = &'a dyn Fn(&mut CowData<Data>);
        let set = |c: &mut CowData<Data>, field: &str, value: Value| c.set_field(&p("/A"), field, value);
        let push = |c: &mut CowData<Data>, path: &str, field: &str, name: &str| {
            c.push_child(&p(path), field, ChildEntry::from(name)).expect("pushes");
        };
        let staged = |c: &mut CowData<Data>, write: &dyn Fn(&mut CowData<&mut CowData<Data>>)| {
            let mut stage = CowData::new(c);
            write(&mut stage);
            stage.commit();
        };
        let cases: [(&str, &str, Author<'_>, &[&str]); 15] = [
            ("removed", "/A", &|c| c.erase_spec(&p("/A")), &[]),
            (
                "written, then removed",
                "/A",
                &|c| {
                    set(c, doc, Value::String("b".into()));
                    c.erase_spec(&p("/A"));
                },
                &[doc],
            ),
            (
                "replaced",
                "/A",
                &|c| {
                    c.erase_spec(&p("/A"));
                    c.create_spec(p("/A"), SpecType::Prim);
                    set(c, FieldKey::Kind.as_str(), Value::Token("component".into()));
                },
                &["kind"],
            ),
            (
                "property order",
                "/A",
                &|c| set(c, FieldKey::PropertyOrder.as_str(), names(&["x"])),
                &[],
            ),
            (
                "prim order",
                "/A",
                &|c| set(c, FieldKey::PrimOrder.as_str(), names(&["C"])),
                &["primOrder"],
            ),
            (
                "child lists",
                "/A",
                &|c| {
                    push(c, "/A", ChildrenKey::PrimChildren.as_str(), "C");
                    push(c, "/A", ChildrenKey::PropertyChildren.as_str(), "y");
                    push(c, "/A{v=}", ChildrenKey::VariantChildren.as_str(), "z");
                },
                &[],
            ),
            ("set appended", "/A", &|c| push(c, "/A", sets, "w"), &[]),
            ("set created", "/B", &|c| push(c, "/B", sets, "v"), &[sets]),
            (
                "names, set appended",
                "/A",
                &|c| {
                    let op = StringListOp::prepended(["v".to_string(), "w".to_string()]);
                    set(c, FieldKey::VariantSetNames.as_str(), Value::StringListOp(op));
                    push(c, "/A", sets, "w");
                },
                &["variantSetNames"],
            ),
            (
                "staged append",
                "/A",
                &|c| {
                    staged(c, &|s| {
                        s.push_child(&p("/A"), sets, ChildEntry::from("w")).expect("pushes");
                    });
                },
                &[],
            ),
            (
                "staged rewrite",
                "/A",
                &|c| staged(c, &|s| s.set_field(&p("/A"), sets, names(&["w"]))),
                &[sets],
            ),
            ("set erased", "/A", &|c| c.erase_field(&p("/A"), sets), &[sets]),
            (
                "staged restore",
                "/A",
                &|c| {
                    staged(c, &|s| {
                        s.set_field(&p("/A"), sets, names(&["w"]));
                        s.set_field(&p("/A"), sets, names(&["v"]));
                    });
                },
                &[sets],
            ),
            (
                "staged names restore",
                "/A",
                &|c| {
                    staged(c, &|s| {
                        let names = FieldKey::VariantSetNames.as_str();
                        s.set_field(
                            &p("/A"),
                            names,
                            Value::StringListOp(StringListOp::prepended(["w".to_string()])),
                        );
                        s.erase_field(&p("/A"), names);
                    });
                },
                &["variantSetNames"],
            ),
            (
                "staged write, then removed",
                "/A",
                &|c| {
                    staged(c, &|s| {
                        s.set_field(&p("/A"), doc, Value::String("b".into()));
                        s.erase_spec(&p("/A"));
                    });
                },
                &[doc],
            ),
        ];
        for (case, path, author, reported) in cases {
            let cl = derive(base.clone(), author);
            let fields: Vec<&str> = cl
                .entries()
                .iter()
                .filter(|(at, _)| *at == p(path))
                .flat_map(|(_, entry)| entry.reported_fields())
                .map(tf::Token::as_str)
                .collect();
            assert_eq!(fields, reported, "{case}");
        }
    }

    /// A child list permuted, or any `primOrder` / `propertyOrder` change
    /// including its removal by a spec replacement, raises the reorder flag
    /// (C++ `Sdf_ChangeManager::DidChangeField`). A child list that grows, or
    /// one removed, raises none.
    #[test]
    fn reorder_flag_cases() {
        fn names(names: &[&str]) -> Value {
            Value::TokenVec(names.iter().map(|n| tf::Token::from(*n)).collect())
        }
        const CHILDREN: &str = "primChildren";
        const PROPERTIES: &str = "propertyChildren";
        assert_eq!(CHILDREN, ChildrenKey::PrimChildren.as_str());
        assert_eq!(PROPERTIES, ChildrenKey::PropertyChildren.as_str());
        let mut base = Data::new();
        base.create_spec(p("/P"), SpecType::Prim);
        base.set_field(&p("/P"), CHILDREN, names(&["a", "b"]));
        base.set_field(&p("/P"), PROPERTIES, names(&["x", "y"]));
        base.set_field(&p("/P"), FieldKey::PrimOrder.as_str(), names(&["a", "b"]));
        type Author = fn(&mut CowData<Data>);
        let entry = |author: Author| entry_at(&derive(base.clone(), author), "/P").clone();

        let cases: [(Author, ChangeFlags); 7] = [
            (
                |c| c.create_spec(p("/P"), SpecType::Prim),
                ChangeFlags::REORDER_CHILDREN,
            ),
            (
                |c| c.set_field(&p("/P"), CHILDREN, names(&["b", "a"])),
                ChangeFlags::REORDER_CHILDREN,
            ),
            (
                |c| c.set_field(&p("/P"), CHILDREN, names(&["a", "b", "c"])),
                ChangeFlags::empty(),
            ),
            (|c| c.erase_field(&p("/P"), CHILDREN), ChangeFlags::empty()),
            (
                |c| c.set_field(&p("/P"), PROPERTIES, names(&["y", "x"])),
                ChangeFlags::REORDER_PROPERTIES,
            ),
            (
                |c| c.erase_field(&p("/P"), FieldKey::PrimOrder.as_str()),
                ChangeFlags::REORDER_CHILDREN,
            ),
            (
                |c| c.set_field(&p("/P"), FieldKey::PropertyOrder.as_str(), names(&["y"])),
                ChangeFlags::REORDER_PROPERTIES,
            ),
        ];
        for (i, (author, expected)) in cases.into_iter().enumerate() {
            let reorders = entry(author).flags & REORDERS;
            assert_eq!(reorders, expected, "case {i}");
        }

        // A fresh spec authoring `primOrder` reorders as well.
        let created = derive(Data::rooted(), |c| {
            PrimSpec::over(c, "/Q").unwrap();
            c.set_field(&p("/Q"), FieldKey::PrimOrder.as_str(), names(&["a"]));
        });
        assert!(has_flag(&created, "/Q", ChangeFlags::REORDER_CHILDREN));
        // A permuted child list is noted as an order change, which replay
        // carries; one that grew is not.
        let permuted = entry(|c| c.set_field(&p("/P"), CHILDREN, names(&["b", "a"])));
        assert!(permuted.reordered_children().any(|f| f == CHILDREN));
        let grown = entry(|c| c.set_field(&p("/P"), CHILDREN, names(&["a", "b", "c"])));
        assert!(grown.reordered_children().next().is_none());
        // One that grew and moved a name is an order change, though no
        // reorder flag.
        let moved = entry(|c| c.set_field(&p("/P"), CHILDREN, names(&["b", "a", "c"])));
        assert!(moved.reordered_children().any(|f| f == CHILDREN));
        assert!(!moved.flags.intersects(ChangeFlags::REORDER_CHILDREN));
    }

    /// Authoring a `def` prim tree through [`PrimSpec`] — the real layer path —
    /// records a non-inert add at the leaf, inert adds for the auto-created
    /// `over` ancestors, and a property add for an attribute. The leaf's
    /// `specifier` and `typeName` surface in `info_changed`, and the `over`
    /// stamped on an ancestor does not.
    #[test]
    fn records_prim_tree_adds() {
        let cl = derive(Data::rooted(), |c| {
            PrimSpec::new(c, "/A/B/C", Specifier::Def, "Xform").unwrap();
            AttributeSpec::new(c, "/A/B/C.size", "double", Variability::Varying, true).unwrap();
        });
        assert!(has_flag(&cl, "/A", ChangeFlags::ADD_INERT_PRIM));
        assert!(has_flag(&cl, "/A/B", ChangeFlags::ADD_INERT_PRIM));
        assert!(has_flag(&cl, "/A/B/C", ChangeFlags::ADD_NON_INERT_PRIM));
        assert!(has_flag(&cl, "/A/B/C.size", ChangeFlags::ADD_PROPERTY));
        let leaf = entry_at(&cl, "/A/B/C");
        assert!(leaf.info_changed().any(|t| t == FieldKey::TypeName.as_str()));
        assert!(leaf.info_changed().any(|t| specifier(t)));
        assert!(!entry_at(&cl, "/A/B").info_changed().any(|t| specifier(t)));
    }

    /// A prim's `specifier` is changed where a write moved it off the `over`
    /// the spec reads as without it: a created `def` is new, one set back to
    /// `over` is put back, and a created `over`, or one whose `specifier` is
    /// erased, leaves it as it was. Through the spec API, an erase of the
    /// `over` a held spec stores, or an `over` written where it stores none,
    /// writes nothing. The backend's own erase of a stored `over` changes its
    /// storage alone, and `def` written where none is stored, or a stored
    /// `def` erased, changes the field's presence.
    #[test]
    fn specifier_fallback() {
        let spec = FieldKey::Specifier.as_str();
        let mut base = Data::rooted();
        for path in ["/K", "/S"] {
            PrimSpec::new(&mut base, path, Specifier::Over, "").unwrap();
        }
        base.create_spec(p("/N"), SpecType::Prim);
        base.create_spec(p("/P"), SpecType::Prim);
        PrimSpec::new(&mut base, "/Q", Specifier::Def, "").unwrap();
        let cl = derive(base, |c| {
            c.set_field(&p("/P"), spec, Value::Specifier(Specifier::Def));
            c.erase_field(&p("/Q"), spec);
            PrimSpecMut::get(c, p("/K")).unwrap().erase(spec);
            PrimSpecMut::get(c, p("/N")).unwrap().set_specifier(Specifier::Over);
            for path in ["/K", "/N"] {
                assert!(!c.overlay().contains_key(&p(path)), "{path}");
            }
            assert!(c.has_field(&p("/K"), spec) && !c.has_field(&p("/N"), spec));
            c.erase_field(&p("/S"), spec);
            assert!(!c.has_field(&p("/S"), spec));
            PrimSpec::new(c, "/D", Specifier::Def, "").unwrap();
            PrimSpec::new(c, "/R", Specifier::Def, "").unwrap();
            c.set_field(&p("/R"), spec, Value::Specifier(Specifier::Over));
            PrimSpec::new(c, "/O", Specifier::Over, "").unwrap();
            PrimSpec::new(c, "/E", Specifier::Over, "").unwrap();
            c.erase_field(&p("/E"), spec);
        });
        assert!(entry_at(&cl, "/D").net_changed(spec));
        assert!(entry_at(&cl, "/R").changed(spec) && !entry_at(&cl, "/R").net_changed(spec));
        for path in ["/O", "/E"] {
            assert!(!entry_at(&cl, path).changed(spec), "{path}");
        }
        for path in ["/K", "/N", "/S"] {
            assert!(cl.iter().all(|(at, _)| *at != p(path)), "{path}");
        }
        assert_eq!(cl.stored(), [(p("/S"), spec.to_owned())]);
        for path in ["/P", "/Q"] {
            assert!(entry_at(&cl, path).presence_changed().any(|f| f == spec), "{path}");
        }
    }

    /// A replacement's `specifier` reports the net change from the spec the
    /// layer held, and reports it where a write made it: over a held `def`, a fresh
    /// `over` changes it unwritten, a fresh `def` puts it back, and a fresh
    /// `def` set to `over`, or a held `def` set to `over` and replaced by a
    /// fresh `over`, change it as written, and a fresh spec storing none
    /// changes its presence. A prim moved away and back holds the `over` a
    /// write gives its variant that stores none.
    #[test]
    fn replaced_specifier_net() {
        fn replace(c: &mut CowData<Data>, specifier: Specifier) {
            remove_spec(c, &p("/E")).unwrap();
            PrimSpec::new(c, "/E", specifier, "").unwrap();
        }
        fn specify(c: &mut CowData<Data>, path: &str, specifier: Specifier) {
            c.set_field(&p(path), FieldKey::Specifier.as_str(), Value::Specifier(specifier));
        }
        let spec = FieldKey::Specifier.as_str();
        /// A case's name, its edit, and whether `specifier` changes net and is reported.
        type Case = (&'static str, fn(&mut CowData<Data>), bool, bool);
        let cases: [Case; 4] = [
            ("fresh over", |c| replace(c, Specifier::Over), true, false),
            ("fresh def", |c| replace(c, Specifier::Def), false, true),
            (
                "fresh def, then over",
                |c| {
                    replace(c, Specifier::Def);
                    specify(c, "/E", Specifier::Over);
                },
                true,
                true,
            ),
            (
                "held def set over, then fresh over",
                |c| {
                    specify(c, "/E", Specifier::Over);
                    replace(c, Specifier::Over);
                },
                true,
                true,
            ),
        ];
        for (name, edit, net, written) in cases {
            let mut base = Data::rooted();
            PrimSpec::new(&mut base, "/E", Specifier::Def, "").unwrap();
            let mut cow = CowData::new(base);
            edit(&mut cow);
            let cl = ChangeList::from_overlay(&cow);
            let entry = entry_at(&cl, "/E");
            assert_eq!(entry.net_changed(spec), net, "{name}");
            assert_eq!(entry.reported_fields().any(|field| field == spec), written, "{name}");
        }
        // A fresh spec that stores no `specifier` drops the held `def`.
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/E", Specifier::Def, "").unwrap();
        let mut cow = CowData::new(base);
        remove_spec(&mut cow, &p("/E")).unwrap();
        cow.create_spec(p("/E"), SpecType::Prim);
        let cl = ChangeList::from_overlay(&cow);
        assert!(entry_at(&cl, "/E").presence_changed().any(|field| field == spec));
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/A", Specifier::Def, "").unwrap();
        PrimSpec::<&mut dyn AbstractData>::get(&mut base, p("/A"))
            .unwrap()
            .add_variant("v", "x")
            .unwrap();
        base.erase_field(&p("/A{v=x}"), spec);
        let cl = derive(base, |c| {
            assert!(move_spec(c, &p("/A"), &p("/T")).unwrap());
            assert!(move_spec(c, &p("/T"), &p("/A")).unwrap());
            c.set_field(&p("/A{v=x}"), spec, Value::Specifier(Specifier::Over));
        });
        assert!(
            cl.iter()
                .all(|(_, entry)| entry.reported_fields().all(|field| field != spec)),
            "{cl:?}"
        );
    }

    /// `PrimSpec::over` creates missing specs as `over`, recording inert adds.
    #[test]
    fn over_records_inert() {
        let cl = derive(Data::rooted(), |c| {
            PrimSpec::over(c, "/X/Y").unwrap();
        });
        assert!(has_flag(&cl, "/X", ChangeFlags::ADD_INERT_PRIM));
        assert!(has_flag(&cl, "/X/Y", ChangeFlags::ADD_INERT_PRIM));
    }

    /// A metadata write on a pre-existing prim records the field in
    /// `info_changed` with no add flag.
    #[test]
    fn metadata_on_existing_prim() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/A", Specifier::Def, "").unwrap();

        let cl = derive(base, |c| {
            c.set_field(&p("/A"), FieldKey::Kind.as_str(), Value::token("component"));
        });
        let e = &cl.iter().find(|(pp, _)| pp == &p("/A")).unwrap().1;
        assert!(e.flags.is_empty());
        assert!(e.info_changed().any(|t| t == FieldKey::Kind.as_str()));
    }

    /// A root-metadata edit that also materializes the pseudo-root spec still
    /// records the field change — the scaffolding create must not swallow the
    /// `defaultPrim` write.
    #[test]
    fn metadata_materializes_pseudo_root() {
        let cl = derive(Data::new(), |c| {
            c.create_spec(Path::abs_root(), SpecType::PseudoRoot);
            c.set_field(&Path::abs_root(), FieldKey::DefaultPrim.as_str(), Value::token("World"));
        });
        let e = &cl.iter().find(|(pp, _)| pp.is_abs_root()).unwrap().1;
        assert!(e.info_changed().any(|t| t == FieldKey::DefaultPrim.as_str()));
    }

    /// Re-defining an existing `def` with the same type, through the real
    /// authoring path, records nothing.
    #[test]
    fn redundant_define_no_change() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/A", Specifier::Def, "Xform").unwrap();

        let cl = derive(base, |c| {
            PrimSpec::new(c, "/A", Specifier::Def, "Xform").unwrap();
        });
        assert!(cl.is_empty());
    }

    /// The layer a move test edits: `/N`, a `component` with a child `/N/C`
    /// and an attribute `/N.x`, beside the plain prims `/X` and `/Y`.
    fn move_base() -> Data {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/N", Specifier::Def, "Xform").unwrap();
        base.set_field(&p("/N"), FieldKey::Kind.as_str(), Value::token("component"));
        PrimSpec::new(&mut base, "/N/C", Specifier::Def, "Scope").unwrap();
        AttributeSpec::new(&mut base, "/N.x", "double", Variability::Varying, true).unwrap();
        for prim in ["/X", "/Y"] {
            PrimSpec::new(&mut base, prim, Specifier::Def, "").unwrap();
        }
        base
    }

    /// Runs a move test's `steps` on `c`.
    fn run_steps(c: &mut dyn AbstractData, steps: &[Step]) {
        use Step::*;
        for step in steps {
            match step {
                Kind(path, kind) => c.set_field(&p(path), FieldKey::Kind.as_str(), Value::token(*kind)),
                EraseKind(path) => c.erase_field(&p(path), FieldKey::Kind.as_str()),
                Specify(path, specifier) => {
                    c.set_field(&p(path), FieldKey::Specifier.as_str(), Value::Specifier(*specifier));
                }
                Move(src, dst) => assert!(move_spec(c, &p(src), &p(dst)).unwrap()),
                Remove(path) => assert!(remove_spec(c, &p(path)).unwrap()),
                Define(path) => {
                    PrimSpec::new(c, *path, Specifier::Def, "Scope").unwrap();
                    c.set_field(&p(path), FieldKey::Kind.as_str(), Value::token("group"));
                }
                Over(path) => {
                    PrimSpec::new(c, *path, Specifier::Over, "").unwrap();
                }
                Variant(owner, name) => {
                    PrimSpec::<&mut dyn AbstractData>::get(c, p(owner))
                        .unwrap()
                        .add_variant("v", name)
                        .unwrap();
                }
                Copy(src, dst) => assert!(copy_spec_within(c, &p(src), &p(dst)).unwrap()),
                Raw(path, specifier) => {
                    c.create_spec(p(path), SpecType::Prim);
                    c.set_field(&p(path), FieldKey::Specifier.as_str(), Value::Specifier(*specifier));
                }
                Children(path, names) => {
                    let names = names.iter().map(|name| tf::Token::from(*name)).collect::<Vec<_>>();
                    c.set_field(
                        &p(path),
                        ChildrenKey::PrimChildren.as_str(),
                        Value::TokenVec(names.into()),
                    );
                }
                VariantSet(path) => {
                    PrimSpec::<&mut dyn AbstractData>::get(c, p(path))
                        .unwrap()
                        .add_variant_set("v")
                        .unwrap();
                }
                Attr(path) => {
                    AttributeSpec::new(c, *path, "double", Variability::Varying, false).unwrap();
                }
                Default(path) => c.set_field(&p(path), "default", Value::Double(9.0)),
            }
        }
    }

    /// Every entry of `cl`, and each replaced variant's lifetimes, one line
    /// each, sorted by path.
    fn canonical(cl: &ChangeList) -> String {
        let mut rows: Vec<String> = cl
            .iter()
            .map(|(path, entry)| match cl.replaced(path) {
                Some(replaced) => format!("{path} {entry:?} {replaced:?}"),
                None => format!("{path} {entry:?}"),
            })
            .collect();
        rows.sort();
        rows.join("\n")
    }

    /// Asserts that `steps` over `base()` record the same change list
    /// whichever run of them a nested overlay makes and commits.
    pub(crate) fn assert_splits(base: impl Fn() -> Data, steps: &[Step]) {
        let flat = canonical(&derive(base(), |c| run_steps(c, steps)));
        let mut failed = Vec::new();
        for first in 0..steps.len() {
            for last in first + 1..=steps.len() {
                if first == 0 && last == steps.len() {
                    continue;
                }
                let mut outer = CowData::new(base());
                run_steps(&mut outer, &steps[..first]);
                let mut inner = CowData::new(&mut outer);
                run_steps(&mut inner, &steps[first..last]);
                inner.commit();
                run_steps(&mut outer, &steps[last..]);
                let nested = canonical(&ChangeList::from_overlay(&outer));
                if nested != flat {
                    failed.push(format!("{first}..{last}\n  flat   {flat}\n  nested {nested}"));
                }
            }
        }
        assert!(failed.is_empty(), "{steps:?}\n{}", failed.join("\n"));
    }

    /// The change entries an overlay holds at `path`, in order: each entry
    /// its history closed there, and the writes its patch stages, which join
    /// the latest. Each reads as its structural flags, the opinion fields it
    /// wrote, and where a rename brought it from.
    fn ordered<T: AbstractData>(cow: &CowData<T>, path: &str) -> Vec<String> {
        let path = p(path);
        let mut entries: Vec<Entry> = cow
            .history()
            .get(&path)
            .map(|history| history.entries().cloned().collect())
            .unwrap_or_default();
        if let Some(patch) = cow.overlay().get(&path) {
            let pending = patch.pending(cow.base(), &path, None);
            let joins = cow
                .history()
                .get(&path)
                .is_some_and(|history| history.current.is_some());
            match entries.last_mut() {
                Some(last) if joins => {
                    last.flags |= pending.flags;
                    last.writes.extend(pending.writes);
                }
                _ if pending.is_empty() => {}
                _ => entries.push(pending),
            }
        }
        let names = [
            (ChangeFlags::ADD_NON_INERT_PRIM, "add"),
            (ChangeFlags::ADD_INERT_PRIM, "add-inert"),
            (ChangeFlags::REMOVE_NON_INERT_PRIM, "remove"),
            (ChangeFlags::REMOVE_INERT_PRIM, "remove-inert"),
        ];
        entries
            .iter()
            .map(|entry| {
                let mut parts: Vec<String> = names
                    .iter()
                    .filter(|(flag, _)| entry.flags.contains(*flag))
                    .map(|(_, name)| (*name).to_owned())
                    .collect();
                let mut writes: Vec<&str> = entry
                    .writes
                    .iter()
                    .map(String::as_str)
                    .filter(|field| !sdf::is_bookkeeping_field(field))
                    .collect();
                writes.sort_unstable();
                parts.extend(writes.into_iter().map(str::to_owned));
                if let Some(old) = entry.old_path.as_ref().filter(|_| entry.renamed) {
                    parts.push(format!("<-{old}"));
                }
                format!("[{}]", parts.join(" "))
            })
            .collect()
    }

    /// Each path's ordered change entries match the list C++ 26.08's
    /// `SdfChangeList` holds for the same edit, a nested overlay making any
    /// run of it: a rename moves its root's latest entry, leaving an empty
    /// one where the edit added the spec, and a spec beneath it keeps its
    /// entries where they were made. The writes of each case are those of
    /// [`Step`], so a defined prim writes `kind` and `typeName` beside its
    /// `specifier`.
    /// A nested overlay's commit hands on what the flat edit records: a spec
    /// it authored keeps its add open for later writes to weigh, a write over
    /// a removal the outer overlay records by its tombstone follows that
    /// removal, and a renamed prim the edit erased and created again keeps
    /// the move's weight on its removal, as C++ 26.08 records the renamed
    /// entry's removal apart from the later inert add.
    #[test]
    fn nested_handoff() {
        use Step::*;
        let base = || {
            let mut base = move_base();
            for prim in ["/A", "/A/C", "/B", "/B/C"] {
                PrimSpec::new(&mut base, prim, Specifier::Def, "").unwrap();
            }
            PrimSpec::new(&mut base, "/I", Specifier::Over, "").unwrap();
            base
        };
        let cases: &[&[Step]] = &[
            &[Over("/O"), Specify("/O", Specifier::Def), Remove("/O")],
            &[
                Remove("/B/C"),
                Remove("/B"),
                Move("/A", "/B"),
                Kind("/B/C", "group"),
                Move("/B/C", "/B/D"),
            ],
            &[
                Define("/V"),
                Define("/V/C"),
                Kind("/V/C", "component"),
                Move("/V", "/W"),
                Over("/V"),
                Over("/V/D"),
                Move("/V/D", "/V/C"),
            ],
        ];
        for steps in cases {
            assert_splits(base, steps);
        }
        let cl = derive(base(), |c| run_steps(c, &[Move("/I", "/J"), Remove("/J"), Over("/J")]));
        let structural = ChangeFlags::INERT_PRIM | ChangeFlags::NON_INERT_PRIM;
        assert_eq!(
            entry_at(&cl, "/J").flags & structural,
            ChangeFlags::ADD_INERT_PRIM | ChangeFlags::REMOVE_NON_INERT_PRIM
        );
    }

    /// A rename writes the new name over its source's entry in its owner's
    /// list, wherever the entry sits, as C++
    /// `Sdf_ChildrenUtils::MoveChildForBatchNamespaceEdit` does for
    /// `SdfNamespaceEdit::Same`, and reorders nothing. A permutation a write
    /// of the edit made reports whatever the renames did to the list after
    /// it, as C++ 26.08 keeps `didReorderChildren`. A nested overlay making
    /// any run of the edit records what the flat edit does.
    #[test]
    fn rename_in_slot() {
        use Step::*;
        // The steps, the owner, its children field, the list it ends with,
        // and whether the owner's entry reports a reorder.
        type Case = (
            &'static [Step],
            &'static str,
            ChildrenKey,
            &'static [&'static str],
            bool,
        );
        let prims = ChildrenKey::PrimChildren;
        let props = ChildrenKey::PropertyChildren;
        let cases: &[Case] = &[
            (&[Move("/N", "/T")], "/", prims, &["T", "X", "Y"], false),
            (&[Move("/X", "/T")], "/", prims, &["N", "T", "Y"], false),
            (&[Move("/Y", "/T")], "/", prims, &["N", "X", "T"], false),
            (&[Move("/N/C", "/N/D")], "/N", prims, &["D"], false),
            (
                &[Children("/", &["Y", "X", "N"]), Move("/X", "/T")],
                "/",
                prims,
                &["Y", "T", "N"],
                true,
            ),
            (
                &[Children("/", &["X", "N", "Y"]), Move("/N", "/T"), Move("/Y", "/U")],
                "/",
                prims,
                &["X", "T", "U"],
                true,
            ),
            (
                &[Move("/X", "/T"), Children("/", &["Y", "T", "N"])],
                "/",
                prims,
                &["Y", "T", "N"],
                true,
            ),
            (&[Move("/N.x", "/N.z")], "/N", props, &["z"], false),
            (&[Attr("/N.y"), Move("/N.x", "/N.z")], "/N", props, &["z", "y"], false),
            (
                &[Define("/V"), Define("/W"), Move("/V", "/U")],
                "/",
                prims,
                &["N", "X", "Y", "U", "W"],
                false,
            ),
            (
                &[Children("/", &["N", "T", "X"]), Move("/N", "/T")],
                "/",
                prims,
                &["T", "T", "X"],
                false,
            ),
        ];
        for (steps, owner, key, names, reorders) in cases {
            let mut cow = CowData::new(move_base());
            run_steps(&mut cow, steps);
            let listed = Value::TokenVec(names.iter().map(|name| tf::Token::from(*name)).collect());
            assert_eq!(
                cow.field(&p(owner), key.as_str()).unwrap().as_ref(),
                &listed,
                "{steps:?}"
            );
            let cl = ChangeList::from_overlay(&cow);
            let reordered =
                (cl.iter()).any(|(path, entry)| *path == p(owner) && entry.flags.contains(children_flag(key.as_str())));
            assert_eq!(reordered, *reorders, "{steps:?}");
            assert_splits(move_base, steps);
        }
    }

    /// A rename over a list the base holds, naming its source twice and its
    /// new name, reorders it as the write of the renamed list does.
    #[test]
    fn rename_base_duplicates() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/N", Specifier::Def, "").unwrap();
        run_steps(&mut base, &[Step::Children("/", &["N", "T", "N"])]);
        let renamed = derive(base.clone(), |c| assert!(move_spec(c, &p("/N"), &p("/T")).unwrap()));
        let written = derive(base, |c| run_steps(c, &[Step::Children("/", &["T", "T", "N"])]));
        for cl in [&renamed, &written] {
            assert!(has_flag(cl, "/", ChangeFlags::REORDER_CHILDREN));
        }
    }

    #[test]
    fn ordered_entries() {
        use Step::*;
        // The steps of an edit, and each path's expected entries.
        type Case = (&'static [Step], &'static [(&'static str, &'static [&'static str])]);
        let cases: &[Case] = &[
            // A child renamed beneath a renamed prim keeps its entry where the
            // rename made it.
            (
                &[Move("/N", "/T"), Move("/T/C", "/T/D"), Move("/T", "/U")],
                &[("/T/D", &["[<-/T/C]"]), ("/U", &["[<-/N]"]), ("/T", &[]), ("/N", &[])],
            ),
            // A write before the child's rename moves with its entry.
            (
                &[
                    Move("/N", "/T"),
                    Kind("/T/C", "group"),
                    Move("/T/C", "/T/D"),
                    Move("/T", "/U"),
                ],
                &[("/T/D", &["[kind <-/T/C]"]), ("/U", &["[<-/N]"]), ("/T/C", &[])],
            ),
            // A write after the child's rename joins the entry it moved.
            (
                &[
                    Move("/N", "/T"),
                    Move("/T/C", "/T/D"),
                    Kind("/T/D", "group"),
                    Move("/T", "/U"),
                ],
                &[("/T/D", &["[kind <-/T/C]"]), ("/U", &["[<-/N]"])],
            ),
            // A child renamed onto a removed child's path keeps the removal's
            // entry apart from its own, beneath a prim renamed later.
            (
                &[
                    Define("/V"),
                    Define("/V/C"),
                    Remove("/V/C"),
                    Define("/V/D"),
                    Move("/V/D", "/V/C"),
                    Move("/V", "/W"),
                ],
                &[
                    ("/V", &["[]"]),
                    (
                        "/V/C",
                        &[
                            "[add kind specifier typeName]",
                            "[remove]",
                            "[add kind specifier typeName <-/V/D]",
                        ],
                    ),
                    ("/V/D", &["[]"]),
                    ("/W", &["[add kind specifier typeName <-/V]"]),
                ],
            ),
        ];
        for (steps, expected) in cases {
            let mut flat = CowData::new(move_base());
            run_steps(&mut flat, steps);
            for (path, entries) in *expected {
                assert_eq!(ordered(&flat, path), *entries, "{steps:?} {path}");
            }
            for first in 0..steps.len() {
                for last in first + 1..=steps.len() {
                    let mut outer = CowData::new(move_base());
                    run_steps(&mut outer, &steps[..first]);
                    let mut inner = CowData::new(&mut outer);
                    run_steps(&mut inner, &steps[first..last]);
                    inner.commit();
                    run_steps(&mut outer, &steps[last..]);
                    for (path, entries) in *expected {
                        assert_eq!(ordered(&outer, path), *entries, "{steps:?} {first}..{last} {path}");
                    }
                }
            }
        }
    }

    /// The entries of `cl` at the paths of `watched` it holds, each with the
    /// fields it reports.
    fn printed(cl: &ChangeList, watched: &[&str]) -> String {
        let rows: Vec<String> = watched
            .iter()
            .filter_map(|path| cl.iter().find(|(at, _)| *at == p(path)))
            .map(|(path, entry)| {
                let fields: Vec<&str> = entry.reported_fields().map(|field| field.as_str()).collect();
                format!("{path}[{}]", fields.join(","))
            })
            .collect();
        rows.join(" ")
    }
    /// One step of a move test's edit.
    #[derive(Clone, Copy, Debug)]
    pub(crate) enum Step {
        /// Write `kind` on the prim at the path.
        Kind(&'static str, &'static str),
        /// Erase the prim's `kind`.
        EraseKind(&'static str),
        /// Write the prim's `specifier`.
        Specify(&'static str, Specifier),
        /// Move the spec at the first path to the second.
        Move(&'static str, &'static str),
        /// Remove the spec with its subtree.
        Remove(&'static str),
        /// Define a `Scope` with a `kind`.
        Define(&'static str),
        /// Add a variant set to the prim.
        VariantSet(&'static str),
        /// Create an `over`.
        Over(&'static str),
        /// Create variant `v=name` of the prim.
        Variant(&'static str, &'static str),
        /// Copy the spec at the first path to the second.
        Copy(&'static str, &'static str),
        /// Create a prim spec and write its `specifier`, beneath the spec API.
        Raw(&'static str, Specifier),
        /// Write the prim's `primChildren`.
        Children(&'static str, &'static [&'static str]),
        /// Create a `double` attribute.
        Attr(&'static str),
        /// Write the attribute's `default`.
        Default(&'static str),
    }

    /// A `framesPerSecond` a nested overlay writes and puts back reports a
    /// `timeCodesPerSecond` change beside it on a layer that authors no
    /// rate, as the same edit made in one overlay does (C++
    /// `Sdf_ChangeManager::DidChangeField`).
    #[test]
    fn nested_rate_restored() {
        let root = Path::abs_root();
        let fps = FieldKey::FramesPerSecond.as_str();
        let cl = derive(Data::rooted(), |c| {
            let mut nested = CowData::new(&mut *c);
            nested.set_field(&root, fps, Value::Double(12.0));
            nested.erase_field(&root, fps);
            nested.commit();
        });
        let entry = entry_at(&cl, "/");
        assert!(
            entry.changed(fps) && entry.changed(FieldKey::TimeCodesPerSecond.as_str()),
            "{entry:?}"
        );
    }

    /// Writes and namespace moves in one edit report the fields C++ 26.08
    /// reports for them: a move reports none it carried, a rename carries the
    /// writes made to the spec to its new name, and a reparent leaves them at
    /// the old one. A write between two hops lands at the name it was made
    /// at, the last rename carrying it on. Each case prints the prims of the
    /// edit that record an entry, with the fields they report. C++ keeps an
    /// empty entry at the old name of a prim created and then renamed.
    #[test]
    fn move_write_history() {
        use Step::*;
        let cases: &[(&[Step], &str)] = &[
            (&[Move("/N", "/T")], "/N[] /T[]"),
            (&[Kind("/N", "group"), Move("/N", "/T")], "/N[] /T[kind]"),
            (&[Kind("/N", "group"), Move("/N", "/X/T")], "/N[kind] /X/T[]"),
            (&[Move("/N", "/T"), Kind("/T", "group")], "/N[] /T[kind]"),
            (&[Move("/N", "/T"), Kind("/T", "component")], "/N[] /T[]"),
            (&[Move("/N", "/T"), EraseKind("/T")], "/N[] /T[kind]"),
            (&[Move("/N", "/T"), Remove("/T")], "/N[] /T[]"),
            (&[Kind("/N", "group"), Move("/N", "/T"), Remove("/T")], "/N[] /T[kind]"),
            (&[Move("/N", "/T"), Kind("/T", "group"), Remove("/T")], "/N[] /T[kind]"),
            (
                &[Kind("/N", "group"), Move("/N", "/T"), Move("/T", "/U")],
                "/N[] /U[kind]",
            ),
            (
                &[Move("/N", "/T"), Kind("/T", "group"), Move("/T", "/U")],
                "/N[] /U[kind]",
            ),
            (
                &[Kind("/N", "group"), Move("/N", "/T"), Move("/T", "/Y/U")],
                "/N[] /T[kind] /Y/U[]",
            ),
            (
                &[Kind("/N", "group"), Move("/N", "/X/T"), Move("/X/T", "/X/U")],
                "/N[kind] /X/U[]",
            ),
            (&[Move("/N", "/X/T"), Move("/X/T", "/Y/U")], "/N[] /X/T[] /Y/U[]"),
            (
                &[Specify("/N", Specifier::Over), Move("/N", "/T")],
                "/N[] /T[specifier]",
            ),
            (
                &[Move("/N", "/T"), Specify("/T", Specifier::Over)],
                "/N[] /T[specifier]",
            ),
            (&[Move("/N", "/T"), Specify("/T", Specifier::Def)], "/N[] /T[]"),
            (&[Define("/V"), Move("/V", "/W")], "/V[] /W[kind,specifier,typeName]"),
        ];
        let watched = ["/N", "/T", "/U", "/V", "/W", "/X/T", "/X/U", "/Y/U"];
        for (steps, expected) in cases {
            let cl = derive(move_base(), |c| run_steps(c, steps));
            assert_eq!(printed(&cl, &watched), *expected, "{expected}");
            assert_splits(move_base, steps);
        }
    }

    /// A prim renamed onto a path where the edit erased a prim leaves the
    /// erased prim's writes there, as C++ `SdfChangeList::DidChangePrimName`
    /// keeps the removal's entry apart from the one the rename brings, and a
    /// rename on takes only its own. Each case is C++ 26.08's.
    #[test]
    fn move_prior_occupant() {
        use Step::*;
        let cases: &[(&[Step], &str)] = &[
            (
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Specify("/X", Specifier::Over),
                    Move("/X", "/T"),
                ],
                "/N[] /T[specifier] /X[kind]",
            ),
            (
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Specify("/X", Specifier::Over),
                ],
                "/N[] /X[kind,specifier]",
            ),
            (&[Kind("/X", "group"), Remove("/X"), Move("/N", "/X")], "/N[] /X[kind]"),
            (&[Over("/V"), Remove("/V"), Over("/V")], "/V[]"),
            (
                &[Move("/X", "/V"), Remove("/V"), Over("/V"), Move("/V", "/Y/T")],
                "/V[] /X[] /Y/T[]",
            ),
            (
                &[
                    Move("/X", "/V"),
                    Specify("/V", Specifier::Over),
                    Remove("/V"),
                    Over("/V"),
                    Remove("/V"),
                    Move("/N", "/V"),
                ],
                "/N[] /V[specifier] /X[]",
            ),
            (&[Remove("/X"), Over("/X"), Remove("/X"), Over("/X")], "/X[]"),
            (
                &[Define("/V"), Remove("/V"), Move("/N", "/V"), Move("/V", "/T")],
                "/N[] /T[] /V[kind,specifier,typeName]",
            ),
            (
                &[Remove("/X"), Raw("/X", Specifier::Def), Move("/X", "/T")],
                "/T[specifier] /X[]",
            ),
            (
                &[Remove("/X"), Raw("/X", Specifier::Over), Move("/X", "/T")],
                "/T[] /X[]",
            ),
            (
                &[
                    Remove("/X"),
                    Over("/X"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Move("/X", "/T"),
                ],
                "/N[] /T[] /X[]",
            ),
            (
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Specify("/X", Specifier::Over),
                    Remove("/X"),
                ],
                "/N[] /X[kind,specifier]",
            ),
            (
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Specify("/X", Specifier::Over),
                    Move("/X", "/Y/T"),
                ],
                "/N[] /X[kind,specifier] /Y/T[]",
            ),
            (
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Kind("/X", "group"),
                    Move("/X", "/T"),
                ],
                "/N[] /T[kind] /X[kind]",
            ),
            (
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Kind("/X", "component"),
                    Move("/X", "/T"),
                ],
                "/N[] /T[] /X[kind]",
            ),
            (
                &[Kind("/X", "group"), Remove("/X"), Define("/X"), Move("/X", "/T")],
                "/T[kind,specifier,typeName] /X[kind]",
            ),
            (
                &[VariantSet("/X"), Remove("/X"), Move("/N", "/X"), Move("/X", "/T")],
                "/N[] /T[] /X[variantSetChildren]",
            ),
            (
                &[
                    Move("/X", "/V"),
                    Kind("/V", "group"),
                    Remove("/V"),
                    Move("/N", "/V"),
                    Specify("/V", Specifier::Over),
                    Move("/V", "/T"),
                ],
                "/N[] /T[specifier] /V[kind] /X[]",
            ),
        ];
        let watched = ["/N", "/T", "/V", "/X", "/Y/T"];
        for (steps, expected) in cases {
            let cl = derive(move_base(), |c| run_steps(c, steps));
            assert_eq!(printed(&cl, &watched), *expected, "{expected}");
            assert_splits(move_base, steps);
        }
        // The erased prims report their removals, and the renamed one its add.
        let cl = derive(move_base(), |c| run_steps(c, cases[0].0));
        let flags = |path: &str| cl.iter().find(|(at, _)| *at == p(path)).map(|(_, entry)| entry.flags);
        assert_eq!(flags("/X"), Some(ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert_eq!(flags("/N"), Some(ChangeFlags::REMOVE_NON_INERT_PRIM));
        assert_eq!(flags("/T"), Some(ChangeFlags::ADD_NON_INERT_PRIM));
        // A nested overlay committed amid the edit hands each record on as
        // the edit made it: the steps before it, in it, and after it.
        // The steps before a nested overlay, in it and after it, and the rows.
        type Nested<'a> = (&'a [Step], &'a [Step], &'a [Step], &'a str);
        let nested: &[Nested<'_>] = &[
            (
                &[],
                &[
                    Kind("/X", "group"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Specify("/X", Specifier::Over),
                ],
                &[Move("/X", "/T")],
                "/N[] /T[specifier] /X[kind]",
            ),
            (
                &[Move("/X", "/V")],
                &[Specify("/V", Specifier::Over), Remove("/V")],
                &[Move("/N", "/V"), Move("/V", "/T")],
                "/N[] /T[] /V[specifier] /X[]",
            ),
            (
                &[Move("/X", "/V")],
                &[
                    Kind("/V", "group"),
                    Remove("/V"),
                    Move("/N", "/V"),
                    Specify("/V", Specifier::Over),
                ],
                &[Move("/V", "/T")],
                "/N[] /T[specifier] /V[kind] /X[]",
            ),
            (
                &[Kind("/X", "group"), Remove("/X"), Move("/N", "/X")],
                &[Move("/X", "/Y/T")],
                &[],
                "/N[] /X[kind] /Y/T[]",
            ),
            (
                &[Move("/X", "/V")],
                &[Specify("/V", Specifier::Over), Remove("/V"), Move("/N", "/V")],
                &[Move("/V", "/T")],
                "/N[] /T[] /V[specifier] /X[]",
            ),
        ];
        for (before, within, after, expected) in nested {
            let flat = derive(move_base(), |c| {
                run_steps(c, before);
                run_steps(c, within);
                run_steps(c, after);
            });
            assert_eq!(printed(&flat, &watched), *expected, "flat {expected}");
            let mut outer = CowData::new(move_base());
            run_steps(&mut outer, before);
            let mut inner = CowData::new(&mut outer);
            run_steps(&mut inner, within);
            inner.commit();
            run_steps(&mut outer, after);
            let cl = ChangeList::from_overlay(&outer);
            assert_eq!(printed(&cl, &watched), *expected, "nested {expected}");
        }
    }
    /// A variant removed and created again once keeps the writes of each
    /// lifetime apart, as C++ keeps the removal's entry apart from the add's,
    /// and one that went through a lifetime created and removed in between
    /// is marked so. Each record reads the same whatever overlay committed
    /// each step.
    #[test]
    fn variant_replacements() {
        use Step::*;
        let base = || {
            let mut base = move_base();
            run_steps(&mut base, &[Variant("/N", "a")]);
            base
        };
        let (held, fresh) = ("/N{v=a}", "/N{v=b}");
        let readd = [Remove(held), Variant("/N", "a")];
        let cases: &[(&str, Vec<Step>, &str)] = &[
            (
                held,
                [&readd[..], &[Kind(held, "group")]].concat(),
                "removed[] added[kind]",
            ),
            (
                held,
                [&[Kind(held, "group")], &readd[..]].concat(),
                "removed[kind] added[]",
            ),
            (
                held,
                [&[Kind(held, "group")], &readd[..], &[Kind(held, "group")]].concat(),
                "removed[kind] added[kind]",
            ),
            (
                held,
                [
                    &[Kind(held, "group")],
                    &readd[..],
                    &[Kind(held, "group"), EraseKind(held)],
                ]
                .concat(),
                "removed[kind] added[kind]",
            ),
            (
                held,
                [&[Kind(held, "group")], &readd[..], &readd[..], &[Kind(held, "group")]].concat(),
                "transient",
            ),
            (
                held,
                [&readd[..], &[Kind(held, "group")], &readd[..], &[Kind(held, "group")]].concat(),
                "transient",
            ),
            (
                held,
                [&[Kind(held, "group")], &readd[..], &[Kind(held, "group"), Remove(held)]].concat(),
                "transient",
            ),
            (
                held,
                [
                    &[Kind(held, "group")],
                    &readd[..],
                    &[Over("/N{v=a}C1"), Over("/N{v=a}C2"), Children(held, &["C2", "C1"])],
                ]
                .concat(),
                "removed[kind] added[primChildren] reorders",
            ),
            (
                fresh,
                vec![
                    Variant("/N", "b"),
                    Kind(fresh, "group"),
                    Remove(fresh),
                    Variant("/N", "b"),
                    Kind(fresh, "group"),
                ],
                "transient",
            ),
        ];
        let read = |cl: &ChangeList, path: &str| {
            let names = |life: &Lifetime| {
                let mut names: Vec<&str> = life.fields.iter().map(|field| field.as_str()).collect();
                names.sort_unstable();
                names.dedup();
                names.join(",")
            };
            match (entry_at(cl, path).transient, cl.replaced(&p(path))) {
                (true, _) => "transient".to_owned(),
                (false, Some([removed, .., added])) => {
                    let reorders = match added.flags.contains(ChangeFlags::REORDER_CHILDREN) {
                        true => " reorders",
                        false => "",
                    };
                    format!("removed[{}] added[{}]{reorders}", names(removed), names(added))
                }
                (false, _) => "none".to_owned(),
            }
        };
        let nested = |base: &dyn Fn() -> Data, path: &str, steps: &[Step], expected: &str| {
            for first in 0..=steps.len() {
                for last in first..=steps.len() {
                    let mut outer = CowData::new(base());
                    run_steps(&mut outer, &steps[..first]);
                    let mut inner = CowData::new(&mut outer);
                    run_steps(&mut inner, &steps[first..last]);
                    inner.commit();
                    run_steps(&mut outer, &steps[last..]);
                    let cl = ChangeList::from_overlay(&outer);
                    assert_eq!(read(&cl, path), expected, "{expected}, nested {first}..{last}");
                }
            }
        };
        for (path, steps, expected) in cases {
            nested(&base, path, steps, expected);
        }
        // A variant created where a namespace move took one away is no
        // replacement: the move carried the one it took.
        let moved = || {
            let mut base = move_base();
            run_steps(&mut base, &[Variant("/N", "a"), Variant("/N", "b"), Variant("/X", "a")]);
            base
        };
        let steps = [
            Move("/N", "/T"),
            Move("/X", "/N"),
            Variant("/N", "b"),
            Kind("/N{v=b}", "group"),
        ];
        nested(&moved, "/N{v=b}", &steps, "none");
    }

    /// A variant's lifetimes report as C++ 26.08 reports them: one created
    /// again over the record of a variant a move took away reports as its own
    /// lifetime, whatever overlay committed it, and the default `over` a copy
    /// writes into a variant is no write.
    #[test]
    fn variant_lifetimes() {
        use Step::*;
        let base = || {
            let mut base = move_base();
            run_steps(&mut base, &[Variant("/N", "a"), Variant("/X", "b")]);
            base
        };
        // A variant created and removed again over one a removal took with
        // its moved prim is no part of the move.
        let before = [Move("/N", "/V"), Remove("/V"), Move("/X", "/V")];
        let within = [Variant("/V", "a"), Remove("/V{v=a}")];
        let carried = |cl: &ChangeList| {
            cl.iter()
                .find(|(at, _)| *at == p("/V{v=a}"))
                .map(|(_, entry)| entry.carried)
        };
        let flat = derive(base(), |c| {
            run_steps(c, &before);
            run_steps(c, &within);
        });
        assert_eq!(carried(&flat), Some(false));
        let mut outer = CowData::new(base());
        run_steps(&mut outer, &before);
        let mut inner = CowData::new(&mut outer);
        run_steps(&mut inner, &within);
        inner.commit();
        assert_eq!(carried(&ChangeList::from_overlay(&outer)), Some(false));
        // A write to a descendant a move carried, then reparented or removed,
        // stays with the removal as the edit made it, whatever overlay
        // committed it.
        let rows = |cl: &ChangeList| {
            let mut rows: Vec<String> = cl
                .iter()
                .map(|(path, entry)| format!("{path}{:?}{}", entry.flags, entry.carried))
                .collect();
            rows.sort();
            rows
        };
        let before = [Move("/N", "/T")];
        for last in [Move("/T", "/Y/T"), Remove("/T")] {
            let within = [Kind("/T/C", "group"), last];
            let flat = derive(base(), |c| {
                run_steps(c, &before);
                run_steps(c, &within);
            });
            let mut outer = CowData::new(base());
            run_steps(&mut outer, &before);
            let mut inner = CowData::new(&mut outer);
            run_steps(&mut inner, &within);
            inner.commit();
            assert_eq!(rows(&ChangeList::from_overlay(&outer)), rows(&flat));
        } // A prim copied into a variant is created there as an `over`.
        let cl = derive(base(), |c| run_steps(c, &[Copy("/Y", "/X{v=c}"), Remove("/X{v=c}")]));
        assert_eq!(printed(&cl, &["/X{v=c}"]), "/X{v=c}[]");
    }
    /// A move is weighed by its roots, as C++ `DidMoveSpec` records it: an
    /// inert `over` renamed or reparented leaves a removal and an add that
    /// are not inert, and keeps them through a later removal at the root.
    /// The slot a rename keeps reorders nothing, and the target specs of a
    /// renamed relationship report no field they carried. A variant the
    /// move took from beneath the old path went with its prim, and one an
    /// erase removed, before or after the move, is a removal of its own.
    #[test]
    fn move_roots_weighed() {
        let mut base = Data::rooted();
        let names = |name: &str| Value::TokenVec(vec![tf::Token::from(name)].into());
        for (prim, specifier) in [("/O", Specifier::Over), ("/D", Specifier::Def)] {
            PrimSpec::new(&mut base, prim, specifier, "").unwrap();
            let set = p(prim).append_variant_selection("v", "").unwrap();
            base.create_spec(set.clone(), SpecType::VariantSet);
            base.create_spec(p(prim).append_variant_selection("v", "a").unwrap(), SpecType::Variant);
            base.set_field(&p(prim), ChildrenKey::VariantSetChildren.as_str(), names("v"));
            base.set_field(&set, ChildrenKey::VariantChildren.as_str(), names("a"));
        }
        for prim in ["/E", "/F"] {
            PrimSpec::new(&mut base, prim, Specifier::Over, "").unwrap();
        }
        for prim in ["/P", "/P/A", "/P/B", "/X"] {
            PrimSpec::new(&mut base, prim, Specifier::Def, "").unwrap();
        }
        let rel = p("/P.rel");
        RelationshipSpec::new(&mut base, "/P.rel", Variability::Uniform, true).unwrap();
        let target = rel.append_target(&p("/X")).unwrap();
        base.create_spec(target.clone(), SpecType::RelationshipTarget);
        base.set_field(&target, FieldKey::Documentation.as_str(), Value::from("kept"));
        let listed = Value::PathVec(vec![p("/X")]);
        base.set_field(&rel, ChildrenKey::RelationshipTargetChildren.as_str(), listed);
        let structural = ChangeFlags::INERT_PRIM | ChangeFlags::NON_INERT_PRIM;
        let carried = |cl: &ChangeList, path: &str| entry_at(cl, path).carried;
        // A move into a path a prim was created at and erased again keeps no
        // add of its own: the move's root, erased after it, weighs its
        // removal. C++ keeps the inert add of the over created in between on
        // an entry of its own.
        let cl = derive(base.clone(), |c| {
            assert!(remove_spec(c, &p("/F")).unwrap());
            PrimSpec::new(c, "/F", Specifier::Over, "").unwrap();
            assert!(remove_spec(c, &p("/F")).unwrap());
            assert!(move_spec(c, &p("/E"), &p("/F")).unwrap());
            assert!(remove_spec(c, &p("/F")).unwrap());
        });
        assert_eq!(
            entry_at(&cl, "/F").flags & structural,
            ChangeFlags::REMOVE_NON_INERT_PRIM | ChangeFlags::ADD_INERT_PRIM
        );
        for dst in ["/Q", "/X/O"] {
            let cl = derive(base.clone(), |c| assert!(move_spec(c, &p("/O"), &p(dst)).unwrap()));
            assert_eq!(
                entry_at(&cl, "/O").flags & structural,
                ChangeFlags::REMOVE_NON_INERT_PRIM,
                "{dst}"
            );
            assert_eq!(
                entry_at(&cl, dst).flags & structural,
                ChangeFlags::ADD_NON_INERT_PRIM,
                "{dst}"
            );
            assert!(carried(&cl, "/O{v=a}"), "{dst}");
            assert!(carried(&cl, &format!("{dst}{{v=a}}")), "{dst}");
        }
        let cl = derive(base.clone(), |c| {
            assert!(move_spec(c, &p("/O"), &p("/Q")).unwrap());
            assert!(remove_spec(c, &p("/Q")).unwrap());
        });
        // An inert subtree removes at each spec, as C++ `SdfLayer::_DeleteSpec`
        // does, so the variant names its owner.
        assert!(!carried(&cl, "/Q{v=a}"));
        let cl = derive(base.clone(), |c| {
            assert!(move_spec(c, &p("/D"), &p("/R")).unwrap());
            assert!(remove_spec(c, &p("/R")).unwrap());
        });
        // A subtree that is not inert removes at its root alone, which covers
        // the variant's removal: C++ records no entry for it.
        assert!(cl.iter().all(|(path, _)| path.as_str() != "/R{v=a}"));
        let cl = derive(base.clone(), |c| {
            assert!(remove_spec(c, &p("/O")).unwrap());
            assert!(move_spec(c, &p("/E"), &p("/O")).unwrap());
            assert!(move_spec(c, &p("/O"), &p("/T")).unwrap());
        });
        assert!(!carried(&cl, "/O{v=a}"));
        let cl = derive(base.clone(), |c| {
            assert!(remove_spec(c, &p("/F")).unwrap());
            assert!(move_spec(c, &p("/E"), &p("/F")).unwrap());
            assert!(remove_spec(c, &p("/F")).unwrap());
        });
        assert_eq!(
            entry_at(&cl, "/F").flags & structural,
            ChangeFlags::REMOVE_NON_INERT_PRIM
        );
        let cl = derive(base.clone(), |c| {
            assert!(move_spec(c, &p("/E"), &p("/X/T")).unwrap());
            PrimSpec::new(c, "/E", Specifier::Over, "").unwrap();
        });
        let both = ChangeFlags::REMOVE_NON_INERT_PRIM | ChangeFlags::ADD_INERT_PRIM;
        assert_eq!(entry_at(&cl, "/E").flags & structural, both);
        let cl = derive(base.clone(), |c| {
            assert!(move_spec(c, &p("/E"), &p("/X/T")).unwrap());
            assert!(remove_spec(c, &p("/X/T")).unwrap());
        });
        let both = ChangeFlags::ADD_NON_INERT_PRIM | ChangeFlags::REMOVE_INERT_PRIM;
        assert_eq!(entry_at(&cl, "/X/T").flags & structural, both);
        let cl = derive(base.clone(), |c| {
            assert!(move_spec(c, &p("/P/A"), &p("/P/C")).unwrap());
            assert!(move_spec(c, &p("/P"), &p("/T")).unwrap());
        });
        assert!(cl.iter().all(|(_, entry)| !entry.flags.intersects(REORDERS)));
        let cl = derive(base, |c| assert!(move_spec(c, &rel, &p("/P.out")).unwrap()));
        let moved = p("/P.out").append_target(&p("/X")).unwrap();
        assert!(entry_at(&cl, moved.as_str()).reported_fields().next().is_none());
    }

    /// A nested overlay's write that permuted a child list reorders it in the
    /// overlay it commits into, whatever its writes left the list holding,
    /// as C++ reports each write.
    #[test]
    fn nested_reorder_kept() {
        let mut base = Data::rooted();
        for prim in ["/Z", "/Z/C", "/Z/S"] {
            PrimSpec::new(&mut base, prim, Specifier::Def, "").unwrap();
        }
        let mut outer = CowData::new(base);
        PrimSpec::new(&mut outer, "/Z/D", Specifier::Def, "").unwrap();
        let mut inner = CowData::new(&mut outer);
        let names = Value::TokenVec(["S", "C", "D"].map(tf::Token::from).to_vec().into());
        inner.set_field(&p("/Z"), ChildrenKey::PrimChildren.as_str(), names);
        assert!(remove_spec(&mut inner, &p("/Z/D")).unwrap());
        inner.commit();
        let cl = ChangeList::from_overlay(&outer);
        assert!(entry_at(&cl, "/Z").flags.contains(ChangeFlags::REORDER_CHILDREN));
    }

    /// The add of a prim an overlay created is weighed as the spec stands
    /// when the entry closes, whichever nested overlays made the writes
    /// before it: as one overlay making them all weighs it.
    #[test]
    fn nested_add_weight() {
        use Step::*;
        let structural = ChangeFlags::INERT_PRIM | ChangeFlags::NON_INERT_PRIM;
        let flags = |cl: &ChangeList| entry_at(cl, "/A").flags & structural;
        let (def, over) = (Specify("/A", Specifier::Def), Specify("/A", Specifier::Over));
        // Each step after the outer overlay creates `/A` as a `def`, in the
        // order made, by the overlay that makes it: the middle one before
        // the inner one opens (1), the inner one (2), the middle one after
        // the inner one commits (3), the outer one after both commit (0).
        let cases: &[&[(u8, Step)]] = &[
            &[(1, over), (2, def), (0, Remove("/A"))],
            &[(1, over), (2, def), (2, Remove("/A"))],
            &[(2, over), (3, Remove("/A"))],
        ];
        for case in cases {
            let by = |level| -> Vec<Step> {
                let made = case.iter().filter(|(at, _)| *at == level);
                made.map(|(_, step)| *step).collect()
            };
            let flat = derive(Data::rooted(), |c| {
                PrimSpec::new(c, "/A", Specifier::Def, "").unwrap();
                run_steps(c, &case.iter().map(|(_, step)| *step).collect::<Vec<_>>());
            });
            let mut outer = CowData::new(Data::rooted());
            PrimSpec::new(&mut outer, "/A", Specifier::Def, "").unwrap();
            let mut middle = CowData::new(&mut outer);
            run_steps(&mut middle, &by(1));
            let mut inner = CowData::new(&mut middle);
            run_steps(&mut inner, &by(2));
            inner.commit();
            run_steps(&mut middle, &by(3));
            middle.commit();
            run_steps(&mut outer, &by(0));
            let nested = ChangeList::from_overlay(&outer);
            assert_eq!(flags(&nested), flags(&flat), "{case:?}");
            // A def written to over and back is a def's add, as C++ weighs a
            // prim's add by the specifier it was created with.
            if case.len() == 3 {
                let live = ChangeFlags::ADD_NON_INERT_PRIM | ChangeFlags::REMOVE_NON_INERT_PRIM;
                assert_eq!(flags(&flat), live, "{case:?}");
            }
        }
    }

    /// A move a nested overlay makes stays one when it commits: the moved
    /// spec reports no field it carried in the overlay it commits into, a
    /// write the nested overlay made to it after the move does, and the
    /// move's roots are weighed there as the move left them.
    #[test]
    fn nested_move_installs() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/N", Specifier::Def, "Xform").unwrap();
        base.set_field(&p("/N"), FieldKey::Kind.as_str(), Value::token("component"));
        PrimSpec::new(&mut base, "/M", Specifier::Def, "Xform").unwrap();
        PrimSpec::new(&mut base, "/O", Specifier::Over, "").unwrap();
        let mut outer = CowData::new(base);
        let mut inner = CowData::new(&mut outer);
        assert!(move_spec(&mut inner, &p("/N"), &p("/T")).unwrap());
        assert!(move_spec(&mut inner, &p("/M"), &p("/W")).unwrap());
        assert!(move_spec(&mut inner, &p("/O"), &p("/Q")).unwrap());
        inner.set_field(&p("/W"), FieldKey::Kind.as_str(), Value::token("group"));
        inner.commit();
        let cl = ChangeList::from_overlay(&outer);
        let reported = |path: &str| -> Vec<String> {
            entry_at(&cl, path)
                .reported_fields()
                .map(|field| field.to_string())
                .collect()
        };
        assert!(reported("/T").is_empty());
        assert_eq!(reported("/W"), ["kind"]);
        assert!(entry_at(&cl, "/T").net_changed(FieldKey::TypeName.as_str()));
        assert!(entry_at(&cl, "/Q").flags.contains(ChangeFlags::ADD_NON_INERT_PRIM));
    }

    /// A base with `/N` holding the attributes `x` and `y`.
    fn renamable() -> Data {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/N", Specifier::Def, "Xform").unwrap();
        AttributeSpec::new(&mut base, "/N.x", "double", Variability::Varying, false).unwrap();
        AttributeSpec::new(&mut base, "/N.y", "double", Variability::Varying, false).unwrap();
        base
    }

    /// A property renamed in place leaves its old name to the new one, which
    /// reports the writes the property's lifetime made, as C++
    /// `SdfChangeList::DidChangePropertyName` moves the entry. A rename a
    /// nested overlay makes reaches the overlay it commits into as one.
    #[test]
    fn property_rename_entries() {
        // A rename that fails before its end leaves its new name an add.
        let mut failed = CowData::new(renamable());
        failed.install(Some(&p("/N.z")));
        failed.create_spec(p("/N.z"), SpecType::Attribute);
        failed.install(None);
        let cl = ChangeList::from_overlay(&failed);
        assert_eq!(entry_at(&cl, "/N.z").rename, None);
        assert!(entry_at(&cl, "/N.z").flags.contains(ChangeFlags::ADD_PROPERTY));
        assert!(failed.has_spec(&p("/N.x")));
        // One that fails before it creates anything leaves the rename an
        // earlier one in the edit made to its new name.
        let mut failed = CowData::new(renamable());
        assert!(move_spec(&mut failed, &p("/N.x"), &p("/N.z")).unwrap());
        assert!(move_spec(&mut failed, &p("/N.y"), &p("/N.z")).is_err());
        let cl = ChangeList::from_overlay(&failed);
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::In));

        let mut outer = CowData::new(renamable());
        outer.set_field(&p("/N.x"), "default", Value::Double(9.0));
        assert!(move_spec(&mut outer, &p("/N.x"), &p("/N.z")).unwrap());
        let cl = ChangeList::from_overlay(&outer);
        assert_eq!(entry_at(&cl, "/N.x").rename, Some(Rename::Away));
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::In));
        let fields: Vec<&str> = entry_at(&cl, "/N.z").reported_fields().map(tf::Token::as_str).collect();
        assert_eq!(fields, ["default"]);

        let mut outer = CowData::new(renamable());
        let mut inner = CowData::new(&mut outer);
        assert!(move_spec(&mut inner, &p("/N.x"), &p("/N.z")).unwrap());
        inner.commit();
        let cl = ChangeList::from_overlay(&outer);
        assert_eq!(entry_at(&cl, "/N.x").rename, Some(Rename::Away));
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::In));

        // A property a nested overlay creates and removes at a name a rename
        // left is a removal there, which C++ reports.
        let mut outer = CowData::new(renamable());
        assert!(move_spec(&mut outer, &p("/N.x"), &p("/N.z")).unwrap());
        let mut inner = CowData::new(&mut outer);
        AttributeSpec::new(&mut inner, "/N.x", "double", Variability::Varying, false).unwrap();
        assert!(remove_spec(&mut inner, &p("/N.x")).unwrap());
        inner.commit();
        let cl = ChangeList::from_overlay(&outer);
        assert_eq!(entry_at(&cl, "/N.x").rename, None);
        assert!(entry_at(&cl, "/N.x").flags.contains(ChangeFlags::REMOVE_PROPERTY));
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::In));
    }

    /// An overlay's property lifetimes end with its edit: a rollback forgets
    /// the renames it made, and after a commit the property a rename left is
    /// the base's own.
    #[test]
    fn property_rename_reuse() {
        let mut cow = CowData::new(renamable());
        assert!(move_spec(&mut cow, &p("/N.x"), &p("/N.z")).unwrap());
        cow.rollback();
        assert!(remove_spec(&mut cow, &p("/N.x")).unwrap());
        let cl = ChangeList::from_overlay(&cow);
        assert_eq!(entry_at(&cl, "/N.x").rename, None);
        assert!(entry_at(&cl, "/N.x").flags.contains(ChangeFlags::REMOVE_PROPERTY));

        let mut cow = CowData::new(renamable());
        assert!(move_spec(&mut cow, &p("/N.x"), &p("/N.z")).unwrap());
        cow.commit();
        assert!(move_spec(&mut cow, &p("/N.z"), &p("/N.w")).unwrap());
        let cl = ChangeList::from_overlay(&cow);
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::Away));
        assert_eq!(entry_at(&cl, "/N.w").rename, Some(Rename::In));
        assert!(cl.entries().iter().all(|(path, _)| path.as_str() != "/N.x"));
    }

    /// An overlay's move windows end with its edit: after a rollback or a
    /// commit taken while a move was under way, a spec created and written
    /// is the edit's own, its write reported.
    #[test]
    fn move_windows_reset() {
        for commit in [false, true] {
            let mut cow = CowData::new(Data::rooted());
            let (src, dst) = (p("/S"), p("/A"));
            cow.install(Some(&dst));
            cow.uproot(Some(&src));
            match commit {
                true => cow.commit(),
                false => cow.rollback(),
            }
            PrimSpec::new(&mut cow, "/A", Specifier::Def, "").unwrap();
            cow.set_field(&dst, FieldKey::Documentation.as_str(), Value::from("doc"));
            let cl = ChangeList::from_overlay(&cow);
            let entry = entry_at(&cl, "/A");
            assert!(!entry.carried, "commit {commit}");
            let documentation = FieldKey::Documentation.as_str();
            assert!(
                entry.reported_fields().any(|field| field.as_str() == documentation),
                "commit {commit}"
            );
        }
    }

    /// A rename takes a property's expression with it and moves only the
    /// property's entry, as C++ `SdfChangeList::_MoveEntry` does: the
    /// expression the overlay created beneath the old name keeps its record
    /// there, and the one the rename carried reports nothing.
    #[test]
    fn property_rename_children() {
        let mut cow = CowData::new(renamable());
        cow.create_spec(p("/N.x.expression"), SpecType::Expression);
        cow.set_field(&p("/N.x.expression"), "default", Value::Double(1.0));
        let names = Value::TokenVec(vec![tf::Token::from("expression")].into());
        cow.set_field(&p("/N.x"), ChildrenKey::ExpressionChildren.as_str(), names);
        assert!(move_spec(&mut cow, &p("/N.x"), &p("/N.z")).unwrap());
        let cl = ChangeList::from_overlay(&cow);
        let reports = |cl: &ChangeList, path: &str| {
            cl.iter()
                .any(|(at, entry)| at.as_str() == path && entry.reported_fields().next().is_some())
        };
        assert!(reports(&cl, "/N.x.expression"));
        assert!(!reports(&cl, "/N.z.expression"));
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::In));
        // A further rename takes it on, and reports nothing at either name.
        assert!(move_spec(&mut cow, &p("/N.z"), &p("/N.w")).unwrap());
        let cl = ChangeList::from_overlay(&cow);
        assert!(reports(&cl, "/N.x.expression"));
        assert!(!reports(&cl, "/N.z.expression") && !reports(&cl, "/N.w.expression"));

        // An expression the rename installs over the record of one removed
        // there before keeps that record's writes when the next rename takes
        // it away.
        let expression = |cow: &mut CowData<Data>, owner: &str| {
            let path = format!("{owner}.expression");
            cow.create_spec(p(&path), SpecType::Expression);
            cow.set_field(&p(&path), "default", Value::Double(1.0));
            let names = Value::TokenVec(vec![tf::Token::from("expression")].into());
            cow.set_field(&p(owner), ChildrenKey::ExpressionChildren.as_str(), names);
        };
        let mut cow = CowData::new(renamable());
        expression(&mut cow, "/N.y");
        assert!(remove_spec(&mut cow, &p("/N.y")).unwrap());
        cow.erase_field(&p("/N.x"), "default");
        expression(&mut cow, "/N.x");
        cow.erase_field(&p("/N.x.expression"), "default");
        assert!(move_spec(&mut cow, &p("/N.x"), &p("/N.y")).unwrap());
        assert!(move_spec(&mut cow, &p("/N.y"), &p("/N.w")).unwrap());
        let cl = ChangeList::from_overlay(&cow);
        let fields: Vec<&str> = entry_at(&cl, "/N.y.expression")
            .reported_fields()
            .map(tf::Token::as_str)
            .collect();
        assert!(fields.contains(&"default"), "{fields:?}");
    }

    /// Authors relationship `rel` targeting `/T`, with a `double` relational
    /// attribute `w` on the target, and returns the attribute's path.
    fn relational_attr(data: &mut Data, rel: &str) -> Path {
        RelationshipSpec::new(&mut *data, rel, Variability::Uniform, true).unwrap();
        let target = p("/T");
        let held = p(rel).append_target(&target).unwrap();
        data.create_spec(held.clone(), SpecType::RelationshipTarget);
        let listed = Value::PathVec(vec![target]);
        data.set_field(&p(rel), ChildrenKey::RelationshipTargetChildren.as_str(), listed);
        let attr = held.append_relational_attribute("w").unwrap();
        data.create_spec(attr.clone(), SpecType::Attribute);
        data.set_field(&attr, FieldKey::TypeName.as_str(), Value::token("double"));
        let names = Value::TokenVec(vec![tf::Token::from("w")].into());
        data.set_field(&held, ChildrenKey::PropertyChildren.as_str(), names);
        attr
    }

    /// A relational attribute the edit removed keeps its removal when a
    /// rename carries another one to its path, as C++ records the rename as
    /// the property's entry alone and keeps the removal's.
    #[test]
    fn carried_keeps_removal() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/P", Specifier::Def, "").unwrap();
        for rel in ["/P.r", "/P.q"] {
            relational_attr(&mut base, rel);
        }
        let removed = p("/P.r[/T].w");
        let edit = |c: &mut dyn AbstractData| {
            assert!(remove_spec(c, &removed).unwrap());
            assert!(move_spec(c, &p("/P.r"), &p("/P.s")).unwrap());
            assert!(move_spec(c, &p("/P.q"), &p("/P.r")).unwrap());
        };
        let flat = derive(base.clone(), |c| edit(c));
        // The same edit made by a nested overlay reaches the one it commits
        // into as made there.
        let mut outer = CowData::new(base.clone());
        let mut inner = CowData::new(&mut outer);
        edit(&mut inner);
        inner.commit();
        let nested = ChangeList::from_overlay(&outer);
        for cl in [&flat, &nested] {
            assert!(has_flag(cl, removed.as_str(), ChangeFlags::REMOVE_PROPERTY));
            assert!(!has_flag(cl, removed.as_str(), ChangeFlags::ADD_PROPERTY));
            assert!(!has_flag(cl, "/P.s[/T].w", ChangeFlags::ADD_PROPERTY));
        }
        // A relational attribute the edit added keeps its add when a rename
        // carries it away, and the one the rename carried reports none.
        let cl = derive(base, |c| {
            let added = p("/P.q[/T].v");
            c.create_spec(added.clone(), SpecType::Attribute);
            c.set_field(&added, FieldKey::TypeName.as_str(), Value::token("double"));
            let names = Value::TokenVec(["w", "v"].map(tf::Token::from).to_vec().into());
            c.set_field(&p("/P.q[/T]"), ChildrenKey::PropertyChildren.as_str(), names);
            assert!(move_spec(c, &p("/P.q"), &p("/P.z")).unwrap());
        });
        assert!(has_flag(&cl, "/P.q[/T].v", ChangeFlags::ADD_PROPERTY));
        assert!(!has_flag(&cl, "/P.z[/T].v", ChangeFlags::ADD_PROPERTY));
    }

    /// A relational attribute removed after two renames brought it back to
    /// the path it started at reports its removal, as C++ records the
    /// renames on the relationship's entry alone and the removal on the
    /// attribute's. A nested overlay making the removal records the same.
    #[test]
    fn carried_back_removed() {
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/P", Specifier::Def, "").unwrap();
        let attr = relational_attr(&mut base, "/P.r");

        let renames = |c: &mut dyn AbstractData| {
            assert!(move_spec(c, &p("/P.r"), &p("/P.s")).unwrap());
            assert!(move_spec(c, &p("/P.s"), &p("/P.r")).unwrap());
        };
        let flat = derive(base.clone(), |c| {
            renames(c);
            assert!(remove_spec(c, &attr).unwrap());
        });
        let mut outer = CowData::new(base.clone());
        renames(&mut outer);
        let mut inner = CowData::new(&mut outer);
        assert!(remove_spec(&mut inner, &attr).unwrap());
        inner.commit();
        let nested = ChangeList::from_overlay(&outer);
        for cl in [&flat, &nested] {
            assert!(has_flag(cl, attr.as_str(), ChangeFlags::REMOVE_PROPERTY));
            assert!(!has_flag(cl, attr.as_str(), ChangeFlags::ADD_PROPERTY));
        }
        // The renames alone leave the attribute as it was.
        let cl = derive(base, |c| renames(c));
        assert!(!has_flag(&cl, attr.as_str(), ChangeFlags::REMOVE_PROPERTY));
    }

    /// Removing a relationship reports the relationship alone, whatever
    /// renames the edit made before or makes after: the relational attribute
    /// beneath it goes with it, as C++ `SdfLayer::_DeleteSpec` reports the
    /// root of a removal that is not inert.
    #[test]
    fn relationship_removed_alone() {
        use Step::*;
        let mut base = Data::rooted();
        PrimSpec::new(&mut base, "/P", Specifier::Def, "").unwrap();
        for rel in ["/P.r", "/P.q"] {
            relational_attr(&mut base, rel);
        }
        // The connections of the attribute go too, which its entry records
        // as one a move carried, reporting nothing.
        let mut connected = base.clone();
        let paths = Value::PathListOp(sdf::PathListOp::explicit([p("/Q.out")]));
        connected.set_field(&p("/P.r[/T].w"), FieldKey::ConnectionPaths.as_str(), paths);
        for step in [Remove("/P.r"), Move("/P.r", "/P.s")] {
            let cl = derive(connected.clone(), |c| run_steps(c, &[step]));
            let entry = entry_at(&cl, "/P.r[/T].w");
            assert_eq!(entry.flags, ChangeFlags::CHANGE_ATTRIBUTE_CONNECTION, "{step:?}");
            assert!(entry.carried && entry.reported_fields().next().is_none(), "{step:?}");
        }

        // The removals of a diff, weighed together, weigh it alike.
        let mut doomed: PathMap<Removal> = ["/P.r", "/P.r[/T]", "/P.r[/T].w"]
            .map(|path| (p(path), Removal::Alone))
            .into_iter()
            .collect();
        sdf::weigh_removals(&base, &mut doomed);
        assert_eq!(doomed[&p("/P.r")], Removal::NonInert);
        assert_eq!(doomed[&p("/P.r[/T].w")], Removal::Covered);

        let cases: &[&[Step]] = &[
            &[Remove("/P.r")],
            &[Move("/P.r", "/P.s"), Move("/P.s", "/P.r"), Remove("/P.r")],
            &[Remove("/P.r"), Move("/P.q", "/P.r")],
        ];
        for case in cases {
            for split in 0..=case.len() {
                let mut outer = CowData::new(base.clone());
                run_steps(&mut outer, &case[..split]);
                let mut inner = CowData::new(&mut outer);
                run_steps(&mut inner, &case[split..]);
                inner.commit();
                let cl = ChangeList::from_overlay(&outer);
                let at = "/P.r[/T].w";
                assert!(!has_flag(&cl, at, ChangeFlags::REMOVE_PROPERTY), "{case:?} at {split}");
                assert!(
                    has_flag(&cl, "/P.r", ChangeFlags::REMOVE_PROPERTY),
                    "{case:?} at {split}"
                );
            }
        }
    }

    /// A mapper's argument list changed and put back is changed info, as C++
    /// `Sdf_ChangeManager::DidChangeField` records it.
    #[test]
    fn mapper_args_restored() {
        let mapper = p("/P.x").append_mapper(&p("/T.y")).unwrap();
        let mut base = Data::rooted();
        base.create_spec(mapper.clone(), SpecType::Mapper);
        let field = ChildrenKey::MapperArgChildren.as_str();
        let names = |name: &str| Value::TokenVec(vec![tf::Token::from(name)].into());
        base.set_field(&mapper, field, names("scale"));
        let cl = derive(base, |c| {
            c.set_field(&mapper, field, names("bias"));
            c.set_field(&mapper, field, names("scale"));
        });
        let entry = entry_at(&cl, mapper.as_str());
        assert!(entry.reported_fields().any(|name| name.as_str() == field));
    }

    /// A property a nested overlay removed and created again reaches the
    /// overlay it commits into as two lifetimes: the removal keeps its writes
    /// at the path when the new property is renamed away, as C++ keeps it on
    /// its own entry (`R/N.x[default]`).
    #[test]
    fn property_rename_recreated() {
        let fields = |cl: &ChangeList, path: &str| -> Vec<String> {
            let entry = entry_at(cl, path);
            entry.reported_fields().map(|field| field.as_str().to_owned()).collect()
        };
        let recreate = |data: &mut CowData<&mut CowData<Data>>| {
            AttributeSpec::new(&mut *data, "/N.x", "double", Variability::Varying, false).unwrap();
            data.set_field(&p("/N.x"), "default", Value::Double(9.0));
            assert!(remove_spec(&mut *data, &p("/N.x")).unwrap());
            AttributeSpec::new(&mut *data, "/N.x", "double", Variability::Varying, false).unwrap();
        };

        // The base property renamed away first: C++ reports
        // `R/N.w[typeName] R/N.x[default,typeName] I/N.z[]`.
        let mut outer = CowData::new(renamable());
        assert!(move_spec(&mut outer, &p("/N.x"), &p("/N.z")).unwrap());
        let mut inner = CowData::new(&mut outer);
        recreate(&mut inner);
        inner.commit();
        assert!(move_spec(&mut outer, &p("/N.x"), &p("/N.w")).unwrap());
        let cl = ChangeList::from_overlay(&outer);
        assert_eq!(entry_at(&cl, "/N.x").rename, None);
        assert!(entry_at(&cl, "/N.x").flags.contains(ChangeFlags::REMOVE_PROPERTY));
        assert!(fields(&cl, "/N.x").contains(&"default".to_owned()));
        assert!(!fields(&cl, "/N.w").contains(&"default".to_owned()));
        assert_eq!(entry_at(&cl, "/N.z").rename, Some(Rename::In));

        // The base property replaced in place: C++ reports
        // `R/N.x[default] R/N.z[typeName]`.
        let mut outer = CowData::new(renamable());
        let mut inner = CowData::new(&mut outer);
        inner.set_field(&p("/N.x"), "default", Value::Double(9.0));
        assert!(remove_spec(&mut inner, &p("/N.x")).unwrap());
        AttributeSpec::new(&mut inner, "/N.x", "double", Variability::Varying, false).unwrap();
        inner.commit();
        assert!(move_spec(&mut outer, &p("/N.x"), &p("/N.z")).unwrap());
        let cl = ChangeList::from_overlay(&outer);
        assert_eq!(entry_at(&cl, "/N.x").rename, None);
        assert!(entry_at(&cl, "/N.x").flags.contains(ChangeFlags::REMOVE_PROPERTY));
        assert_eq!(fields(&cl, "/N.x"), ["default"]);
        assert!(!fields(&cl, "/N.z").contains(&"default".to_owned()));

        // A property its prim's removal covered, created again with the prim,
        // keeps that weight when a nested overlay commits it, as when the
        // edit is made directly.
        let rebuild = |data: &mut dyn AbstractData| {
            assert!(remove_spec(&mut *data, &p("/N")).unwrap());
            PrimSpec::new(&mut *data, "/N", Specifier::Def, "Xform").unwrap();
            AttributeSpec::new(&mut *data, "/N.x", "double", Variability::Varying, false).unwrap();
        };
        let mut direct = CowData::new(renamable());
        rebuild(&mut direct);
        let mut outer = CowData::new(renamable());
        let mut inner = CowData::new(&mut outer);
        rebuild(&mut inner);
        inner.commit();
        let (direct, nested) = (ChangeList::from_overlay(&direct), ChangeList::from_overlay(&outer));
        assert_eq!(entry_at(&nested, "/N.x").flags, entry_at(&direct, "/N.x").flags);
        assert!(!entry_at(&nested, "/N.x").flags.contains(ChangeFlags::REMOVE_PROPERTY));

        // As does one the edit created before the prim's removal.
        let rebuild = |data: &mut dyn AbstractData| {
            AttributeSpec::new(&mut *data, "/N.q", "double", Variability::Varying, false).unwrap();
            assert!(remove_spec(&mut *data, &p("/N")).unwrap());
            PrimSpec::new(&mut *data, "/N", Specifier::Def, "Xform").unwrap();
            AttributeSpec::new(&mut *data, "/N.q", "double", Variability::Varying, false).unwrap();
        };
        let mut direct = CowData::new(renamable());
        rebuild(&mut direct);
        let mut outer = CowData::new(renamable());
        let mut inner = CowData::new(&mut outer);
        rebuild(&mut inner);
        inner.commit();
        let (direct, nested) = (ChangeList::from_overlay(&direct), ChangeList::from_overlay(&outer));
        assert_eq!(entry_at(&nested, "/N.q").flags, entry_at(&direct, "/N.q").flags);
    }

    /// The writes of an expression erased and created again at its path stay
    /// there when its property is renamed, whether a nested overlay made them
    /// or the expression was created over the one that took them on.
    #[test]
    fn property_rename_inherited() {
        let created = |data: &mut dyn AbstractData, default: bool| {
            data.create_spec(p("/N.x.expression"), SpecType::Expression);
            if default {
                data.set_field(&p("/N.x.expression"), "default", Value::Double(1.0));
            }
            let names = Value::TokenVec(vec![tf::Token::from("expression")].into());
            data.set_field(&p("/N.x"), ChildrenKey::ExpressionChildren.as_str(), names);
        };
        let history = |data: &mut dyn AbstractData| {
            created(&mut *data, true);
            assert!(remove_spec(&mut *data, &p("/N.x.expression")).unwrap());
            created(&mut *data, false);
        };
        let kept = |cow: &mut CowData<Data>| {
            assert!(move_spec(cow, &p("/N.x"), &p("/N.z")).unwrap());
            let cl = ChangeList::from_overlay(cow);
            let fields: Vec<&str> = entry_at(&cl, "/N.x.expression")
                .reported_fields()
                .map(tf::Token::as_str)
                .collect();
            assert!(fields.contains(&"default"), "{fields:?}");
        };

        let mut outer = CowData::new(renamable());
        let mut inner = CowData::new(&mut outer);
        history(&mut inner);
        inner.commit();
        kept(&mut outer);

        let mut cow = CowData::new(renamable());
        history(&mut cow);
        created(&mut cow, false);
        kept(&mut cow);
    }
}
