//! Namespace-aware spec copying, the Rust port of C++ `SdfCopySpec`
//! (`pxr/usd/sdf/copyUtils.h`).
//!
//! The copy follows the children fields the source holds, as their policies
//! name the child specs ([`sdf::ChildrenKey`]): prims, properties, the variant
//! scaffolding, and the relationship target, connection, mapper, mapper
//! argument and expression specs a backend stores. A relationship's or an
//! attribute's list-op fields (`targetPaths`, `connectionPaths`) are values,
//! remapped like any other path-bearing value. An internal (same-layer)
//! reference or payload has its prim path remapped too; an external one
//! carries its prim path in the *referenced* layer's namespace and is left
//! untouched.

use std::borrow::Cow;
use std::collections::HashSet;
use std::vec;

use crate::{sdf, vt};

/// Recursively copy the spec at `src_path` (and its namespace descendants) from
/// `src` into `dst` rooted at `dst_path`, re-rooting every embedded namespace
/// path — relationship `targetPaths`, attribute `connectionPaths`,
/// `inheritPaths`, `specializes`, `layerRelocates`, and the targets the target,
/// connection and mapper children fields list — from `src_path`'s prim to
/// `dst_path`'s, each with its variant selections stripped, as C++
/// `SdfShouldCopyValue` and `SdfShouldCopyChildren` do.
///
/// A replacement: the destination ends as an exact copy of the source subtree,
/// as C++ `SdfCopySpec` leaves it. A destination spec already there keeps its
/// place in its owner's children field and drops the fields and the child
/// specs the source does not hold. Returns `Ok(true)` when a source spec
/// existed (and was copied), `Ok(false)` when `src_path` has no spec —
/// nothing is authored in that case.
///
/// Mirrors the four-argument C++ `SdfCopySpec`. A spec the destination holds
/// at `dst_path` of a kind the source's cannot be authored over (a property of
/// the other kind) is removed and created anew, in its place among its
/// siblings, or unlisted where its owner did not list it. C++ differs here:
/// `_AddNewSpecToLayer` returns on a held spec, which keeps its kind and
/// takes the copied fields. A spec held beneath
/// a property (a target, connection, mapper, mapper argument or expression) is
/// copied into an owner the destination holds. A prim copied to a variant
/// becomes an `over` and keeps the variant's `typeName`; a variant copied to
/// a prim takes the `specifier` and `typeName` of the prim owning it (C++
/// `SdfCopySpec`).
///
/// The copy is atomic: it stages every write over `dst`, each check reading
/// the destination as the writes before it leave it, and writes `dst` only
/// once all have staged. A copy that fails leaves `dst` as it was.
///
/// `src` and `dst` are distinct backends (`&dyn` vs `&mut dyn`), so an in-place
/// copy within a single layer cannot pass it as both; use
/// [`copy_spec_within`] for that.
pub fn copy_spec(
    src: &dyn sdf::AbstractData,
    src_path: &sdf::Path,
    dst: &mut dyn sdf::AbstractData,
    dst_path: &sdf::Path,
) -> Result<bool, sdf::AuthoringError> {
    match src.spec_type(src_path) {
        Some(spec_type) if is_copyable(spec_type) => {}
        _ => return Ok(false),
    }
    let (src_prefix, dst_prefix) = (remap_prefix(src_path), remap_prefix(dst_path));
    copy_rerooted(src, src_path, dst, dst_path, &src_prefix, &dst_prefix)?;
    Ok(true)
}

/// The exact copy of [`copy_spec`], re-rooting the paths under `src_prefix`
/// to sit under `dst_prefix`, [`staged`] over `dst`.
fn copy_rerooted(
    src: &dyn sdf::AbstractData,
    src_path: &sdf::Path,
    dst: &mut dyn sdf::AbstractData,
    dst_path: &sdf::Path,
    src_prefix: &sdf::Path,
    dst_prefix: &sdf::Path,
) -> Result<(), sdf::AuthoringError> {
    staged(dst, dst_path, |dst| {
        CopyOp {
            src,
            dst,
            value_policy: |args: CopyValueArgs<'_>| copy_value_under(args.value, src_prefix, dst_prefix),
            children_policy: |args: CopyChildrenArgs<'_>| copy_children_under(args, src_prefix, dst_prefix),
            exact: true,
        }
        .copy_into(src_path, dst_path)
    })
}

/// Copy the spec subtree at `src_path` to `dst_path` within a single backend,
/// re-rooting every embedded namespace path under `src_path` itself to sit
/// under `dst_path`, which leaves a copied property's targets on its prim's
/// other children where they were. [`copy_spec`] re-roots under the roots'
/// prims instead.
///
/// [`copy_spec`] takes a `&dyn` source and a `&mut dyn` destination and
/// cannot alias one backend, so the source is snapshotted into a scratch
/// [`Data`](crate::sdf::Data) and copied back. The snapshot holds the specs
/// of the `src_path` subtree, and for a variant the `specifier` and
/// `typeName` of the prim owning it, which a copy to a prim takes. C++
/// `SdfCopySpec` snapshots the nearest prim's whole subtree. Like
/// [`copy_spec`], the destination ends as an exact copy (replacement
/// semantics), the copy is atomic, and a missing source authors nothing,
/// returning `Ok(false)`.
///
/// This copies; it does not remove the source.
pub fn copy_spec_within(
    data: &mut dyn sdf::AbstractData,
    src_path: &sdf::Path,
    dst_path: &sdf::Path,
) -> Result<bool, sdf::AuthoringError> {
    match data.spec_type(src_path) {
        Some(spec_type) if is_copyable(spec_type) => {}
        _ => return Ok(false),
    }
    // Snapshot the source subtree verbatim, record by record, then copy the
    // snapshot's `src_path` to `dst_path`; that second copy does the
    // re-rooting. A variant's snapshot holds the `specifier` and `typeName`
    // of the prim owning it too, which a copy to a prim takes.
    let mut scratch = sdf::Data::new();
    for spec in sdf::traverse(data, src_path)? {
        snapshot(data, &spec, &mut scratch, |_| true)?;
    }
    if data.spec_type(src_path) == Some(sdf::SpecType::Variant) {
        let prim = src_path.nearest_prim_path();
        let owner = [sdf::FieldKey::Specifier.as_str(), sdf::FieldKey::TypeName.as_str()];
        snapshot(data, &prim, &mut scratch, |field| owner.contains(&field))?;
    }
    copy_rerooted(&scratch, src_path, data, dst_path, src_path, dst_path)?;
    Ok(true)
}

/// Move the spec subtree at `src` to `dst` within `data`, returning whether
/// a spec was present to move. Each spec's record moves as it is held, its
/// type and every field kept, and only the outer `src` prefix of its path
/// is replaced, as C++ `SdfLayer::_MoveSpec` moves records with
/// `fixTargets = false`: a target, a connection or any other path a field
/// holds is left as authored, for the namespace editor to fix up. A caller
/// inside a layer transaction, which rolls the writes back when the move
/// fails, writes `data`, the transaction's own staging, as the move goes.
///
/// A missing owner of `dst` is created first, as `over` prims, and a
/// reparent then removes the source's ancestors it left as inert `over`s,
/// nearest first, as C++ applies a reparent under `SdfCleanupEnabler`. A
/// rename keeps its place among its siblings, as C++ moves with
/// `SdfNamespaceEdit::Same`, and carries the writes made to `src` to `dst`
/// ([`note_moved`](sdf::AbstractData::note_moved)).
///
/// The move addresses a prim, or an attribute or relationship of a prim,
/// inside a variant selection or not. It refuses any other source, a
/// destination that lies under the source or above it, that names no spec of
/// the source's type, or whose owner holds no list of its kind, and a move
/// that would land a record on one the layer holds or leave one with no path
/// to take: a mapper whose relative target resolves to nothing from the
/// moved prim, or to the same key as another.
pub(crate) fn move_spec(
    data: &mut dyn sdf::AbstractData,
    src: &sdf::Path,
    dst: &sdf::Path,
) -> Result<bool, sdf::AuthoringError> {
    let Some(spec_type) = data.spec_type(src) else {
        return Ok(false);
    };
    let invalid = |path: &sdf::Path, reason| sdf::AuthoringError::InvalidPath {
        path: path.clone(),
        reason,
    };
    // Each end is a path its kind of spec is authored at.
    for end in [src, dst] {
        match spec_type {
            sdf::SpecType::Prim => {
                sdf::spec::require_prim_path(end)?;
                sdf::spec::require_prim_leaf(end)?;
            }
            sdf::SpecType::Attribute | sdf::SpecType::Relationship => {
                sdf::spec::split_property_path(end)?;
            }
            _ => return Err(invalid(src, "only a prim or a prim's property moves")),
        }
    }
    if dst.has_prefix(src) || src.has_prefix(dst) {
        return Err(invalid(dst, "the destination lies under or above the source"));
    }
    let owner = sdf::Slot::of(dst, spec_type)
        .ok_or_else(|| invalid(dst, "the path names no spec of the source's type"))?
        .owner;
    // The records and a held owner are checked before the first write.
    let records = records_under(data, src, dst)?;
    if !data.has_spec(&owner) {
        create_owner(data, &owner)?;
    }
    let slot = sdf::spec::listed_slot(data, dst, spec_type)?;
    relocate(data, src, dst, spec_type, records, &slot)?;
    if let Some(parent) = src.parent()
        && Some(&parent) != dst.parent().as_ref()
    {
        sdf::remove_inert(data, &parent)?;
    }
    Ok(true)
}

/// The writes of [`move_spec`] while its move is under way
/// ([`moving`](sdf::AbstractData::moving)): the transfer of `records`, those
/// at and beneath `src`, to `dst`, which installs the specs it creates, the
/// entry naming `dst` in its owner's children field (`slot`), then the
/// removal of `src`, which uproots them, and the record of the move.
///
/// A rename, which lists `dst` in the field listing `src`, writes `dst`'s
/// entry over the first one naming `src`, as C++
/// `Sdf_ChildrenUtils::MoveChildForBatchNamespaceEdit` puts the new name in
/// the old one's place for `SdfNamespaceEdit::Same`. Any other move appends
/// it, as C++ inserts it there without a search, and removes `src`'s.
fn relocate(
    data: &mut dyn sdf::AbstractData,
    src: &sdf::Path,
    dst: &sdf::Path,
    spec_type: sdf::SpecType,
    records: Vec<Record>,
    slot: &sdf::Slot<'_>,
) -> Result<(), sdf::AuthoringError> {
    // The entry naming `src`, found before the first write.
    let from = sdf::Slot::of(src, spec_type).expect("a moved spec has a slot");
    let at = from.index(data, src)?;
    let (replaced, unlisted) = match at {
        Some(at) if from.owner == slot.owner => (Some(at), None),
        at => (None, at),
    };
    data.install(Some(dst));
    for record in records {
        data.create_spec(record.path.clone(), record.spec_type);
        for (field, value) in record.fields {
            data.set_field(&record.path, &field, value);
        }
    }
    let entry = slot.entry.owned();
    let linked = match replaced {
        Some(at) => data.replace_child(&slot.owner, slot.key.as_str(), at, entry),
        None => data.push_child(&slot.owner, slot.key.as_str(), entry),
    };
    data.install(None);
    linked?;
    data.uproot(Some(src));
    let removed = sdf::spec::remove_subtree(data, src, spec_type, unlisted);
    data.uproot(None);
    removed?;
    data.note_moved(src, dst);
    Ok(())
}

/// A spec's record as [`move_spec`] moves it: the path it takes, its type,
/// and every field it holds, read as held.
struct Record {
    path: sdf::Path,
    spec_type: sdf::SpecType,
    fields: Vec<(String, vt::Value)>,
}

/// The [`Record`] of each spec the children fields reach from `src`, `src`
/// among them, at the path it takes beneath `dst`. A child's path is the one
/// its owner's children entry names beneath the moved owner, so a mapper
/// listed by a relative target is keyed by where that target resolves from
/// `dst`'s prim. Errors when a path is held, or when a held child has no path
/// to take or shares one with another.
fn records_under(
    data: &dyn sdf::AbstractData,
    src: &sdf::Path,
    dst: &sdf::Path,
) -> Result<Vec<Record>, sdf::AuthoringError> {
    let invalid = |path: &sdf::Path, reason| sdf::AuthoringError::InvalidPath {
        path: path.clone(),
        reason,
    };
    let mut records = Vec::new();
    let mut stack = vec![(src.clone(), dst.clone())];
    // The children of one spec, and the paths they take, kept across specs
    // for their room.
    let mut children = Vec::new();
    let mut seen = sdf::PathSet::default();
    while let Some((from, to)) = stack.pop() {
        let Some(spec_type) = data.spec_type(&from) else {
            continue;
        };
        if data.has_spec(&to) {
            return Err(invalid(&to, "the move lands on a spec the layer holds"));
        }
        let fields = held_fields(data, &from, |_| true)?;
        // Whether a list names more than one child, and how many target
        // lists name one, which are the lists two entries of can share one.
        let (mut several, mut target_lists) = (false, 0);
        let mut keys = sdf::children_fields(data, &from);
        while let Some(key) = sdf::ChildrenKey::first(keys) {
            keys &= keys - 1;
            let Some(list) = data.try_field(&from, key.as_str())? else {
                continue;
            };
            let listed = children.len();
            for pair in key.child_paths(&from, &list).zip(key.child_paths(&to, &list)) {
                match pair {
                    (Some(child_from), child_to) if data.has_spec(&child_from) => match child_to {
                        Some(child_to) => children.push((child_from, child_to)),
                        None => return Err(invalid(&child_from, "the moved spec has no path to take")),
                    },
                    _ => {}
                }
            }
            several |= children.len() - listed > 1;
            target_lists += usize::from(key.lists_paths() && children.len() > listed);
        }
        // A child listed twice, in one list or in a relationship's and a
        // connection's, moves once. Two target entries, one relative, can
        // also name one child and send it to two paths, or two children to
        // one, which would part an entry from its record.
        if several || target_lists > 1 {
            children.sort_unstable();
            children.dedup();
            if let Some(pair) = children.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(invalid(&pair[0].0, "the moved spec's entries name two paths"));
            }
            seen.clear();
            if let Some((_, to)) = children.iter().find(|(_, to)| !seen.insert(to.clone())) {
                return Err(invalid(to, "two moved specs take one path"));
            }
        }
        stack.append(&mut children);
        records.push(Record {
            path: to,
            spec_type,
            fields,
        });
    }
    Ok(records)
}

/// Create the spec at `owner`, which a moved spec is listed by and `data`
/// does not hold: a prim or variant, with the prims above it, as `over`s, or
/// a variant set. Any other owner must be held.
fn create_owner(data: &mut dyn sdf::AbstractData, owner: &sdf::Path) -> Result<(), sdf::AuthoringError> {
    let spec_type = match owner.last_element() {
        Some(sdf::PathElement::Variant { selection: "", .. }) => sdf::SpecType::VariantSet,
        Some(sdf::PathElement::Prim(_) | sdf::PathElement::Variant { .. }) => sdf::SpecType::Prim,
        _ => {
            return Err(sdf::AuthoringError::InvalidPath {
                path: owner.clone(),
                reason: "the destination's owner is not held",
            });
        }
    };
    create_dst_spec(data, owner, spec_type)
}

/// Copy the record of the spec at `path` in `data` into `scratch`, its type
/// and each field `keep` keeps, when `data` holds one there.
fn snapshot(
    data: &dyn sdf::AbstractData,
    path: &sdf::Path,
    scratch: &mut sdf::Data,
    keep: impl Fn(&str) -> bool,
) -> Result<(), sdf::DataError> {
    let Some(spec_type) = data.spec_type(path) else {
        return Ok(());
    };
    sdf::AbstractData::create_spec(scratch, path.clone(), spec_type);
    for (field, value) in held_fields(data, path, keep)? {
        sdf::AbstractData::set_field(scratch, path, &field, value);
    }
    Ok(())
}

/// Each field the spec at `path` holds in `data` that `keep` keeps, with its
/// value read as held.
fn held_fields(
    data: &dyn sdf::AbstractData,
    path: &sdf::Path,
    keep: impl Fn(&str) -> bool,
) -> Result<Vec<(String, vt::Value)>, sdf::DataError> {
    let mut fields = Vec::new();
    for field in data.list_fields(path).unwrap_or_default() {
        if keep(&field)
            && let Some(value) = data.try_field(path, &field)?
        {
            fields.push((field, value.into_owned()));
        }
    }
    Ok(fields)
}

/// [`copy_spec`] with caller-supplied policies that can prune fields, prune or
/// rename children, or substitute transformed values. Mirrors the C++ `SdfCopySpec` overload taking `SdfShouldCopyValue` /
/// `SdfShouldCopyChildren` callbacks.
///
/// `should_copy_value` is consulted once per non-children field and returns a
/// [`CopyValue`] (copy as-is, skip, or replace with a transformed value);
/// `should_copy_children` is consulted once per children field the source
/// holds and returns a [`CopyChildren`] (recurse all, skip, or recurse a
/// subset under entries of its choosing). The children fields are never
/// offered to `should_copy_value` — the copy rebuilds them as it creates
/// each child spec. Unlike [`copy_spec`], this overlays the destination: a
/// field or child spec the destination holds and the source does not stays.
///
/// NOTE: The destination spec is (re)constructed through the typed constructors,
/// so a property's construction fields (`variability`, `custom`, an attribute's
/// `typeName`) follow the source: `CopyValue::Skip` declines to copy a source
/// field, it does not preserve a pre-existing destination opinion. Overlaying
/// onto an existing spec therefore resets those fields to the source's; field-
/// level merge onto a live destination is not a mode this offers.
///
/// Like [`copy_spec`], the copy is atomic: each policy runs once, while the
/// copy stages, and `dst` is written only once every write has staged.
pub fn copy_spec_with<V, C>(
    src: &dyn sdf::AbstractData,
    src_path: &sdf::Path,
    dst: &mut dyn sdf::AbstractData,
    dst_path: &sdf::Path,
    should_copy_value: V,
    should_copy_children: C,
) -> Result<(), sdf::AuthoringError>
where
    V: FnMut(CopyValueArgs<'_>) -> CopyValue,
    C: FnMut(CopyChildrenArgs<'_>) -> CopyChildren,
{
    staged(dst, dst_path, |dst| {
        CopyOp {
            src,
            dst,
            value_policy: should_copy_value,
            children_policy: should_copy_children,
            exact: false,
        }
        .copy_into(src_path, dst_path)
    })
}

/// The default value policy, a direct callback (C++ `SdfShouldCopyValue`):
/// copy every field, rewriting any path that falls under `src_root`'s prim to
/// sit under `dst_root`'s instead, each prim with its variant selections
/// stripped. A field with no embedded paths is copied as-is
/// ([`CopyValue::Copy`]) without a clone.
///
/// Exposed so a wrapping policy can defer to it — e.g. drop one field, then call
/// this for the rest.
pub fn should_copy_value(args: CopyValueArgs<'_>, src_root: &sdf::Path, dst_root: &sdf::Path) -> CopyValue {
    if args.value.has_embedded_paths() {
        copy_value_under(args.value, &remap_prefix(src_root), &remap_prefix(dst_root))
    } else {
        CopyValue::Copy
    }
}

/// [`should_copy_value`] with the prefixes it re-roots between given.
fn copy_value_under(value: &vt::Value, src_prefix: &sdf::Path, dst_prefix: &sdf::Path) -> CopyValue {
    if value.has_embedded_paths() {
        CopyValue::Replace(value.remap_paths(|path| path.reroot(src_prefix, dst_prefix)))
    } else {
        CopyValue::Copy
    }
}

/// The default children policy, a direct callback (C++
/// `SdfShouldCopyChildren`): recurse into every child. A child a target,
/// connection or mapper field lists by a path under `src_root`'s prim is
/// copied to the child listing that path under `dst_root`'s instead, each
/// prim with its variant selections stripped; a named child keeps its name,
/// the walk re-rooting its path.
pub fn should_copy_children(args: CopyChildrenArgs<'_>, src_root: &sdf::Path, dst_root: &sdf::Path) -> CopyChildren {
    copy_children_under(args, &remap_prefix(src_root), &remap_prefix(dst_root))
}

/// [`should_copy_children`] with the prefixes it re-roots between given.
fn copy_children_under(args: CopyChildrenArgs<'_>, src_prefix: &sdf::Path, dst_prefix: &sdf::Path) -> CopyChildren {
    if !args.children_field.lists_paths() {
        return CopyChildren::All;
    }
    CopyChildren::Map(
        args.children
            .iter()
            .map(|entry| {
                let copied = match entry {
                    sdf::ChildEntry::Path(target) => sdf::ChildEntry::Path(target.reroot(src_prefix, dst_prefix)),
                    name @ sdf::ChildEntry::Name(_) => name.clone(),
                };
                (entry.clone(), copied)
            })
            .collect(),
    )
}

/// The prefix the default policies remap a copy root's paths under: the
/// root's nearest prim with every variant selection stripped (C++
/// `GetPrimPath().StripAllVariantSelections()`).
fn remap_prefix(root: &sdf::Path) -> sdf::Path {
    root.nearest_prim_path().strip_variant_selections()
}

/// What [`copy_spec_with`] does with one field offered to the value policy.
pub enum CopyValue {
    /// Copy the source value unchanged.
    Copy,
    /// Do not copy this field.
    Skip,
    /// Copy this transformed value (path-remapped, …) in place of the source.
    Replace(vt::Value),
}

/// What [`copy_spec_with`] does with one children field.
pub enum CopyChildren {
    /// Recurse into every child under its own entry.
    All,
    /// Do not recurse into this children field.
    Skip,
    /// Recurse into these `(source entry, destination entry)` children, in
    /// order: a name, or a target path in a field that lists targets.
    Map(Vec<(sdf::ChildEntry, sdf::ChildEntry)>),
}

/// Inputs handed to the value policy for one field, mirroring the arguments C++
/// passes to `SdfShouldCopyValue`. The source value is borrowed for the
/// callback to read or transform on demand.
pub struct CopyValueArgs<'a> {
    /// Spec type of the spec being copied.
    pub spec_type: sdf::SpecType,
    /// Name of the field offered for copying.
    pub field: &'a str,
    /// The authored source value.
    pub value: &'a vt::Value,
    /// Path of the spec in the source.
    pub src_path: &'a sdf::Path,
    /// Path the spec is being copied to in the destination.
    pub dst_path: &'a sdf::Path,
}

/// Inputs handed to the children policy for one children field, mirroring
/// the arguments C++ passes to `SdfShouldCopyChildren`.
pub struct CopyChildrenArgs<'a> {
    /// Which children field is being recursed.
    pub children_field: sdf::ChildrenKey,
    /// The source's entries in it, in order: names, or target paths in a
    /// field that lists targets, a mapper's made absolute.
    pub children: &'a [sdf::ChildEntry],
    /// Path of the parent spec in the source.
    pub src_path: &'a sdf::Path,
    /// Path of the parent spec in the destination.
    pub dst_path: &'a sdf::Path,
}

/// The worker behind [`copy_spec`] and [`copy_spec_with`]. Holds the source
/// and destination plus the two policies, so the walk threads only the
/// `(src_path, dst_path)` pairs and the generic policy types `V` / `C` stay
/// fixed — one monomorphized copy per call, no dynamic dispatch.
struct CopyOp<'a, V, C> {
    src: &'a dyn sdf::AbstractData,
    dst: &'a mut dyn sdf::AbstractData,
    value_policy: V,
    children_policy: C,
    /// Whether the destination ends as an exact copy: each copied spec drops
    /// the fields, and the child specs, the source does not hold (C++
    /// `SdfCopySpec`). Otherwise the copy overlays them.
    exact: bool,
}

/// One step of the depth-first walk [`CopyOp::copy_into`] keeps on a stack.
enum Step {
    /// Copy the spec at the source path to the destination path, then walk
    /// its children.
    Spec(sdf::Path, sdf::Path),
    /// Walk the children of the spec copied from `src` to `dst`: the rest of
    /// `siblings`, the `(source entry, destination entry)` children of one
    /// children field, then those of each field in `keys` in turn.
    Children {
        src: sdf::Path,
        dst: sdf::Path,
        siblings: Option<(sdf::ChildrenKey, vec::IntoIter<(sdf::ChildEntry, sdf::ChildEntry)>)>,
        /// The children fields left to walk ([`sdf::children_fields`]).
        keys: u32,
        /// Whether the destination held the spec before the copy, and so may
        /// list children the source does not.
        held: bool,
    },
}

impl<V, C> CopyOp<'_, V, C>
where
    V: FnMut(CopyValueArgs<'_>) -> CopyValue,
    C: FnMut(CopyChildrenArgs<'_>) -> CopyChildren,
{
    /// Copy the spec at `src_path` (and its namespace descendants) to
    /// `dst_path`, depth first: each spec, then the children of each of its
    /// children fields in turn, every child's subtree before its next sibling.
    /// A work stack holds the walk (C++ `SdfCopySpec` keeps a queue), so a
    /// deep namespace does not exhaust the thread's stack.
    fn copy_into(&mut self, src_path: &sdf::Path, dst_path: &sdf::Path) -> Result<(), sdf::AuthoringError> {
        let mut stack = vec![Step::Spec(src_path.clone(), dst_path.clone())];
        while let Some(step) = stack.pop() {
            match step {
                Step::Spec(src, dst) => {
                    if let Some(held) = self.copy_fields(&src, &dst)? {
                        // An exact copy onto a spec the destination held also
                        // walks the fields only the destination holds, to drop
                        // their children.
                        let mut keys = sdf::children_fields(self.src, &src);
                        if self.exact && held {
                            keys |= sdf::children_fields(self.dst, &dst);
                        }
                        stack.push(Step::Children {
                            src,
                            dst,
                            siblings: None,
                            keys,
                            held,
                        });
                    }
                }
                Step::Children {
                    src,
                    dst,
                    siblings: Some((key, mut siblings)),
                    keys,
                    held,
                } => {
                    let Some((src_entry, dst_entry)) = siblings.next() else {
                        stack.push(Step::Children {
                            src,
                            dst,
                            siblings: None,
                            keys,
                            held,
                        });
                        continue;
                    };
                    // A source entry that names no child, as a stray field's
                    // does, is skipped, as the walk of a removal skips it. A
                    // destination entry the children policy gives must name
                    // one.
                    let child_src = key.child(&src, &src_entry);
                    let child_dst = match child_src {
                        Some(_) => {
                            Some(
                                key.child(&dst, &dst_entry)
                                    .ok_or_else(|| sdf::AuthoringError::InvalidPath {
                                        path: dst.clone(),
                                        reason: "the children policy names no valid child",
                                    })?,
                            )
                        }
                        None => None,
                    };
                    stack.push(Step::Children {
                        src,
                        dst,
                        siblings: Some((key, siblings)),
                        keys,
                        held,
                    });
                    if let (Some(child_src), Some(child_dst)) = (child_src, child_dst) {
                        stack.push(Step::Spec(child_src, child_dst));
                    }
                }
                Step::Children {
                    src,
                    dst,
                    siblings: None,
                    keys,
                    held,
                } => {
                    let Some(key) = sdf::ChildrenKey::first(keys) else {
                        continue;
                    };
                    let siblings = self.children(&src, &dst, key, held)?.into_iter();
                    stack.push(Step::Children {
                        src,
                        dst,
                        siblings: Some((key, siblings)),
                        keys: keys & (keys - 1),
                        held,
                    });
                }
            }
        }
        Ok(())
    }

    /// Copy the spec at `src_path` to `dst_path`, its children aside, and
    /// answer whether the destination held a spec there before, or `None`
    /// when the source holds no copyable spec there.
    fn copy_fields(&mut self, src_path: &sdf::Path, dst_path: &sdf::Path) -> Result<Option<bool>, sdf::AuthoringError> {
        let Some(spec_type) = self.src.spec_type(src_path) else {
            return Ok(None);
        };
        if !is_copyable(spec_type) {
            return Ok(None);
        }
        // An upsert: a destination spec of a kind the source's authors over
        // keeps its state and takes the copied fields over its own; one of
        // another kind is replaced, once the path is known to take the
        // source's kind. Where nothing is held, creating the spec checks the
        // path itself before it writes.
        let mut held = self.dst.spec_type(dst_path);
        if held != Some(spec_type) {
            match held {
                Some(other) if !authors_over(other, spec_type) => {
                    self.replace(dst_path, other, spec_type)?;
                    held = None;
                }
                _ => create_dst_spec(self.dst, dst_path, spec_type)?,
            }
        }

        // A prim copied to a variant, or a variant to a prim, sets its
        // `specifier` and `typeName` apart, as C++ `SdfCopySpec` does.
        let crosses =
            spec_type.is_prim_or_variant() && (spec_type == sdf::SpecType::Variant) != dst_path.is_variant_selection();
        let owner_field = |field: &str| {
            crosses && (field == sdf::FieldKey::Specifier.as_str() || field == sdf::FieldKey::TypeName.as_str())
        };
        let fields = self.src.list_fields(src_path).unwrap_or_default();
        for field in &fields {
            if sdf::is_children_field(field) || owner_field(field) {
                continue;
            }
            let Some(value) = self.src.try_field(src_path, field)? else {
                continue;
            };
            let args = CopyValueArgs {
                spec_type,
                field,
                value: &value,
                src_path,
                dst_path,
            };
            match (self.value_policy)(args) {
                CopyValue::Skip => {}
                CopyValue::Copy => self.dst.set_field(dst_path, field, value.into_owned()),
                CopyValue::Replace(replaced) => self.dst.set_field(dst_path, field, replaced),
            }
        }
        // An exact copy drops the fields a destination spec that was there
        // holds and the source does not.
        if self.exact && held.is_some() {
            for field in self.dst.list_fields(dst_path).unwrap_or_default() {
                if !sdf::is_children_field(&field) && !fields.contains(&field) && !owner_field(&field) {
                    self.dst.erase_field(dst_path, &field);
                }
            }
        }
        if crosses {
            self.cross(spec_type, src_path, dst_path)?;
        }
        Ok(Some(held.is_some()))
    }

    /// Set the `specifier` and `typeName` of a prim copied to the variant at
    /// `dst_path`, or of a variant copied to the prim there (C++
    /// `SdfCopySpec`): the variant becomes an `over`, as a new variant is,
    /// and keeps its `typeName`; the prim takes each field from the prim
    /// owning the source variant through the value policy, and an exact copy
    /// drops one that prim does not hold.
    fn cross(
        &mut self,
        spec_type: sdf::SpecType,
        src_path: &sdf::Path,
        dst_path: &sdf::Path,
    ) -> Result<(), sdf::AuthoringError> {
        let specifier = sdf::FieldKey::Specifier.as_str();
        if spec_type == sdf::SpecType::Prim {
            self.dst
                .set_field(dst_path, specifier, vt::Value::Specifier(sdf::Specifier::Over));
            return Ok(());
        }
        // The prim owning the variant, as C++ `SdfPath::GetPrimPath` finds it.
        let prim = src_path.nearest_prim_path();
        for field in [specifier, sdf::FieldKey::TypeName.as_str()] {
            let Some(value) = self.src.try_field(&prim, field)? else {
                if self.exact {
                    self.dst.erase_field(dst_path, field);
                }
                continue;
            };
            let args = CopyValueArgs {
                spec_type,
                field,
                value: &value,
                src_path: &prim,
                dst_path,
            };
            match (self.value_policy)(args) {
                CopyValue::Skip => {}
                CopyValue::Copy => self.dst.set_field(dst_path, field, value.into_owned()),
                CopyValue::Replace(value) => self.dst.set_field(dst_path, field, value),
            }
        }
        Ok(())
    }

    /// Replace the destination's spec of type `other` at `dst_path` with a
    /// new spec of `spec_type`, which takes its place in their owner's
    /// children field, or stays unlisted where the owner did not list the
    /// spec replaced. The path must name a spec of `spec_type`
    /// ([`names_kind`]), and a spec held beneath a property must have an
    /// owner of the type that holds it ([`sdf::spec::listed_slot`]).
    fn replace(
        &mut self,
        dst_path: &sdf::Path,
        other: sdf::SpecType,
        spec_type: sdf::SpecType,
    ) -> Result<(), sdf::AuthoringError> {
        if !names_kind(dst_path, spec_type) {
            return Err(sdf::AuthoringError::InvalidPath {
                path: dst_path.clone(),
                reason: "the path names no spec of the source's type",
            });
        }
        if uses_listed_spec(dst_path, spec_type) {
            sdf::spec::listed_slot(self.dst, dst_path, spec_type)?;
        }
        if let Some(slot) = sdf::Slot::of(dst_path, spec_type)
            && let Some(list) = self.dst.try_field(&slot.owner, slot.key.as_str())?
            && !slot.key.holds(&list)
        {
            return Err(sdf::AuthoringError::InvalidPath {
                path: dst_path.clone(),
                reason: "the owner's children field holds no list of its children",
            });
        }
        let place = match sdf::Slot::of(dst_path, other) {
            Some(slot) => slot.index(self.dst, dst_path)?,
            None => None,
        };
        sdf::spec::remove_spec(self.dst, dst_path)?;
        match place {
            Some(place) => {
                create_dst_spec(self.dst, dst_path, spec_type)?;
                sdf::place_at(self.dst, dst_path, spec_type, place)?;
            }
            None => self.dst.create_spec(dst_path.clone(), spec_type),
        }
        Ok(())
    }

    /// The `(source entry, destination entry)` children of the `key` field to
    /// copy from `src_path` to `dst_path`, in order, as the children policy
    /// chooses them. An exact copy onto a spec the destination `held` first
    /// removes each child the destination lists there that the copy does not
    /// name.
    fn children(
        &mut self,
        src_path: &sdf::Path,
        dst_path: &sdf::Path,
        key: sdf::ChildrenKey,
        held: bool,
    ) -> Result<Vec<(sdf::ChildEntry, sdf::ChildEntry)>, sdf::AuthoringError> {
        let entries = match self.src.try_field(src_path, key.as_str())? {
            Some(list) => key.entries(src_path, &list).unwrap_or_default(),
            None => Vec::new(),
        };
        let copied = if entries.is_empty() {
            Vec::new()
        } else {
            let args = CopyChildrenArgs {
                children_field: key,
                children: &entries,
                src_path,
                dst_path,
            };
            match (self.children_policy)(args) {
                CopyChildren::Skip => return Ok(Vec::new()),
                CopyChildren::All => entries.into_iter().map(|entry| (entry.clone(), entry)).collect(),
                CopyChildren::Map(mapping) => mapping,
            }
        };
        if self.exact && held {
            self.remove_uncopied(dst_path, key, &copied)?;
        }
        Ok(copied)
    }

    /// Remove each child the destination spec at `dst_path` lists in its
    /// `key` field that `copied` does not copy to, with the specs beneath
    /// it, and write the field once without their entries, or those of
    /// children the destination does not hold, which the copy lists anew as
    /// it creates them. Each child is weighed with its subtree before the
    /// field is written ([`sdf::weigh`]), as C++ `SdfCopySpec` removes it
    /// through `Sdf_ChildrenUtils::RemoveChild`.
    fn remove_uncopied(
        &mut self,
        dst_path: &sdf::Path,
        key: sdf::ChildrenKey,
        copied: &[(sdf::ChildEntry, sdf::ChildEntry)],
    ) -> Result<(), sdf::AuthoringError> {
        let Some(list) = self.dst.try_field(dst_path, key.as_str())? else {
            return Ok(());
        };
        let Some(held) = key.entries(dst_path, &list) else {
            return Ok(());
        };
        let kept: HashSet<&sdf::ChildEntry> = copied.iter().map(|(_, entry)| entry).collect();
        let keep: Vec<bool> = held
            .iter()
            .map(|entry| {
                kept.contains(entry)
                    && key
                        .child(dst_path, entry)
                        .is_some_and(|child| self.dst.has_spec(&child))
            })
            .collect();
        if keep.iter().all(|&keep| keep) {
            return Ok(());
        }
        let mut doomed = Vec::new();
        // A child listed twice is weighed and erased once.
        let mut seen = sdf::PathSet::default();
        for (entry, _) in held.iter().zip(&keep).filter(|(_, keep)| !**keep) {
            let Some(child) = key.child(dst_path, entry).filter(|child| seen.insert(child.clone())) else {
                continue;
            };
            // An entry naming no spec has only its name to drop.
            let Some(ty) = self.dst.spec_type(&child) else {
                continue;
            };
            let subtree = sdf::traverse(self.dst, &child)?;
            let weights = sdf::weigh(self.dst, &child, ty, &subtree)?;
            doomed.push((subtree, weights));
        }
        let mut at = keep.iter();
        let rest = match list.into_owned() {
            vt::Value::TokenVec(mut names) => {
                names.make_mut().retain(|_| at.next().is_some_and(|&keep| keep));
                vt::Value::TokenVec(names)
            }
            vt::Value::PathVec(mut targets) => {
                targets.retain(|_| at.next().is_some_and(|&keep| keep));
                vt::Value::PathVec(targets)
            }
            _ => return Ok(()),
        };
        let empty = matches!(&rest, vt::Value::TokenVec(v) if v.is_empty())
            || matches!(&rest, vt::Value::PathVec(v) if v.is_empty());
        if empty {
            self.dst.erase_field(dst_path, key.as_str());
        } else {
            self.dst.set_field(dst_path, key.as_str(), rest);
        }
        for (subtree, weights) in doomed {
            sdf::erase_weighed(self.dst, &subtree, weights);
        }
        Ok(())
    }
}

/// Run the copy `run` to `dst_path` staged over `dst`, and write `dst` only
/// once it has succeeded. The entry a spec new at `dst_path` takes in its
/// owner's children field, an owner `dst` holds, is appended to `dst`
/// itself, so staging does not copy the owner's list. The append is the
/// first write to `dst`: when it fails, `dst` is as it was. The staged writes
/// then land through [`CowData::commit`](sdf::CowData::commit), which does
/// not fail.
fn staged(
    dst: &mut dyn sdf::AbstractData,
    dst_path: &sdf::Path,
    run: impl FnOnce(&mut dyn sdf::AbstractData) -> Result<(), sdf::AuthoringError>,
) -> Result<(), sdf::AuthoringError> {
    let root = (!dst.has_spec(dst_path)).then_some(dst_path);
    let mut stage = sdf::CowData::new(dst);
    let mut deferred = Deferred {
        stage: &mut stage,
        root,
        entry: None,
    };
    run(&mut deferred)?;
    if let Some((owner, field, entry)) = deferred.entry.take() {
        stage.base_mut().push_child(&owner, &field, entry)?;
    }
    stage.commit();
    Ok(())
}

/// The destination a staged copy writes through ([`staged`]): every call
/// passes to `stage`, but the append of the entry naming `root`, a spec the
/// copy creates, to its owner's children field where the destination holds
/// the owner, which waits in `entry` until the copy has succeeded.
struct Deferred<'a, 'b> {
    stage: &'a mut sdf::CowData<&'b mut dyn sdf::AbstractData>,
    root: Option<&'a sdf::Path>,
    entry: Option<(sdf::Path, String, sdf::ChildEntry)>,
}

impl sdf::AbstractData for Deferred<'_, '_> {
    fn has_spec(&self, path: &sdf::Path) -> bool {
        self.stage.has_spec(path)
    }

    fn has_field(&self, path: &sdf::Path, field: &str) -> bool {
        self.stage.has_field(path, field)
    }

    fn spec_type(&self, path: &sdf::Path) -> Option<sdf::SpecType> {
        self.stage.spec_type(path)
    }

    fn try_field(&self, path: &sdf::Path, field: &str) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
        self.stage.try_field(path, field)
    }

    fn sample_times(&self, path: &sdf::Path) -> Result<Vec<f64>, sdf::DataError> {
        self.stage.sample_times(path)
    }

    fn bracketing_time_samples(&self, path: &sdf::Path, time: f64) -> Result<Option<(f64, f64)>, sdf::DataError> {
        self.stage.bracketing_time_samples(path, time)
    }

    fn query_time_sample(&self, path: &sdf::Path, time: f64) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
        self.stage.query_time_sample(path, time)
    }

    fn time_sample_kind(&self, path: &sdf::Path, time: f64) -> Result<Option<vt::ValueKind>, sdf::DataError> {
        self.stage.time_sample_kind(path, time)
    }

    fn sample_kinds(&self, path: &sdf::Path) -> Result<Vec<vt::ValueKind>, sdf::DataError> {
        self.stage.sample_kinds(path)
    }

    fn bracketing_samples(&self, path: &sdf::Path, time: f64) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
        self.stage.bracketing_samples(path, time)
    }

    fn field_kind(&self, path: &sdf::Path, field: &str) -> Result<Option<vt::ValueKind>, sdf::DataError> {
        self.stage.field_kind(path, field)
    }

    fn list_fields(&self, path: &sdf::Path) -> Option<Vec<String>> {
        self.stage.list_fields(path)
    }

    fn field_mask(&self, path: &sdf::Path, fields: &[&str]) -> u32 {
        self.stage.field_mask(path, fields)
    }

    fn spec_paths(&self) -> Vec<sdf::Path> {
        self.stage.spec_paths()
    }

    fn create_spec(&mut self, path: sdf::Path, ty: sdf::SpecType) {
        self.stage.create_spec(path, ty);
    }

    fn erase_spec_as(&mut self, path: &sdf::Path, removal: sdf::Removal) {
        self.stage.erase_spec_as(path, removal);
    }

    fn holds_only(&self, path: &sdf::Path, fields: &[&str]) -> bool {
        self.stage.holds_only(path, fields)
    }

    fn set_field(&mut self, path: &sdf::Path, field: &str, value: vt::Value) {
        self.stage.set_field(path, field, value);
    }

    fn push_child(&mut self, path: &sdf::Path, field: &str, entry: sdf::ChildEntry) -> Result<(), sdf::DataError> {
        let names_root = self.root.is_some()
            && self.entry.is_none()
            && self.stage.base().has_spec(path)
            && sdf::ChildrenKey::from_name(field)
                .and_then(|key| key.child(path, &entry))
                .is_some_and(|child| Some(&child) == self.root);
        if names_root {
            self.entry = Some((path.clone(), field.to_owned(), entry));
            return Ok(());
        }
        self.stage.push_child(path, field, entry)
    }

    fn remove_child(&mut self, path: &sdf::Path, field: &str, at: usize) -> Result<(), sdf::DataError> {
        self.stage.remove_child(path, field, at)
    }

    fn replace_child(
        &mut self,
        path: &sdf::Path,
        field: &str,
        at: usize,
        entry: sdf::ChildEntry,
    ) -> Result<(), sdf::DataError> {
        self.stage.replace_child(path, field, at, entry)
    }

    fn erase_field(&mut self, path: &sdf::Path, field: &str) {
        self.stage.erase_field(path, field);
    }

    fn install(&mut self, root: Option<&sdf::Path>) {
        self.stage.install(root);
    }

    fn uproot(&mut self, root: Option<&sdf::Path>) {
        self.stage.uproot(root);
    }

    fn note_moved(&mut self, from: &sdf::Path, to: &sdf::Path) {
        self.stage.note_moved(from, to);
    }

    fn keeps_history(&self) -> bool {
        self.stage.keeps_history()
    }

    fn absorb(&mut self, log: Option<sdf::EditLog>) {
        self.stage.absorb(log);
    }
}

impl vt::Value {
    /// Whether this value embeds namespace paths that [`remap_paths`](Self::remap_paths)
    /// rewrites — `PathVec`, `PathListOp` (relationship targets, attribute
    /// connections, `inheritPaths`, `specializes`), `Relocates`,
    /// `ReferenceListOp` / `PayloadListOp` (whose internal entries target this
    /// layer's own namespace), and `PathExpression` / `PathExpressionVec`
    /// (pattern prefixes and expression-reference paths). The single source of
    /// truth a copy value policy checks before remapping, so the set of
    /// path-bearing variants lives only here.
    pub fn has_embedded_paths(&self) -> bool {
        matches!(
            self,
            vt::Value::PathVec(_)
                | vt::Value::PathListOp(_)
                | vt::Value::Relocates(_)
                | vt::Value::ReferenceListOp(_)
                | vt::Value::PayloadListOp(_)
                | vt::Value::PathExpression(_)
                | vt::Value::PathExpressionVec(_)
        )
    }

    /// Returns a copy of this value with every embedded namespace path rewritten
    /// through `remap`. Paths live in `PathVec`, `PathListOp` (relationship
    /// targets, attribute connections, `inheritPaths`, `specializes`),
    /// `Relocates` (source/target pairs), `PathExpression` and
    /// `PathExpressionVec` atoms, and the prim paths of internal
    /// (same-layer) `ReferenceListOp` / `PayloadListOp` entries. An external
    /// reference or payload carries its prim path in the referenced layer's
    /// namespace, and an empty prim path is the defaultPrim selector — both
    /// are left untouched; every other value kind is cloned unchanged.
    ///
    /// The path-rewriting core behind [`copy_spec`],
    /// exposed so callers building a custom copy value policy (flatten, namespace
    /// editing, rename) can remap paths with their own mapping rather than the
    /// default root-to-root prefix swap.
    pub fn remap_paths(&self, remap: impl Fn(&sdf::Path) -> sdf::Path) -> vt::Value {
        self.filter_map_paths(|path| Some(remap(path)))
    }

    /// Returns a copy of this value with every embedded namespace path mapped
    /// through `remap`, dropping any path it maps to `None`. The dropping form
    /// of [`remap_paths`](Self::remap_paths): namespace-edit deletion fixup maps
    /// the targets/connections/internal references that point at a removed object
    /// to `None` so the entries vanish, while moves map to `Some(new_path)`.
    ///
    /// A `PathVec` element or list-op item that maps to `None` is removed, and
    /// a list of a list op that changes keeps the first of equal items
    /// ([`ListOp::modify`](sdf::ListOp::modify)). An external reference or
    /// payload (whose prim path lives in the referenced layer's namespace) is
    /// never offered to `remap`; a
    /// relocate pair is dropped when its source maps to `None`; a
    /// `PathExpression` atom whose path maps to `None` collapses to the empty
    /// expression.
    pub fn filter_map_paths(&self, remap: impl Fn(&sdf::Path) -> Option<sdf::Path>) -> vt::Value {
        let remap = &remap;
        match self {
            vt::Value::PathVec(paths) => vt::Value::PathVec(paths.iter().filter_map(remap).collect()),
            vt::Value::PathListOp(op) => vt::Value::PathListOp(op.modify(|path| {
                let mapped = remap(path)?;
                Some(if mapped == *path {
                    Cow::Borrowed(path)
                } else {
                    Cow::Owned(mapped)
                })
            })),
            vt::Value::Relocates(relocates) => vt::Value::Relocates(
                relocates
                    .iter()
                    // Drop a pair whose source maps away; a target that maps away
                    // keeps its original (a relocate must keep both endpoints).
                    .filter_map(|(s, t)| remap(s).map(|s| (s, remap(t).unwrap_or_else(|| t.clone()))))
                    .collect(),
            ),
            vt::Value::ReferenceListOp(op) => vt::Value::ReferenceListOp(op.modify(|reference| {
                if !reference.asset_path.is_empty() || reference.prim_path.is_empty() {
                    return Some(Cow::Borrowed(reference));
                }
                let prim_path = remap(&reference.prim_path)?;
                Some(if prim_path == reference.prim_path {
                    Cow::Borrowed(reference)
                } else {
                    Cow::Owned(sdf::Reference {
                        prim_path,
                        ..reference.clone()
                    })
                })
            })),
            vt::Value::PayloadListOp(op) => vt::Value::PayloadListOp(op.modify(|payload| {
                if !payload.asset_path.is_empty() || payload.prim_path.is_empty() {
                    return Some(Cow::Borrowed(payload));
                }
                let prim_path = remap(&payload.prim_path)?;
                Some(if prim_path == payload.prim_path {
                    Cow::Borrowed(payload)
                } else {
                    Cow::Owned(sdf::Payload {
                        prim_path,
                        ..payload.clone()
                    })
                })
            })),
            vt::Value::PathExpression(expr) => vt::Value::PathExpression(expr.clone().map_paths(remap)),
            vt::Value::PathExpressionVec(exprs) => {
                vt::Value::PathExpressionVec(exprs.iter().map(|e| e.clone().map_paths(remap)).collect())
            }
            other => other.clone(),
        }
    }
}

/// Ensure a spec of `spec_type` exists at `path` and author `fields` on it.
///
/// An upsert: a spec already present with the matching kind keeps its state
/// and only the given fields are written, so unrelated opinions survive.
/// Otherwise the spec is created, with missing ancestors and variant
/// scaffolding materialized as by [`copy_spec_with`].
///
/// An attribute spec requires a `typeName` (as C++ `SdfAttributeSpec::New`
/// does — the text format cannot express an attribute without one), so
/// creating one is rejected with [`InvalidPath`](sdf::AuthoringError::InvalidPath)
/// unless `fields` authors it; writing onto an existing attribute has its
/// `typeName` already. A relational attribute takes no `typeName` from its
/// creation and is held to the same rule.
///
/// A spec of the kinds listed by target path or held beneath a property (a
/// relationship target, connection, mapper, mapper argument or expression)
/// is created in its owner, which must exist, and listed in the owner's
/// children field.
pub(crate) fn author_spec<'a>(
    dst: &mut dyn sdf::AbstractData,
    path: &sdf::Path,
    spec_type: sdf::SpecType,
    fields: impl IntoIterator<Item = (&'a str, vt::Value)>,
) -> Result<(), sdf::AuthoringError> {
    let exists = dst.spec_type(path) == Some(spec_type);
    if !exists {
        create_dst_spec(dst, path, spec_type)?;
    }
    let mut authored_type_name = false;
    for (field, value) in fields {
        authored_type_name |= field == sdf::FieldKey::TypeName.as_str();
        sdf::author_field(dst, path, field, Some(value));
    }
    if !exists && spec_type == sdf::SpecType::Attribute && !authored_type_name {
        return Err(sdf::AuthoringError::InvalidPath {
            path: path.clone(),
            reason: "an attribute spec cannot be authored without a typeName",
        });
    }
    Ok(())
}

/// Whether a spec of `spec_type` is a copy target: every kind but an unknown
/// one, which C++ `SdfCopySpec` refuses to copy as well.
fn is_copyable(spec_type: sdf::SpecType) -> bool {
    spec_type != sdf::SpecType::Unknown
}

/// Whether [`create_dst_spec`] creates the spec of `spec_type` at `path`
/// through [`create_listed_spec`](sdf::spec::create_listed_spec): a spec no
/// typed constructor makes.
fn uses_listed_spec(path: &sdf::Path, spec_type: sdf::SpecType) -> bool {
    match spec_type {
        sdf::SpecType::Attribute | sdf::SpecType::Relationship => !path.is_prim_property(),
        sdf::SpecType::Connection
        | sdf::SpecType::Expression
        | sdf::SpecType::Mapper
        | sdf::SpecType::MapperArg
        | sdf::SpecType::RelationshipTarget => true,
        sdf::SpecType::Prim
        | sdf::SpecType::Variant
        | sdf::SpecType::VariantSet
        | sdf::SpecType::PseudoRoot
        | sdf::SpecType::Unknown => false,
    }
}

/// Whether `path` can name a spec of `spec_type`: the pseudo-root's path, a
/// prim or variant path for a prim or variant, each of which copies onto the
/// other, or a path whose last element is one a spec of that type has.
fn names_kind(path: &sdf::Path, spec_type: sdf::SpecType) -> bool {
    match spec_type {
        sdf::SpecType::PseudoRoot => path.is_abs_root(),
        sdf::SpecType::Prim | sdf::SpecType::Variant => {
            sdf::Slot::of(path, sdf::SpecType::Prim).is_some() || sdf::Slot::of(path, sdf::SpecType::Variant).is_some()
        }
        _ => sdf::Slot::of(path, spec_type).is_some(),
    }
}

/// Whether creating a `created` spec authors over an `existing` one in place.
/// Prim and variant specs hold the same prim-level fields and author onto
/// each other (the chain builder derives the created kind from the
/// destination path); a spec of any other kind is replaced.
pub(crate) fn authors_over(existing: sdf::SpecType, created: sdf::SpecType) -> bool {
    existing == created || (existing.is_prim_or_variant() && created.is_prim_or_variant())
}

/// Create the destination spec at `dst_path` for a source spec of `spec_type`.
/// A prim property goes through the typed constructor, and a spec no typed
/// constructor makes through
/// [`create_listed_spec`](sdf::spec::create_listed_spec); the pseudo-root
/// already exists.
///
/// Prim and variant specs copy onto each other, as in C++ `SdfCopySpec`: both
/// hold the same prim-level fields, so the chain builder derives the spec kind
/// to create from the shape of `dst_path` itself — a prim spec copied to a
/// variant-selection `dst_path` materializes the variant chain, and vice
/// versa.
///
/// The match is exhaustive over [`sdf::SpecType`] so that adding a spec kind is a
/// compile error here rather than a silent no-op.
fn create_dst_spec(
    dst: &mut dyn sdf::AbstractData,
    dst_path: &sdf::Path,
    spec_type: sdf::SpecType,
) -> Result<(), sdf::AuthoringError> {
    match spec_type {
        sdf::SpecType::Prim | sdf::SpecType::Variant => {
            sdf::spec::ensure_prim_chain(dst, dst_path, sdf::Specifier::Over)?;
        }
        // A property spec is created bare: the copied fields, `typeName`
        // included, land on it afterwards like any other field.
        sdf::SpecType::Attribute | sdf::SpecType::Relationship if dst_path.is_prim_property() => {
            sdf::spec::create_property_spec(dst, dst_path, spec_type, None, sdf::Variability::Varying, false)?;
        }
        sdf::SpecType::VariantSet => sdf::spec::ensure_variant_set(dst, dst_path)?,
        sdf::SpecType::PseudoRoot => {}
        sdf::SpecType::Attribute
        | sdf::SpecType::Relationship
        | sdf::SpecType::Connection
        | sdf::SpecType::Expression
        | sdf::SpecType::Mapper
        | sdf::SpecType::MapperArg
        | sdf::SpecType::RelationshipTarget => sdf::spec::create_listed_spec(dst, dst_path, spec_type)?,
        sdf::SpecType::Unknown => {
            return Err(sdf::AuthoringError::InvalidPath {
                path: dst_path.clone(),
                reason: "a spec of unknown type cannot be created",
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sdf::{AbstractData, Data, FieldKey, PathListOp, SpecType, path};
    use crate::tf;
    use crate::vt::Value;

    /// Author a prim subtree with an attribute and a relationship into a fresh
    /// `Data`, returning it. Shape:
    /// `/A` (Xform) → `/A/Child` (Mesh), `/A.rel` -> [`/A/Child`, `/Outside`],
    /// `/A.attr` connected to `/A/Child.attr`, inherits `[/A/Class]`.
    fn sample() -> Data {
        let mut data = Data::new();
        sdf::PrimSpecMut::new(&mut data, path("/A").unwrap(), sdf::Specifier::Def, "Xform").unwrap();
        sdf::PrimSpecMut::new(&mut data, path("/A/Child").unwrap(), sdf::Specifier::Def, "Mesh").unwrap();
        sdf::RelationshipSpecMut::new(&mut data, path("/A.rel").unwrap(), sdf::Variability::Varying, false).unwrap();
        data.set_field(
            &path("/A.rel").unwrap(),
            FieldKey::TargetPaths.as_str(),
            Value::PathListOp(PathListOp::explicit([
                path("/A/Child").unwrap(),
                path("/Outside").unwrap(),
            ])),
        );
        sdf::AttributeSpecMut::new(
            &mut data,
            path("/A.attr").unwrap(),
            "float",
            sdf::Variability::Varying,
            false,
        )
        .unwrap();
        data.set_field(
            &path("/A.attr").unwrap(),
            FieldKey::ConnectionPaths.as_str(),
            Value::PathListOp(PathListOp::explicit([path("/A/Child.attr").unwrap()])),
        );
        data.set_field(
            &path("/A").unwrap(),
            FieldKey::InheritPaths.as_str(),
            Value::PathListOp(PathListOp::explicit([path("/A/Class").unwrap()])),
        );
        data
    }

    fn targets(data: &dyn AbstractData, prop: &str, field: FieldKey) -> Vec<String> {
        data.try_field(&path(prop).unwrap(), field.as_str())
            .unwrap()
            .unwrap()
            .into_owned()
            .try_as_path_list_op()
            .unwrap()
            .explicit_items()
            .iter()
            .map(|p| p.as_str().to_owned())
            .collect()
    }

    #[test]
    fn copy_subtree_reroots() {
        let src = sample();
        let mut dst = Data::new();
        assert!(copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap());

        assert_eq!(dst.spec_type(&path("/B").unwrap()), Some(SpecType::Prim));
        assert_eq!(dst.spec_type(&path("/B/Child").unwrap()), Some(SpecType::Prim));
        assert_eq!(dst.spec_type(&path("/B.attr").unwrap()), Some(SpecType::Attribute));
        assert_eq!(dst.spec_type(&path("/B.rel").unwrap()), Some(SpecType::Relationship));
        // Child registered on the copied parent.
        let children = dst
            .try_field(&path("/B").unwrap(), sdf::ChildrenKey::PrimChildren.as_str())
            .unwrap()
            .unwrap()
            .into_owned()
            .try_as_token_vec()
            .unwrap();
        assert!(children.iter().any(|t| t == "Child"));
    }

    #[test]
    fn copy_reroots_paths() {
        let src = sample();
        let mut dst = Data::new();
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();

        // In-subtree targets re-root; the out-of-subtree target is untouched.
        assert_eq!(
            targets(&dst, "/B.rel", FieldKey::TargetPaths),
            vec!["/B/Child", "/Outside"]
        );
        assert_eq!(
            targets(&dst, "/B.attr", FieldKey::ConnectionPaths),
            vec!["/B/Child.attr"]
        );
        assert_eq!(targets(&dst, "/B", FieldKey::InheritPaths), vec!["/B/Class"]);
    }

    #[test]
    fn copy_missing_source_is_noop() {
        let src = Data::new();
        let mut dst = Data::new();
        assert!(!copy_spec(&src, &path("/Nope").unwrap(), &mut dst, &path("/B").unwrap()).unwrap());
        assert_eq!(dst.spec_type(&path("/B").unwrap()), None);
    }

    #[test]
    fn copy_replaces_destination() {
        let src = sample();
        let mut dst = Data::new();
        // A stale child at the destination must not survive the replacement copy.
        sdf::PrimSpecMut::new(&mut dst, path("/B").unwrap(), sdf::Specifier::Def, "Scope").unwrap();
        sdf::PrimSpecMut::new(&mut dst, path("/B/Stale").unwrap(), sdf::Specifier::Def, "Mesh").unwrap();

        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();

        assert_eq!(dst.spec_type(&path("/B/Stale").unwrap()), None);
        assert_eq!(dst.spec_type(&path("/B/Child").unwrap()), Some(SpecType::Prim));
        let type_name = dst
            .try_field(&path("/B").unwrap(), FieldKey::TypeName.as_str())
            .unwrap()
            .unwrap()
            .into_owned()
            .try_as_token()
            .unwrap();
        assert_eq!(type_name.as_str(), "Xform");
    }

    #[test]
    fn copy_with_prunes() {
        let src = sample();
        let mut dst = Data::new();
        // Drop the relationship's targets; copy everything else through the
        // default remap. Prune the `Child` prim.
        let value_policy = |args: CopyValueArgs<'_>| {
            if args.field == FieldKey::TargetPaths.as_str() {
                CopyValue::Skip
            } else {
                should_copy_value(args, &path("/A").unwrap(), &path("/B").unwrap())
            }
        };
        let children_policy = |args: CopyChildrenArgs<'_>| {
            CopyChildren::Map(
                args.children
                    .iter()
                    .filter(|n| **n != sdf::ChildEntry::from("Child"))
                    .map(|n| (n.clone(), n.clone()))
                    .collect(),
            )
        };
        copy_spec_with(
            &src,
            &path("/A").unwrap(),
            &mut dst,
            &path("/B").unwrap(),
            value_policy,
            children_policy,
        )
        .unwrap();

        assert_eq!(dst.spec_type(&path("/B/Child").unwrap()), None);
        assert!(
            dst.try_field(&path("/B.rel").unwrap(), FieldKey::TargetPaths.as_str())
                .unwrap()
                .is_none()
        );
    }

    /// Specs are copied depth first, each child's subtree before its next
    /// sibling and the prim children before the properties.
    #[test]
    fn copy_depth_first() {
        let mut src = Data::rooted();
        for prim in ["/A/X/Z", "/A/Y"] {
            sdf::PrimSpecMut::new(&mut src, path(prim).unwrap(), sdf::Specifier::Def, "").unwrap();
        }
        for attr in ["/A.a", "/A/X.b"] {
            sdf::AttributeSpecMut::new(&mut src, path(attr).unwrap(), "float", sdf::Variability::Varying, false)
                .unwrap();
        }
        let mut seen: Vec<String> = Vec::new();
        let mut dst = Data::rooted();
        copy_spec_with(
            &src,
            &path("/A").unwrap(),
            &mut dst,
            &path("/B").unwrap(),
            |args| {
                if seen.last().is_none_or(|last| last != args.src_path.as_str()) {
                    seen.push(args.src_path.as_str().to_owned());
                }
                CopyValue::Copy
            },
            |args| should_copy_children(args, &path("/A").unwrap(), &path("/B").unwrap()),
        )
        .unwrap();
        assert_eq!(seen, ["/A", "/A/X", "/A/X/Z", "/A/X.b", "/A/Y", "/A.a"]);
    }

    /// Copying the full chain fits on a small stack.
    #[test]
    fn copy_deep_chain() {
        crate::tf::par::tests::on_small_stack(|| {
            const DEPTH: usize = 1_000;
            let mut src = Data::rooted();
            let mut leaf = path("/A").unwrap();
            for _ in 1..DEPTH {
                leaf = leaf.append_child("D").unwrap();
            }
            sdf::PrimSpecMut::new(&mut src, leaf.clone(), sdf::Specifier::Def, "").unwrap();
            let mut dst = Data::rooted();
            assert!(copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap());
            assert_eq!(dst.len(), DEPTH + 1);
            let copied = leaf.replace_prefix(&path("/A").unwrap(), &path("/B").unwrap()).unwrap();
            assert_eq!(dst.spec_type(&copied), Some(SpecType::Prim));
        });
    }

    /// A source spec of a kind the destination path cannot name fails the
    /// copy before it writes anything.
    #[test]
    fn copy_wrong_kind() {
        let mut src = Data::new();
        src.create_spec(path("/X").unwrap(), SpecType::Connection);
        let mut dst = Data::new();
        sdf::PrimSpecMut::new(&mut dst, path("/B").unwrap(), sdf::Specifier::Def, "Scope").unwrap();

        assert!(copy_spec(&src, &path("/X").unwrap(), &mut dst, &path("/B").unwrap()).is_err());
        assert_eq!(dst.spec_type(&path("/B").unwrap()), Some(SpecType::Prim));
    }

    #[test]
    fn copy_with_skipped_type_name() {
        // A policy that skips an authored typeName must not leave the attribute
        // constructor's empty-string placeholder behind.
        let src = sample();
        let mut dst = Data::new();
        let value_policy = |args: CopyValueArgs<'_>| {
            if args.field == FieldKey::TypeName.as_str() {
                CopyValue::Skip
            } else {
                CopyValue::Copy
            }
        };
        copy_spec_with(
            &src,
            &path("/A.attr").unwrap(),
            &mut dst,
            &path("/B.attr").unwrap(),
            value_policy,
            |args| should_copy_children(args, &path("/A.attr").unwrap(), &path("/B.attr").unwrap()),
        )
        .unwrap();

        assert_eq!(dst.spec_type(&path("/B.attr").unwrap()), Some(SpecType::Attribute));
        assert!(
            dst.try_field(&path("/B.attr").unwrap(), FieldKey::TypeName.as_str())
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn copy_into_variant() {
        let src = sample();
        let mut dst = Data::new();
        // Land the copy under a variant selection; the scaffolding must appear.
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/V{set=sel}Model").unwrap()).unwrap();

        assert_eq!(dst.spec_type(&path("/V").unwrap()), Some(SpecType::Prim));
        assert_eq!(dst.spec_type(&path("/V{set=}").unwrap()), Some(SpecType::VariantSet));
        assert_eq!(dst.spec_type(&path("/V{set=sel}").unwrap()), Some(SpecType::Variant));
        assert_eq!(dst.spec_type(&path("/V{set=sel}Model").unwrap()), Some(SpecType::Prim));
        assert_eq!(
            dst.spec_type(&path("/V{set=sel}Model/Child").unwrap()),
            Some(SpecType::Prim)
        );
        // A target inside the copied subtree re-roots under the destination
        // prim with its variant selections stripped, as C++ `SdfCopySpec`
        // re-roots it.
        assert_eq!(
            targets(&dst, "/V{set=sel}Model.rel", FieldKey::TargetPaths),
            vec!["/V/Model/Child", "/Outside"]
        );
    }

    /// A stored relationship target spec copies with its fields into the
    /// destination relationship's `targetChildren`, its target re-rooted.
    #[test]
    fn copy_stored_target() {
        let mut src = sample();
        let rel = path("/A.rel").unwrap();
        let target = rel.append_target(&path("/A/Child").unwrap()).unwrap();
        src.create_spec(target.clone(), SpecType::RelationshipTarget);
        src.set_field(&target, FieldKey::Documentation.as_str(), Value::from("kept"));
        let listed = Value::PathVec(vec![path("/A/Child").unwrap()]);
        src.set_field(&rel, sdf::ChildrenKey::RelationshipTargetChildren.as_str(), listed);

        let mut dst = Data::new();
        assert!(copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap());
        let copied = path("/B.rel[/B/Child]").unwrap();
        assert_eq!(dst.spec_type(&copied), Some(SpecType::RelationshipTarget));
        let documentation = dst.field(&copied, FieldKey::Documentation.as_str()).unwrap();
        assert_eq!(documentation.as_ref(), &Value::from("kept"));
        let listed = dst
            .field(
                &path("/B.rel").unwrap(),
                sdf::ChildrenKey::RelationshipTargetChildren.as_str(),
            )
            .unwrap();
        assert_eq!(listed.as_ref(), &Value::PathVec(vec![path("/B/Child").unwrap()]));
    }

    /// A relationship whose targets are only its `targetPaths` list op copies
    /// the list op, re-rooted, and no target spec.
    #[test]
    fn copy_list_op_relationship() {
        let src = sample();
        let mut dst = Data::new();
        copy_spec(&src, &path("/A.rel").unwrap(), &mut dst, &path("/B.rel").unwrap()).unwrap();
        assert_eq!(
            targets(&dst, "/B.rel", FieldKey::TargetPaths),
            vec!["/B/Child", "/Outside"]
        );
        assert!(dst.spec_paths().iter().all(|spec| !spec.as_str().contains('[')));
    }

    /// A copy onto a spec the destination holds leaves it in its place among
    /// its siblings, as C++ `SdfCopySpec` does, and drops the fields the
    /// source does not hold.
    #[test]
    fn copy_keeps_place() {
        let src = sample();
        let mut dst = Data::rooted();
        for prim in ["/B", "/C"] {
            sdf::PrimSpecMut::new(&mut dst, path(prim).unwrap(), sdf::Specifier::Def, "").unwrap();
        }
        let b = path("/B").unwrap();
        dst.set_field(&b, FieldKey::Kind.as_str(), Value::token("group"));
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &b).unwrap();
        let roots = dst
            .field(&sdf::Path::abs_root(), sdf::ChildrenKey::PrimChildren.as_str())
            .unwrap();
        assert_eq!(roots.as_ref(), &Value::token_vec(["B", "C"]));
        assert!(!dst.has_field(&b, FieldKey::Kind.as_str()));
    }

    /// A copy onto a spec that lists a child it does not hold drops that
    /// entry, so the copied child is listed once.
    #[test]
    fn copy_drops_dangling() {
        let mut src = Data::rooted();
        sdf::PrimSpecMut::new(&mut src, path("/S/A").unwrap(), sdf::Specifier::Def, "").unwrap();
        let mut dst = Data::rooted();
        sdf::PrimSpecMut::new(&mut dst, path("/D").unwrap(), sdf::Specifier::Def, "").unwrap();
        dst.set_field(&path("/D").unwrap(), "primChildren", Value::token_vec(["A"]));
        copy_spec(&src, &path("/S").unwrap(), &mut dst, &path("/D").unwrap()).unwrap();
        let children = dst.field(&path("/D").unwrap(), "primChildren").unwrap().into_owned();
        assert_eq!(children, Value::token_vec(["A"]));
        assert_eq!(dst.spec_type(&path("/D/A").unwrap()), Some(SpecType::Prim));
    }

    /// A copy refused at the destination writes nothing there: a
    /// relationship target onto a connection, whose owner is an attribute,
    /// and a mapper onto a path whose target is relative, which its owner's
    /// entry would name made absolute.
    #[test]
    fn copy_refused_intact() {
        let mut src = Data::rooted();
        sdf::RelationshipSpecMut::new(&mut src, path("/A.r").unwrap(), sdf::Variability::Uniform, false).unwrap();
        src.create_spec(path("/A.r[/T]").unwrap(), SpecType::RelationshipTarget);
        sdf::AttributeSpecMut::new(
            &mut src,
            path("/A.x").unwrap(),
            "float",
            sdf::Variability::Varying,
            false,
        )
        .unwrap();
        src.create_spec(path("/A.x.mapper[/A.in]").unwrap(), SpecType::Mapper);
        let mut dst = Data::rooted();
        sdf::AttributeSpecMut::new(
            &mut dst,
            path("/B.attr").unwrap(),
            "float",
            sdf::Variability::Varying,
            false,
        )
        .unwrap();
        let connection = path("/B.attr[/T]").unwrap();
        sdf::spec::create_listed_spec(&mut dst, &connection, SpecType::Connection).unwrap();
        let before = format!("{:?}", Data::from_abstract(&dst).unwrap().spec_paths());
        let listed = dst
            .field(&path("/B.attr").unwrap(), "connectionChildren")
            .unwrap()
            .into_owned();
        assert!(copy_spec(&src, &path("/A.r[/T]").unwrap(), &mut dst, &connection).is_err());
        assert!(
            copy_spec(
                &src,
                &path("/A.x.mapper[/A.in]").unwrap(),
                &mut dst,
                &path("/B.attr.mapper[.in]").unwrap()
            )
            .is_err()
        );
        assert_eq!(format!("{:?}", dst.spec_paths()), before);
        assert_eq!(
            dst.field(&path("/B.attr").unwrap(), "connectionChildren")
                .unwrap()
                .into_owned(),
            listed
        );
    }

    /// A copy that replaces a destination spec of another kind keeps its
    /// place among its siblings.
    #[test]
    fn copy_replace_keeps_place() {
        let mut src = Data::rooted();
        sdf::AttributeSpecMut::new(
            &mut src,
            path("/S.b").unwrap(),
            "float",
            sdf::Variability::Varying,
            false,
        )
        .unwrap();
        let mut dst = Data::rooted();
        for prop in ["/D.a", "/D.b", "/D.c"] {
            sdf::RelationshipSpecMut::new(&mut dst, path(prop).unwrap(), sdf::Variability::Uniform, false).unwrap();
        }
        copy_spec(&src, &path("/S.b").unwrap(), &mut dst, &path("/D.b").unwrap()).unwrap();
        assert_eq!(dst.spec_type(&path("/D.b").unwrap()), Some(SpecType::Attribute));
        let props = dst
            .field(&path("/D").unwrap(), "propertyChildren")
            .unwrap()
            .into_owned();
        assert_eq!(props, Value::token_vec(["a", "b", "c"]));
    }

    /// A children policy that maps a child to an entry naming no valid path
    /// fails the copy.
    #[test]
    fn copy_bad_policy_entry() {
        let src = sample();
        let result = copy_spec_with(
            &src,
            &path("/A").unwrap(),
            &mut Data::new(),
            &path("/B").unwrap(),
            |_| CopyValue::Copy,
            |args| {
                CopyChildren::Map(
                    args.children
                        .iter()
                        .map(|entry| (entry.clone(), sdf::ChildEntry::from("1bad")))
                        .collect(),
                )
            },
        );
        assert!(result.is_err());
    }

    /// A target spec keyed by a path that holds a target of its own re-roots
    /// that inner target too, as C++ `SdfPath::ReplacePrefix` does with
    /// `fixTargetPaths`.
    #[test]
    fn copy_reroots_inner_target() {
        let mut src = sample();
        let rel = path("/A.rel").unwrap();
        let key = path("/A.other[/A/Child]").unwrap();
        src.create_spec(rel.append_target(&key).unwrap(), SpecType::RelationshipTarget);
        src.set_field(&rel, "targetChildren", Value::PathVec(vec![key]));
        let mut dst = Data::new();
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();
        let copied = path("/B.rel[/B.other[/B/Child]]").unwrap();
        assert_eq!(dst.spec_type(&copied), Some(SpecType::RelationshipTarget));
    }

    /// Moving a property within one backend leaves its targets on the prim's
    /// other children where they are, as C++ `SdfLayer::_MoveSpec` does.
    #[test]
    fn within_property_targets() {
        let mut data = Data::rooted();
        sdf::RelationshipSpecMut::new(&mut data, path("/A/O.r").unwrap(), sdf::Variability::Uniform, false).unwrap();
        let targets_field = FieldKey::TargetPaths.as_str();
        let listed = Value::PathListOp(PathListOp::explicit([path("/A/O/X").unwrap()]));
        data.set_field(&path("/A/O.r").unwrap(), targets_field, listed);
        copy_spec_within(&mut data, &path("/A/O.r").unwrap(), &path("/A.r").unwrap()).unwrap();
        assert_eq!(targets(&data, "/A.r", FieldKey::TargetPaths), vec!["/A/O/X"]);
    }

    /// A copy onto a spec that lists the copied children in another order
    /// keeps the destination's order, as C++ `SdfCopySpec` does (probed
    /// against OpenUSD 26.08).
    #[test]
    fn copy_keeps_dst_order() {
        let mut src = Data::rooted();
        for prim in ["/S/A", "/S/B"] {
            sdf::PrimSpecMut::new(&mut src, path(prim).unwrap(), sdf::Specifier::Def, "").unwrap();
        }
        let mut dst = Data::rooted();
        for prim in ["/D/B", "/D/A"] {
            sdf::PrimSpecMut::new(&mut dst, path(prim).unwrap(), sdf::Specifier::Def, "").unwrap();
        }
        copy_spec(&src, &path("/S").unwrap(), &mut dst, &path("/D").unwrap()).unwrap();
        let children = dst
            .field(&path("/D").unwrap(), sdf::ChildrenKey::PrimChildren.as_str())
            .unwrap();
        assert_eq!(children.as_ref(), &Value::token_vec(["B", "A"]));
    }

    /// Copying a prim with no properties onto one with several removes them
    /// all, with what they hold, and erases the emptied list.
    #[test]
    fn copy_drops_stale_children() {
        let mut src = Data::rooted();
        sdf::PrimSpecMut::new(&mut src, path("/S").unwrap(), sdf::Specifier::Def, "").unwrap();
        let mut dst = Data::rooted();
        for attr in ["/D.a", "/D.b", "/D.c"] {
            sdf::AttributeSpecMut::new(&mut dst, path(attr).unwrap(), "float", sdf::Variability::Varying, false)
                .unwrap();
        }
        let connection = path("/D.a[/X]").unwrap();
        dst.create_spec(connection.clone(), SpecType::Connection);
        let listed = Value::PathVec(vec![path("/X").unwrap()]);
        dst.set_field(
            &path("/D.a").unwrap(),
            sdf::ChildrenKey::ConnectionChildren.as_str(),
            listed,
        );
        copy_spec(&src, &path("/S").unwrap(), &mut dst, &path("/D").unwrap()).unwrap();
        let held: Vec<String> = dst.spec_paths().iter().map(ToString::to_string).collect();
        assert_eq!(held, ["/", "/D"]);
        assert!(!dst.has_field(&path("/D").unwrap(), sdf::ChildrenKey::PropertyChildren.as_str()));
    }

    /// A children field naming no child, a stray `variantChildren` on a prim,
    /// is skipped by a copy, as by a removal.
    #[test]
    fn copy_skips_stray_children() {
        let mut src = sample();
        let names = Value::token_vec(["x"]);
        src.set_field(&path("/A").unwrap(), sdf::ChildrenKey::VariantChildren.as_str(), names);
        let mut data = src.clone();
        assert!(copy_spec(&src, &path("/A").unwrap(), &mut Data::new(), &path("/B").unwrap()).unwrap());
        assert!(copy_spec_within(&mut data, &path("/A").unwrap(), &path("/B").unwrap()).unwrap());
    }

    /// A target spec copies within one backend into another target of the
    /// same relationship.
    #[test]
    fn within_target() {
        let mut data = sample();
        let rel = path("/A.rel").unwrap();
        let from = rel.append_target(&path("/T").unwrap()).unwrap();
        data.create_spec(from.clone(), SpecType::RelationshipTarget);
        data.set_field(&from, FieldKey::Documentation.as_str(), Value::from("kept"));
        let listed = Value::PathVec(vec![path("/T").unwrap()]);
        data.set_field(&rel, sdf::ChildrenKey::RelationshipTargetChildren.as_str(), listed);
        let to = rel.append_target(&path("/U").unwrap()).unwrap();
        assert!(copy_spec_within(&mut data, &from, &to).unwrap());
        assert_eq!(data.spec_type(&to), Some(SpecType::RelationshipTarget));
        assert!(data.has_field(&to, FieldKey::Documentation.as_str()));
        let listed = data
            .field(&rel, sdf::ChildrenKey::RelationshipTargetChildren.as_str())
            .unwrap();
        assert_eq!(
            listed.as_ref(),
            &Value::PathVec(vec![path("/T").unwrap(), path("/U").unwrap()])
        );
    }

    #[test]
    fn copy_remaps_internal_reference() {
        let mut src = Data::new();
        sdf::PrimSpecMut::new(&mut src, path("/A").unwrap(), sdf::Specifier::Def, "").unwrap();
        src.set_field(
            &path("/A").unwrap(),
            FieldKey::References.as_str(),
            Value::ReferenceListOp(sdf::ReferenceListOp::prepended([
                sdf::Reference {
                    prim_path: path("/A/Inner").unwrap(),
                    ..Default::default()
                },
                sdf::Reference {
                    asset_path: "other.usda".into(),
                    prim_path: path("/A/Ext").unwrap(),
                    ..Default::default()
                },
                sdf::Reference::default(),
            ])),
        );

        let mut dst = Data::new();
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();

        // The internal (same-layer) reference re-roots; the external one keeps
        // its prim path in the referenced layer's namespace, and the empty
        // defaultPrim selector stays empty.
        let references = dst
            .try_field(&path("/B").unwrap(), FieldKey::References.as_str())
            .unwrap()
            .unwrap()
            .into_owned()
            .try_as_reference_list_op()
            .unwrap();
        assert_eq!(references.prepended_items()[0].prim_path.as_str(), "/B/Inner");
        assert_eq!(references.prepended_items()[1].prim_path.as_str(), "/A/Ext");
        assert!(references.prepended_items()[2].prim_path.is_empty());
    }

    #[test]
    fn copy_prim_onto_variant() {
        // A prim spec copies onto a variant-selection destination: the variant
        // chain materializes and the prim's fields land on the variant spec,
        // which is an `over` with no `typeName`, as C++ `SdfCopySpec` leaves it.
        let src = sample();
        let mut dst = Data::new();
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/V{set=sel}").unwrap()).unwrap();

        assert_eq!(dst.spec_type(&path("/V{set=}").unwrap()), Some(SpecType::VariantSet));
        assert_eq!(dst.spec_type(&path("/V{set=sel}").unwrap()), Some(SpecType::Variant));
        assert_eq!(dst.spec_type(&path("/V{set=sel}Child").unwrap()), Some(SpecType::Prim));
        let variant = path("/V{set=sel}").unwrap();
        let field = |field: FieldKey| dst.try_field(&variant, field.as_str()).unwrap().map(|v| v.into_owned());
        assert_eq!(field(FieldKey::TypeName), None);
        assert_eq!(
            field(FieldKey::Specifier),
            Some(vt::Value::Specifier(sdf::Specifier::Over))
        );
    }

    #[test]
    fn within_moves_subtree() {
        let mut data = sample();
        assert!(copy_spec_within(&mut data, &path("/A").unwrap(), &path("/B").unwrap()).unwrap());

        assert_eq!(data.spec_type(&path("/B").unwrap()), Some(SpecType::Prim));
        assert_eq!(data.spec_type(&path("/B/Child").unwrap()), Some(SpecType::Prim));
        assert_eq!(data.spec_type(&path("/B.attr").unwrap()), Some(SpecType::Attribute));
        // A copy, not a move: the source survives until the caller removes it.
        assert_eq!(data.spec_type(&path("/A").unwrap()), Some(SpecType::Prim));
    }

    #[test]
    fn within_reroots_paths() {
        let mut data = sample();
        copy_spec_within(&mut data, &path("/A").unwrap(), &path("/B").unwrap()).unwrap();

        // In-subtree targets re-root; the out-of-subtree target is untouched.
        assert_eq!(
            targets(&data, "/B.rel", FieldKey::TargetPaths),
            vec!["/B/Child", "/Outside"]
        );
        assert_eq!(
            targets(&data, "/B.attr", FieldKey::ConnectionPaths),
            vec!["/B/Child.attr"]
        );
        assert_eq!(targets(&data, "/B", FieldKey::InheritPaths), vec!["/B/Class"]);
    }

    #[test]
    fn within_missing_source_noop() {
        let mut data = Data::new();
        assert!(!copy_spec_within(&mut data, &path("/Nope").unwrap(), &path("/B").unwrap()).unwrap());
        assert_eq!(data.spec_type(&path("/B").unwrap()), None);
    }

    #[test]
    fn copy_source_variant() {
        // A source prim carrying a variant set copies its variant contents.
        let mut src = Data::new();
        sdf::PrimSpecMut::new(&mut src, path("/A").unwrap(), sdf::Specifier::Def, "Xform").unwrap();
        sdf::PrimSpecMut::over(&mut src, path("/A{look=red}Inside").unwrap()).unwrap();

        let mut dst = Data::new();
        copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();

        assert_eq!(dst.spec_type(&path("/B{look=}").unwrap()), Some(SpecType::VariantSet));
        assert_eq!(dst.spec_type(&path("/B{look=red}").unwrap()), Some(SpecType::Variant));
        assert_eq!(
            dst.spec_type(&path("/B{look=red}Inside").unwrap()),
            Some(SpecType::Prim)
        );
    }

    /// A spec's path, its type, and each field it holds with its value.
    type Dumped = (String, Option<SpecType>, Vec<(String, vt::Value)>);

    /// Every spec of `data` with its type and fields, in path order.
    fn dump(data: &dyn AbstractData) -> Vec<Dumped> {
        let mut specs: Vec<_> = data
            .spec_paths()
            .into_iter()
            .map(|spec| {
                let mut fields: Vec<_> = data
                    .list_fields(&spec)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|field| {
                        let value = data.field(&spec, &field).unwrap().into_owned();
                        (field, value)
                    })
                    .collect();
                fields.sort_by(|a, b| a.0.cmp(&b.0));
                (spec.to_string(), data.spec_type(&spec), fields)
            })
            .collect();
        specs.sort_by(|a, b| a.0.cmp(&b.0));
        specs
    }

    /// An attribute copied over a relationship whose owner's
    /// `propertyChildren` holds no list of names is refused, and the
    /// destination is left as it was.
    #[test]
    fn copy_over_bad_owner() {
        let mut src = Data::rooted();
        sdf::AttributeSpecMut::new(
            &mut src,
            path("/A.x").unwrap(),
            "float",
            sdf::Variability::Varying,
            false,
        )
        .unwrap();
        let mut dst = Data::rooted();
        sdf::RelationshipSpecMut::new(&mut dst, path("/B.x").unwrap(), sdf::Variability::Uniform, false).unwrap();
        dst.set_field(
            &path("/B").unwrap(),
            "propertyChildren",
            vt::Value::PathVec(vec![path("/T").unwrap()]),
        );
        let before = dump(&dst);
        assert!(copy_spec(&src, &path("/A.x").unwrap(), &mut dst, &path("/B.x").unwrap()).is_err());
        assert_eq!(dump(&dst), before);
    }

    /// A copy refused partway leaves the destination as it was, the specs
    /// it copied before the refusal included.
    #[test]
    fn copy_refused_late() {
        let src = sample();
        let mut dst = Data::rooted();
        sdf::PrimSpecMut::new(&mut dst, path("/B").unwrap(), sdf::Specifier::Def, "Scope").unwrap();
        let before = dump(&dst);
        let mut copied = 0;
        let result = copy_spec_with(
            &src,
            &path("/A").unwrap(),
            &mut dst,
            &path("/B").unwrap(),
            |_| CopyValue::Copy,
            |args| {
                copied += 1;
                if copied == 1 {
                    return CopyChildren::All;
                }
                CopyChildren::Map(
                    args.children
                        .iter()
                        .map(|entry| (entry.clone(), sdf::ChildEntry::from("1bad")))
                        .collect(),
                )
            },
        );
        assert!(result.is_err());
        assert!(copied > 1);
        assert_eq!(dump(&dst), before);

        // A refused copy to a new spec leaves its owner's list without it.
        let refused = copy_spec_with(
            &src,
            &path("/A").unwrap(),
            &mut dst,
            &path("/N").unwrap(),
            |_| CopyValue::Copy,
            |args| {
                let bad = |entry: &sdf::ChildEntry| (entry.clone(), sdf::ChildEntry::from("1bad"));
                CopyChildren::Map(args.children.iter().map(bad).collect())
            },
        );
        assert!(refused.is_err());
        assert_eq!(dump(&dst), before);
    }

    /// A child the destination holds and its owner does not list stays
    /// unlisted after a copy onto it, as C++ `SdfCopySpec` leaves it.
    #[test]
    fn copy_held_unlisted() {
        let mut src = Data::rooted();
        sdf::PrimSpecMut::new(&mut src, path("/P/C").unwrap(), sdf::Specifier::Def, "").unwrap();
        let mut dst = Data::rooted();
        sdf::PrimSpecMut::new(&mut dst, path("/P").unwrap(), sdf::Specifier::Def, "").unwrap();
        dst.create_spec(path("/P/C").unwrap(), SpecType::Prim);
        copy_spec(&src, &path("/P").unwrap(), &mut dst, &path("/P").unwrap()).unwrap();
        assert_eq!(dst.spec_type(&path("/P/C").unwrap()), Some(SpecType::Prim));
        assert!(dst.try_field(&path("/P").unwrap(), "primChildren").unwrap().is_none());
    }

    /// A variant copied to a prim takes the `specifier` and `typeName` of the
    /// prim owning it, and drops the destination's where that prim holds
    /// none.
    #[test]
    fn copy_variant_to_prim() {
        let mut src = Data::rooted();
        sdf::PrimSpecMut::new(&mut src, path("/A").unwrap(), sdf::Specifier::Class, "Xform").unwrap();
        sdf::PrimSpecMut::over(&mut src, path("/A{v=s}Inside").unwrap()).unwrap();
        let mut dst = Data::rooted();
        sdf::PrimSpecMut::new(&mut dst, path("/B").unwrap(), sdf::Specifier::Def, "Scope").unwrap();
        copy_spec(&src, &path("/A{v=s}").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();
        let field = |field: FieldKey| {
            dst.try_field(&path("/B").unwrap(), field.as_str())
                .unwrap()
                .map(|v| v.into_owned())
        };
        assert_eq!(
            field(FieldKey::Specifier),
            Some(vt::Value::Specifier(sdf::Specifier::Class))
        );
        assert_eq!(field(FieldKey::TypeName), Some(vt::Value::token("Xform")));
        assert_eq!(dst.spec_type(&path("/B/Inside").unwrap()), Some(SpecType::Prim));

        sdf::PrimSpecMut::over(&mut src, path("/O{v=s}").unwrap()).unwrap();
        copy_spec(&src, &path("/O{v=s}").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();
        let field = |field: FieldKey| {
            dst.try_field(&path("/B").unwrap(), field.as_str())
                .unwrap()
                .map(|v| v.into_owned())
        };
        assert_eq!(
            field(FieldKey::Specifier),
            Some(vt::Value::Specifier(sdf::Specifier::Over))
        );
        assert_eq!(field(FieldKey::TypeName), None);
    }

    /// Within one layer, a variant copied to a prim takes the `specifier`
    /// and `typeName` of the prim owning it.
    #[test]
    fn within_variant_to_prim() {
        let mut data = Data::rooted();
        sdf::PrimSpecMut::new(&mut data, path("/A").unwrap(), sdf::Specifier::Def, "Xform").unwrap();
        sdf::PrimSpecMut::over(&mut data, path("/A{v=s}Inside").unwrap()).unwrap();
        assert!(copy_spec_within(&mut data, &path("/A{v=s}").unwrap(), &path("/B").unwrap()).unwrap());
        let type_name = data
            .try_field(&path("/B").unwrap(), FieldKey::TypeName.as_str())
            .unwrap();
        assert_eq!(type_name.map(|v| v.into_owned()), Some(vt::Value::token("Xform")));
        assert_eq!(data.spec_type(&path("/B/Inside").unwrap()), Some(SpecType::Prim));
    }

    /// A held spec its owner does not list, replaced by a spec of another
    /// kind, leaves the new spec unlisted with the source's fields.
    #[test]
    fn copy_replace_unlisted() {
        let mut src = Data::rooted();
        sdf::AttributeSpecMut::new(
            &mut src,
            path("/A.x").unwrap(),
            "float",
            sdf::Variability::Varying,
            false,
        )
        .unwrap();
        let mut dst = Data::rooted();
        sdf::PrimSpecMut::new(&mut dst, path("/B").unwrap(), sdf::Specifier::Def, "").unwrap();
        dst.create_spec(path("/B.x").unwrap(), SpecType::Relationship);
        copy_spec(&src, &path("/A.x").unwrap(), &mut dst, &path("/B.x").unwrap()).unwrap();
        assert_eq!(dst.spec_type(&path("/B.x").unwrap()), Some(SpecType::Attribute));
        let type_name = dst
            .try_field(&path("/B.x").unwrap(), FieldKey::TypeName.as_str())
            .unwrap();
        assert_eq!(type_name.map(|v| v.into_owned()), Some(vt::Value::token("float")));
        assert!(
            dst.try_field(&path("/B").unwrap(), "propertyChildren")
                .unwrap()
                .is_none()
        );
    }

    /// A [`Data`] whose appends to a children field fail, as a lazy
    /// backend's would on a list that fails to decode.
    struct RefusesAppend(Data);

    impl AbstractData for RefusesAppend {
        fn has_spec(&self, p: &sdf::Path) -> bool {
            self.0.has_spec(p)
        }
        fn has_field(&self, p: &sdf::Path, field: &str) -> bool {
            self.0.has_field(p, field)
        }
        fn spec_type(&self, p: &sdf::Path) -> Option<SpecType> {
            self.0.spec_type(p)
        }
        fn try_field(&self, p: &sdf::Path, field: &str) -> Result<Option<Cow<'_, Value>>, sdf::DataError> {
            self.0.try_field(p, field)
        }
        fn list_fields(&self, p: &sdf::Path) -> Option<Vec<String>> {
            self.0.list_fields(p)
        }
        fn spec_paths(&self) -> Vec<sdf::Path> {
            self.0.spec_paths()
        }
        fn create_spec(&mut self, p: sdf::Path, ty: SpecType) {
            self.0.create_spec(p, ty);
        }
        fn erase_spec_as(&mut self, p: &sdf::Path, removal: sdf::Removal) {
            self.0.erase_spec_as(p, removal);
        }
        fn set_field(&mut self, p: &sdf::Path, field: &str, value: Value) {
            self.0.set_field(p, field, value);
        }
        fn push_child(&mut self, p: &sdf::Path, field: &str, _: sdf::ChildEntry) -> Result<(), sdf::DataError> {
            Err(sdf::DataError::Decode {
                path: p.clone(),
                field: field.to_owned(),
                source: "corrupt".into(),
            })
        }
        fn erase_field(&mut self, p: &sdf::Path, field: &str) {
            self.0.erase_field(p, field);
        }
    }

    /// A copy whose append to the destination owner's list fails leaves the
    /// destination as it was.
    #[test]
    fn copy_append_fails() {
        let src = sample();
        let mut dst = Data::rooted();
        sdf::PrimSpecMut::new(&mut dst, path("/W").unwrap(), sdf::Specifier::Def, "").unwrap();
        let mut dst = RefusesAppend(dst);
        let before = dump(&dst);
        assert!(copy_spec(&src, &path("/A").unwrap(), &mut dst, &path("/W/B").unwrap()).is_err());
        assert_eq!(dump(&dst), before);
    }

    /// Within one layer, a held target its relationship does not list, and
    /// one whose relationship is absent, copy like any other spec.
    #[test]
    fn within_unlisted_target() {
        let mut data = Data::rooted();
        sdf::RelationshipSpecMut::new(&mut data, path("/A.r").unwrap(), sdf::Variability::Uniform, false).unwrap();
        data.create_spec(path("/A.r[/T]").unwrap(), SpecType::RelationshipTarget);
        data.create_spec(path("/Gone.r[/T]").unwrap(), SpecType::RelationshipTarget);
        for src in ["/A.r[/T]", "/Gone.r[/T]"] {
            let dst = path("/A.r[/U]").unwrap();
            data.erase_spec(&dst);
            assert!(copy_spec_within(&mut data, &path(src).unwrap(), &dst).unwrap(), "{src}");
            assert_eq!(data.spec_type(&dst), Some(SpecType::RelationshipTarget), "{src}");
        }
    }

    /// A variant nested in a variant copied to a prim takes the `specifier`
    /// and `typeName` of the prim owning both, as C++ `SdfPath::GetPrimPath`
    /// finds it.
    #[test]
    fn copy_nested_variant() {
        let mut src = Data::rooted();
        sdf::PrimSpecMut::new(&mut src, path("/A").unwrap(), sdf::Specifier::Def, "Xform").unwrap();
        sdf::PrimSpecMut::over(&mut src, path("/A{v=s}{w=t}Inside").unwrap()).unwrap();
        let mut dst = Data::rooted();
        copy_spec(&src, &path("/A{v=s}{w=t}").unwrap(), &mut dst, &path("/B").unwrap()).unwrap();
        let type_name = dst
            .try_field(&path("/B").unwrap(), FieldKey::TypeName.as_str())
            .unwrap();
        assert_eq!(type_name.map(|v| v.into_owned()), Some(vt::Value::token("Xform")));
        assert!(copy_spec_within(&mut src, &path("/A{v=s}{w=t}").unwrap(), &path("/C").unwrap()).unwrap());
        let type_name = src
            .try_field(&path("/C").unwrap(), FieldKey::TypeName.as_str())
            .unwrap();
        assert_eq!(type_name.map(|v| v.into_owned()), Some(vt::Value::token("Xform")));
    }

    /// A move keeps each record as held: the paths its fields hold, and the
    /// target a target spec is keyed and listed by, stay as authored, as C++
    /// `SdfLayer::_MoveSpec` moves them, and the target spec keeps its fields.
    #[test]
    fn move_keeps_records() {
        let mut data = sample();
        let rel = path("/A.rel").unwrap();
        let target = path("/A/Child").unwrap();
        let held = rel.append_target(&target).unwrap();
        data.create_spec(held.clone(), SpecType::RelationshipTarget);
        data.set_field(&held, FieldKey::Documentation.as_str(), Value::from("kept"));
        let listed = Value::PathVec(vec![target.clone()]);
        data.set_field(
            &rel,
            sdf::ChildrenKey::RelationshipTargetChildren.as_str(),
            listed.clone(),
        );
        let before = data.field(&rel, FieldKey::TargetPaths.as_str()).unwrap().into_owned();
        assert!(move_spec(&mut data, &path("/A").unwrap(), &path("/B").unwrap()).unwrap());
        assert!(!data.has_spec(&path("/A").unwrap()));
        let moved = path("/B.rel").unwrap();
        assert_eq!(
            data.field(&moved, FieldKey::TargetPaths.as_str()).unwrap().as_ref(),
            &before
        );
        let children = data.field(&moved, sdf::ChildrenKey::RelationshipTargetChildren.as_str());
        assert_eq!(children.unwrap().as_ref(), &listed);
        let key = moved.append_target(&target).unwrap();
        assert_eq!(data.spec_type(&key), Some(SpecType::RelationshipTarget));
        assert!(data.has_field(&key, FieldKey::Documentation.as_str()));
        assert_eq!(data.spec_type(&path("/B/Child").unwrap()), Some(SpecType::Prim));
    }

    /// A mapper listed by a relative target moves to the key that target
    /// resolves to from the moved prim, its arguments with it.
    #[test]
    fn move_relative_mapper() {
        let mut data = Data::rooted();
        sdf::PrimSpecMut::new(&mut data, path("/A").unwrap(), sdf::Specifier::Def, "").unwrap();
        let attr = path("/A.a").unwrap();
        sdf::AttributeSpecMut::new(&mut data, attr.clone(), "double", sdf::Variability::Varying, false).unwrap();
        let relative = path("C.k").unwrap();
        let mapper = attr.append_mapper(&path("/A/C.k").unwrap()).unwrap();
        data.create_spec(mapper.clone(), SpecType::Mapper);
        let arg = mapper.append_mapper_arg("scale").unwrap();
        data.create_spec(arg.clone(), SpecType::MapperArg);
        data.set_field(&arg, FieldKey::Documentation.as_str(), Value::from("kept"));
        data.set_field(
            &mapper,
            sdf::ChildrenKey::MapperArgChildren.as_str(),
            Value::TokenVec(vec![tf::Token::from("scale")].into()),
        );
        data.set_field(
            &attr,
            sdf::ChildrenKey::MapperChildren.as_str(),
            Value::PathVec(vec![relative.clone()]),
        );
        assert!(move_spec(&mut data, &path("/A").unwrap(), &path("/B").unwrap()).unwrap());
        let moved = path("/B.a").unwrap();
        let listed = data.field(&moved, sdf::ChildrenKey::MapperChildren.as_str()).unwrap();
        assert_eq!(listed.as_ref(), &Value::PathVec(vec![relative]));
        let key = moved.append_mapper(&path("/B/C.k").unwrap()).unwrap();
        assert_eq!(data.spec_type(&key), Some(SpecType::Mapper));
        let arg = key.append_mapper_arg("scale").unwrap();
        assert!(data.has_field(&arg, FieldKey::Documentation.as_str()));
        assert!(!data.has_spec(&mapper));
    }

    /// A move refuses a destination that is held, holds a spec beneath it,
    /// lies under or above its source, names no spec of the source's type, or
    /// whose owner lists its kind in a value of another kind, and a source
    /// other than a prim or a prim's property. Each leaves the layer as it
    /// was; a missing source moves nothing.
    #[test]
    fn move_refused() {
        let mut data = sample();
        sdf::PrimSpecMut::new(&mut data, path("/Held").unwrap(), sdf::Specifier::Def, "").unwrap();
        // A spec beneath an absent destination, and an owner whose property
        // list is not a list.
        data.create_spec(path("/B/Child").unwrap(), SpecType::Prim);
        data.create_spec(path("/O").unwrap(), SpecType::Prim);
        let bad = Value::from("bad");
        data.set_field(
            &path("/O").unwrap(),
            sdf::ChildrenKey::PropertyChildren.as_str(),
            bad.clone(),
        );
        // A variant, a relationship target and a prim record at a property
        // path, none of which moves.
        data.create_spec(path("/A{v=x}").unwrap(), SpecType::Variant);
        let held = path("/A.rel")
            .unwrap()
            .append_target(&path("/A/Child").unwrap())
            .unwrap();
        data.create_spec(held.clone(), SpecType::RelationshipTarget);
        data.create_spec(path("/A.x").unwrap(), SpecType::Prim);
        data.create_spec(path("A.y").unwrap(), SpecType::Attribute);
        data.create_spec(path("/P{v=x}").unwrap(), SpecType::Prim);
        let a = path("/A").unwrap();
        for (src, dst) in [
            ("/A", "/Held"),
            ("/A", "/B"),
            ("/A", "/A/Child/Deeper"),
            ("/A/Child", "/A"),
            ("/A", "/Other.attr2"),
            ("/A.attr", "/O.attr"),
            ("/A{v=x}", "/A{v=y}"),
            (held.as_str(), "/A.rel[/Held]"),
            ("/A.x", "/X"),
            ("A.y", "/A.z"),
            ("/A.attr", "/A.rel[/A/Child].w"),
            ("/A.attr", "/A.foo.bar"),
            ("/P{v=x}", "/Q"),
            ("/A", "/Q{v=x}"),
        ] {
            assert!(
                move_spec(&mut data, &path(src).unwrap(), &path(dst).unwrap()).is_err(),
                "{src} -> {dst}"
            );
            assert!(data.has_spec(&path(src).unwrap()), "{src} -> {dst}");
        }
        assert!(!data.has_spec(&path("/B").unwrap()));
        assert!(data.has_spec(&path("/B/Child").unwrap()));
        let listed = data.field(&path("/O").unwrap(), sdf::ChildrenKey::PropertyChildren.as_str());
        assert_eq!(listed.unwrap().as_ref(), &bad);
        assert_eq!(data.spec_type(&a), Some(SpecType::Prim));
        assert!(!move_spec(&mut data, &path("/Missing").unwrap(), &path("/M").unwrap()).unwrap());
    }

    /// A move refuses to part a held mapper from its entry: one whose relative
    /// target resolves to nothing from the moved prim or to the key of
    /// another, and one two entries send to two keys. Entries with no record
    /// move whatever they resolve to.
    #[test]
    fn move_mapper_refused() {
        // `/P/A.a` lists a mapper by `../.k`, a property of the prim above,
        // and by `C.k` beside `/Q/C.k`.
        let mut data = Data::rooted();
        for prim in ["/P", "/P/A"] {
            sdf::PrimSpecMut::new(&mut data, path(prim).unwrap(), sdf::Specifier::Def, "").unwrap();
        }
        let attr = path("/P/A.a").unwrap();
        sdf::AttributeSpecMut::new(&mut data, attr.clone(), "double", sdf::Variability::Varying, false).unwrap();
        let mappers = |data: &mut Data, entries: &[(&str, &str)]| {
            let mut listed = Vec::new();
            for (entry, key) in entries {
                data.create_spec(attr.append_mapper(&path(key).unwrap()).unwrap(), SpecType::Mapper);
                listed.push(path(entry).unwrap());
            }
            data.set_field(&attr, sdf::ChildrenKey::MapperChildren.as_str(), Value::PathVec(listed));
        };
        let a = path("/P/A").unwrap();
        mappers(&mut data, &[("../.k", "/P.k")]);
        assert!(move_spec(&mut data, &a, &path("/R").unwrap()).is_err());
        assert!(data.has_spec(&attr.append_mapper(&path("/P.k").unwrap()).unwrap()));
        mappers(&mut data, &[("C.k", "/P/A/C.k"), ("/Q/C.k", "/Q/C.k")]);
        assert!(move_spec(&mut data, &a, &path("/Q").unwrap()).is_err());
        let aliased = [("/P/A/C.k", "/P/A/C.k"), ("C.k", "/P/A/C.k")];
        mappers(&mut data, &aliased);
        assert!(move_spec(&mut data, &a, &path("/Q").unwrap()).is_err());
        assert_eq!(data.spec_type(&a), Some(SpecType::Prim));
        let listed = Value::PathVec(vec![path("C.k").unwrap(), path("/Q/C.k").unwrap()]);
        data.erase_field(&attr, sdf::ChildrenKey::MapperChildren.as_str());
        for key in ["/P.k", "/P/A/C.k", "/Q/C.k"] {
            data.erase_spec(&attr.append_mapper(&path(key).unwrap()).unwrap());
        }
        data.set_field(&attr, sdf::ChildrenKey::MapperChildren.as_str(), listed.clone());
        assert!(move_spec(&mut data, &a, &path("/Q").unwrap()).unwrap());
        let moved = data.field(&path("/Q.a").unwrap(), sdf::ChildrenKey::MapperChildren.as_str());
        assert_eq!(moved.unwrap().as_ref(), &listed);
    }

    /// A rename writes the new name over the first entry naming its source,
    /// as C++ `Sdf_ChildrenUtils::MoveChildForBatchNamespaceEdit` does for
    /// `SdfNamespaceEdit::Same`: an entry the owner already
    /// held for the new name, or a second one for the source, stays where it
    /// was. A source its owner does not list has the new name appended, as
    /// any other move does.
    #[test]
    fn move_rename_place() {
        let names = |names: &[&str]| Value::TokenVec(names.iter().map(|name| tf::Token::from(*name)).collect());
        let root = sdf::Path::abs_root();
        let children = sdf::ChildrenKey::PrimChildren.as_str();
        let cases: &[(&[&str], &[&str])] = &[
            (&["D", "X", "S", "Y"], &["D", "X", "D", "Y"]),
            (&["S", "X", "S", "Y"], &["D", "X", "S", "Y"]),
            (&["X", "Y"], &["X", "Y", "D"]),
        ];
        for (held, ends) in cases {
            let mut data = Data::rooted();
            for name in ["X", "S", "Y"] {
                data.create_spec(path(format!("/{name}")).unwrap(), SpecType::Prim);
            }
            data.set_field(&root, children, names(held));
            assert!(move_spec(&mut data, &path("/S").unwrap(), &path("/D").unwrap()).unwrap());
            assert_eq!(data.field(&root, children).unwrap().as_ref(), &names(ends), "{held:?}");
        }
    }

    /// A child its owner lists twice is gathered once, however deep the
    /// chain of such owners runs, and so is one two of its lists name.
    #[test]
    fn move_listed_twice() {
        let mut data = Data::rooted();
        let twice = Value::TokenVec(vec![tf::Token::from("C"), tf::Token::from("C")].into());
        let mut at = path("/D").unwrap();
        for _ in 0..4 {
            data.create_spec(at.clone(), SpecType::Prim);
            data.set_field(&at, sdf::ChildrenKey::PrimChildren.as_str(), twice.clone());
            at = at.append_path("C").unwrap();
        }
        let records = records_under(&data, &path("/D").unwrap(), &path("/E").unwrap()).unwrap();
        assert_eq!(records.len(), 4);
        // A property listing one target as a relationship's and a
        // connection's.
        let rel = path("/D.r").unwrap();
        data.create_spec(rel.clone(), SpecType::Relationship);
        let target = path("/T").unwrap();
        data.create_spec(rel.append_target(&target).unwrap(), SpecType::RelationshipTarget);
        let targets = Value::PathVec(vec![target]);
        data.set_field(
            &rel,
            sdf::ChildrenKey::RelationshipTargetChildren.as_str(),
            targets.clone(),
        );
        data.set_field(&rel, sdf::ChildrenKey::ConnectionChildren.as_str(), targets);
        let records = records_under(&data, &rel, &path("/D.s").unwrap()).unwrap();
        assert_eq!(records.len(), 2);
    }

    /// A move to a prim whose parent is not held creates the parent as an
    /// `over`, and keeps the moved spec's absent fields absent.
    #[test]
    fn move_creates_owner() {
        let mut data = Data::rooted();
        let a = path("/A").unwrap();
        data.create_spec(a.clone(), SpecType::Prim);
        data.set_field(
            &sdf::Path::abs_root(),
            sdf::ChildrenKey::PrimChildren.as_str(),
            Value::TokenVec(vec![tf::Token::from("A")].into()),
        );
        let dst = path("/M/A").unwrap();
        assert!(move_spec(&mut data, &a, &dst).unwrap());
        let owner = path("/M").unwrap();
        let specifier = data.field(&owner, FieldKey::Specifier.as_str()).unwrap();
        assert_eq!(specifier.as_ref(), &Value::Specifier(sdf::Specifier::Over));
        assert_eq!(data.spec_type(&dst), Some(SpecType::Prim));
        assert!(!data.has_field(&dst, FieldKey::Specifier.as_str()));
    }
}
