//! Children fields: how a spec lists the specs beneath it, as C++
//! `childrenPolicies.h` and `SdfLayer::Traverse` define it.
//!
//! A spec names each child spec in one of its children fields
//! ([`sdf::ChildrenKey`]), by name (`primChildren`, `propertyChildren`, the
//! variant fields, `mapperArgChildren`, `expressionChildren`) or by target path
//! (`targetChildren`, `connectionChildren`, `mapperChildren`). Each field has a
//! policy: [`ChildrenKey::named_child`](sdf::ChildrenKey::named_child) and
//! [`ChildrenKey::target_child`](sdf::ChildrenKey::target_child) turn an entry
//! into the child's path, and [`Slot::of`] turns a child's path back into its
//! owner, field and entry. [`traverse`] follows the fields a spec holds down to
//! every spec they reach.

use std::collections::HashMap;

use crate::{sdf, tf, vt};

/// One entry of a children field: a child's name, or its target path in the
/// fields that list targets (C++ a children policy's `FieldType`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ChildEntry {
    /// The name of a prim, property, variant set, variant or mapper argument,
    /// or `expression` for a property's expression.
    Name(tf::Token),
    /// The target path of a relationship target, connection or mapper.
    Path(sdf::Path),
}

impl From<&str> for ChildEntry {
    /// The entry naming the child `name`.
    fn from(name: &str) -> Self {
        ChildEntry::Name(tf::Token::from(name))
    }
}

/// Where a spec is listed: the spec that owns it, the children field there,
/// and the entry naming it, a name borrowed from the spec's path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Slot<'a> {
    /// The owning spec: a prim's parent, a property's prim or target, a
    /// variant's variant set, a target's property.
    pub owner: sdf::Path,
    /// The owner's children field that lists the spec.
    pub key: sdf::ChildrenKey,
    /// The spec's entry in that field.
    pub entry: Entry<'a>,
}

/// A spec's entry in its owner's children field, as [`Slot::of`] reads it
/// from the spec's path: its name, borrowed from the path, or its target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Entry<'a> {
    /// The spec's name.
    Name(&'a str),
    /// The spec's target path.
    Path(sdf::Path),
}

impl Entry<'_> {
    /// This entry as a [`ChildEntry`] of its own.
    pub(crate) fn owned(&self) -> ChildEntry {
        match self {
            Entry::Name(name) => ChildEntry::from(*name),
            Entry::Path(target) => ChildEntry::Path(target.clone()),
        }
    }
}

/// Every children field, in the order [`traverse`] reads a spec's.
const KEYS: [sdf::ChildrenKey; 9] = [
    sdf::ChildrenKey::PrimChildren,
    sdf::ChildrenKey::PropertyChildren,
    sdf::ChildrenKey::VariantSetChildren,
    sdf::ChildrenKey::VariantChildren,
    sdf::ChildrenKey::RelationshipTargetChildren,
    sdf::ChildrenKey::ConnectionChildren,
    sdf::ChildrenKey::MapperChildren,
    sdf::ChildrenKey::MapperArgChildren,
    sdf::ChildrenKey::ExpressionChildren,
];

/// The names of [`KEYS`], for one [`field_mask`](sdf::AbstractData::field_mask)
/// query of which a spec holds.
const NAMES: [&str; 9] = [
    KEYS[0].as_str(),
    KEYS[1].as_str(),
    KEYS[2].as_str(),
    KEYS[3].as_str(),
    KEYS[4].as_str(),
    KEYS[5].as_str(),
    KEYS[6].as_str(),
    KEYS[7].as_str(),
    KEYS[8].as_str(),
];

/// The suffix every children field's name ends in.
const SUFFIX: &str = "Children";

impl sdf::ChildrenKey {
    /// The children field named `field`, or `None` for any other field.
    pub(crate) fn from_name(field: &str) -> Option<Self> {
        if !field.ends_with(SUFFIX) {
            return None;
        }
        KEYS.into_iter().find(|key| key.as_str() == field)
    }

    /// The first field of `keys`, a set of [`children_fields`] bits, in the
    /// order [`traverse`] reads them, or `None` for none.
    pub(crate) fn first(keys: u32) -> Option<Self> {
        KEYS.get(keys.trailing_zeros() as usize).copied()
    }

    /// Whether this field lists target paths (`targetChildren`,
    /// `connectionChildren`, `mapperChildren`) rather than names.
    pub(crate) fn lists_paths(self) -> bool {
        matches!(
            self,
            sdf::ChildrenKey::RelationshipTargetChildren
                | sdf::ChildrenKey::ConnectionChildren
                | sdf::ChildrenKey::MapperChildren
        )
    }

    /// Whether a spec of type `owner` holds this field: C++ `SdfSchema`
    /// registers prim and property children on the pseudo-root, prims and
    /// variants, variant sets on prims and variants, variants on variant
    /// sets, targets on relationships and connections on attributes. The
    /// fields it registers on no spec type take the owner their policy builds
    /// a child path on: a property of a target is a relational attribute, a
    /// mapper and an expression belong to an attribute, and a mapper argument
    /// to a mapper.
    pub(crate) fn takes(self, owner: sdf::SpecType) -> bool {
        match self {
            sdf::ChildrenKey::PrimChildren => matches!(
                owner,
                sdf::SpecType::PseudoRoot | sdf::SpecType::Prim | sdf::SpecType::Variant
            ),
            sdf::ChildrenKey::PropertyChildren => matches!(
                owner,
                sdf::SpecType::Prim | sdf::SpecType::Variant | sdf::SpecType::RelationshipTarget
            ),
            sdf::ChildrenKey::VariantSetChildren => owner.is_prim_or_variant(),
            sdf::ChildrenKey::VariantChildren => owner == sdf::SpecType::VariantSet,
            sdf::ChildrenKey::RelationshipTargetChildren => owner == sdf::SpecType::Relationship,
            sdf::ChildrenKey::ConnectionChildren
            | sdf::ChildrenKey::MapperChildren
            | sdf::ChildrenKey::ExpressionChildren => owner == sdf::SpecType::Attribute,
            sdf::ChildrenKey::MapperArgChildren => owner == sdf::SpecType::Mapper,
        }
    }

    /// The path of the child `name` names in this field of the spec at
    /// `parent` (C++ a token policy's `GetChildPath`), or `None` when the
    /// field lists paths or the name makes no valid child path.
    ///
    /// A property of a target is a relational attribute. A variant is named
    /// only by its variant set (`/A{v=}`), so the field on any other spec,
    /// and an empty variant name, which would name the set itself, name
    /// nothing. The expression field names its property's one expression
    /// whatever the entry.
    pub(crate) fn named_child(self, parent: &sdf::Path, name: &str) -> Option<sdf::Path> {
        match self {
            sdf::ChildrenKey::PrimChildren => parent.append_child(name).ok(),
            sdf::ChildrenKey::PropertyChildren if parent.is_target() => parent.append_relational_attribute(name).ok(),
            sdf::ChildrenKey::PropertyChildren => parent.append_property(name).ok(),
            sdf::ChildrenKey::VariantSetChildren => parent.append_variant_selection(name, "").ok(),
            sdf::ChildrenKey::VariantChildren => match parent.last_element()? {
                sdf::PathElement::Variant { set, selection: "" } if !name.is_empty() => {
                    parent.parent()?.append_variant_selection(set, name).ok()
                }
                _ => None,
            },
            sdf::ChildrenKey::MapperArgChildren => parent.append_mapper_arg(name).ok(),
            sdf::ChildrenKey::ExpressionChildren => parent.append_expression().ok(),
            sdf::ChildrenKey::RelationshipTargetChildren
            | sdf::ChildrenKey::ConnectionChildren
            | sdf::ChildrenKey::MapperChildren => None,
        }
    }

    /// The path of the child `target` names in this field of the property at
    /// `parent` (C++ a path policy's `GetChildPath`), or `None` when the field
    /// lists names or the target makes no valid child path. A mapper's target
    /// is made absolute at the property's nearest prim first.
    pub(crate) fn target_child(self, parent: &sdf::Path, target: &sdf::Path) -> Option<sdf::Path> {
        match self {
            sdf::ChildrenKey::RelationshipTargetChildren | sdf::ChildrenKey::ConnectionChildren => {
                parent.append_target(target).ok()
            }
            sdf::ChildrenKey::MapperChildren => parent
                .append_mapper(&parent.nearest_prim_path().make_absolute(target))
                .ok(),
            _ => None,
        }
    }

    /// The path of the child `entry` names in this field of the spec at
    /// `parent`: [`named_child`](Self::named_child) or
    /// [`target_child`](Self::target_child), by the entry's kind.
    pub(crate) fn child(self, parent: &sdf::Path, entry: &ChildEntry) -> Option<sdf::Path> {
        match entry {
            ChildEntry::Name(name) => self.named_child(parent, name.as_str()),
            ChildEntry::Path(target) => self.target_child(parent, target),
        }
    }

    /// The path of the child each element of `list`, a value of this field on
    /// the spec at `parent`, names, in order: a name through
    /// [`named_child`](Self::named_child), a target through
    /// [`target_child`](Self::target_child), and `None` for an element that
    /// names no child. A list of another kind of value yields nothing.
    pub(crate) fn child_paths<'a>(
        self,
        parent: &'a sdf::Path,
        list: &'a vt::Value,
    ) -> impl Iterator<Item = Option<sdf::Path>> + 'a {
        let names = match list {
            vt::Value::TokenVec(names) => Some(names.iter()),
            _ => None,
        };
        let targets = match list {
            vt::Value::PathVec(targets) => Some(targets.iter()),
            _ => None,
        };
        let named = names.into_iter().flatten();
        let targeted = targets.into_iter().flatten();
        named
            .map(move |name| self.named_child(parent, name.as_str()))
            .chain(targeted.map(move |target| self.target_child(parent, target)))
    }

    /// The entries of `list`, a value of this field on the spec at `owner`,
    /// each as the [`Slot`] of the spec it names gives it: a mapper's target
    /// made absolute at the owner's nearest prim, any other entry as it is.
    /// `None` when `list` holds another kind of value than this field's
    /// entries.
    pub(crate) fn entries(self, owner: &sdf::Path, list: &vt::Value) -> Option<Vec<ChildEntry>> {
        match list {
            vt::Value::TokenVec(names) if !self.lists_paths() => {
                Some(names.iter().cloned().map(ChildEntry::Name).collect())
            }
            vt::Value::PathVec(targets) if self.lists_paths() => Some(
                targets
                    .iter()
                    .map(|target| ChildEntry::Path(self.slot_target(owner, target)))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// `entries` as a value of this field: a token list, or a path list for
    /// a field that lists paths, keeping the entries of that kind.
    pub(crate) fn list(self, entries: Vec<ChildEntry>) -> vt::Value {
        let entries = entries.into_iter();
        if self.lists_paths() {
            vt::Value::PathVec(
                entries
                    .filter_map(|entry| match entry {
                        ChildEntry::Path(path) => Some(path),
                        ChildEntry::Name(_) => None,
                    })
                    .collect(),
            )
        } else {
            vt::Value::TokenVec(
                entries
                    .filter_map(|entry| match entry {
                        ChildEntry::Name(name) => Some(name),
                        ChildEntry::Path(_) => None,
                    })
                    .collect(),
            )
        }
    }

    /// Whether `list` is a list of this field's entries: a token list, or a
    /// path list for a field that lists paths.
    pub(crate) fn holds(self, list: &vt::Value) -> bool {
        match list {
            vt::Value::TokenVec(_) => !self.lists_paths(),
            vt::Value::PathVec(_) => self.lists_paths(),
            _ => false,
        }
    }

    /// `list`, a value of this field on the spec at `owner`, with its
    /// elements, each kept as written, in the order `order` gives their
    /// [`entries`](Self::entries); an element `order` does not name follows
    /// them in its place. `None` when `list` holds another kind of value than
    /// this field's entries.
    pub(crate) fn reordered(self, owner: &sdf::Path, list: &vt::Value, order: &[ChildEntry]) -> Option<vt::Value> {
        let entries = self.entries(owner, list)?;
        let mut at: HashMap<&ChildEntry, Vec<usize>> = HashMap::new();
        for (index, entry) in entries.iter().enumerate().rev() {
            at.entry(entry).or_default().push(index);
        }
        let mut indices: Vec<usize> = order
            .iter()
            .filter_map(|entry| at.get_mut(entry).and_then(Vec::pop))
            .collect();
        let mut taken = vec![false; entries.len()];
        for &index in &indices {
            taken[index] = true;
        }
        indices.extend((0..entries.len()).filter(|&index| !taken[index]));
        Some(match list {
            vt::Value::TokenVec(names) => vt::Value::TokenVec(indices.iter().map(|&i| names[i].clone()).collect()),
            vt::Value::PathVec(targets) => vt::Value::PathVec(indices.iter().map(|&i| targets[i].clone()).collect()),
            _ => return None,
        })
    }

    /// `target` as the slot of the spec it names in this field of the spec at
    /// `owner` gives it: made absolute at the owner's nearest prim for a
    /// mapper (C++ `Sdf_MapperChildPolicy::GetFieldValue`), as it is
    /// otherwise.
    fn slot_target(self, owner: &sdf::Path, target: &sdf::Path) -> sdf::Path {
        match self {
            sdf::ChildrenKey::MapperChildren => owner.nearest_prim_path().make_absolute(target),
            _ => target.clone(),
        }
    }
}

impl<'a> Slot<'a> {
    /// Where the spec of `spec_type` at `path` is listed (C++ a children
    /// policy's `GetParentPath` and `GetFieldValue`), or `None` for the
    /// pseudo-root and for a path whose last element is not one a spec of
    /// that type has.
    ///
    /// The spec type tells apart what the path does not: `/A.p[/T]` is
    /// listed in `targetChildren` as a relationship target and in
    /// `connectionChildren` as a connection. A variant is listed by its
    /// variant set (`/A{v=}`), and a mapper by its target made absolute at
    /// the property's nearest prim.
    pub(crate) fn of(path: &'a sdf::Path, spec_type: sdf::SpecType) -> Option<Self> {
        let target = |target: &str| sdf::Path::from_str_unchecked(target);
        let (parent, element) = path.parent_and_element()?;
        let owner = parent?;
        let (owner, key, entry) = match (spec_type, element) {
            (sdf::SpecType::Prim, sdf::PathElement::Prim(name)) => {
                (owner, sdf::ChildrenKey::PrimChildren, Entry::Name(name))
            }
            (sdf::SpecType::Attribute | sdf::SpecType::Relationship, sdf::PathElement::Property(name))
            | (sdf::SpecType::Attribute, sdf::PathElement::RelationalAttribute(name)) => {
                (owner, sdf::ChildrenKey::PropertyChildren, Entry::Name(name))
            }
            (sdf::SpecType::VariantSet, sdf::PathElement::Variant { set, selection: "" }) => {
                (owner, sdf::ChildrenKey::VariantSetChildren, Entry::Name(set))
            }
            (sdf::SpecType::Variant, sdf::PathElement::Variant { set, selection }) if !selection.is_empty() => {
                let owner = owner.append_variant_selection(set, "").ok()?;
                (owner, sdf::ChildrenKey::VariantChildren, Entry::Name(selection))
            }
            (sdf::SpecType::RelationshipTarget, sdf::PathElement::Target(to)) => (
                owner,
                sdf::ChildrenKey::RelationshipTargetChildren,
                Entry::Path(target(to)),
            ),
            (sdf::SpecType::Connection, sdf::PathElement::Target(to)) => {
                (owner, sdf::ChildrenKey::ConnectionChildren, Entry::Path(target(to)))
            }
            (sdf::SpecType::Mapper, sdf::PathElement::Mapper(to)) => {
                let to = sdf::ChildrenKey::MapperChildren.slot_target(&owner, &target(to));
                (owner, sdf::ChildrenKey::MapperChildren, Entry::Path(to))
            }
            (sdf::SpecType::MapperArg, sdf::PathElement::MapperArg(name)) => {
                (owner, sdf::ChildrenKey::MapperArgChildren, Entry::Name(name))
            }
            (sdf::SpecType::Expression, sdf::PathElement::Expression) => {
                (owner, sdf::ChildrenKey::ExpressionChildren, Entry::Name("expression"))
            }
            _ => return None,
        };
        Some(Self { owner, key, entry })
    }

    /// The index of the first entry naming the spec at `path` in the
    /// owner's children field `data` holds, or `None` when none does. A
    /// name listed twice, which only a layer read from elsewhere holds,
    /// answers its first entry, as C++ `Sdf_ChildrenUtils::RemoveChild`
    /// finds it.
    //
    // TODO(perf): finding the entry scans the owner's field. Removing every
    // child of one owner one by one costs the square of their number, as C++
    // `Sdf_ChildrenUtils::RemoveChild` does. An index from each entry to its
    // place would find it at once.
    pub(crate) fn index(
        &self,
        data: &dyn sdf::AbstractData,
        path: &sdf::Path,
    ) -> Result<Option<usize>, sdf::DataError> {
        let list = data.try_field(&self.owner, self.key.as_str())?;
        Ok(list.and_then(|list| self.position(path, &list)))
    }

    /// The index of the first entry of the owner's field value `list` that
    /// names the spec at `path`, the slot's spec, or `None` when none does
    /// or `list` is not a list of this field's entries. A target or mapper
    /// entry names the spec when its child path is `path`, so a mapper's
    /// relative target matches its absolute form.
    pub(crate) fn position(&self, path: &sdf::Path, list: &vt::Value) -> Option<usize> {
        match (&self.entry, list) {
            (Entry::Name(name), vt::Value::TokenVec(names)) => names.iter().position(|held| held.as_str() == *name),
            (Entry::Path(_), vt::Value::PathVec(targets)) => targets
                .iter()
                .position(|target| self.key.target_child(&self.owner, target).as_ref() == Some(path)),
            _ => None,
        }
    }

    /// The index of the last entry of the owner's field value `list` that
    /// names the spec at `path`, as [`position`](Self::position) finds the
    /// first.
    pub(crate) fn rposition(&self, path: &sdf::Path, list: &vt::Value) -> Option<usize> {
        match (&self.entry, list) {
            (Entry::Name(name), vt::Value::TokenVec(names)) => names.iter().rposition(|held| held.as_str() == *name),
            (Entry::Path(_), vt::Value::PathVec(targets)) => targets
                .iter()
                .rposition(|target| self.key.target_child(&self.owner, target).as_ref() == Some(path)),
            _ => None,
        }
    }
}

/// Every spec the children fields reach from the spec at `root`, `root`
/// among them, each after the specs beneath it (C++ `SdfLayer::Traverse`).
///
/// One [`field_mask`](sdf::AbstractData::field_mask) query finds which
/// children fields a spec holds, and only those are read. A field holding a
/// value of another kind than its entries names no child, as C++
/// `SdfLayer::GetFieldAs` reads it; one that fails to decode is an error. A
/// spec beneath `root` that no field names is not reached, and an entry
/// listed twice is reached once. Every child path is longer than its
/// parent's, and the walk ends.
pub(crate) fn traverse(data: &dyn sdf::AbstractData, root: &sdf::Path) -> Result<Vec<sdf::Path>, sdf::DataError> {
    Ok(traverse_within(data, root, |_| true)?.unwrap_or_default())
}

/// The specs [`traverse`] reaches from the spec at `root`, in its order, or
/// `None` once it reaches one that `within` refuses. `within` sees each path
/// as the walk first reaches it, `root` first, before the walk reads its
/// children fields.
pub(crate) fn traverse_within(
    data: &dyn sdf::AbstractData,
    root: &sdf::Path,
    mut within: impl FnMut(&sdf::Path) -> bool,
) -> Result<Option<Vec<sdf::Path>>, sdf::DataError> {
    let mut order = Vec::new();
    // Each path, with whether its children are already on the stack.
    let mut stack = vec![(root.clone(), false)];
    let mut children = Vec::new();
    // The children of one spec seen so far, kept across specs for its room.
    let mut seen = sdf::PathSet::default();
    while let Some((path, expanded)) = stack.pop() {
        if !expanded && !within(&path) {
            return Ok(None);
        }
        let held = if expanded { 0 } else { children_fields(data, &path) };
        if held == 0 {
            order.push(path);
            continue;
        }
        for (bit, key) in KEYS.iter().enumerate() {
            if held & (1 << bit) == 0 {
                continue;
            }
            let Some(value) = data.try_field(&path, key.as_str())? else {
                continue;
            };
            children.extend(key.child_paths(&path, &value).flatten());
        }
        if children.len() > 1 {
            seen.clear();
            children.retain(|child| seen.insert(child.clone()));
        }
        stack.push((path, true));
        stack.extend(children.drain(..).rev().map(|child| (child, false)));
    }
    Ok(Some(order))
}

/// Which children fields the spec at `path` holds, one bit each in the order
/// [`traverse`] reads them ([`ChildrenKey::first`](sdf::ChildrenKey::first)
/// names the first), in one [`field_mask`](sdf::AbstractData::field_mask)
/// query.
pub(crate) fn children_fields(data: &dyn sdf::AbstractData, path: &sdf::Path) -> u32 {
    data.field_mask(path, &NAMES)
}

/// Whether `field` is a children field, one that lists the specs beneath its
/// spec rather than an opinion.
pub(crate) fn is_children_field(field: &str) -> bool {
    sdf::ChildrenKey::from_name(field).is_some()
}

/// Whether `field` is a children field that lists names: one whose entries
/// come and go with the child specs they name, so a change to it stands for
/// theirs. A list of targets, connections or mappers is not: a target spec
/// is optional beside its owner's list, so the list is an edit of its own.
pub(crate) fn is_bookkeeping_field(field: &str) -> bool {
    sdf::ChildrenKey::from_name(field).is_some_and(|key| !key.lists_paths())
}

/// Whether `field` is a `primChildren` or `propertyChildren` list, the lists
/// whose order is the order of their prims and properties.
pub(crate) fn is_ordered_children(field: &str) -> bool {
    field == sdf::ChildrenKey::PrimChildren.as_str() || field == sdf::ChildrenKey::PropertyChildren.as_str()
}

#[cfg(test)]
pub(crate) mod tests {
    use std::borrow::Cow;

    use super::*;
    use crate::Result;
    use crate::sdf::AbstractData;

    /// A list of `names` as a children field value.
    fn tokens(names: &[&str]) -> vt::Value {
        vt::Value::TokenVec(names.iter().map(|&name| tf::Token::from(name)).collect())
    }

    /// A list of `targets` as a children field value.
    fn targets(targets: &[&str]) -> Result<vt::Value> {
        Ok(vt::Value::PathVec(
            targets.iter().map(sdf::path).collect::<Result<Vec<_>, _>>()?,
        ))
    }

    /// The paths of `order`, spelled out.
    fn spelled(order: &[sdf::Path]) -> Vec<&str> {
        order.iter().map(sdf::Path::as_str).collect()
    }

    /// Each field's entry becomes the child path its policy builds, and the
    /// child's slot gives back the owner, the field and the entry.
    #[test]
    fn policy_round_trips() -> Result<()> {
        let name = |n: &str| ChildEntry::from(n);
        let target = |t: &str| -> Result<ChildEntry> { Ok(ChildEntry::Path(sdf::path(t)?)) };
        #[rustfmt::skip]
        let cases = [
            ("/", sdf::ChildrenKey::PrimChildren, name("A"), "/A", sdf::SpecType::Prim),
            ("/A{v=s}", sdf::ChildrenKey::PrimChildren, name("B"), "/A{v=s}B", sdf::SpecType::Prim),
            ("/A", sdf::ChildrenKey::PropertyChildren, name("x"), "/A.x", sdf::SpecType::Attribute),
            ("/A.r[/T]", sdf::ChildrenKey::PropertyChildren, name("w"), "/A.r[/T].w", sdf::SpecType::Attribute),
            ("/A", sdf::ChildrenKey::VariantSetChildren, name("v"), "/A{v=}", sdf::SpecType::VariantSet),
            ("/A{v=}", sdf::ChildrenKey::VariantChildren, name("s"), "/A{v=s}", sdf::SpecType::Variant),
            (
                "/A.r", sdf::ChildrenKey::RelationshipTargetChildren, target("/T")?, "/A.r[/T]",
                sdf::SpecType::RelationshipTarget,
            ),
            ("/A.x", sdf::ChildrenKey::ConnectionChildren, target("/T.y")?, "/A.x[/T.y]", sdf::SpecType::Connection),
            ("/A.x", sdf::ChildrenKey::MapperChildren, target("/T.y")?, "/A.x.mapper[/T.y]", sdf::SpecType::Mapper),
            (
                "/A.x.mapper[/T]", sdf::ChildrenKey::MapperArgChildren, name("k"), "/A.x.mapper[/T].k",
                sdf::SpecType::MapperArg,
            ),
            (
                "/A.x", sdf::ChildrenKey::ExpressionChildren, name("expression"), "/A.x.expression",
                sdf::SpecType::Expression,
            ),
        ];
        for (parent, key, entry, child, spec_type) in cases {
            let (parent, child) = (sdf::path(parent)?, sdf::path(child)?);
            assert_eq!(key.child(&parent, &entry).as_ref(), Some(&child), "{key:?} of {parent}");
            let slot = Slot::of(&child, spec_type).expect("a listed spec has a slot");
            assert_eq!((slot.owner, slot.key, slot.entry.owned()), (parent, key, entry));
        }
        // The spec type tells a connection from a relationship target.
        let at = sdf::path("/A.p[/T]")?;
        let connection = Slot::of(&at, sdf::SpecType::Connection).expect("a connection slot");
        assert_eq!(connection.key, sdf::ChildrenKey::ConnectionChildren);
        assert!(Slot::of(&at, sdf::SpecType::Prim).is_none());
        assert!(Slot::of(&sdf::Path::abs_root(), sdf::SpecType::PseudoRoot).is_none());
        Ok(())
    }

    /// A relative mapper target names the mapper made absolute at the
    /// property's nearest prim, past the variant selections it sits in, and
    /// the mapper's slot finds its entry in either form.
    #[test]
    fn mapper_relative_target() -> Result<()> {
        let attr = sdf::path("/A{v=s}{w=t}.x")?;
        let relative = sdf::path(".input")?;
        let child = sdf::ChildrenKey::MapperChildren.target_child(&attr, &relative);
        assert_eq!(
            child.as_ref().map(sdf::Path::as_str),
            Some("/A{v=s}{w=t}.x.mapper[/A.input]")
        );
        let child = child.expect("a mapper path");
        let slot = Slot::of(&child, sdf::SpecType::Mapper).expect("a mapper slot");
        assert_eq!(slot.entry.owned(), ChildEntry::Path(sdf::path("/A.input")?));
        assert_eq!(slot.position(&child, &targets(&["/B", ".input"])?), Some(1));
        Ok(())
    }

    /// A list reordered by its entries keeps each element as written: a
    /// mapper's relative target stays relative.
    #[test]
    fn reorder_keeps_text() -> Result<()> {
        let key = sdf::ChildrenKey::MapperChildren;
        let attr = sdf::path("/A.x")?;
        let order = [
            ChildEntry::Path(sdf::path("/A.in")?),
            ChildEntry::Path(sdf::path("/B")?),
        ];
        let reordered = key.reordered(&attr, &targets(&["/B", ".in", "/C"])?, &order);
        assert_eq!(reordered, Some(targets(&[".in", "/B", "/C"])?));
        Ok(())
    }

    /// An empty variant name, which would name the set itself, and a
    /// `variantChildren` field on a spec that is no variant set name nothing.
    #[test]
    fn variant_names_nothing() -> Result<()> {
        let key = sdf::ChildrenKey::VariantChildren;
        assert_eq!(key.named_child(&sdf::path("/A{v=}")?, ""), None);
        assert_eq!(key.named_child(&sdf::path("/A{v=s}B")?, "t"), None);
        assert_eq!(key.named_child(&sdf::path("/A{v=s}")?, "t"), None);
        Ok(())
    }

    /// The walk reaches each spec the fields name, children before parents,
    /// leaves a spec no field names, reaches a twice-listed entry once, and
    /// skips a field of the wrong kind.
    #[test]
    fn traverse_children_first() -> Result<()> {
        let mut data = sdf::Data::rooted();
        let specs = [
            ("/A", sdf::SpecType::Prim),
            ("/A/B", sdf::SpecType::Prim),
            ("/A/Loose", sdf::SpecType::Prim),
            ("/A.r", sdf::SpecType::Relationship),
            ("/A.r[/T]", sdf::SpecType::RelationshipTarget),
            ("/A.r[/T].w", sdf::SpecType::Attribute),
            ("/A{v=}", sdf::SpecType::VariantSet),
            ("/A{v=s}", sdf::SpecType::Variant),
        ];
        for (spec, spec_type) in specs {
            data.create_spec(sdf::path(spec)?, spec_type);
        }
        let lists = [
            ("/A", sdf::ChildrenKey::PrimChildren, tokens(&["B", "B"])),
            ("/A", sdf::ChildrenKey::PropertyChildren, tokens(&["r"])),
            ("/A", sdf::ChildrenKey::VariantSetChildren, tokens(&["v"])),
            ("/A{v=}", sdf::ChildrenKey::VariantChildren, tokens(&["s", "", "s"])),
            ("/A.r", sdf::ChildrenKey::RelationshipTargetChildren, targets(&["/T"])?),
            ("/A.r[/T]", sdf::ChildrenKey::PropertyChildren, tokens(&["w"])),
            ("/A/B", sdf::ChildrenKey::PrimChildren, vt::Value::token("C")),
        ];
        for (spec, key, value) in lists {
            data.set_field(&sdf::path(spec)?, key.as_str(), value);
        }
        let order = traverse(&data, &sdf::path("/A")?)?;
        assert_eq!(
            spelled(&order),
            ["/A/B", "/A.r[/T].w", "/A.r[/T]", "/A.r", "/A{v=s}", "/A{v=}", "/A"]
        );
        Ok(())
    }

    /// A [`sdf::Data`] whose `field` at `path` fails to decode, as a lazy
    /// backend's corrupt value would.
    pub(crate) struct Broken {
        /// The data read through.
        pub data: sdf::Data,
        /// The spec whose field fails.
        pub path: sdf::Path,
        /// The field that fails.
        pub field: &'static str,
    }

    impl AbstractData for Broken {
        fn has_spec(&self, p: &sdf::Path) -> bool {
            self.data.has_spec(p)
        }
        fn has_field(&self, p: &sdf::Path, field: &str) -> bool {
            self.data.has_field(p, field)
        }
        fn spec_type(&self, p: &sdf::Path) -> Option<sdf::SpecType> {
            self.data.spec_type(p)
        }
        fn try_field(&self, p: &sdf::Path, field: &str) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
            if *p == self.path && field == self.field {
                return Err(sdf::DataError::Decode {
                    path: p.clone(),
                    field: field.to_owned(),
                    source: "corrupt".into(),
                });
            }
            self.data.try_field(p, field)
        }
        fn list_fields(&self, p: &sdf::Path) -> Option<Vec<String>> {
            self.data.list_fields(p)
        }
        fn spec_paths(&self) -> Vec<sdf::Path> {
            self.data.spec_paths()
        }
        fn create_spec(&mut self, p: sdf::Path, ty: sdf::SpecType) {
            self.data.create_spec(p, ty);
        }
        fn erase_spec_as(&mut self, p: &sdf::Path, removal: sdf::Removal) {
            self.data.erase_spec_as(p, removal);
        }
        fn set_field(&mut self, p: &sdf::Path, field: &str, value: vt::Value) {
            self.data.set_field(p, field, value);
        }
        fn erase_field(&mut self, p: &sdf::Path, field: &str) {
            self.data.erase_field(p, field);
        }
    }

    /// A children field that fails to decode fails the walk.
    #[test]
    fn traverse_decode_error() -> Result<()> {
        let mut data = sdf::Data::rooted();
        sdf::PrimSpec::new(&mut data, "/A/B", sdf::Specifier::Def, "")?;
        let broken = Broken {
            data,
            path: sdf::path("/A")?,
            field: sdf::ChildrenKey::PrimChildren.as_str(),
        };
        assert!(traverse(&broken, &sdf::path("/A")?).is_err());
        Ok(())
    }
}
