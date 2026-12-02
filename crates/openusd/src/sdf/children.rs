//! Children fields: how a spec lists the specs beneath it, as C++
//! `childrenPolicies.h` and `SdfLayer::Traverse` define it.
//!
//! A spec names each child spec in one of its children fields
//! ([`sdf::ChildrenKey`]), by name (`primChildren`, `propertyChildren`, the
//! variant fields, `mapperArgChildren`, `expressionChildren`) or by target path
//! (`targetChildren`, `connectionChildren`, `mapperChildren`). Each field has a
//! policy: [`ChildrenKey::target_child`](sdf::ChildrenKey::target_child)
//! turns a target entry into the child's path, and [`Slot::of`] turns a
//! child's path back into its owner, field and entry.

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

/// Every children field.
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
    use super::*;
    use crate::Result;

    /// A list of `targets` as a children field value.
    fn targets(targets: &[&str]) -> Result<vt::Value> {
        Ok(vt::Value::PathVec(
            targets.iter().map(sdf::path).collect::<Result<Vec<_>, _>>()?,
        ))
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
}
