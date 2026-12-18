//! Namespace-aware map keyed by [`Path`].
//!
//! Parallels C++ `SdfPathTable` (`Sdf_PathTable`): a hash map whose entries also
//! carry intrusive parent/child links forming the namespace tree. This gives
//! plain O(1) keyed access *plus* exact subtree operations — [`subtree`] for an
//! iterator over a path and all its namespace descendants (C++
//! `FindSubtreeRange`) and [`remove_subtree`] to erase one — without the O(n)
//! `has_prefix` scan a flat [`HashMap`](std::collections::HashMap) would need.
//!
//! Subtree extraction is why a sorted map does not suffice: lexicographic [`Path`]
//! order is not subtree-contiguous, because a sibling sharing the string prefix
//! (`/Foobar`) sorts between descendants `/Foo/Bar` and `/Foo{v=s}` (the variant
//! opener `{` sorts after letters). The explicit child links sidestep this.
//!
//! [`subtree`]: PathTable::subtree
//! [`remove_subtree`]: PathTable::remove_subtree

use std::collections::BTreeSet;
use std::iter;

use crate::sdf::{Path, PathMap};

/// A map from [`Path`] to `V` that also tracks the namespace parent/child
/// hierarchy, supporting efficient subtree queries and erasure. Keys are
/// owned, already-validated [`Path`] values; parse text with [`Path::new`]
/// before inserting.
///
/// Ancestors of an inserted path are materialized as value-less intermediate
/// nodes so a [`subtree`](Self::subtree) query can navigate to a prefix that was
/// never itself inserted; they are pruned automatically once they have no
/// value and no children. [`len`](Self::len) and iteration count only
/// value-bearing entries.
#[derive(Debug, Clone)]
pub struct PathTable<V> {
    nodes: PathMap<Node<V>>,
    len: usize,
}

#[derive(Debug, Clone)]
struct Node<V> {
    /// The mapped value, or `None` for an intermediate ancestor-only node.
    value: Option<V>,
    /// Direct namespace children. `BTreeSet` keeps subtree iteration
    /// deterministic regardless of insertion order.
    children: BTreeSet<Path>,
}

impl<V> Default for PathTable<V> {
    fn default() -> Self {
        Self {
            nodes: PathMap::default(),
            len: 0,
        }
    }
}

impl<V> PathTable<V> {
    /// Creates an empty table.
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of value-bearing entries (intermediate nodes are not counted).
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the table holds no value-bearing entries.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Reserves room for at least `additional` more paths, counting the
    /// intermediate ancestors that link them as well as the values.
    pub fn reserve(&mut self, additional: usize) {
        self.nodes.reserve(additional);
    }

    /// Removes all entries.
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.len = 0;
    }

    /// Returns `true` if `path` holds a value.
    pub fn contains_key(&self, path: &Path) -> bool {
        self.nodes.get(path).is_some_and(|n| n.value.is_some())
    }

    /// Whether `path` or one of its descendants holds a value: whether
    /// `path` has a node, value-bearing or intermediate (C++
    /// `SdfPathTable::find`, which finds the entries made for ancestors).
    pub fn contains_subtree(&self, path: &Path) -> bool {
        self.nodes.contains_key(path)
    }

    /// Borrows the value at `path`, if any.
    pub fn get(&self, path: &Path) -> Option<&V> {
        self.nodes.get(path).and_then(|n| n.value.as_ref())
    }

    /// Borrows the value at `path` together with the stored key, if any — for a
    /// caller that walks a path chain of its own and needs the table's owned
    /// path to hand on rather than the one it built.
    pub fn get_key_value(&self, path: &Path) -> Option<(&Path, &V)> {
        let (key, node) = self.nodes.get_key_value(path)?;
        node.value.as_ref().map(|value| (key, value))
    }

    /// Mutably borrows the value at `path`, if any.
    pub fn get_mut(&mut self, path: &Path) -> Option<&mut V> {
        self.nodes.get_mut(path).and_then(|n| n.value.as_mut())
    }

    /// Inserts `value` at `path`, returning the previous value if one was set.
    ///
    /// Creates and links any missing ancestor nodes up to the first already
    /// linked one, so the namespace tree stays connected to the root.
    pub fn insert(&mut self, path: Path, value: V) -> Option<V> {
        if let Some(node) = self.nodes.get_mut(&path) {
            let prev = node.value.replace(value);
            if prev.is_none() {
                self.len += 1;
            }
            return prev;
        }
        self.nodes.insert(
            path.clone(),
            Node {
                value: Some(value),
                children: BTreeSet::new(),
            },
        );
        self.len += 1;
        self.link_ancestors(path);
        None
    }

    /// Returns a mutable reference to the value at `path`, inserting `V::default()`
    /// first if absent. Mirrors `HashMap::entry(..).or_default()`.
    pub fn get_or_insert_default(&mut self, path: &Path) -> &mut V
    where
        V: Default,
    {
        if !self.contains_key(path) {
            self.insert(path.clone(), V::default());
        }
        self.get_mut(path).expect("just inserted")
    }

    /// Removes and returns the value at `path`, pruning the node and any
    /// now-empty intermediate ancestors.
    pub fn remove(&mut self, path: &Path) -> Option<V> {
        let node = self.nodes.get_mut(path)?;
        let value = node.value.take()?;
        self.len -= 1;
        // Keep the node as an intermediate if it still has children; otherwise
        // drop it and prune the ancestor chain.
        if node.children.is_empty() {
            self.nodes.remove(path);
            self.prune_ancestors(path);
        }
        Some(value)
    }

    /// Iterates `(path, &value)` for every value-bearing entry, in unspecified
    /// order.
    pub fn iter(&self) -> impl Iterator<Item = (&Path, &V)> {
        self.nodes.iter().filter_map(|(p, n)| n.value.as_ref().map(|v| (p, v)))
    }

    /// Iterates `(path, &mut value)` for every value-bearing entry, in
    /// unspecified order.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&Path, &mut V)> {
        self.nodes
            .iter_mut()
            .filter_map(|(p, n)| n.value.as_mut().map(|v| (p, v)))
    }

    /// Iterates `(path, &value)` for every value-bearing entry that is `path`
    /// or an ancestor of it, walking from `path` upward toward the root.
    ///
    /// Intermediate ancestor-only nodes are skipped, so the walk yields just
    /// the entries an inserted value actually sits at. The companion of
    /// [`subtree`](Self::subtree), which fans out downward.
    pub fn ancestors<'a>(&'a self, path: &Path) -> impl Iterator<Item = (&'a Path, &'a V)> + use<'a, V> {
        path.ancestors().filter_map(move |p| self.get_key_value(&p))
    }

    /// Returns the nearest value-bearing entry at or above `path`, or `None`
    /// when neither `path` nor any ancestor holds a value.
    pub fn nearest_ancestor(&self, path: &Path) -> Option<(&Path, &V)> {
        self.ancestors(path).next()
    }

    /// Returns `true` if `path` or any of its ancestors holds a value.
    pub fn contains_ancestor(&self, path: &Path) -> bool {
        self.nearest_ancestor(path).is_some()
    }

    /// Iterates `(path, &value)` for `prefix` and all of its namespace
    /// descendants (C++ `FindSubtreeRange`), depth-first in deterministic order.
    ///
    /// Yields nothing if `prefix` names no node — value-bearing or intermediate.
    pub fn subtree<'a>(&'a self, prefix: &Path) -> impl Iterator<Item = (&'a Path, &'a V)> + use<'a, V> {
        // The walk keeps its own stack of the nodes still to visit.
        let mut stack: Vec<(&'a Path, &'a Node<V>)> = self.nodes.get_key_value(prefix).into_iter().collect();
        iter::from_fn(move || {
            while let Some((path, node)) = stack.pop() {
                stack.extend(
                    node.children
                        .iter()
                        .rev()
                        .filter_map(|child| self.nodes.get_key_value(child)),
                );
                if let Some(value) = &node.value {
                    return Some((path, value));
                }
            }
            None
        })
    }

    /// Iterates `(path, &value)` for each value-bearing entry directly below
    /// `prefix`, in deterministic order.
    ///
    /// Yields nothing if `prefix` names no node.
    pub fn children<'a>(&'a self, prefix: &Path) -> impl Iterator<Item = (&'a Path, &'a V)> + use<'a, V> {
        self.nodes
            .get(prefix)
            .into_iter()
            .flat_map(|node| node.children.iter())
            .filter_map(|child| {
                let (path, node) = self.nodes.get_key_value(child)?;
                Some((path, node.value.as_ref()?))
            })
    }

    /// Iterates `(path, &value)` for each value-bearing entry strictly below
    /// `prefix` with no value-bearing entry between it and `prefix`: the
    /// first entries met on each branch of the walk down from `prefix`,
    /// depth-first in deterministic order.
    ///
    /// Yields nothing if `prefix` names no node.
    pub fn nearest_descendants<'a>(&'a self, prefix: &Path) -> impl Iterator<Item = (&'a Path, &'a V)> + use<'a, V> {
        let children = |node: &'a Node<V>| {
            node.children
                .iter()
                .rev()
                .filter_map(|child| self.nodes.get_key_value(child))
        };
        let mut stack: Vec<(&'a Path, &'a Node<V>)> = self.nodes.get(prefix).into_iter().flat_map(children).collect();
        iter::from_fn(move || {
            while let Some((path, node)) = stack.pop() {
                match &node.value {
                    Some(value) => return Some((path, value)),
                    None => stack.extend(children(node)),
                }
            }
            None
        })
    }

    /// Removes `prefix` and all of its namespace descendants, returning the
    /// removed value-bearing `(path, value)` pairs. Prunes the ancestor chain
    /// above `prefix`.
    pub fn remove_subtree(&mut self, prefix: &Path) -> Vec<(Path, V)> {
        if !self.nodes.contains_key(prefix) {
            return Vec::new();
        }
        let mut removed = Vec::new();
        self.remove_subtree_into(prefix, &mut removed);
        self.prune_ancestors(prefix);
        removed
    }

    /// Removes `root` and its descendants during a single depth-first walk,
    /// collecting the value-bearing `(path, value)` pairs into `out`, each
    /// node's descendants before the node.
    fn remove_subtree_into(&mut self, root: &Path, out: &mut Vec<(Path, V)>) {
        // Each node is taken out as the walk enters it; owning it lets the
        // walk hold its child set while the table is mutated, and hands back
        // the owned key so a value-bearing node returns its path without a
        // clone. The walk keeps its own stack, as deep as the namespace.
        let Some((path, node)) = self.nodes.remove_entry(root) else {
            return;
        };
        let mut stack = vec![(path, node.value, node.children.into_iter())];
        while let Some((_, _, children)) = stack.last_mut() {
            if let Some(child) = children.next() {
                if let Some((path, node)) = self.nodes.remove_entry(&child) {
                    stack.push((path, node.value, node.children.into_iter()));
                }
                continue;
            }
            let (path, value, _) = stack.pop().expect("the walk is at a node");
            if let Some(value) = value {
                self.len -= 1;
                out.push((path, value));
            }
        }
    }

    /// Links `path` into the namespace tree by recording it as a child of its
    /// parent, creating intermediate parent nodes as needed and stopping at the
    /// first ancestor that is already present.
    fn link_ancestors(&mut self, path: Path) {
        let mut child = path;
        while let Some(parent) = child.parent() {
            if let Some(node) = self.nodes.get_mut(&parent) {
                node.children.insert(child);
                // The parent already existed, so its own ancestor links are
                // already in place.
                return;
            } else {
                let mut children = BTreeSet::new();
                children.insert(child);
                self.nodes.insert(parent.clone(), Node { value: None, children });
                child = parent;
            }
        }
    }

    /// Drops value-less, childless ancestors of `path` from its parent upward.
    fn prune_ancestors(&mut self, path: &Path) {
        let mut child = path.clone();
        while let Some(parent) = child.parent() {
            let Some(node) = self.nodes.get_mut(&parent) else {
                return;
            };
            node.children.remove(&child);
            if node.value.is_some() || !node.children.is_empty() {
                return;
            }
            self.nodes.remove(&parent);
            child = parent;
        }
    }
}

/// Paths standing for their whole subtrees, which answer whether a path lies
/// at or beneath one ([`Path::has_prefix`]). Every path must be in the same
/// namespace for the answer to mean anything, and be a prim, property or
/// variant-selection path, whose prefixes are its parents: past a few
/// covering paths, a test walks the tested path's parents.
#[derive(Debug, Default, Clone)]
pub(crate) struct Covering(crate::sdf::PathSet);

impl Covering {
    /// Up to this many paths are scanned in turn; past it, a test walks the
    /// tested path's ancestors, in O(depth).
    const SCAN: usize = 8;

    /// Adds `path`, which covers its subtree.
    pub(crate) fn insert(&mut self, path: Path) {
        self.0.insert(path);
    }

    /// Whether `path` lies at or beneath one of the covering paths.
    pub(crate) fn covers(&self, path: &Path) -> bool {
        if self.0.len() <= Self::SCAN {
            return self.0.iter().any(|prefix| path.has_prefix(prefix));
        }
        path.ancestors().any(|prefix| self.is_prefix(&prefix, path))
    }

    /// Whether `path` lies strictly beneath one of the covering paths — the
    /// form for reducing a set that holds its own covering entries, where an
    /// entry must not retire itself.
    pub(crate) fn covers_below(&self, path: &Path) -> bool {
        if self.0.len() <= Self::SCAN {
            return self.0.iter().any(|prefix| prefix != path && path.has_prefix(prefix));
        }
        path.strict_ancestors().any(|prefix| self.is_prefix(&prefix, path))
    }

    /// Whether `prefix`, an ancestor of `path`, is a covering path that
    /// prefixes it.
    fn is_prefix(&self, prefix: &Path, path: &Path) -> bool {
        self.0.contains(prefix) && path.has_prefix(prefix)
    }
}

impl FromIterator<Path> for Covering {
    fn from_iter<I: IntoIterator<Item = Path>>(paths: I) -> Self {
        Self(paths.into_iter().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sdf::path;

    fn p(s: &str) -> Path {
        path(s).expect("valid path")
    }

    #[test]
    fn insert_get_remove() {
        let mut t: PathTable<i32> = PathTable::new();
        assert!(t.is_empty());
        assert_eq!(t.insert(p("/A/B"), 1), None);
        assert_eq!(t.insert(p("/A/B"), 2), Some(1));
        assert_eq!(t.get(&p("/A/B")), Some(&2));
        assert!(t.contains_key(&p("/A/B")));
        assert_eq!(t.len(), 1);
        assert_eq!(t.remove(&p("/A/B")), Some(2));
        assert_eq!(t.remove(&p("/A/B")), None);
        assert!(t.is_empty());
    }

    #[test]
    fn get_mut_edits_in_place() {
        let mut t: PathTable<Vec<i32>> = PathTable::new();
        t.get_or_insert_default(&p("/A")).push(7);
        t.get_or_insert_default(&p("/A")).push(8);
        assert_eq!(t.get(&p("/A")), Some(&vec![7, 8]));
        assert_eq!(t.len(), 1);
    }

    #[test]
    fn intermediate_nodes_uncounted() {
        // Inserting a deep path materializes value-less ancestors that are not
        // counted and not returned as values.
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A/B/C"), 1);
        assert_eq!(t.len(), 1);
        assert_eq!(t.get(&p("/A")), None);
        assert_eq!(t.get(&p("/A/B")), None);
        assert_eq!(t.iter().count(), 1);
    }

    #[test]
    fn contains_subtree_ancestors() {
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A/B"), 1);
        assert!(t.contains_subtree(&p("/A")));
        assert!(!t.contains_key(&p("/A")));
        assert!(t.contains_subtree(&p("/A/B")));
        assert!(!t.contains_subtree(&p("/C")));
        t.remove(&p("/A/B"));
        assert!(!t.contains_subtree(&p("/A")));
    }

    #[test]
    fn nearest_descendants_stop() {
        let mut t: PathTable<i32> = PathTable::new();
        for (path, value) in [("/A", 0), ("/A/B", 1), ("/A/B/C", 2), ("/A/D/E", 3), ("/A/D/E/F", 4)] {
            t.insert(p(path), value);
        }
        let found: Vec<_> = t
            .nearest_descendants(&p("/A"))
            .map(|(path, &v)| (path.clone(), v))
            .collect();
        assert_eq!(found, vec![(p("/A/B"), 1), (p("/A/D/E"), 3)]);
        assert_eq!(t.nearest_descendants(&p("/A/D")).count(), 1, "an intermediate prefix");
        assert_eq!(t.nearest_descendants(&p("/X")).count(), 0);
        let children: Vec<_> = t.children(&p("/A")).map(|(path, &v)| (path.clone(), v)).collect();
        assert_eq!(children, vec![(p("/A/B"), 1)], "an entry-less child is skipped");
        assert_eq!(t.children(&p("/X")).count(), 0);
    }

    #[test]
    fn remove_prunes_ancestors() {
        // Removing the only value-bearing leaf drops the intermediate chain.
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A/B/C"), 1);
        t.remove(&p("/A/B/C"));
        assert!(t.nodes.is_empty(), "intermediate ancestors should be pruned");
    }

    #[test]
    fn remove_keeps_node_with_children() {
        // Removing a value whose node still has descendants keeps it as an
        // intermediate so the subtree stays reachable.
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A"), 1);
        t.insert(p("/A/B"), 2);
        assert_eq!(t.remove(&p("/A")), Some(1));
        assert_eq!(t.get(&p("/A/B")), Some(&2));
        assert_eq!(t.len(), 1);
    }

    #[test]
    fn subtree_excludes_sibling() {
        // The variant/sibling case a sorted-range scan gets wrong: `/Foobar`
        // shares the string prefix `/Foo` but is not a namespace descendant,
        // while the variant child `/Foo{v=s}` is.
        let mut t: PathTable<i32> = PathTable::new();
        for (path, n) in [("/Foo", 0), ("/Foo.attr", 1), ("/Foo/Bar", 2), ("/Foobar", 3)] {
            t.insert(p(path), n);
        }
        t.insert(p("/Foo{v=s}"), 4);

        let mut got: Vec<&str> = t.subtree(&p("/Foo")).map(|(path, _)| path.as_str()).collect();
        got.sort();
        assert_eq!(got, vec!["/Foo", "/Foo.attr", "/Foo/Bar", "/Foo{v=s}"]);
    }

    #[test]
    fn subtree_from_intermediate_prefix() {
        // A prefix that is itself only an intermediate node still yields its
        // value-bearing descendants.
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A/B/C"), 1);
        t.insert(p("/A/B/D"), 2);
        let mut got: Vec<&str> = t.subtree(&p("/A/B")).map(|(path, _)| path.as_str()).collect();
        got.sort();
        assert_eq!(got, vec!["/A/B/C", "/A/B/D"]);
    }

    #[test]
    fn ancestors_skips_intermediate() {
        // `/A` is value-bearing, `/A/B` is only an intermediate node, so the
        // walk from `/A/B/C` yields the deepest value first, then `/A`.
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A"), 1);
        t.insert(p("/A/B/C"), 3);
        let got: Vec<(&str, i32)> = t.ancestors(&p("/A/B/C")).map(|(path, v)| (path.as_str(), *v)).collect();
        assert_eq!(got, vec![("/A/B/C", 3), ("/A", 1)]);
        assert_eq!(t.nearest_ancestor(&p("/A/B/C")), Some((&p("/A/B/C"), &3)));
        assert_eq!(t.nearest_ancestor(&p("/A/B")), Some((&p("/A"), &1)));
        assert!(t.contains_ancestor(&p("/A/B")));
        assert!(!t.contains_ancestor(&p("/X/Y")));
    }

    #[test]
    fn subtree_unknown_prefix_empty() {
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A/B"), 1);
        assert_eq!(t.subtree(&p("/X")).count(), 0);
        assert_eq!(t.subtree(&p("/A/B/C")).count(), 0);
    }

    #[test]
    fn remove_subtree_prunes() {
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A/B"), 1);
        t.insert(p("/A/B/C"), 2);
        t.insert(p("/A/Sibling"), 3);

        let subtree = t.remove_subtree(&p("/A/B"));
        let mut removed: Vec<&str> = subtree.iter().map(|(p, _)| p.as_str()).collect();
        removed.sort();
        assert_eq!(removed, vec!["/A/B", "/A/B/C"]);
        // The sibling and its ancestor survive; the removed subtree is gone.
        assert_eq!(t.get(&p("/A/Sibling")), Some(&3));
        assert!(!t.contains_key(&p("/A/B")));
        assert!(!t.contains_key(&p("/A/B/C")));
        assert_eq!(t.len(), 1);
    }

    #[test]
    fn remove_subtree_at_root() {
        let mut t: PathTable<i32> = PathTable::new();
        t.insert(p("/A"), 1);
        t.insert(p("/B/C"), 2);
        let removed = t.remove_subtree(&Path::abs_root());
        assert_eq!(removed.len(), 2);
        assert!(t.is_empty());
        assert_eq!(t.nodes.len(), 0);
    }

    /// A subtree lists each node before its descendants, and a removal
    /// returns each node's descendants before it, siblings in path order.
    #[test]
    fn subtree_walk_order() {
        let mut t: PathTable<i32> = PathTable::new();
        for (i, path) in ["/A", "/A/D", "/A/B/C", "/A/B"].into_iter().enumerate() {
            t.insert(p(path), i as i32);
        }
        let listed: Vec<&str> = t.subtree(&p("/A")).map(|(path, _)| path.as_str()).collect();
        assert_eq!(listed, ["/A", "/A/B", "/A/B/C", "/A/D"]);
        let removed: Vec<String> = t
            .remove_subtree(&p("/A"))
            .into_iter()
            .map(|(path, _)| path.to_string())
            .collect();
        assert_eq!(removed, ["/A/B/C", "/A/B", "/A/D", "/A"]);
        assert!(t.is_empty());
    }

    #[test]
    fn deep_subtree_walk() {
        crate::tf::par::tests::on_small_stack(|| {
            const DEPTH: usize = 1_000;
            let mut t = PathTable::new();
            let mut path = Path::abs_root();
            for depth in 0..DEPTH {
                path = path.append_child("D").unwrap();
                t.insert(path.clone(), depth);
            }
            assert_eq!(t.subtree(&p("/D")).count(), DEPTH);
            assert_eq!(t.remove_subtree(&p("/D")).len(), DEPTH);
            assert!(t.is_empty());
        });
    }

    /// A covering answers alike scanned and hashed: a descendant, a property,
    /// a variant child and a target path under a covered property are
    /// covered; a sibling sharing the text prefix and the prim owning a
    /// covered property are not.
    #[test]
    fn covering_scan_and_hash() -> crate::Result<()> {
        let roots = ["/A", "/R.rel"];
        let fillers = (0..Covering::SCAN).map(|i| format!("/F{i}"));
        for covering in [
            roots
                .iter()
                .map(|root| Path::new(root))
                .collect::<Result<Covering, _>>()?,
            roots
                .iter()
                .map(|root| root.to_string())
                .chain(fillers)
                .map(|root| Path::new(&root))
                .collect::<Result<Covering, _>>()?,
        ] {
            for covered in ["/A", "/A/B", "/A.x", "/A{v=s}B", "/R.rel[/T]"] {
                assert!(covering.covers(&Path::new(covered)?), "{covered}");
            }
            for outside in ["/A0", "/AB", "/R"] {
                assert!(!covering.covers(&Path::new(outside)?), "{outside}");
            }
            assert!(!covering.covers_below(&Path::new("/A")?));
            assert!(covering.covers_below(&Path::new("/A/B")?));
        }
        Ok(())
    }
}
