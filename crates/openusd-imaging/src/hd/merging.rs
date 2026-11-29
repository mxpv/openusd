//! `MergingSceneIndex`: several input scene indices over one namespace, as
//! `HdMergingSceneIndex`.
//!
//! Each input is added at a root and answers for paths at or under it.
//! Earlier inputs are stronger: a prim takes the first non-empty type, and
//! its data overlays the inputs' containers, stronger first. The strict
//! ancestors of every root exist, with empty data where no input holds them.
//! With a single input, the merge is that input, whatever the path (as
//! Hydra's). Children are the union of the inputs' children and of the
//! prims implied by deeper roots, in no specified order.
//!
//! Adding an input notifies added its root and every descendant the input
//! lists, defined or not, each with its merged type (not the strict
//! ancestors of its root: `HdMergingSceneIndex`'s
//! `_AddStrictPrefixesOfSceneRoots` skips every valid root, its test being
//! inverted). Removing one walks its prims from its root: what another input
//! still holds is notified added, the rest removed. The inputs' notices are
//! forwarded without being filtered by their roots, as Hydra's: an added
//! entry takes its merged type, a removal of a prim another input still
//! holds is followed by its subtree added again, and renames are forwarded
//! as removals and additions. Nothing is computed for notices while no one
//! observes the index. With many inputs, a prim is answered from the inputs
//! at its ancestors (Hydra's path table), not by scanning them all.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use openusd::sdf;
use openusd::tf::Token;

use crate::hd::data_source::retained::RetainedContainer;
use crate::hd::data_source::{ContainerHandle, Overlay};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};

struct Input {
    index: SceneIndexHandle,
    root: sdf::Path,
    /// The input's strength: lower is stronger.
    strength: Cell<u64>,
}

type Inputs = Vec<Rc<Input>>;

/// The inputs indexed by path, as `HdMergingSceneIndex`'s path table, so
/// that a prim is answered from the inputs at its ancestors rather than by
/// scanning every input. Each list is in strength order.
#[derive(Default)]
struct PathTable {
    /// Inputs by root.
    at_root: sdf::PathMap<Inputs>,
    /// Inputs by each strict ancestor of their root.
    under: sdf::PathMap<Inputs>,
}

fn insert_sorted(list: &mut Inputs, input: &Rc<Input>) {
    let at = list.partition_point(|i| i.strength.get() < input.strength.get());
    list.insert(at, input.clone());
}

impl PathTable {
    fn insert(&mut self, input: &Rc<Input>) {
        insert_sorted(self.at_root.entry(input.root.clone()).or_default(), input);
        for ancestor in input.root.strict_ancestors() {
            insert_sorted(self.under.entry(ancestor).or_default(), input);
        }
    }

    fn remove(&mut self, input: &Rc<Input>) {
        let drop_from = |map: &mut sdf::PathMap<Inputs>, key: sdf::Path| {
            if let Some(list) = map.get_mut(&key) {
                list.retain(|i| !Rc::ptr_eq(i, input));
                if list.is_empty() {
                    map.remove(&key);
                }
            }
        };
        drop_from(&mut self.at_root, input.root.clone());
        for ancestor in input.root.strict_ancestors() {
            drop_from(&mut self.under, ancestor);
        }
    }
}

/// Several scene indices merged over one namespace.
pub struct MergingSceneIndex {
    inputs: RefCell<Inputs>,
    table: RefCell<PathTable>,
    next_strength: Cell<u64>,
    me: Weak<MergingSceneIndex>,
    observers: Observers,
}

fn same(a: &dyn SceneIndex, b: &SceneIndexHandle) -> bool {
    std::ptr::addr_eq(a as *const dyn SceneIndex, Rc::as_ptr(b))
}

/// Below this many inputs a prim scans them all, as `HdMergingSceneIndex`
/// does.
const SCAN_BELOW: usize = 5;

impl MergingSceneIndex {
    /// A merging index with no inputs.
    pub fn new() -> Rc<Self> {
        Rc::new_cyclic(|me| Self {
            inputs: RefCell::new(Vec::new()),
            table: RefCell::new(PathTable::default()),
            next_strength: Cell::new(0),
            me: me.clone(),
            observers: Observers::default(),
        })
    }

    /// Adds `index` at `root`, weaker than every input already added.
    pub fn add_input_scene(&self, index: SceneIndexHandle, root: sdf::Path) {
        let position = self.inputs.borrow().len();
        self.insert_input_scene(position, index, root);
    }

    /// Inserts `index` at `root` at `position` in strength order (0 is the
    /// strongest), and notifies added `root` and every descendant `index`
    /// lists, defined or not, with their merged types.
    pub fn insert_input_scene(&self, position: usize, index: SceneIndexHandle, root: sdf::Path) {
        let observer: Weak<dyn Observer> = self.me.clone();
        index.add_observer(observer);
        {
            let mut inputs = self.inputs.borrow_mut();
            let position = position.min(inputs.len());
            let input = Rc::new(Input {
                index: index.clone(),
                root: root.clone(),
                strength: Cell::new(0),
            });
            inputs.insert(position, input);
            if position + 1 == inputs.len() {
                input_strength(&inputs[position], &self.next_strength);
                self.table.borrow_mut().insert(&inputs[position]);
            } else {
                // Renumber every input, and rebuild the table.
                let mut table = PathTable::default();
                self.next_strength.set(0);
                for input in inputs.iter() {
                    input_strength(input, &self.next_strength);
                    table.insert(input);
                }
                *self.table.borrow_mut() = table;
            }
        }
        if self.observers.is_empty() {
            return;
        }
        // `_FillAddedChildEntriesRecursively`: the input's own listing, each
        // prim typed as the merge answers it.
        let mut added = Vec::new();
        let mut stack = vec![root];
        while let Some(path) = stack.pop() {
            stack.extend(index.children(&path).into_iter().rev());
            let ty = self.prim(&path).ty;
            added.push(Added { path, ty });
        }
        self.observers.send_added(self, &added);
    }

    /// Removes `index`. Its prims are walked from its root: one the merge
    /// still holds is notified added (and its children in `index` walked),
    /// one it does not removed.
    pub fn remove_input_scene(&self, index: &SceneIndexHandle) {
        let removed = {
            let mut inputs = self.inputs.borrow_mut();
            let Some(at) = inputs.iter().position(|i| Rc::ptr_eq(&i.index, index)) else {
                return;
            };
            inputs.remove(at)
        };
        self.table.borrow_mut().remove(&removed);
        if self.observers.is_empty() {
            return;
        }
        let mut visited = sdf::PathSet::default();
        let mut gone: Vec<Removed> = Vec::new();
        let mut kept: Vec<Added> = Vec::new();
        let mut queue = vec![removed.root.clone()];
        while let Some(path) = queue.pop() {
            let prim = self.prim(&path);
            if prim.is_defined() {
                if visited.insert(path.clone()) {
                    kept.push(Added {
                        path: path.clone(),
                        ty: prim.ty,
                    });
                }
                queue.extend(removed.index.children(&path));
            } else if visited.insert(path.clone()) {
                gone.push(Removed { path });
            }
        }
        self.observers.send_removed(self, &gone);
        self.observers.send_added(self, &kept);
    }

    fn is_root_or_ancestor(&self, path: &sdf::Path) -> bool {
        let table = self.table.borrow();
        table.at_root.contains_key(path) || table.under.contains_key(path)
    }

    /// The inputs whose root is `path` or one of its ancestors, strongest
    /// first.
    fn inputs_at(&self, path: &sdf::Path) -> Inputs {
        let inputs = self.inputs.borrow();
        if inputs.len() < SCAN_BELOW {
            return inputs.iter().filter(|i| path.has_prefix(&i.root)).cloned().collect();
        }
        drop(inputs);
        let table = self.table.borrow();
        let mut found: Inputs = Vec::new();
        for ancestor in path.ancestors() {
            if let Some(list) = table.at_root.get(&ancestor) {
                found.extend(list.iter().cloned());
            }
        }
        found.sort_by_key(|i| i.strength.get());
        found
    }

    /// Whether `sender` is one of the inputs (Hydra stops observing a
    /// removed input; an observer here cannot be unregistered, so a removed
    /// input's notices are dropped instead).
    fn is_input(&self, sender: &dyn SceneIndex) -> bool {
        self.inputs.borrow().iter().any(|i| same(sender, &i.index))
    }

    fn input_count(&self) -> usize {
        self.inputs.borrow().len()
    }
}

fn input_strength(input: &Input, next: &Cell<u64>) {
    input.strength.set(next.get());
    next.set(next.get() + 1);
}

impl SceneIndex for MergingSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        {
            let inputs = self.inputs.borrow();
            match inputs.len() {
                0 => return Prim::default(),
                // As Hydra's: a single input answers every path.
                1 => {
                    let only = inputs[0].index.clone();
                    drop(inputs);
                    return only.prim(path);
                }
                _ => {}
            }
        }
        let mut ty = Token::default();
        let mut data: Vec<ContainerHandle> = Vec::new();
        for input in self.inputs_at(path) {
            let prim = input.index.prim(path);
            if ty.as_str().is_empty() && !prim.ty.as_str().is_empty() {
                ty = prim.ty;
            }
            data.extend(prim.data);
        }
        let data: Option<ContainerHandle> = match data.len() {
            0 => self
                .is_root_or_ancestor(path)
                .then(|| RetainedContainer::default().into_handle()),
            1 => data.pop(),
            _ => Some(Overlay::handle(data)),
        };
        Prim { ty, data }
    }

    /// The union of the inputs' children of `path` and of the intermediate
    /// prims implied by deeper input roots. `HdMergingSceneIndex` collects
    /// them in a hash set and gives no order; they are listed here in input
    /// order, each once, which is not part of the contract.
    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        let mut children: Vec<sdf::Path> = Vec::new();
        let mut seen = sdf::PathSet::default();
        let mut push = |child: sdf::Path, children: &mut Vec<sdf::Path>| {
            if seen.insert(child.clone()) {
                children.push(child);
            }
        };
        let inputs = self.inputs_at(path);
        if let [only] = inputs.as_slice()
            && !self.table.borrow().under.contains_key(path)
        {
            // One input and no deeper root: its children as they are.
            return only.index.children(path);
        }
        for input in inputs {
            for child in input.index.children(path) {
                push(child, &mut children);
            }
        }
        let deeper: Inputs = self.table.borrow().under.get(path).cloned().unwrap_or_default();
        for input in deeper {
            if let Some(child) = input.root.ancestors().find(|a| a.parent().as_ref() == Some(path)) {
                push(child, &mut children);
            }
        }
        children
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }
}

impl Observer for MergingSceneIndex {
    /// Forwarded with each entry's merged type: the first non-empty type
    /// among the inputs whose root covers it (the empty type where none
    /// does).
    fn added(&self, sender: &dyn SceneIndex, entries: &[Added]) {
        if self.observers.is_empty() || !self.is_input(sender) {
            return;
        }
        if self.input_count() < 2 {
            self.observers.send_added(self, entries);
            return;
        }
        let resolved: Vec<Added> = entries
            .iter()
            .map(|entry| {
                let ty = self
                    .inputs_at(&entry.path)
                    .iter()
                    .map(|input| {
                        if same(sender, &input.index) {
                            entry.ty.clone()
                        } else {
                            input.index.prim(&entry.path).ty
                        }
                    })
                    .find(|ty| !ty.as_str().is_empty())
                    .unwrap_or_default();
                Added {
                    path: entry.path.clone(),
                    ty,
                }
            })
            .collect();
        self.observers.send_added(self, &resolved);
    }

    /// Forwarded; a removed prim the merge still holds is then added again
    /// with every descendant it lists.
    fn removed(&self, sender: &dyn SceneIndex, entries: &[Removed]) {
        if self.observers.is_empty() || !self.is_input(sender) {
            return;
        }
        if self.input_count() < 2 {
            self.observers.send_removed(self, entries);
            return;
        }
        let mut added = Vec::new();
        for entry in entries {
            let prim = self.prim(&entry.path);
            if !prim.is_defined() {
                continue;
            }
            added.push(Added {
                path: entry.path.clone(),
                ty: prim.ty,
            });
            let mut stack: Vec<sdf::Path> = self.children(&entry.path).into_iter().rev().collect();
            while let Some(path) = stack.pop() {
                stack.extend(self.children(&path).into_iter().rev());
                let ty = self.prim(&path).ty;
                added.push(Added { path, ty });
            }
        }
        self.observers.send_removed(self, entries);
        self.observers.send_added(self, &added);
    }

    fn dirtied(&self, sender: &dyn SceneIndex, entries: &[Dirtied]) {
        if self.observers.is_empty() || !self.is_input(sender) {
            return;
        }
        self.observers.send_dirtied(self, entries);
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

#[cfg(test)]
mod tests {
    fn p(s: &str) -> openusd::sdf::Path {
        openusd::sdf::path(s).unwrap()
    }

    use std::rc::{Rc, Weak};

    use super::MergingSceneIndex;
    use crate::hd::data_source::locate;
    use crate::hd::data_source::retained::{RetainedContainer, value};
    use crate::hd::locator::Locator;
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};
    use crate::hd::scene_index::{
        Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, RetainedSceneIndex, SceneIndex, SceneIndexHandle,
    };
    use openusd::tf::Token;
    use openusd::vt::Value;

    fn prim(ty: &str, entries: &[(&str, i32)]) -> Prim {
        Prim::new(
            ty,
            RetainedContainer::new(entries.iter().map(|(n, v)| (*n, value(*v)))).into_handle(),
        )
    }

    fn read(index: &dyn SceneIndex, path: &str, name: &str) -> Option<Value> {
        locate(&index.prim(&p(path)).data?, &Locator::parse(name)).and_then(|d| d.value())
    }

    /// An input holding the hierarchy, and another holding one element's
    /// contents.
    fn two_inputs() -> (Rc<RetainedSceneIndex>, Rc<RetainedSceneIndex>) {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (p("/world"), prim("", &[("a", 1)])),
            (p("/world/elem"), prim("", &[("fromScene", 1), ("shared", 1)])),
            (p("/world/other"), prim("", &[])),
        ]);
        let element = RetainedSceneIndex::new();
        element.add_prims([
            (p("/world"), prim("", &[("ignored", 1)])),
            (p("/world/elem"), prim("", &[("fromChunk", 2), ("shared", 2)])),
            (p("/world/elem/geo"), prim("mesh", &[])),
        ]);
        (scene, element)
    }

    #[test]
    fn shared_prim() {
        let (scene, element) = two_inputs();
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(element.clone(), p("/world/elem"));
        merged.add_input_scene(scene.clone(), sdf_root());
        assert_eq!(
            read(merged.as_ref(), "/world/elem", "shared"),
            Some(Value::Int(2)),
            "the element input is stronger"
        );
        assert_eq!(read(merged.as_ref(), "/world/elem", "fromScene"), Some(Value::Int(1)));
        assert_eq!(read(merged.as_ref(), "/world/elem", "fromChunk"), Some(Value::Int(2)));
        assert_eq!(
            read(merged.as_ref(), "/world", "ignored"),
            None,
            "an input answers only under its root"
        );
        assert_eq!(merged.prim(&p("/world/elem/geo")).ty, "mesh");
        // The union of the inputs' children, in no specified order.
        let mut children = merged.children(&p("/world"));
        children.sort();
        assert_eq!(children, [p("/world/elem"), p("/world/other")]);
    }

    #[test]
    fn input_comes_and_goes() {
        let (scene, element) = two_inputs();
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(scene.clone(), sdf_root());
        let recorder = RecordingObserver::on(merged.as_ref());
        let element_handle: SceneIndexHandle = element.clone();
        merged.insert_input_scene(0, element_handle.clone(), p("/world/elem"));
        assert_eq!(
            recorder.take(),
            [
                Notice::Added(Added {
                    path: p("/world/elem"),
                    ty: Token::default()
                }),
                Notice::Added(Added {
                    path: p("/world/elem/geo"),
                    ty: Token::from("mesh")
                }),
            ],
            "the root and what the input lists under it, not its ancestors"
        );
        assert_eq!(read(merged.as_ref(), "/world/elem", "shared"), Some(Value::Int(2)));

        merged.remove_input_scene(&element_handle);
        assert_eq!(
            recorder.take(),
            [
                Notice::Removed(Removed {
                    path: p("/world/elem/geo")
                }),
                Notice::Added(Added {
                    path: p("/world/elem"),
                    ty: Token::default()
                }),
            ]
        );
        assert!(!merged.prim(&p("/world/elem/geo")).is_defined());
        assert_eq!(
            read(merged.as_ref(), "/world/elem", "shared"),
            Some(Value::Int(1)),
            "back to the scene input"
        );

        element.dirty_prims([(p("/world/elem/geo"), Default::default())]);
        assert!(recorder.take().is_empty(), "a removed input's notices are ignored");
    }

    #[test]
    fn undefined_root_added() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/w/geo"), prim("mesh", &[]))]);
        let merged = MergingSceneIndex::new();
        let recorder = RecordingObserver::on(merged.as_ref());
        // The input does not define `/w/x`, its root.
        merged.add_input_scene(input.clone(), p("/w/x"));
        assert_eq!(
            recorder.take(),
            [Notice::Added(Added {
                path: p("/w/x"),
                ty: Token::default()
            })]
        );
    }

    #[test]
    fn notice_outside_root() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), prim("", &[])), (p("/b/x"), prim("mesh", &[]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(input.clone(), p("/a"));
        let recorder = RecordingObserver::on(merged.as_ref());
        input.dirty_prims([(p("/b/x"), Locator::parse("xform").into())]);
        input.add_prims([(p("/b/y"), prim("mesh", &[]))]);
        assert_eq!(
            recorder.take(),
            [
                Notice::Dirtied(Dirtied {
                    path: p("/b/x"),
                    locators: Locator::parse("xform").into()
                }),
                Notice::Added(Added {
                    path: p("/b/y"),
                    ty: Token::from("mesh")
                }),
            ],
            "forwarded unfiltered, as HdMergingSceneIndex does"
        );
    }

    #[test]
    fn added_merged_type() {
        let strong = RetainedSceneIndex::new();
        strong.add_prims([(p("/a"), prim("", &[]))]);
        let weak = RetainedSceneIndex::new();
        weak.add_prims([(p("/a"), prim("", &[]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(strong.clone(), p("/a"));
        merged.add_input_scene(weak.clone(), p("/a"));
        let recorder = RecordingObserver::on(merged.as_ref());
        strong.add_prims([(p("/a/x"), prim("mesh", &[]))]);
        weak.add_prims([(p("/a/x"), prim("camera", &[]))]);
        // Outside every root, no input gives a type: the entry's is emptied.
        weak.add_prims([(p("/b"), prim("camera", &[]))]);
        assert_eq!(
            recorder.take(),
            [
                Notice::Added(Added {
                    path: p("/a/x"),
                    ty: Token::from("mesh")
                }),
                Notice::Added(Added {
                    path: p("/a/x"),
                    ty: Token::from("mesh")
                }),
                Notice::Added(Added {
                    path: p("/b"),
                    ty: Token::default()
                }),
            ]
        );
    }

    #[test]
    fn weaker_removes_shared() {
        let (scene, element) = two_inputs();
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(element.clone(), p("/world/elem"));
        merged.add_input_scene(scene.clone(), sdf_root());
        let recorder = RecordingObserver::on(merged.as_ref());
        scene.remove_prims([p("/world/elem")]);
        let notices = recorder.take();
        assert_eq!(
            notices.first(),
            Some(&Notice::Removed(Removed { path: p("/world/elem") }))
        );
        assert!(
            notices.contains(&Notice::Added(Added {
                path: p("/world/elem"),
                ty: Token::default()
            })),
            "{notices:?}"
        );
        assert!(
            notices.contains(&Notice::Added(Added {
                path: p("/world/elem/geo"),
                ty: Token::from("mesh")
            })),
            "{notices:?}"
        );
        assert!(merged.prim(&p("/world/elem")).is_defined());
    }

    #[test]
    fn root_ancestors_exist() {
        let deep = RetainedSceneIndex::new();
        deep.add_prims([(p("/a/b/c"), prim("mesh", &[]))]);
        let other = RetainedSceneIndex::new();
        other.add_prims([(p("/x"), prim("", &[]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(other.clone(), p("/x"));
        let recorder = RecordingObserver::on(merged.as_ref());
        merged.add_input_scene(deep.clone(), p("/a/b/c"));
        assert_eq!(
            recorder.take(),
            [Notice::Added(Added {
                path: p("/a/b/c"),
                ty: Token::from("mesh")
            })],
            "the ancestors are not notified, as HdMergingSceneIndex's are not"
        );
        assert!(merged.prim(&p("/a")).is_defined());
        assert_eq!(merged.children(&p("/a")), [p("/a/b")]);
        let mut roots = merged.children(&sdf_root());
        roots.sort();
        assert_eq!(roots, [p("/a"), p("/x")]);
    }

    #[test]
    fn single_input_every_path() {
        let deep = RetainedSceneIndex::new();
        deep.add_prims([(p("/a/b/c"), prim("mesh", &[])), (p("/z"), prim("camera", &[]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(deep.clone(), p("/a/b/c"));
        // As HdMergingSceneIndex: with one input, its prims are the merge's,
        // under its root or not.
        assert_eq!(merged.prim(&p("/z")).ty, "camera");
        assert_eq!(merged.children(&p("/a")), [p("/a/b")]);
    }

    fn sdf_root() -> openusd::sdf::Path {
        openusd::sdf::Path::abs_root()
    }

    /// A retained index that can also announce renames, which
    /// `RetainedSceneIndex` never does.
    struct Renaming {
        inner: Rc<RetainedSceneIndex>,
        observers: Observers,
    }

    impl Renaming {
        fn new(inner: Rc<RetainedSceneIndex>) -> Rc<Self> {
            Rc::new(Self {
                inner,
                observers: Observers::default(),
            })
        }

        /// Moves `old` (a leaf) to `new` and announces the rename.
        fn rename(&self, old: &str, new: &str) {
            let prim = self.inner.prim(&p(old));
            self.inner.remove_prims([p(old)]);
            self.inner.add_prims([(p(new), prim)]);
            self.observers.send_renamed(
                self,
                &[Renamed {
                    old: p(old),
                    new: p(new),
                }],
            );
        }
    }

    impl SceneIndex for Renaming {
        fn prim(&self, path: &openusd::sdf::Path) -> Prim {
            self.inner.prim(path)
        }

        fn children(&self, path: &openusd::sdf::Path) -> Vec<openusd::sdf::Path> {
            self.inner.children(path)
        }

        fn add_observer(&self, observer: Weak<dyn Observer>) {
            self.observers.add(observer);
        }
    }

    #[test]
    fn two_roots_one_index() {
        let inner = RetainedSceneIndex::new();
        inner.add_prims([(p("/a"), prim("", &[])), (p("/b"), prim("", &[]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(inner.clone(), p("/a"));
        merged.add_input_scene(inner.clone(), p("/b"));
        let recorder = RecordingObserver::on(merged.as_ref());
        inner.add_prims([(p("/b/geo"), prim("mesh", &[]))]);
        inner.dirty_prims([(p("/b/geo"), Locator::parse("x").into())]);
        assert_eq!(
            recorder.take(),
            [
                Notice::Added(Added {
                    path: p("/b/geo"),
                    ty: Token::from("mesh")
                }),
                Notice::Dirtied(Dirtied {
                    path: p("/b/geo"),
                    locators: Locator::parse("x").into()
                }),
            ],
            "once each, under the second root"
        );
    }

    #[test]
    fn undefined_ancestors_merged() {
        // `/a` and `/a/b` are implied, undefined ancestors of the mesh.
        let deep = RetainedSceneIndex::new();
        deep.add_prims([(p("/a/b/geo"), prim("mesh", &[]))]);
        let merged = MergingSceneIndex::new();
        let recorder = RecordingObserver::on(merged.as_ref());
        merged.add_input_scene(deep.clone(), sdf_root());
        let added = |path: &str, ty: &str| {
            Notice::Added(Added {
                path: p(path),
                ty: Token::from(ty),
            })
        };
        assert_eq!(
            recorder.take(),
            [
                added("/", ""),
                added("/a", ""),
                added("/a/b", ""),
                added("/a/b/geo", "mesh")
            ],
            "every prim the input lists, defined or not"
        );

        // A second input holds them too: removing the first keeps them.
        let other = RetainedSceneIndex::new();
        other.add_prims([
            (sdf_root(), prim("", &[])),
            (p("/a"), prim("", &[])),
            (p("/a/b"), prim("", &[])),
            (p("/a/b/geo"), prim("mesh", &[])),
        ]);
        merged.add_input_scene(other.clone(), sdf_root());
        recorder.take();
        let handle: SceneIndexHandle = deep;
        merged.remove_input_scene(&handle);
        let mut notices = recorder.take();
        notices.sort_by_key(|n| format!("{n:?}"));
        assert_eq!(
            notices,
            [
                added("/", ""),
                added("/a", ""),
                added("/a/b", ""),
                added("/a/b/geo", "mesh")
            ]
        );
    }

    /// An input mounted at `/` can change the root's data (the scene globals):
    /// adding or removing it notifies the root.
    #[test]
    fn root_input_notifies_root() {
        let weak = RetainedSceneIndex::new();
        weak.add_prims([(sdf_root(), prim("", &[("startTimeCode", 1)]))]);
        let strong = RetainedSceneIndex::new();
        strong.add_prims([(sdf_root(), prim("", &[("startTimeCode", 1001)]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(weak.clone(), sdf_root());
        let recorder = RecordingObserver::on(merged.as_ref());
        merged.insert_input_scene(0, strong.clone(), sdf_root());
        let root_added = |notices: &[Notice]| {
            notices
                .iter()
                .any(|n| matches!(n, Notice::Added(a) if a.path == sdf_root()))
        };
        assert!(root_added(&recorder.take()));
        assert_eq!(read(merged.as_ref(), "/", "startTimeCode"), Some(Value::Int(1001)));
        let handle: SceneIndexHandle = strong;
        merged.remove_input_scene(&handle);
        assert!(root_added(&recorder.take()), "the root's data changed back");
        assert_eq!(read(merged.as_ref(), "/", "startTimeCode"), Some(Value::Int(1)));
    }

    #[test]
    fn ancestors_not_readded() {
        let (scene, element) = two_inputs();
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(scene.clone(), sdf_root());
        let recorder = RecordingObserver::on(merged.as_ref());
        // Only the new input's own prims are added, as HdMergingSceneIndex
        // does.
        merged.add_input_scene(element.clone(), p("/world/elem"));
        let added: Vec<String> = recorder
            .take()
            .into_iter()
            .filter_map(|n| match n {
                Notice::Added(a) => Some(a.path.to_string()),
                _ => None,
            })
            .collect();
        assert_eq!(added, ["/world/elem", "/world/elem/geo"]);
    }

    #[test]
    fn many_inputs_by_path() {
        let merged = MergingSceneIndex::new();
        let mut inputs = Vec::new();
        for i in 0..8 {
            let input = RetainedSceneIndex::new();
            let root = format!("/r{i}/deep");
            input.add_prims([
                (p(&root), prim("", &[("n", i)])),
                (p(&format!("{root}/geo")), prim("mesh", &[])),
            ]);
            merged.add_input_scene(input.clone(), p(&root));
            inputs.push(input);
        }
        // A stronger input at the root, inserted first.
        let top = RetainedSceneIndex::new();
        top.add_prims([(p("/r3/deep"), prim("", &[("n", 100)]))]);
        merged.insert_input_scene(0, top.clone(), sdf_root());
        assert_eq!(read(merged.as_ref(), "/r3/deep", "n"), Some(Value::Int(100)));
        assert_eq!(read(merged.as_ref(), "/r5/deep", "n"), Some(Value::Int(5)));
        assert_eq!(merged.prim(&p("/r5/deep/geo")).ty, "mesh");
        assert!(merged.prim(&p("/r5")).is_defined(), "an ancestor of a root");
        assert!(!merged.prim(&p("/elsewhere")).is_defined());
        assert_eq!(merged.children(&p("/r5")), [p("/r5/deep")]);
        let roots: Vec<_> = merged.children(&sdf_root());
        assert_eq!(roots.len(), 8);
        let removed: SceneIndexHandle = inputs.remove(5);
        merged.remove_input_scene(&removed);
        assert!(!merged.prim(&p("/r5/deep")).is_defined());
        assert!(!merged.prim(&p("/r5")).is_defined());
        assert_eq!(merged.children(&sdf_root()).len(), 7);
    }

    #[test]
    fn rename_as_remove_add() {
        let inner = RetainedSceneIndex::new();
        inner.add_prims([(p("/a/x"), prim("mesh", &[]))]);
        let input = Renaming::new(inner);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(input.clone(), p("/a"));
        let recorder = RecordingObserver::on(merged.as_ref());
        input.rename("/a/x", "/a/w");
        assert_eq!(
            recorder.take(),
            [
                Notice::Removed(Removed { path: p("/a/x") }),
                Notice::Added(Added {
                    path: p("/a/w"),
                    ty: Token::from("mesh")
                }),
            ]
        );
    }
}
