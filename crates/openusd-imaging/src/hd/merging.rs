//! `MergingSceneIndex`: several input scene indices over one namespace, as
//! `HdMergingSceneIndex`.
//!
//! Each input is added at a root and answers for paths at or under it.
//! Earlier inputs are stronger: a prim takes the first non-empty type, and
//! its data overlays the inputs' containers, stronger first. The strict
//! ancestors of every root exist, with empty data where no input holds them.
//! With a single input, a prim is that input's, whatever the path (as
//! Hydra's `GetPrim`); children stay those under the roots, as Hydra's
//! `GetChildPrimPaths` has no such shortcut. A lone input's prims outside
//! its root are found by path only. Children are the union of the
//! inputs' children and of the prims implied by deeper roots, in no
//! specified order.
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
//! at its ancestors (Hydra's path table).
//!
//! As in Hydra, no notice marks the change of answer when the inputs grow
//! from one to two or shrink back: the prims of a lone input outside its
//! root appear and vanish silently. Removing an input down to one can
//! notify removed an ancestor of the remaining root that the lone input
//! does not define.

use std::cell::RefCell;
use std::ptr;
use std::rc::{Rc, Weak};

use openusd::{sdf, tf};

use crate::hd::data_source::retained::RetainedContainer;
use crate::hd::data_source::{ContainerHandle, Overlay};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle, added_subtree,
    renamed_as_removed_and_added,
};

/// Several scene indices merged over one namespace.
pub struct MergingSceneIndex {
    /// The inputs, strongest first.
    inputs: RefCell<Vec<Rc<Input>>>,
    table: RefCell<PathTable>,
    /// The data of a root, or of an ancestor of one, no input holds.
    empty: ContainerHandle,
    me: Weak<MergingSceneIndex>,
    observers: Observers,
}

/// One input scene index and the root it answers under (`_InputEntry`).
struct Input {
    /// The input.
    index: SceneIndexHandle,
    /// The path at and under which it answers (`sceneRoot`).
    root: sdf::Path,
}

/// The inputs indexed by path, as `HdMergingSceneIndex`'s path table, so
/// that a prim is answered from the inputs at its ancestors. Each list holds
/// positions in the inputs, in order.
#[derive(Default)]
struct PathTable {
    /// Inputs by root.
    at_root: sdf::PathMap<Vec<usize>>,
    /// Inputs by each strict ancestor of their root.
    under: sdf::PathMap<Vec<usize>>,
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
            empty: RetainedContainer::default().into_handle(),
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
    /// lists, defined or not, with their merged types. A `root` that is
    /// neither the absolute root nor a prim path is ignored, as C++ refuses
    /// it with a coding error.
    pub fn insert_input_scene(&self, position: usize, index: SceneIndexHandle, root: sdf::Path) {
        if !root.is_abs_root() && !root.is_prim() {
            return;
        }
        let observer: Weak<dyn Observer> = self.me.clone();
        index.add_observer(observer);
        {
            let mut inputs = self.inputs.borrow_mut();
            let position = position.min(inputs.len());
            inputs.insert(
                position,
                Rc::new(Input {
                    index: index.clone(),
                    root: root.clone(),
                }),
            );
        }
        self.rebuild_table();
        if self.observers.is_empty() {
            return;
        }
        // `_FillAddedChildEntriesRecursively`: the input's own listing, each
        // prim typed as the merge answers it.
        // TODO(rayon): C++ walks each child's subtree as its own task on a
        // `WorkDispatcher`; the subtrees are independent reads.
        let mut added = Vec::new();
        added_subtree(root, |p| index.children(p), |p| self.prim(p).ty, &mut added);
        self.observers.send_added(self, &added);
    }

    /// Removes every entry of `index`, at whichever roots it was added, and
    /// stops observing it. The prims of each are walked from its root: one
    /// the merge still holds is notified added (and its children in `index`
    /// walked), one it does not removed.
    pub fn remove_input_scene(&self, index: &SceneIndexHandle) {
        let (removed, kept): (Vec<Rc<Input>>, Vec<Rc<Input>>) = self
            .inputs
            .take()
            .into_iter()
            .partition(|i| Rc::ptr_eq(&i.index, index));
        self.inputs.replace(kept);
        if removed.is_empty() {
            return;
        }
        let observer: Weak<dyn Observer> = self.me.clone();
        index.remove_observer(&observer);
        self.rebuild_table();
        if self.observers.is_empty() {
            return;
        }
        let mut visited = sdf::PathSet::default();
        let mut gone: Vec<Removed> = Vec::new();
        let mut held: Vec<Added> = Vec::new();
        // Every removed entry holds the same index: a path visited from one
        // root has the same children from another.
        for input in &removed {
            let mut queue = vec![input.root.clone()];
            while let Some(path) = queue.pop() {
                if !visited.insert(path.clone()) {
                    continue;
                }
                let prim = self.prim(&path);
                if prim.is_defined() {
                    queue.extend(input.index.children(&path));
                    held.push(Added { path, ty: prim.ty });
                } else {
                    gone.push(Removed { path });
                }
            }
        }
        self.observers.send_removed(self, &gone);
        self.observers.send_added(self, &held);
    }

    /// `_RebuildInputsPathTable`: the table built anew from the inputs.
    fn rebuild_table(&self) {
        let mut table = PathTable::default();
        for (at, input) in self.inputs.borrow().iter().enumerate() {
            table.at_root.entry(input.root.clone()).or_default().push(at);
            for ancestor in input.root.strict_ancestors() {
                table.under.entry(ancestor).or_default().push(at);
            }
        }
        self.table.replace(table);
    }

    /// Whether `path` is an input's root or a strict ancestor of one: a prim
    /// that exists whatever the inputs hold.
    fn is_root_or_ancestor(&self, path: &sdf::Path) -> bool {
        let table = self.table.borrow();
        table.at_root.contains_key(path) || table.under.contains_key(path)
    }

    /// The inputs whose root is `path` or one of its ancestors, strongest
    /// first.
    ///
    /// TODO(perf): collected so that no borrow is held while the inputs are
    /// read; a hot `prim()` pays the allocation.
    fn inputs_at(&self, path: &sdf::Path) -> Vec<Rc<Input>> {
        let inputs = self.inputs.borrow();
        if inputs.len() < SCAN_BELOW {
            return inputs.iter().filter(|i| path.has_prefix(&i.root)).cloned().collect();
        }
        let table = self.table.borrow();
        let mut found: Vec<usize> = path
            .ancestors()
            .filter_map(|ancestor| table.at_root.get(&ancestor))
            .flatten()
            .copied()
            .collect();
        found.sort_unstable();
        found.into_iter().map(|at| inputs[at].clone()).collect()
    }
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
        let mut ty = tf::Token::default();
        let mut data: Vec<ContainerHandle> = Vec::new();
        for input in self.inputs_at(path) {
            let prim = input.index.prim(path);
            if ty.as_str().is_empty() && !prim.ty.as_str().is_empty() {
                ty = prim.ty;
            }
            data.extend(prim.data);
        }
        let data = if data.is_empty() {
            self.is_root_or_ancestor(path).then(|| self.empty.clone())
        } else {
            Some(Overlay::handle(data))
        };
        Prim { ty, data }
    }

    /// The union of the inputs' children of `path` and of the intermediate
    /// prims implied by deeper input roots. `HdMergingSceneIndex` collects
    /// them in a hash set and gives no order; they are listed here in input
    /// order, each once, which is not part of the contract.
    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        let inputs = self.inputs_at(path);
        if let [only] = inputs.as_slice()
            && !self.table.borrow().under.contains_key(path)
        {
            // One input and no deeper root: its children as they are.
            return only.index.children(path);
        }
        let mut children: Vec<sdf::Path> = Vec::new();
        let mut seen = sdf::PathSet::default();
        for input in inputs {
            for child in input.index.children(path) {
                if seen.insert(child.clone()) {
                    children.push(child);
                }
            }
        }
        let all = self.inputs.borrow();
        if let Some(deeper) = self.table.borrow().under.get(path) {
            for &at in deeper {
                if let Some(child) = all[at].root.ancestors().find(|a| a.parent().as_ref() == Some(path))
                    && seen.insert(child.clone())
                {
                    children.push(child);
                }
            }
        }
        children
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.observers.remove(observer);
    }
}

impl Observer for MergingSceneIndex {
    /// Forwarded with each entry's merged type: the first non-empty type
    /// among the inputs whose root covers it (the empty type where none
    /// does).
    fn added(&self, sender: &dyn SceneIndex, entries: &[Added]) {
        if self.observers.is_empty() {
            return;
        }
        if self.inputs.borrow().len() < 2 {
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
    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        if self.observers.is_empty() {
            return;
        }
        if self.inputs.borrow().len() < 2 {
            self.observers.send_removed(self, entries);
            return;
        }
        let mut added = Vec::new();
        for entry in entries {
            if self.prim(&entry.path).is_defined() {
                added_subtree(
                    entry.path.clone(),
                    |p| self.children(p),
                    |p| self.prim(p).ty,
                    &mut added,
                );
            }
        }
        self.observers.send_removed(self, entries);
        self.observers.send_added(self, &added);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        if self.observers.is_empty() {
            return;
        }
        self.observers.send_dirtied(self, entries);
    }

    /// As removals and additions, unless no one observes the index, so that
    /// no subtree of the sender is walked for nothing.
    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        if self.observers.is_empty() {
            return;
        }
        renamed_as_removed_and_added(self, sender, entries);
    }
}

/// Whether `a` is the scene index `b` holds.
fn same(a: &dyn SceneIndex, b: &SceneIndexHandle) -> bool {
    ptr::addr_eq(a as *const dyn SceneIndex, Rc::as_ptr(b))
}

#[cfg(test)]
mod tests {
    use std::rc::{Rc, Weak};

    use openusd::{sdf, tf, vt};

    use super::MergingSceneIndex;
    use crate::hd::data_source::locate;
    use crate::hd::data_source::retained::{RetainedContainer, value};
    use crate::hd::locator::Locator;
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};
    use crate::hd::scene_index::{
        Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, RetainedSceneIndex, SceneIndex, SceneIndexHandle,
    };

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    fn prim(ty: &str, entries: &[(&str, i32)]) -> Prim {
        Prim::new(
            ty,
            RetainedContainer::new(entries.iter().map(|(n, v)| (*n, value(*v)))).into_handle(),
        )
    }

    fn read(index: &dyn SceneIndex, path: &str, name: &str) -> Option<vt::Value> {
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
            Some(vt::Value::Int(2)),
            "the element input is stronger"
        );
        assert_eq!(
            read(merged.as_ref(), "/world/elem", "fromScene"),
            Some(vt::Value::Int(1))
        );
        assert_eq!(
            read(merged.as_ref(), "/world/elem", "fromChunk"),
            Some(vt::Value::Int(2))
        );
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
                    ty: tf::Token::default()
                }),
                Notice::Added(Added {
                    path: p("/world/elem/geo"),
                    ty: tf::Token::from("mesh")
                }),
            ],
            "the root and what the input lists under it, not its ancestors"
        );
        assert_eq!(read(merged.as_ref(), "/world/elem", "shared"), Some(vt::Value::Int(2)));

        merged.remove_input_scene(&element_handle);
        assert_eq!(
            recorder.take(),
            [
                Notice::Removed(Removed {
                    path: p("/world/elem/geo")
                }),
                Notice::Added(Added {
                    path: p("/world/elem"),
                    ty: tf::Token::default()
                }),
            ]
        );
        assert!(!merged.prim(&p("/world/elem/geo")).is_defined());
        assert_eq!(
            read(merged.as_ref(), "/world/elem", "shared"),
            Some(vt::Value::Int(1)),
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
                ty: tf::Token::default()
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
                    ty: tf::Token::from("mesh")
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
                    ty: tf::Token::from("mesh")
                }),
                Notice::Added(Added {
                    path: p("/a/x"),
                    ty: tf::Token::from("mesh")
                }),
                Notice::Added(Added {
                    path: p("/b"),
                    ty: tf::Token::default()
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
                ty: tf::Token::default()
            })),
            "{notices:?}"
        );
        assert!(
            notices.contains(&Notice::Added(Added {
                path: p("/world/elem/geo"),
                ty: tf::Token::from("mesh")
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
                ty: tf::Token::from("mesh")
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

    fn sdf_root() -> sdf::Path {
        sdf::Path::abs_root()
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
        fn prim(&self, path: &sdf::Path) -> Prim {
            self.inner.prim(path)
        }

        fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
            self.inner.children(path)
        }

        fn add_observer(&self, observer: Weak<dyn Observer>) {
            self.observers.add(observer);
        }

        fn remove_observer(&self, observer: &Weak<dyn Observer>) {
            self.observers.remove(observer);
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
                    ty: tf::Token::from("mesh")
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
    fn remove_every_root() {
        let inner = RetainedSceneIndex::new();
        inner.add_prims([(p("/a"), prim("", &[])), (p("/b"), prim("", &[]))]);
        let other = RetainedSceneIndex::new();
        other.add_prims([(p("/c"), prim("", &[]))]);
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(inner.clone(), p("/a"));
        merged.add_input_scene(inner.clone(), p("/b"));
        merged.add_input_scene(other.clone(), p("/c"));
        let recorder = RecordingObserver::on(merged.as_ref());
        let handle: SceneIndexHandle = inner.clone();
        merged.remove_input_scene(&handle);
        let mut notices = recorder.take();
        notices.sort_by_key(|n| format!("{n:?}"));
        assert_eq!(
            notices,
            [
                Notice::Removed(Removed { path: p("/a") }),
                Notice::Removed(Removed { path: p("/b") }),
            ],
            "both of its roots, as HdMergingSceneIndex removes every entry"
        );
        assert!(!merged.prim(&p("/b")).is_defined());
        inner.dirty_prims([(p("/b"), Locator::parse("x").into())]);
        assert!(recorder.take().is_empty());
    }

    #[test]
    fn property_root_ignored() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), prim("", &[]))]);
        let other = RetainedSceneIndex::new();
        let merged = MergingSceneIndex::new();
        merged.add_input_scene(input.clone(), p("/a"));
        merged.add_input_scene(other.clone(), p("/a.b"));
        assert!(merged.children(&p("/a")).is_empty());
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
                ty: tf::Token::from(ty),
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
        assert_eq!(read(merged.as_ref(), "/", "startTimeCode"), Some(vt::Value::Int(1001)));
        let handle: SceneIndexHandle = strong;
        merged.remove_input_scene(&handle);
        assert!(root_added(&recorder.take()), "the root's data changed back");
        assert_eq!(read(merged.as_ref(), "/", "startTimeCode"), Some(vt::Value::Int(1)));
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
        assert_eq!(read(merged.as_ref(), "/r3/deep", "n"), Some(vt::Value::Int(100)));
        assert_eq!(read(merged.as_ref(), "/r5/deep", "n"), Some(vt::Value::Int(5)));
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
                    ty: tf::Token::from("mesh")
                }),
            ]
        );
    }
}
