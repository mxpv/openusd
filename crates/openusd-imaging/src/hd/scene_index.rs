//! The scene index contract: prims, children and observers of added,
//! removed, dirtied and renamed prims, as `HdSceneIndexBase`.

use std::cell::RefCell;
use std::collections::hash_map::Entry;
use std::fmt;
use std::rc::{Rc, Weak};

use openusd::{sdf, tf};

use crate::hd::data_source::ContainerHandle;
use crate::hd::data_source::retained::RetainedContainer;
use crate::hd::locator::LocatorSet;

/// A prim of a scene index: its type and its data (`HdSceneIndexPrim`).
///
/// The default prim is the one answered where nothing is.
#[derive(Clone, Default)]
pub struct Prim {
    /// The prim type token (`mesh`, `camera`, ...), empty for a prim with no
    /// Hydra type.
    pub ty: tf::Token,
    /// The prim's data, `None` when nothing is at the path.
    pub data: Option<ContainerHandle>,
}

impl Prim {
    /// A defined prim.
    pub fn new(ty: impl Into<tf::Token>, data: ContainerHandle) -> Self {
        Self {
            ty: ty.into(),
            data: Some(data),
        }
    }

    /// Whether a prim is at the path.
    pub fn is_defined(&self) -> bool {
        self.data.is_some()
    }
}

impl fmt::Debug for Prim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Prim")
            .field("ty", &self.ty)
            .field("defined", &self.is_defined())
            .finish()
    }
}

/// A prim added, or resynced, with its type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Added {
    /// The prim added.
    pub path: sdf::Path,
    /// Its prim type.
    pub ty: tf::Token,
}

/// A prim removed, with everything beneath it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Removed {
    /// The root of the subtree removed.
    pub path: sdf::Path,
}

/// A prim whose data changed, for the locators it changed at. It does not
/// imply anything about the prim's descendants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dirtied {
    /// The prim dirtied.
    pub path: sdf::Path,
    /// The data that changed.
    pub locators: LocatorSet,
}

/// A prim moved to another path, with everything beneath it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Renamed {
    /// The path the subtree had.
    pub old: sdf::Path,
    /// The path it has now.
    pub new: sdf::Path,
}

/// An observer of a scene index (`HdSceneIndexObserver`). Each call carries
/// a batch, and the index already reflects the change when it is called.
pub trait Observer {
    /// Prims were added or resynced (`PrimsAdded`).
    fn added(&self, sender: &dyn SceneIndex, entries: &[Added]);
    /// Subtrees were removed (`PrimsRemoved`).
    fn removed(&self, sender: &dyn SceneIndex, entries: &[Removed]);
    /// Prims' data changed (`PrimsDirtied`).
    fn dirtied(&self, sender: &dyn SceneIndex, entries: &[Dirtied]);
    /// Subtrees moved (`PrimsRenamed`).
    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]);
}

/// A scene index (`HdSceneIndexBase`).
pub trait SceneIndex {
    /// The prim at `path`, undefined when nothing is there.
    fn prim(&self, path: &sdf::Path) -> Prim;
    /// The paths of `path`'s children, in a stable order.
    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path>;
    /// Registers `observer`, held weakly: it stops receiving notices once
    /// dropped. It receives only the notices sent after it registers.
    fn add_observer(&self, observer: Weak<dyn Observer>);
    /// Unregisters `observer` (C++ `RemoveObserver`): it receives no notice
    /// sent after.
    fn remove_observer(&self, observer: &Weak<dyn Observer>);
}

/// A shared scene index handle.
pub type SceneIndexHandle = Rc<dyn SceneIndex>;

/// The observers of one scene index, and the sending of notices to them.
///
/// Sending copies the list first, so an observer may query the sender, or
/// register another observer, from inside its callback.
#[derive(Default)]
pub struct Observers(RefCell<Vec<Weak<dyn Observer>>>);

impl Observers {
    /// Registers `observer`, once however often it is added.
    pub fn add(&self, observer: Weak<dyn Observer>) {
        let mut list = self.0.borrow_mut();
        if !list.iter().any(|o| Weak::ptr_eq(o, &observer)) {
            list.push(observer);
        }
    }

    /// Drops `observer` from the list.
    pub fn remove(&self, observer: &Weak<dyn Observer>) {
        self.0.borrow_mut().retain(|o| !Weak::ptr_eq(o, observer));
    }

    fn live(&self) -> Vec<Rc<dyn Observer>> {
        let mut list = self.0.borrow_mut();
        list.retain(|o| o.strong_count() > 0);
        list.iter().filter_map(Weak::upgrade).collect()
    }

    /// Whether no live observer is registered.
    pub fn is_empty(&self) -> bool {
        self.0.borrow().iter().all(|o| o.strong_count() == 0)
    }

    /// Sends `entries` to every live observer as added, unless empty.
    pub fn send_added(&self, sender: &dyn SceneIndex, entries: &[Added]) {
        self.send(entries, |o| o.added(sender, entries));
    }

    /// Sends `entries` to every live observer as removed, unless empty.
    pub fn send_removed(&self, sender: &dyn SceneIndex, entries: &[Removed]) {
        self.send(entries, |o| o.removed(sender, entries));
    }

    /// Sends `entries` to every live observer as dirtied, unless empty.
    pub fn send_dirtied(&self, sender: &dyn SceneIndex, entries: &[Dirtied]) {
        self.send(entries, |o| o.dirtied(sender, entries));
    }

    /// Sends `entries` to every live observer as renamed, unless empty.
    pub fn send_renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        self.send(entries, |o| o.renamed(sender, entries));
    }

    /// Calls `notify` on every live observer, unless `entries` is empty.
    fn send<T>(&self, entries: &[T], notify: impl Fn(&dyn Observer)) {
        if !entries.is_empty() {
            for o in self.live() {
                notify(o.as_ref());
            }
        }
    }
}

/// A scene index whose prims are added, removed and dirtied by hand
/// (`HdRetainedSceneIndex`), for tests and as the input of filters.
///
/// Adding a prim makes its missing ancestors present, with no type and an
/// empty container, and lists it among their children, as Hydra's retained
/// scene index does.
#[derive(Default)]
pub struct RetainedSceneIndex {
    prims: RefCell<Retained>,
    observers: Observers,
}

/// The prims, each with data, and each prim's children in the order they
/// were linked. Children are listed newest first: Hydra's `SdfPathTable`
/// links a new child in front of its siblings.
struct Retained {
    prims: sdf::PathMap<Prim>,
    children: sdf::PathMap<Vec<sdf::Path>>,
    /// The data of a prim held without any, shared as Hydra shares one.
    empty: ContainerHandle,
}

impl Default for Retained {
    fn default() -> Self {
        Self {
            prims: sdf::PathMap::default(),
            children: sdf::PathMap::default(),
            empty: RetainedContainer::default().into_handle(),
        }
    }
}

impl Retained {
    /// Holds `prim` at `path`, linked to its parent when the path is new.
    /// `None` keeps what an existing path holds, and holds a new one with
    /// no type and the empty container.
    fn hold(&mut self, path: sdf::Path, prim: Option<Prim>) {
        let empty = &self.empty;
        let filled = |prim: Prim| Prim {
            data: Some(prim.data.unwrap_or_else(|| empty.clone())),
            ty: prim.ty,
        };
        match self.prims.entry(path) {
            Entry::Occupied(mut held) => {
                if let Some(prim) = prim {
                    held.insert(filled(prim));
                }
            }
            Entry::Vacant(slot) => {
                if let Some(parent) = slot.key().parent() {
                    self.children.entry(parent).or_default().push(slot.key().clone());
                }
                slot.insert(filled(prim.unwrap_or_default()));
            }
        }
    }

    /// Unlinks each of `paths` from its parent, one pass over each parent's
    /// children.
    fn unlink(&mut self, paths: &sdf::PathSet) {
        let parents: sdf::PathSet = paths.iter().filter_map(sdf::Path::parent).collect();
        for parent in parents {
            if let Some(siblings) = self.children.get_mut(&parent) {
                siblings.retain(|sibling| !paths.contains(sibling));
            }
        }
    }

    /// Drops `path` and its subtree, which the caller has unlinked.
    fn drop_subtree(&mut self, path: &sdf::Path) {
        let mut stack = vec![path.clone()];
        while let Some(next) = stack.pop() {
            self.prims.remove(&next);
            stack.extend(self.children.remove(&next).into_iter().flatten());
        }
    }
}

impl RetainedSceneIndex {
    /// An empty retained scene index.
    pub fn new() -> Rc<Self> {
        Rc::new(Self::default())
    }

    /// Adds (or replaces) prims, and notifies them added. A prim added with
    /// no data is held as an empty container, as Hydra holds it.
    pub fn add_prims(&self, prims: impl IntoIterator<Item = (sdf::Path, Prim)>) {
        // Read the caller's prims first: producing one may read this index.
        let prims: Vec<(sdf::Path, Prim)> = prims.into_iter().collect();
        let mut added = Vec::with_capacity(prims.len());
        {
            let mut retained = self.prims.borrow_mut();
            for (path, prim) in prims {
                // A held path's ancestors are all held: the walk up stops at
                // the first one held.
                for ancestor in path.strict_ancestors() {
                    if retained.prims.contains_key(&ancestor) {
                        break;
                    }
                    retained.hold(ancestor, None);
                }
                added.push(Added {
                    path: path.clone(),
                    ty: prim.ty.clone(),
                });
                retained.hold(path, Some(prim));
            }
        }
        self.observers.send_added(self, &added);
    }

    /// Removes prims with their subtrees, and notifies them removed.
    pub fn remove_prims(&self, paths: impl IntoIterator<Item = sdf::Path>) {
        let removed: Vec<Removed> = paths.into_iter().map(|path| Removed { path }).collect();
        {
            let mut retained = self.prims.borrow_mut();
            retained.unlink(&removed.iter().map(|r| r.path.clone()).collect());
            for entry in &removed {
                retained.drop_subtree(&entry.path);
            }
        }
        self.observers.send_removed(self, &removed);
    }

    /// Notifies prims dirtied, after the caller has changed what their data
    /// sources answer. An entry for a path this index does not hold is
    /// dropped. One batch can then be sent to several indices.
    pub fn dirty_prims(&self, entries: impl IntoIterator<Item = (sdf::Path, LocatorSet)>) {
        // Read the caller's entries first: producing one may edit this index.
        let mut dirtied: Vec<Dirtied> = entries
            .into_iter()
            .map(|(path, locators)| Dirtied { path, locators })
            .collect();
        {
            let retained = self.prims.borrow();
            dirtied.retain(|entry| retained.prims.contains_key(&entry.path));
        }
        self.observers.send_dirtied(self, &dirtied);
    }
}

impl SceneIndex for RetainedSceneIndex {
    /// The prim held at `path`. A path held with no data, such as an
    /// ancestor made present by adding a descendant, answers an empty
    /// container.
    fn prim(&self, path: &sdf::Path) -> Prim {
        self.prims.borrow().prims.get(path).cloned().unwrap_or_default()
    }

    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        let retained = self.prims.borrow();
        let linked = retained.children.get(path).into_iter().flatten();
        linked.rev().cloned().collect()
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.observers.remove(observer);
    }
}

/// Passes renames to `observer` as removals of the old paths, then
/// additions of every prim at and under the new paths in `sender`, defined
/// or not (`HdSceneIndexObserver::ConvertPrimsRenamedToRemovedAndAdded`). A
/// rename to the same path is dropped.
pub fn renamed_as_removed_and_added(observer: &dyn Observer, sender: &dyn SceneIndex, entries: &[Renamed]) {
    let mut removed = Vec::new();
    let mut added = Vec::new();
    for entry in entries.iter().filter(|e| e.old != e.new) {
        removed.push(Removed {
            path: entry.old.clone(),
        });
        added_subtree(
            entry.new.clone(),
            |p| sender.children(p),
            |p| sender.prim(p).ty,
            &mut added,
        );
    }
    observer.removed(sender, &removed);
    observer.added(sender, &added);
}

/// Appends an addition for `root` and for every prim below it, depth-first
/// in child order: `children` lists a prim's children, and `ty` gives each
/// prim's type.
pub(crate) fn added_subtree(
    root: sdf::Path,
    children: impl Fn(&sdf::Path) -> Vec<sdf::Path>,
    ty: impl Fn(&sdf::Path) -> tf::Token,
    out: &mut Vec<Added>,
) {
    let mut stack = vec![root];
    while let Some(path) = stack.pop() {
        stack.extend(children(&path).into_iter().rev());
        let ty = ty(&path);
        out.push(Added { path, ty });
    }
}

/// `root` and every path under it in `index`, parents first, each prim's
/// children in their listed order (`HdSceneIndexPrimView`).
pub fn prim_view<'a>(index: &'a dyn SceneIndex, root: &sdf::Path) -> PrimView<'a> {
    PrimView {
        index,
        stack: vec![root.clone()],
        last: None,
    }
}

/// The walk [`prim_view`] gives (`HdSceneIndexPrimView`). A path's children
/// are listed when the walk moves past it.
pub struct PrimView<'a> {
    index: &'a dyn SceneIndex,
    stack: Vec<sdf::Path>,
    /// The path last given, whose children are not listed yet.
    last: Option<sdf::Path>,
}

impl PrimView<'_> {
    /// Leaves out the descendants of the path last given
    /// (`SkipDescendants`).
    pub fn skip_descendants(&mut self) {
        self.last = None;
    }
}

impl Iterator for PrimView<'_> {
    type Item = sdf::Path;

    fn next(&mut self) -> Option<sdf::Path> {
        if let Some(last) = self.last.take() {
            self.stack.extend(self.index.children(&last).into_iter().rev());
        }
        let path = self.stack.pop()?;
        self.last = Some(path.clone());
        Some(path)
    }
}

/// The paths at or under `root` among `from_root`, the keys of a path-keyed
/// `BTreeMap` or `BTreeSet` from `root` on. Paths are ordered by their
/// text. The subtree therefore comes first, mixed with siblings whose names
/// extend `root`'s.
pub(crate) fn paths_under<'a>(from_root: impl Iterator<Item = &'a sdf::Path>, root: &sdf::Path) -> Vec<sdf::Path> {
    from_root
        .take_while(|p| p.as_str().starts_with(root.as_str()))
        .filter(|p| p.has_prefix(root))
        .cloned()
        .collect()
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::hd::data_source::retained::value;
    use crate::hd::locator::Locator;

    /// One notice, as an observer received it.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) enum Notice {
        Added(Added),
        Removed(Removed),
        Dirtied(Dirtied),
        Renamed(Renamed),
    }

    /// An observer that records every notice in order, for the tests of a
    /// scene index or of what it feeds.
    #[derive(Default)]
    pub(crate) struct RecordingObserver(RefCell<Vec<Notice>>);

    impl RecordingObserver {
        /// A recording observer registered on `index`. Keep the returned
        /// handle alive for as long as it should record.
        pub(crate) fn on(index: &dyn SceneIndex) -> Rc<Self> {
            let recorder = Rc::new(Self::default());
            let weak: Weak<dyn Observer> = Rc::downgrade(&(recorder.clone() as Rc<dyn Observer>));
            index.add_observer(weak);
            recorder
        }

        /// The notices recorded since the last call, which are cleared.
        pub(crate) fn take(&self) -> Vec<Notice> {
            self.0.take()
        }
    }

    impl Observer for RecordingObserver {
        fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
            self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Added));
        }

        fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
            self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Removed));
        }

        fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
            self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Dirtied));
        }

        fn renamed(&self, _: &dyn SceneIndex, entries: &[Renamed]) {
            self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Renamed));
        }
    }

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    fn mesh() -> Prim {
        Prim::new(
            "mesh",
            RetainedContainer::new([("radius", value(1.0f64))]).into_handle(),
        )
    }

    #[test]
    fn prims_and_children() {
        let index = RetainedSceneIndex::new();
        index.add_prims([
            (p("/world/geo"), mesh()),
            (
                p("/world/cam"),
                Prim::new("camera", RetainedContainer::default().into_handle()),
            ),
        ]);
        let geo = index.prim(&p("/world/geo"));
        assert_eq!(geo.ty, "mesh");
        assert!(geo.is_defined());
        assert!(!index.prim(&p("/nowhere")).is_defined());
        assert_eq!(index.children(&p("/world")), [p("/world/cam"), p("/world/geo")]);
        assert_eq!(index.children(&sdf::Path::abs_root()), [p("/world")]);
        let world = index.prim(&p("/world"));
        assert!(world.ty.is_empty(), "an implied ancestor has no type");
        assert!(
            world.data.is_some_and(|data| data.names().is_empty()),
            "an implied ancestor answers an empty container"
        );
    }

    #[test]
    fn prim_view_skips() {
        let index = RetainedSceneIndex::new();
        index.add_prims([(p("/a/b/c"), mesh()), (p("/d"), mesh())]);
        let all: Vec<sdf::Path> = prim_view(index.as_ref(), &p("/a")).collect();
        assert_eq!(all, [p("/a"), p("/a/b"), p("/a/b/c")]);
        // Skipping at `/a/b` never lists its children.
        let mut view = prim_view(index.as_ref(), &sdf::Path::abs_root());
        let mut seen = Vec::new();
        while let Some(path) = view.next() {
            if path == p("/a/b") {
                view.skip_descendants();
            }
            seen.push(path);
        }
        assert_eq!(seen, [sdf::Path::abs_root(), p("/d"), p("/a"), p("/a/b")]);
    }

    #[test]
    fn children_newest_first() {
        let index = RetainedSceneIndex::new();
        index.add_prims([(p("/a"), mesh()), (p("/b"), mesh())]);
        assert_eq!(index.children(&sdf::Path::abs_root()), [p("/b"), p("/a")]);
        index.add_prims([(p("/a"), mesh())]);
        assert_eq!(
            index.children(&sdf::Path::abs_root()),
            [p("/b"), p("/a")],
            "replacing a prim keeps its place"
        );
    }

    #[test]
    fn removal_covers_subtree() {
        let index = RetainedSceneIndex::new();
        index.add_prims([
            (p("/world/a"), mesh()),
            (p("/world/a/b"), mesh()),
            (p("/world/c"), mesh()),
        ]);
        let recorder = RecordingObserver::on(index.as_ref());
        index.remove_prims([p("/world/a")]);
        assert_eq!(recorder.take(), [Notice::Removed(Removed { path: p("/world/a") })]);
        assert!(!index.prim(&p("/world/a")).is_defined());
        assert!(!index.prim(&p("/world/a/b")).is_defined());
        assert!(index.prim(&p("/world/c")).is_defined());
        assert_eq!(index.children(&p("/world")), [p("/world/c")]);
        assert!(index.children(&p("/world/a")).is_empty());
        // Added again, the subtree lists only what is added.
        index.add_prims([(p("/world/a"), mesh())]);
        assert_eq!(index.children(&p("/world")), [p("/world/a"), p("/world/c")]);
        assert!(index.children(&p("/world/a")).is_empty());
        index.remove_prims([sdf::Path::abs_root()]);
        assert!(index.children(&sdf::Path::abs_root()).is_empty());
    }

    #[test]
    fn dirty_entry_local() {
        let index = RetainedSceneIndex::new();
        index.add_prims([(p("/world"), mesh()), (p("/world/a"), mesh())]);
        let recorder = RecordingObserver::on(index.as_ref());
        index.dirty_prims([(p("/world"), LocatorSet::from(Locator::parse("xform")))]);
        assert_eq!(
            recorder.take(),
            [Notice::Dirtied(Dirtied {
                path: p("/world"),
                locators: LocatorSet::from(Locator::parse("xform")),
            })]
        );
    }

    #[test]
    fn dirty_unheld_dropped() {
        let index = RetainedSceneIndex::new();
        index.add_prims([(p("/world/a"), mesh())]);
        index.remove_prims([p("/world/a")]);
        let recorder = RecordingObserver::on(index.as_ref());
        index.dirty_prims([
            (p("/world/a"), LocatorSet::universal()),
            (p("/elsewhere"), LocatorSet::universal()),
        ]);
        assert!(recorder.take().is_empty());
    }

    #[test]
    fn observer_later_notices() {
        let index = RetainedSceneIndex::new();
        index.add_prims([(p("/a"), mesh())]);
        let recorder = RecordingObserver::on(index.as_ref());
        assert!(recorder.take().is_empty());
        index.add_prims([(p("/b"), mesh())]);
        assert_eq!(
            recorder.take(),
            [Notice::Added(Added {
                path: p("/b"),
                ty: tf::Token::from("mesh"),
            })]
        );
    }

    #[test]
    fn dropped_observer_skipped() {
        let index = RetainedSceneIndex::new();
        let recorder = RecordingObserver::on(index.as_ref());
        drop(recorder);
        index.add_prims([(p("/a"), mesh())]);
        assert!(index.observers.is_empty());
    }

    #[test]
    fn rename_as_remove_add() {
        let index = RetainedSceneIndex::new();
        index.add_prims([(p("/a"), mesh()), (p("/a/b"), mesh()), (p("/a/c"), mesh())]);
        let recorder = RecordingObserver::on(index.as_ref());
        let renames = [
            Renamed {
                old: p("/x"),
                new: p("/a"),
            },
            Renamed {
                old: p("/a"),
                new: p("/a"),
            },
        ];
        renamed_as_removed_and_added(recorder.as_ref(), index.as_ref(), &renames);
        let added = |path| {
            Notice::Added(Added {
                path: p(path),
                ty: tf::Token::from("mesh"),
            })
        };
        assert_eq!(
            recorder.take(),
            [
                Notice::Removed(Removed { path: p("/x") }),
                added("/a"),
                added("/a/c"),
                added("/a/b"),
            ]
        );
    }

    /// An observer that queries its sender from inside the callback.
    struct Querying(RefCell<Vec<bool>>);

    impl Observer for Querying {
        fn added(&self, sender: &dyn SceneIndex, entries: &[Added]) {
            for e in entries {
                self.0.borrow_mut().push(sender.prim(&e.path).is_defined());
            }
        }
        fn removed(&self, _: &dyn SceneIndex, _: &[Removed]) {}
        fn dirtied(&self, _: &dyn SceneIndex, _: &[Dirtied]) {}
        fn renamed(&self, _: &dyn SceneIndex, _: &[Renamed]) {}
    }

    #[test]
    fn observer_queries_sender() {
        let index = RetainedSceneIndex::new();
        let observer = Rc::new(Querying(RefCell::new(Vec::new())));
        let weak: Weak<dyn Observer> = Rc::downgrade(&(observer.clone() as Rc<dyn Observer>));
        index.add_observer(weak);
        index.add_prims([(p("/a"), mesh())]);
        assert_eq!(*observer.0.borrow(), [true]);
    }
}
