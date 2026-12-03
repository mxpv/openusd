//! A scene index observed as a set of managed prims, one per prim, made by
//! a prim factory, as `HdsiPrimManagingSceneIndexObserver`.
//!
//! The observer asks its factory for a managed prim for every prim the scene
//! index holds when the observer is made, and for every added entry (a
//! resync replaces the prim at its path; a factory answering `None` leaves
//! no prim there). Each dirtied entry reaches the managed prim at its path,
//! and a removed entry releases every managed prim at or under its path. A
//! renamed entry is a removal and an addition.
//!
//! This is what a Hydra 2.0 render delegate observes its terminal scene
//! index with (hdPrman's `renderDelegate.cpp` and `rileyPrimFactory.cpp`):
//! its managed prims create, update and release the renderer's objects.
//! [`PrimManagingRenderer`] puts the two together as hdPrman does. The scene
//! indices here stay on one thread, and so does the observer.

use std::any::Any;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use openusd::sdf;

use crate::hd::renderer::Renderer;
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Removed, Renamed, SceneIndex, SceneIndexHandle, paths_under, prim_view,
    renamed_as_removed_and_added,
};
use crate::hdsi::prim_type_notice_batching::{PrimTypeNoticeBatchingSceneIndex, PrimTypePriority};

/// A prim the observer manages (`PrimBase`). Releasing it (dropping the last
/// handle) is how it learns it was removed.
///
/// A managed prim is [`Any`]: a consumer recovers its own prim type through
/// [`PrimManagingObserver::typed_prim`].
pub trait ManagedPrim: Any {
    /// The prim's data changed at `entry.locators` (`Dirty`).
    fn dirty(&self, entry: &Dirtied, observer: &PrimManagingObserver);
}

/// Makes the managed prims (`PrimFactoryBase`).
pub trait PrimFactory {
    /// A managed prim for the added prim `entry`, `None` for a type the
    /// consumer does not manage (`CreatePrim`).
    fn create_prim(&self, entry: &Added, observer: &PrimManagingObserver) -> Option<Rc<dyn ManagedPrim>>;
}

/// An observer turning a scene index's prims into managed prims.
///
/// The prims are declared first. Dropping the observer releases them while
/// their factory and scene index are still alive, as C++ destroys them.
pub struct PrimManagingObserver {
    prims: RefCell<BTreeMap<sdf::Path, Rc<dyn ManagedPrim>>>,
    factory: Option<Rc<dyn PrimFactory>>,
    index: SceneIndexHandle,
}

impl PrimManagingObserver {
    /// An observer of `index` making its prims with `factory` (none without
    /// one), starting with every prim `index` holds now. Keep the returned
    /// handle alive for as long as it should observe.
    pub fn new(index: SceneIndexHandle, factory: Option<Rc<dyn PrimFactory>>) -> Rc<Self> {
        let observer = Rc::new(Self {
            index: index.clone(),
            factory,
            prims: RefCell::new(BTreeMap::new()),
        });
        let weak: Weak<dyn Observer> = Rc::downgrade(&(observer.clone() as Rc<dyn Observer>));
        index.add_observer(weak);
        if let Some(factory) = &observer.factory {
            for path in prim_view(index.as_ref(), &sdf::Path::abs_root()) {
                let ty = index.prim(&path).ty;
                if let Some(prim) = factory.create_prim(&Added { path: path.clone(), ty }, &observer) {
                    let replaced = observer.prims.borrow_mut().insert(path, prim);
                    // A prim the factory's own notices made is released
                    // here, outside the borrow.
                    drop(replaced);
                }
            }
        }
        observer
    }

    /// The observed scene index (`GetSceneIndex`).
    pub fn scene_index(&self) -> &SceneIndexHandle {
        &self.index
    }

    /// The managed prim at `path`, if any (`GetPrim`). Holding the handle
    /// keeps the prim alive past its removal.
    pub fn prim(&self, path: &sdf::Path) -> Option<Rc<dyn ManagedPrim>> {
        self.prims.borrow().get(path).cloned()
    }

    /// The managed prim at `path` as a `T`, `None` when there is none or it
    /// is of another type (`GetTypedPrim`).
    pub fn typed_prim<T: ManagedPrim>(&self, path: &sdf::Path) -> Option<Rc<T>> {
        let prim: Rc<dyn Any> = self.prim(path)?;
        prim.downcast().ok()
    }

    /// The paths of every managed prim, ordered by their text.
    pub fn paths(&self) -> Vec<sdf::Path> {
        self.prims.borrow().keys().cloned().collect()
    }
}

impl Observer for PrimManagingObserver {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        let Some(factory) = &self.factory else {
            return;
        };
        for entry in entries {
            let replaced = match factory.create_prim(entry, self) {
                Some(prim) => self.prims.borrow_mut().insert(entry.path.clone(), prim),
                // The prim's type after a resync is not managed.
                None => self.prims.borrow_mut().remove(&entry.path),
            };
            // The previous prim is released here, outside the borrow.
            drop(replaced);
        }
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        let mut released = Vec::new();
        {
            let mut prims = self.prims.borrow_mut();
            for entry in entries {
                for path in paths_under(prims.range(entry.path.clone()..).map(|(path, _)| path), &entry.path) {
                    released.extend(prims.remove(&path));
                }
            }
        }
        drop(released);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        for entry in entries {
            let prim = self.prims.borrow().get(&entry.path).cloned();
            if let Some(prim) = prim {
                prim.dirty(entry, self);
            }
        }
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

/// A renderer managing one prim per prim of its terminal index, as hdPrman
/// builds its own: the terminal index under a
/// [`PrimTypeNoticeBatchingSceneIndex`] with the renderer's priorities,
/// observed by a [`PrimManagingObserver`] with the renderer's factory.
///
/// Every notice is held until [`update`](Renderer::update), which flushes
/// the batching (hdPrman's `Update`). The batching index is empty until its
/// first flush, so that update makes every prim in priority order (say,
/// materials before the geometry bound to them).
///
/// As in hdPrman, the observer walks the still empty batching index when it
/// is made, so the factory is asked once, at creation, for the absolute root
/// with no type. A factory that declines untyped prims manages no prim
/// before the first update; one that accepts the root makes it at creation,
/// and the first update makes it again (the root's added entry).
pub struct PrimManagingRenderer {
    batching: Rc<PrimTypeNoticeBatchingSceneIndex>,
    observer: Rc<PrimManagingObserver>,
}

impl PrimManagingRenderer {
    /// A renderer over `terminal`, batching its notices by `priority` (all
    /// prim types alike without one) and making its prims with `factory`.
    pub fn new(
        terminal: SceneIndexHandle,
        priority: Option<Rc<dyn PrimTypePriority>>,
        factory: Rc<dyn PrimFactory>,
    ) -> Self {
        let batching = PrimTypeNoticeBatchingSceneIndex::new(terminal, priority);
        let observer = PrimManagingObserver::new(batching.clone(), Some(factory));
        Self { batching, observer }
    }

    /// The observer holding the managed prims.
    pub fn observer(&self) -> &Rc<PrimManagingObserver> {
        &self.observer
    }
}

impl Renderer for PrimManagingRenderer {
    fn update(&self) {
        self.batching.flush();
    }
}
