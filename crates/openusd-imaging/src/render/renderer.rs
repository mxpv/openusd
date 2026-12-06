//! The controlled renderer, and tracking what updates cost.

use std::cell::Cell;
use std::rc::{Rc, Weak};

use crate::hd::data_source::ContainerHandle;
use crate::hd::renderer::Renderer;
use crate::hd::scene_index::{Added, Dirtied, Observer, Removed, Renamed, SceneIndex, SceneIndexHandle};
use crate::hdsi::prim_managing::{ManagedPrim, PrimFactory, PrimManagingObserver};
use crate::hdsi::{PrimTypeNoticeBatchingSceneIndex, PrimTypePriority};
use openusd::{sdf, tf};

use crate::render::capabilities::Capabilities;
use crate::render::control::ControlHandle;
use crate::render::types::{Invalidation, RenderError, RenderRequest};

/// A renderer the host controls: a [`Renderer`], so its plugin works with
/// [`create_renderer`](crate::hd::renderer::create_renderer), and its
/// `update` processes the terminal index's notices as before.
pub trait ControlledRenderer: Renderer {
    /// What the renderer can do. Answers without rendering.
    fn capabilities(&self) -> &Capabilities;

    /// The strongest invalidation the updates since the last
    /// [`render`](Self::render) caused. A render resets it to `None`.
    fn invalidation(&self) -> Invalidation;

    /// Starts rendering what the terminal index selects
    /// ([`RenderTargets`](crate::render::RenderTargets)), with `request`'s
    /// overrides, and returns before the first sample is done. While a
    /// render runs, it applies the current scene and request: keeping the
    /// samples after `None` or `Continue` when the renderer can, restarting
    /// otherwise. A paused render resumes. After `Recreate` it fails with
    /// [`RenderError::RecreateRequired`].
    fn render(&self, request: &RenderRequest) -> Result<(), RenderError>;

    /// The output scene index ([`OutputSceneIndex`](crate::render::OutputSceneIndex)).
    fn output(&self) -> SceneIndexHandle;

    /// The thread-safe control handle.
    fn control(&self) -> ControlHandle;

    /// Sends the output index's pending notices. `update` sends them too.
    fn poll(&self);

    /// Runs the command `command`, declared in the capabilities, with
    /// `args`.
    fn invoke(&self, command: &tf::Token, args: Option<ContainerHandle>) -> Result<(), RenderError> {
        let _ = args;
        Err(RenderError::UnknownCommand(command.clone()))
    }
}

/// One notice a flush sent, as a classifier sees it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TrackedNotice {
    Added(Added),
    Removed(Removed),
    Dirtied(Dirtied),
    Renamed(Renamed),
}

/// The default classification: any notice restarts the image.
pub fn restart_on_any_notice(_: &TrackedNotice) -> Invalidation {
    Invalidation::Restart
}

type Classifier = Box<dyn Fn(&TrackedNotice) -> Invalidation>;

/// Notice batching and prim managing over a terminal index, as hdPrman
/// composes them (`HdsiPrimTypeNoticeBatchingSceneIndex` and
/// `HdsiPrimManagingSceneIndexObserver`, flushed in `Update`), recording
/// what each update costs.
///
/// Each [`update`](Renderer::update) flushes the batching; every notice the
/// flush sends is classified, and the strongest answer since the last
/// [`reset`](Self::reset) is the [`invalidation`](Self::invalidation). A
/// flush that sends nothing leaves it unchanged.
pub struct InvalidationTracker {
    batching: Rc<PrimTypeNoticeBatchingSceneIndex>,
    observer: Rc<PrimManagingObserver>,
    classifying: Rc<Classifying>,
}

struct Classifying {
    classify: Classifier,
    strongest: Cell<Invalidation>,
    /// The strongest cost of the last flush's notices, `None` without any.
    last: Cell<Option<Invalidation>>,
}

impl Classifying {
    fn record(&self, notice: TrackedNotice) {
        let cost = (self.classify)(&notice);
        self.strongest.set(self.strongest.get().max(cost));
        self.last.set(Some(self.last.get().map_or(cost, |last| last.max(cost))));
    }
}

impl Observer for Classifying {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        for e in entries {
            self.record(TrackedNotice::Added(e.clone()));
        }
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        for e in entries {
            self.record(TrackedNotice::Removed(e.clone()));
        }
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        for e in entries {
            self.record(TrackedNotice::Dirtied(e.clone()));
        }
    }

    fn renamed(&self, _: &dyn SceneIndex, entries: &[Renamed]) {
        for e in entries {
            self.record(TrackedNotice::Renamed(e.clone()));
        }
    }
}

impl InvalidationTracker {
    /// A tracker over `terminal`, batching notices by `priority`, making
    /// managed prims with `factory` (none without one), and classifying each
    /// flushed notice with `classify`
    /// ([`restart_on_any_notice`] for the default).
    pub fn new(
        terminal: SceneIndexHandle,
        priority: Option<Rc<dyn PrimTypePriority>>,
        factory: Option<Rc<dyn PrimFactory>>,
        classify: impl Fn(&TrackedNotice) -> Invalidation + 'static,
    ) -> Self {
        let batching = PrimTypeNoticeBatchingSceneIndex::new(terminal, priority);
        let observer = PrimManagingObserver::new(batching.clone(), factory);
        let classifying = Rc::new(Classifying {
            classify: Box::new(classify),
            strongest: Cell::new(Invalidation::None),
            last: Cell::new(None),
        });
        let weak: Weak<dyn Observer> = Rc::downgrade(&(classifying.clone() as Rc<dyn Observer>));
        batching.add_observer(weak);
        Self {
            batching,
            observer,
            classifying,
        }
    }

    /// The strongest invalidation since the last reset.
    pub fn invalidation(&self) -> Invalidation {
        self.classifying.strongest.get()
    }

    /// The strongest cost of the notices the last [`update`](Renderer::update)
    /// flushed, `None` when it flushed none: what that update alone did.
    pub fn last_update(&self) -> Option<Invalidation> {
        self.classifying.last.get()
    }

    /// Forgets the invalidation recorded: a render started.
    pub fn reset(&self) {
        self.classifying.strongest.set(Invalidation::None);
    }

    /// The observer holding the managed prims.
    pub fn observer(&self) -> &Rc<PrimManagingObserver> {
        &self.observer
    }

    /// The managed prim at `path`, if any.
    pub fn prim(&self, path: &sdf::Path) -> Option<Rc<dyn ManagedPrim>> {
        self.observer.prim(path)
    }
}

impl Renderer for InvalidationTracker {
    fn update(&self) {
        self.classifying.last.set(None);
        self.batching.flush();
    }
}

#[cfg(test)]
mod tests {
    use crate::usd_imaging::{StageSceneIndex, chain};
    use openusd::usd;

    use super::*;

    fn stage_builder() -> usd::StageBuilder {
        usd::Stage::builder().schema_registry(openusd_schemas::schema_registry())
    }

    #[test]
    fn notice_then_dirtied_mesh() {
        let stage = stage_builder().in_memory("scene.usda").unwrap();
        stage.define_typed_prim("/geo", "Mesh").unwrap();
        let stage_index = StageSceneIndex::new();
        stage_index.set_stage(stage.clone());
        let tracker = InvalidationTracker::new(chain::standard(stage_index.clone()), None, None, restart_on_any_notice);

        // The first update adds every prim; a render then resets.
        tracker.update();
        tracker.reset();
        tracker.update();
        assert_eq!(tracker.invalidation(), Invalidation::None);

        stage.attribute("/geo.doubleSided").unwrap().set(true).unwrap();
        stage_index.apply_pending_updates();
        assert_eq!(tracker.invalidation(), Invalidation::None, "held until the update");
        tracker.update();
        assert_eq!(tracker.invalidation(), Invalidation::Restart);
        assert_eq!(tracker.last_update(), Some(Invalidation::Restart));
        tracker.update();
        assert_eq!(tracker.last_update(), None, "the next update flushed nothing");
        assert_eq!(tracker.invalidation(), Invalidation::Restart, "held until a render");
    }

    #[test]
    fn the_strongest_classification_wins() {
        let stage = stage_builder().in_memory("scene.usda").unwrap();
        stage.define_typed_prim("/a", "Mesh").unwrap();
        stage.define_typed_prim("/b", "Mesh").unwrap();
        let stage_index = StageSceneIndex::new();
        stage_index.set_stage(stage.clone());
        let tracker = InvalidationTracker::new(
            chain::standard(stage_index.clone()),
            None,
            None,
            |notice| match notice {
                TrackedNotice::Dirtied(d) if d.path.as_str() == "/a" => Invalidation::Continue,
                TrackedNotice::Dirtied(_) => Invalidation::Restart,
                _ => Invalidation::None,
            },
        );
        tracker.update();
        stage.attribute("/a.doubleSided").unwrap().set(true).unwrap();
        stage_index.apply_pending_updates();
        tracker.update();
        assert_eq!(tracker.invalidation(), Invalidation::Continue);
        stage.attribute("/b.doubleSided").unwrap().set(true).unwrap();
        stage_index.apply_pending_updates();
        tracker.update();
        assert_eq!(tracker.invalidation(), Invalidation::Restart);
    }
}
