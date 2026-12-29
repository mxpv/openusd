//! Composed USD stage.
//!
//! A [`Stage`] opens a root layer, loads the layers its arcs reach as
//! composition first needs them, and provides composed access to the scene
//! graph by merging opinions across layers according to USD's [LIVERPS]
//! strength ordering:
//!
//! 1. **L**ocal opinions (root layer stack / sublayers) — strongest
//! 2. **I**nherit arcs
//! 3. **V**ariant set arcs
//! 4. **R**eference arcs
//! 5. **P**ayload arcs
//! 6. **S**pecialize arcs — weakest
//!
//! The strength ordering applies recursively within each composition context.
//! When building prim and property stacks:
//!
//! - Local opinions are evaluated first
//! - Inherit arcs follow
//! - Variant sets are applied next
//! - References are processed
//! - Payloads are composed
//! - Specialize arcs provide fallback values
//!
//! # Configuration
//!
//! Use [`StageBuilder`] to customize stage behavior before opening:
//!
//! - [`StageBuilder::resolver`] sets a custom
//!   [`ar::Resolver`](crate::ar::Resolver) for mapping asset paths to files.
//! - [`StageBuilder::variant_fallbacks`] provides a
//!   [`VariantFallbackMap`](crate::pcp::VariantFallbackMap) with preferred
//!   selections for variant sets that have no authored opinion.
//! - [`StageBuilder::load`] controls whether payload arcs are
//!   loaded during stage population.
//! - [`StageBuilder::mask`] limits the prim working set exposed by
//!   stage queries and traversal.
//!
//! [LIVERPS]: https://docs.nvidia.com/learn-openusd/latest/creating-composition-arcs/strength-ordering/what-is-liverps.html

mod author;
mod builder;
mod commit;
mod edit_target;
mod error;
mod layers;
mod load;
mod metadata;
mod mute;
mod query;
mod reload;
mod sinks;
mod traverse;

use std::cell::{Cell, RefCell};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::rc::{Rc, Weak};
use std::sync::Arc;

use crate::{Result, pcp, sdf, tf};

use super::SchemaRegistry;
use super::composition::StageComposition;
use super::interp::InterpolationType;
use super::sink::{Interests, StageSink, TxnObserver};

pub use builder::{StageBuilder, StageBuilderError};
pub(in crate::usd) use commit::Pin;
use commit::{Attribution, TxnTable};
pub(in crate::usd) use edit_target::TargetLayer;
pub use edit_target::{EditContext, EditTarget, EditTargetArc};
pub use error::{StageAuthoringError, TypeConflict};
pub use load::{InitialLoadSet, LoadPolicy};
use query::PrimTypeMemo;
pub use traverse::{ComposedStatus, PrimPredicate, PrimStatus};

/// Shared state behind a [`Stage`] handle.
///
/// Owns the loaded layer stack and the composed-scene state. Composition
/// indices are built lazily and cached in the [`IndexCache`](crate::pcp::IndexCache).
/// Reached through [`Stage`]'s [`Deref`]; every mutation
/// goes through a per-field cell so it works from any cloned handle.
///
/// `pub` only to satisfy the `Deref` impl on the public `Stage` (a private
/// `Target` would be an E0446 leak); the enclosing `stage` module is
/// private and this type is not re-exported, so it is not externally
/// nameable, and all its fields are private.
pub struct StageInner {
    /// The root layer. Declared ahead of `composition`, so it drops first and
    /// the sweep the graph runs as it drops frees the layer.
    root_layer: sdf::LayerHandle,
    /// The strongest session layer, if one was provided. Declared ahead of
    /// `composition` for the same reason as `root_layer`.
    session_layer: Option<sdf::LayerHandle>,
    /// The composed state — layer graph, composition cache, and the queue of
    /// edits awaiting a recompose — behind the operations that name which side
    /// of the pending drain each access sits on.
    composition: StageComposition,
    /// Initial payload loading behavior for this stage.
    initial_load_set: InitialLoadSet,
    /// The population epoch of the last completed prototype-discovery pass, or
    /// `None` when none has completed. Stage population is what fills the
    /// prototype registry, so a query addressing the `/__Prototype_N` namespace
    /// runs [`Stage::discover_prototypes`] whenever this no longer matches the
    /// cache's epoch. See [`Stage::resolve_prototype_path`].
    prototypes_discovered: Cell<Option<u64>>,
    /// Stage-level interpolation mode for time-sampled attributes
    /// (AOUSD §12.5). Defaults to [`InterpolationType::Linear`] per
    /// spec.
    interpolation: Cell<InterpolationType>,
    /// Where authored opinions land. Defaults to the root layer.
    edit_target: RefCell<EditTarget>,
    /// The layers of the targets the open [`EditContext`]s will restore,
    /// outermost first, which a layer reclamation keeps.
    saved_edit_targets: RefCell<Vec<TargetLayer>>,
    /// This stage's root layer stack identity (root + session + resolver
    /// identity). Computed once at open and stable for the stage's life — the
    /// root and session layers and the resolver never change after
    /// construction. Stamped onto stage-bound edit targets and read by the
    /// cross-stage guard, both without recomputing.
    layer_stack_id: pcp::LayerStackIdentifier,
    /// Installed stage-tier change sinks (C++ `UsdNotice` registrations,
    /// generalized), in installation order, fanned out after each recompose
    /// and on lifecycle changes. Empty by default, so the no-sink path
    /// allocates nothing extra.
    ///
    /// Held under a shared borrow for the duration of a fan-out, so a sink may
    /// re-author the stage, and may end any sink's
    /// [`Subscription`](crate::usd::Subscription), which marks it inactive at
    /// once; a sink stays in the list, hearing nothing, until the stage reaps
    /// it at a boundary
    /// ([`reap_sinks`](crate::usd::composition::CompositionHooks::reap_sinks)).
    sinks: RefCell<sdf::sink::Set<dyn StageSink, Installed>>,
    /// The id of the last group [`Stage::grouped`] opened.
    groups: Cell<u64>,
    /// How many active sinks there are, and how many ask for each part of a
    /// notice ([`StageSink::interests`]).
    listeners: Cell<Listeners>,
    /// Whether the sink set changed since the stage last caught up with it:
    /// a sink to reap, or prototype completion to switch.
    sinks_changed: Cell<bool>,
    /// The internal observers of transaction outcomes (see
    /// [`TxnObserver`]).
    observers: RefCell<sdf::sink::Set<dyn TxnObserver>>,
    /// The [`Attribution`] each stage-authored transaction publishes, keyed
    /// by its transaction id, read by the stage's recorder as the transaction
    /// prepares. A direct edit publishes none, and the drain resolves its
    /// provenance from local-layer membership.
    edit_attribution: TxnTable<Attribution>,
    /// The identity the stage's own commits carry as their origin, which
    /// tells them from edits made through a [`sdf::LayerHandle`] or by another
    /// stage.
    editor: sdf::EditorId,
    /// The schemas this stage resolves fallback values against. Pinned at open,
    /// so the definitions a prim reads never shift under it.
    schema_registry: Arc<SchemaRegistry>,
    /// Which prim is of which schema type, so a fallback read does not recompose
    /// `typeName` and `apiSchemas` every time. The registry holds the composed
    /// definitions themselves; this only remembers which one each path resolved
    /// to, and is dropped wholesale when composition moves on.
    prim_types: RefCell<PrimTypeMemo>,
    /// The site's `colorConfiguration` and `colorManagementSystem`, which
    /// the stage reports where its layers author neither (C++
    /// `UsdColorConfigFallbacks`).
    color_config_fallbacks: ColorConfigFallbacks,
}

/// What a stage keeps beside a sink installed on it ([`Stage::add_sink`]).
struct Installed {
    /// Whether the sink's [`Subscription`](crate::usd::Subscription) still
    /// lives, shared with it.
    active: Rc<Cell<bool>>,
    /// What the sink asks for ([`StageSink::interests`]), read once as it
    /// was installed.
    interests: Interests,
}

/// How many active sinks a stage has, and how many of them ask for each part
/// of a notice ([`StageSink::interests`]).
#[derive(Debug, Clone, Copy, Default)]
struct Listeners {
    /// The active sinks.
    sinks: usize,
    /// The active sinks asking for [`Interests::OBJECTS`].
    objects: usize,
    /// The active sinks asking for [`Interests::PROTOTYPES`]: the stage
    /// completes prototypes while there is one.
    prototypes: usize,
}

impl Listeners {
    /// Counts a sink asking for `interests` joining, or leaving.
    fn count(&mut self, interests: Interests, joining: bool) {
        let step = |count: &mut usize, asks: bool| match (asks, joining) {
            (false, _) => {}
            (true, true) => *count += 1,
            (true, false) => *count -= 1,
        };
        step(&mut self.sinks, true);
        step(&mut self.objects, interests.contains(Interests::OBJECTS));
        step(&mut self.prototypes, interests.contains(Interests::PROTOTYPES));
    }
}

/// The site's color configuration fallbacks a [`StageBuilder`] gives its
/// stage.
#[derive(Debug, Clone, Default)]
struct ColorConfigFallbacks {
    configuration: Option<sdf::AssetPath>,
    management_system: Option<tf::Token>,
}

/// A composed USD stage.
///
/// A cheap reference-counted handle to the shared `StageInner` (mirroring
/// C++ `UsdStageRefPtr`). Cloning bumps the refcount; the composed handles
/// ([`Prim`](super::Prim) and friends) hold a clone, so they can be stored
/// and outlive the call that produced them. Provides composed access to
/// prims, properties, and metadata.
///
/// Edits of the stage's layers are reconciled in snapshots: the edits queued
/// since the last drain are applied together, in commit order, and the prims
/// they dropped are composed again, or retired when they no longer exist,
/// before the next read or the end of the edit (C++ `UsdStage::_Recompose`).
/// The stage's sinks hear each transaction, then what settling the snapshot
/// found; what a read finds waits for the next drained edit, the next
/// mutation or [`flush`](Self::flush), since a read delivers nothing. An edit
/// committed by user code a layer load runs (a resolver, a file format)
/// leaves its prims to settle at the next drain, or as they are read.
///
/// A layer that no live layer stack, no prim still to settle and no cached
/// clip set uses is released as an edit, a mute or a load-rules change
/// ends, outside every read and delivery, unless it is the root or a
/// session layer, holds unsaved edits, has no file to read it from again,
/// or the edit target, an edit context or the undo history names it.
///
/// Inside an [`edit`](sdf::LayerHandle::edit) of a layer on the stage's
/// registry, which borrows the registry's layers whole, a composed read that
/// can fail returns [`sdf::LayerError::Busy`], one that folds a failure into
/// a default (such as [`default_prim`](Self::default_prim)) returns the
/// default, and one that cannot fail panics while an earlier edit is still
/// queued.
///
/// Composition runs user code: a resolver or a file format, reached while
/// layers are read and while their composition is rebuilt. A panic out of it
/// poisons the stage: the composition it left half-built cannot be finished.
/// A later composed read fails with [`pcp::QueryError::Poisoned`] (one that
/// folds a failure into a default returns the default), an accessor that
/// cannot fail panics, and the stage records, reconciles and delivers nothing
/// more: an edit of one of its layers still lands, unheard by it.
#[derive(Clone)]
pub struct Stage(Rc<StageInner>);

impl Stage {
    /// Drain the layer edits the stage's recorders queued and drive one
    /// composition recompose per snapshot, delivering each composed
    /// [`CommittedChange`](super::CommittedChange) to the stage sinks. The
    /// deferred counterpart to a layer commit: a recorder queues the edit as
    /// the commit lands, with the layers borrowed, and this runs once they are
    /// released — after each authoring call, and before any composed read.
    ///
    /// The public re-entry boundary for reconciliation; the drain itself, and
    /// the quiescence rule it runs under, belong to
    /// [`StageComposition`].
    pub(crate) fn process_pending(&self) {
        self.composition.process_pending(self);
    }

    /// Ends an edit of the stage at a boundary
    /// ([`StageComposition::end_edit`]): for a change outside the layers
    /// that leaves layers unused, the recorded history letting one go.
    pub(super) fn end_edit(&self) {
        self.composition.end_edit(self);
    }

    /// Runs `replay`, edits that undo one step, holding layer reclaims until
    /// it returns, then ends at a boundary.
    pub(super) fn holding_reclaims<T>(&self, replay: impl FnOnce() -> T) -> T {
        let result = {
            let _held = self.composition.hold_reclaims();
            replay()
        };
        self.composition.end_edit(self);
        result
    }

    /// [`process_pending`](Self::process_pending) for a fallible read (see
    /// [`StageComposition::settle`]).
    pub(crate) fn settle(&self) -> Result<(), pcp::QueryError> {
        self.composition.settle(self)
    }

    /// Calls `deliver` with each active sink whose interests include
    /// `asking` in turn, until one poisons the stage: a poisoned stage
    /// delivers nothing more. A sink whose subscription ends during the
    /// fan-out, its own or an earlier sink's doing, is skipped from then on.
    fn each_sink(&self, asking: Interests, deliver: impl FnMut(&dyn StageSink)) {
        self.each_sink_from(&Cell::new(0), asking, deliver);
    }

    /// [`each_sink`](Self::each_sink) from the sink `next` names on
    /// ([`sdf::sink::Set::iter_from`]).
    fn each_sink_from(&self, next: &Cell<u64>, asking: Interests, mut deliver: impl FnMut(&dyn StageSink)) {
        if self.composition.is_poisoned() {
            return;
        }
        for (installed, sink) in self.sinks.borrow().iter_from(next) {
            if installed.active.get() && installed.interests.contains(asking) {
                deliver(sink);
                if self.composition.is_poisoned() {
                    return;
                }
            }
        }
    }
}

/// Two handles are equal when they share one stage instance, as C++
/// `UsdStageRefPtr`s compare by pointer. Two stages that compose the same
/// content are still different stages.
impl PartialEq for Stage {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Stage {}

/// Hashes the stage instance, consistent with its [`PartialEq`].
impl Hash for Stage {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).hash(state);
    }
}

impl Deref for Stage {
    type Target = StageInner;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl fmt::Debug for Stage {
    /// The root layer stack identity names the stage; the composition state
    /// behind it is elided.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Stage")
            .field("layer_stack_id", &self.layer_stack_id)
            .finish_non_exhaustive()
    }
}

/// A non-owning handle to a [`Stage`] (C++ `UsdStageWeakPtr`).
///
/// Holds no strong reference, so it does not keep the stage alive. Obtain one
/// with [`Stage::downgrade`] and recover a strong handle with
/// [`WeakStage::upgrade`]. Capture this — not a [`Stage`] clone — inside a
/// change listener that must retain stage access across calls, so the listener
/// does not form a reference cycle that leaks the stage.
#[derive(Clone)]
pub struct WeakStage(Weak<StageInner>);

impl WeakStage {
    /// Recover a strong [`Stage`] handle, or `None` if every strong handle has
    /// been dropped.
    pub fn upgrade(&self) -> Option<Stage> {
        self.0.upgrade().map(Stage)
    }
}

impl Stage {
    /// Returns composition errors encountered while composing this stage.
    ///
    /// Unique by structural equality: one failure reads once, however many
    /// owners hold it and however many passes found it. Two prims failing the
    /// same way at the same site are therefore one entry, so the length counts
    /// distinct failures rather than affected prims.
    ///
    /// Combines the layer graph's current diagnostics (sublayer cycles and
    /// invalid relocates, always reflecting present graph state) with the
    /// cache's per-prim build errors. Prim indices are built lazily, so the
    /// per-prim half is a snapshot of errors discovered by stage queries
    /// performed so far. After a traversal returns an error, this snapshot can
    /// include diagnostics from prims composed by read-ahead beyond the last
    /// prim visited.
    ///
    /// A muted branch's missing/unreadable sublayer, which the loader recorded raw,
    /// is filtered out here against the current composed state — the referring layer
    /// contributes nothing, or the sublayer itself is muted — so muting suppresses
    /// the diagnostic and unmuting restores it, without the one-shot error ever
    /// being discarded.
    pub fn composition_errors(&self) -> Vec<pcp::CompositionDiagnostic> {
        self.process_pending();
        self.composition.settled_errors()
    }

    /// This stage's cached root layer stack identity, stamped onto stage-bound
    /// edit targets so one built against this stage's composition is rejected by
    /// an unrelated stage.
    fn layer_stack_id(&self) -> &pcp::LayerStackIdentifier {
        &self.layer_stack_id
    }

    /// A non-owning [`WeakStage`] handle to this stage (C++
    /// `UsdStage::GetWeakPtr`-style). Capture this inside a change listener that
    /// must retain stage access, so the listener does not leak the stage.
    pub fn downgrade(&self) -> WeakStage {
        WeakStage(Rc::downgrade(&self.0))
    }

    /// The layers with their content as they stand, read without draining:
    /// for a [`TxnObserver`], which runs as a
    /// transaction reconciles.
    pub(super) fn current_view(&self) -> pcp::LayerView<'_> {
        self.composition.current_view()
    }

    /// Borrows the stage's composition cache, first draining any pending layer
    /// edits so the cache reflects every commit before it is read.
    pub(crate) fn cache(&self) -> sdf::Held<'_, pcp::IndexCache> {
        self.process_pending();
        self.composition.settled_cache()
    }

    /// Borrows the stage's layer graph, first draining any pending layer edits so
    /// the graph reflects every commit before it is read — a structural edit
    /// (sublayers, offsets, relocates) leaves the topology stale until then. The
    /// drain is a no-op when nothing is pending. The graph's structure only:
    /// [`layer_view`](Self::layer_view) reads the layers' content too.
    pub(crate) fn layers(&self) -> sdf::Held<'_, pcp::LayerGraph> {
        self.process_pending();
        self.composition.settled_graph()
    }

    /// [`layers`](Self::layers) with the layers' content borrowed beside the
    /// graph, after a [`settle`](Self::settle) and failing as it does. Also
    /// fails with [`sdf::LayerError::Busy`] from inside a
    /// [`LayerHandle::edit`](sdf::LayerHandle::edit) closure on one of the
    /// stage's layers.
    pub(crate) fn layer_view(&self) -> Result<pcp::LayerView<'_>, pcp::QueryError> {
        self.settle()?;
        Ok(self.composition.settled_view()?)
    }

    /// Drains, then runs a composed query against the settled stage through
    /// [`StageComposition::query`](crate::usd::composition::StageComposition::query),
    /// which owns the query/load fixpoint.
    pub(crate) fn with_cache<T>(
        &self,
        query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
    ) -> Result<T, pcp::QueryError> {
        self.settle()?;
        self.composition.query(query, self)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::fs;
    use std::panic::{self, AssertUnwindSafe};
    use std::path::Path as FsPath;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    use crate::usd::composition;
    use crate::usd::sink::{PendingChange, Subscription};
    use crate::{ar, usd, vt};

    use super::*;

    /// Assembles a [`Stage`] from hand-built layers, which the builder's
    /// registry takes, so a test can build a multi-layer stage (references,
    /// sublayers) without files. A layer repeating an earlier one's identifier
    /// collapses onto it.
    pub(crate) trait MakeStage {
        /// The stage over `layers`, the first `session_layer_count` of them
        /// session layers.
        fn make_stage(
            self,
            layers: Vec<sdf::Layer>,
            session_layer_count: usize,
            collection_diagnostics: pcp::Diagnostics,
        ) -> Stage;
    }

    /// The numbers of active [`StageSink`]s and of transaction observers on
    /// `stage`, for tests asserting a wrapper's recorders are installed and
    /// later removed.
    pub(crate) fn recorder_counts(stage: &Stage) -> (usize, usize) {
        (stage.listeners.get().sinks, stage.observers.borrow().iter().count())
    }

    /// A stage over `files`, each a path relative to a fresh directory and its
    /// contents, opened at `root.usda` against the test schema family. A
    /// `.usda` file's contents are written after the `#usda` header.
    pub(crate) fn scene(files: &[(&str, &str)]) -> Result<(tempfile::TempDir, Stage)> {
        let dir = tempfile::tempdir()?;
        for (name, contents) in files {
            let path = dir.path().join(name);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent)?;
            }
            match path.extension().is_some_and(|ext| ext == "usda") {
                true => fs::write(&path, format!("#usda 1.0\n{contents}\n"))?,
                false => fs::write(&path, contents)?,
            }
        }
        let stage = Stage::builder()
            .schema_registry(SchemaRegistry::test_registry())
            .open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        Ok((dir, stage))
    }

    pub(crate) fn stage() -> Result<Stage> {
        Stage::builder().in_memory("anon.usda")
    }

    /// A stage whose `/Child` references `</R>` in `ref.usda`, with the edit
    /// target set to that arc: `root` is authored before `/Child` in the root
    /// layer, `referenced` inside `/R`. Hands back `/Child` and the target.
    pub(crate) fn reference_scene(
        root: &str,
        referenced: &str,
    ) -> Result<(tempfile::TempDir, Stage, usd::Prim, usd::EditTarget)> {
        let root = format!("{root}def \"Child\" (\n    references = @ref.usda@</R>\n)\n{{\n}}");
        let referenced = format!("def \"R\"\n{{\n{referenced}}}");
        let (dir, stage) = scene(&[("root.usda", root.as_str()), ("ref.usda", referenced.as_str())])?;
        let child = stage.prim("/Child")?;
        let target = child.edit_target_for_arc(usd::EditTargetArc::Reference)?;
        stage.set_edit_target(target.clone())?;
        Ok((dir, stage, child, target))
    }

    /// The field `key` as `layer` authors it at `path`, read as `T`.
    pub(crate) fn authored<T: TryFrom<vt::Value>>(
        layer: &sdf::LayerHandle,
        path: &str,
        key: sdf::FieldKey,
    ) -> Option<T> {
        let value = layer
            .borrow()
            .data()
            .try_field(&sdf::Path::new(path).ok()?, key.as_str())
            .ok()??
            .into_owned();
        T::try_from(value).ok()
    }

    /// Author through a layer's `edit` API and commit, for building test fixtures
    /// before they join a stage.
    pub(super) fn edit_layer(layer: &mut sdf::Layer, f: impl FnOnce(&mut sdf::LayerEdit<'_>)) {
        layer
            .edit(|e| {
                f(e);
                Ok(())
            })
            .expect("authored");
    }

    /// The value of the attribute at `path` at time 0, or `None` when it has
    /// none.
    pub(crate) fn attribute_value(stage: &Stage, path: &str) -> Option<vt::Value> {
        stage.attribute(path).unwrap().get_at(usd::TimeCode::new(0.0)).unwrap()
    }

    const VENDOR_COMPOSITION: &str = concat!(
        env!("CARGO_WORKSPACE_DIR"),
        "vendor/usd-wg-assets/test_assets/foundation/stage_composition"
    );

    pub(super) fn composition_path(relative: &str) -> String {
        format!("{VENDOR_COMPOSITION}/{relative}")
    }

    /// Writes the cross-stage fixture into `dir`, returning the root layer
    /// path: /M1 and /M2 payload mid1/mid2 (authoring V=a / V=b), each
    /// referencing t.usda, whose `${V}` sublayer selects a.usda / b.usda.
    pub(super) fn write_cross_stage_fixture(dir: &FsPath) -> Result<String> {
        let write = |name: &str, text: &str| fs::write(dir.join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"M1\" (\n    payload = @mid1.usda@</P>\n) {}\ndef \"M2\" (\n    payload = @mid2.usda@</P>\n) {}\n",
        )?;
        for (name, sel) in [("mid1.usda", "a"), ("mid2.usda", "b")] {
            write(
                name,
                &format!(
                    "#usda 1.0\n(\n    expressionVariables = {{ string V = \"{sel}\" }}\n)\ndef \"P\" (\n    references = @t.usda@</P>\n) {{}}\n",
                ),
            )?;
        }
        write(
            "t.usda",
            "#usda 1.0\n(\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {\n    custom double x\n}\n",
        )?;
        write("a.usda", "#usda 1.0\nover \"P\" {\n    custom double x = 1\n}\n")?;
        write("b.usda", "#usda 1.0\nover \"P\" {\n    custom double x = 2\n}\n")?;
        Ok(dir.join("root.usda").to_str().expect("utf-8 path").to_string())
    }

    /// The identifier of the loaded layer whose file name is `leaf`.
    pub(super) fn identifier_by_leaf(stage: &Stage, leaf: &str) -> String {
        let layers = stage.layers();
        let id = layers.find_by_leaf(leaf).expect("layer is loaded");
        layers.identifier(id).to_string()
    }

    pub(super) fn in_memory_stage() -> Result<Stage> {
        Stage::builder().in_memory("anon.usda")
    }

    /// A weak sublayer carrying one opinion, for the sublayer-mutation tests.
    /// Uses a verbatim identifier so an authored `subLayers` entry naming it
    /// resolves by exact or suffix match.
    pub(super) fn opinion_layer(identifier: &str, value: f64) -> Result<sdf::Layer> {
        let mut layer = sdf::Layer::new_in_memory(identifier);
        edit_layer(&mut layer, |e| {
            sdf::AttributeSpec::new(e.data_mut(), "/A.x", "double", sdf::Variability::Varying, true)
                .unwrap()
                .set_default(vt::Value::Double(value))
                .expect("value fits the declared type");
        });
        Ok(layer)
    }

    /// Reads the composed `/A.x` default value as an `f64`, for the muting tests.
    pub(super) fn read_ax(stage: &Stage) -> Result<Option<f64>> {
        stage.attribute("/A.x")?.get_at::<f64>(crate::usd::TimeCode::new(0.0))
    }

    /// A root layer sublayering each `(identifier, value)` opinion in strength
    /// order, followed by the opinion sublayers — the layer list for `MakeStage::make_stage`
    /// or a configured builder in the muting tests.
    pub(super) fn sublayer_layers(opinions: &[(&str, f64)]) -> Result<Vec<sdf::Layer>> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut()
                .unwrap()
                .set_sublayers(opinions.iter().map(|(id, _)| *id));
        });
        let mut layers = vec![root];
        for &(id, value) in opinions {
            layers.push(opinion_layer(id, value)?);
        }
        Ok(layers)
    }

    /// The identifier of the stage's layer whose identifier ends with `name`.
    pub(super) fn layer_named(stage: &Stage, name: &str) -> String {
        // The identifier normalizes the path, which may spell it another way
        // than the test does.
        stage
            .layer_identifiers()
            .into_iter()
            .find(|identifier| identifier.ends_with(name))
            .expect("the layer is loaded")
    }

    /// A root layer whose `/P` has a payload on `payload.usda`, which holds
    /// `/M` with `double x = 0` and a child `/M/C`, both written to `dir`, and
    /// the root's and the payload's paths.
    pub(super) fn payload_fixture(dir: &FsPath) -> Result<(String, String)> {
        fs::write(
            dir.join("root.usda"),
            "#usda 1.0\ndef \"P\" (payload = @./payload.usda@</M>) {}\n",
        )?;
        fs::write(
            dir.join("payload.usda"),
            "#usda 1.0\ndef \"M\" {\n    double x = 0\n    def \"C\" {}\n}\n",
        )?;
        let path = |name: &str| dir.join(name).to_str().expect("utf-8 path").to_owned();
        Ok((path("root.usda"), path("payload.usda")))
    }

    /// A root layer whose `/A` reads `x` from the value clip at `clip`, and
    /// `clip.usda`, which samples 5 at time 0, both written to `dir`; returns
    /// the root's path.
    pub(super) fn clip_fixture(dir: &FsPath, clip: &str) -> Result<String> {
        fs::write(
            dir.join("root.usda"),
            format!(
                "#usda 1.0\ndef \"A\" (\n    clips = {{\n        dictionary default = {{\n            \
                 asset[] assetPaths = [@./{clip}@]\n            string primPath = \"/M\"\n            \
                 double2[] active = [(0, 0)]\n        }}\n    }}\n)\n{{\n    double x\n}}\n"
            ),
        )?;
        fs::write(
            dir.join("clip.usda"),
            "#usda 1.0\ndef \"M\" {\n    double x.timeSamples = {\n        0: 5,\n    }\n}\n",
        )?;
        Ok(dir.join("root.usda").to_str().expect("utf-8 path").to_owned())
    }

    /// The value of `/A.x` at time 0.
    pub(super) fn clip_x(stage: &Stage) -> Result<Option<f64>> {
        stage.attribute("/A.x")?.get_at::<f64>(usd::TimeCode::new(0.0))
    }

    /// Sets the clip layer `clip.usda` of `stage` to sample `value` for `/M.x`
    /// at time 0.
    pub(super) fn set_clip_x(stage: &Stage, value: f64) -> Result<()> {
        stage.edit_layer(&layer_named(stage, "clip.usda"), |e| {
            e.data_mut().set_field(
                &sdf::path("/M.x")?,
                sdf::FieldKey::TimeSamples.as_str(),
                vt::Value::TimeSamples(vec![(0.0, vt::Value::Double(value))]),
            );
            Ok(())
        })?;
        Ok(())
    }

    /// The resyncs of each [`StageSink::objects_changed`] notice no
    /// mutation of the stage caused, in order.
    pub(super) type Heard = Rc<RefCell<Vec<Vec<sdf::Path>>>>;

    /// Whether `cause` is what composition found, not a mutation's own
    /// notice: what settling or reads found, or an interpolation change.
    pub(super) fn found(cause: &usd::Cause) -> bool {
        matches!(
            cause,
            usd::Cause::Settlement(_) | usd::Cause::Found | usd::Cause::Interpolation
        )
    }

    /// Records the resyncs of each [`StageSink::objects_changed`] notice
    /// whose cause composition [`found`].
    pub(super) struct Recomposed(pub(super) Heard);

    impl StageSink for Recomposed {
        fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
            if found(change.cause) {
                self.0.borrow_mut().push(change.resynced.to_vec());
            }
        }
    }

    /// A root layer sublayering `sub.usda`, both written to `dir`, and the
    /// root's path.
    pub(super) fn shared_fixture(dir: &FsPath) -> Result<String> {
        fs::write(
            dir.join("root.usda"),
            "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\ndef \"A\" {}\n",
        )?;
        fs::write(dir.join("sub.usda"), "#usda 1.0\ndef \"Sub\" {}\n")?;
        Ok(dir.join("root.usda").to_str().expect("utf-8 path").to_owned())
    }

    /// A composed query made from inside an edit of the stage's layer, with
    /// an earlier direct edit still queued, fails with `Busy` and loses
    /// nothing: once the edit returns, the queued edit composes.
    #[test]
    fn query_inside_edit_busy() -> Result<()> {
        let stage = Stage::builder().in_memory("root.usda")?;
        let layer = stage.root_layer();
        layer.edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/First", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        let mut inside = None;
        let mut traversed = None;
        layer.edit(|_| {
            inside = Some(stage.prim("/First").expect("a valid path").is_valid());
            traversed = Some(stage.traverse(PrimPredicate::DEFAULT, |_| {}));
            Ok(())
        })?;
        assert!(traversed.expect("the closure ran").is_err(), "a traversal fails too");
        let inside = inside.expect("the closure ran");
        assert!(
            inside.as_ref().is_err_and(|error| error.to_string().contains("in use")),
            "{inside:?}"
        );
        assert!(stage.prim("/First")?.is_valid()?, "the queued edit composes");
        Ok(())
    }

    /// Runs `f` on `stage` from a sink of its root layer, after a direct edit
    /// of the root lands and before the stage's delivery reconciles it, so the
    /// edit is still queued on the stage.
    pub(super) fn while_queued(stage: &Stage, f: impl Fn(&Stage) + 'static) -> Result<()> {
        struct Run<F>(WeakStage, F);
        impl<F: Fn(&Stage)> sdf::LayerSink for Run<F> {
            fn after_commit(&self, _change: &sdf::CommittedLayerChange<'_>) {
                if let Some(stage) = self.0.upgrade() {
                    (self.1)(&stage);
                }
            }
        }
        let layer = stage.root_layer();
        let sink = layer.add_sink(Run(stage.downgrade(), f))?;
        let edited = layer.edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Queued", sdf::Specifier::Def, "")?;
            Ok(())
        });
        layer.remove_sink(sink)?;
        edited?;
        Ok(())
    }

    /// Cached reads made from inside an edit of the stage's layer, with an
    /// earlier direct edit still queued, fail with `Busy` as composed queries
    /// do: a warmed attribute query and a prim's type.
    #[test]
    fn cached_reads_busy() -> Result<()> {
        let stage = Stage::builder().in_memory("root.usda")?;
        stage.define_prim("/A")?;
        let attribute = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        let query = usd::AttributeQuery::new(&attribute);
        assert_eq!(query.get_at::<f32>(None)?, None);
        stage.prim_type_info("/A")?;
        let layer = stage.root_layer();
        let failed = Rc::new(Cell::new(None));
        while_queued(&stage, {
            let failed = Rc::clone(&failed);
            move |stage| {
                failed.set(Some(sdf::layer_store::tests::inside_edit(&layer, || {
                    (query.get_at::<f32>(None).is_err(), stage.prim_type_info("/A").is_err())
                })));
            }
        })?;
        assert_eq!(failed.get(), Some((true, true)), "the value and type reads fail");
        assert_eq!(usd::AttributeQuery::new(&attribute).get_at::<f32>(None)?, None);
        assert!(stage.prim("/Queued")?.is_valid()?, "the queued edit composes");
        Ok(())
    }

    /// A composed query made from inside an edit of the stage's layer that
    /// reaches an unloaded reference fails with `Busy`, and a later query
    /// loads the reference.
    #[test]
    fn load_inside_edit_busy() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"Ref\" (references = @./ref.usda@</Model>) {}\n",
        )?;
        fs::write(
            dir.path().join("ref.usda"),
            "#usda 1.0\ndef \"Model\" {\n    def \"Child\" {}\n}\n",
        )?;
        let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        let layer = stage.root_layer();
        let inside =
            sdf::layer_store::tests::inside_edit(&layer, || stage.prim("/Ref/Child").expect("a valid path").is_valid());
        assert!(
            inside.as_ref().is_err_and(|error| error.to_string().contains("in use")),
            "{inside:?}"
        );
        assert!(
            stage.prim("/Ref/Child")?.is_valid()?,
            "a later query loads the reference"
        );
        Ok(())
    }

    /// Looking up a layer from inside an edit of another, with no earlier
    /// edit queued, answers.
    #[test]
    fn layer_lookup_inside_edit() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let weak = stage.layer("weak.usda")?.expect("weak layer");
        let inside = sdf::layer_store::tests::inside_edit(&stage.root_layer(), || stage.layer("weak.usda"));
        assert_eq!(inside?, Some(weak));
        Ok(())
    }

    /// A handle kept past its stage holds its own layer; every other layer
    /// the stage loaded is freed with the stage.
    #[test]
    fn kept_handle_frees_rest() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let sentinel = Rc::new(());
        let freed = Rc::downgrade(&sentinel);
        stage
            .layer("weak.usda")?
            .expect("weak layer")
            .add_sink(move |_: &str, _: &sdf::ChangeList| {
                let _ = &sentinel;
            })?;
        let root = stage.layer("root.usda")?.expect("root layer");
        drop(stage);
        assert!(freed.upgrade().is_none(), "the unheld sublayer is freed");
        assert_eq!(root.try_borrow()?.identifier(), "root.usda", "the kept layer reads");
        Ok(())
    }

    /// A stage dropped while one of its layers is borrowed frees its other
    /// layers, and the borrowed layer stays readable.
    #[test]
    fn drop_while_borrowed_frees() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let sentinel = Rc::new(());
        let freed = Rc::downgrade(&sentinel);
        stage
            .layer("weak.usda")?
            .expect("weak layer")
            .add_sink(move |_: &str, _: &sdf::ChangeList| {
                let _ = &sentinel;
            })?;
        let root = stage.layer("root.usda")?.expect("root layer").try_borrow()?;
        drop(stage);
        assert!(freed.upgrade().is_none(), "the unheld sublayer is freed");
        assert_eq!(root.identifier(), "root.usda", "the borrowed layer reads");
        Ok(())
    }

    /// Dropping a stage frees its root layer even while another handle keeps
    /// the registry's store alive.
    #[test]
    fn drop_frees_root() -> Result<()> {
        let registry = sdf::LayerRegistry::default();
        let other = registry
            .adopt(sdf::Layer::new_in_memory("other.usda"))
            .expect("adopted");
        let stage = Stage::builder()
            .registry(registry.clone())
            .open_layer(sdf::Layer::new_in_memory("root.usda"))?;
        let sentinel = Rc::new(());
        let freed = Rc::downgrade(&sentinel);
        stage.root_layer().add_sink(move |_: &str, _: &sdf::ChangeList| {
            let _ = &sentinel;
        })?;
        drop(stage);
        assert!(freed.upgrade().is_none(), "the root layer is freed");
        assert!(registry.find("other.usda", None)?.is_some(), "the other layer stays");
        assert!(!other.is_dirty()?, "the other layer reads");
        Ok(())
    }

    thread_local! {
        /// The hook a stage's resolver runs once, on opening one file. A
        /// resolver is `Send + Sync` and cannot hold the hook, which edits
        /// layers through their handles, so the hook is kept on the thread
        /// the test opens its stage on.
        static HOOK: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
    }

    /// Sets the hook the resolver of a [`hooked_stage`] or a
    /// [`payload_stage`] runs.
    pub(super) fn set_hook(hook: impl FnOnce() + 'static) {
        HOOK.set(Some(Box::new(hook)));
    }

    /// Runs the hook, once.
    fn run_hook() {
        if let Some(hook) = HOOK.take() {
            hook();
        }
    }

    /// The stage over `root` in `dir`, whose other files are `files`,
    /// opened through a resolver that runs the hook on opening `name`. No
    /// hook is set.
    pub(super) fn hooked_stage(dir: &FsPath, root: &str, files: &[(&str, &str)], name: &'static str) -> Result<Stage> {
        HOOK.take();
        let open = move |file: &str| {
            if file == name {
                run_hook();
            }
        };
        resolving_stage(dir, root, files, open, |_| {})
    }

    /// Defines `path` in `layer` through its handle, as user code outside the
    /// stage would.
    pub(super) fn define_raw(layer: &sdf::LayerHandle, path: &str) {
        layer
            .edit(|e| {
                sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Def, "")?;
                Ok(())
            })
            .expect("the layer is free");
    }

    /// Sublayers `b.usda` under `layer` through its handle.
    fn sublayer_raw(layer: &sdf::LayerHandle) {
        layer
            .edit(|e| {
                e.pseudo_root_mut()
                    .expect("a layer has a pseudo-root")
                    .set_sublayers(["b.usda"]);
                Ok(())
            })
            .expect("the layer is free");
    }

    /// The paths each committed change resyncs, in delivery order.
    type Resyncs = Rc<RefCell<Vec<Vec<String>>>>;

    /// The [`Resyncs`] a sink added to `stage` records, while the returned
    /// subscription lives.
    pub(super) fn record_resyncs(stage: &Stage) -> (Resyncs, Subscription) {
        let resyncs = Rc::new(RefCell::new(Vec::new()));
        let recorded = Rc::clone(&resyncs);
        let sink = stage
            .add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
                if let usd::Cause::Commit(_) = change.cause {
                    recorded
                        .borrow_mut()
                        .push(change.resynced.iter().map(ToString::to_string).collect());
                }
            }))
            .unwrap();
        (resyncs, sink)
    }

    /// A root prim, and the sublayer the drain tests add.
    const PLAIN: &str = "#usda 1.0\ndef \"P\" {}\n";
    const SUBLAYER: (&str, &str) = ("b.usda", "#usda 1.0\ndef \"B\" {}\n");
    pub(super) const REFERENCED: &str = "#usda 1.0\ndef \"P\" (references = @a.usda@</A>) {}\n";
    pub(super) const TARGET: &str = "#usda 1.0\ndef \"A\" {\n    def \"Inner\" {}\n}\n";

    /// Each notice's kind and the subtrees it resyncs, in delivery order.
    type Delivered = Rc<RefCell<Vec<(&'static str, Vec<sdf::Path>)>>>;

    /// The paths a sink added to `stage` hears resynced, and those it hears
    /// changed otherwise, in delivery order, while the returned subscription
    /// lives.
    pub(super) fn record_named(stage: &Stage) -> (Rc<RefCell<[Vec<sdf::Path>; 2]>>, Subscription) {
        let named = Rc::new(RefCell::new([Vec::new(), Vec::new()]));
        let heard = Rc::clone(&named);
        let sink = stage
            .add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
                let [resynced, changed] = &mut *heard.borrow_mut();
                resynced.extend_from_slice(change.resynced);
                changed.extend_from_slice(change.changed_info_only);
            }))
            .unwrap();
        (named, sink)
    }

    /// A sink recording every notice it hears ([`Delivered`]), asking for
    /// complete prototype notices when its flag is set.
    pub(super) struct Events(pub(super) Delivered, pub(super) bool);

    impl usd::StageSink for Events {
        fn interests(&self) -> usd::Interests {
            match self.1 {
                true => usd::Interests::all(),
                false => usd::Interests::default(),
            }
        }
        fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
            assert!(
                !(change.objects.is_empty() && change.discovered.is_empty()),
                "a {:?} notice names nothing",
                change.cause
            );
            let kind = match change.cause {
                usd::Cause::Commit(_) => {
                    self.0.borrow_mut().push(("commit", change.resynced.to_vec()));
                    return;
                }
                usd::Cause::LoadRules => "load",
                cause if found(cause) => "recomposed",
                _ => return,
            };
            let mut events = self.0.borrow_mut();
            let subtrees = subtrees(change);
            if !subtrees.is_empty() {
                events.push((kind, subtrees));
            }
            if !change.discovered.is_empty() {
                events.push(("discovered", change.discovered.to_vec()));
            }
        }
    }

    /// The subtree resyncs `change` names.
    fn subtrees(change: &usd::ObjectsChanged<'_>) -> Vec<sdf::Path> {
        change
            .objects
            .iter()
            .filter(|row| row.coverage() == Some(usd::ObjectCoverage::SubtreeResync))
            .map(|row| row.path().clone())
            .collect()
    }

    /// A payload `w.usda` holding the instance `A` and `C`, whose reference
    /// to `c.usda` runs a resolver hook, and a library both reference.
    pub(super) const PAYLOAD_FILES: [(&str, &str); 3] = [
        (
            "w.usda",
            "#usda 1.0\n(\n    defaultPrim = \"R\"\n)\ndef \"R\"\n{\n    def \"A\" (\n        instanceable = true\n        references = @lib.usda@</P>\n    ) {}\n    def \"C\" (references = @c.usda@) {}\n}\n",
        ),
        (
            "lib.usda",
            "#usda 1.0\ndef \"P\"\n{\n    def \"Body\" {}\n}\ndef \"Q\"\n{\n    def \"Leg\" {}\n}\n",
        ),
        ("c.usda", "#usda 1.0\n(\n    defaultPrim = \"C\"\n)\ndef \"C\" {}\n"),
    ];

    /// A stage on `root` and [`PAYLOAD_FILES`] that loads nothing, whose
    /// resolver runs the hook when `c.usda` opens. No hook is set.
    pub(super) fn payload_stage(dir: &FsPath, root: &str) -> Result<Stage> {
        fs::write(dir.join("root.usda"), root)?;
        for (file, content) in PAYLOAD_FILES {
            fs::write(dir.join(file), content)?;
        }
        HOOK.take();
        let resolver = sdf::layer_registry::tests::HookResolver::new(|resolved| {
            if ar::split_file_name(resolved.as_str()).1 == "c.usda" {
                run_hook();
            }
        });
        Stage::builder()
            .resolver(resolver)
            .load(InitialLoadSet::LoadNone)
            .open(dir.join("root.usda").to_string_lossy())
    }

    /// A root with `/W`, whose payload is [`PAYLOAD_FILES`]' `w.usda` and
    /// whose reference to `c.usda` composes, and runs the hook, before the
    /// payload loads, and `/T`, which references `lib.usda`'s `Q`.
    pub(super) const FLIPPED_ROOT: &str = "#usda 1.0\ndef \"W\" (\n    payload = @w.usda@\n    references = @c.usda@\n) {}\ndef \"T\" (references = @lib.usda@</Q>) {}\n";

    /// A library prototype holding a nested instance, and an instance of it.
    pub(super) const NESTED: &str = "#usda 1.0\nclass \"Lib\"\n{\n    def \"P\"\n    {\n        def \"Inner\" (\n            instanceable = true\n            references = </Geo>\n        ) {}\n    }\n}\ndef \"Geo\"\n{\n    def \"m\" {}\n}\ndef \"A\" (\n    instanceable = true\n    references = </Lib/P>\n) {}\n";

    /// A load a resolver runs inside a read panics once its scope is open,
    /// the resolver catching the panic: the read closes cleanly, and an
    /// instance made next names its prototype in its own commit.
    #[test]
    fn caught_load_panic_scope() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), FLIPPED_ROOT)?;
        let weak = stage.downgrade();
        set_hook(move || {
            let stage = weak.upgrade().expect("the stage is alive");
            let load = panic::catch_unwind(AssertUnwindSafe(|| {
                let _ = stage.load("/W/A", usd::LoadPolicy::WithDescendants);
            }));
            assert!(load.is_err(), "a load inside a read panics");
        });
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        assert!(stage.prim("/W")?.is_valid()?);
        assert!(!stage.composition.is_poisoned());
        stage.flush()?;
        events.borrow_mut().clear();
        stage.prim("/T")?.set_instanceable(true)?;
        let prototype = stage.prim("/T")?.prototype()?.expect("/T is an instance");
        let heard = events.borrow();
        assert_eq!(
            heard.first(),
            Some(&("commit", vec![sdf::path("/T")?, prototype])),
            "{heard:?}"
        );
        Ok(())
    }

    /// A pass the drain it runs inside settles stops when its loads commit
    /// to a layer of the stage, leaving the edit queued for that drain.
    #[test]
    fn taken_fixpoint_interrupts() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), REFERENCED, &[("a.usda", TARGET)], "a.usda")?;
        let root = stage.root_layer();
        set_hook(move || define_raw(&root, "/Late"));

        let inner = sdf::path("/P/Inner")?;
        let stopped = stage.composition.fixpoint(
            |view, cache| cache.is_populated(view, &inner),
            composition::Settled::Taken,
            &stage,
            &mut Vec::new(),
        );
        assert!(matches!(stopped, Err(composition::Interrupted::NewWork)));
        assert!(!stage.composition.pending_is_empty(), "the edit waits for the drain");
        stage.process_pending();
        assert!(stage.prim("/Late")?.is_valid()?);
        Ok(())
    }

    /// User code a drain's layer load runs finds the stage part-composed: a
    /// fallible read fails with `Busy`, and an infallible accessor panics.
    /// The drain then finishes.
    #[test]
    fn drain_reentry_busy() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), PLAIN, &[SUBLAYER], "b.usda")?;
        let seen = Rc::new(Cell::new(None));
        let reader = stage.clone();
        let record = Rc::clone(&seen);
        set_hook(move || {
            let read = reader.prim("/P").expect("a prim path").is_valid();
            let busy = matches!(read, Err(crate::Error::Query(error)) if error.is_busy());
            let panicked = panics_part_composed(|| {
                reader.layer_count();
            });
            record.set(Some((busy, panicked)));
        });
        let root = stage.root_layer();
        sublayer_raw(&root);

        stage.process_pending();
        assert_eq!(seen.get(), Some((true, true)), "busy, then a panic");
        assert!(stage.prim("/B")?.is_valid()?, "the drain finished");
        Ok(())
    }

    /// An edit a drain's layer load commits is applied after the edits the
    /// drain took, and its notice follows theirs.
    #[test]
    fn drain_load_commit_ordered() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), PLAIN, &[SUBLAYER], "b.usda")?;
        let root = stage.root_layer();
        let late = root.clone();
        set_hook(move || define_raw(&late, "/C"));
        let (resyncs, _sink) = record_resyncs(&stage);

        // A: a sublayer whose load commits C. B: a prim, queued behind A.
        // Both queue while the stage's layers are borrowed, and one drain
        // takes them.
        {
            let _layers = stage.layers();
            sublayer_raw(&root);
            define_raw(&root, "/Q");
        }
        assert!(resyncs.borrow().is_empty(), "queued behind the borrow");
        stage.process_pending();

        let resyncs = resyncs.borrow();
        assert_eq!(resyncs.len(), 3, "{resyncs:?}");
        assert_eq!(resyncs[1], ["/Q"]);
        assert_eq!(resyncs[2], ["/C"]);
        Ok(())
    }
    /// The message `read` panics with, if it panics.
    fn panic_message(read: impl FnOnce()) -> Option<String> {
        let payload = panic::catch_unwind(AssertUnwindSafe(read)).err()?;
        match payload.downcast::<String>() {
            Ok(message) => Some(*message),
            Err(payload) => payload.downcast_ref::<&str>().map(|message| (*message).to_owned()),
        }
    }

    /// Whether `read` panics with the message a part-composed stage gives.
    fn panics_part_composed(read: impl FnOnce()) -> bool {
        panic_message(read).is_some_and(|message| message.contains("user code a layer load runs"))
    }

    /// User code a read's layer load runs finds the stage part-composed, as
    /// one a drain's load runs does.
    #[test]
    fn read_load_reentry_busy() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), REFERENCED, &[("a.usda", TARGET)], "a.usda")?;
        let seen = Rc::new(Cell::new(None));
        let reader = stage.clone();
        let record = Rc::clone(&seen);
        set_hook(move || {
            let read = reader.prim("/P").expect("a prim path").is_valid();
            let busy = matches!(read, Err(crate::Error::Query(error)) if error.is_busy());
            record.set(Some((
                busy,
                panics_part_composed(|| {
                    reader.layer_count();
                }),
            )));
        });

        assert!(stage.prim("/P/Inner")?.is_valid()?);
        assert_eq!(seen.get(), Some((true, true)), "busy, then a panic");
        Ok(())
    }

    /// A text layer of `megabytes` at `path`, holding the prim `/Big` with
    /// one child, and one comment line that makes its size.
    pub(super) fn large_layer(path: &FsPath, megabytes: usize, sublayers: &[&str]) -> Result<()> {
        let mut text = String::from("#usda 1.0\n");
        if !sublayers.is_empty() {
            let paths: Vec<String> = sublayers.iter().map(|sublayer| format!("@{sublayer}@")).collect();
            text.push_str(&format!("(\n    subLayers = [{}]\n)\n", paths.join(", ")));
        }
        text.push_str("def \"Big\" {\n    def \"Child\" {}\n}\n# ");
        text.push_str(&"x".repeat(megabytes << 20));
        text.push('\n');
        fs::write(path, text)?;
        Ok(())
    }

    /// The paths a traversal of `stage` under `predicate` visits, in order.
    pub(super) fn traversed(stage: &Stage, predicate: PrimPredicate) -> Result<Vec<String>> {
        let mut visited = Vec::new();
        stage.traverse(predicate, |path| visited.push(path.to_string()))?;
        Ok(visited)
    }

    /// A stage over `root` whose resolver runs `open` before opening each
    /// asset, by file name, and `identify` before identifying each asset
    /// path.
    fn resolving_stage(
        dir: &FsPath,
        root: &str,
        files: &[(&str, &str)],
        open: impl Fn(&str) + Send + Sync + 'static,
        identify: impl Fn(&str) + Send + Sync + 'static,
    ) -> Result<Stage> {
        fs::write(dir.join("root.usda"), root)?;
        for (file, content) in files {
            fs::write(dir.join(file), content)?;
        }
        let resolver = sdf::layer_registry::tests::HookResolver::new(move |resolved| {
            open(ar::split_file_name(resolved.as_str()).1);
        })
        .on_identify(identify);
        Stage::builder()
            .resolver(resolver)
            .open(dir.join("root.usda").to_string_lossy())
    }

    /// A drain that runs while an unrelated panic unwinds, and finishes,
    /// leaves the stage sound.
    #[test]
    fn unwind_drain_sound() -> Result<()> {
        struct EditOnDrop(sdf::LayerHandle);
        impl Drop for EditOnDrop {
            fn drop(&mut self) {
                define_raw(&self.0, "/Q");
            }
        }
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), PLAIN, &[], "none.usda")?;
        let root = stage.root_layer();

        let message = panic_message(|| {
            let _edit = EditOnDrop(root.clone());
            panic!("an unrelated failure");
        });
        assert_eq!(message.as_deref(), Some("an unrelated failure"));
        assert!(
            stage.prim("/Q")?.is_valid()?,
            "the drain applied the edit, and the stage is sound"
        );
        Ok(())
    }

    /// A read whose loads join one layer and then panic opening the next
    /// poisons the stage: the joined layer is left unwired.
    #[test]
    fn read_load_panic_poisons() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = resolving_stage(
            dir.path(),
            "#usda 1.0\ndef \"P\" (references = [@a.usda@</A>, @c.usda@</C>]) {}\n",
            &[
                ("a.usda", "#usda 1.0\ndef \"A\" {}\n"),
                ("c.usda", "#usda 1.0\ndef \"C\" {}\n"),
            ],
            |file| assert!(file != "c.usda", "the resolver failed"),
            |_| {},
        )?;

        let message = panic_message(|| {
            let _ = stage.prim("/P").expect("a prim path").is_valid();
        });
        assert!(message.is_some_and(|message| message.contains("resolver failed")));
        let read = stage.prim("/P")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(None)))),
            "{read:?}"
        );
        Ok(())
    }

    /// A stage over `PLAIN` with a sink recording its resyncs, and its root
    /// layer's handle, poisoned by a resolver panic while a sublayer's change
    /// is applied.
    fn poisoned_stage(dir: &FsPath) -> Result<(Stage, Resyncs, sdf::LayerHandle)> {
        let armed = Arc::new(AtomicBool::new(false));
        let trigger = Arc::clone(&armed);
        let stage = resolving_stage(
            dir,
            PLAIN,
            &[],
            |_| {},
            move |asset_path| {
                if trigger.load(Ordering::Relaxed) && asset_path == "poison.usda" {
                    panic!("the resolver failed");
                }
            },
        )?;
        let (resyncs, _sink) = record_resyncs(&stage);
        let root = stage.root_layer();
        {
            let _layers = stage.layers();
            root.edit(|e| {
                e.pseudo_root_mut()
                    .expect("a layer has a pseudo-root")
                    .set_sublayers(["poison.usda"]);
                Ok(())
            })?;
        }
        armed.store(true, Ordering::Relaxed);
        let message = panic_message(|| stage.process_pending());
        assert_eq!(message.as_deref(), Some("the resolver failed"));
        armed.store(false, Ordering::Relaxed);
        Ok((stage, resyncs, root))
    }

    /// A panic in user code that applying a change runs poisons the stage:
    /// fallible calls fail naming the transaction, an infallible accessor
    /// panics, and no sink hears of the change or a later one.
    #[test]
    fn apply_panic_poisons() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, resyncs, root) = poisoned_stage(dir.path())?;
        let read = stage.prim("/P")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(Some(_))))),
            "{read:?}"
        );
        let accessor = panic_message(|| {
            stage.layer_count();
        });
        assert!(accessor.is_some_and(|message| message.contains("poisoned")));
        define_raw(&root, "/Late");
        assert!(resyncs.borrow().is_empty(), "no sink hears of a change");
        Ok(())
    }

    /// A fallible call on a poisoned stage fails, and a mutation that cannot
    /// fail panics, neither aborting.
    #[test]
    fn poisoned_calls_fail() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, ..) = poisoned_stage(dir.path())?;
        let found = stage.find_loadable("/");
        assert!(
            matches!(found, Err(crate::Error::Query(pcp::QueryError::Poisoned(_)))),
            "{found:?}"
        );
        let muted = panic_message(|| stage.mute_layer("other.usda"));
        assert!(muted.is_some_and(|message| message.contains("poisoned")));
        Ok(())
    }

    /// A panic while a drain loads a sublayer an edit demanded poisons the
    /// stage, and the edits queued behind it are not applied.
    #[test]
    fn drain_load_panic_poisons() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), PLAIN, &[SUBLAYER], "b.usda")?;
        set_hook(|| panic!("the resolver failed"));
        let (resyncs, _sink) = record_resyncs(&stage);
        let root = stage.root_layer();
        {
            let _layers = stage.layers();
            sublayer_raw(&root);
            define_raw(&root, "/Q");
        }

        let message = panic_message(|| stage.process_pending());
        assert_eq!(message.as_deref(), Some("the resolver failed"));
        let read = stage.prim("/Q")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(Some(_))))),
            "{read:?}"
        );
        assert!(resyncs.borrow().is_empty());
        Ok(())
    }

    /// A panic while an explicit retry opens a failed load again poisons the
    /// stage.
    #[test]
    fn retry_panic_poisons() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let armed = Arc::new(AtomicBool::new(false));
        let trigger = Arc::clone(&armed);
        let stage = resolving_stage(
            dir.path(),
            "#usda 1.0\n(\n    subLayers = [@late.usda@]\n)\n",
            &[],
            move |file| {
                if file == "late.usda" && trigger.load(Ordering::Relaxed) {
                    panic!("the resolver failed");
                }
            },
            |_| {},
        )?;
        assert!(!stage.prim("/Late")?.is_valid()?, "the sublayer is missing");
        fs::write(dir.path().join("late.usda"), "#usda 1.0\ndef \"Late\" {}\n")?;
        armed.store(true, Ordering::Relaxed);

        let message = panic_message(|| drop(stage.retry_loads()));
        assert_eq!(message.as_deref(), Some("the resolver failed"));
        let read = stage.prim("/Late")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(None)))),
            "{read:?}"
        );
        Ok(())
    }

    /// Once armed, the resolver panics when it identifies the reference target.
    fn panicking_resolver(dir: &FsPath) -> Result<(Stage, Arc<AtomicBool>)> {
        let armed = Arc::new(AtomicBool::new(false));
        let trigger = Arc::clone(&armed);
        let stage = resolving_stage(
            dir,
            REFERENCED,
            &[("a.usda", TARGET)],
            |_| {},
            move |asset_path| {
                if trigger.load(Ordering::Relaxed) && asset_path == "a.usda" {
                    panic!("the resolver failed");
                }
            },
        )?;
        Ok((stage, armed))
    }

    /// A panic while a read builds an index, anchoring a reference through
    /// the resolver, poisons the stage.
    #[test]
    fn index_build_panic_poisons() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, armed) = panicking_resolver(dir.path())?;
        armed.store(true, Ordering::Relaxed);

        let message = panic_message(|| {
            let _ = stage.prim("/P/Inner").expect("a prim path").is_valid();
        });
        assert_eq!(message.as_deref(), Some("the resolver failed"));
        armed.store(false, Ordering::Relaxed);
        let read = stage.prim("/P")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(None)))),
            "{read:?}"
        );
        Ok(())
    }

    /// A resolver that reads the stage while an index build borrows the
    /// composition gets `Busy`, and the stage stays sound.
    #[test]
    fn build_read_busy() -> Result<()> {
        let dir = tempfile::tempdir()?;
        thread_local! {
            /// The stage the resolver reads, once open.
            static WEAK: RefCell<Option<WeakStage>> = const { RefCell::new(None) };
            /// What each read the resolver made of the stage returned.
            static READS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
        }
        let stage = resolving_stage(
            dir.path(),
            REFERENCED,
            &[("a.usda", TARGET)],
            |_| {},
            |asset_path| {
                let stage = WEAK.with_borrow(|weak| weak.as_ref().and_then(WeakStage::upgrade));
                if let Some(stage) = stage.filter(|_| asset_path == "a.usda") {
                    let read = stage
                        .prim("/P")
                        .map_err(crate::Error::from)
                        .and_then(|prim| prim.is_valid());
                    READS.with_borrow_mut(|reads| reads.push(format!("{read:?}")));
                }
            },
        )?;
        WEAK.set(Some(stage.downgrade()));

        stage.prim("/P/Inner")?.is_valid()?;
        let reads = READS.take();
        assert!(!reads.is_empty(), "the resolver read the stage");
        assert!(reads.iter().all(|read| read.contains("Busy")), "{reads:?}");
        assert!(stage.prim("/P")?.is_valid()?, "the stage is sound");
        Ok(())
    }

    /// A panic while an unmute rejoins a sublayer poisons the stage.
    #[test]
    fn unmute_panic_poisons() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(
            dir.path(),
            "#usda 1.0\n(\n    subLayers = [@b.usda@]\n)\n",
            &[SUBLAYER],
            "b.usda",
        )?;
        let sublayer = dir.path().join("b.usda").to_string_lossy().into_owned();
        stage.mute_layer(sublayer.as_str());
        set_hook(|| panic!("the resolver failed"));

        let message = panic_message(|| stage.unmute_layer(&sublayer));
        assert_eq!(message.as_deref(), Some("the resolver failed"));
        let read = stage.prim("/B")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(None)))),
            "{read:?}"
        );
        Ok(())
    }

    /// A poisoned stage tells its sinks nothing of an edit to its layer, not
    /// even before it commits, and the edit still lands.
    #[test]
    fn poisoned_edit_unheard() -> Result<()> {
        struct Heard(Rc<Cell<usize>>);
        impl StageSink for Heard {
            fn before_commit(&self, _: &Stage, _: &usd::PendingChange<'_>) {
                self.0.set(self.0.get() + 1);
            }
        }
        let dir = tempfile::tempdir()?;
        let (stage, _, root) = poisoned_stage(dir.path())?;
        let heard = Rc::new(Cell::new(0));
        let _sink = stage.add_sink(Heard(Rc::clone(&heard)))?;

        define_raw(&root, "/Late");
        assert_eq!(heard.get(), 0);
        let late = sdf::path("/Late")?;
        assert!(root.try_borrow()?.data().has_spec(&late));
        Ok(())
    }

    /// A panic that user code catches inside a drain, run while an unrelated
    /// panic unwinds, still poisons the stage.
    #[test]
    fn caught_unwind_panic_poisons() -> Result<()> {
        struct EditOnDrop(sdf::LayerHandle);
        impl Drop for EditOnDrop {
            fn drop(&mut self) {
                let caught = panic::catch_unwind(AssertUnwindSafe(|| {
                    self.0
                        .edit(|e| {
                            e.pseudo_root_mut()
                                .expect("a layer has a pseudo-root")
                                .set_sublayers(["poison.usda"]);
                            Ok(())
                        })
                        .expect("the layer is free");
                }));
                assert!(caught.is_err(), "the drain's resolver panicked");
            }
        }
        let dir = tempfile::tempdir()?;
        let stage = resolving_stage(
            dir.path(),
            PLAIN,
            &[],
            |_| {},
            |asset_path| {
                assert!(asset_path != "poison.usda", "the resolver failed");
            },
        )?;
        let root = stage.root_layer();

        let message = panic_message(|| {
            let _edit = EditOnDrop(root.clone());
            panic!("an unrelated failure");
        });
        assert_eq!(message.as_deref(), Some("an unrelated failure"));
        let read = stage.prim("/P")?.is_valid();
        assert!(
            matches!(read, Err(crate::Error::Query(pcp::QueryError::Poisoned(_)))),
            "{read:?}"
        );
        Ok(())
    }

    /// A sink that poisons the stage, catching the panic, ends the delivery
    /// it runs in: neither the sinks after it nor the notices queued after
    /// its own are delivered to.
    #[test]
    fn delivery_stops_when_poisoned() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, armed) = panicking_resolver(dir.path())?;
        let delivered = Rc::new(Cell::new(0));
        let count = Rc::clone(&delivered);
        let _sink = stage.add_sink(move |stage: &Stage, _: &usd::CommittedChange<'_>| {
            count.set(count.get() + 1);
            armed.store(true, Ordering::Relaxed);
            let read = panic::catch_unwind(AssertUnwindSafe(|| {
                let _ = stage.prim("/P/Inner").expect("a prim path").is_valid();
            }));
            assert!(read.is_err(), "the read's resolver panicked");
        })?;
        let after = Rc::new(Cell::new(0));
        let later = Rc::clone(&after);
        let _sink = stage.add_sink(move |_: &Stage, _: &usd::CommittedChange<'_>| later.set(later.get() + 1))?;
        let root = stage.root_layer();
        {
            let _layers = stage.layers();
            define_raw(&root, "/X");
            define_raw(&root, "/Y");
        }

        stage.process_pending();
        assert_eq!(delivered.get(), 1, "the second notice is not delivered");
        assert_eq!(
            after.get(),
            0,
            "nor is the first, to the sinks after the one that poisoned"
        );
        Ok(())
    }

    /// What each [`Ending`] sink heard, and when it was let go, in order.
    pub(super) type Endings = Rc<RefCell<Vec<String>>>;

    /// The slot holding a sink's [`Subscription`].
    pub(super) type Slot = Rc<RefCell<Option<Subscription>>>;

    /// A sink that logs each notice it hears, and its own drop, to `log`,
    /// and ends the subscription in `end` from its `before_commit` (with
    /// `before`) or its `after_commit`.
    struct Ending {
        name: &'static str,
        log: Endings,
        end: Slot,
        before: bool,
    }

    impl Ending {
        /// Logs `event`, then ends the subscription in `end` when `ends`.
        fn hear(&self, event: &str, ends: bool) {
            self.log.borrow_mut().push(format!("{} {event}", self.name));
            if ends {
                drop(self.end.take());
            }
        }
    }

    impl StageSink for Ending {
        fn before_commit(&self, _: &Stage, _: &PendingChange<'_>) {
            self.hear("before", self.before);
        }
        fn after_commit(&self, _: &Stage, _: &usd::CommittedChange<'_>) {
            self.hear("after", !self.before);
        }
    }

    impl Drop for Ending {
        fn drop(&mut self) {
            self.log.borrow_mut().push(format!("{} dropped", self.name));
        }
    }

    /// Installs an [`Ending`] sink named `name` on `stage`, ending the
    /// subscription in `end`, or its own; returns the slot holding its own.
    pub(super) fn ending(
        stage: &Stage,
        name: &'static str,
        log: &Endings,
        end: Option<&Slot>,
        before: bool,
    ) -> Result<Slot> {
        let slot = Slot::default();
        let sink = stage.add_sink(Ending {
            name,
            log: Rc::clone(log),
            end: Rc::clone(end.unwrap_or(&slot)),
            before,
        })?;
        slot.replace(Some(sink));
        Ok(slot)
    }

    /// On a poisoned stage, which delivers nothing, a subscription ends at
    /// once, dropped or detached, and its sink goes with it.
    #[test]
    fn poisoned_stage_detaches() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, armed) = panicking_resolver(dir.path())?;
        let log = Endings::default();
        let first = ending(&stage, "a", &log, None, false)?;
        let second = ending(&stage, "b", &log, None, false)?;
        armed.store(true, Ordering::Relaxed);
        let read = panic::catch_unwind(AssertUnwindSafe(|| {
            let _ = stage.prim("/P/Inner").expect("a prim path").is_valid();
        }));
        assert!(read.is_err(), "the read's resolver panicked");
        assert!(stage.composition.is_poisoned());
        let first = first.take().expect("installed");
        first.detach().map_err(|(_, error)| error)?;
        drop(second.take());
        assert_eq!(*log.borrow(), ["a dropped", "b dropped"]);
        assert_eq!(recorder_counts(&stage).0, 0);
        Ok(())
    }

    /// A sink that poisons the stage during the delivery a detach makes
    /// first ends the subscription all the same.
    #[test]
    fn poisoned_flush_detaches() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, armed) = panicking_resolver(dir.path())?;
        let poisoning = stage.add_sink(move |stage: &Stage, _: &usd::CommittedChange<'_>| {
            armed.store(true, Ordering::Relaxed);
            let read = panic::catch_unwind(AssertUnwindSafe(|| {
                let _ = stage.prim("/P/Inner").expect("a prim path").is_valid();
            }));
            assert!(read.is_err(), "the read's resolver panicked");
        })?;
        {
            let _layers = stage.layers();
            define_raw(&stage.root_layer(), "/X");
        }
        assert!(!stage.composition.is_poisoned(), "the edit waits for the detach");
        poisoning.detach().map_err(|(_, error)| error)?;
        assert!(stage.composition.is_poisoned());
        Ok(())
    }

    /// The stage over `root` in `dir`, whose other files are `files`, with the
    /// count of the assets it opened.
    pub(super) fn counting_stage(
        dir: &FsPath,
        root: &str,
        files: &[(&str, &str)],
    ) -> Result<(Stage, Arc<AtomicUsize>)> {
        for (name, text) in [("root.usda", root)].iter().chain(files) {
            fs::write(dir.join(name), text)?;
        }
        let (registry, opens) = sdf::layer_registry::tests::counting_registry();
        let root = dir.join("root.usda");
        let stage = Stage::builder().registry(registry).open(root.to_string_lossy())?;
        Ok((stage, opens))
    }

    /// Two payloaded prims, `/P` and `/Q`, and a class `/P` can inherit,
    /// opened through a registry that counts the assets it opens.
    pub(super) fn payload_pair(dir: &FsPath) -> Result<(Stage, Arc<AtomicUsize>)> {
        let root = "#usda 1.0\ndef \"P\" (payload = @p.usda@</X>) {}\ndef \"Q\" (payload = @q.usda@</Y>) {}\nclass \
                    \"Base\" {}\n";
        let files = [
            ("p.usda", "#usda 1.0\ndef \"X\" {\n    def \"C\" {}\n}\n"),
            ("q.usda", "#usda 1.0\ndef \"Y\" {}\n"),
        ];
        let (stage, opens) = counting_stage(dir, root, &files)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        assert!(stage.prim("/Q")?.is_valid()?);
        Ok((stage, opens))
    }
}
