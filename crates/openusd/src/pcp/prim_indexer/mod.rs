//! Task-queue prim indexer (C++ `Pcp_PrimIndexer` port).
//!
//! [`Indexer`] grows a [`PrimIndexGraph`] node-by-node by draining a
//! priority-ordered task queue, mirroring C++ `Pcp_BuildPrimIndex`. The queue
//! follows each composition arc structurally, so reference/payload diamonds — a
//! shared target reached by two arc paths — contribute a node on each path.
//!
//! Ancestral opinions enter through the parent-graph seed (C++
//! `_BuildInitialPrimIndexFromAncestor`): the child takes the parent prim's
//! composed graph with every site path deepened by the child name
//! ([`PrimIndexGraph::append_child_name_to_all_sites`]), so the references and
//! payloads an ancestor introduced are re-evaluated at the deepened path by the
//! same queue. Each node carries its full site layer stack, so deepening only
//! needs to recompute which layers author a spec (`has_specs`).
//!
//! Inherits compose as class-based arcs (C++ `_EvalNodeInherits` →
//! `_AddClassBasedArc`), and a class brought in through a reference is mirrored
//! into the referencing namespace by implied-class propagation (C++
//! `_EvalImpliedClasses` → `_EvalImpliedClassTree`) driven by the queue: an
//! `EvalImpliedClasses` task carries a node's class-based children one level
//! up, repeating until the class reaches the root namespace.
//!
//! An arc whose target is not a root prim is composed as its own sub-index,
//! including the opinions above the target, then grafted under the arc (C++
//! `_AddArc`'s `includeAncestralOpinions` branch → `InsertChildSubgraph`). A
//! borrowed [`Frame`] chain threads the parent graphs back through the nested
//! builds so duplicate-node skipping (C++ `_AddArc`'s `skipDuplicateNodes`)
//! drops a class reached both directly and through an ancestral reference,
//! keeping it grafted once. Ancestral inherits ride the parent-graph seed
//! alongside references and payloads, so a class an ancestor introduces
//! re-evaluates at the child path.
//!
//! Variant sets resolve through a second band of queue tasks
//! (`EvalNodeVariantSets` → `EvalNodeVariantAuthored` →
//! `EvalNodeVariantFallback` → `EvalNodeVariantNoneFound`), weaker than every
//! arc task so the strongest variant selection is known before a variant grafts
//! (C++ `_EvalNodeVariantSets` and friends). The authored/fallback tasks break
//! ties by live node strength, so [`take_best_task`](Indexer::take_best_task)
//! selects the next task with a graph-aware comparator rather than a fixed
//! `Ord`. Selecting a variant grafts the `{set=sel}` site and re-enqueues its
//! own arc and nested-variant tasks, then retries the pending fallback tasks
//! where the variant may bring in a selection (C++ `RetryVariantTasks`). A
//! nested sub-build skips variants (C++
//! `evaluateVariantsAndDynamicPayloads == false`), so when its graph is grafted
//! the top-level build re-evaluates every grafted node's local variant sets and
//! the variant sets authored above it through a parallel ancestral band
//! (`EvalNodeAncestralVariantSets` and friends, C++
//! `_EvalNodeAncestralVariantSets` / `_AddAncestralVariantArc`), stronger than
//! the local variant band but weaker than implied classes. The selection itself
//! is composed by `_ComposeVariantSelection`: the set path is first translated
//! to the strongest node it namespace-maps to, then that node's subtree is
//! searched strong-to-weak, so a stronger frame's selection only wins where the
//! mapping reaches it.
//!
//! Specializes compose as globally-weak class-based arcs (C++
//! `_EvalNodeSpecializes` / `_EvalImpliedSpecializes`). A specializes node is
//! added as an inert placeholder where it is authored and copied under the
//! local root (`_PropagateNodeToRoot`); a specializes authored across a
//! reference is carried to every namespace level by the implied-class mechanism
//! (since specializes are class-based), and each level's placeholder is copied
//! to the root too. The copies are ordered among themselves by the C++
//! `PcpCompareSiblingNodeStrength` comparison, placing the globally-weak band
//! after every other opinion (spec 10.4.1). Propagation is add-if-absent on
//! site, so the first placeholder to reach a root site claims the copy and
//! fixes its origin. A specializes implied to the root from a stronger origin
//! replaces the copy it finds there (C++ `_AddClassBasedArc`).
//!
//! Implied-class tasks drain descendant-before-ancestor and otherwise
//! strongest-first (C++ `Task::PriorityOrder`'s `EvalImpliedClasses` case).
//!
//! The indexer is the sole composition path ([`Indexer::build`] returns `None`
//! only for a genuine cycle or an unestablished seed, which compose to an empty
//! prim index). It composes the root local site; reference, payload, and
//! inherit arcs to either a root-level or a sub-root target (with the ancestral
//! sub-index and duplicate-node skipping); internal references and
//! `defaultPrim` targets; ancestral reference/payload/inherit propagation
//! through the parent-graph seed; implied classes; local and ancestral variant
//! sets (authored and fallback selections, nested variants, a variant set on a
//! sub-root arc target, and the cross-frame selection composition); specializes
//! (direct, local, and implied across a reference chain — including nested
//! specializes chains and a referenced target with local overrides — copied to
//! the root, plus ancestral specializes a child inherits through the
//! seed-deepened parent graph, whose propagated copies re-evaluate their arcs
//! at the deepened path); and relocates (`eval_node_relocations` composes a
//! relocation source as a sub-index and grafts it, with the prohibited-prim
//! elision for salted earth, and `eval_implied_relocations` grafts the implied
//! relocate up to the grandparent). Known gaps with their reasons are tracked
//! inline and in the [`pcp` module docs](super): specializes/inherit authored
//! inside a selected variant, and relationship/connection target remapping
//! through relocates.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, hash_map};
use std::mem;

use crate::sdf::Path;
use crate::sdf::schema::{ChildrenKey, FieldKey};
use crate::tf::Token;
use crate::vt::Value;

use super::compose_site::{collect_payloads_in, compose_references_in};
use super::diagnostics::Diagnostics;
use super::layer_stack::LayerStackId;
use super::mapping::MapFunction;
use super::prim_graph::{ArcType, Node, NodeDesc, NodeFlags, NodeId, PrimIndexGraph, is_class_based_arc};
use super::prim_index::{CompositionContext, Demand, Seeds, first_spec_layer};
use super::{CompositionDiagnostic, LayerId, LayerRead, QueryError, VariantFallbackMap};

mod checks;
mod classes;
mod references;
mod relocates;
mod variants;

/// Maximum composition-arc nesting before the prim is abandoned as a cycle,
/// composing to an empty prim index. Matches C++ `MAX_COMPOSITION_DEPTH`.
const MAX_DEPTH: usize = 100;

/// Each expressed-arc task every build runs, with the field it composes at a
/// node's site.
const EXPRESSED_ARCS: [(TaskKind, &str); 4] = [
    (TaskKind::EvalNodeReferences, FieldKey::References.as_str()),
    (TaskKind::EvalNodePayloads, FieldKey::Payload.as_str()),
    (TaskKind::EvalNodeInherits, FieldKey::InheritPaths.as_str()),
    (TaskKind::EvalNodeSpecializes, FieldKey::Specializes.as_str()),
];

pub(crate) type BuildResult<T> = Result<T, QueryError>;

/// The expression-variable names a prim build's `${VAR}` evaluations read,
/// keyed by the stack whose composed variables they resolved against — the
/// payload of [`BuildOutput::expr_var_deps`], registered with the cached prim's
/// dependencies at the
/// [`IndexStore::insert`](super::index_store::IndexStore::insert) seam. Owns
/// the recording mechanic so every collection site shares one shape: per-stack
/// accumulation that never stores an empty name set.
#[derive(Default)]
pub(crate) struct ExprVarDeps(HashMap<LayerStackId, HashSet<String>>);

impl ExprVarDeps {
    /// Records that an evaluation against `stack`'s composed variables read
    /// `used`. Skips an empty set (a literal value evaluated through the shared
    /// seam) so the map holds only stacks with real dependencies.
    pub(crate) fn record(&mut self, stack: LayerStackId, used: HashSet<String>) {
        if !used.is_empty() {
            self.0.entry(stack).or_default().extend(used);
        }
    }

    /// Merges another collection's reads into this one, per stack.
    pub(crate) fn merge(&mut self, other: ExprVarDeps) {
        for (stack, used) in other.0 {
            self.record(stack, used);
        }
    }
}

impl IntoIterator for ExprVarDeps {
    type Item = (LayerStackId, HashSet<String>);
    type IntoIter = hash_map::IntoIter<LayerStackId, HashSet<String>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

/// The nearest namespace ancestor of `path` (inclusive) whose final component
/// is a variant selection, or `None` if there is none (C++
/// `_FindContainingVariantSelection`).
fn find_containing_variant_selection(path: &Path) -> Option<Path> {
    path.ancestors().find(Path::is_variant_selection)
}

/// Maps a class-arc parent site back across the arc to the site to inherit (C++
/// `_DetermineInheritPath`), returning `None` when the parent is outside the
/// arc's co-domain.
///
/// Variant selections address opinion storage in a layer but are not part of
/// composed namespace, so they must never appear in mapping-function paths. To
/// add a class arc at a variant-selection site we strip the selections before
/// mapping and re-add the nearest containing selection afterwards.
fn determine_inherit_path(parent_path: &Path, inherit_map: &MapFunction) -> Option<Path> {
    if !parent_path.has_variant_selection() {
        return inherit_map.map_target_to_source(parent_path);
    }
    let var_path = find_containing_variant_selection(parent_path)?;
    let stripped = parent_path.strip_variant_selections();
    let mapped = inherit_map.map_target_to_source(&stripped)?;
    Some(
        mapped
            .replace_prefix(&var_path.strip_variant_selections(), &var_path)
            .unwrap_or(mapped),
    )
}

/// A borrowed parent-frame in the recursive sub-index build chain (C++
/// `PcpPrimIndex_StackFrame`).
///
/// When an arc target needs ancestral opinions (`includeAncestralOpinions`),
/// the target is composed as its own sub-index by a nested [`Indexer`], then
/// grafted under the arc's parent. The nested indexer carries a `Frame` back to
/// the graph that introduced the arc, so cross-frame duplicate-node skipping
/// (C++ `_AddArc`'s `skipDuplicateNodes` search) can reach the parent graph's
/// already-composed nodes — the mechanism that keeps a class reached both
/// directly and through an ancestral reference from grafting twice.
struct Frame<'f> {
    /// The path the sub-index this frame introduces was requested at (C++
    /// `PcpPrimIndex_StackFrame::requestedSite.path`), used to deepen a
    /// cross-frame site lookup by the suffix the request adds.
    requested_path: Path,
    /// The path the parent graph is rooted at (its local-root site path), the
    /// prefix replaced out of a cross-frame lookup.
    root_path: Path,
    /// The node of the parent graph the sub-build's arc is added under (C++
    /// `PcpPrimIndex_StackFrame::parentNode`).
    parent: NodeId,
    /// The parent graph, searched for an existing node at the (prefix-replaced)
    /// site during duplicate-node skipping.
    graph: &'f PrimIndexGraph,
    /// The arc that introduced this sub-build, used to label a cross-frame
    /// cycle chain ([`cycle_error`](Indexer::cycle_error)).
    arc: ArcType,
    /// Whether duplicate-node skipping is in force for the sub-build this frame
    /// introduces, inherited from the arc that spawned it (C++ `_AddArc`'s
    /// `skipDuplicateNodes`). The top-level build has no frame and never skips.
    skip: bool,
    /// The next parent frame, or `None` at the top-level build.
    previous: Option<&'f Frame<'f>>,
}

/// A queued unit of composition work on one node (C++ `Pcp_PrimIndexer::Task`).
///
/// [`take_best_task`](Indexer::take_best_task) drains the highest-priority
/// task: stronger [`kind`](Self::kind) first (C++ `Task::Type`), then a
/// per-kind tiebreak. The order-independent reference/payload/inherit tasks
/// tiebreak on node index; the variant tasks carry a [`variant`](Self::variant)
/// set and tiebreak on live node strength then `(vset_path, vset_num)` (C++
/// `Task::PriorityOrder`).
#[derive(Clone, PartialEq, Eq)]
struct Task {
    kind: TaskKind,
    node: NodeId,
    /// The variant set a variant task evaluates; `None` for every other kind.
    variant: Option<VariantTask>,
}

impl Task {
    /// A non-variant task on `node`.
    fn new(kind: TaskKind, node: NodeId) -> Self {
        Task {
            kind,
            node,
            variant: None,
        }
    }

    /// A variant task on `node` evaluating `vt`.
    fn variant(kind: TaskKind, node: NodeId, vt: VariantTask) -> Self {
        Task {
            kind,
            node,
            variant: Some(vt),
        }
    }
}

/// The variant set a variant task is evaluating (C++ `Task`'s `vsetPath` /
/// `vsetName` / `vsetNum`).
#[derive(Clone, PartialEq, Eq)]
struct VariantTask {
    /// The site path the variant set is authored at (the prim path for a local
    /// variant set).
    vset_path: Path,
    /// The variant set name.
    vset_name: Token,
    /// The set's position in the prim's `variantSetNames`; a lower number is
    /// stronger (C++ `vsetNum`).
    vset_num: u16,
}

/// The ported task kinds, ordered weakest-priority first so a higher
/// discriminant drains first (C++ `Task::Type`, whose numeric order runs
/// strongest-to-weakest). Variant tasks are weaker than implied classes: a
/// variant selection can depend on a stronger arc, so the arc structure is
/// composed before variants resolve.
// The `Eval` prefix mirrors the C++ `Task::Type` names.
#[allow(clippy::enum_variant_names)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum TaskKind {
    /// Report a reference or payload node whose target composes no prim spec
    /// (C++ `EvalUnresolvedPrimPathError`). It is the weakest task: every
    /// source of opinions, variants included, is in the graph before it runs.
    EvalUnresolvedPrimPath,
    /// A variant set whose fallback search also came up empty; a placeholder
    /// kept only so [`retry_variant_tasks`](Indexer::retry_variant_tasks) can
    /// re-promote it once a newly selected variant introduces opinions.
    EvalNodeVariantNoneFound,
    /// Evaluate the fallback selection for a variant set with no authored one.
    EvalNodeVariantFallback,
    /// Evaluate the authored selection for a variant set.
    EvalNodeVariantAuthored,
    /// Find the variant sets authored at a node's site.
    EvalNodeVariantSets,
    /// The ancestral analog of
    /// [`EvalNodeVariantNoneFound`](Self::EvalNodeVariantNoneFound): a fallback
    /// search for a variant set authored above the node came up empty.
    EvalNodeAncestralVariantNoneFound,
    /// Evaluate the fallback selection for an ancestral variant set.
    EvalNodeAncestralVariantFallback,
    /// Evaluate the authored selection for an ancestral variant set.
    EvalNodeAncestralVariantAuthored,
    /// Find the variant sets authored at a node's namespace ancestors, then
    /// re-expand them at the node's depth (C++
    /// `_EvalNodeAncestralVariantSets`). Stronger than the local variant band
    /// but weaker than implied classes, so a sub-index's ancestral variant
    /// selection resolves after its arc structure.
    EvalNodeAncestralVariantSets,
    /// Propagate a node's class-based children one level up toward the root.
    EvalImpliedClasses,
    /// Copy the specializes nodes in a grafted subtree under the root for
    /// strength ordering (C++ `EvalImpliedSpecializes`). Weaker than
    /// `EvalNodeSpecializes` but stronger than the implied-class cascade, so a
    /// specializes arc is fully composed before its copy is placed.
    EvalImpliedSpecializes,
    /// Evaluate the specializes authored at the node's site.
    EvalNodeSpecializes,
    /// Evaluate the inherits authored at the node's site.
    EvalNodeInherits,
    /// Evaluate the payloads authored at the node's site.
    EvalNodePayloads,
    /// Evaluate the references authored at the node's site.
    EvalNodeReferences,
    /// Propagate a relocate arc up to the grandparent (C++
    /// `EvalImpliedRelocations`, task bit `1<<1`).
    EvalImpliedRelocations,
    /// Add a relocate arc back to the source for a node at a relocation target
    /// (C++ `EvalRelocations`, task bit `1<<0`, the strongest task).
    EvalNodeRelocations,
}

/// What grafting an ancestral sub-index produced: the grafted node, and
/// whether *that* sub-build hit an arc cycle.
///
/// The flag answers for *this* sub-build alone, which is what a sub-root
/// reference needs: when composing its own target hit a cycle and grafted no
/// node, the arc reports the unresolved prim path itself.
struct GraftOutcome {
    node: Option<NodeId>,
    hit_cycle: bool,
}

/// The result of composing one prim: the graph and the recoverable composition
/// errors recorded along the way (C++ `Pcp_PrimIndexer`'s `allErrors`).
///
/// The graph is `None` only for an unestablished seed or the runaway-depth
/// backstop, which the cache treats as an empty prim index. An arc whose target
/// cannot be resolved is recorded in `errors` and skipped, so the prim still
/// composes — the errors travel alongside a real graph, not in place of it. A
/// nested sub-build returns its own [`BuildOutput`]; the caller merges its
/// `errors` into its own before using the `graph`.
pub(crate) struct BuildOutput {
    pub(crate) graph: Option<PrimIndexGraph>,
    pub(crate) errors: Diagnostics,
    /// Whether the build dropped a cycle-closing arc, so a sub-root reference
    /// that grafted nothing can tell an unresolvable target from a cyclic one.
    pub(crate) hit_cycle: bool,
    /// Whether the built prim introduces a payload, included or not
    /// ([`PrimIndex::has_payloads`](super::PrimIndex::has_payloads)). Merged up
    /// from an arc target's sub-build once its graph is grafted.
    pub(crate) has_payloads: bool,
    /// Whether the build met a payload
    /// ([`PrimIndex::reads_load_rule`](super::PrimIndex::reads_load_rule)).
    /// Merged up from every nested sub-build.
    pub(crate) reads_load_rule: bool,
    /// Whether a nested build met a spec that authors `instanceable`, true or
    /// false, at a site of its graph. Merged up from an arc target's sub-build
    /// once its graph is grafted.
    pub(crate) authors_instanceable: bool,
    /// [`Demand`]s raised by a reference/payload arc whose target layer is not
    /// yet loaded. Non-empty means the build is incomplete and its `graph` must
    /// not be cached; the cache loads these and recomposes.
    pub(crate) pending_loads: Vec<Demand>,
    /// The expression-variable names this build's `${VAR}` evaluations read —
    /// reference/payload asset paths and variant selections, successes and
    /// failures alike — keyed by the stack whose composed variables they
    /// resolved against. Registered with the cached prim's dependencies so a
    /// variable edit resyncs exactly the prims that read it (C++
    /// `PcpExpressionVariablesDependencyData`); merged up from nested
    /// sub-builds like [`errors`](Self::errors).
    pub(crate) expr_var_deps: ExprVarDeps,
    /// How many nodes of shared data this build copied to add its own to the
    /// graph it was seeded with, 0 when it still shares the seed's or had no
    /// seed. The cache totals these
    /// ([`IndexCache::graph_stats`](super::IndexCache::graph_stats)).
    pub(crate) nodes_copied: usize,
}

/// The shared, read-only inputs to a prim build — the same across every nested
/// sub-build (C++ `PcpPrimIndexInputs` plus the `PcpCache` it reads). All
/// borrows or `Copy` values, so it is `Copy` and threads into a sub-build
/// unchanged.
#[derive(Clone, Copy)]
struct Inputs<'a> {
    /// The layer stack being composed.
    stack: LayerRead<'a>,
    /// Composition context flowing from the parent prim.
    ctx: &'a CompositionContext,
    /// The stage's variant fallbacks (C++
    /// `PcpPrimIndexInputs::variantFallbacks`).
    variant_fallbacks: &'a VariantFallbackMap,
    /// The cached indices of the top-level build's prim and of its parent,
    /// whose index seeds this child's graph (C++
    /// `_BuildInitialPrimIndexFromAncestor`).
    seeds: Seeds<'a>,
    /// Whether payload arcs are expanded during composition — the per-path
    /// decision for the site being built (`IndexCache::is_loaded`), not
    /// something `ctx` carries, since a sibling prim can resolve differently.
    load_payloads: bool,
}

/// The site this build composes (C++ `PcpLayerStackSite`): the layer stack the
/// root `L` site scans together with the prim path, set per (sub-)build.
struct Site {
    /// Handle to the layer stack the root `L` site scans (the stage root layer
    /// stack for a stage prim, or a referenced asset's sublayer stack for an
    /// arc target). Resolve to members through [`Inputs::stack`]. When this is
    /// [`LayerStackId::ROOT`] the build composes against the stage root layer
    /// stack — the only case where the cached `seeds` apply.
    ambient: LayerStackId,
    /// The path this build composes — the graph's local-root site path. Set at
    /// the start of [`build`](Indexer::build) and used as the current-graph
    /// root in cross-frame duplicate-node lookups.
    path: Path,
}

/// Composes a single prim by draining a task queue over a composition graph
/// grown node-by-node (C++ `Pcp_PrimIndexer`).
///
/// All borrowed inputs are shared references, so each build is an independent
/// pure function over the layer stack and incoming context, which
/// [`IndexCache::prefetch`](super::IndexCache::prefetch) runs for sibling
/// prims on several threads.
pub(crate) struct Indexer<'a, 'f> {
    /// Shared read-only inputs (layer stack, context, cached indices).
    inputs: Inputs<'a>,
    /// The site (ambient layer stack + path) this build composes.
    site: Site,
    /// The parent frame for a recursive sub-index build, or `None` at the
    /// top-level build (C++ `Pcp_PrimIndexer::previousFrame`).
    frame: Option<&'f Frame<'f>>,
    /// Sub-index nesting depth; a build exceeding [`MAX_DEPTH`] is abandoned,
    /// bounding true composition cycles.
    frame_depth: usize,
    /// The graph grown so far.
    output: PrimIndexGraph,
    /// Open composition tasks. The highest-priority task is selected on each
    /// drain by [`take_best_task`](Self::take_best_task) (C++
    /// `Pcp_PrimIndexer`'s `Task::PriorityOrder` heap) rather than a fixed
    /// `Ord`, because variant tasks break ties by live node strength, which a
    /// standalone `Ord` cannot see.
    tasks: Vec<Task>,
    /// `(node, kind)` pairs already enqueued for an implied-class or
    /// implied-specializes task (C++ `taskUniq`): implied propagation
    /// re-reaches the same node from several arcs, so the task is deduplicated
    /// to avoid redundant work. Keyed by kind so a node can carry one of each.
    implied_seen: HashSet<(NodeId, TaskKind)>,
    /// Whether this build's root (local) node may contribute its own specs (C++
    /// `rootNodeShouldContributeSpecs`). A relocation source is composed as a
    /// sub-index with this `false`, so its direct site is inert (salted earth)
    /// while its ancestral arc children still contribute (spooky ancestors).
    root_contributes: bool,
    /// Recoverable composition errors collected during the build (C++
    /// `Pcp_PrimIndexer`'s `allErrors`). An arc whose target cannot be resolved
    /// records its error here and contributes nothing, so the rest of the prim
    /// still composes; the cache retains these as stage composition
    /// diagnostics. Errors from nested sub-builds are merged in at their call
    /// sites.
    errors: Diagnostics,
    /// Whether this build dropped a cycle-closing arc, set where the arc is
    /// dropped. A sub-root reference whose graft kept nothing is reported as
    /// unresolved only when this is set, so it is composition state rather than
    /// a property of the diagnostics the build happened to record.
    hit_cycle: bool,
    /// Whether the prim this build composes introduces a payload (see
    /// [`BuildOutput::has_payloads`]).
    has_payloads: bool,
    /// Whether this build met a payload (see
    /// [`BuildOutput::reads_load_rule`]), in this build or one nested in it.
    reads_load_rule: bool,
    /// Whether this build met a spec that authors `instanceable` (see
    /// [`BuildOutput::authors_instanceable`]).
    authors_instanceable: bool,
    /// [`Demand`]s a reference/payload arc raised for a target layer that is
    /// not yet loaded. Returned in [`BuildOutput`] (like
    /// [`errors`](Self::errors)) — a non-empty list means the build is
    /// incomplete and its graph must not be cached; the cache loads these and
    /// recomposes. Nested sub-builds merge theirs up at their call sites.
    pending_loads: Vec<Demand>,
    /// The expression-variable names this build's `${VAR}` evaluations read,
    /// per resolving stack (see [`BuildOutput::expr_var_deps`]). Accumulated as
    /// an owned field like [`errors`](Self::errors), so a build stays a pure
    /// function of its `&`-inputs.
    expr_var_deps: ExprVarDeps,
    /// The cached parent graph this build was seeded from, when it was: the
    /// one whose node data the output shares until it adds a node.
    seed: Option<&'a PrimIndexGraph>,
    /// The place each node of [`seed`](Self::seed) has in its strength order,
    /// by arena index. Empty where the two orders agree, or no two tasks need
    /// it.
    seed_ranks: Vec<usize>,
    /// Invalid-opinion-at-relocation-source errors deferred until the build
    /// finishes, paired with the relocate node they were detected on. A
    /// relocate composed under a culled branch (an empty ancestral reference at
    /// the relocation target) reports no error, so only entries whose node
    /// survives (is not culled) are kept — matching C++'s per-contributing-arc
    /// reporting.
    pending_relocation_diagnostics: Vec<(NodeId, CompositionDiagnostic)>,
}

impl<'a, 'f> Indexer<'a, 'f> {
    pub(crate) fn new(
        stack: LayerRead<'a>,
        ctx: &'a CompositionContext,
        variant_fallbacks: &'a VariantFallbackMap,
        seeds: Seeds<'a>,
        ambient: LayerStackId,
        load_payloads: bool,
    ) -> Self {
        Self {
            inputs: Inputs {
                stack,
                ctx,
                variant_fallbacks,
                seeds,
                load_payloads,
            },
            site: Site {
                ambient,
                path: Path::abs_root(),
            },
            frame: None,
            frame_depth: 0,
            output: PrimIndexGraph::default(),
            tasks: Vec::new(),
            implied_seen: HashSet::new(),
            root_contributes: true,
            errors: Diagnostics::default(),
            hit_cycle: false,
            has_payloads: false,
            reads_load_rule: false,
            authors_instanceable: false,
            pending_loads: Vec::new(),
            expr_var_deps: ExprVarDeps::default(),
            seed: None,
            seed_ranks: Vec::new(),
            pending_relocation_diagnostics: Vec::new(),
        }
    }

    /// Packages the build's accumulated outputs around `graph` — the single
    /// construction point for a [`BuildOutput`]. `None` is the abandoned build
    /// (unestablished seed, runaway depth); a completed build goes through
    /// [`finish_built`](Self::finish_built).
    fn finish(self, graph: Option<PrimIndexGraph>) -> BuildOutput {
        let nodes_copied = match (&graph, self.seed) {
            (Some(graph), Some(seed)) if !graph.shares_data_with(seed) => seed.len(),
            _ => 0,
        };
        BuildOutput {
            graph,
            errors: self.errors,
            hit_cycle: self.hit_cycle,
            has_payloads: self.has_payloads,
            reads_load_rule: self.reads_load_rule,
            authors_instanceable: self.authors_instanceable,
            pending_loads: self.pending_loads,
            expr_var_deps: self.expr_var_deps,
            nodes_copied,
        }
    }

    /// Packages the build's accumulated outputs around its own composed graph.
    fn finish_built(mut self) -> BuildOutput {
        let mut graph = mem::take(&mut self.output);
        // An unreadable opinion counts as `true`, which hides less.
        if self.frame.is_none()
            && graph.has_relocates()
            && graph.shared_reads().next().is_some()
            && self.composes_instanceable(&graph).unwrap_or(true)
        {
            graph.mark_instanceable();
        }
        graph.finalize_non_site_deps();
        self.finish(Some(graph))
    }

    /// Composes `path` into a prim index graph, returning the graph and the
    /// recoverable composition errors collected along the way (an arc whose
    /// target cannot be resolved is recorded and skipped, so the rest of the
    /// prim still composes). The graph is `None` when the seed cannot be
    /// established or the runaway nesting backstop trips, which the cache
    /// treats as an empty prim index. A composition cycle is likewise recorded
    /// as [`CompositionDiagnostic::ArcCycle`] and the cycle-closing arc dropped
    /// ([`closes_cycle`](Self::closes_cycle)), so the rest of the prim still
    /// composes.
    pub(crate) fn build(mut self, path: &Path) -> BuildResult<BuildOutput> {
        // Backstop pathological growth that site-identity cycle detection
        // cannot catch — an unbounded chain of ever-deeper sites that never
        // repeats.
        if self.frame_depth > MAX_DEPTH {
            return Ok(self.finish(None));
        }
        self.site.path = path.clone();

        // Seed the graph: a root prim starts empty (just its local site); a
        // child prim is seeded with its parent's graph for ancestral opinions.
        if !self.seed(path)? {
            return Ok(self.finish(None));
        }

        // The local (root) site is made inert — neither contributing opinions
        // nor expressing arcs — in two cases:
        //   * a relocation source composed as a sub-index (salted earth drops
        //     the source's own opinion while its ancestral arc children still
        //     contribute, C++ `rootNodeShouldContributeSpecs`);
        //   * a prim inside an instance (spec 11.3.3): an instance descendant's
        //     local opinions and the arcs they spawn are discarded, so the
        //     subtree composes only from the shared arcs the instance brings
        //     in.
        // The context is the composed prim's own, so the second case holds for
        // the build of that prim alone.
        if !self.root_contributes || (self.frame.is_none() && self.inputs.ctx.within_instance()) {
            let local_root = self.output.local_root();
            if local_root.is_valid() {
                self.output.mark(local_root, NodeFlags::INERT);
                // A relocate source / salted-earth root is restricted at its
                // own depth so its ancestral opinions still contribute (the
                // spooky ancestors a relocation pulls through, C++
                // `rootNodeShouldContributeSpecs == false` → restriction
                // depth = the source path's element count). An instance
                // descendant is fully suppressed instead, so it keeps the
                // depth-0 inert default.
                // The depth an instance above restricted it at stands.
                if !self.root_contributes && self.node(local_root).restriction_depth() == 0 {
                    self.output
                        .set_restriction_depth(local_root, path.element_count() as u16);
                }
            }
        }

        // Salted-earth prohibition (C++ `_ElidePrimIndexIfProhibited`): if a
        // non-inert node sits at a relocation source in its layer stack, this
        // prim is a prohibited namespace child and contributes nothing.
        if self.elide_if_prohibited() {
            // The nodes still say whether a spec stands at their sites, which
            // the unresolved-prim-path check of an arc to this prim reads.
            for i in 0..self.output.len() {
                self.rescan_specs(NodeId(i as u32));
            }
            self.output.finalize_strength_order();
            return Ok(self.finish_built());
        }

        // Recompute `has_specs` at the seeded paths and enqueue the
        // spec-bearing nodes' expressed-arc tasks (the root node and every
        // seeded ancestral one).
        self.scan_and_enqueue();
        if let Some(seed) = self.seed
            && self.tasks.len() > 1
            && !seed.strength_order().is_sorted()
        {
            self.seed_ranks = seed.strength_ranks();
        }

        // Drain the queue. Each handler may append nodes and enqueue further
        // work; a not-yet-ported case leaves its arc uncomposed (see the
        // `TODO`s in the handlers) rather than aborting the whole prim.
        while let Some(task) = self.take_best_task() {
            match task.kind {
                TaskKind::EvalNodeRelocations => self.eval_node_relocations(task.node)?,
                TaskKind::EvalImpliedRelocations => self.eval_implied_relocations(task.node)?,
                TaskKind::EvalNodeReferences | TaskKind::EvalNodePayloads => self.eval_arcs(task.node, task.kind)?,
                TaskKind::EvalNodeInherits => {
                    self.eval_class_arcs(task.node, FieldKey::InheritPaths, ArcType::Inherit)?;
                }
                TaskKind::EvalNodeSpecializes => {
                    self.eval_class_arcs(task.node, FieldKey::Specializes, ArcType::Specialize)?;
                }
                TaskKind::EvalImpliedClasses => {
                    self.implied_seen.remove(&(task.node, TaskKind::EvalImpliedClasses));
                    self.eval_implied_classes(task.node)?;
                }
                TaskKind::EvalImpliedSpecializes => {
                    self.implied_seen.remove(&(task.node, TaskKind::EvalImpliedSpecializes));
                    self.eval_implied_specializes(task.node)?;
                }
                TaskKind::EvalNodeVariantSets => self.eval_node_variant_sets(task.node)?,
                TaskKind::EvalNodeAncestralVariantSets => self.eval_node_ancestral_variant_sets(task.node)?,
                TaskKind::EvalNodeVariantAuthored => {
                    self.eval_node_authored_variant(task.node, &task.variant, false)?;
                }
                TaskKind::EvalNodeAncestralVariantAuthored => {
                    self.eval_node_authored_variant(task.node, &task.variant, true)?;
                }
                TaskKind::EvalNodeVariantFallback => {
                    self.eval_node_fallback_variant(task.node, &task.variant, false)?;
                }
                TaskKind::EvalNodeAncestralVariantFallback => {
                    self.eval_node_fallback_variant(task.node, &task.variant, true)?;
                }
                // Placeholders kept only for `retry_variant_tasks`; nothing to
                // do.
                TaskKind::EvalNodeVariantNoneFound | TaskKind::EvalNodeAncestralVariantNoneFound => {}
                TaskKind::EvalUnresolvedPrimPath => self.eval_unresolved_prim_path(task.node),
            }
        }

        // Keep only the relocation-source-opinion errors whose relocate node
        // survived composition; one composed under a culled branch (an empty
        // ancestral reference at the relocation target) reports nothing.
        for (node, error) in mem::take(&mut self.pending_relocation_diagnostics) {
            if !self.node(node).is_culled() {
                self.errors.report(error);
            }
        }

        // Specializes nodes were copied under the local root (C++
        // `_PropagateNodeToRoot`), so the strength-order DFS places that
        // globally-weak band (spec 10.4.1) last.
        self.output.finalize_strength_order();
        Ok(self.finish_built())
    }

    /// Builds the initial graph for `path` (C++
    /// `_BuildInitialPrimIndexFromAncestor` plus the root-node setup). Returns
    /// `false` to abandon the prim.
    ///
    /// A root prim (parent is the pseudo-root) seeds an empty graph with just
    /// its local site. A child prim takes its already-composed parent's graph
    /// with every site path deepened by the child name, so the references and
    /// payloads an ancestor introduced re-evaluate at this prim's depth. A
    /// representative layer id for the synthetic, inert tree root. The root
    /// never contributes opinions, so any ambient member serves; this keeps its
    /// `same_site`/dump identity sensible.
    fn root_layer_id(&self) -> LayerId {
        self.inputs.stack.layer_stack_root(self.site.ambient)
    }

    fn seed(&mut self, path: &Path) -> BuildResult<bool> {
        let parent = path.parent();
        // A variant selection path takes no ancestral opinions (C++
        // `Pcp_BuildPrimIndex`): composing its parent prim evaluates the
        // variant arc, which already accounts for them.
        let needs_ancestor = !path.is_variant_selection() && matches!(&parent, Some(p) if !p.is_abs_root());

        if !needs_ancestor {
            // Root prim or variant selection: synthetic inert root plus a local
            // site scanning ambient.
            self.output
                .init_root(self.site.ambient, self.root_layer_id(), path.clone());
            self.add_local_root(path);
            return Ok(true);
        }

        let parent = parent.expect("checked by needs_ancestor");
        // The parent's composed graph seeds this child. At the top-level build
        // in the stage root layer stack it is read from the stage cache, and
        // the child shares its node data until it adds a node of its own; in a
        // recursive sub-index build it is composed afresh in the same ambient,
        // reusing the frame chain so duplicate-node skipping (C++
        // `_BuildInitialPrimIndexFromAncestor`'s else-branch
        // `Pcp_BuildPrimIndex(parentSite, …, previousFrame)`) applies.
        //
        // Every site deepens by the child's name, relocate nodes and the culled
        // subtrees relocation elision produces included: a deepened node
        // re-evaluates through the queue (C++ `AddTasksForRootNode`'s recursive
        // `_ScanArcs`). Deepening keeps each node's full site layer stack; the
        // set of layers that author a spec changes at the deeper path, so
        // `scan_and_enqueue` recomputes `has_specs` for every node that had
        // one, inert placeholders included.
        self.output = if self.frame.is_none() && self.site.ambient == LayerStackId::ROOT {
            let Some(parent_index) = self.inputs.seeds.parent else {
                return Ok(false);
            };
            let seed = parent_index.graph();
            self.seed = Some(seed);
            seed.seed_child(path)
        } else {
            let out = self.compose_ancestral_subindex(&parent)?;
            // A build outside any frame reads the variant sets in the place of
            // `instanceable`, so it tells nothing of the latter.
            let authored = out.authors_instanceable || self.frame.is_none();
            let Some(mut graph) = self.merge_subindex(out) else {
                return Ok(false);
            };
            self.suppress_instance_local(&mut graph, &parent, authored)?;
            graph.append_child_name_to_all_sites(path);
            graph
        };

        // The parent may have had no local opinion, leaving no Root site to
        // become this child's local root. Ensure one exists so a local opinion
        // authored only at this child still composes.
        if !self.output.local_root().is_valid() {
            self.add_local_root(path);
        }
        Ok(true)
    }

    /// Makes the opinions local to the prim at `path` inert in its `graph` when
    /// it is an instance, so the children composed from the graph take only what
    /// the instance shares (the end of C++
    /// `_BuildInitialPrimIndexFromAncestor`).
    ///
    /// A nested build may elide the arc that makes a prim an instance, because
    /// the build around it already holds that arc's site. Whether an ancestor
    /// of the composed prim is an instance is therefore read from the context.
    ///
    /// `authored` is false only where no node of `graph` that contributes
    /// authors `instanceable`.
    fn suppress_instance_local(&self, graph: &mut PrimIndexGraph, path: &Path, authored: bool) -> BuildResult<()> {
        debug_assert!(
            authored || !matches!(self.composes_instanceable(graph), Ok(true)),
            "the scan of {path} missed an `instanceable` opinion"
        );
        let encloses = self.site.ambient == LayerStackId::ROOT
            && self
                .inputs
                .seeds
                .parent
                .and_then(|parent| parent.source_path())
                .is_some_and(|source| source.has_prefix(path));
        let candidate = if encloses {
            self.inputs.ctx.is_beneath(path)
        } else {
            authored
        };
        if !candidate {
            return Ok(());
        }
        let reads: Vec<_> = graph.shared_reads().collect();
        // A site that holds a spec shares it.
        let shares = encloses || reads.iter().any(|read| read.present);
        if !reads.is_empty() {
            if !encloses {
                // An unreadable opinion fails the build only where the graph
                // has content to share. Elsewhere it counts as `true`, since a
                // spec at one of the sites can make it matter.
                match self.composes_instanceable(graph) {
                    Err(error) if shares => return Err(error),
                    Ok(false) => return Ok(()),
                    _ => {}
                }
            }
            graph.non_site_deps_mut().shared.extend(reads);
        }
        if !shares {
            return Ok(());
        }
        for id in graph.unshared_nodes() {
            // The variant sets above the instance still select for the node,
            // unless it was restricted above.
            if graph.restrict(id) {
                graph.mark(id, NodeFlags::INERT);
                let node = graph.node(id);
                let site = (node.layer_stack_id(), node.path().clone());
                graph.non_site_deps_mut().instances.push(site);
            }
        }
        Ok(())
    }

    /// Whether the strongest `instanceable` opinion `graph` composes is `true`
    /// (the second half of C++ `Pcp_PrimIndexIsInstanceable`).
    fn composes_instanceable(&self, graph: &PrimIndexGraph) -> BuildResult<bool> {
        let field = FieldKey::Instanceable.as_str();
        for &id in graph.strength_order() {
            let node = graph.node(id);
            if !node.contributes() {
                continue;
            }
            let members = self.inputs.stack.layer_stack(node.layer_stack_id());
            for &(layer, _) in members.iter().skip(usize::from(node.spec_from())) {
                if let Some(value) = self.inputs.stack.layer(layer).data().try_field(node.path(), field)? {
                    return Ok(matches!(value.as_ref(), Value::Bool(true)));
                }
            }
        }
        Ok(false)
    }

    /// Adds the node `desc` describes under `parent` as a new arc of the prim,
    /// a direct dependency of it
    /// ([`TRANSITIVE_DIRECT`](NodeFlags::TRANSITIVE_DIRECT), C++ `_AddArc`).
    fn add_arc(&mut self, parent: NodeId, mut desc: NodeDesc) -> NodeId {
        desc.flags |= NodeFlags::TRANSITIVE_DIRECT;
        self.output.add_child(parent, desc)
    }

    /// Adds the prim's local site: a `Root` node over the full ambient layer
    /// stack. Its `has_specs` is computed with every other node's in
    /// `scan_and_enqueue`.
    fn add_local_root(&mut self, path: &Path) {
        let local_root = NodeDesc::new(
            self.site.ambient,
            self.root_layer_id(),
            path.clone(),
            ArcType::Root,
            MapFunction::identity(),
        );
        self.output.add_child(NodeId::INVALID, local_root);
    }

    /// Whether duplicate-node skipping is in force for this build, taken from
    /// the frame the arc that spawned it created (C++
    /// `previousFrame->skipDuplicateNodes`). The top-level build has no frame
    /// and never skips.
    fn frame_skip(&self) -> bool {
        self.frame.is_some_and(|f| f.skip)
    }

    /// Builds a nested sub-indexer one frame deeper, sharing this build's layer
    /// stack, context, and cache. The caller supplies the ambient stack and the
    /// parent-frame chain (which carries the duplicate-node skip flag).
    fn new_sub<'g>(
        &self,
        ambient: LayerStackId,
        frame: Option<&'g Frame<'g>>,
        root_contributes: bool,
    ) -> Indexer<'a, 'g> {
        // TODO: every nested build takes the composed prim's own inclusion
        // decision. C++ decides each payload by its inclusion path, the
        // node's path mapped back across the stack frames to the composed
        // namespace (`Pcp_PrimIndexer::MapNodePathToPayloadInclusionPath`),
        // and always includes one whose path does not map, such as a payload
        // an ancestor of a sub-root arc target authors. Porting it needs the
        // load rules in the build's inputs in place of one decision. Once
        // ported, `reads_load_rule` equals `has_payloads`.
        let mut sub = Indexer::new(
            self.inputs.stack,
            self.inputs.ctx,
            self.inputs.variant_fallbacks,
            self.inputs.seeds,
            ambient,
            self.inputs.load_payloads,
        );
        sub.frame = frame;
        sub.frame_depth = self.frame_depth + 1;
        sub.root_contributes = root_contributes;
        sub
    }

    /// Composes the ancestral parent of a sub-index in the same ambient,
    /// reusing the current frame chain (C++
    /// `_BuildInitialPrimIndexFromAncestor`'s else-branch
    /// `Pcp_BuildPrimIndex(parentSite, …, previousFrame)`). Returns the
    /// composed graph (`None` when the parent cannot be composed — a cycle /
    /// unestablished seed) and the sub-build's recoverable errors, which the
    /// caller merges into its own.
    fn compose_ancestral_subindex(&self, parent: &Path) -> BuildResult<BuildOutput> {
        self.new_sub(self.site.ambient, self.frame, true).build(parent)
    }

    /// Composes the target of an arc under `parent` as its own sub-index,
    /// including the ancestral opinions above the target (C++ `_AddArc`'s
    /// `includeAncestralOpinions` branch). A fresh [`Frame`] threads this graph
    /// back to the nested build so duplicate-node skipping can reach the nodes
    /// already composed here.
    /// Returns the composed graph (`None` when the target cannot be composed —
    /// a cycle / unestablished seed) and the sub-build's recoverable errors,
    /// which the caller merges into its own.
    fn compose_subindex(
        &self,
        parent: NodeId,
        target: &Path,
        ambient: LayerStackId,
        skip: bool,
        root_contributes: bool,
        arc: ArcType,
    ) -> BuildResult<BuildOutput> {
        let frame = Frame {
            requested_path: target.clone(),
            root_path: self.site.path.clone(),
            parent,
            graph: &self.output,
            arc,
            skip,
            previous: self.frame,
        };
        self.new_sub(ambient, Some(&frame), root_contributes).build(target)
    }

    /// Merges a completed sub-build's recoverable errors into this build and
    /// returns its graph, so each call site handles only the `Option<graph>`.
    fn merge_subindex(&mut self, out: BuildOutput) -> Option<PrimIndexGraph> {
        self.errors.extend(out.errors);
        // A cycle a nested build hit is one this build hit: the arc it dropped
        // is missing from the graph being merged in here.
        self.hit_cycle |= out.hit_cycle;
        // A payload a nested build met is decided by this prim's load rule.
        self.reads_load_rule |= out.reads_load_rule;
        // A layer demanded only inside the sub-build is still needed to compose
        // this prim, so carry the demand up even when the sub-build's graph is
        // `None` (the sub-build was itself left incomplete by the missing
        // layer).
        self.pending_loads.extend(out.pending_loads);
        // A variable read only inside the sub-build (an ancestral arc's
        // `${VAR}` asset path, a nested variant selection) is still this prim's
        // dependency: editing it must resync this prim, whose cached entry is
        // where the merged map registers.
        self.expr_var_deps.merge(out.expr_var_deps);
        // A dependency the sub-build recorded is still this prim's, so carry it
        // up before the graph is grafted: a muted target it skipped
        // (loaded-but-empty by `LayerId`, never-loaded by canonical identifier)
        // any layer whose `defaultPrim` it consulted, any variant set it left
        // to a fallback, and any instance whose opinions it silenced. Adopting
        // the sub-build's handle when this graph has none keeps the two
        // sharing one allocation — the seed path takes that branch and then
        // adopts the graph itself.
        if let Some(sub) = out.graph.as_ref().and_then(PrimIndexGraph::non_site_deps_shared) {
            if self.output.non_site_deps_shared().is_some() {
                let merged = self.output.non_site_deps_mut();
                merged.muted_external.extend(sub.muted_external.iter().copied());
                merged.muted_unloaded.extend(sub.muted_unloaded.iter().cloned());
                merged.default_prim.extend(sub.default_prim.iter().copied());
                merged.fallbacks.extend(sub.fallbacks.iter().cloned());
                merged.instances.extend(sub.instances.iter().cloned());
                merged.shared.extend(sub.shared.iter().cloned());
            } else {
                self.output.adopt_non_site_deps(sub.clone());
            }
        }
        out.graph
    }

    /// Composes an arc target as its own ancestral sub-index and grafts it
    /// under `parent` (C++ `_AddArc`'s `includeAncestralOpinions` branch +
    /// `InsertChildSubgraph`).
    /// [`add_grafted_subtree_tasks`](Self::add_grafted_subtree_tasks) enqueues
    /// what the nested build left undone.
    ///
    /// The outcome's node is `None` when the target cannot be composed (a
    /// cycle) or has no single local root to graft; its `hit_cycle` reports
    /// whether *this* sub-build closed one.
    #[allow(clippy::too_many_arguments)]
    fn compose_and_graft(
        &mut self,
        target: &Path,
        ambient: LayerStackId,
        skip: bool,
        parent: NodeId,
        arc: ArcType,
        map: MapFunction,
        origin: NodeId,
        sibling: u16,
        depth: Option<u16>,
        flags: NodeFlags,
        copies_origin: bool,
    ) -> BuildResult<GraftOutcome> {
        let out = self.compose_subindex(parent, target, ambient, skip, true, arc)?;
        let hit_cycle = out.hit_cycle;
        let has_payloads = out.has_payloads;
        let authors_instanceable = out.authors_instanceable;
        let Some(sub) = self.merge_subindex(out) else {
            return Ok(GraftOutcome { node: None, hit_cycle });
        };
        let Some(grafted) = self.graft_subindex(&sub, parent, arc, map, origin, sibling, depth, flags, copies_origin)
        else {
            return Ok(GraftOutcome { node: None, hit_cycle });
        };
        // A payload the grafted target introduces is one this index has (C++
        // `PcpPrimIndex::AddChildPrimIndex`).
        self.has_payloads |= has_payloads;
        self.authors_instanceable |= authors_instanceable;
        self.add_grafted_subtree_tasks(grafted);
        Ok(GraftOutcome {
            node: Some(grafted),
            hit_cycle,
        })
    }

    /// Whether a node at the arc target site `(layer_stack, site_path)` already
    /// exists in this graph or a parent frame's graph (C++ `_AddArc`'s
    /// `skipDuplicateNodes` search). Adding a duplicate would introduce the
    /// same site twice; class arcs and arcs composed inside a skip sub-build
    /// skip it.
    ///
    /// The current graph is searched at the target path; each parent frame is
    /// searched at the path the site takes once deepened by the suffix that
    /// frame's request adds (C++'s `ReplacePrefix` across the stack frame).
    fn find_duplicate(&self, layer_stack: LayerStackId, site_path: &Path) -> bool {
        if self.output.node_using_site(layer_stack, site_path).is_some() {
            return true;
        }
        self.any_frame(site_path, |frame, search| {
            frame.graph.node_using_site(layer_stack, search).is_some()
        })
    }

    /// Whether `test` holds for a parent frame, innermost first, and the path
    /// the site at `target` takes in that frame's namespace (C++
    /// `PcpPrimIndex_StackFrameIterator`): the site at a build's root maps to
    /// the path the frame requested, and a deeper one has its root prefix
    /// replaced (C++ `ReplacePrefix` across the stack frame).
    fn any_frame(&self, target: &Path, mut test: impl FnMut(&Frame<'f>, &Path) -> bool) -> bool {
        let mut search = Cow::Borrowed(target);
        let mut root = &self.site.path;
        let mut next = self.frame;
        while let Some(frame) = next {
            // A frame that requested its build's root leaves the path as it is.
            if frame.requested_path != *root {
                search = match frame.requested_path.replace_prefix(root, &search) {
                    Some(deepened) if *root != *search => Cow::Owned(deepened),
                    _ => Cow::Borrowed(&frame.requested_path),
                };
            }
            if test(frame, &search) {
                return true;
            }
            root = &frame.root_path;
            next = frame.previous;
        }
        false
    }

    /// Grafts a composed sub-index under `parent` (C++ `InsertChildSubgraph`).
    ///
    /// The source's local root becomes the arc node, carrying `root_map`,
    /// `origin`, `sibling`, `root_flags`, and the namespace depth `depth` (the
    /// parent site's when `None`); every internal node keeps its own arc,
    /// map-to-parent, and strength metadata, with node handles remapped into
    /// this graph. Returns the grafted arc node, or `None` when the source has
    /// no single local root to graft (an extra root-level arc a later phase
    /// grafts individually).
    ///
    /// The arc node is [`TRANSITIVE_DIRECT`](NodeFlags::TRANSITIVE_DIRECT),
    /// a new arc of the prim, or as direct as `origin` where it
    /// `copies_origin`. At the top-level build every other grafted node is
    /// too when the arc node is, and keeps its own bit otherwise; a nested
    /// build leaves that to the top level, which grafts the nodes again (C++
    /// `_AddArc` with `includeAncestralOpinions`).
    // One argument per property of the arc the grafted root takes.
    #[allow(clippy::too_many_arguments)]
    fn graft_subindex(
        &mut self,
        source: &PrimIndexGraph,
        parent: NodeId,
        arc: ArcType,
        root_map: MapFunction,
        origin: NodeId,
        sibling: u16,
        depth: Option<u16>,
        root_flags: NodeFlags,
        copies_origin: bool,
    ) -> Option<NodeId> {
        let local_root = source.local_root();
        if !local_root.is_valid() {
            return None;
        }
        // The source local root is the lone contributing child of the source's
        // synthetic root; a second one means extra root-level arcs to graft.
        let synthetic = source.root();
        let extra_roots = source
            .children(synthetic)
            .any(|c| c != local_root && !source.node(c).is_inert());
        if extra_roots {
            return None;
        }

        // Every node reached through a specializes arc is globally weak (spec
        // 10.4.1), so a specializes graft marks the whole grafted subtree
        // `HAS_SPECIALIZES`; the source composed it as an ordinary sub-index,
        // so its nodes do not carry the flag yet.
        let weak = arc == ArcType::Specialize;
        let root_direct = !copies_origin || self.node(origin).is_transitive_direct();
        let spread = root_direct && self.frame.is_none();
        let root_depth = depth.unwrap_or_else(|| self.node(parent).path().prim_element_count() as u16);
        let mut remap: Vec<Option<NodeId>> = vec![None; source.len()];
        let mut grafted_root = NodeId::INVALID;
        self.output.reserve(source.len());
        // The arena is append-only, so a node's parent always precedes it and
        // is already remapped when its turn comes.
        for node in source.nodes() {
            let sid = node.id().idx();
            if sid == synthetic.idx() {
                continue;
            }
            // The local root becomes the arc node, taking the arc's identity
            // and the parent site's strength metadata; every other node keeps
            // its own arc and metadata, with its parent and origin remapped
            // into this graph.
            let (struct_parent, node_map, node_arc, node_sibling, node_depth, node_origin) = if sid == local_root.idx()
            {
                (parent, root_map.clone(), arc, sibling, root_depth, Some(origin))
            } else {
                let grafted_parent = node.parent().and_then(|p| remap[p.idx()]).unwrap_or(parent);
                let grafted_origin = node.origin().and_then(|o| remap[o.idx()]).or(Some(grafted_parent));
                (
                    grafted_parent,
                    node.map_to_parent().clone(),
                    node.arc(),
                    node.sibling_num_at_origin(),
                    node.namespace_depth(),
                    grafted_origin,
                )
            };
            let mut desc = NodeDesc::new(
                node.layer_stack_id(),
                node.layer_id(),
                node.path().clone(),
                node_arc,
                node_map,
            );
            desc.has_specs = node.has_specs();
            desc.spec_from = node.spec_from();
            desc.flags = node.flags();
            if spread {
                desc.flags |= NodeFlags::TRANSITIVE_DIRECT;
            }
            desc.restriction_depth = node.restriction_depth();
            if weak {
                desc.flags |= NodeFlags::HAS_SPECIALIZES;
            }
            if sid == local_root.idx() {
                desc.flags |= root_flags;
                desc.flags.set(NodeFlags::TRANSITIVE_DIRECT, root_direct);
            }
            desc.sibling_num_at_origin = node_sibling;
            desc.namespace_depth = Some(node_depth);
            desc.origin = node_origin;
            let new_id = self.output.add_unlinked(struct_parent, desc);
            remap[sid] = Some(new_id);
            if sid == local_root.idx() {
                grafted_root = new_id;
            }
        }
        self.output.link_grafted(source, &remap);
        // The arc node, and any inert root of the source beside it.
        for id in source.children(synthetic).filter_map(|child| remap[child.idx()]) {
            self.output.link_child(parent, id);
        }
        Some(grafted_root)
    }

    /// Recomputes `has_specs` at the path of each seeded node that had a spec
    /// at the parent's path, leaving the rest false, and enqueues the
    /// expressed-arc tasks for the contributing spec-bearing nodes (C++
    /// `_ConvertNodeForChild`, then `AddTasksForRootNode` →
    /// `_AddTasksForNodeRecursively`, restricted to the ported tasks). A node
    /// with no spec at its path authors no arc, so only a relocation can give
    /// it a task.
    ///
    /// Only the expressed-arc tasks are enqueued, not implied-class/specializes
    /// propagation: the seed is the already-composed ancestor graph (C++
    /// `_BuildInitialPrimIndexFromAncestor`), whose implied classes and
    /// propagated specializes copies come with it. The implied tasks are added
    /// per-arc by [`add_tasks_for_node`](Self::add_tasks_for_node) as arcs are
    /// newly composed (C++ keeps them off the root-node task list).
    fn scan_and_enqueue(&mut self) {
        for i in 0..self.output.len() {
            let node = NodeId(i as u32);
            self.rescan_specs(node);
            self.add_expressed_arc_tasks(node);
            self.enqueue_relocations(node);
        }
    }

    /// Recomputes `has_specs` of a seeded node at its path (C++
    /// `_ConvertNodeForChild`).
    ///
    /// A node that authored no spec at the parent's path authors none at the
    /// child's: a prim spec lives under its parent's spec in the same layer.
    /// `sdf` authoring keeps that nesting, but `sdf::AbstractData` does not
    /// check it, so a layer holding a child spec without its parent's composes
    /// without the child's opinions. An inert placeholder is rescanned too, so
    /// it does not keep a flag its parent's site earned.
    fn rescan_specs(&mut self, node: NodeId) {
        let n = self.node(node);
        if n.has_specs() {
            let first_spec = first_spec_layer(self.inputs.stack, n.layer_stack_id(), n.path());
            self.output.set_first_spec(node, first_spec);
        }
    }

    /// Enqueues a node's expressed-arc tasks (C++
    /// `_AddTasksForNodeRecursively`'s task loop, restricted to the ported
    /// tasks): references, payloads, inherits, specializes, and — at the top
    /// level — the node's own variant sets. The implied-class/specializes tasks
    /// are added separately by [`add_tasks_for_node`](Self::add_tasks_for_node)
    /// when an arc is composed.
    ///
    /// A task is enqueued only for a node that contributes a spec, and a field
    /// some layer of its stack authors there (C++ `_ScanArcs`): a task reading
    /// no field composes nothing.
    ///
    /// A recursive sub-build defers variants to the top-level build (C++
    /// `evaluateVariantsAndDynamicPayloads == false`), so a node composed inside
    /// a frame enqueues no variant work. It notes `instanceable` in the same
    /// read ([`authors_instanceable`](Self::authors_instanceable)). Ancestral
    /// variant sets are added only when a sub-index is grafted (C++ `_AddArc`'s
    /// `includeAncestralOpinions` branch), not here.
    fn add_expressed_arc_tasks(&mut self, node: NodeId) {
        if !self.node(node).contributes() {
            return;
        }
        let last = match self.frame {
            Some(_) => FieldKey::Instanceable,
            None => FieldKey::VariantSetNames,
        };
        let [references, payload, inherits, specializes] = EXPRESSED_ARCS.map(|(_, field)| field);
        let authored = self.authored_fields(node, &[references, payload, inherits, specializes, last.as_str()]);
        for (bit, &(kind, _)) in EXPRESSED_ARCS.iter().enumerate() {
            if authored & (1 << bit) != 0 {
                self.tasks.push(Task::new(kind, node));
            }
        }
        if authored & (1 << EXPRESSED_ARCS.len()) != 0 {
            match self.frame {
                Some(_) => self.authors_instanceable = true,
                None => self.tasks.push(Task::new(TaskKind::EvalNodeVariantSets, node)),
            }
        }
    }

    /// Which of `fields` the layers of `node`'s stack author at its site, bit
    /// `i` for entry `i`
    /// ([`AbstractData::field_mask`](crate::sdf::AbstractData::field_mask)).
    /// The layers before the node's first spec author none.
    fn authored_fields(&self, node: NodeId, fields: &[&str]) -> u32 {
        let n = self.node(node);
        self.inputs
            .stack
            .layer_stack(n.layer_stack_id())
            .iter()
            .skip(usize::from(n.spec_from()))
            .fold(0, |mask, &(layer, _)| {
                mask | self.inputs.stack.layer(layer).data().field_mask(n.path(), fields)
            })
    }

    /// Enqueues a newly-composed node's implied-class/specializes propagation
    /// ([`add_implied_tasks_for_node`](Self::add_implied_tasks_for_node)) and
    /// its expressed-arc tasks
    /// ([`add_expressed_arc_tasks`](Self::add_expressed_arc_tasks)), the full
    /// task set for an arc node (C++ `AddTasksForNode`, restricted to the
    /// ported tasks).
    fn add_tasks_for_node(&mut self, node: NodeId) {
        self.add_implied_tasks_for_node(node);
        self.add_expressed_arc_tasks(node);
        self.enqueue_relocations(node);
    }

    /// Enqueues the implied-class and implied-specializes propagation a node
    /// triggers (C++ `AddTasksForNode`'s `EvalImpliedClasses` /
    /// `EvalImpliedSpecializes` arms).
    ///
    /// A class-based node propagates the whole class hierarchy it starts from
    /// (`_FindStartingNodeForImpliedClasses`); a non-class node that picked up
    /// class-based children (from a referenced subtree) propagates them from
    /// itself. A grafted subtree carrying specializes needs them copied to the
    /// root; only the top-level build does this (C++
    /// `evaluateImpliedSpecializes`), a nested sub-build defers it until its
    /// graph is grafted.
    fn add_implied_tasks_for_node(&mut self, node: NodeId) {
        if is_class_based_arc(self.node(node).arc()) {
            let start = self.find_starting_node_for_implied_classes(node);
            self.enqueue_implied(start);
        } else if self.has_class_based_child(node) {
            self.enqueue_implied(node);
        }
        if self.frame.is_none() && self.has_specialize_in_subtree(node) {
            self.enqueue_implied_specializes(node);
        }
    }

    /// Enqueues the tasks a freshly-grafted ancestral sub-index needs (C++
    /// `_AddArc`'s `AddTasksForNode` with `ExpressedArcTasks` stripped): the
    /// grafted root's implied-class/specializes propagation, the implied
    /// relocations of the subtree's own relocates, plus — for every node in the
    /// grafted subtree at the top-level build — its local and ancestral variant
    /// sets.
    ///
    /// The nested build already evaluated references, payloads, inherits,
    /// specializes, and relocations on the subtree, but skipped all variants
    /// (`evaluateVariantsAndDynamicPayloads == false`); since the arc included
    /// ancestral opinions, the top-level build must (re-)evaluate both the
    /// local variant sets and the variant sets authored above each grafted node
    /// (C++ `_EvalNodeAncestralVariantSets`).
    fn add_grafted_subtree_tasks(&mut self, root: NodeId) {
        self.add_implied_tasks_for_node(root);
        let evaluates_variants = self.frame.is_none();
        if !evaluates_variants && !self.inputs.stack.has_relocates() {
            return;
        }
        for id in self.subtree_nodes(root) {
            // The nested build evaluated each node's relocation. What is left
            // is to carry the relocates up the arcs the graft puts above them.
            if self.node(id).arc() == ArcType::Relocate && !self.output.is_due_to_ancestor(id) {
                self.tasks.push(Task::new(TaskKind::EvalImpliedRelocations, id));
            }
            // C++ `_AddTasksForNodeRecursively` visits every node in the
            // grafted subtree, inert ones included: a relocate source is inert
            // at its own site yet still feeds the ancestral variant sets above
            // it. The handlers gate per node (local sets need a contributing
            // site, ancestral sets a permissive restriction depth).
            if evaluates_variants {
                self.tasks.push(Task::new(TaskKind::EvalNodeVariantSets, id));
                self.tasks.push(Task::new(TaskKind::EvalNodeAncestralVariantSets, id));
                self.enqueue_unresolved_check(id);
            }
        }
    }

    /// Enqueues the unresolved-prim-path check for `node` when it is a
    /// reference or payload node. Only the top-level build checks (C++
    /// `AddTasksForNode`'s `!previousFrame` gate). A nested build defers its
    /// variants, and a target a variant supplies is still empty there. A
    /// nested build's nodes are checked once the top-level build grafts them.
    fn enqueue_unresolved_check(&mut self, node: NodeId) {
        if self.frame.is_none() && matches!(self.node(node).arc(), ArcType::Reference | ArcType::Payload) {
            self.tasks.push(Task::new(TaskKind::EvalUnresolvedPrimPath, node));
        }
    }

    /// Reports `node`, a reference or payload node, as an unresolved prim path
    /// when no node in its subtree has a prim spec at the level the arc was
    /// introduced (C++ `_EvalUnresolvedPrimPathError` and
    /// `_PrimSpecExistsUnderNodeAtIntroduction`). The pseudo-root a
    /// `defaultPrim` placeholder targets exists in every layer.
    fn eval_unresolved_prim_path(&mut self, node: NodeId) {
        let exists = if self.node(node).is_default_placeholder() {
            true
        } else if self.output.depth_below_introduction(node) == 0 {
            self.output.subtree_has_specs(node)
        } else {
            self.subtree_nodes(node)
                .into_iter()
                .any(|id| self.stack_has_spec(self.node(id).layer_stack_id(), &self.output.path_at_introduction(id)))
        };
        let Some(parent) = self.node(node).parent().filter(|_| !exists) else {
            return;
        };
        let n = self.node(node);
        let diagnostic = self.unresolved_prim_path(
            n.arc(),
            self.target_root_layer(n.layer_stack_id()),
            &self.output.path_at_introduction(node),
            parent,
            &self.output.intro_path(node),
        );
        self.errors.report(diagnostic);
    }

    /// Removes and returns the highest-priority open task (C++
    /// `Pcp_PrimIndexer`'s `Task::PriorityOrder` pop). Selection is a linear
    /// scan because the per-prim task count is small and variant ties consult
    /// live node strength (see [`task_priority_cmp`](Self::task_priority_cmp)).
    fn take_best_task(&mut self) -> Option<Task> {
        let best = (0..self.tasks.len()).max_by(|&i, &j| self.task_priority_cmp(&self.tasks[i], &self.tasks[j]))?;
        Some(self.tasks.swap_remove(best))
    }

    /// Orders two tasks by drain priority — the greater task drains first (C++
    /// `Task::PriorityOrder`, inverted because that comparator sorts
    /// weak-first). Stronger task kind wins. Within a kind, the
    /// authored/fallback variant tasks break ties by live node strength (a
    /// stronger node's selection wins), then, for the same node, by the path of
    /// the set and a lower `vset_num`. Implied-class tasks drain a descendant
    /// before its ancestor, and otherwise the stronger node first. The
    /// remaining kinds drain the lower [`rank`](Self::rank) first.
    fn task_priority_cmp(&self, a: &Task, b: &Task) -> Ordering {
        if a.kind != b.kind {
            return a.kind.cmp(&b.kind);
        }
        match a.kind {
            TaskKind::EvalNodeVariantAuthored
            | TaskKind::EvalNodeVariantFallback
            | TaskKind::EvalNodeAncestralVariantAuthored
            | TaskKind::EvalNodeAncestralVariantFallback => {
                if a.node != b.node {
                    // The stronger node drains first: it is the "greater" task,
                    // so reverse `compare_node_strength` (which returns `Less`
                    // for the stronger node).
                    return self.output.compare_node_strength(b.node, a.node);
                }
                // Same node: the lower key is the greater task.
                Self::variant_key(b).cmp(&Self::variant_key(a))
            }
            TaskKind::EvalNodeVariantNoneFound | TaskKind::EvalNodeAncestralVariantNoneFound => {
                // A placeholder, which composes nothing.
                (self.rank(b.node), Self::variant_key(b)).cmp(&(self.rank(a.node), Self::variant_key(a)))
            }
            TaskKind::EvalImpliedClasses => {
                // Ancestors drain after their descendants (C++
                // `Task::PriorityOrder`'s `EvalImpliedClasses` case): the
                // descendant is the greater task.
                if b.node > a.node && self.output.is_ancestor_of(a.node, b.node) {
                    return Ordering::Less;
                }
                if a.node > b.node && self.output.is_ancestor_of(b.node, a.node) {
                    return Ordering::Greater;
                }
                // Otherwise the strongest implied arc drains first, so its
                // implied node keeps the stronger origin (C++ keeps these tasks
                // in strong-to-weak order). `compare_node_strength` returns
                // `Less` for the stronger node, so reverse it to make the
                // stronger node the greater task.
                self.output.compare_node_strength(b.node, a.node)
            }
            _ => self.rank(b.node).cmp(&self.rank(a.node)),
        }
    }

    /// The index C++ gives `node`. C++ `PcpPrimIndex_Graph::Finalize` renumbers
    /// the nodes of a cached index in strength order, so a node seeded from one
    /// ranks by its strength there. Every other node ranks by its place in the
    /// arena, as the graph of a recursive build is not finalized in C++.
    fn rank(&self, node: NodeId) -> usize {
        self.seed_ranks.get(node.idx()).copied().unwrap_or(node.idx())
    }

    /// The `(vset_path, vset_num)` strength key of a variant task. Called only
    /// from the variant arms of [`task_priority_cmp`](Self::task_priority_cmp),
    /// where the task always carries a [`VariantTask`].
    fn variant_key(task: &Task) -> (&str, u16) {
        let v = task.variant.as_ref().expect("variant task carries a VariantTask");
        (v.vset_path.as_str(), v.vset_num)
    }

    /// Enqueues an `EvalImpliedClasses` task, deduplicated per node (C++
    /// `taskUniq`).
    fn enqueue_implied(&mut self, node: NodeId) {
        if self.implied_seen.insert((node, TaskKind::EvalImpliedClasses)) {
            self.tasks.push(Task::new(TaskKind::EvalImpliedClasses, node));
        }
    }

    /// Enqueues an `EvalImpliedSpecializes` task, deduplicated per node.
    fn enqueue_implied_specializes(&mut self, node: NodeId) {
        if self.implied_seen.insert((node, TaskKind::EvalImpliedSpecializes)) {
            self.tasks.push(Task::new(TaskKind::EvalImpliedSpecializes, node));
        }
    }

    /// Composes the references or payloads authored at `node`'s site and adds
    /// an arc for each, the payloads' only when the prim's are included (C++
    /// `_EvalNodeReferences` / `_EvalNodePayloads`). Both resolve to a uniform
    /// `(asset, prim, offset)` list and share the arc-add loop.
    fn eval_arcs(&mut self, node: NodeId, kind: TaskKind) -> BuildResult<()> {
        // An inert node (an implied-class placeholder) contributes no opinions
        // and must not re-express the arcs its origin site already composed; an
        // implied inherit at the referencing prim's own path would otherwise
        // duplicate that prim's references (C++ keeps the placeholder inert).
        // A node a relocation elided after this task was queued contributes
        // none either.
        if !self.node(node).can_contribute_specs() {
            return Ok(());
        }
        // The expression variables in scope for `${VAR}` asset paths authored
        // at `node` are its own stack's composed set (C++
        // `node.GetLayerStack()->GetExpressionVariables()`).
        let node_stack = self.node(node).layer_stack_id();
        let expr_vars = self.inputs.stack.stack_variables(node_stack);
        let site_path = self.node(node).path().clone();
        // Recoverable arc errors (an invalid asset-path expression) and the
        // variable names the `${VAR}` asset paths read are collected locally so
        // the immutable borrow of `self` taken by the composers is released
        // before they are recorded on `self` below.
        let mut arc_errors = Diagnostics::default();
        let mut used_vars: HashSet<String> = HashSet::new();
        let (arc, arcs) = match kind {
            TaskKind::EvalNodeReferences => {
                let refs = compose_references_in(
                    &[self.node(node)],
                    self.inputs.stack,
                    expr_vars,
                    &site_path,
                    &mut arc_errors,
                    &mut used_vars,
                )?;
                let arcs = refs
                    .into_iter()
                    .map(|r| (r.asset_path, r.prim_path, r.layer_offset.sanitized()))
                    .collect::<Vec<_>>();
                (ArcType::Reference, arcs)
            }
            TaskKind::EvalNodePayloads => {
                let payloads = collect_payloads_in(
                    &[self.node(node)],
                    self.inputs.stack,
                    expr_vars,
                    &site_path,
                    &mut arc_errors,
                    &mut used_vars,
                )?;
                // The index has a payload whether or not the load rule
                // includes it (C++ `_EvalNodePayloads` marks the graph before
                // it consults the included set).
                //
                // TODO(perf): an unloaded prim anchors every payload asset
                // path, one resolver `create_identifier` per item, only to
                // learn whether the list is empty. Anchoring decides that
                // only through a `delete` matching. A list with no deleted
                // items could evaluate its expressions alone.
                let composes = !payloads.is_empty();
                self.reads_load_rule |= composes;
                self.has_payloads |= composes;
                let arcs = if self.inputs.load_payloads {
                    payloads
                        .into_iter()
                        .map(|p| (p.asset_path, p.prim_path, p.layer_offset.sanitized()))
                        .collect()
                } else {
                    Vec::new()
                };
                (ArcType::Payload, arcs)
            }
            // `eval_arcs` is dispatched only for reference and payload tasks.
            _ => unreachable!("eval_arcs handles only reference and payload tasks"),
        };
        self.errors.extend(arc_errors);
        self.expr_var_deps.record(node_stack, used_vars);
        for (arc_num, (asset_path, prim_path, offset)) in arcs.iter().enumerate() {
            // Arcs past the last number a node holds keep the order they are added.
            let arc_num = u16::try_from(arc_num).unwrap_or(u16::MAX);
            self.add_ref_or_payload_arc(node, asset_path, prim_path, arc, *offset, arc_num)?;
        }
        Ok(())
    }

    /// Marks `node`, an arc target authoring no spec, as culled, unless a
    /// relocation reads or empties its namespace. A culled node contributes no
    /// opinions to value resolution. A stage prim's index records its site
    /// ([`PrimIndex::culled_dependencies`](super::PrimIndex)) where it erases
    /// the node, so a later spec there rebuilds the prim, which grafts the
    /// target's subtree.
    ///
    /// C++ `_NodeCanBeCulled` keeps every newly added arc. Here one is kept
    /// where a relocation brings a prim to its site or beneath it, or takes
    /// away the name of a child there.
    fn cull_empty(&mut self, node: NodeId) {
        let n = self.node(node);
        if !self.inputs.stack.has_relocates_at(n.layer_stack_id(), n.path()) {
            self.output.mark(node, NodeFlags::CULLED);
        }
    }

    /// Unions a node's named children (a `TokenVec` field) at `path` across its
    /// layer stack, keeping declaration order and dropping duplicates. Used to
    /// gather a set's variant options.
    fn compose_token_children(&self, node: NodeId, path: &Path, key: ChildrenKey) -> BuildResult<Vec<Token>> {
        let n = self.node(node);
        // The layers before the node's first spec hold no field at its own
        // site.
        let from = match path == n.path() {
            true => usize::from(n.spec_from()),
            false => 0,
        };
        Ok(super::compose_site::compose_token_children(
            self.inputs.stack,
            n.layer_stack_id(),
            path,
            key,
            from,
        )?)
    }

    /// Borrows the node behind a handle in the graph being grown.
    fn node(&self, id: NodeId) -> Node<'_> {
        self.output.node(id)
    }

    /// A node's site identity — its layer-stack handle and representative layer
    /// — the pair every added/grafted node is created from, read in one arena
    /// lookup.
    fn node_site(&self, node: NodeId) -> (LayerStackId, LayerId) {
        let n = self.node(node);
        (n.layer_stack_id(), n.layer_id())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{LayerGraph, VariantFallbackMap};
    use super::*;
    use crate::sdf;

    pub(super) fn stack(text: &str) -> LayerGraph {
        let layer = sdf::Layer::new("root.usd", Box::new(sdf::usda::parse(text).expect("parse usda")));
        LayerGraph::from_layers(vec![layer], 0, sdf::LayerRegistry::default())
    }

    pub(super) fn multi_stack(layers: &[(&str, &str)]) -> LayerGraph {
        session_stack(layers, 0)
    }

    /// Runs the raw indexer on `prim`, draining demands the way the stage's
    /// load barrier does: a first-touch `(target, context)` pair returns a
    /// [`Demand`] for its not-yet-interned stack, so mint and re-run until a
    /// pass demands nothing new (the fixtures load every layer up front, so a
    /// demand only ever needs interning).
    pub(super) fn build_full(stack: &mut LayerGraph, prim: &str) -> BuildOutput {
        let ctx = CompositionContext::default();
        loop {
            let ambient = LayerStackId::ROOT;
            let out = Indexer::new(
                stack.read_view().shared(),
                &ctx,
                &VariantFallbackMap::new(),
                Seeds::default(),
                ambient,
                true,
            )
            .build(&Path::new(prim).unwrap())
            .expect("indexer build");
            if !stack.intern_demanded(&out.pending_loads) {
                return out;
            }
        }
    }

    /// [`build_full`](build_full) reduced to the composed graph, for the tests
    /// that assert structure only.
    pub(super) fn build(stack: &mut LayerGraph, prim: &str) -> Option<PrimIndexGraph> {
        build_full(stack, prim).graph
    }

    /// Builds a layer stack whose first `session` layers are session layers.
    pub(super) fn session_stack(layers: &[(&str, &str)], session: usize) -> LayerGraph {
        let layers = layers
            .iter()
            .map(|(id, text)| sdf::Layer::new(*id, Box::new(sdf::usda::parse(text).expect("parse usda"))))
            .collect();
        LayerGraph::from_layers(layers, session, sdf::LayerRegistry::default())
    }

    #[test]
    fn local_prim_supported() {
        let mut s = stack("#usda 1.0\ndef \"World\" {\n  def \"Sphere\" {}\n}\n");
        let graph = build(&mut s, "/World").expect("a purely local prim is supported");
        // The synthetic inert root plus one Root-arc site node.
        let arcs: Vec<ArcType> = graph.nodes().filter(|n| !n.is_inert()).map(|n| n.arc()).collect();
        assert_eq!(arcs, vec![ArcType::Root]);
    }

    /// A reference authored on an ancestor of a sub-root reference target is
    /// composed inside that target's own nested `Indexer` sub-build spawned by
    /// `compose_and_graft`'s `Frame`; the outer (referencing) layer's `TARGET`
    /// must win over the target file's own `TARGET`.
    #[test]
    fn expr_vars_subroot_frame() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string TARGET = \"right.usd\"\n    }\n)\ndef \"Model\" (\n    references = @mid.usd@</Sub/Prim>\n) {}\n",
            ),
            (
                "mid.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string TARGET = \"wrong.usd\"\n    }\n)\ndef \"Sub\" (\n    references = @`${TARGET}`@\n) {}\n",
            ),
            (
                "right.usd",
                "#usda 1.0\n(\n    defaultPrim = \"Right\"\n)\ndef \"Right\" {\n    def \"Prim\" { custom string source = \"right\" }\n}\n",
            ),
            (
                "wrong.usd",
                "#usda 1.0\n(\n    defaultPrim = \"Wrong\"\n)\ndef \"Wrong\" {\n    def \"Prim\" { custom string source = \"wrong\" }\n}\n",
            ),
        ]);
        let graph = build(&mut s, "/Model")
            .expect("a sub-root reference whose ancestor authors an expr-var reference is composed");
        let right_id = s.id_of("right.usd").expect("right.usd present");
        assert!(
            graph.nodes().any(|n| n.layer_id() == right_id && n.has_specs()),
            "the outer layer's TARGET=\"right.usd\" must win over mid.usd's own \
             TARGET=\"wrong.usd\" when Sub's ancestral reference is resolved \
             inside the nested sub-root build, got {:?}",
            graph.nodes().map(|n| (n.arc(), n.path().as_str())).collect::<Vec<_>>()
        );
    }

    /// A variable authored on a **sublayer** of the referencing stack is
    /// ignored when resolving a reference's `${VAR}` asset path — a stack's
    /// expression variables come from its root, not its sublayers (C++
    /// `PcpExpressionVariables`). The root itself authoring it does resolve the
    /// reference. Guards the stack's stored composed set
    /// (`LayerGraph::stack_variables`, the set the arc path evaluates against)
    /// against the sublayer semantics diverging from stack membership.
    #[test]
    fn sublayer_var_ignored_reference() {
        let target =
            "#usda 1.0\n(\n    defaultPrim = \"Prim\"\n)\ndef \"Prim\" { custom string source = \"target\" }\n";
        let referenced = |root: &str, sub: &str| -> bool {
            let mut s = multi_stack(&[("root.usd", root), ("sub.usd", sub), ("target.usd", target)]);
            let target_id = s.id_of("target.usd").expect("target.usd present");
            build(&mut s, "/Model")
                .expect("build")
                .nodes()
                .any(|n| n.layer_id() == target_id && n.has_specs())
        };
        // V authored on the sublayer is ignored, so the reference expression
        // does not resolve and target.usd is not brought in.
        assert!(
            !referenced(
                "#usda 1.0\n(\n    subLayers = [@sub.usd@]\n)\ndef \"Model\" (\n    references = @`${V}`@\n) {}\n",
                "#usda 1.0\n(\n    expressionVariables = {\n        string V = \"target.usd\"\n    }\n)\n",
            ),
            "a sublayer-authored V must not resolve the reference expression",
        );
        // V authored on the root layer applies, so the reference resolves.
        assert!(
            referenced(
                "#usda 1.0\n(\n    subLayers = [@sub.usd@]\n    expressionVariables = {\n        string V = \"target.usd\"\n    }\n)\ndef \"Model\" (\n    references = @`${V}`@\n) {}\n",
                "#usda 1.0\n",
            ),
            "a root-authored V must resolve the reference to target.usd",
        );
    }

    /// A context-bearing back-reference to the sessionless stage root composes
    /// against a contextual instance rooted at the stage root layer, not the
    /// ROOT stack: mid.usd's `Y` stays in force inside the root-layer subtree
    /// under the arc, so `/Back`'s `${Y}` reference resolves.
    #[test]
    fn root_backref_context() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Model\" (\n    references = @mid.usd@</M>\n) {}\ndef \"Back\" (\n    references = @`${Y}`@</L>\n) {}\n",
            ),
            (
                "mid.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string Y = \"leaf.usd\"\n    }\n)\ndef \"M\" (\n    references = @root.usd@</Back>\n) {}\n",
            ),
            ("leaf.usd", "#usda 1.0\ndef \"L\" { custom string src = \"leaf\" }\n"),
        ]);
        let graph = build(&mut s, "/Model").expect("a context-bearing back-reference to the stage root is composed");
        let leaf_id = s.id_of("leaf.usd").expect("leaf.usd present");
        assert!(
            graph.nodes().any(|n| n.layer_id() == leaf_id && n.has_specs()),
            "mid.usd's Y must resolve /Back's `${{Y}}` reference under the back-reference, got {:?}",
            graph.nodes().map(|n| (n.arc(), n.path().as_str())).collect::<Vec<_>>()
        );
    }

    /// A `${VAR}` reference authored in a class that a specializes copy
    /// propagates to the local root still evaluates against the class's own
    /// (referenced) stack — the copy keeps its source stack, and the stack
    /// carries the composed variables.
    #[test]
    fn specialize_copy_context() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Model\" (\n    references = @mid.usd@</M>\n) {}\n",
            ),
            (
                "mid.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string T = \"leaf.usd\"\n    }\n)\nclass \"Class\" (\n    references = @`${T}`@</L>\n) {}\ndef \"M\" (\n    specializes = </Class>\n) {}\n",
            ),
            ("leaf.usd", "#usda 1.0\ndef \"L\" { custom double x = 1 }\n"),
        ]);
        let graph = build(&mut s, "/Model").expect("a specialize class with an expr-var reference is composed");
        let leaf_id = s.id_of("leaf.usd").expect("leaf.usd present");
        assert!(
            graph.nodes().any(|n| n.layer_id() == leaf_id && n.has_specs()),
            "mid.usd's T must resolve the class's `${{T}}` reference at the propagated copy, got {:?}",
            graph.nodes().map(|n| (n.arc(), n.path().as_str())).collect::<Vec<_>>()
        );
    }

    /// A self-referencing arc carrying variables converges as the C++ Tid1/Tid2
    /// fixpoint: the first hop mints the target under the Root source and,
    /// having authored variables, becomes its own variable source; the second
    /// hop keys the target by that instance, and its no-op authoring (the same
    /// dictionary it inherited) reuses the source — so the third arc resolves
    /// the same site and the ancestor cycle check fires instead of unrolling
    /// further.
    #[test]
    fn self_ref_vars_converges() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Model\" (\n    references = @t.usd@</T>\n) {}\n",
            ),
            (
                "t.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string V = \"x\"\n    }\n)\ndef \"T\" (\n    references = @t.usd@</T>\n) {\n    custom double x = 1\n}\n",
            ),
        ]);
        let out = build_full(&mut s, "/Model");
        let graph = out.graph.expect("the self-reference converges to a composed graph");
        assert!(
            out.errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::ArcCycle(_))),
            "the fixpoint context closes the site cycle, got {:?}",
            out.errors
        );
        let t_id = s.id_of("t.usd").expect("t.usd present");
        let t_nodes = graph.nodes().filter(|n| n.layer_id() == t_id).count();
        assert_eq!(
            t_nodes, 2,
            "one context-free hop plus one fixpoint hop, then the cycle check stops the chain"
        );
    }

    /// Two intermediates (`s1`, `s2`) whose authoring is a no-op under the
    /// variables already in force share the target site: `/T` via `s1` is keyed
    /// by `s1`'s variable source, and `s2` — composing the same dictionary it
    /// inherited — reuses that source rather than becoming one, so the second
    /// `/T` arc resolves the same instance and the site-identity cycle check
    /// closes the chain (C++'s source-reuse rule cycles here identically).
    #[test]
    fn noop_source_cycle() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Model\" (\n    references = @s1.usd@</P>\n) {}\n",
            ),
            (
                "s1.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string V = \"x\"\n    }\n)\ndef \"P\" (\n    references = @t.usd@</T>\n) {}\n",
            ),
            (
                "t.usd",
                "#usda 1.0\ndef \"T\" (\n    references = @s2.usd@</Q>\n) {\n    custom double marker = 1\n}\n",
            ),
            (
                "s2.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string V = \"x\"\n    }\n)\ndef \"Q\" (\n    references = @t.usd@</T>\n) {}\n",
            ),
        ]);
        let out = build_full(&mut s, "/Model");
        let graph = out.graph.expect("the coalesced chain converges to a composed graph");
        assert!(
            out.errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::ArcCycle(_))),
            "equal contexts share the target site, closing the chain as a cycle, got {:?}",
            out.errors
        );
        let t_id = s.id_of("t.usd").expect("t.usd present");
        let t_nodes = graph.nodes().filter(|n| n.layer_id() == t_id).count();
        assert_eq!(
            t_nodes, 1,
            "the second arrival at the shared site is the culled cycle arc"
        );
    }

    /// A child build rescans the inert specializes placeholder its parent's
    /// graph seeds, so the placeholder deepened to a site with no spec drops
    /// the flag the parent's site earned (C++ `_ConvertNodeForChild`) and is
    /// culled with the rest of its spec-less subtree.
    #[test]
    fn inert_seed_rescanned() {
        let mut s = stack(
            r#"#usda 1.0
class "C" {
}
def "Ref" (
    specializes = </C>
) {
    def "Child" {
    }
}
def "World" (
    references = </Ref>
) {
}
"#,
        );
        let parent = compose_chain(&mut s, "/World");
        assert!(
            parent
                .nodes()
                .any(|n| n.is_inert() && n.path().as_str() == "/C" && n.has_specs()),
            "the parent's inert placeholder at /C has a spec"
        );
        let child = compose_chain(&mut s, "/World/Child");
        assert!(
            !child.nodes().any(|n| n.path().as_str() == "/C/Child" && n.has_specs()),
            "no layer authors /C/Child"
        );
    }

    /// Composes `path` and every namespace ancestor as the cache does,
    /// returning the target prim's composition graph — a graph-returning
    /// wrapper over the shared
    /// [`build_with_fallbacks`](crate::pcp::prim_index::tests::build_with_fallbacks).
    pub(super) fn compose_chain(s: &mut LayerGraph, path: &str) -> PrimIndexGraph {
        crate::pcp::prim_index::tests::build_with_fallbacks(s, path, crate::pcp::VariantFallbackMap::new())
            .graph()
            .clone()
    }
}
