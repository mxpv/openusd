//! Lazily-built cache of per-prim composition indices.
//!
//! The [`IndexCache`] is the primary interface between
//! [`Stage`](crate::usd::Stage) and the composition engine. It caches one
//! [`PrimEntry`](crate::pcp::prim_index::PrimEntry) per composed prim — the
//! [`PrimIndex`] plus the
//! [`CompositionContext`](crate::pcp::prim_index::CompositionContext) its
//! children inherit — so ancestor composition is never recomputed.
//!
//! Relocates (`layerRelocates`) are composed by the indexer as
//! `ArcType::Relocate` nodes; the cache applies each node's layer-stack
//! relocates while folding the child-name list (`compute_prim_child_names`),
//! renaming or hiding relocated sources and exposing targets in place.

mod build;
mod invalidate;
mod prefetch;
mod prim;
mod settle;
mod stack;
mod targets;
mod value;

use std::collections::HashSet;
use std::mem;

use crate::sdf::{self, Path};
use crate::tf;

use super::clip::ClipCache;
use super::diagnostics::Diagnostics;
use super::index_store::{IndexStore, Owner, PrimRevision};
use super::instancing::{PrimRecord, PrototypeRegistry, SubtreeChange};
use super::layer_graph::{LayerGraph, LayerView, sublayer_introducer};
use super::layer_stack::StackMarks;
use super::load_rules::LoadRules;
use super::population_mask::PopulationMask;
use super::prim_graph::PrimIndexGraph;
use super::prim_index::{Demand, PrimIndex};
use super::{CompositionDiagnostic, LayerId, MapFunction, QueryError, StackIdentity, VariantFallbackMap};

use build::{Speculated, Waited, WalkTable};
use prefetch::Prefetching;

pub(crate) use invalidate::Rescanned;
pub(crate) use prefetch::Descent;
pub(crate) use prim::OwnStatus;
pub(crate) use stack::OutlinedFields;
pub use stack::{SpecSiteRecord, Standing};
pub(crate) use value::{AttributeValueSource, Gated, StampedValueSource, ValueRead};

/// What [`IndexCache::edit_target_node_info`] reports for an arc node: the
/// target layer, the node's spec-to-scene mapping, and the value identity of
/// the layer stack it composes in, so an edit target resolves the same
/// (possibly contextual) stack wherever it is installed.
type EditTargetNodeInfo = (LayerId, MapFunction, StackIdentity);

/// Lazily-built composition graph.
///
/// Caches a [`PrimEntry`](crate::pcp::prim_index::PrimEntry) per composed prim.
/// When a prim is queried for the first time, its index is built using the
/// parent's cached context (if available). During depth-first traversal,
/// parents are always composed before children, so the context chain is always
/// populated.
///
/// An optional [`VariantFallbackMap`] provides fallback selections for variant
/// sets that have no authored opinion. Authored selections always take
/// priority; fallbacks are tried in order, and a set with no applicable
/// fallback stays unselected.
///
/// Recoverable composition errors are retained in
/// [`Self::composition_errors`], while operational failures are returned to the
/// caller.
pub struct IndexCache {
    /// The per-prim composition index storage and its dependency map (see
    /// [`IndexStore`]). The instancing pass and the builder reach composed
    /// indices through [`Self::cached`] and the store's accessors.
    pub(super) store: IndexStore,
    /// Variant fallback selections tried when no authored selection exists.
    variant_fallbacks: VariantFallbackMap,
    /// Per-path payload-inclusion policy (C++ `UsdStageLoadRules`), seeded at
    /// construction from the stage's
    /// [`InitialLoadSet`](crate::usd::InitialLoadSet) and mutated at runtime
    /// through [`Self::set_load_rules`]. `IndexCache::build_index` consults it
    /// per path, via [`Self::is_loaded`].
    pub(super) load_rules: LoadRules,
    /// The prims this stage exposes (C++ `UsdStagePopulationMask`), fixed when
    /// the stage opens. Index building never consults it — it gates queries
    /// through [`Self::mask_includes`] and keys instancing through
    /// [`Self::scoped_mask`], so a build stays a pure function of its
    /// `&`-inputs.
    pub(super) population_mask: PopulationMask,
    /// Value-clip resolution and its layer cache ([`ClipCache`], spec 12.3.4) —
    /// an independently-owned entity that the clip orchestration methods
    /// delegate per-anchor clip work to once they have ensured the relevant
    /// indices.
    clip_cache: ClipCache,
    /// What composing and settling have cost so far ([`tally`](Self::tally)).
    pub(super) tally: Tally,
    /// Shared-prototype registry for scene-graph instancing (spec 11.3.3),
    /// internal machinery driven by the instancing glue in
    /// [`super::instancing`] (a second `impl IndexCache`). Callers go through
    /// the cache's facade methods (`is_instance` / `prototype_of` /
    /// `is_prototype` / …), never this field. Affected entries are dropped by
    /// [`Self::invalidate_prototypes`] on a prim-level change, or through
    /// [`Self::invalidate_layers`] on a layer-stack edit.
    pub(super) prototypes: PrototypeRegistry,
    /// One [`PrimRecord`] per queried path: where the prim composes, whether
    /// the population reaches it, whether it is an instance, and its own status
    /// inputs (spec 11.3.3). The population and instancing answers are defined
    /// over the parent's, so a top-down traversal computes each prim's in O(1),
    /// and a query reads its answer with one lookup. An answer that depends on
    /// a layer still loading, or that names an unregistered prototype
    /// namespace, is not recorded ([`Self::provisional`]). Cleared wholesale
    /// with the population ([`Self::invalidate_population`]) and whenever
    /// prototypes are invalidated ([`Self::invalidate_prototypes`]).
    pub(super) records: sdf::PathMap<PrimRecord>,
    /// The composed child names of each prim asked whether it names a child
    /// no layer has a spec for ([`Self::is_named`]). Cleared with
    /// [`records`](Self::records).
    pub(super) child_sets: sdf::PathMap<HashSet<tf::Token>>,
    /// The prototype each instance registered under
    /// ([`register_prototype`](Self::register_prototype)), by the path the
    /// instance composes at. The registry's reverse index holds an
    /// instance's root until the prototype retires; this map is cleared with
    /// [`records`](Self::records), and the instance then registers again
    /// under its key as it is.
    pub(super) registered: sdf::PathMap<Path>,
    /// Advanced whenever the composed population may differ — see
    /// [`Self::invalidate_population`]. Distinct from
    /// [`edit_epoch`](Self::edit_epoch), which every edit batch advances: a
    /// value-only edit changes what an attribute resolves to but cannot change
    /// which prims exist, so it must not retire the memos above or a completed
    /// population walk.
    population_epoch: u64,
    /// Advanced once per change batch that authored a schema-identity opinion —
    /// see [`Self::type_opinion_epoch`].
    type_opinion_epoch: u64,
    /// Advanced by every change the stage applies — see [`Self::edit_epoch`].
    edit_epoch: u64,
    /// Node copies made by every build so far ([`Self::graph_stats`]).
    copies: u64,
    /// Nodes those copies held.
    nodes_copied: u64,
    /// One-shot errors from layer collection that the [`LayerGraph`]
    /// cannot regenerate (e.g. `UnresolvedSublayer`). Set once at construction;
    /// never cleared, since nothing recomputes them.
    collection_diagnostics: Diagnostics,
    /// Transient diagnostics produced by on-demand target / property-stack
    /// queries (invalid external targets, inconsistent property types).
    ///
    /// Retired at the change-generation boundary
    /// ([`retire_query_errors`](Self::retire_query_errors)), so they
    /// never outlive the edit that fixed what they report; the next query
    /// re-derives whatever still holds. A repeatable query re-derives the same
    /// diagnostic on every call — the walk that produces it is the one the
    /// caller asked for — which the collection folds back into one report.
    query_diagnostics: Diagnostics,
    /// [`Demand`]s a build raised for a target layer that is not yet loaded,
    /// returned up from the indexer (via `BuildOutput`) and accumulated here
    /// across the builds run in a pass.
    /// [`Stage::with_cache`](crate::usd::Stage) drains it, opens the layers,
    /// and recomposes. A plain `Vec` mutated through `&mut self` — pcp keeps no
    /// interior mutability. `pub(super)` so the instancing pass can detect a
    /// demand fired mid-redirect (see
    /// [`effective_path`](Self::effective_path)).
    pub(super) pending_loads: Vec<Demand>,
    /// Where the last [`prefetch`](Self::prefetch) of each root, under
    /// each descent, stopped.
    prefetching: Prefetching,
    /// The builds a walk of a settlement pass composed ahead of it
    /// ([`speculate`](Self::speculate)), each taken where the walk builds
    /// the prim.
    speculated: WalkTable<Box<Speculated>>,
    /// The builds that showed a child of a settled prim to have changed
    /// ([`recheck_children`](Self::recheck_children)), each with the revision
    /// of the parent it was composed from, for the walk to take where it
    /// builds the child.
    rechecked: sdf::PathMap<(PrimRevision, Box<Speculated>)>,
    /// The prims whose speculated build the pass took: a child speculated
    /// below one holds only while it was.
    taken: sdf::PathSet,
    /// The builds of a walk of a settlement pass that waited on a layer
    /// ([`Waited`]), each raising its demands again where the walk builds
    /// its prim again; `None` outside a walk.
    waited: Option<WalkTable<Waited>>,
    /// The owner of the unit settlement is settling, which what it
    /// registers is credited to when no claim decides
    /// ([`credit`](Self::credit)).
    pub(super) active: Option<Owner>,
    /// How often cached prims came to compose or read otherwise without an
    /// edit dropping them ([`rereads`](Self::rereads)).
    rereads: u64,
    /// What settlement changed beyond the prims edits dropped, since it was
    /// last taken ([`take_subtree_changes`](Self::take_subtree_changes)).
    pub(super) subtree_changes: Vec<SubtreeChange>,
}

impl IndexCache {
    /// Creates a new composition cache. The layer data lives in a separate
    /// [`LayerGraph`] owned by the [`Stage`](crate::usd::Stage) and passed to
    /// each query. `collection_diagnostics` are the one-shot errors from layer
    /// collection the graph cannot regenerate (e.g. `UnresolvedSublayer`);
    /// per-prim build errors join them as indices are composed. The regenerable
    /// layer-graph diagnostics (sublayer cycles, invalid relocates) live on the
    /// [`LayerGraph`] and are read through [`LayerGraph::errors`].
    pub(crate) fn new(
        variant_fallbacks: VariantFallbackMap,
        load_rules: LoadRules,
        population_mask: PopulationMask,
        collection_diagnostics: Diagnostics,
    ) -> Self {
        Self {
            store: IndexStore::default(),
            variant_fallbacks,
            load_rules,
            population_mask,
            clip_cache: ClipCache::default(),
            tally: Tally::default(),
            prototypes: PrototypeRegistry::default(),
            records: sdf::PathMap::default(),
            child_sets: sdf::PathMap::default(),
            registered: sdf::PathMap::default(),
            population_epoch: 0,
            type_opinion_epoch: 0,
            edit_epoch: 0,
            copies: 0,
            nodes_copied: 0,
            collection_diagnostics,
            query_diagnostics: Diagnostics::default(),
            pending_loads: Vec::new(),
            prefetching: Prefetching::default(),
            speculated: WalkTable::new(0),
            rechecked: sdf::PathMap::default(),
            taken: sdf::PathSet::default(),
            waited: None,
            active: None,
            rereads: 0,
            subtree_changes: Vec::new(),
        }
    }

    /// Hands the [`Demand`]s the builds run so far raised (for target layers
    /// not yet loaded) to `buf`, taking `buf`'s storage in exchange. The
    /// stage's query loop passes a buffer it reuses across passes, so the two
    /// queues ping-pong without reallocating: it opens the returned layers and
    /// recomposes until a pass demands nothing.
    pub(crate) fn swap_pending_loads(&mut self, buf: &mut Vec<Demand>) {
        mem::swap(&mut self.pending_loads, buf);
    }

    /// Hands the clip and manifest layers value reads named that the graph
    /// does not hold to `buf`, taking `buf`'s storage in exchange, as
    /// [`swap_pending_loads`](Self::swap_pending_loads) does for its demands:
    /// the stage's query loop opens them before it runs the query again.
    ///
    /// A pass that left a clip to open is run again, so the query
    /// diagnostics it reported past the first `reported` are dropped: a value
    /// it fell back to for want of the clip is not one any read returns.
    pub(crate) fn swap_clip_loads(&mut self, buf: &mut Vec<String>, reported: usize) {
        mem::swap(&mut self.clip_cache.pending, buf);
        if !buf.is_empty() {
            self.query_diagnostics.truncate(reported);
        }
    }

    /// How many transient query diagnostics are held, for a pass to drop
    /// those it reports ([`swap_clip_loads`](Self::swap_clip_loads)).
    pub(crate) fn query_diagnostic_count(&self) -> usize {
        self.query_diagnostics.len()
    }

    /// Whether work done since the demand queue held `pending_before`
    /// entries is waiting on a layer: it demanded one that is not loaded. A
    /// demand that only asks the barrier to look again for a target already
    /// reported unresolved leaves the work complete.
    pub(super) fn awaits_load(&self, pending_before: usize) -> bool {
        self.pending_loads[pending_before..].iter().any(Demand::waits)
    }

    /// Adds to `kept` every layer the cache's composition depends on outside
    /// a layer stack, and to `clips` every layer its value clips read, for the
    /// stage's layer reclamation
    /// ([`LayerGraph::unused_layers`](super::LayerGraph::unused_layers)).
    pub(crate) fn mark_live_layers(
        &self,
        graph: &LayerGraph,
        kept: &mut HashSet<LayerId>,
        clips: &mut HashSet<LayerId>,
    ) {
        self.store.dependencies().mark_live_layers(kept);
        self.clip_cache.mark_live_layers(graph, kept, clips, |prim| {
            // A prim the work set holds keeps what it last read, as its
            // stacks do.
            self.store.is_indexed(prim) || self.store.is_unsettled(prim)
        });
    }

    /// Drops what the cache holds of the layers in `dead`, which are leaving
    /// the stage's graph: the sublayer diagnostics one introduced, the clip
    /// sets anchored at one or reading its manifest, and the values a clip
    /// read from one, which the next read asks the stage to open again.
    pub(crate) fn forget_layers(&mut self, dead: &HashSet<LayerId>, identifiers: &[String]) {
        let departed: HashSet<&str> = identifiers.iter().map(String::as_str).collect();
        self.clip_cache.forget_layers(dead, &departed);
        self.collection_diagnostics.retain(|diagnostic| {
            sublayer_introducer(diagnostic).is_none_or(|introduced_by| !departed.contains(introduced_by.as_str()))
        });
        // The anchors it restaled go unreported, as a join's do.
        let _ = self.invalidate_clip_sources(identifiers.iter().map(String::as_str));
    }

    /// Marks every layer stack the cache holds live for a registry sweep
    /// (`LayerGraph::sweep_stacks`): each cached prim index's nodes and the
    /// contexts of pending arc-load demands, whose stacks the load barrier is
    /// about to read.
    pub(crate) fn mark_live_stacks(&self, marks: &mut StackMarks) {
        self.store.mark_live_stacks(marks);
        for demand in &self.pending_loads {
            marks.mark(demand.context);
        }
    }

    /// Whether some stack lost its last cache owner since the last sweep —
    /// the signal that schedules reclamation at the stage's next edit seam.
    /// Unthresholded: a work-set entry that settles or retires, releasing a
    /// stack's last owner, lets the sweep retire it (and its diagnostics)
    /// promptly.
    pub(crate) fn ownership_lost(&self) -> bool {
        self.store.ownership_lost()
    }

    /// Whether the work set holds a prim to settle, or a clip anchor waits
    /// for its sets to be refreshed
    /// ([`settle_pass`](Self::settle_pass)).
    pub(crate) fn has_work(&self) -> bool {
        self.store.has_work() || self.clip_cache.has_stale()
    }

    /// Takes whether a clip or manifest layer lost the last clip set that
    /// read it, so it may now be reclaimed.
    pub(crate) fn take_clips_released(&mut self) -> bool {
        self.clip_cache.take_released()
    }

    /// Starts a settlement round ([`settle_pass`](Self::settle_pass)), in
    /// which a prim whose settling failed before is tried again.
    pub(crate) fn begin_round(&mut self) {
        self.store.begin_round();
    }

    /// Whether a clip anchor waits for its sets to be refreshed.
    pub(crate) fn has_stale_clips(&self) -> bool {
        self.clip_cache.has_stale()
    }

    /// How many prims invalidations have moved into the work set so far, to
    /// tell whether a query added any.
    pub(crate) fn evictions(&self) -> u64 {
        self.store.evictions()
    }

    /// How many times cached prims that no edit had dropped came to compose
    /// otherwise as they settled, or to read other clips, to tell whether an
    /// answer read from them holds.
    pub(crate) fn rereads(&self) -> u64 {
        self.rereads
    }

    /// Clears the ownership-loss flag after a sweep consumed it.
    pub(crate) fn reset_ownership_lost(&mut self) {
        self.store.reset_ownership_lost();
    }

    /// The [`PrimRevision`] stamped on the cached prim at `path`, or `None`
    /// when no index is cached there — which no cached answer validates
    /// against.
    pub(crate) fn prim_revision(&self, path: &Path) -> Option<PrimRevision> {
        self.store.revision_at(path)
    }

    /// The [`PrimRevision`] the prim index cached at `path` was built at:
    /// unlike [`prim_revision`](Self::prim_revision), a restale of its
    /// answers keeps it.
    pub(crate) fn built_revision(&self, path: &Path) -> Option<PrimRevision> {
        self.store.built_at(path)
    }

    /// Whether any clip set has recorded the layers it reads, so asking about a
    /// layer could answer anything. A stage with no value clips never does.
    pub(crate) fn has_clip_sources(&self) -> bool {
        self.clip_cache.has_clip_sources()
    }

    /// The current population epoch. A caller that completed a walk over the
    /// populated namespace stamps this and re-runs when it no longer matches
    /// (`Stage::discover_prototypes`).
    pub(crate) fn population_epoch(&self) -> u64 {
        self.population_epoch
    }

    /// The current type-opinion epoch, which advances once per change batch
    /// that authored `typeName`, `apiSchemas`, or the root's
    /// `fallbackPrimTypes` in the stage's root or session layer.
    ///
    /// A memo of composed schema identities stamps this *and*
    /// [`population_epoch`](Self::population_epoch): those fields are what the
    /// identity is composed from, and every structural change that can move
    /// which opinion wins already advances the population epoch. Neither epoch
    /// alone covers the other.
    pub(crate) fn type_opinion_epoch(&self) -> u64 {
        self.type_opinion_epoch
    }

    /// The current edit epoch, which advances with every change the stage
    /// applies to what it composes: a batch of committed layer edits, a muting
    /// change, a load-rule change, a failed target that now loads. Loading a
    /// layer a composition demanded for the first time does not advance it,
    /// since that reveals what was already authored.
    ///
    /// An answer derived from composed state stays current while the epoch
    /// holds, whatever else its stamp would say.
    pub(crate) fn edit_epoch(&self) -> u64 {
        self.edit_epoch
    }

    /// Records that the stage applied a change ([`Self::edit_epoch`]).
    pub(super) fn bump_edit_epoch(&mut self) {
        self.edit_epoch = self.edit_epoch.checked_add(1).expect("edit epoch exhausted");
    }

    /// Records that a change batch moved a schema-identity opinion.
    pub(super) fn bump_type_opinion_epoch(&mut self) {
        self.type_opinion_epoch = self
            .type_opinion_epoch
            .checked_add(1)
            .expect("type opinion epoch exhausted");
    }

    /// Returns the recoverable composition errors encountered so far: the
    /// one-shot collection errors, the current per-prim build errors, the
    /// transient query errors, and the work set's settlement failures.
    pub(crate) fn composition_errors(&self) -> Diagnostics {
        self.collection_diagnostics
            .iter()
            .chain(self.store.errors())
            .chain(&self.query_diagnostics)
            .cloned()
            .chain(self.store.settlement_failures())
            .collect()
    }

    /// Drops the one-shot collection errors that also appear in `superseded` —
    /// open-time loader copies of diagnostics the layer graph has taken
    /// ownership of as per-stack regenerable errors, which would otherwise
    /// double-report and outlive a later fix. Collection keeps what the loader
    /// alone knows, e.g. a failure under a branch muted at open, which the
    /// graph derives no diagnostic for.
    pub(crate) fn discard_collection_errors(&mut self, superseded: &[CompositionDiagnostic]) {
        self.collection_diagnostics.retain(|error| !superseded.contains(error));
    }

    /// Read-only access to the cached indices and the dependency map they are
    /// registered in — the pair change-driven invalidation reads.
    pub(super) fn store(&self) -> &IndexStore {
        &self.store
    }

    /// Pushes onto `out` the composed properties other than `renamed` that
    /// read the property spec at `site` in one of `layers`: one at each prim
    /// the cache holds an index for that reads the site in a layer of
    /// `layers` holding that spec, named in the prim's namespace, and the one
    /// at `site` when the root layer stack holds such a layer and `site`
    /// selects no variant (C++ `PcpCache::FindSiteDependencies` over the
    /// layers holding the spec, filtered to the indices the cache holds, as
    /// `UsdNamespaceEditor` gathers a rename's dependent edits). Each is
    /// named only when its prim's index holds a spec for it, and a property
    /// of a prim in a prototype is named beneath the prototype's canonical
    /// instance, as C++ names its cache's indices, and left out for a
    /// prototype with none. Composes nothing.
    pub(crate) fn property_dependents(
        &self,
        graph: &LayerView<'_>,
        layers: &[LayerId],
        (site, renamed): (&Path, &Path),
        out: &mut Vec<Path>,
    ) {
        // With no site registered, only a rename through an arc has a
        // dependent: the property at the site's own path.
        if site == renamed && self.store.dependencies().reads_no_site() {
            return;
        }
        for &layer in layers {
            if !graph.try_layer(layer).is_some_and(|held| held.data().has_spec(site)) {
                continue;
            }
            let root =
                (site != renamed && !site.has_variant_selection() && graph.in_root_stack(layer)).then(|| site.clone());
            for dependent in self.store.affected_paths(graph, layer, site).into_iter().chain(root) {
                if dependent == *renamed {
                    continue;
                }
                let prim = dependent.prim_path();
                if let Some(index) = self.store.index_at(&prim)
                    && holds_property(graph, index, &prim, &dependent)
                    && let Some(named) = self.outside_prototypes(&dependent)
                {
                    out.push(named);
                }
            }
        }
    }
    /// The variant fallbacks every index of this cache selects with, fixed
    /// for its lifetime.
    pub(super) fn variant_fallbacks(&self) -> &VariantFallbackMap {
        &self.variant_fallbacks
    }

    /// Returns `true` if a composed prim index is currently cached at `path`.
    pub fn is_indexed(&self, path: &Path) -> bool {
        self.store.is_indexed(path)
    }

    /// Borrows the cached index at `path`.
    ///
    /// Callers use this where composition has already guaranteed the index is
    /// present (a prim's index is built before any query that reads it, and
    /// children build after their parents). When the build was left uncached
    /// because it demanded a not-yet-loaded layer, an empty index is returned:
    /// the query reads empty results and the stage's query loop discards them,
    /// recomposing once the demanded layer is loaded. Absence is therefore
    /// always the transient demanded-layer case — never a logic error — under
    /// the loop's guarantee that a demanded build is retried.
    pub(super) fn cached(&self, path: &Path) -> &PrimIndex {
        self.store.cached(path)
    }

    /// Whether the cached index at `path` makes its prim an instance
    /// ([`IndexStore::instanceable`]).
    pub(super) fn cached_instanceable(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        self.store.instanceable(graph.shared(), path)
    }

    /// Number of cached prim indices.
    pub fn indexed_count(&self) -> usize {
        self.store.len()
    }

    /// What composing and settling have cost so far.
    pub fn tally(&self) -> Tally {
        self.tally
    }

    /// How much node data the cache holds and how much composing it copied.
    pub fn graph_stats(&self) -> GraphStats {
        let graphs = self.store.entries().iter().map(|(_, entry)| entry.index.graph());
        GraphStats {
            graphs: self.store.len(),
            shared: PrimIndexGraph::distinct_data(graphs),
            copies: self.copies,
            nodes_copied: self.nodes_copied,
        }
    }

    /// Counts a copy of shared node data holding `nodes` nodes, or nothing
    /// for 0, which is a graph that copied none.
    pub(super) fn count_copy(&mut self, nodes: usize) {
        self.copies += u64::from(nodes > 0);
        self.nodes_copied += nodes as u64;
    }
}

/// The cached indices and their dependency tables, the bulk of what the
/// cache holds, are freed off the thread that drops it.
impl Drop for IndexCache {
    fn drop(&mut self) {
        tf::drop_async(&mut self.store);
    }
}

/// How much composition-graph node data a cache holds, and how much composing
/// it copied (C++ `PcpCache::PrintStatistics` reports the graphs and their
/// node pools).
///
/// A prim's graph shares its node data with its parent's until it adds a
/// node of its own, so `shared` below `graphs` is data held once for several
/// prims.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct GraphStats {
    /// Cached prim indices, each with a graph.
    pub graphs: usize,
    /// Distinct sets of shared node data those graphs hold.
    pub shared: usize,
    /// Times a build copied shared node data to change it.
    pub copies: u64,
    /// Nodes those copies held.
    pub nodes_copied: u64,
}

/// What composing and settling have cost so far
/// ([`Stage::tally`](crate::usd::Stage::tally)), to measure that settling
/// stays bounded by what an edit dropped.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Tally {
    /// Work-set prims a settlement pass visited.
    pub visits: u64,
    /// Times a prim's population was decided past its parent's memo: whether
    /// the parent populates it.
    pub population_checks: u64,
    /// Prim index builds composed, those a missing layer cut short or an
    /// error ended included, and those composed ahead of a walk whether or
    /// not it took them.
    pub builds: u64,
    /// Layer loads builds demanded, once per build asking for a layer.
    pub demands: u64,
}

/// A prim at the path whose index composes it, that index made ready
/// ([`IndexCache::composing_prim`]): the prim itself, or the prototype prim
/// that serves an instance proxy. A run of reads of the prim's properties
/// takes it, so the redirect and the build check run once for the run.
///
/// It holds for the query pass that made it: settling is what drops an
/// index or a redirect, and no read of a pass settles.
#[derive(Debug, Clone)]
pub(crate) struct IndexedPrim<'a> {
    /// The path the read was asked for, on the prim or a property of it. The
    /// paths in an answer are named where it is.
    requested: &'a Path,
    /// The path the index is cached at, a prototype's for an instance proxy.
    /// What it composes is in the namespace of the prototype's canonical
    /// instance.
    composed: Path,
}

impl IndexedPrim<'_> {
    /// The path of the prim whose index composes the prim.
    pub(crate) fn path(&self) -> &Path {
        &self.composed
    }

    /// The property `suffix` names on the prim, at the composing path.
    fn property(&self, suffix: &str) -> Path {
        Path::from_string_unchecked([self.composed.as_str(), suffix].concat())
    }
}

/// Whether a site of `index`'s spec stack holds a spec for the property
/// `path` names on `prim`, the index's prim, re-anchored at the site's node.
fn holds_property(graph: &LayerView<'_>, index: &PrimIndex, prim: &Path, path: &Path) -> bool {
    index.live_spec_sites().any(|(site, node)| {
        path.replace_prefix(prim, node.path())
            .is_some_and(|anchored| graph.layer(site.layer).data().has_spec(&anchored))
    })
}
#[cfg(test)]
mod tests {
    use std::borrow::Cow;

    use crate::sdf::schema::FieldKey;
    use crate::{Result, ar, vt};

    use crate::pcp::value_resolve::TimedValue;
    use crate::pcp::{Changes, LayerChanges};

    use super::*;

    impl IndexCache {
        /// Every cached prim's stamp, for a test asserting how far an edit
        /// restaled.
        pub(super) fn prim_revisions(&self) -> Vec<(Path, PrimRevision)> {
            self.store.revisions()
        }

        pub(super) fn take_composition_errors(&mut self) -> Vec<CompositionDiagnostic> {
            let held = self.composition_errors().into_vec();
            self.collection_diagnostics.clear();
            self.query_diagnostics.clear();
            self.store.clear_errors();
            held
        }
    }

    impl<T> Gated<T> {
        /// The answer of a query that asked with no declaration and was not
        /// gated on one.
        pub(super) fn answer(self) -> T {
            match self {
                Gated::Answer(answer) => answer,
                Gated::NeedsDeclaration { .. } => panic!("the answer needs a declaration"),
            }
        }
    }

    pub(super) fn manifest_dir() -> String {
        std::env::var("CARGO_MANIFEST_DIR").unwrap()
    }

    /// Builds a stack with the root and the full transitive closure of its
    /// sublayers, references, and payloads collected in, so composition can
    /// resolve them directly without the stage's on-demand load loop (clip
    /// layers are still opened lazily by the cache).
    pub(super) fn collected_stack(path: &str) -> (LayerGraph, IndexCache) {
        let registry = sdf::LayerRegistry::default();
        let layers = sdf::layer_registry::tests::collect_with_arcs(&registry, path).expect("collect layers");
        let graph = LayerGraph::from_layers(layers, 0, registry);
        (graph, fresh_cache())
    }

    /// Parses in-memory USDA text into a single `root.usda` layer.
    pub(super) fn parse_layer(text: &str) -> sdf::Layer {
        parse_named_layer("root.usda", text)
    }

    /// Parses in-memory USDA text into a layer with the given identifier, so a
    /// test can build a multi-layer stack whose `subLayers` resolve by name.
    pub(super) fn parse_named_layer(identifier: &str, text: &str) -> sdf::Layer {
        sdf::Layer::new(identifier, Box::new(sdf::usda::parse(text).expect("parse usda")))
    }

    /// Builds a one-layer graph + cache from in-memory USDA text, for
    /// composition cases that need no on-disk asset.
    pub(super) fn in_memory_stack(text: &str) -> (LayerGraph, IndexCache) {
        let graph = LayerGraph::from_layers(vec![parse_layer(text)], 0, sdf::LayerRegistry::default());
        (graph, fresh_cache())
    }

    /// `value_at` with the demand drain the stage's load barrier provides: a
    /// first-touch `(target, context)` pair leaves a [`Demand`] for its
    /// not-yet-interned stack, so mint and retry until a pass demands nothing
    /// new (the fixtures load every layer up front, so a demand only ever needs
    /// interning).
    pub(super) fn settled_value_at(
        graph: &mut LayerGraph,
        cache: &mut IndexCache,
        path: &Path,
        time: f64,
    ) -> Result<TimedValue> {
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
        loop {
            let value = cache
                .value_at(
                    &graph.read_view(),
                    path,
                    Some(time),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)?;
            let mut pending = Vec::new();
            cache.swap_pending_loads(&mut pending);
            if !graph.intern_demanded(&pending) {
                return Ok(value);
            }
        }
    }

    /// Run `f` as one atomic transaction on `layer` and return the recorded
    /// change list, the test-side spelling of an [`sdf::Layer`] edit. Captures
    /// the record the way any observer would — through an `after_commit` sink —
    /// since `edit` itself returns only whether anything changed.
    pub(super) fn edit_layer(
        layer: &sdf::LayerHandle,
        f: impl FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    ) -> Result<sdf::ChangeList, sdf::AuthoringError> {
        let captured = std::rc::Rc::new(std::cell::RefCell::new(sdf::ChangeList::new()));
        let slot = captured.clone();
        let id = layer
            .add_sink(move |_: &str, changes: &sdf::ChangeList| {
                slot.replace(changes.clone());
            })
            .expect("the registry is free");
        let result = layer.edit(f);
        layer.remove_sink(id).expect("the registry is free");
        match result {
            Ok(_) => Ok(std::rc::Rc::try_unwrap(captured).expect("sink dropped").into_inner()),
            Err(sdf::LayerError::Edit(sdf::EditError::Author(e))) => Err(e),
            Err(e) => panic!("no layer sink to veto and no borrow to conflict in tests: {e}"),
        }
    }

    /// Builds a one-layer graph + cache whose root is loaded from a real path,
    /// so the resolver can anchor clip asset paths relative to it.
    pub(super) fn single_layer_stack(path: &str) -> (LayerGraph, IndexCache) {
        let registry = sdf::LayerRegistry::default();
        let id = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), None, path);
        let layer = registry
            .open_layer(&id, ar::ResolverContext::empty())
            .expect("open root")
            .expect("root resolves");
        let graph = LayerGraph::from_layers(vec![layer], 0, registry);
        (graph, fresh_cache())
    }

    /// A root prim whose reference declares the same property with the other
    /// spec kind, so composing it reports one `InconsistentPropertyType`.
    pub(super) const CONFLICT_ROOT: &str =
        "#usda 1.0\ndef \"P\" (\n    references = @model.usd@</R>\n)\n{\n    double x = 1.0\n}\n";

    /// How many inconsistent-property-type diagnostics the cache currently
    /// reports.
    pub(super) fn conflict_count(cache: &IndexCache) -> usize {
        cache
            .composition_errors()
            .iter()
            .filter(|e| matches!(e, CompositionDiagnostic::InconsistentPropertyType { .. }))
            .count()
    }

    /// A graph of `root.usd` over `model.usd`, so the root can reference
    /// `@model.usd@` by name, plus an empty cache over it.
    pub(super) fn two_layer_stack(root: &str, model: &str) -> (LayerGraph, IndexCache) {
        let graph = LayerGraph::from_layers(
            vec![
                parse_named_layer("root.usd", root),
                parse_named_layer("model.usd", model),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        (graph, fresh_cache())
    }

    /// An index cache with no variant fallbacks, everything loaded, nothing
    /// masked — the default every composition fixture in this module wants.
    pub(super) fn fresh_cache() -> IndexCache {
        IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        )
    }

    /// The single-layer stack of the fixture `name`, and the prototype its
    /// instance `/A` registers.
    pub(super) fn prototype_of_a(name: &str) -> Result<(LayerGraph, IndexCache, Path)> {
        let (graph, mut cache) = single_layer_stack(&format!("{}/fixtures/{name}", manifest_dir()));
        let proto = cache
            .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
            .expect("A is an instance");
        Ok((graph, cache, proto))
    }

    /// The paths the work set holds, parents before children.
    pub(super) fn evicted(cache: &IndexCache) -> Vec<String> {
        super::super::index_store::tests::evicted(&cache.store)
    }

    /// Composes each of `paths`.
    pub(super) fn compose(graph: &LayerGraph, cache: &mut IndexCache, paths: &[impl AsRef<str>]) -> Result<()> {
        for path in paths {
            cache.ensure_index(&graph.read_view(), &sdf::path(path.as_ref())?)?;
        }
        Ok(())
    }

    /// The two-prim scene the work-set tests edit: `/Ref` references
    /// `/Source`, and `/Other` stands apart.
    pub(super) const REFERENCING: &str = r#"#usda 1.0

    def "Source"
    {
    def "Inner"
    {
        double x = 1
    }
    }

    def "Ref" (
    references = </Source>
    )
    {
    }

    def "Other"
    {
    }
    "#;

    /// Applies an edit to `field` at `path` in the stack's one layer.
    pub(super) fn edit_field(
        graph: &mut LayerGraph,
        cache: &mut IndexCache,
        path: &str,
        field: FieldKey,
    ) -> Result<()> {
        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&sdf::path(path)?)
            .note(field.as_str(), sdf::FieldChange::Value);
        run_change(graph, cache, &cl);
        Ok(())
    }

    /// Runs `cl`, a change to the stack's root layer, through the cache.
    pub(super) fn run_change(graph: &mut LayerGraph, cache: &mut IndexCache, cl: &sdf::ChangeList) {
        let root = graph.root_id().expect("a root layer");
        let mut changes = Changes::new();
        changes.did_change(cache, graph, &[LayerChanges::plain(root, cl)]);
        changes.apply(cache, graph);
    }
}
