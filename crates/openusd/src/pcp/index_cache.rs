//! Lazily-built cache of per-prim composition indices.
//!
//! The [`IndexCache`] is the primary interface between [`Stage`](crate::usd::Stage)
//! and the composition engine. It caches one [`PrimEntry`] per composed prim —
//! the [`PrimIndex`] plus the [`CompositionContext`] its children inherit — so
//! ancestor composition is never recomputed.
//!
//! Relocates (`layerRelocates`) are composed by the indexer as `ArcType::Relocate`
//! nodes; the cache applies each node's layer-stack relocates while folding the
//! child-name list (`compute_prim_child_names`), renaming or hiding relocated
//! sources and exposing targets in place.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::mem;

use rustc_hash::FxHashMap;

use crate::ar;
use crate::sdf;
use crate::sdf::schema::{ChildrenKey, FieldKey};
use crate::sdf::{LayerOffset, Path, SpecType};
use crate::tf::par::*;
use crate::tf::{self, Token};
use crate::ts;
use crate::vt::{self, Value};

use super::asset_resolve::{self, AssetMode, AssetSite};
use super::clip::{ClipCache, ClipQuery, ResolvedClipSet};
use super::clip_manifest;
use super::dependencies::Registration;
use super::diagnostics::Diagnostics;
use super::index_store::{Cacheable, IndexStore, Owner, PrimRevision, ScopedInvalidation, SpecRescan, ValueScope};
use super::instancing::{Answer, PrimRecord, PrototypeRegistry, RetiredPrototype, is_prototype_namespace};
use super::layer_graph::{LayerGraph, LayerRead, LayerStackIdentifier, LayerView, MuteChange, sublayer_introducer};
use super::layer_stack::{LayerStackId, StackMarks};
use super::load_rules::LoadRules;
use super::population_mask::PopulationMask;
use super::prim_graph::{ArcType, Node, NodeId, PrimIndexGraph, SpecSite};
use super::prim_index::{
    CompositionContext, Demand, PrimEntry, PrimIndex, PropertyTargetKind, Seeds, SiteScope, TargetMemo, TargetMemoKey,
};
use super::prim_resolve::{
    self, Composed, Composing, Folded, InstanceTargets, InvalidTargetKind, Series, Supplied, composes_over_weaker,
    kind_rewrites,
};
use super::relocates::{apply_child_relocates, chain_through_relocates, effective_relocates};
use super::value_resolve::{
    self, ClipProbe, OpinionResolver, OpinionSite, Resolution, ResolveMode, ResolveNode, ResolveSourceKind,
    ResolvedSite, SampleField, SelectedSite, Step, TimedValue, ValueState, Withheld,
};
use super::{
    CompositionDiagnostic, IncompleteClipManifest, LayerId, MapFunction, QueryError, StackIdentity, VariantFallbackMap,
};

/// What [`IndexCache::edit_target_node_info`] reports for an arc node: the target
/// layer, the node's spec-to-scene mapping, and the value identity of the layer
/// stack it composes in, so an edit target resolves the same (possibly
/// contextual) stack wherever it is installed.
type EditTargetNodeInfo = (LayerId, MapFunction, StackIdentity);

/// Lazily-built composition graph.
///
/// Caches a [`PrimEntry`] per composed prim. When a prim is queried for the
/// first time, its index is built using the parent's cached context (if
/// available). During depth-first traversal, parents are always composed before
/// children, so the context chain is always populated.
///
/// An optional [`VariantFallbackMap`] provides fallback selections for variant
/// sets that have no authored opinion. Authored selections always take priority;
/// fallbacks are tried in order, and a set with no applicable fallback stays
/// unselected.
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
    /// the population reaches it, whether it is an instance, and its own
    /// status inputs (spec 11.3.3). The population and instancing answers are defined over
    /// the parent's, so a top-down traversal computes each prim's in O(1),
    /// and a query reads its answer with one lookup. An answer that depends
    /// on a layer still loading, or that names an unregistered prototype
    /// namespace, is not recorded ([`Self::provisional`]). Cleared wholesale
    /// with the population ([`Self::invalidate_population`]) and whenever
    /// prototypes are invalidated ([`Self::invalidate_prototypes`]).
    pub(super) records: sdf::PathMap<PrimRecord>,
    /// The prototype each instance registered under
    /// ([`register_prototype`](Self::register_prototype)), by the path the
    /// instance composes at. The registry's reverse index holds an
    /// instance's root until the prototype retires; this map is cleared with
    /// [`records`](Self::records), and the instance then registers again
    /// under its key as it is.
    pub(super) registered: sdf::PathMap<Path>,
    /// Advanced whenever the composed population may differ — see
    /// [`Self::invalidate_population`]. Distinct from
    /// [`revision`](Self::revision), which every edit batch advances: a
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
    /// One-shot errors from layer collection that the [`LayerGraph`](super::layer_graph::LayerGraph)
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
    /// across the builds run in a pass. [`Stage::with_cache`](crate::usd::Stage)
    /// drains it, opens the layers, and recomposes. A plain `Vec` mutated through
    /// `&mut self` — pcp keeps no interior mutability. `pub(super)` so the
    /// instancing pass can detect a demand fired mid-redirect (see
    /// [`effective_path`](Self::effective_path)).
    pub(super) pending_loads: Vec<Demand>,
    /// Where the last [`prefetch`](Self::prefetch) of each root, under
    /// each descent, stopped.
    prefetching: Prefetching,
    /// The builds a walk of a settlement pass composed ahead of it
    /// ([`speculate`](Self::speculate)), each taken where the walk builds
    /// the prim.
    speculated: WalkTable<Box<Speculated>>,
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
    /// The owner every registration is credited to while temporary load
    /// rules are installed ([`set_private`](Self::set_private)), the roots it
    /// mints kept private.
    pub(super) private: Option<Owner>,
    /// The roots minted while [`private`](Self::private) was set that no
    /// real work has reached since. One retired stays, for the notices
    /// still to be built of its namespace to leave it out: a root's number
    /// is never minted again.
    pub(super) private_roots: sdf::PathSet,
    /// The roots live when [`private`](Self::private) was set: one the
    /// temporary rules retired and their restore took back is no private
    /// mint.
    pub(super) live_roots: sdf::PathSet,
    /// Each `/__Prototype_N` root a registration materialized, with the
    /// owner it is credited to, since they were last taken
    /// ([`take_minted`](Self::take_minted)): a fresh mint, a retired root an
    /// instance took back, or a private root real work reached.
    pub(super) minted: Vec<(Path, Owner)>,
}

/// Where the [`prefetch`](IndexCache::prefetch)es since the stage last
/// changed what it composes stopped.
#[derive(Default)]
struct Prefetching {
    /// [`IndexCache::prefetch_stamp`] when they ran: a later prefetch
    /// resumes from what one left only while it holds.
    stamp: (u64, u64),
    /// The prims each prefetch left to compose once the layers they
    /// demanded load, each with its subtree, by root and descent: none when
    /// it composed everything it reached.
    waiting: HashMap<(Path, Descent), Vec<Path>>,
}

impl Prefetching {
    /// What the prefetches under `stamp` left, emptied when it is not the
    /// stamp they ran under.
    fn at(&mut self, stamp: (u64, u64)) -> &mut HashMap<(Path, Descent), Vec<Path>> {
        if self.stamp != stamp {
            self.stamp = stamp;
            self.waiting = HashMap::new();
        }
        &mut self.waiting
    }
}

/// What a build of one prim produced, for the cache to admit
/// ([`IndexCache::admit`]). Composing one reads no cache state but the
/// parent's entry, so the builds of sibling prims run on any thread.
struct Built {
    /// The composed index, with the recoverable errors the build recorded
    /// and its inconsistent property types, which a build that waits on a
    /// layer leaves unread.
    prim: Cacheable,
    /// The layers the build demanded.
    demands: Vec<Demand>,
    /// The dependencies the index registers.
    registration: Registration,
    /// How many nodes the index copied from its parent's.
    nodes_copied: usize,
    /// Whether the prim is an instance ([`PrimIndex::is_instanceable`]),
    /// read where it was built, and taken only once the index is admitted.
    /// A build that waits on a layer is not admitted, and reads `false`.
    instanceable: Result<bool, QueryError>,
}

impl Built {
    /// Composes the prim at `path` below a parent whose children inherit
    /// `parent_ctx`, reading the parent's index from `seeds`.
    fn compose(
        path: &Path,
        layers: LayerRead<'_>,
        parent_ctx: &CompositionContext,
        fallbacks: &VariantFallbackMap,
        seeds: Seeds<'_>,
        load_payloads: bool,
    ) -> Result<Self, QueryError> {
        let (mut index, errors, demands, expr_var_deps, nodes_copied) =
            PrimIndex::build_with_cache(path, layers, parent_ctx, fallbacks, seeds, load_payloads)?;
        // Retain recoverable composition errors recorded during the build
        // (e.g. an unresolvable arc). An invalid opinion at a relocation
        // source is reported "while composing" this prim, so stamp its path:
        // the indexer may have recorded it deep in a sub-index build whose own
        // site path differs.
        //
        // Rebuilt through the collection, since stamping can make two
        // diagnostics from different sub-builds equal and only a re-insertion
        // applies uniqueness to the stamped values.
        let errors = errors
            .into_iter()
            .map(|mut error| {
                match &mut error {
                    CompositionDiagnostic::OpinionAtRelocationSource { composing, .. }
                    | CompositionDiagnostic::ProhibitedRelocationSource { composing, .. } => *composing = path.clone(),
                    CompositionDiagnostic::ArcCycle(info) => info.composing = path.clone(),
                    _ => {}
                }
                error
            })
            .collect();
        // Inside an instance, local opinions on descendants are discarded
        // (spec 11.3.3): the indexer marked the local root site inert for a
        // prim whose parent context is within an instance, so the local arcs
        // were never followed. The ancestral arcs the instance prim is nested
        // under contribute opinions at the instance's own namespace that must
        // not leak into the shared subtree either, so this inerts those outer
        // arcs too (the C++ `!HasTransitiveDirectDependency` nodes), leaving
        // only the arcs introduced at the instance and their subtrees. Runs
        // before the instance state and the property types are read below,
        // so the suppressed opinions are already inert.
        if let Some(depth) = parent_ctx.instance_depth {
            index.mark_instance_local_inert(path.prim_element_count() as u16, depth);
        }
        let registration = Registration::of(path, &index, &layers, expr_var_deps);
        // Inconsistent property types are reported at prim composition (C++
        // `PcpErrorInconsistentPropertyType`), so a conflict is visible when
        // nobody asks for a property stack, and recorded on the entry the
        // build produces: the conflict is a fact about that composed prim and
        // lasts exactly as long as it does. A property stack query detects the
        // same conflict again from its own walk and reports it into the
        // transient channel; the two owners are folded through one
        // collection, so the diagnostic reads once however many passes found
        // it.
        let (instanceable, property_errors) = match demands.iter().any(Demand::waits) {
            true => (Ok(false), Diagnostics::default()),
            false => (
                index.is_instanceable(layers, path.prim_element_count() as u16),
                property_type_conflicts(layers, &index, path),
            ),
        };
        Ok(Self {
            prim: Cacheable::new(index, errors, property_errors),
            demands,
            registration,
            nodes_copied,
            instanceable,
        })
    }
}

/// What the builds composed on the thread pool share
/// ([`IndexCache::speculate`], [`IndexCache::prefetch`]).
#[derive(Clone, Copy)]
struct Builds<'a> {
    /// The layers the builds read.
    layers: LayerRead<'a>,
    /// The cache's variant fallbacks.
    fallbacks: &'a VariantFallbackMap,
    /// The resolver cache each build shares.
    scope: &'a ar::CacheHandle,
}

impl Builds<'_> {
    /// Composes `path` under `context` from `seeds`, with `load_payloads`
    /// ([`Built::compose`]), in a resolver cache scope sharing
    /// [`scope`](Self::scope).
    fn compose(
        &self,
        path: &Path,
        context: &CompositionContext,
        seeds: Seeds<'_>,
        load_payloads: bool,
    ) -> Result<Built, QueryError> {
        let _scope = ar::CacheScope::begin_shared(self.scope);
        Built::compose(path, self.layers, context, self.fallbacks, seeds, load_payloads)
    }
}

/// What a walk of a settlement pass composed of its prims, by path. An
/// entry the cache drops may change what any of them composes. The table
/// holds while the cache has dropped none since it was stamped
/// ([`IndexStore::evictions`]).
struct WalkTable<T> {
    /// What was composed, by prim.
    entries: sdf::PathTable<T>,
    /// [`IndexStore::evictions`] when [`entries`](Self::entries) were
    /// composed.
    at: u64,
}

impl<T> WalkTable<T> {
    /// An empty table, stamped `at`.
    fn new(at: u64) -> Self {
        Self {
            entries: sdf::PathTable::new(),
            at,
        }
    }

    /// Empties the table and stamps it `evictions` when the cache has
    /// dropped an entry since it was stamped. Returns whether it did.
    fn expire(&mut self, evictions: u64) -> bool {
        if self.at == evictions {
            return false;
        }
        self.entries.clear();
        self.at = evictions;
        true
    }
}

/// A [`Built`] composed ahead of the build that takes it
/// ([`IndexCache::speculate`]). It holds while its [`WalkTable`] does, the
/// prim's payload decision is the same, and, for one seeded from its
/// parent's speculated build, the parent is cached from that build.
struct Speculated {
    /// The build.
    built: Built,
    /// Whether it included the prim's payloads.
    load_payloads: bool,
    /// Whether it was seeded from its parent's speculated build, not from
    /// the parent's cached entry.
    seeded: bool,
}

/// A build of a walk of a settlement pass that waited on a layer, leaving
/// its prim uncached ([`IndexCache::build_index`]). No layer loads before
/// the walk ends, so a build of the prim from the same inputs waits on the
/// same layers and raises the same demands. It holds while its
/// [`WalkTable`] does and the prim's context, payload decision and cached
/// parent are as they were.
struct Waited {
    /// The demands the build raised.
    demands: Vec<Demand>,
    /// The context it composed under.
    context: CompositionContext,
    /// Whether it included the prim's payloads.
    load_payloads: bool,
    /// Whether the prim's parent was cached, which seeds the build.
    parent_cached: bool,
}

/// What every build of one [`IndexCache::speculate`] reads.
struct Speculation<'a> {
    /// What the builds share.
    builds: Builds<'a>,
    /// Each prim the builds may compose, with whether it includes its
    /// payloads, and its children among the prims composed.
    below: &'a sdf::PathMap<(bool, Vec<&'a Path>)>,
}

/// A build of a [`Speculation`], with the context its children compose
/// under where the speculation descends below it.
struct Ahead<'a> {
    /// The prim built.
    path: &'a Path,
    /// The build.
    speculated: Speculated,
    /// The context the prim's children compose under, `None` where they
    /// are not composed.
    below: Option<CompositionContext>,
}

impl<'a> Speculation<'a> {
    /// The speculated builds of `roots`, each composed under its context
    /// from the cache's `entries`, and of the prims to compose below them,
    /// a level at a time, with how many builds were composed.
    fn subtrees(
        &self,
        roots: &[(&'a Path, CompositionContext)],
        entries: &sdf::PathTable<PrimEntry>,
    ) -> (u64, Vec<(Path, Box<Speculated>)>) {
        let mut composed = roots.len() as u64;
        let mut level: Vec<Ahead<'a>> = roots
            .maybe_par_iter()
            .filter_map(|&(path, ref context)| self.compose(path, context, Seeds::of(entries, path), false))
            .collect();
        let mut speculated = Vec::new();
        while !level.is_empty() {
            let jobs: Vec<(&'a Path, &CompositionContext, &PrimIndex)> = level
                .iter()
                .filter_map(|ahead| Some((ahead, ahead.below.as_ref()?)))
                .flat_map(|(ahead, context)| {
                    let index = ahead.speculated.built.prim.index();
                    self.below[ahead.path]
                        .1
                        .iter()
                        .map(move |&child| (child, context, index))
                })
                .collect();
            composed += jobs.len() as u64;
            let next: Vec<Ahead<'a>> = jobs
                .maybe_par_iter()
                .filter_map(|&(path, context, parent)| {
                    let seeds = Seeds {
                        own: None,
                        parent: Some(parent),
                    };
                    self.compose(path, context, seeds, true)
                })
                .collect();
            speculated.extend(
                level
                    .into_iter()
                    .map(|ahead| (ahead.path.clone(), Box::new(ahead.speculated))),
            );
            level = next;
        }
        (composed, speculated)
    }

    /// The speculated build of `path`, composed under `context` from
    /// `seeds`, whose parent is a speculated build when `seeded`. `None`
    /// for a build that fails, which composes again in the walk, to report
    /// there.
    fn compose(
        &self,
        path: &'a Path,
        context: &CompositionContext,
        seeds: Seeds<'_>,
        seeded: bool,
    ) -> Option<Ahead<'a>> {
        let (load_payloads, children) = &self.below[path];
        let built = self.builds.compose(path, context, seeds, *load_payloads).ok()?;
        // Nothing is composed below a build that waits on a layer, an
        // instance, or a prim that populates no children: one that composes
        // nothing, or one whose `active` reads `false`. A prototype's prims
        // read their status through the instance that composes them.
        let index = built.prim.index();
        let descends = !children.is_empty()
            && !built.demands.iter().any(Demand::waits)
            && matches!(built.instanceable, Ok(false))
            && (is_prototype_namespace(path)
                || !index.is_empty()
                    && !matches!(
                        index.resolve_plain(FieldKey::Active.as_str(), self.builds.layers),
                        Some(Ok(Some(Value::Bool(false))))
                    ));
        let below = descends.then(|| child_context(index, path, context, false));
        Some(Ahead {
            path,
            speculated: Speculated {
                built,
                load_payloads: *load_payloads,
                seeded,
            },
            below,
        })
    }
}

/// What a prefetch reads off a prim it built, on the worker that built it:
/// what the walk it runs ahead of reads of the prim's status, and the names
/// of the children that walk visits below it.
struct Expansion {
    /// What was read of the prim's status.
    status: ExpansionStatus,
    /// The composed child names, before the population mask filters them;
    /// `None` where the traversal does not descend.
    children: Option<Vec<Token>>,
}

/// What an [`Expansion`] read of a prim's status, for the prim's
/// [`PrimRecord`]: as much as the walk the prefetch runs ahead of reads, so
/// the prefetch reports no failure that walk would not.
enum ExpansionStatus {
    /// What the prim's opinions say of its own status ([`OwnStatus::read`]),
    /// `None` where nothing composes, for a walk that reads it
    /// ([`Descent::status`]).
    Own(Option<OwnStatus>),
    /// Whether the prim is populated ([`IndexCache::is_populated`]), for a
    /// walk that reads its existence and `active` alone.
    Populated(bool),
}

impl Expansion {
    /// Reads `built`, the populated child of a populated prim at a path no
    /// prototype redirects, through `layers`, under load rules when `ruled`
    /// that include it when `loaded`, composing its child names where a walk
    /// pruning by `descent` descends. `None` when the build waits on a
    /// layer, which leaves the prim uncached, or when a field fails to read
    /// or holds an `asset`-typed opinion, which the cache's own read reports.
    ///
    /// TODO(perf): a prim admission then leaves waiting for a layer its
    /// own build did not demand has its names composed for nothing.
    fn read(built: &Built, layers: LayerRead<'_>, ruled: bool, loaded: bool, descent: Descent) -> Option<Self> {
        if built.demands.iter().any(Demand::waits) {
            return None;
        }
        let index = built.prim.index();
        if index.is_empty() {
            return Some(Self {
                status: match descent.status {
                    true => ExpansionStatus::Own(None),
                    false => ExpansionStatus::Populated(false),
                },
                children: None,
            });
        }
        let mut plain = true;
        let mut read = |field: &str| {
            index.resolve_plain(field, layers).unwrap_or_else(|| {
                plain = false;
                Ok(None)
            })
        };
        let (status, descends) = if descent.status {
            let own = OwnStatus::read(false, ruled, &mut read).ok()?;
            (
                ExpansionStatus::Own(Some(own)),
                own.include(|| loaded).descends(descent),
            )
        } else {
            let active = read_active(false, &mut read).ok()?;
            (ExpansionStatus::Populated(active), active)
        };
        if !plain {
            return None;
        }
        // An instance stops the traversal; admission records it.
        let descends = descends && matches!(built.instanceable, Ok(false));
        Some(Self {
            status,
            children: descends.then(|| compose_child_names(index, layers, None).0),
        })
    }
}

/// The composed prims a spec-tier rescan reached
/// ([`IndexCache::rescan_specs`]), apart by what a consumer must do (C++
/// `PcpChanges::DidChangeSpecs`).
#[derive(Debug, Default)]
pub(crate) struct Rescanned {
    /// The prims to re-resolve, each standing for itself alone: an index the
    /// refresh could not make current and dropped, a prim reached through an
    /// ancestor with no index cached, a prim that gained its first opinion or
    /// lost its last, and the instances and prototype roots whose instance key
    /// the spec moved, with the prototypes retired.
    pub(crate) resynced: Vec<Path>,
    /// The prims refreshed in place: a site of theirs gained or lost an
    /// opinion, and they compose as they did otherwise.
    pub(crate) refreshed: Vec<Path>,
}

/// A prim's own contribution to its inherited status: the inputs C++
/// `Usd_PrimData::_ComposeAndCacheFlags` reads from the prim itself before
/// combining them with its parent's flags, which [`IndexCache::own_status`]
/// answers in one borrow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OwnStatus {
    /// The prim's composed `active`, `true` when unauthored.
    pub active: bool,
    /// Whether the prim's specifier defines it (`def` or `class`).
    pub defining: bool,
    /// Whether the prim's specifier is `class`.
    pub class: bool,
    /// Whether the load rules include the prim's own payload: `true` for a
    /// prim without one, and under no rules at all.
    pub payload_included: bool,
}

impl OwnStatus {
    /// The own status of a prim that composes, each field resolved through
    /// `read`, short of the load rules: when `ruled`, a prim with a payload
    /// reads as excluded, for [`include`](Self::include) to decide. A
    /// prototype root (`prototype`) reads no opinions: it is an active `def`
    /// without a payload, as C++ `Usd_PrimData` sets it.
    pub(crate) fn read(
        prototype: bool,
        ruled: bool,
        read: &mut impl FnMut(&str) -> Result<Option<Value>, QueryError>,
    ) -> Result<Self, QueryError> {
        if prototype {
            return Ok(Self {
                active: true,
                defining: true,
                class: false,
                payload_included: true,
            });
        }
        let active = read_active(false, read)?;
        let specifier = read(FieldKey::Specifier.as_str())?
            .map(sdf::Specifier::try_from)
            .transpose()?;
        let payload_included = !ruled || !read_has_payload(false, read)?;
        Ok(Self {
            active,
            defining: matches!(specifier, Some(sdf::Specifier::Def | sdf::Specifier::Class)),
            class: specifier == Some(sdf::Specifier::Class),
            payload_included,
        })
    }

    /// The status with the load rules' answer for a prim whose payload they
    /// decide, which `loaded` gives and is asked for only then.
    pub(crate) fn include(mut self, loaded: impl FnOnce() -> bool) -> Self {
        if !self.payload_included {
            self.payload_included = loaded();
        }
        self
    }

    /// Whether a walk pruning by `descent` descends below the prim, unless
    /// the prim is an instance: it is active and passes each of `descent`'s
    /// tests.
    pub(crate) fn descends(&self, descent: Descent) -> bool {
        self.active
            && (self.payload_included || !descent.loaded)
            && (self.defining || !descent.defined)
            && (!self.class || !descent.concrete)
    }
}

/// The prims a walk descends below, by their own status, and what it reads
/// of each: the children predicate C++
/// `PcpCache::ComputePrimIndexesInParallel` is handed, for a
/// [`prefetch`](IndexCache::prefetch) to compose and read what the walk
/// reads. A prefetch descends below no inactive prim and no instance,
/// whatever the walk prunes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Descent {
    /// Whether the walk reads each prim's own status
    /// ([`IndexCache::own_status`]); without it, it reads only whether the
    /// prim is populated ([`IndexCache::is_populated`]).
    pub status: bool,
    /// Whether the walk prunes below a prim whose payload the load rules
    /// exclude.
    pub loaded: bool,
    /// Whether it prunes below a prim whose specifier does not define it.
    pub defined: bool,
    /// Whether it prunes below a `class` prim.
    pub concrete: bool,
}

impl Descent {
    /// A walk of every populated prim, which reads whether each is
    /// populated and descends below each active one.
    pub(crate) const POPULATED: Self = Self {
        status: false,
        loaded: false,
        defined: false,
        concrete: false,
    };
}

/// The resolved source of an attribute's value at a time code, the cacheable
/// half of [`IndexCache::value_at`]. A cached view
/// ([`Stage::attribute_query`](crate::usd::Stage::attribute_query)) resolves
/// this once, paying the opinion walk, then replays it across many time
/// codes.
pub(crate) enum AttributeValueSource {
    /// A time-independent value: a `default` opinion (local or fallback), or
    /// `None` when the attribute is unauthored, masked out, or blocked. The
    /// same value resolves at every time code.
    ///
    /// `Static(None)` is the default source — "this attribute resolves to
    /// nothing" — which is what a query on a prim the stage does not hold
    /// returns.
    Static(Option<Value>),
    /// A time-sampled source: the layer and spec path of the matched map, its
    /// node's layer offset, and where it was authored. The map stays in its
    /// layer, in the node's layer time frame, and each query reads from it
    /// the samples it interpolates from ([`Self::sample_at`]), as C++
    /// `UsdAttributeQuery` reads through the layer its resolve info names.
    ///
    /// The site travels with the source so a replayed read resolves an `asset`
    /// value exactly as a direct one does. Only the interpolated value is
    /// resolved, never the whole map: an expression authored at one time must
    /// not be reported by a read that selected another
    /// ([`IndexCache::resolve_asset_values`]).
    ///
    /// The site's graph handles stay valid for as long as this source does. A
    /// stale handle would panic rather than mislead, but stack reclamation
    /// retires only a stack no cached entry owns, and a live entry owns every
    /// stack in its arena — so the handles are valid exactly while the prim's
    /// [`PrimRevision`] stamp still validates, which is what gates the replay.
    TimeSamples {
        layer: LayerId,
        path: Path,
        offset: LayerOffset,
        site: AssetSite,
    },
    /// A spline source: the spline, which shares its data with the layer's,
    /// and its node's layer offset (C++ `UsdResolveInfo::_spline`). Each
    /// query evaluates it at the time mapped into its layer's.
    Spline { spline: ts::Spline, offset: LayerOffset },
    /// The value is resolved per time code through [`IndexCache::value_at`]
    /// rather than snapshotted: value clips select a different clip layer per
    /// time (spec 12.3.4), and a composing value can draw on a source that
    /// does, so neither can be replayed from one answer.
    PerTime,
}

impl Default for AttributeValueSource {
    fn default() -> Self {
        Self::Static(None)
    }
}

impl AttributeValueSource {
    /// Reads the sample map at `path` in `layer` at stage `time`: the value
    /// `interp` makes of the samples bracketing it, in stage time, or `None`
    /// where the sample that answers is a block. The read of a
    /// [`TimeSamples`](Self::TimeSamples) source.
    pub(crate) fn sample_at(
        graph: &LayerView<'_>,
        layer: LayerId,
        path: &Path,
        offset: LayerOffset,
        time: f64,
        interp: &dyn Fn(&sdf::TimeSampleMap, f64) -> Option<Value>,
    ) -> Result<Option<Value>, QueryError> {
        // A source is replayed under the stamp that vouches for its layer; one
        // the stage could not stamp may outlive it, and then reads no value.
        let Some(layer) = graph.try_layer(layer) else {
            return Ok(None);
        };
        let field = layer.data().bracketing_samples(path, offset.inverse().apply(time))?;
        Ok(match field.as_deref() {
            Some(Value::TimeSamples(samples)) => offset.sample_in_stage_time(samples, time, interp),
            _ => None,
        })
    }
}

/// An [`AttributeValueSource`] with the stamp that says how long replaying it
/// stays correct — what [`IndexCache::resolve_value_source`] hands back.
///
/// A cached view (`usd::AttributeQuery`) keeps all four together and replays the
/// source only while the stamp still validates; resolving and stamping happen in
/// one borrow, so no edit can land between the answer and the token that guards
/// it.
///
/// The default — no value, no revision — is what a query on a prim the stage
/// does not hold resolves to (`Stage::masked`): such a prim composes no index,
/// so there is nothing to validate against and nothing to memoize.
#[derive(Default)]
pub(crate) struct StampedValueSource {
    /// The composed prim the source resolved from. For an instance proxy this
    /// is the prototype prim that answered, not the queried path.
    pub prim: Path,
    /// [`prim`](Self::prim)'s revision, or `None` when no index is cached
    /// there. A `None` stamp can never validate, so its source must not be
    /// memoized.
    pub revision: Option<PrimRevision>,
    /// The population epoch to re-check, set only when the answer came from a
    /// prim other than the queried one — the redirection that reached it is
    /// itself memoized per epoch.
    pub redirect_epoch: Option<u64>,
    /// The resolved source.
    pub source: AttributeValueSource,
}

/// Collapses the spec sentinels for "no value" ([`Value::ValueBlock`] and
/// [`Value::None`]) to `None`, passing any real value through as `Some`. An
/// authored block stops fall-through to weaker sources yet presents as absent.
pub(super) fn block_to_none(value: Value) -> Option<Value> {
    match value {
        Value::ValueBlock | Value::None => None,
        other => Some(other),
    }
}

/// The property-kind rule a spec stack applies: the strongest spec's kind
/// (attribute vs relationship) defines the property, and a weaker spec of the
/// other kind is inconsistent (C++ `PcpErrorInconsistentPropertyType`) — it is
/// dropped from the stack and reported.
///
/// Driven by both walks that build a property stack, so the rule is stated once.
#[derive(Default)]
struct DefiningKind {
    defining: Option<(SpecType, String, Path)>,
}

impl DefiningKind {
    /// Offers one spec to the rule. `None` admits it to the stack; `Some`
    /// rejects it and carries the conflict to report. `prop_path` is called
    /// only to build that conflict.
    fn admit(
        &mut self,
        spec_type: SpecType,
        layer: &str,
        path: &Path,
        prop_path: impl FnOnce() -> Path,
        prim_path: &Path,
    ) -> Option<CompositionDiagnostic> {
        match &self.defining {
            None => {
                self.defining = Some((spec_type, layer.to_string(), path.clone()));
                None
            }
            Some((def_type, def_layer, def_path)) if *def_type != spec_type => {
                Some(CompositionDiagnostic::InconsistentPropertyType {
                    property: prop_path(),
                    defining_layer: def_layer.clone(),
                    defining_path: def_path.clone(),
                    defining_is_attribute: *def_type == SpecType::Attribute,
                    conflicting_layer: layer.to_string(),
                    conflicting_path: path.clone(),
                    conflicting_is_attribute: spec_type == SpecType::Attribute,
                    composing: prim_path.clone(),
                })
            }
            Some(_) => None,
        }
    }
}

/// The clip tier of one value-resolution walk: the sets that can source the
/// property, and the cache fields consulting them needs while the site walk
/// holds the store.
struct ClipTier<'a> {
    /// The anchor prims carrying clip sets — the property's own prim and each
    /// ancestor, nearest first, so a nearer set overrides one on an ancestor
    /// (spec 12.3.4.5).
    ///
    /// Composed on the first site that consults clips rather than ahead of the
    /// walk, so a read a stronger opinion answers raises none of the diagnostics
    /// composing them would. Once that site is reached every clip-bearing
    /// ancestor composes, since a nearer set overriding a further one is decided
    /// per property rather than per anchor.
    anchors: Option<Vec<(Path, Vec<ResolvedClipSet>)>>,
    /// The `(anchor, set)` positions already offered to the resolver.
    ///
    /// One layer stack can reach the walk through several nodes — a variant
    /// branch beside its own root, an arc grafted twice — and a set introduced
    /// in that stack applies at each of them. A set is one source and answers
    /// the same wherever it is reached, so it is consulted at the strongest site
    /// it matches and not again.
    offered: HashSet<(usize, usize)>,
    store: &'a IndexStore,
    cache: &'a mut ClipCache,
    query_diagnostics: &'a mut Diagnostics,
}

impl<'a> ClipTier<'a> {
    fn new(store: &'a IndexStore, cache: &'a mut ClipCache, query_diagnostics: &'a mut Diagnostics) -> Self {
        Self {
            anchors: None,
            offered: HashSet::new(),
            store,
            cache,
            query_diagnostics,
        }
    }

    /// Offers every clip set introduced at `site` to `resolver`, nearest anchor
    /// first, until one answers.
    fn visit<R: OpinionResolver>(
        &mut self,
        graph: &LayerView<'_>,
        prim: &Path,
        suffix: &str,
        site: &OpinionSite<'_>,
        resolver: &mut R,
    ) -> Result<Step, QueryError> {
        self.compose_anchors(graph, prim)?;
        let Self {
            anchors,
            offered,
            cache,
            query_diagnostics,
            ..
        } = self;
        for (anchor_index, (anchor, sets)) in anchors.as_deref().unwrap_or_default().iter().enumerate() {
            for (set_index, set) in sets.iter().enumerate() {
                if !set.source.applies_at(site.node, site.layer) || !offered.insert((anchor_index, set_index)) {
                    continue;
                }
                // Record what the set reads before it is consulted, so a clip
                // that fails to open — or names no layer yet — is still a
                // dependency the cache can be invalidated through.
                cache.register_set_sources(graph, anchor, set);
                let step = {
                    let mut probe = ClipProbe {
                        cache,
                        graph,
                        diagnostics: query_diagnostics,
                        set,
                        query: ClipQuery {
                            anchor,
                            attr_prim: prim,
                            suffix,
                            assets: resolver.asset_mode(),
                        },
                    };
                    resolver.on_clips(&mut probe, site)
                };
                // A set that answered has spoken for this site, so no other
                // set introduced here is consulted for the same value.
                let step = step?;
                if step.leaves_site() {
                    return Ok(step);
                }
            }
        }
        Ok(Step::Continue)
    }

    /// Composes the anchors on the first call, leaving them in place after.
    ///
    /// Only a prim that authors clip metadata can carry a set, and the presence
    /// flag is monotone down the namespace, so an ancestor that reports none
    /// ends the walk: nothing above it can carry one either.
    fn compose_anchors(&mut self, graph: &LayerView<'_>, prim: &Path) -> Result<(), QueryError> {
        if self.anchors.is_some() {
            return Ok(());
        }
        let mut anchors = Vec::new();
        for anchor in prim.ancestors_below_root() {
            if !self.store.context_at(&anchor).is_some_and(|ctx| ctx.may_have_clips) {
                break;
            }
            let index = self.store.cached(&anchor);
            if !index.authors_clips() {
                continue;
            }
            let mut errors = Diagnostics::default();
            let sets = index.resolve_clip_sets(graph, &mut errors)?;
            self.query_diagnostics.extend(errors);
            if !sets.is_empty() {
                anchors.push((anchor, sets));
            }
        }
        self.anchors = Some(anchors);
        Ok(())
    }
}

/// Folds a source's value into a composition a walk is reading the *shape* of,
/// and reports what it did to it.
///
/// The value is owned only where the answer depends on keeping it: a value
/// nothing weaker can change closes the composition, and a walk that asks only
/// how far to read never copies one — which is every source of an ordinary
/// dense value. A walk that wants the composed value itself folds it in
/// through [`Composing::fold`] instead.
fn probe_source(composing: &mut Composing, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Folded {
    if composing.is_empty() && !composes_over_weaker(&value) {
        return Folded::Closed;
    }
    composing.fold(value.into_owned(), &site.query_path, site.node.map_to_root())
}

/// How an attribute value read reads (the options of
/// [`IndexCache::value_at`]).
#[derive(Debug, Clone, Copy)]
pub(crate) struct ValueRead {
    /// The kinds a typed read accepts (C++ `UsdAttribute::Get<T>`): at the
    /// default time an initial `default` of any other kind is passed over for
    /// a weaker one. `None` for an untyped read.
    pub(crate) accepts: Option<fn(vt::ValueKind) -> bool>,
    /// What the read makes of an `asset` path in the value.
    pub(crate) assets: AssetMode,
}

impl Default for ValueRead {
    /// An untyped read that resolves its asset paths.
    fn default() -> Self {
        Self {
            accepts: None,
            assets: AssetMode::Resolve,
        }
    }
}

/// An attribute query's answer, or the report that the answer turns on
/// whether a schema declares the attribute, which only `usd` knows (see
/// [`IndexCache::ensure_attr_index`]).
#[derive(Debug)]
pub(crate) enum Gated<T> {
    /// What the query resolved.
    Answer(T),
    /// No layer authors the attribute and a value clip reaches its prim: a
    /// clip answers for the attribute if a schema declares it, and the query
    /// asked as though none does. `undeclared` is the answer where none does.
    NeedsDeclaration { undeclared: T },
}

impl<T> Gated<T> {
    /// Either answer passed through `f`.
    pub(crate) fn map<U>(self, f: impl FnOnce(T) -> U) -> Gated<U> {
        match self {
            Self::Answer(answer) => Gated::Answer(f(answer)),
            Self::NeedsDeclaration { undeclared } => Gated::NeedsDeclaration {
                undeclared: f(undeclared),
            },
        }
    }
}

impl<T: Default> Default for Gated<T> {
    /// The answer for a prim the stage does not hold.
    fn default() -> Self {
        Self::Answer(T::default())
    }
}

/// Where an attribute query reads, as [`IndexCache::ensure_attr_index`]
/// finds it.
enum AttrIndex {
    /// The owning prim, composed, and the property suffix.
    Indexed(Path, String),
    /// Value resolution has nothing to answer for.
    Absent,
    /// A value clip answers if a schema declares the attribute
    /// ([`Gated::NeedsDeclaration`]).
    NeedsDeclaration,
}

impl AttrIndex {
    /// The owning prim and property suffix to read, or the answer a query
    /// gives without reading: `absent` where nothing answers, and where a
    /// declaration decides, gated on it.
    fn read<T>(self, absent: impl FnOnce() -> T) -> Result<(Path, String), Gated<T>> {
        match self {
            Self::Indexed(prim, suffix) => Ok((prim, suffix)),
            Self::Absent => Err(Gated::Answer(absent())),
            Self::NeedsDeclaration => Err(Gated::NeedsDeclaration { undeclared: absent() }),
        }
    }
}

/// Resolves an attribute's value (the resolver behind
/// [`IndexCache::value_at`]).
///
/// Each tier it reaches folds into one [`Composing`] value, so a source whose
/// value can still take a weaker opinion does not end the walk: a path
/// expression's `%_` draws on whatever answers next, be that a weaker layer's
/// `default`, its samples, or a value clip. C++ composes the same way, walking
/// the chain of resolve infos it built in one pass.
struct ValueAtResolver<'a> {
    graph: &'a LayerGraph,
    /// The stage time to resolve at, or `None` for the default time — which
    /// reaches neither of the time-varying tiers, since the walk skips them.
    time: Option<f64>,
    interp: &'a dyn Fn(&sdf::TimeSampleMap, f64) -> Option<Value>,
    composing: Composing,
    /// The expression failures met resolving an `asset` path in a source.
    errors: Diagnostics,
    /// Whether a time-varying source answered without a value. It decides
    /// the answer only where nothing stronger composed one.
    withheld: bool,
    /// The kinds the read accepts and what it makes of an `asset` path.
    read: ValueRead,
}

impl ValueAtResolver<'_> {
    /// Folds a source's value in and reports how far the walk goes on.
    ///
    /// `anchors` says whether an `asset` in the value is resolved against
    /// `site`, before it folds in, so an entry a weaker dictionary contributes
    /// keeps its own anchor. A value clip's tier resolves its values itself.
    fn fold(&mut self, value: Value, site: &OpinionSite<'_>, anchors: bool) -> Step {
        let assets = self.read.assets;
        let value = match anchors && assets.reaches(&value) {
            true => {
                let asset_site = site.asset_site(self.graph);
                asset_resolve::resolve_values(self.graph, value, Some(&asset_site), assets, &mut self.errors)
            }
            false => value,
        };
        self.composing
            .fold(value, &site.query_path, site.node.map_to_root())
            .step()
    }
}

impl OpinionResolver for ValueAtResolver<'_> {
    fn sample_time(&self) -> Option<f64> {
        self.time
    }

    fn asset_mode(&self) -> AssetMode {
        self.read.assets
    }

    fn on_time_samples(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        let Some(time) = self.time else {
            return Step::Continue;
        };
        let Some(value) = site
            .offset
            .sample_in_stage_time(samples, time, self.interp)
            .and_then(block_to_none)
        else {
            // The map answers the walk by being here, but supplies no value at
            // this time, so nothing weaker is read either.
            self.withheld = true;
            return Step::Stop;
        };
        self.fold(value, site, true)
    }

    fn on_spline(&mut self, spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        let Some(time) = self.time else {
            return Step::Continue;
        };
        let Some(value) = value_resolve::spline_value_at(spline, site.offset, time) else {
            // The spline answers the walk by being here, but has no value at
            // this time, so nothing weaker is read either.
            self.withheld = true;
            return Step::Stop;
        };
        self.fold(value, site, false)
    }

    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        // At the default time a typed read passes over an opinion of a kind it
        // does not accept and reads on, as C++ `UsdAttribute::Get<T>` does. Only
        // the initial value is chosen this way. A value that composes is kept
        // whatever its kind, and once composition has started every weaker
        // input goes to the composer, which may turn it into the composed kind.
        if self.time.is_none()
            && self.composing.is_empty()
            && let Some(accepts) = self.read.accepts
            && !accepts(vt::ValueKind::from(value.as_ref()))
            && !composes_over_weaker(&value)
        {
            return Step::Continue;
        }
        // The opinion is authored in the layer's own time frame, so a time code
        // in it reaches the stage through that layer's offset (spec 12.3.2.1).
        let value = site.offset.apply_to_value(&value).unwrap_or_else(|| value.into_owned());
        self.fold(value, site, true)
    }

    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        match kind {
            // Only samples were withheld: resolution carries on to this site's
            // own `default` and then to weaker sources.
            Withheld::TimeSamplesFieldBlock => Step::Continue,
            // A blocked `default` withholds the value from everything weaker,
            // leaving whatever stronger sources composed so far.
            Withheld::DefaultBlock => Step::Stop,
        }
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        let Some(time) = self.time else {
            return Ok(Step::Continue);
        };
        let answer = probe.answer_at(time, self.interp)?;
        if matches!(answer.value_state(), ValueState::Absent) {
            return Ok(Step::Continue);
        }
        // A set that owns the property answers even where it supplies no value,
        // so nothing weaker contributes.
        let Some(value) = answer.into_value().and_then(block_to_none) else {
            self.withheld = true;
            return Ok(Step::Stop);
        };
        // The clip tier resolves the assets in what it hands back, so the
        // composed value needs no anchor of its own from here.
        Ok(self.fold(value, site, false))
    }
}

/// Resolves the cacheable value source for an attribute (the resolver behind
/// [`IndexCache::resolve_value_source`]).
struct SourceResolver<'a> {
    graph: &'a LayerGraph,
    source: Option<AttributeValueSource>,
    /// Whether a `default` won, whose composed value the cached source holds.
    /// `false` when samples or clips won, or when nothing was authored.
    defaulted: bool,
    /// What the `default` opinions found so far compose to, which decides
    /// whether the walk reads on — an opinion the composition ignores does not
    /// end it, and the sources it goes on to draw on decide the answer.
    composing: Composing,
}

impl SourceResolver<'_> {
    /// Records that a `default` answered: a weaker source is reached only
    /// because that value composes, and the composition is read from where it
    /// began.
    fn select(&mut self) {
        self.defaulted = true;
    }
}

impl OpinionResolver for SourceResolver<'_> {
    fn reads_sample_kinds(&self) -> bool {
        true
    }

    /// The samples' kinds decide the source, so the map stays unread in its
    /// layer.
    ///
    /// TODO(perf): the asset site copies two strings for every sampled
    /// attribute, where the per-time read builds one only for a value that turns
    /// out to hold asset paths. The samples are not yet interpolated here, so
    /// the same guard does not apply; carrying the site's `layer` and stack id
    /// instead and resolving them when a replayed value first needs them would
    /// pay the copies only where they are read.
    fn on_sample_kinds(&mut self, kinds: &[vt::ValueKind], site: &OpinionSite<'_>) -> Option<Step> {
        // A map is replayed from its layer only where the samples are what
        // resolution reports: a value composition rewrites — one that draws on
        // weaker sources, or whose paths reach the stage through this node — is
        // resolved per time instead, as is anything a stronger composing value
        // draws on.
        if !self.composing.is_empty() || kinds.iter().any(|kind| kind_rewrites(*kind)) {
            self.source = Some(AttributeValueSource::PerTime);
            return Some(Step::Stop);
        }
        self.source = Some(AttributeValueSource::TimeSamples {
            layer: site.layer,
            path: site.query_path.clone(),
            offset: site.offset,
            site: site.asset_site(self.graph),
        });
        Some(Step::Stop)
    }

    /// A spline is replayed from the source itself. One a stronger composing
    /// value draws on is resolved per time instead, as samples are.
    fn on_spline(&mut self, spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        self.source = Some(match self.composing.is_empty() {
            true => AttributeValueSource::Spline {
                spline: spline.clone(),
                offset: site.offset,
            },
            false => AttributeValueSource::PerTime,
        });
        Step::Stop
    }

    /// A `default` answers with the value composed from the site it won at, so
    /// only that site is recorded and the value is read from it below.
    ///
    /// A composing one reads on: what it draws on decides whether the composed
    /// value can be snapshotted at all, and only a weaker source that varies
    /// with time rules that out.
    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        self.select();
        probe_source(&mut self.composing, value, site).step()
    }

    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        match matches!(kind, Withheld::DefaultBlock) {
            true => {
                self.select();
                Step::Stop
            }
            false => Step::Continue,
        }
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, _site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        // Participation alone decides: clip values are time-dependent, so the
        // query replays them through `value_at` per time code — whether the set
        // answers or a stronger composing `default` draws on it. Participation
        // reads the set's manifest, which a set authoring none generates from
        // its clips; a clip opens when a time it is active at is read.
        if !probe.sources()? {
            return Ok(Step::Continue);
        }
        self.source = Some(AttributeValueSource::PerTime);
        Ok(Step::Stop)
    }
}

/// Resolves an attribute's composed sample times and whether its winning source
/// can vary over time (the resolver behind [`IndexCache::time_sample_times`],
/// [`IndexCache::num_time_samples`] and
/// [`IndexCache::value_might_be_time_varying`]).
///
/// A composed value is a function of time, so this asks its question of one: a
/// source can block at one time, compose at another and be passed over at a
/// third, and only a per-time series says which. Every source folds into
/// [`SampleSeries`], and the times it answers with are that series'.
struct SampleTimesResolver {
    /// What the sources so far compose to over time. Its finite times are the
    /// answer, and whether any of them is still open decides how far the walk
    /// reads.
    series: Series<Composed>,
    /// Whether a source has answered, which the empty series cannot say: a
    /// participating clip set with no discrete times contributes no entry.
    answered: bool,
    /// The winning source's sample map, retimed into stage time. Filled only
    /// for [`Want::Map`] and [`Want::Flatten`], and only when a `timeSamples`
    /// opinion won: a clip set answers with a schedule rather than a map. For
    /// [`Want::Map`] the map must also win on its own, since a composed value
    /// is held by no authored map at all (see [`IndexCache::time_samples`]).
    map: Option<sdf::TimeSampleMap>,
    /// The site whose map [`map`](Self::map) is, which anchors an `asset` in
    /// it.
    map_site: Option<SelectedSite>,
    /// Whether the winning source may vary whatever its sample count: a clip
    /// set whose schedule alone can vary the value, or a single sample that
    /// composes. Only read for [`Want::Vary`].
    may_vary: bool,
    /// The sample count, where it is read without the times themselves.
    count: Option<usize>,
    /// How much of the winning source the caller reads.
    want: Want,
    /// Whether the walk follows a composing value to the sources it draws on.
    /// A map query does not: those samples belong to no one authored map.
    chains: bool,
}

/// How much of the winning `timeSamples` source a sample query needs, so the
/// walk retimes and clones only what is asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Want {
    /// The sample count alone. An offset maps times one-for-one, so nothing has
    /// to be retimed to answer it.
    Count,
    /// Whether the value can vary, answered with the sample count. A clip set
    /// that sources the attribute and whose schedule alone can vary the value
    /// answers from its manifest and schedule (C++
    /// `_ValueFromClipsMightBeTimeVarying`, which counts a clip's samples only
    /// for a set with a single clip).
    Vary,
    /// The retimed sample times.
    Times,
    /// The retimed sample map, values included.
    Map,
    /// The retimed sample map as its layer holds it, blocks included: what a
    /// flattened layer writes (C++ `_GetTimeSampleMap` with `forFlattening`
    /// keeps the blocks too).
    // TODO: C++ composes a sample that composes over weaker sources into the
    // map it flattens; this keeps the sample as its layer holds it.
    Flatten,
}

impl SampleTimesResolver {
    /// The times the composed value can change at, ascending.
    fn times(&self) -> Vec<f64> {
        self.series.times().collect()
    }

    /// How many times it can change at.
    fn count(&self) -> usize {
        self.count.unwrap_or_else(|| self.series.times().count())
    }

    /// Folds a source's series in and reports how far the walk reads on.
    fn fold(&mut self, source: Series<Supplied>) -> Step {
        self.series.fold(&source);
        match self.chains && self.series.is_open() {
            true => Step::NextSite,
            false => Step::Stop,
        }
    }
}

impl OpinionResolver for SampleTimesResolver {
    // TODO(perf): a count or a list of times reads the whole map, which a
    // crate decodes to hand over. The kinds say whether any sample composes
    // (a dictionary or a path expression may), and where none does the
    // count is theirs and the times are `sdf::AbstractData::sample_times`.
    fn reads_sample_kinds(&self) -> bool {
        self.want == Want::Vary && self.series.is_empty()
    }

    /// A winning map of several samples, at least one of them a value, may
    /// vary whatever they compose with, so their count answers
    /// [`Want::Vary`] while nothing stronger has composed (C++
    /// `UsdStage::_ValueMightBeTimeVaryingFromResolveInfo` counts them with
    /// `SdfLayer::GetNumTimeSamplesForPath`). A single sample, or a map of
    /// blocks, is judged from the map.
    fn on_sample_kinds(&mut self, kinds: &[vt::ValueKind], _site: &OpinionSite<'_>) -> Option<Step> {
        if kinds.len() < 2 || kinds.iter().all(|kind| value_resolve::is_block_kind(*kind)) {
            return None;
        }
        self.answered = true;
        self.count = Some(kinds.len());
        Some(Step::Stop)
    }

    fn on_time_samples(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        // A flattened layer keeps whatever map won, blocks included.
        if self.want == Want::Flatten {
            let mut map = samples.clone();
            site.offset.apply_to_samples(&mut map);
            self.map = Some(map);
            self.map_site = Some(site.select());
            self.answered = true;
            return Step::Stop;
        }
        // A map supplying no value is not a value source, so it contributes no
        // times — the same judgement the value read and the resolve info make of
        // it. It still answers, blocking weaker sources.
        // TODO: C++ names such a map the source and lists its times, as this
        // walk lists the times of a clip set that blocks the value. A layer
        // flattened from such a set writes its blocks as samples, and reopened
        // lists none. Reporting a blocking sample map or clip set as the
        // source, with the block recorded beside it, is the C++ model; the
        // conformance matrix in `tests/stage.rs` pins the present one.
        if !value_resolve::samples_supply_any_value(samples) {
            self.answered = true;
            return Step::Stop;
        }
        // A map that composes nothing draws on nothing weaker, so with nothing
        // composed before it its samples are the whole answer: counting them
        // needs no series, and the map is one an authored spec holds. Whether a
        // *stronger* composition would read these values is a different
        // question, and not this one.
        // A winning map holding one sample of a type that composes may vary
        // with what it composes over (C++ `_ValueMightBeTimeVarying`, which
        // asks `VtValueTypeCanComposeOver` of the sample's type).
        if self.want == Want::Vary
            && self.series.is_empty()
            && samples.len() == 1
            && samples.iter().all(|(_, value)| value.can_compose_over())
        {
            self.answered = true;
            self.may_vary = true;
            return Step::Stop;
        }
        let composes = samples.iter().any(|(_, value)| composes_over_weaker(value));
        if !composes && self.series.is_empty() {
            if matches!(self.want, Want::Count | Want::Vary) {
                self.answered = true;
                self.count = Some(samples.len());
                return Step::Stop;
            }
            if self.want == Want::Map {
                let mut map = samples.clone();
                site.offset.apply_to_samples(&mut map);
                self.map = Some(map);
                self.map_site = Some(site.select());
            }
        }
        self.answered = true;
        let root = |value| prim_resolve::rooted_at(value, site);
        let source = Series::sampled(
            samples
                .iter()
                .map(|(time, value)| (site.offset.apply(*time), Supplied::classify(value, &root))),
        );
        self.fold(source)
    }

    /// A spline answers at every time and holds no samples, so it ends the
    /// walk with no times of its own (C++ `_GetTimeSamplesInInterval` stops
    /// at one). Whether it is constant would take analyzing it, so it counts
    /// as varying.
    fn on_spline(&mut self, _spline: &ts::Spline, _site: &OpinionSite<'_>) -> Step {
        self.answered = true;
        self.may_vary = true;
        Step::Stop
    }

    /// A `default` holds at every time, so it contributes no sample times of
    /// its own — but a composing one draws on sources that do.
    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        let root = |value| prim_resolve::rooted_at(value, site);
        self.fold(Series::held(Supplied::classify(&value, &root)))
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, _site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        // A set that sources the attribute and switches clips may vary whatever
        // its clips hold. Its schedule and manifest answer, and a clip opens
        // only to generate a manifest the set does not author.
        if self.want == Want::Vary && probe.set.set.may_be_time_varying() {
            if !probe.sources()? {
                return Ok(Step::Continue);
            }
            self.answered = true;
            self.may_vary = true;
            return Ok(Step::Stop);
        }
        // TODO(perf): the count-only consumer materializes every clip's stage
        // times to read the length. `ClipSet::stage_sample_times` builds the
        // vector; a count-only form over the same per-clip times would answer
        // `num_time_samples` without it.
        let Some(supplied) = probe.stage_samples()? else {
            return Ok(Step::Continue);
        };
        self.answered = true;
        // A clip set supplies a value per stage time like any other source, read
        // from the samples its times were read from.
        Ok(self.fold(Series::sampled(supplied)))
    }
}

/// Collects where value resolution found its answer (the resolver behind
/// [`IndexCache::resolve_info`]).
struct InfoResolver<'a> {
    graph: &'a LayerGraph,
    stage: &'a LayerStackIdentifier,
    /// The stage time the query names, if any. A numeric query evaluates the
    /// samples that answer *there*; without one the map is judged as a whole.
    time: Option<f64>,
    /// The stage's interpolation policy, so a numeric query decides which
    /// samples answer exactly as the value read does.
    interp: &'a dyn Fn(&sdf::TimeSampleMap, f64) -> Option<Value>,
    resolution: Resolution,
    /// Whether the query asks what composed into the value. A proximal one does
    /// not — it answers which source would answer — so it records no link, as
    /// C++'s nullary `GetResolveInfo` builds no chain. It still reads past a
    /// composing source, to learn whether one it draws on varies with time.
    chains: bool,
    /// What the sources found so far compose to, which decides whether the walk
    /// reads on: only a value a weaker source could still change has a chain.
    composing: Composing,
}

impl InfoResolver<'_> {
    /// Records a source that answered and reports how far the walk goes on.
    ///
    /// The strongest source is the one reported. A weaker one is reached only
    /// because the value composes, so it becomes a link — where it composed in
    /// rather than merely answered — and, if it varies with time, says that the
    /// composed value varies with it.
    ///
    /// The spec is the caller's, since a value clip answers from a layer the
    /// site it was reached at does not name.
    // TODO(perf): each caller builds the spec record before this decides
    // whether to keep it, and a weaker source that does not compose, or any
    // weaker one under a proximal query, drops it; a value clip's record
    // re-derives the active clip. Passing a builder would spare that work.
    fn answer(
        &mut self,
        kind: ResolveSourceKind,
        site: &OpinionSite<'_>,
        spec: Option<SpecSiteRecord>,
        value: Option<Cow<'_, Value>>,
    ) -> Step {
        if matches!(self.resolution.source, ResolveSourceKind::None) {
            self.resolution.source = kind;
            self.resolution.node = Some(ResolveNode::capture(self.graph, site.node, self.stage));
            self.resolution.spec = spec;
            return self.compose(value, site).step();
        }
        // Only a composing value reads this far, so a source that varies with
        // time varies the composed value with it (C++ records the same of a
        // query that names no time, as
        // `_defaultCanComposeOverWeakerTimeVaryingSources`).
        self.resolution.varies |= kind.varies();
        let folded = self.compose(value, site);
        if folded.composed() && self.chains {
            let node = ResolveNode::capture(self.graph, site.node, self.stage);
            self.resolution.weaker.push(ResolvedSite { kind, node, spec });
        }
        folded.step()
    }

    /// Records that an opinion of `kind` answered by blocking the value.
    ///
    /// Only the source that answers is blocked; a stronger one this would
    /// have composed into keeps the value it has.
    fn block(&mut self, kind: ResolveSourceKind) {
        if matches!(self.resolution.source, ResolveSourceKind::None) {
            self.resolution.blocked_by = Some(kind);
            self.resolution.withheld = self.time.is_some() && !matches!(kind, ResolveSourceKind::Default);
        }
    }

    /// Folds a source's value in, so the walk knows whether anything weaker
    /// still composes into it.
    ///
    /// The value is owned only where it is kept: a source that closes the
    /// composition — which is every source of an ordinary dense value — ends
    /// the walk without being copied.
    fn compose(&mut self, value: Option<Cow<'_, Value>>, site: &OpinionSite<'_>) -> Folded {
        match value {
            Some(value) => probe_source(&mut self.composing, value, site),
            None => Folded::Blocked,
        }
    }
}

impl OpinionResolver for InfoResolver<'_> {
    fn sample_time(&self) -> Option<f64> {
        self.time
    }

    fn on_time_samples(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        self.resolution.authored = true;
        // The sample that answers is read once, and interpolated exactly as the
        // value read interpolates it, so an introspection query and the read
        // cannot disagree about whether the map answered. A proximal query
        // names no time to read a sample at, and judges the map as a whole.
        let value = self
            .time
            .map(|time| site.offset.sample_in_stage_time(samples, time, self.interp));
        let supplies = match &value {
            Some(value) => value.is_some(),
            None => value_resolve::samples_supply_any_value(samples),
        };
        // A map that supplies no value here is not a value source: the read
        // falls through to the schema tier, and reporting `TimeSamples` would
        // disagree with it. It still answers the walk, blocking weaker sources.
        if !supplies {
            self.block(ResolveSourceKind::TimeSamples);
            return Step::Stop;
        }
        let spec = Some(site.spec_record(self.graph));
        self.answer(
            ResolveSourceKind::TimeSamples,
            site,
            spec,
            value.flatten().map(Cow::Owned),
        )
    }

    fn on_spline(&mut self, spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        self.resolution.authored = true;
        // Evaluated as the value read evaluates it, so the two agree about
        // whether the spline has a value at the time asked about. A proximal
        // query names no time, and the spline answers by being there.
        let value = match self.time {
            Some(time) => {
                let Some(value) = value_resolve::spline_value_at(spline, site.offset, time) else {
                    self.block(ResolveSourceKind::Spline);
                    return Step::Stop;
                };
                Some(Cow::Owned(value))
            }
            None => None,
        };
        let spec = Some(site.spec_record(self.graph));
        self.answer(ResolveSourceKind::Spline, site, spec, value)
    }

    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        self.resolution.authored = true;
        let spec = Some(site.spec_record(self.graph));
        self.answer(ResolveSourceKind::Default, site, spec, Some(value))
    }

    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        // A blocked `default` answers, withholding the value: resolution reverts
        // to whatever follows the authored tiers. A blocked `timeSamples` field
        // withholds samples alone, so the walk carries on and this site's own
        // `default`, or a weaker opinion, may still answer. Either way the
        // opinion is on record.
        self.resolution.authored = true;
        match kind {
            Withheld::DefaultBlock => {
                self.block(ResolveSourceKind::Default);
                Step::Stop
            }
            Withheld::TimeSamplesFieldBlock => Step::Continue,
        }
    }

    /// The samples or the spline are authored even though a default-time walk
    /// resolves from `default` alone, so the opinion is recorded without
    /// becoming the source.
    fn on_unresolved_samples(&mut self, _site: &OpinionSite<'_>) {
        self.resolution.authored = true;
    }

    /// Whether any layer authored an opinion is part of what a resolve info
    /// answers, so this walk reads the samples it resolves past.
    fn wants_unresolved_samples(&self) -> bool {
        true
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        // A set that sources the property does not necessarily supply a value:
        // at a numeric time it may be inactive or blocked, and without one it
        // may carry nothing for the property anywhere. Both forms decide that
        // the way the value read does.
        let answer = match self.time {
            Some(time) => Some(probe.answer_at(time, self.interp)?),
            None => None,
        };
        let state = match &answer {
            Some(answer) => answer.value_state(),
            None => probe.answer_untimed()?,
        };
        if matches!(state, ValueState::Absent) {
            return Ok(Step::Continue);
        }
        // The set answers here. It becomes the reported source only where it
        // supplied a value: a clip that owns the property but blocks it there
        // sends the read to the schema tier, and naming the clip would disagree
        // with that — C++ reports the clip either way.
        self.resolution.authored = true;
        if matches!(state, ValueState::Blocked) {
            self.block(ResolveSourceKind::ValueClips);
            return Ok(Step::Stop);
        }
        // The site the set was reached at authors the `clips` metadata, not
        // the value: the spec to report is the one a property stack lists,
        // which is the clip layer itself. An untimed query selects no clip,
        // so it names none.
        // TODO(perf): this re-derives what the answer already knew — the
        // active entry, the clip path and the manifest — and for a
        // synthesized manifest that is not yet complete it regenerates one,
        // reopening every clip asset. A probe form returning the answer and
        // its site together would fold both passes.
        let spec = match self.time {
            Some(time) => probe.spec_record_at(time, site.offset)?,
            None => None,
        };
        let value = answer.and_then(|answer| answer.into_value()).map(Cow::Owned);
        Ok(self.answer(ResolveSourceKind::ValueClips, site, spec, value))
    }
}

/// Collects the spec sites contributing to a property, strongest first (the
/// resolver behind [`IndexCache::property_stack`]).
///
/// Unlike the value resolvers this never stops the walk and never claims a
/// site: every contributing spec is wanted, which is also why a site that
/// authors a value does not suppress a clip at the same anchor.
struct StackResolver<'a> {
    graph: &'a LayerView<'a>,
    prop_path: &'a Path,
    prim_path: &'a Path,
    /// The stage time the stack was asked for, when it named one. Value clips
    /// contribute nothing at the default time, so only a numeric query lists
    /// them.
    time: Option<f64>,
    sites: Vec<SpecSiteRecord>,
    conflicts: Diagnostics,
    defining: DefiningKind,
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

/// One spec contributing to a composed property or prim, resolved out of the
/// graph's arena handles (C++ `SdfPropertySpecHandle` / `SdfPrimSpecHandle`
/// paired with its cumulative layer offset).
///
/// The resolved counterpart of the internal `SpecSite`, which holds handles
/// only meaningful inside the owning graph. C++ splits the offset-bearing stack
/// queries from the plain ones for compatibility; a site here always carries
/// its offset, so there is one spelling to keep in step.
///
/// A site holds its layer's handle, which keeps the layer, and the registry's
/// store, alive for as long as the site is kept, and is neither `Send` nor
/// `Sync`. C++ spec handles hold their layer weakly. A query builds its
/// records and hands them out: no cache keeps one, as it would keep its layer
/// from being reclaimed. A layer a kept site holds stays open in its
/// registry: a stage that lets the layer go and later reads it again finds it
/// as the site holds it, with no fresh read of its file. A layer sink that
/// keeps a site holds the store in a cycle, as one that keeps a
/// [`LayerHandle`](sdf::LayerHandle) does. Two sites are equal when they name
/// the same layer of one registry, at the same path and offset: the same file
/// opened by two registries is two layers. The layer's identifier, for a
/// diagnostic, is [`layer.identifier()`](sdf::LayerHandle::identifier).
#[derive(Debug, Clone, PartialEq)]
pub struct SpecSiteRecord {
    /// The layer holding the spec, read through live queries or a borrow.
    pub layer: sdf::LayerHandle,
    /// The spec's path within that layer, which under a reference or variant
    /// differs from the composed stage path.
    pub path: Path,
    /// The cumulative offset from the stage's root layer to this one, composing
    /// the arc's offset with the layer's own sublayer offset.
    pub offset: LayerOffset,
}

impl SpecSiteRecord {
    /// The record for the spec at `path` in the layer `layer` names, with the
    /// handle `graph` holds for it.
    pub(crate) fn in_graph(graph: &LayerGraph, layer: LayerId, path: Path, offset: LayerOffset) -> Self {
        Self {
            layer: graph.handle(layer).clone(),
            path,
            offset,
        }
    }
}

/// Where a value opinion authored at one site of a property would stand among
/// the sites that compose it.
#[derive(Debug, Clone, PartialEq)]
pub enum Standing {
    /// No stronger site holds a value opinion, so one authored at the site
    /// would answer a read.
    Strongest,
    /// A stronger site holds a value opinion: this is the strongest of them.
    Shadowed(SpecSiteRecord),
    /// The site is not one the property composes from, so nothing authored
    /// there would be read.
    Absent,
}

/// Finds the strongest value opinion above one site of a property (the
/// resolver behind [`IndexCache::opinion_standing`]).
///
/// The site asked about may hold no spec yet, so the walk visits every
/// layer, and it stops there: what is weaker cannot shadow it.
struct StandingResolver<'a> {
    graph: &'a LayerGraph,
    /// The layer of the site asked about.
    layer: LayerId,
    /// The property's path in that layer.
    spec_path: &'a Path,
    /// The strongest value opinion met so far.
    stronger: Option<SpecSiteRecord>,
    /// Whether the walk came to the site asked about.
    reached: bool,
    /// Where the site asked about sat when the index erased a culled node at
    /// it: the strongest such node's rank, and the rank of each live node by
    /// [`NodeId`]. The walk reaches it at the first node no stronger than it,
    /// unless a live node at the site comes first.
    culled: Option<(usize, Vec<usize>)>,
    /// The `(layer, path)` sites stronger than the site asked about when an
    /// ancestor's index erased the node it sat at, so this index never held
    /// one: the walk reaches it at the first site outside the set.
    stronger_sites: Option<HashSet<(LayerId, Path)>>,
}

impl StandingResolver<'_> {
    /// Records `site` as holding a value opinion, where it is the first to.
    fn found(&mut self, site: &OpinionSite<'_>) {
        if self.stronger.is_none() {
            self.stronger = Some(site.spec_record(self.graph));
        }
    }
}

impl OpinionResolver for StandingResolver<'_> {
    fn on_site(&mut self, site: &OpinionSite<'_>) -> Step {
        self.reached = (site.layer == self.layer && site.query_path == *self.spec_path)
            || self
                .culled
                .as_ref()
                .is_some_and(|(rank, ranks)| ranks[site.node.id().idx()] >= *rank)
            || self
                .stronger_sites
                .as_ref()
                .is_some_and(|sites| !sites.contains(&(site.layer, site.query_path.clone())));
        match self.reached {
            true => Step::Stop,
            false => Step::Continue,
        }
    }

    fn on_default(&mut self, _value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::NextSite
    }

    fn on_time_samples(&mut self, _samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::Continue
    }

    fn on_spline(&mut self, _spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::Continue
    }

    /// A block is a value opinion like any other. A blocked `timeSamples`
    /// field is met only by a walk at a numeric time, where the value asked
    /// about is a sample and the block withholds it. The walk goes on to
    /// find the site asked about.
    fn on_withheld(&mut self, _kind: Withheld, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::Continue
    }

    /// A clip set that sources the property is recorded at the site that
    /// introduced it. The walk consults clips at a numeric time alone, where
    /// such a set answers with a value or a block.
    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        if self.stronger.is_none() && probe.sources()? {
            self.found(site);
        }
        Ok(Step::Continue)
    }

    fn visits_every_layer(&self) -> bool {
        true
    }
}

impl OpinionResolver for StackResolver<'_> {
    fn on_site(&mut self, site: &OpinionSite<'_>) -> Step {
        let Some(spec_type) = self.graph.layer(site.layer).data().spec_type(&site.query_path) else {
            return Step::Continue;
        };
        let layer = self.graph.identifier(site.layer);
        match self.defining.admit(
            spec_type,
            layer,
            &site.query_path,
            || self.prop_path.clone(),
            self.prim_path,
        ) {
            None => self.sites.push(site.spec_record(self.graph)),
            Some(conflict) => self.conflicts.report(conflict),
        }
        Step::Continue
    }

    /// Every contributing spec is wanted, so a withheld value neither answers
    /// nor truncates the stack.
    fn on_withheld(&mut self, _kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    /// A site that authors a spec may also introduce a clip set, and the stack
    /// wants both.
    fn claims_sites(&self) -> bool {
        false
    }

    /// A clip set that sources the property at the queried time contributes the
    /// clip layer it sources it from, on top of whatever spec this site authors,
    /// unless that layer is a manifest the stage synthesized.
    /// The offset is the site's own, since a set is only reached at the layer
    /// that introduced it (C++ reports `sourceLayer`'s offset for the same
    /// reason).
    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        let Some(time) = self.time else {
            return Ok(Step::Continue);
        };
        if let Some(record) = probe.spec_record_at(time, site.offset)? {
            self.sites.push(record);
        }
        Ok(Step::Continue)
    }
}

#[cfg(test)]
impl IndexCache {
    /// Every cached prim's stamp, for a test asserting how far an edit restaled.
    pub(super) fn prim_revisions(&self) -> Vec<(Path, PrimRevision)> {
        self.store.revisions()
    }
}

impl IndexCache {
    /// Creates a new composition cache. The layer data lives in a separate
    /// [`LayerGraph`] owned by the [`Stage`](crate::usd::Stage) and passed to each
    /// query. `collection_diagnostics` are the one-shot errors from layer collection
    /// the graph cannot regenerate (e.g. `UnresolvedSublayer`); per-prim build
    /// errors join them as indices are composed. The regenerable layer-graph
    /// diagnostics (sublayer cycles, invalid relocates) live on the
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
            taken: sdf::PathSet::default(),
            waited: None,
            active: None,
            private: None,
            private_roots: sdf::PathSet::default(),
            live_roots: sdf::PathSet::default(),
            minted: Vec::new(),
        }
    }

    /// Hands the [`Demand`]s the builds run so far raised (for target layers not
    /// yet loaded) to `buf`, taking `buf`'s storage in exchange. The stage's
    /// query loop passes a buffer it reuses across passes, so the two queues
    /// ping-pong without reallocating: it opens the returned layers and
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
        self.clip_cache.forget_layers(dead);
        let departed: HashSet<&str> = identifiers.iter().map(String::as_str).collect();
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

    /// How many prims invalidations have moved into the work set so far, to
    /// tell whether a query added any.
    pub(crate) fn evictions(&self) -> u64 {
        self.store.evictions()
    }

    /// Clears the ownership-loss flag after a sweep consumed it.
    pub(crate) fn reset_ownership_lost(&mut self) {
        self.store.reset_ownership_lost();
    }

    /// The [`PrimRevision`] stamped on the cached prim at `path`, or `None` when
    /// no index is cached there — which no cached answer validates against.
    pub(crate) fn prim_revision(&self, path: &Path) -> Option<PrimRevision> {
        self.store.revision_at(path)
    }

    /// The [`PrimRevision`] the prim index cached at `path` was built at:
    /// unlike [`prim_revision`](Self::prim_revision), a restale of its
    /// answers keeps it.
    pub(crate) fn built_revision(&self, path: &Path) -> Option<PrimRevision> {
        self.store.built_at(path)
    }

    /// Retires the cached answers of the prims a change round named: each is
    /// stamped with a fresh [`PrimRevision`], and the resolved-target memos the
    /// round restaled, and the child names of a prim whose `primChildren` it
    /// changed, are dropped with it.
    ///
    /// The graph is untouched — these prims still compose the way they did, they
    /// merely resolve different values — so nothing is evicted. A named path
    /// with no cached entry costs a lookup and nothing else.
    pub(super) fn restale_values(&mut self, graph: &LayerView<'_>, items: Vec<(Path, ScopedInvalidation)>) {
        // The property-derived diagnostics of every prim whose composed property
        // set the round may have moved. Gathered first so the recomputation below
        // runs against fully restaled entries.
        let mut refresh: Vec<Path> = Vec::new();
        // A restale keeps the index, but a clip set's asset paths can
        // resolve elsewhere now.
        let clip_roots: Vec<Path> = items
            .iter()
            .filter(|(_, item)| item.clips)
            .map(|(path, _)| path.clone())
            .collect();
        self.clip_cache.mark_stale(&clip_roots);
        for (path, item) in items {
            match item.scope {
                ValueScope::Prim => {
                    self.store.restale(&path, &item.target_keys, item.children);
                    if item.properties {
                        refresh.push(path);
                    }
                }
                ValueScope::Subtree => {
                    self.store.restale_subtree(&path, &item.target_keys, item.children);
                    if item.properties {
                        refresh.extend(self.store.subtree_paths(&path));
                    }
                }
            }
        }
        for path in refresh {
            self.refresh_property_type_conflicts(graph, &path);
        }
    }

    /// Recomputes `path`'s inconsistent-property-type conflicts after an edit
    /// that may have changed which property specs it composes, replacing what
    /// the previous composition recorded.
    ///
    /// A prim the round left uncached needs nothing: its next build reports from
    /// scratch.
    fn refresh_property_type_conflicts(&mut self, graph: &LayerView<'_>, path: &Path) {
        let Some(index) = self.store.index_at(path) else {
            return;
        };
        let conflicts = property_type_conflicts(graph.shared(), index, path);
        self.store.replace_property_errors(path, conflicts);
    }

    /// Invalidates what a change to the clip or manifest layers `identifiers`
    /// reaches: the synthesized manifests generated from their content, and
    /// the composed values of every prim under an anchor whose clip sets read
    /// one. Returns those anchor prims, each once.
    ///
    /// A layer that feeds no clip set invalidates nothing here, so an ordinary
    /// layer edit — or an unrelated layer joining the graph — costs one lookup
    /// and clears no diagnostic. The clip diagnostics are retired when one
    /// does match, since a clip that could not be read may now be readable.
    ///
    /// The anchors are returned for a caller to report: each stands for its
    /// whole subtree, the same reach the restale took, since a clip set sources
    /// values anywhere below its anchor.
    pub(crate) fn invalidate_clip_sources<'a>(&mut self, identifiers: impl IntoIterator<Item = &'a str>) -> Vec<Path> {
        let mut anchors: Vec<Path> = identifiers
            .into_iter()
            .flat_map(|identifier| self.clip_cache.invalidate_layer(identifier))
            .collect();
        if anchors.is_empty() {
            return anchors;
        }
        // Clip sets on one prim name one anchor, and the restale walks its
        // subtree, so a repeat would walk it twice.
        anchors.sort();
        anchors.dedup();
        for anchor in &anchors {
            self.store.restale_subtree(anchor, &BTreeSet::new(), false);
        }
        self.retire_query_errors();
        anchors
    }

    /// Whether any clip set has recorded the layers it reads, so asking about a
    /// layer could answer anything. A stage with no value clips never does.
    pub(crate) fn has_clip_sources(&self) -> bool {
        self.clip_cache.has_clip_sources()
    }

    /// Discards the transient query diagnostics
    /// ([`query_diagnostics`](Self::query_diagnostics)).
    ///
    /// They are re-derived on the next query and must not outlive the mutation
    /// that fixed what they report — an edit that drops no index still reaches
    /// here, which is the only retirement point a value-time asset expression's
    /// failure has: nothing records it as a dependency, so no invalidation is
    /// keyed to it. Its own seam, because a mutation that invalidates nothing
    /// cached can still repair a diagnostic.
    pub(super) fn retire_query_errors(&mut self) {
        self.query_diagnostics.clear();
    }

    /// The current population epoch. A caller that completed a walk over the
    /// populated namespace stamps this and re-runs when it no longer matches
    /// (`Stage::discover_prototypes`).
    pub(crate) fn population_epoch(&self) -> u64 {
        self.population_epoch
    }

    /// The current type-opinion epoch, which advances once per change batch that
    /// authored `typeName`, `apiSchemas`, or the root's `fallbackPrimTypes` in
    /// the stage's root or session layer.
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

    /// Records that the composed population may now differ — a prim may have
    /// appeared or vanished, changed activeness, or moved in namespace — by
    /// advancing [`population_epoch`](Self::population_epoch) and retiring the
    /// memos derived from it.
    ///
    /// Its own seam, separate from [`Self::retire_query_errors`], because the two
    /// cover different equivalence classes: an edit that changes only a value
    /// leaves every prim, its ancestry, and its activeness exactly where they
    /// were, so the redirection and eligibility memos — and a completed
    /// population walk — all stay good.
    ///
    /// Called by each operation that can change population, before it drops
    /// anything: `Changes::apply` for a pass that touches any tier but the
    /// property one, [`Self::invalidate_layers`], [`Self::invalidate_muting`],
    /// `set_load_rules`, and [`Self::drop_load_failed_indices`], where a
    /// repaired target can reveal scene the failed one hid. Deliberately not
    /// hung off the invalidation's victim set, which can be empty for an edit
    /// that still changes what would compose — nothing cached reads the edited
    /// layer yet, while a memo recording a prim's absence very much does.
    pub(super) fn invalidate_population(&mut self) {
        self.population_epoch += 1;
        self.clear_population_memos();
    }

    /// Retires the memos that record where a prim composes and whether the
    /// population admits it. Separate from the epoch because dropping a
    /// prototype invalidates exactly these — every redirection into the
    /// namespace it owned — without saying anything about the stage's
    /// population having moved.
    pub(super) fn clear_population_memos(&mut self) {
        self.records.clear();
        self.registered.clear();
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

    #[cfg(test)]
    fn take_composition_errors(&mut self) -> Vec<CompositionDiagnostic> {
        let held = self.composition_errors().into_vec();
        self.collection_diagnostics.clear();
        self.query_diagnostics.clear();
        self.store.clear_errors();
        held
    }

    /// Runs the shared value-resolution walk for the property at `prim +
    /// suffix` under `mode`, handing `resolver` every opinion it reaches in
    /// strength order until the resolver stops.
    ///
    /// The single transcription of value-resolution strength order: the
    /// per-time read, the cached source, the sample times, the sample summary
    /// and the property stack are all resolvers over this one walk, so they
    /// cannot disagree about which source answers.
    fn resolve_property<R: OpinionResolver>(
        &mut self,
        graph: &LayerView<'_>,
        prim: &Path,
        suffix: &str,
        mode: ResolveMode,
        resolver: &mut R,
    ) -> Result<(), QueryError> {
        // Clips are consulted only where they can exist: without the presence
        // flag the walk visits the spec stack alone, and never composes an
        // ancestor's `clips` metadata.
        let consults_clips = self.consults_clips(mode, prim);
        if consults_clips {
            // The clip tier composes each anchor prim's clip sets out of that
            // prim's index while the site walk holds the store, so the indices
            // are made ready first. Composing the sets stays inside the walk,
            // which also decides how far up the chain it needs to look.
            for anchor in prim.ancestors_below_root() {
                self.ensure_index(graph, &anchor)?;
                if !self.may_have_clips(&anchor) {
                    break;
                }
            }
        }
        let Self {
            store,
            clip_cache,
            query_diagnostics,
            ..
        } = self;
        let mut clips = ClipTier::new(store, clip_cache, query_diagnostics);
        let scope = match consults_clips || resolver.visits_every_layer() {
            true => SiteScope::EveryLayer,
            false => SiteScope::SpecStack,
        };
        let index = store.cached(prim);
        // Whether a `timeSamples` field block has withheld samples from every
        // weaker site (a `ValueBlock` blocks weaker opinions for any field).
        let mut animation_blocked = false;

        // The query path depends only on the node, and `live_sites` yields a
        // node's layers together, so each node's is built once.
        let mut node_query: Option<(NodeId, Path)> = None;
        for (node, layer, offset) in index.live_sites(graph, scope) {
            let query_path = match &node_query {
                Some((id, path)) if *id == node.id() => path.clone(),
                _ => {
                    let path = PrimIndex::query_path(node, Some(suffix)).into_owned();
                    node_query = Some((node.id(), path.clone()));
                    path
                }
            };
            let site = OpinionSite {
                node,
                layer,
                offset,
                query_path,
            };

            if resolver.on_site(&site).stop() {
                return Ok(());
            }
            // Whether this site authored a value opinion. A site supplies one
            // value, so a resolver that claims what it finds does not also read
            // a clip set introduced here (C++'s `foundOpinion`).
            let mut found_opinion = false;
            let data = graph.layer(layer).data();
            // The wider walk reaches layers that author no spec for this prim,
            // so that a clip introduced there is still consulted; one lookup
            // rules the field probes out at those.
            if node.has_specs() && data.has_spec(node.path()) {
                // At the default time the field is read only for a resolver
                // that reports what it walked past; the value read skips it.
                let probes_samples = mode.visits_time_samples() || resolver.wants_unresolved_samples();
                // A resolver the samples' kinds may answer is offered those
                // first, and reads no value where they do.
                let mut answered = false;
                if !animation_blocked && probes_samples && mode.visits_time_samples() && resolver.reads_sample_kinds() {
                    let kinds = data.sample_kinds(&site.query_path)?;
                    if !kinds.is_empty()
                        && let Some(step) = resolver.on_sample_kinds(&kinds, &site)
                    {
                        answered = true;
                        found_opinion = true;
                        match step {
                            Step::Stop => return Ok(()),
                            Step::NextSite => continue,
                            Step::Continue => {}
                        }
                    }
                }
                // A read at one time asks the layer for the samples it
                // interpolates from, at the time mapped into the layer's (C++
                // `UsdStage_ResolveInfoAccess::_GetInterpolatingTimeSamples`).
                // Any other read takes the whole map.
                // TODO(perf): that includes a resolver that only records the
                // site (the property stack, the standing opinion), for which a
                // crate decodes every sample. The samples' kinds would tell
                // such a resolver a map is there.
                let samples = match resolver.sample_time() {
                    _ if answered => None,
                    Some(time) if !animation_blocked && probes_samples => {
                        data.bracketing_samples(&site.query_path, site.offset.inverse().apply(time))?
                    }
                    _ if !animation_blocked && probes_samples => {
                        data.try_field(&site.query_path, FieldKey::TimeSamples.as_str())?
                    }
                    _ => None,
                };
                if let Some(value) = samples {
                    // What the field holds decides whether there is an opinion
                    // here at all; the mode then decides what to do with it.
                    let field = SampleField::classify(&value);
                    found_opinion = matches!(field, SampleField::Map(_));
                    // A block withholds samples from every weaker site whatever
                    // the query asked for, so the flag only ever latches on.
                    animation_blocked |= matches!(field, SampleField::Blocked);
                    let step = match (field, mode.visits_time_samples()) {
                        (SampleField::Unusable, _) => Step::Continue,
                        // A default-time walk resolves from `default` alone, so
                        // the opinion is only reported as the authored one it is;
                        // this site's `default` is still probed below.
                        (_, false) => {
                            resolver.on_unresolved_samples(&site);
                            Step::Continue
                        }
                        (SampleField::Map(samples), true) => resolver.on_time_samples(samples, &site),
                        (SampleField::Blocked, true) => resolver.on_withheld(Withheld::TimeSamplesFieldBlock, &site),
                    };
                    match step {
                        Step::Stop => return Ok(()),
                        // This site has answered; a weaker source, if the
                        // answer still takes one, comes from the next site.
                        Step::NextSite => continue,
                        Step::Continue => {}
                    }
                }
                // A site answers over time from its samples or else from its
                // spline, so the spline is read only where no sample map was
                // found (C++ `_ResolveInfoResolver::ProcessLayerAtTime`).
                // TODO(perf): a timed read of an attribute with no samples
                // pays this lookup at every site. One probe of the spec's
                // field names would answer for the samples, the spline and
                // the default together.
                // TODO(perf): a crate layer decodes the spline on each read
                // of it. A cached query holds the spline it resolved, and a
                // direct read could hold one decoded on the crate data.
                // A blocked `timeSamples` field withholds a spline as it
                // withholds samples: both are the attribute's animation.
                let probes_spline = probes_samples && !found_opinion && !animation_blocked;
                let field = FieldKey::Spline.as_str();
                if probes_spline && !mode.visits_time_samples() {
                    // A default-time walk resolves from `default` alone, so a
                    // spline is only reported as the authored opinion it is.
                    if data.has_field(&site.query_path, field) {
                        resolver.on_unresolved_samples(&site);
                    }
                } else if probes_spline
                    && let Some(value) = data.try_field(&site.query_path, field)?
                    && let Value::Spline(spline) = &*value
                {
                    found_opinion = true;
                    match resolver.on_spline(spline, &site) {
                        Step::Stop => return Ok(()),
                        Step::NextSite => continue,
                        Step::Continue => {}
                    }
                }
                if let Some(value) = data.try_field(&site.query_path, FieldKey::Default.as_str())? {
                    found_opinion = true;
                    let step = match value_resolve::is_block(&value) {
                        true => resolver.on_withheld(Withheld::DefaultBlock, &site),
                        false => resolver.on_default(value, &site),
                    };
                    match step {
                        Step::Stop => return Ok(()),
                        Step::NextSite => continue,
                        Step::Continue => {}
                    }
                }
            }
            if consults_clips
                && !(found_opinion && resolver.claims_sites())
                && clips.visit(graph, prim, suffix, &site, resolver)?.stop()
            {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Resolves where an attribute's value comes from, without producing the
    /// value (C++ `UsdStage::_GetResolveInfo`). `mode` selects the walk:
    /// [`Proximal`](ResolveMode::Proximal) reports the source that would answer
    /// without naming a time, while a timed mode reports the one that answers
    /// there. `declared` is whether a schema declares the attribute
    /// ([`Self::ensure_attr_index`]).
    pub(crate) fn resolve_info(
        &mut self,
        graph: &LayerView<'_>,
        stage: &LayerStackIdentifier,
        attr_path: &Path,
        mode: ResolveMode,
        interp: &dyn Fn(&sdf::TimeSampleMap, f64) -> Option<Value>,
        declared: bool,
    ) -> Result<Gated<Resolution>, QueryError> {
        // Nothing authored, nothing blocked: what a prim the stage does not
        // hold resolves to, so the gated path needs no special case.
        let (prim, suffix) = match self
            .ensure_attr_index(graph, attr_path, mode, declared)?
            .read(Resolution::default)
        {
            Ok(found) => found,
            Err(answer) => return Ok(answer),
        };
        let mut resolver = InfoResolver {
            graph,
            stage,
            time: match mode {
                ResolveMode::Numeric(time) => Some(time),
                ResolveMode::Proximal | ResolveMode::Default => None,
            },
            interp,
            resolution: Resolution::default(),
            chains: !matches!(mode, ResolveMode::Proximal),
            composing: Composing::new(),
        };
        // TODO(perf): a value read and a resolve info over one attribute run
        // the walk twice and compose the same value twice. A composed-value-
        // with-provenance cache would fold the two.
        self.resolve_property(graph, &prim, &suffix, mode, &mut resolver)?;
        let InfoResolver {
            mut resolution,
            composing,
            chains: resolver_chains,
            ..
        } = resolver;
        // What the layer opinions could not finish is the schema tier's to
        // answer, and `usd` reports that tier as the chain's last link — which
        // a query that asks for no chain does not want either.
        resolution.open = resolver_chains && composing.is_open();
        Ok(Gated::Answer(resolution))
    }

    /// Resolves an attribute's value at `time`, honoring value clips
    /// (spec 12.3.4), or at the default time when `time` is `None` — which
    /// answers from `default` opinions alone, since neither samples nor clips
    /// supply one. Runs [`Self::resolve_property`], so the source it answers
    /// from is the one every other value query reports.
    ///
    /// `interp` applies the stage's interpolation policy to a sample map at a
    /// given time; it is supplied by the caller so this layer stays free of any
    /// interpolation policy.
    ///
    /// A value that composes comes back with its composition still open: the
    /// layer stack is the weakest tier `pcp` has, and `usd` closes what it
    /// composed over the schema fallback
    /// ([`prim_resolve::close_composition`]). A time-varying source that
    /// answers without a value is [`TimedValue::NoValue`], which the fallback
    /// does not answer.
    ///
    /// `read` says which kinds a typed read accepts and what it makes of an
    /// `asset` path in the value ([`ValueRead`]). The chosen value is
    /// finalized at its own site, and whether the type accepts its kind is the
    /// decoder's to check.
    ///
    /// `declared` is whether a schema declares the attribute. A walk that
    /// consults value clips for an attribute no layer authors answers
    /// [`Gated::NeedsDeclaration`] where it is unset
    /// ([`Self::ensure_attr_index`]).
    pub(crate) fn value_at(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        time: Option<f64>,
        interp: &dyn Fn(&sdf::TimeSampleMap, f64) -> Option<Value>,
        read: ValueRead,
        declared: bool,
    ) -> Result<Gated<TimedValue>, QueryError> {
        let (owner, suffix) = attr_path.split_prim();
        let prim = self.effective_prim(graph, &owner)?;
        self.ensure_index(graph, &prim)?;
        // The spec-stack walk finds no opinion for an attribute no layer
        // authors, which resolves to the fallback. A value clip answers at
        // sites beyond the spec stack, and only for an attribute the stage
        // holds ([`Self::ensure_attr_index`]).
        let mode = ResolveMode::at(time);
        if self.consults_clips(mode, &prim) && !declared {
            let redirected = match prim == owner {
                true => Cow::Borrowed(attr_path),
                false => Cow::Owned(Path::from_string_unchecked([prim.as_str(), suffix].concat())),
            };
            if !self.has_spec_at(graph, &redirected)? {
                return Ok(Gated::NeedsDeclaration {
                    undeclared: TimedValue::Fallback,
                });
            }
        }
        let mut resolver = ValueAtResolver {
            graph,
            time,
            interp,
            composing: Composing::new(),
            errors: Diagnostics::default(),
            withheld: false,
            read,
        };
        self.resolve_property(graph, &prim, suffix, mode, &mut resolver)?;
        let ValueAtResolver {
            composing,
            errors,
            withheld,
            ..
        } = resolver;
        self.query_diagnostics.extend(errors);
        Ok(Gated::Answer(match composing.into_open() {
            Some(value) => TimedValue::Value(value),
            None if withheld => TimedValue::NoValue,
            None => TimedValue::Fallback,
        }))
    }

    /// Resolves the cacheable value source for an attribute (the source half of
    /// [`Self::value_at`]), so a [`Stage::attribute_query`] can replay it across
    /// time codes. A source no one layer's samples or spline stand in for —
    /// value clips, or a value that composes — resolves as
    /// [`AttributeValueSource::PerTime`], and the query falls back to
    /// `value_at` per call. `declared` is whether a schema declares the
    /// attribute ([`Self::ensure_attr_index`]).
    ///
    /// [`Stage::attribute_query`]: crate::usd::Stage::attribute_query
    pub(crate) fn resolve_value_source(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<StampedValueSource>, QueryError> {
        let index = self.ensure_attr_index(graph, attr_path, ResolveMode::Proximal, declared)?;
        let (prim, suffix) = match index.read(|| self.stamp_source(AttributeValueSource::Static(None), attr_path, None))
        {
            Ok(found) => found,
            Err(answer) => return Ok(answer),
        };
        let mut resolver = SourceResolver {
            graph,
            source: None,
            defaulted: false,
            composing: Composing::new(),
        };
        self.resolve_property(graph, &prim, &suffix, ResolveMode::Proximal, &mut resolver)?;
        let source = match resolver.source {
            Some(source) => source,
            // A winning `default` composes across the nodes; with none nothing
            // was authored, which is the same static `None`.
            None => match resolver.defaulted {
                true => AttributeValueSource::Static(self.default_at(graph, &prim, &suffix)?),
                false => AttributeValueSource::Static(None),
            },
        };
        Ok(Gated::Answer(self.stamp_source(source, attr_path, Some(prim))))
    }

    /// Pairs a freshly resolved `source` with the stamp a cached view replays it
    /// under, read in the same borrow that produced it so no edit can slip
    /// between the answer and its validity token.
    ///
    /// `prim` is the composed prim the walk resolved from, or `None` when it
    /// never reached one (the attribute has no spec anywhere) — that answer
    /// still depends on the queried prim's composition, so it is stamped against
    /// the queried path's own entry, and stays unmemoizable while none is
    /// cached.
    fn stamp_source(&self, source: AttributeValueSource, attr_path: &Path, prim: Option<Path>) -> StampedValueSource {
        let queried = attr_path.prim_path();
        let prim = prim.unwrap_or_else(|| queried.clone());
        // The redirect that took an instance proxy to its prototype is memoized
        // per population epoch (`records`), so a stamp anchored at a
        // path the query did not name must re-check that epoch too.
        let redirect_epoch = (prim != queried).then(|| self.population_epoch());
        StampedValueSource {
            revision: self.prim_revision(&prim),
            prim,
            redirect_epoch,
            source,
        }
    }

    /// The `default` a walk answered with, read back for a caller that
    /// recorded that it answered rather than the value.
    ///
    /// Composed across the nodes from the strongest opinion, each resolving
    /// its own `asset` paths.
    fn default_at(&mut self, graph: &LayerView<'_>, prim: &Path, suffix: &str) -> Result<Option<Value>, QueryError> {
        let mut errors = Diagnostics::default();
        let value = self.cached(prim).resolve_strongest(
            FieldKey::Default.as_str(),
            graph,
            Some(suffix),
            AssetMode::Resolve,
            &mut errors,
        )?;
        self.query_diagnostics.extend(errors);
        Ok(value.and_then(block_to_none))
    }

    /// Resolves an attribute's composed sample times, retimed to stage time and
    /// including value-clip contributions (spec 12.3.4). `None` when no source
    /// has samples or the prim is masked out.
    ///
    /// Reports the times of whichever source [`Self::value_at`] resolves the
    /// value from, because both run [`Self::resolve_property`]. A winning
    /// `default` is a constant, so it contributes none — unless it composes,
    /// where the times are those of the source it draws on, which is where the
    /// composed value changes.
    pub(crate) fn time_sample_times(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<Option<Vec<f64>>>, QueryError> {
        let resolved = self.sample_times(graph, attr_path, Want::Times, declared)?;
        Ok(resolved.map(|resolved| resolved.answered.then(|| resolved.times())))
    }

    /// Resolves an attribute's composed `timeSamples` map, retimed to stage
    /// time. `None` when the source that answers is not a `timeSamples`
    /// opinion.
    ///
    /// Reports the map of whichever source [`Self::value_at`] resolves the value
    /// from, because both run [`Self::resolve_property`]: a stronger `default`
    /// hides a weaker layer's samples here exactly as it does in the read.
    ///
    /// Two source shapes own no map and report `None`: a value-clip set, which
    /// answers with a schedule, and a composing `default`, whose value is
    /// assembled from sources rather than held anywhere. Both reach
    /// [`Self::time_sample_times`] for their times and
    /// [`Self::value_at`] for a value per time code.
    ///
    /// `assets` says what becomes of an `asset` path in a sample: left as the
    /// map holds it for [`AssetMode::Resolve`], or anchored, or evaluated,
    /// against the site whose map won (C++ `_GetTimeSampleMap` for
    /// flattening). With `flatten`, a winning map that supplies no value or
    /// that composes answers too, as its layer holds it: a flattened layer
    /// carries the blocks a read found there (C++ `forFlattening`).
    pub(crate) fn time_samples(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        assets: AssetMode,
        flatten: bool,
    ) -> Result<Option<sdf::TimeSampleMap>, QueryError> {
        let want = if flatten { Want::Flatten } else { Want::Map };
        // A clip answers with no map, so a declared attribute only a clip
        // answers for has none either.
        let Gated::Answer(SampleTimesResolver { map, map_site, .. }) =
            self.sample_times(graph, attr_path, want, false)?
        else {
            return Ok(None);
        };
        Ok(match (map, map_site) {
            (Some(map), Some(site)) if assets != AssetMode::Resolve => self
                .resolve_asset_at(graph, Some(Value::TimeSamples(map)), &site, assets)
                .and_then(Value::try_as_time_samples),
            (map, _) => map,
        })
    }

    /// Resolves the number of composed sample times for an attribute, including
    /// value-clip contributions, without retiming the times themselves. Zero
    /// when no source has samples or the prim is masked out.
    pub(crate) fn num_time_samples(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<usize>, QueryError> {
        Ok(self
            .sample_times(graph, attr_path, Want::Count, declared)?
            .map(|resolved| resolved.count()))
    }

    /// Whether an attribute's value may vary over time, the introspection behind
    /// [`Attribute::might_be_time_varying`]. True when the winning value
    /// source has more than one composed sample, when it is a single
    /// `timeSamples` sample of a type that composes over weaker values, or
    /// when it is a value-clip set whose schedule alone can vary the value
    /// ([`ClipSet::may_be_time_varying`]). Such a set answers from its
    /// schedule and manifest, and opens its clips only to generate a manifest
    /// it does not author.
    ///
    /// [`Attribute::might_be_time_varying`]: crate::usd::Attribute::might_be_time_varying
    pub(crate) fn value_might_be_time_varying(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<bool>, QueryError> {
        let resolved = self.sample_times(graph, attr_path, Want::Vary, declared)?;
        Ok(resolved.map(|resolved| resolved.may_vary || resolved.count() > 1))
    }

    /// The composed sample times of whichever source [`Self::value_at`] would
    /// resolve from, plus whether that source is a clip set whose schedule alone
    /// can vary the value. `declared` is whether a schema declares the
    /// attribute ([`Self::ensure_attr_index`]).
    fn sample_times(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        want: Want,
        declared: bool,
    ) -> Result<Gated<SampleTimesResolver>, QueryError> {
        let resolver = || SampleTimesResolver {
            series: Series::default(),
            answered: false,
            map: None,
            map_site: None,
            may_vary: false,
            count: None,
            want,
            chains: !matches!(want, Want::Map | Want::Flatten),
        };
        let index = self.ensure_attr_index(graph, attr_path, ResolveMode::Proximal, declared)?;
        let (prim, suffix) = match index.read(resolver) {
            Ok(found) => found,
            Err(answer) => return Ok(answer),
        };
        let mut resolver = resolver();
        self.resolve_property(graph, &prim, &suffix, ResolveMode::Proximal, &mut resolver)?;
        Ok(Gated::Answer(resolver))
    }

    /// Ensures `anchor`'s index is composed and resolves its value-clip sets —
    /// the shared preamble for the clip orchestration walks. Returns an owned
    /// list so the cached-index borrow is released before the per-anchor
    /// [`ClipCache`] query takes `&mut self.clip_cache`.
    ///
    /// TODO(perf): the sets are recomposed per query rather than memoized, so a
    /// `${VAR}` in a set's asset paths is re-parsed and re-evaluated on every
    /// clip read. A per-(prim, revision) cache of the returned `Vec` at this seam
    /// would bound both.
    fn clip_sets_for(&mut self, graph: &LayerView<'_>, anchor: &Path) -> Result<Vec<ResolvedClipSet>, QueryError> {
        self.ensure_index(graph, anchor)?;
        let mut errors = Diagnostics::default();
        let sets = self.cached(anchor).resolve_clip_sets(graph, &mut errors)?;
        self.query_diagnostics.extend(errors);
        Ok(sets)
    }

    /// Generates a manifest layer for the clip set named `clip_set` composed on
    /// `prim` (C++ `UsdClipsAPI::GenerateClipManifest`), declaring every
    /// attribute the set's clips carry time samples for. `write_blocks` authors
    /// a value block at each clip's activation time for the attributes that clip
    /// has no samples for.
    ///
    /// `None` for the pseudo-root, when no set of that name resolves on
    /// `prim`, and while a clip it names is still to open, which the stage's
    /// query loop opens before asking again. The manifest is a fresh
    /// anonymous layer: it is not installed on the set, so authoring
    /// `manifestAssetPath` after exporting it is the caller's to do.
    ///
    /// Errors when a clip the schedule names cannot be read. An authored
    /// manifest that silently omits a clip's attributes would stop value
    /// resolution sourcing them at all, so the incomplete result is refused
    /// rather than returned — unlike synthesis during value resolution, which
    /// degrades to the clips it can read.
    pub(crate) fn generate_clip_manifest(
        &mut self,
        graph: &LayerView<'_>,
        prim: &Path,
        clip_set: &str,
        write_blocks: bool,
    ) -> Result<Option<sdf::Layer>, QueryError> {
        if prim.is_abs_root() {
            return Ok(None);
        }
        // An instance proxy's clips are composed on the shared prototype, so
        // read them from there — the same redirect every other query entry
        // point applies.
        let prim = &self.effective_path(graph, prim)?;
        let sets = self.clip_sets_for(graph, prim)?;
        let Some(resolved) = sets.into_iter().find(|resolved| resolved.set.name == clip_set) else {
            return Ok(None);
        };
        // With a clip still to open there is no manifest yet: the stage's
        // query loop opens it and asks again.
        let Some((manifest, unread)) = self.clip_cache.generate_manifest(
            graph,
            &resolved,
            prim,
            clip_manifest::CLIP_MANIFEST_TAG,
            write_blocks,
        )?
        else {
            return Ok(None);
        };
        if let Some(error) = unread.iter().next() {
            return Err(IncompleteClipManifest::new(clip_set, prim.clone(), error.clone()).into());
        }
        Ok(Some(manifest))
    }

    /// Redirects `attr_path` through [`Self::effective_path`] and ensures the
    /// owning prim's index is composed, returning the owned prim path and
    /// property suffix for a subsequent [`Self::cached`] lookup.
    /// [`AttrIndex::Absent`] when value resolution has nothing to answer
    /// for: no spec exists at the path (absent or masked out) and a walk in
    /// `mode` consults no value clip there.
    ///
    /// A value clip answers for an attribute a schema declares and no layer
    /// authors, as the C++ resolver consults the clip sets of each node of
    /// the prim's index. A clip cannot add an attribute the stage does not
    /// otherwise hold (C++ `UsdPrim::GetAttribute` finds none to read). Only
    /// `usd` knows the declarations: `declared` says whether a schema
    /// declares this attribute, and where it is unset for a spec-less
    /// attribute a clip reaches, the answer is [`AttrIndex::NeedsDeclaration`].
    fn ensure_attr_index(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        mode: ResolveMode,
        declared: bool,
    ) -> Result<AttrIndex, QueryError> {
        let attr_path = &self.effective_path(graph, attr_path)?;
        let has_spec = self.has_spec_at(graph, attr_path)?;
        let (prim, suffix) = attr_path.split_prim();
        self.ensure_index(graph, &prim)?;
        if !has_spec {
            if !self.consults_clips(mode, &prim) {
                return Ok(AttrIndex::Absent);
            }
            if !declared {
                return Ok(AttrIndex::NeedsDeclaration);
            }
        }
        Ok(AttrIndex::Indexed(prim, suffix.to_owned()))
    }

    /// Read-only access to the cached indices and the dependency map they are
    /// registered in — the pair change-driven invalidation reads.
    pub(super) fn store(&self) -> &IndexStore {
        &self.store
    }

    /// Whether value clips may answer for the attributes of the prim at
    /// `path`: clip metadata is authored there or on an ancestor (C++
    /// `Usd_PrimData::MayHaveOpinionsInClips`).
    pub(crate) fn prim_may_have_clips(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = self.effective_path(graph, path)?;
        self.ensure_index(graph, &path)?;
        Ok(self.may_have_clips(&path))
    }

    /// Whether value resolution has to consult value clips for `path`: clip
    /// metadata is authored there or on an ancestor.
    ///
    /// Read off the composed context, which accumulates the answer down the
    /// namespace, so this asks one prim rather than walking the chain.
    fn may_have_clips(&self, path: &Path) -> bool {
        self.store.context_at(path).is_some_and(|ctx| ctx.may_have_clips)
    }

    /// Whether a walk in `mode` over `prim`'s sites consults value clips: the
    /// mode reads them and clip metadata is in reach of the prim.
    fn consults_clips(&self, mode: ResolveMode, prim: &Path) -> bool {
        mode.consults_clips() && self.may_have_clips(prim)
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
    /// recomposing once the demanded layer is loaded. Absence is therefore always
    /// the transient demanded-layer case — never a logic error — under the
    /// loop's guarantee that a demanded build is retried.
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

    /// Retries the targets the prims composed again since the last call
    /// failed to load, as C++ opens a layer afresh at every index rebuild:
    /// the assets the dropped indices recorded
    /// ([`drop_load_failed_indices`](Self::drop_load_failed_indices)'
    /// excepted), and the clips a marked anchor's sets name. Their failures
    /// are forgotten in `graph`, and every other cached index that recorded
    /// one drops too, so no prim keeps composing without an asset another
    /// loads. Returns the paths of those indices.
    pub(crate) fn retry_dropped_failures(&mut self, graph: &mut LayerGraph) -> Vec<Path> {
        let mut assets: HashSet<String> = self.store.take_dropped_failures().into_iter().collect();
        assets.extend(self.clip_cache.take_retried());
        if assets.is_empty() {
            return Vec::new();
        }
        graph.forget_load_failures(assets.iter().cloned());
        self.drop_load_failed_indices(|asset| assets.contains(asset))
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

    /// Caches a fully composed `prim` at `path` with the `context` its
    /// children inherit and the `registration` of its dependencies (see
    /// [`IndexStore::insert`]). Shared by the built prims and the
    /// materialized prototypes, which have no spec to build from and so no
    /// errors and no variable dependencies: a variable edit evicts a
    /// prototype through its instances' registrations.
    pub(super) fn cache_index(
        &mut self,
        path: &Path,
        prim: Cacheable,
        context: CompositionContext,
        registration: Registration,
    ) {
        let settled = self.store.insert(path, prim, context, registration);
        // A prim the work set held composes afresh. Its clip sets keep the
        // layers they read until settling refreshes them against the new
        // index (C++ `Usd_ClipCache::Lifeboat`).
        if settled {
            self.clip_cache.mark_rebuilt(path);
        }
    }

    /// Drop the cached entry (index, child context, and build errors) of each
    /// of `paths`, along with its dependency registrations. Descendants stay.
    ///
    /// The transient query errors are left alone:
    /// [`Self::retire_query_errors`] retires them at every edit seam. The
    /// dropped prims join the work set for settlement.
    pub(super) fn drop_indices<'p>(&mut self, paths: impl IntoIterator<Item = &'p Path>) {
        self.store.remove_all(paths);
    }

    /// Drops every cached index that recorded a failed target, a
    /// [`MalformedLayer`](CompositionDiagnostic::MalformedLayer) or an
    /// [`UnresolvedLayer`](CompositionDiagnostic::UnresolvedLayer). Each
    /// recomposes and demands the target afresh. The arc to a failed target
    /// was dropped, so these indices carry no dependency on it and an
    /// ordinary layer-stack invalidation misses them; the stage calls this
    /// when a target may have become loadable: a retry or a reload cleared
    /// the graph's recorded load failures, or an asset that did not resolve
    /// now does. Only a failure whose asset `failed` accepts counts: an edit
    /// that forgets some assets' failures drops the indices that recorded
    /// those.
    /// Returns the paths of the indices it drops.
    pub(crate) fn drop_load_failed_indices(&mut self, failed: impl Fn(&str) -> bool) -> Vec<Path> {
        let failed = self.store.paths_with_failed_layer(failed);
        if failed.is_empty() {
            return failed;
        }
        // The prims beneath one composed without the target too, and
        // recompose with it.
        self.store.remove_subtrees(&failed);
        // The drop is the failure's own bookkeeping, not a recomposition
        // that tries it again.
        self.store.take_dropped_failures();
        // A target that now loads changes what those prims compose.
        self.bump_edit_epoch();
        self.retire_query_errors();
        // A target that failed to read hid whatever it would have composed, so
        // repairing it can reveal prims — and instances — the population never
        // saw.
        self.invalidate_population();
        failed
    }

    /// Spec-tier change consumer (C++ `Pcp_RescanForSpecs`) for one change round's
    /// inert spec adds and removes, each a `(layer, path)` site. The store
    /// refreshes every affected index's `has_specs` flags in place per site,
    /// partitioning the indices into those refreshed in place and those it cannot
    /// refresh; the latter are dropped for rebuild. The refresh keeps the spec
    /// run it scanned for each touched node, and each in-place-refreshed index
    /// splices those runs into its memoized spec stack once, however many of this
    /// round's sites reached it — so a layer no site named is never re-probed.
    /// The transient query errors are retired by [`Self::retire_query_errors`] at
    /// the edit seam; they may reference a dropped prim.
    ///
    /// An added or removed spec can change whether a prim exists, so the caller
    /// must already have advanced the population epoch for these sites.
    /// `Changes::apply` has: a pass with spec-tier sites touches the
    /// population ([`Self::invalidate_population`]).
    ///
    /// A node an arc introduced that gains or loses its specs enters or leaves
    /// its prim's instance key (C++ `Pcp_ChildNodeInstanceableChanged`). The
    /// key an instance registered under then differs from the one its index
    /// gives, and a prototype seeded from that instance carries a node its
    /// other instances do not share. The rescan retires the prototype of every
    /// registered instance and prototype root it reached that way.
    ///
    /// Returns the composed prims the rescan reached, apart by what a
    /// consumer must do ([`Rescanned`]).
    pub(super) fn rescan_specs(&mut self, graph: &LayerView<'_>, sites: &[(LayerId, Path)]) -> Rescanned {
        let mut rescan = SpecRescan::default();
        for (layer, path) in sites {
            self.store.refresh_specs(graph, *layer, path, &mut rescan);
        }
        let SpecRescan {
            refreshed,
            rebuild,
            rekeyed,
            uncached,
            appeared,
        } = rescan;
        self.store.remove_all(&rebuild);
        // An index condemned after an earlier site had already refreshed it kept
        // its runs out of the map, so the two sets are disjoint by construction.
        let (appeared, refreshed): (Vec<Path>, Vec<Path>) = self
            .store
            .splice_spec_stacks(graph, refreshed)
            .into_iter()
            .partition(|prim| appeared.contains(prim));
        // Only a registered instance or a prototype root has a key to go stale;
        // any other prim's flip is caught up by the refresh alone.
        let rekeyed: Vec<Path> = rekeyed
            .into_iter()
            .filter(|prim| self.prototypes.is_registered(prim))
            .collect();
        let retired = if rekeyed.is_empty() {
            Vec::new()
        } else {
            self.invalidate_prototypes(&rekeyed)
        };
        // A prim beneath an instance has no index of its own, being an
        // instance proxy: where the rescan reached the prototype prim it
        // stands for, that prim's index answers for it.
        let mut uncached = uncached;
        if uncached
            .iter()
            .any(|prim| self.prototypes.instance_above(prim).is_some())
        {
            let reached: sdf::PathSet = rebuild
                .iter()
                .chain(&refreshed)
                .chain(&appeared)
                .chain(&uncached)
                .filter(|prim| is_prototype_namespace(prim))
                .cloned()
                .collect();
            uncached.retain(|prim| {
                self.prototypes.instance_above(prim).is_none()
                    || self
                        .notice_path(prim)
                        .is_none_or(|prototype| !reached.contains(&prototype))
            });
        }
        Rescanned {
            resynced: rebuild
                .into_iter()
                .chain(uncached)
                .chain(appeared)
                .chain(retired)
                .collect(),
            refreshed,
        }
    }

    /// Drop the cached index of each of `prefixes` and of every namespace
    /// descendant. Used by [`change::Changes`](super::change::Changes) when a
    /// significant change touches a prefix — the topology may have changed for
    /// the entire subtree, so every dependent index is invalidated. The
    /// transient query errors are left to [`Self::retire_query_errors`], as in
    /// [`Self::drop_indices`].
    pub(super) fn drop_index_subtrees<'p>(&mut self, prefixes: impl IntoIterator<Item = &'p Path>) {
        self.store.remove_subtrees(prefixes);
    }

    /// Drops each of `retired`'s prototype subtrees into the work set,
    /// keeping the records with it for settlement to transfer their
    /// descendants' work.
    pub(super) fn drop_prototypes(&mut self, retired: Vec<RetiredPrototype>) {
        self.store
            .remove_subtrees(retired.iter().map(|prototype| &prototype.root));
        self.store.retire_prototypes(retired);
    }

    /// Invalidates the cache after a layer-set change restructures only some
    /// prims: retires the query diagnostics and drops just the cached indices
    /// that read one of the `affected` layers,
    /// via [`drop_indices_touching_layers`](Self::drop_indices_touching_layers).
    /// Used for a layer-muting toggle, a
    /// `subLayers`/offset/relocate/`timeCodesPerSecond`/`expressionVariables` edit
    /// (see [`Changes::apply`](super::change::Changes::apply)), and a demanded
    /// layer that introduces relocates; in each case the graph's precomputed
    /// layer-stack state is rebuilt by the mutation first, so the cache is all that
    /// remains. Drops exactly the cached indices whose composition reads an
    /// `affected` layer, leaving the rest warm.
    ///
    /// Returns what it invalidated, for the caller to report: the paths whose
    /// indices it dropped, with the prototype roots retired and the instances
    /// that shared them ([`drop_index_victims`](Self::drop_index_victims)).
    pub(crate) fn invalidate_layers(&mut self, graph: &LayerGraph, affected: &HashSet<LayerId>) -> Vec<Path> {
        self.retire_query_errors();
        self.invalidate_population();
        self.drop_indices_touching_layers(graph, affected)
    }

    /// Invalidates the cache after the layer-muting toggle `change`: retires
    /// the query diagnostics, then drops the cached indices the toggle can
    /// restructure (see
    /// [`Dependencies::indices_for_mute_toggle`](super::dependencies::Dependencies::indices_for_mute_toggle))
    /// — those composing against a stack that held one of its affected layers,
    /// plus those that only skipped the target and recorded its canonical
    /// identifier because it interned no reachable layer.
    /// Unmuting such a target drops the referrer's stale index so it recomposes and
    /// the load barrier finally opens the now-unmuted target.
    ///
    /// Returns everything the toggle invalidated — the indices above, the
    /// prototype roots retired with them and the instances that shared
    /// those — for a caller to report as-is.
    pub(crate) fn invalidate_muting(&mut self, change: &MuteChange) -> Vec<Path> {
        self.bump_edit_epoch();
        self.retire_query_errors();
        self.invalidate_population();
        let victims = self
            .store
            .dependencies()
            .indices_for_mute_toggle(&change.stacks, &change.keys);
        self.drop_index_victims(victims)
    }

    /// Drop every cached prim index whose composition reads one of the `affected`
    /// layers (per [`Dependencies::indices_for_layers`](super::dependencies::Dependencies::indices_for_layers))
    /// — together with its namespace descendants and any prototype the drops touch —
    /// leaving indices that read none of them cached. Editing a layer can only
    /// restructure prims that compose against a layer stack containing it (C++
    /// `PcpChanges` layer-stack fanout), so the rest of the cache stays warm.
    fn drop_indices_touching_layers(&mut self, graph: &LayerGraph, affected: &HashSet<LayerId>) -> Vec<Path> {
        if affected.is_empty() {
            return Vec::new();
        }
        let victims = self.store.dependencies().indices_for_layers(graph, affected);
        self.drop_index_victims(victims)
    }

    /// Drops each victim prim index and the prototypes its drop touches — the tail
    /// shared by [`drop_indices_touching_layers`](Self::drop_indices_touching_layers),
    /// [`invalidate_muting`](Self::invalidate_muting) and the
    /// `expressionVariables` delta path (`change::apply_vars_deltas`).
    ///
    /// Returns everything the drop invalidated: `victims` and what
    /// [`drop_retiring`](Self::drop_retiring) retired with them.
    pub(super) fn drop_index_victims(&mut self, mut victims: Vec<Path>) -> Vec<Path> {
        if victims.is_empty() {
            return victims;
        }
        let retired = self.drop_retiring(&victims);
        victims.extend(retired);
        victims
    }

    /// Drops the indices at and under `victims` and evicts the prototypes
    /// whose instances or roots are among them, as the prim-tier path in
    /// [`Changes::apply`](super::change::Changes::apply) does. Returns what
    /// [`invalidate_prototypes`](Self::invalidate_prototypes) retired: the
    /// prototype roots, which no walk over `victims` could reach, and the
    /// instances that shared them.
    pub(super) fn drop_retiring(&mut self, victims: &[Path]) -> Vec<Path> {
        let retired = self.invalidate_prototypes(victims);
        self.drop_index_subtrees(victims);
        retired
    }

    /// Returns `true` if any layer has a spec at the given composed path.
    ///
    /// For property paths (e.g. `/Prim.attr`), checks whether the property
    /// exists in any layer contributing to the owning prim's composition index.
    pub fn has_spec(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.has_spec_at(graph, path)
    }

    /// Whether `path` and every ancestor below the pseudo-root resolve active
    /// (C++ `UsdPrim::IsActive`). An unauthored `active` defaults to `true`, so
    /// an ancestor blocks only by authoring `false`; a prim with no composed
    /// spec is inactive, since nothing exists to be active.
    ///
    /// Mask-independent — the population mask is the stage's policy, applied by
    /// the query gate before this is ever reached — and existence-aware, which
    /// is what separates it from [`Self::is_populated`].
    pub(crate) fn is_active(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_abs_root() {
            return Ok(true);
        }
        if !self.has_spec(graph, path)? {
            return Ok(false);
        }
        for ancestor in path.ancestors_below_root() {
            if !self.active_locally(graph, &ancestor)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `path`'s own contribution to its inherited status, or `None` for a
    /// path nothing composes: the inputs a caller combines with the parent's
    /// status as C++ `Usd_PrimData::_ComposeAndCacheFlags` does, read in one
    /// borrow after one redirection onto the index that composes the prim.
    ///
    /// What the prim's opinions say is recorded on its [`PrimRecord`] under
    /// the rule [`Self::is_populated`] follows, and the load rules decide its
    /// payload on each call. The rules are keyed by the prim's own path, not
    /// by the index it reads through.
    pub(crate) fn own_status(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<OwnStatus>, QueryError> {
        let own = match self.records.get(path).and_then(|record| record.own.known().copied()) {
            Some(hit) => hit,
            None => self.compose_own_status(graph, path)?,
        };
        Ok(own.map(|own| own.include(|| self.is_loaded(path))))
    }

    /// What [`own_status`](Self::own_status) reads of `path`'s opinions, from
    /// the prim that composes it, recorded at `path`. An instance proxy reads
    /// the prototype prim's record, and composes and records it there when it
    /// is missing, unless the composition reported a diagnostic, which every
    /// proxy then reports on its own read.
    fn compose_own_status(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<OwnStatus>, QueryError> {
        let pending_before = self.pending_loads.len();
        let at = &self.effective_path(graph, path)?;
        let own = if let Some(shared) = self.records.get(at).and_then(|record| record.own.known().copied()) {
            shared
        } else {
            let reported = self.query_diagnostics.len();
            let own = self.read_own_status(graph, at)?;
            if at != path && self.query_diagnostics.len() == reported && !self.provisional(at, pending_before) {
                self.record_mut(at).own = Answer::Known(own);
            }
            own
        };
        if !self.provisional(path, pending_before) {
            self.record_mut(path).own = Answer::Known(own);
        }
        Ok(own)
    }

    /// [`OwnStatus::read`] of the prim at `at`, a path already redirected
    /// onto the index that composes it, or `None` where nothing composes.
    fn read_own_status(&mut self, graph: &LayerView<'_>, at: &Path) -> Result<Option<OwnStatus>, QueryError> {
        if !self.has_spec_at(graph, at)? {
            return Ok(None);
        }
        let prototype = self.is_prototype(at);
        // No rule anywhere means every path resolves loaded (`LoadRules`'
        // documented default).
        let ruled = !self.load_rules().is_empty();
        let own = OwnStatus::read(prototype, ruled, &mut |field| {
            self.resolve_field_at(graph, at, field, AssetMode::Resolve)
        })?;
        Ok(Some(own))
    }

    /// Whether a non-empty `payload` opinion composes at `path`'s own sites;
    /// a payload an ancestor's arc brings in is not one.
    pub(crate) fn has_payload(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.has_payload_at(graph, path)
    }

    /// [`has_payload`](Self::has_payload) for a path already redirected onto
    /// the index that composes it. A prototype root reads no opinions and has
    /// none.
    fn has_payload_at(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let prototype = self.is_prototype(path);
        read_has_payload(prototype, &mut |field| {
            self.resolve_field_at(graph, path, field, AssetMode::Resolve)
        })
    }

    /// This prim's own composed `active` opinion, defaulting to `true`. The
    /// per-prim read [`Self::is_active`] walks and [`Self::is_populated`] takes
    /// for the prim it is deciding, its ancestors having been decided already.
    fn active_locally(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.active_at(graph, path)
    }

    /// [`active_locally`](Self::active_locally) for a path already redirected
    /// onto the index that composes it, for a caller holding that redirection.
    ///
    /// A prototype root is active whatever its source index says, as C++
    /// `Usd_PrimData` sets it: the instance-local opinion that activated the
    /// instance is inert in the prototype, so the source can read `false`.
    pub(super) fn active_at(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let prototype = self.is_prototype(path);
        read_active(prototype, &mut |field| {
            self.resolve_field_at(graph, path, field, AssetMode::Resolve)
        })
    }

    /// Resolves a value over the sites of a property's owning prim, strongest
    /// first, reading each contributing layer live. `path` must be a property
    /// path: it is re-anchored onto each site's node path (crossing the `.`
    /// separator) and `probe` is called with that site's layer and the
    /// re-anchored property path; the first `Some` wins.
    ///
    /// Walks the prim's spec stack ([`PrimIndex::live_spec_sites`]). A property
    /// spec lives under a prim spec in its own layer, and only the layers that
    /// author the prim can author the property. Reading those layers live
    /// keeps results correct after a property spec is authored: authoring a
    /// property never reshapes the owning prim's composition graph, and the
    /// prim index stays valid.
    fn find_property_node<T>(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        mut probe: impl FnMut(&sdf::Layer, &Path) -> Option<T>,
    ) -> Result<Option<T>, QueryError> {
        let prim_path = path.prim_path();
        self.ensure_index(graph, &prim_path)?;
        let Some(index) = self.store.index_at(&prim_path) else {
            return Ok(None);
        };
        // A node's sites are adjacent in the stack. Its re-anchored path is
        // computed once per node.
        let mut anchored: Option<(NodeId, Option<Path>)> = None;
        for (site, node) in index.live_spec_sites() {
            if anchored.as_ref().is_none_or(|(id, _)| *id != site.node) {
                anchored = Some((site.node, path.replace_prefix(&prim_path, node.path())));
            }
            let Some((_, Some(prop_path))) = &anchored else {
                continue;
            };
            if let Some(found) = probe(graph.layer(site.layer), prop_path) {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Like [`Self::has_spec`], but assumes `path` has already been redirected
    /// through [`Self::effective_path`]. Callers that redirected the path
    /// themselves (e.g. [`Self::value_at`]) use this to avoid redirecting twice.
    pub(super) fn has_spec_at(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_property() {
            return Ok(self
                .find_property_node(graph, path, |layer, p| layer.data().has_spec(p).then_some(()))?
                .is_some());
        }
        self.ensure_index(graph, path)?;
        Ok(self.store.index_at(path).is_some_and(|idx| !idx.is_empty()))
    }

    /// Returns the spec type at a composed path from the strongest site of the
    /// owning prim's spec stack ([`PrimIndex::live_spec_sites`]).
    ///
    /// For a property path the type is read live from those layers (see
    /// [`Self::find_property_node`]), so a property spec authored after this
    /// path was first queried is found.
    pub fn spec_type(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<SpecType>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        if path.is_property() {
            return self.find_property_node(graph, path, |layer, p| layer.data().spec_type(p));
        }
        self.ensure_index(graph, path)?;
        Ok(self.store.index_at(path).and_then(|index| {
            index
                .live_spec_sites()
                .find_map(|(site, node)| graph.layer(site.layer).data().spec_type(node.path()))
        }))
    }

    /// Returns `true` if the composed prim index contains any non-local arc.
    pub(crate) fn has_composition_arc(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        self.ensure_index(graph, path)?;
        Ok(self
            .store
            .index_at(path)
            .is_some_and(|index| index.has_composition_arc()))
    }

    /// Captures the target layer identifier and namespace mapping of the
    /// strongest node on `prim_path` whose arc satisfies `matches`, for building
    /// an arc-based edit target (C++ `UsdEditTarget(UsdPrim, ...)`).
    ///
    /// Considers only nodes that author a spec and are not permission-denied, in
    /// strength order. Returns `None` when none match. The mapping is the node's
    /// `map_to_root`, and for a node whose site sits inside a variant it is
    /// composed over the node-path qualifier pair `{site → stripped site}` (C++
    /// `_ComposeMappingForNode`) — map functions never carry variant selections,
    /// so the qualifier must be re-attached for the edit target to author at the
    /// variant-qualified spec path. Oriented spec → scene, queried in reverse for
    /// authoring.
    ///
    /// An instance-proxy path redirects to its shared prototype (the same
    /// [`effective_path`](Self::effective_path) redirection value resolution
    /// uses), so the arc captured is the prototype's, not an instance-local
    /// opinion that composition discards. The returned mapping is therefore
    /// oriented in the prototype's namespace, not the proxy's.
    pub(crate) fn edit_target_node_info(
        &mut self,
        graph: &LayerView<'_>,
        prim_path: &Path,
        matches: impl Fn(ArcType) -> bool,
    ) -> Result<Option<EditTargetNodeInfo>, QueryError> {
        let prim_path = self.effective_path(graph, prim_path)?.prim_path();
        self.ensure_index(graph, &prim_path)?;
        let Some(index) = self.store.index_at(&prim_path) else {
            return Ok(None);
        };
        Ok(index.nodes().find_map(|node| {
            (matches(node.arc()) && node.has_specs()).then(|| {
                // A node inside a variant stores its specs at the qualified site
                // path; compose the qualifier onto the map so the edit target
                // reaches it (C++ `_ComposeMappingForNode`). The qualifier pair
                // adapts the storage location only, so the arc map's root
                // identity survives the composition — composing would otherwise
                // drop it, since the pair itself carries none — keeping paths
                // outside the arc's explicit domain visible to the target, as
                // they are for every other arc whose map has the root identity.
                let mapping = if node.path().has_variant_selection() {
                    let composed = node.map_to_root().compose(&MapFunction::from_pair(
                        node.path().clone(),
                        node.path().strip_variant_selections(),
                    ));
                    if node.map_to_root().has_root_identity() {
                        composed.with_root_identity()
                    } else {
                        composed
                    }
                } else {
                    node.map_to_root().clone()
                };
                // The layer stack the node composes in, captured by value identity
                // so the edit target authors into it exactly rather than
                // re-inferring it from layer membership — a contextual instance's
                // `${VAR}`-resolved members reach a relocate plan unchanged. The
                // value form resolves on any equal-input stage, where a graph-local
                // handle would name an unrelated instance.
                (node.layer_id(), mapping, graph.stack_identity(node.layer_stack_id()))
            })
        }))
    }

    /// Resolves a field value from the strongest opinion across all composition nodes.
    ///
    /// Layer metadata authored on the pseudo-root is resolved directly from
    /// the root layer and does not compose with sublayers or arcs. The
    /// pseudo-root's `primChildren` field remains a child-list query and is
    /// handled by normal composition.
    pub fn resolve_field(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: &str,
    ) -> Result<Option<Value>, QueryError> {
        self.resolve_field_with(graph, path, field, AssetMode::Resolve)
    }

    /// [`resolve_field`](Self::resolve_field) with `assets` saying whether an
    /// `asset` path in the value is resolved or only anchored.
    pub(crate) fn resolve_field_with(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.resolve_field_at(graph, path, field, assets)
    }

    /// [`resolve_field_with`](Self::resolve_field_with) for a path already
    /// redirected onto the index that composes it — the half a caller holding
    /// that redirection reuses rather than resolving it again.
    fn resolve_field_at(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        if path.is_abs_root() && field != ChildrenKey::PrimChildren.as_str() {
            let value = graph.shared().root_layer_field(field)?;
            return Ok(match (value, graph.root_id()) {
                // The root layer's metadata takes its asset paths against the
                // root layer, as every other opinion does against its own.
                (Some(value), Some(root)) if assets.reaches(&value) => {
                    let site = AssetSite::in_graph(graph, LayerStackId::ROOT, root, path);
                    Some(self.resolve_asset_values(graph, value, Some(&site), assets))
                }
                (value, _) => value,
            });
        }

        let (prim_path, prop_suffix) = match path.is_property() {
            true => (path.prim_path(), Some(path.property_suffix())),
            false => (path.clone(), None),
        };
        self.ensure_index(graph, &prim_path)?;
        let mut errors = Diagnostics::default();
        let value = self
            .cached(&prim_path)
            .resolve_field(field, graph, prop_suffix, assets, &mut errors)?;
        self.query_diagnostics.extend(errors);
        Ok(value)
    }

    /// Pseudo-root stage metadata, composing the session layers' opinions over
    /// the root layer's (C++ `UsdStage::GetMetadata`, through
    /// `_ComposePseudoRootMetadataImpl`): the strongest wins, dictionaries
    /// merge, and a [`Value::ValueBlock`] blocks weaker opinions.
    ///
    /// See also [`resolve_field`](Self::resolve_field) on the pseudo-root.
    ///
    /// Each opinion's `asset` paths are taken as `assets` says, against the
    /// layer that authored it, before the opinion folds in.
    pub(crate) fn stage_metadata(
        &mut self,
        graph: &LayerView<'_>,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        let root = Path::abs_root();
        let mut composing = Composing::new();
        for id in graph.stage_metadata_layers() {
            let Some(value) = graph.layer(id).data().try_field(&root, field)? else {
                continue;
            };
            let mut value = value.into_owned();
            if assets.reaches(&value) {
                let site = AssetSite::in_graph(graph, LayerStackId::ROOT, id, &root);
                value = self.resolve_asset_values(graph, value, Some(&site), assets);
            }
            if composing.fold_rooted(value).step().stop() {
                break;
            }
        }
        Ok(composing.close())
    }

    /// Resolves, anchors or evaluates the `asset` paths in `value` as `assets`
    /// says, against `site`, the site the shared value-resolution walk
    /// selected for it.
    fn resolve_asset_at(
        &mut self,
        graph: &LayerGraph,
        value: Option<Value>,
        site: &SelectedSite,
        assets: AssetMode,
    ) -> Option<Value> {
        let asset_site = value
            .as_ref()
            .filter(|value| assets.reaches(value))
            .map(|_| AssetSite::in_graph(graph, site.layer_stack, site.layer, &site.query_path));
        value.map(|value| self.resolve_asset_values(graph, value, asset_site.as_ref(), assets))
    }

    /// Fills the evaluated and resolved paths on an `asset` value authored at
    /// `site`, recording any expression failure in the cache's query
    /// diagnostics — the error channel a value query has, since it answers
    /// through a value rather than a diagnostic.
    ///
    /// The seam a value read after its walk shares: a sample map through the
    /// provenance its resolver carries out, and a value replayed from a cached
    /// [`AttributeValueSource::TimeSamples`] through the stage. A clip resolves
    /// against its own layer inside the clip cache instead, and merges its
    /// diagnostics here through [`Self::record_clip_diagnostics`].
    pub(crate) fn resolve_asset_values(
        &mut self,
        graph: &LayerGraph,
        value: Value,
        site: Option<&AssetSite>,
        assets: AssetMode,
    ) -> Value {
        let mut errors = Diagnostics::default();
        let resolved = asset_resolve::resolve_values(graph, value, site, assets, &mut errors);
        self.query_diagnostics.extend(errors);
        resolved
    }

    /// Returns the composed `apiSchemas` list for a prim: the items of the
    /// generic list-op fold over the field.
    pub fn api_schemas(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        match self.cached(&path).resolve_field(
            FieldKey::ApiSchemas.as_str(),
            graph,
            None,
            AssetMode::Resolve,
            &mut Diagnostics::default(),
        )? {
            Some(Value::TokenListOp(op)) => Ok(op.into_items(sdf::ListOpType::Explicit)),
            _ => Ok(Vec::new()),
        }
    }

    /// Resolves the `clipSets` strength-ordering list-op on the prim at `path`,
    /// folding the list-op edits across every contributing layer (spec 12.2.6).
    /// `None` when `clipSets` is unauthored (clip sets fall back to name order).
    pub fn clip_sets_list_op(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Option<sdf::StringListOp>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        self.cached(&path).clip_sets_list_op(graph)
    }

    /// Returns the composed `connectionPaths` list for an attribute path,
    /// folding list-op edits (prepend / append / add / delete) across every
    /// contributing layer. Non-property paths trivially return an empty list.
    pub fn connection_paths(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Path>, QueryError> {
        self.property_targets(graph, path, FieldKey::ConnectionPaths)
    }

    /// Returns the composed raw `targetPaths` list for a relationship path,
    /// folding list-op edits (prepend / append / add / delete) across every
    /// contributing layer. Non-property paths trivially return an empty list.
    ///
    /// These are the raw targets (the resolved `targetPaths` list op, spec
    /// 12.4); target forwarding — recursively chasing relationship-to-
    /// relationship chains — is not applied here.
    pub fn relationship_targets(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Path>, QueryError> {
        self.property_targets(graph, path, FieldKey::TargetPaths)
    }

    /// Returns the forwarded `targetPaths` for a relationship (spec 12.4):
    /// a target that resolves to a relationship is replaced, recursively, by
    /// that relationship's own forwarded targets. Every other target is kept
    /// as-is — prim paths, attribute paths, and any target that does not
    /// resolve to a relationship (a dangling or unloaded path). This matches
    /// C++ `UsdRelationship::GetForwardedTargets`, which forwards only through
    /// live relationships. Cycles are broken (each relationship is followed
    /// once) and duplicates collapse, keeping first occurrence.
    ///
    /// The walk uses an explicit stack rather than recursion (mirroring
    /// [`crate::usd::ConnectionGraph::resolve_chain`]) so a deep relationship
    /// chain cannot overflow the call stack.
    ///
    /// A target on a prim the stage does not hold — outside the population
    /// mask, or below an inactive prim — is kept as-is without composing that
    /// prim, as C++ keeps a target whose `GetPrimAtPath` is invalid.
    pub fn forwarded_relationship_targets(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Vec<Path>, QueryError> {
        let mut out = Vec::new();
        let mut emitted = sdf::PathSet::default();
        let mut followed = sdf::PathSet::default();
        followed.insert(path.clone());

        // Seed with the queried relationship's raw targets. Targets are pushed
        // reversed so the strongest (first) target is popped and resolved
        // first, preserving authored order in `out`.
        let mut stack: Vec<Path> = self.relationship_targets(graph, path)?.into_iter().rev().collect();
        while let Some(target) = stack.pop() {
            // Only property targets can be relationships; a prim-path target is
            // always terminal. Classify property targets by composed spec type,
            // once the population is known to reach the prim. A prototype root
            // has no properties at the stage tier (C++ reads it through an
            // empty prim index), so a target on one is terminal too.
            let is_relationship = target.is_property() && {
                let prim = target.prim_path();
                self.population_reaches(graph, &prim)?
                    && !self.is_prototype(&prim)
                    && matches!(self.spec_type(graph, &target)?, Some(SpecType::Relationship))
            };
            if is_relationship {
                if !followed.insert(target.clone()) {
                    continue; // already followed — break the cycle
                }
                stack.extend(self.relationship_targets(graph, &target)?.into_iter().rev());
            } else if emitted.insert(target.clone()) {
                out.push(target);
            }
        }
        Ok(out)
    }

    /// Composes a path-list-op property field (`connectionPaths` or
    /// `targetPaths`) by folding list-op edits across every contributing layer
    /// and mapping targets through composition arcs into the stage namespace.
    /// Both fields follow generic list-op value resolution (spec 12.2.6).
    fn property_targets(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: FieldKey,
    ) -> Result<Vec<Path>, QueryError> {
        self.compose_property_paths(graph, path, field, false)
    }

    /// Composes a path-list-op property field into stage namespace. With
    /// `deleted` it returns the field's deleted entries (the `delete`-op paths);
    /// otherwise the resolved targets/connections. On an instance proxy both
    /// resolve against the shared prototype's subtree and map the
    /// prototype-namespace results back to the queried instance (spec 11.3.4
    /// under 11.3.3).
    fn compose_property_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: FieldKey,
        deleted: bool,
    ) -> Result<Vec<Path>, QueryError> {
        if !path.is_property() {
            return Ok(Vec::new());
        }
        let prim = path.prim_path();
        let prop_suffix = path.property_suffix().to_owned();
        let anchor = self.redirect_anchor(graph, &prim)?;

        let resolved_prim = match &anchor {
            Some((origin, canonical)) => prim.replace_prefix(origin, canonical).unwrap_or_else(|| prim.clone()),
            None => prim.clone(),
        };
        self.ensure_index(graph, &resolved_prim)?;

        // A property whose prim composes in place (no instance redirect), read by
        // the non-deleted walk, resolves into its own namespace, so its targets
        // can memoize on the prim's own entry. Instance proxies map results back
        // per instance and the deleted-paths walk is rare, so both resolve live.
        // Whether the result is actually cacheable also turns on it not reading
        // cross-prim instance state, decided once `compute_instance_targets` runs.
        let is_connection = matches!(field, FieldKey::ConnectionPaths);
        let memo_candidate = !deleted && anchor.is_none();
        let memo_key = memo_candidate.then(|| TargetMemoKey {
            kind: if is_connection {
                PropertyTargetKind::Connection
            } else {
                PropertyTargetKind::Relationship
            },
            property_suffix: prop_suffix.clone(),
        });
        if let Some(key) = &memo_key
            && let Some(hit) = self.store.target_memo(&resolved_prim, key)
        {
            let TargetMemo { targets, errors } = hit.clone();
            // Re-surface the cached errors: an unrelated index invalidation may
            // have cleared `query_diagnostics` since, so push any it now lacks.
            self.query_diagnostics.extend(errors);
            return Ok(targets);
        }

        // A connection/relationship target authored in a class that translates but
        // names a different instance of that class is dropped from that class
        // node's contribution (C++ `_TargetInClassAndTargetsInstance`). The cache
        // precomputes the cross-prim instance set; the per-node target walk
        // consults it so a valid stronger opinion for the same path survives.
        let (instance_targets, read_cross_prim) = if deleted {
            (HashSet::default(), false)
        } else {
            self.compute_instance_targets(graph, &resolved_prim, field, &prop_suffix)?
        };

        // The resolved-targets walk translates each target through its
        // contributing node's map (relocates folded in), so it needs no separate
        // relocate-chaining. The deleted-paths walk has no per-node origin, so it
        // still chains every entry through the prim's effective relocates.
        let index = self.cached(&resolved_prim);
        let (mut targets, invalid) = if deleted {
            (
                index.resolve_path_list_op_deleted(field, graph, Some(&prop_suffix))?,
                Vec::new(),
            )
        } else {
            index.resolve_path_list_op_validated(field, graph, Some(&prop_suffix), &instance_targets)?
        };
        if deleted && graph.has_relocates() {
            let relocates = effective_relocates(graph, &resolved_prim, self.store.entries());
            for target in &mut targets {
                *target = chain_through_relocates(target, &relocates, None);
            }
        }

        // Targets dropped during composition are reported in authored order, the
        // `invalid` list already honoring list-op composition (a target shadowed
        // by a stronger explicit, or retracted by a delete, is not reported).
        let mut errs = Diagnostics::default();
        for inv in invalid {
            errs.report(match inv.kind {
                InvalidTargetKind::External => CompositionDiagnostic::InvalidExternalTargetPath {
                    is_connection,
                    target: inv.target,
                    property: inv.property,
                    layer: graph.identifier(inv.layer).to_string(),
                    arc: inv.arc,
                    arc_root: inv.arc_root,
                    composing: prim.clone(),
                },
                InvalidTargetKind::Instance => CompositionDiagnostic::InvalidInstanceTargetPath {
                    is_connection,
                    target: inv.target,
                    property: inv.property,
                    layer: graph.identifier(inv.layer).to_string(),
                    composing: prim.clone(),
                },
            });
        }

        // Targets resolved in the shared prototype's namespace map back to the
        // queried instance (spec 11.3.4 under 11.3.3).
        if let Some((origin, target_prefix)) = &anchor {
            for target in &mut targets {
                if let Some(remapped) = target.replace_prefix(target_prefix, origin) {
                    *target = remapped;
                }
            }
        }
        // Cache the in-place result for repeat queries, the errors travelling with
        // it so a later cache hit can re-surface them. A resolution that read
        // cross-prim instance state is excluded: a target prim's later
        // instance-status change is not tracked by this property's invalidation,
        // so it must resolve live. The deleted walk and instance proxies (no
        // `memo_key`) just append to the transient channel.
        if let Some(key) = memo_key.filter(|_| !read_cross_prim) {
            let memo = TargetMemo {
                targets: targets.clone(),
                errors: errs.clone(),
            };
            self.store.set_target_memo(&resolved_prim, key, memo);
        }
        self.query_diagnostics.extend(errs);
        Ok(targets)
    }

    /// Computes the cross-prim set of connection/relationship targets authored in
    /// a class (an inherit node) that name a *different* instance of that class
    /// (C++ `_TargetInClassAndTargetsInstance`), keyed by the `(target, property)`
    /// node-namespace pair the target walk matches on.
    ///
    /// This is the purely structural fact "is this class target an instance
    /// target"; list-op composition (delete / explicit shadowing) and the actual
    /// dropping/reporting are left to `resolve_path_list_op_validated`, which
    /// consults this set per node contribution. A target inside the class itself
    /// (`connectionPathInsideInheritedClass`) is never an instance target.
    ///
    /// Each candidate target prim is composed at the path that actually composes
    /// it ([`Self::effective_path`]), so a target inside an instance is checked
    /// against its shared prototype's subtree.
    ///
    /// Returns the set paired with whether any candidate was gathered — i.e.
    /// whether the resolution read cross-prim instance state by composing target
    /// prims. The target memo is unsafe in that case (a target prim's later
    /// instance-status change is not tracked by the property's own value-tier
    /// restale), so the caller skips memoization when it is `true`.
    fn compute_instance_targets(
        &mut self,
        graph: &LayerView<'_>,
        resolved_prim: &Path,
        field: FieldKey,
        prop_suffix: &str,
    ) -> Result<(InstanceTargets, bool), QueryError> {
        // Phase 1: gather candidates that translate, releasing the index borrow
        // before the cross-prim composition in phase 2.
        let mut candidates: Vec<InstanceCandidate> = Vec::new();
        let mut seen = InstanceTargets::default();
        {
            let index = self.cached(resolved_prim);
            for node in index.all_nodes() {
                if node.arc() != ArcType::Inherit || !node.has_specs() {
                    continue;
                }
                let class_path = index.graph().path_at_introduction(node.id());
                // The selection-free form for the within-class test below: a
                // class defined inside a variant has a qualified introduction
                // path, while target paths compare selection-free.
                let class_prefix = class_path.strip_variant_selections();
                let members = graph.layer_stack(node.layer_stack_id());
                let class_layers: Vec<LayerId> = members.iter().map(|(l, _)| *l).collect();
                // The node's map to the root namespace (C++ `PcpNodeRef::GetMapToRoot`).
                let map = node.map_to_root();
                let property = Path::new(&format!("{}{prop_suffix}", node.path()))?;
                for &(layer, _) in members.iter() {
                    let Some(value) = graph.layer(layer).data().try_field(&property, field.as_str())? else {
                        continue;
                    };
                    let list_op = match value.into_owned() {
                        Value::PathListOp(op) => op,
                        Value::PathVec(paths) => sdf::PathListOp::explicit(paths),
                        _ => continue,
                    };
                    for path in list_op.iter() {
                        let target = property.make_absolute(path);
                        // A target inside the class itself is a normal within-class
                        // target (C++ `connectionPathInsideInheritedClass`); only a
                        // target that translates can name an instance. A relative
                        // target anchors at the class node's qualified site, so
                        // both sides compare selection-free.
                        if target.prim_path().strip_variant_selections().has_prefix(&class_prefix) {
                            continue;
                        }
                        if !seen.insert((target.clone(), property.clone())) {
                            continue;
                        }
                        let Some(translated) = map.translate_to_target(&target) else {
                            continue;
                        };
                        candidates.push(InstanceCandidate {
                            target,
                            property: property.clone(),
                            translated,
                            class_layers: class_layers.clone(),
                            class_path: class_path.clone(),
                        });
                    }
                }
            }
        }

        // Phase 2: compose each target prim for the cross-prim inherit check.
        // A non-empty candidate set means the result read another prim's instance
        // status, so the caller must not memoize it.
        let read_cross_prim = !candidates.is_empty();
        let mut instance_targets = InstanceTargets::default();
        for c in candidates {
            // A target naming a prim inside an instance stands for a prim in that
            // instance's shared prototype, so the class check reads the index
            // that composes it (spec 11.3.3).
            let target_prim = self.effective_path(graph, &c.translated.prim_path())?;
            self.ensure_index(graph, &target_prim)?;
            if target_prim_inherits_class(self.cached(&target_prim), graph, &c.class_layers, &c.class_path) {
                instance_targets.insert((c.target, c.property));
            }
        }
        Ok((instance_targets, read_cross_prim))
    }

    /// Composes a relationship's target paths together with the paths its
    /// list-op deletes, returned as `(targets, deleted)` (C++
    /// `PcpBuildFilteredTargetIndex` and its `deletedPaths` out-param). Both are
    /// mapped into stage namespace; a non-property path yields two empty lists.
    pub fn compute_relationship_target_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Path>, Vec<Path>), QueryError> {
        self.compute_target_paths(graph, path, FieldKey::TargetPaths)
    }

    /// Composes an attribute's connection paths together with the paths its
    /// list-op deletes (the connection analog of
    /// [`Self::compute_relationship_target_paths`]).
    pub fn compute_attribute_connection_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Path>, Vec<Path>), QueryError> {
        self.compute_target_paths(graph, path, FieldKey::ConnectionPaths)
    }

    /// Composes both the resolved and the deleted entries of a path-list-op
    /// property field. TODO(perf): C++ surfaces both from a single target-index
    /// build; this composes the field twice.
    fn compute_target_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: FieldKey,
    ) -> Result<(Vec<Path>, Vec<Path>), QueryError> {
        let targets = self.compose_property_paths(graph, path, field, false)?;
        let deleted = self.compose_property_paths(graph, path, field, true)?;
        Ok((targets, deleted))
    }

    /// Returns the composed list of child names for a prim path (C++
    /// `PcpPrimIndex::ComputePrimChildNames`'s `nameOrder` out-param).
    ///
    /// The names of a prim whose index is not instanceable, which is no
    /// instance wherever the population reaches, are memoized on the cached
    /// entry of the prim whose index composes them
    /// ([`PrimEntry::children`]). The instance proxies standing for one
    /// prototype prim compose its names once, and a change to the population
    /// keeps them. A [`provisional`](Self::provisional) answer is not
    /// memoized.
    pub fn prim_children(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        let pending_before = self.pending_loads.len();
        let at = &self.effective_path(graph, path)?;
        let names = if let Some(names) = self.store.child_names(at) {
            names.to_vec()
        } else {
            let names = self.child_names_at(graph, at)?.0;
            if !self.cached_instanceable(graph, at)? && !self.provisional(at, pending_before) {
                self.store.set_child_names(at, names.as_slice().into());
            }
            names
        };
        // Filtered here, where the list is produced, so no caller can compose a
        // child list the population mask has not been applied to — C++ masks
        // inside `_ComposeChildren` for the same reason. Activeness is applied
        // by [`Self::populated_children`].
        Ok(self.filter_child_names(path, names))
    }

    /// Composes a prim's child names alongside the names prohibited at it (C++
    /// `PcpPrimIndex::ComputePrimChildNames` / `_ComposePrimChildNames`, whose
    /// `nameOrder` and `prohibitedNames` out-params this returns as a pair),
    /// the prohibited names in the normative element order (spec §8.2), as
    /// [`child_names_at`](Self::child_names_at) composes them at the prim
    /// whose index composes `path`.
    pub fn compute_prim_child_names(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Token>, Vec<Token>), QueryError> {
        let path = &self.effective_path(graph, path)?;
        let (names, prohibited) = self.child_names_at(graph, path)?;
        let mut prohibited: Vec<Token> = prohibited.into_iter().collect();
        // Order the prohibited set the same way as the child names (spec §8.2),
        // so the two outputs of this function stay consistent.
        prohibited.sort_by(|a, b| sdf::element_cmp(a.as_str(), b.as_str()));
        Ok((names, prohibited))
    }

    /// The fold [`compose_child_names`] runs over the index of `path`, a path
    /// already redirected onto the index that composes it. On an instance
    /// prim, locally-authored children are dropped (spec 11.3.3) so the
    /// children come only from the composition arcs.
    fn child_names_at(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Token>, HashSet<Token>), QueryError> {
        self.ensure_index(graph, path)?;

        // An instance prim's children come only from its composition arcs;
        // opinions authored at the instance's own namespace — the local root and
        // the ancestral arcs the instance is nested under — are discarded
        // (spec 11.3.3). The instance prim's own index is otherwise left intact.
        let drop_local = self.is_instance(graph, path)?;

        let index = self.cached(path);
        // The instance-local partition is keyed by the prim's own namespace depth
        // ([`PrimIndex::instance_local_nodes`]).
        let local = drop_local.then(|| {
            let depth = path.prim_element_count() as u16;
            index.instance_local_nodes(depth, depth)
        });
        Ok(compose_child_names(index, graph.shared(), local.as_deref()))
    }

    /// Returns the composed list of property names for a prim path.
    ///
    /// Merges `propertyChildren` weakest-to-strongest. `propertyOrder` is not
    /// applied: USD value resolution ignores `reorder properties` (C++
    /// `_ComposePrimPropertyNames` passes a null order field in USD mode), so
    /// composed property order follows authoring order alone.
    pub fn prim_properties(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.composed_property_names(graph, path)
    }

    /// Returns the composed property names of a prim path, as
    /// [`Self::prim_properties`] orders them, each with the spec type its
    /// strongest spec authors (`None` where that layer lists the name without
    /// holding its spec).
    pub(crate) fn prim_property_kinds(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Vec<(Token, Option<SpecType>)>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.ensure_index(graph, path)?;
        let index = self.cached(path);
        let mut names: Vec<Token> = Vec::new();
        // The strongest site listing each name, by position in `names`. The fold
        // runs weakest to strongest, and each listing replaces the one before.
        let mut strongest: Vec<(&Path, LayerId)> = Vec::new();
        let mut position: HashMap<Token, usize> = HashMap::new();
        fold_property_children(index, graph, |name, node, site| {
            if let Some(&at) = position.get(name) {
                strongest[at] = (node.path(), site.layer);
            } else {
                position.insert(name.clone(), names.len());
                names.push(name.clone());
                strongest.push((node.path(), site.layer));
            }
        });
        Ok(names
            .into_iter()
            .zip(strongest)
            .map(|(name, (prim, layer))| {
                let kind = prim
                    .append_property(&name)
                    .ok()
                    .and_then(|property| graph.layer(layer).data().spec_type(&property));
                (name, kind)
            })
            .collect())
    }

    /// Returns the composed [`PrimIndex`] for a prim, building it if needed (C++
    /// `UsdPrim::GetPrimIndex` / `PcpCache::ComputePrimIndex`). The borrow is
    /// tied to the cache, so callers reach it through the borrowing
    /// [`PrimIndexRef`](crate::usd::PrimIndexRef) view.
    pub fn index(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<&PrimIndex, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        Ok(self.cached(&path))
    }

    /// Returns the prim stack: each `(layer, spec path)` site that contributes
    /// a prim spec, strongest first (C++ `UsdPrim::GetPrimStack`).
    ///
    /// Projects the live spec sites; permission-denied sites are kept — they still
    /// author a spec, so the structural introspection lists them, unlike value
    /// resolution.
    pub fn prim_stack(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<SpecSiteRecord>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        let index = self.cached(&path);
        let stack = index
            .live_spec_sites()
            .map(|(site, node)| SpecSiteRecord::in_graph(graph, site.layer, node.path().clone(), site.offset))
            .collect();
        Ok(stack)
    }

    /// Returns the property stack for a property path: each `(layer, spec
    /// path)` site that authors a property spec, strongest first. Backs
    /// C++ `UsdProperty::GetPropertyStack`. A non-property path yields an empty
    /// stack.
    ///
    /// `time` selects the walk: `None` collects the graph specs alone, while a
    /// numeric time also lists the clip layer each participating value-clip set
    /// sources the property from there, unless it is a manifest the stage
    /// synthesized.
    pub fn property_stack(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        time: Option<f64>,
    ) -> Result<Vec<SpecSiteRecord>, QueryError> {
        let path = self.effective_path(graph, path)?;
        if !path.is_property() {
            return Ok(Vec::new());
        }
        let prim_path = path.prim_path();
        let suffix = path.property_suffix().to_owned();
        self.ensure_index(graph, &prim_path)?;
        let mode = match time {
            None => ResolveMode::Default,
            Some(time) => ResolveMode::Numeric(time),
        };
        let mut resolver = StackResolver {
            graph,
            prop_path: &path,
            prim_path: &prim_path,
            time,
            sites: Vec::new(),
            conflicts: Diagnostics::default(),
            defining: DefiningKind::default(),
        };
        self.resolve_property(graph, &prim_path, &suffix, mode, &mut resolver)?;
        let StackResolver { sites, conflicts, .. } = resolver;
        // The walk re-derives these on every call, and the prim build detects
        // the same conflicts from its own pass; the channel keeps one copy of
        // each, so the diagnostic reads once however often it is found.
        self.query_diagnostics.extend(conflicts);
        Ok(sites)
    }

    /// Reports where a value opinion for the property at `path` would stand
    /// to a read at `time` if `layer` authored it at `spec_path`, the layer's
    /// own spelling of the property. A `time` of `None` is the default time.
    ///
    /// At the default time a stronger site counts when it holds a `default`
    /// or a value block, which are all such a read looks at. At a numeric
    /// time it also counts when it holds time samples or a block of them, or
    /// introduces a value-clip set that sources the property. A spec that
    /// only declares the property holds no value opinion and is passed over.
    pub fn opinion_standing(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        layer: LayerId,
        spec_path: &Path,
        time: Option<f64>,
    ) -> Result<Option<Standing>, QueryError> {
        let path = self.effective_path(graph, path)?;
        if !path.is_property() {
            return Ok(Some(Standing::Absent));
        }
        let prim_path = path.prim_path();
        let suffix = path.property_suffix().to_owned();
        self.ensure_index(graph, &prim_path)?;
        // A site with no spec for the prim may have been culled and erased; the
        // walk then stops where the strongest such node sat.
        let index = self.cached(&prim_path);
        let site = spec_path.prim_path();
        let culled = index
            .culled_dependencies()
            .iter()
            .filter(|culled| culled.site == site && graph.stack_contains(culled.layer_stack, layer))
            .map(|culled| culled.rank)
            .min()
            .map(|rank| (rank, index.strength_ranks()));
        // A site no node of this index sits at may have been erased from an
        // ancestor's, which this index then seeded without.
        let held = culled.is_some()
            || index
                .graph()
                .nodes()
                .any(|node| node.path() == &site && graph.stack_contains(node.layer_stack_id(), layer));
        let stronger_sites = match held {
            true => None,
            false => self.sites_above_erased(graph, &prim_path, layer, spec_path, &suffix)?,
        };
        let mut resolver = StandingResolver {
            graph,
            layer,
            spec_path,
            stronger: None,
            reached: false,
            culled,
            stronger_sites,
        };
        self.resolve_property(graph, &prim_path, &suffix, ResolveMode::at(time), &mut resolver)?;
        // The walk visits only live nodes: a culled site weaker than all of
        // them is reached where the walk ends.
        if resolver.culled.is_some() || resolver.stronger_sites.is_some() {
            resolver.reached = true;
        }
        Ok(Some(match resolver {
            StandingResolver { reached: false, .. } => Standing::Absent,
            StandingResolver { stronger: None, .. } => Standing::Strongest,
            StandingResolver {
                stronger: Some(site), ..
            } => Standing::Shadowed(site),
        }))
    }

    /// The `(layer, path)` sites stronger than `spec_path` in `layer` among
    /// `prim`'s opinions, read from `prim`'s index composed with every node
    /// its namespace ancestors' indices culled ([`Self::compose_unculled`]).
    /// `None` when that index holds no live node at the site either, or
    /// composing it needs a layer that is not loaded.
    ///
    /// Culling drops only nodes that author no spec and keeps the strength
    /// order of the rest, so a site of the cached index is stronger than the
    /// one asked about exactly when the set holds it.
    fn sites_above_erased(
        &self,
        graph: &LayerView<'_>,
        prim: &Path,
        layer: LayerId,
        spec_path: &Path,
        suffix: &str,
    ) -> Result<Option<HashSet<(LayerId, Path)>>, QueryError> {
        let mut built = sdf::PathTable::<PrimEntry>::new();
        if !self.compose_unculled(graph, prim, &mut built)? {
            return Ok(None);
        }
        let Some(entry) = built.get(prim) else {
            return Ok(None);
        };
        let mut stronger = HashSet::new();
        for (node, site_layer, _) in entry.index.live_sites(graph, SiteScope::EveryLayer) {
            let query_path = PrimIndex::query_path(node, Some(suffix)).into_owned();
            if site_layer == layer && query_path == *spec_path {
                return Ok(Some(stronger));
            }
            stronger.insert((site_layer, query_path));
        }
        Ok(None)
    }

    /// Composes `prim` and its namespace ancestors into `built` without
    /// culling, each from its parent's entry there, as the cache composed
    /// them. A prim in a prototype namespace composes below the prototype
    /// root, which is derived from its canonical instance's chain as when the
    /// prototype was materialized. Returns `false` when composing needs a
    /// layer that is not loaded, or `prim` names an unregistered prototype.
    fn compose_unculled(
        &self,
        graph: &LayerView<'_>,
        prim: &Path,
        built: &mut sdf::PathTable<PrimEntry>,
    ) -> Result<bool, QueryError> {
        let mut chain: Vec<Path> = prim.ancestors_below_root().collect();
        chain.reverse();
        if super::instancing::is_prototype_namespace(prim) {
            let Some(root) = self.prototype_root_of(prim) else {
                return Ok(false);
            };
            let Some(canonical) = self.prototypes.canonical_of(&root) else {
                return Ok(false);
            };
            if !self.compose_unculled(graph, &canonical, built)? {
                return Ok(false);
            }
            let canonical_index = &built
                .get(&canonical)
                .expect("the canonical instance was just composed")
                .index;
            let (index, context, _) = super::instancing::prototype_root_index(canonical_index, &canonical, &root);
            built.insert(root.clone(), unculled_entry(index, context));
            chain.retain(|path| path.has_prefix(&root) && *path != root);
        }
        for path in chain {
            let parent_ctx = path
                .parent()
                .and_then(|parent| self.store.context_at(&parent))
                .copied()
                .unwrap_or_default();
            let (mut index, _errors, demands, _deps, _copied) = PrimIndex::build_with_cache_in(
                &path,
                graph.shared(),
                &parent_ctx,
                &self.variant_fallbacks,
                Seeds::of(built, &path),
                LayerStackId::ROOT,
                self.is_loaded(&path),
                false,
            )?;
            if !demands.is_empty() {
                return Ok(false);
            }
            if let Some(depth) = parent_ctx.instance_depth {
                index.mark_instance_local_inert(path.prim_element_count() as u16, depth);
            }
            let context = self.store.context_at(&path).copied().unwrap_or_default();
            built.insert(path, unculled_entry(index, context));
        }
        Ok(true)
    }

    /// Returns the variant selections composed onto a prim, as `(set,
    /// selection)` pairs sorted by set name. Backs C++
    /// `UsdVariantSets::GetAllVariantSelections`. These are the effective
    /// selections — authored, fallback, or default — read from the variant
    /// selection sites composed into the index, so they match the variant
    /// branches that actually contribute opinions.
    pub fn variant_selections(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Vec<(String, String)>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        Ok(self.cached(&path).variant_selections())
    }

    /// The variant sets the prim at `path` declares, in composed order (C++
    /// `UsdVariantSets::GetNames`).
    pub fn variant_set_names(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<String>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        self.cached(&path).variant_set_names(graph.shared())
    }

    /// The variants variant set `set` of the prim at `path` holds, sorted
    /// (C++ `UsdVariantSet::GetVariantNames`).
    pub fn variant_names(&mut self, graph: &LayerView<'_>, path: &Path, set: &str) -> Result<Vec<String>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        self.cached(&path).variant_names(graph.shared(), set)
    }

    /// The variant of `set` composition selects for the prim at `path` (C++
    /// `UsdVariantSet::GetVariantSelection`).
    pub fn variant_selection(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        set: &str,
    ) -> Result<Option<String>, QueryError> {
        let path = self.effective_path(graph, &path.prim_path())?;
        self.ensure_index(graph, &path)?;
        Ok(self.cached(&path).variant_selection(set))
    }

    // ------------------------------------------------------------------
    // Core composition
    // ------------------------------------------------------------------

    /// Ensures the prim index for `path` is built and cached.
    ///
    /// When LIVRPS composition produces an empty index (no layer has a direct
    /// spec at the composed path), parent composition nodes are checked for
    /// child specs at their respective paths. This handles prims that only
    /// exist through ancestor inherit, specialize, or reference arcs.
    ///
    /// Two paths are deliberately left uncached, so an absent entry means
    /// either: a build that demanded a not-yet-loaded layer (the stage's load
    /// loop recomposes it), and a path in the reserved `/__Prototype_N`
    /// namespace with no prototype registered there. The latter names no scene
    /// — C++ hands back an invalid prim for it — and composing the synthetic
    /// path in place would cache an empty index that a later mint would have to
    /// evict.
    pub(super) fn ensure_index(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<(), QueryError> {
        if path.is_empty() || !self.unbuilt(path) {
            return Ok(());
        }
        self.build_index(graph, path)
    }

    /// Whether a build would compose `path`: no index is cached there, and
    /// it lies in no unregistered prototype's namespace
    /// ([`ensure_index`](Self::ensure_index)).
    fn unbuilt(&self, path: &Path) -> bool {
        !self.is_indexed(path) && !self.in_unregistered_prototype(path)
    }

    /// The context a build of `path` composes under: the one its cached
    /// parent's children inherit, or the default for a root prim. `None`
    /// while the parent is uncached.
    fn parent_context(&self, path: &Path) -> Option<CompositionContext> {
        let parent = path.parent()?;
        match self.store.context_at(&parent) {
            Some(context) => Some(*context),
            None => parent.is_abs_root().then(CompositionContext::default),
        }
    }

    /// Builds and caches the index for `path`, which has none cached
    /// ([`ensure_index`](Self::ensure_index) checks).
    fn build_index(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<(), QueryError> {
        // An already-cached path must not rebuild through here: the builder's
        // cache-hit path reports empty expression-variable dependencies (the
        // cached entry's registration is authoritative), so re-registering
        // would wipe the prim's recorded `${VAR}` reads. `ensure_index`'s
        // `is_indexed` check upholds this.
        debug_assert!(
            !self.is_indexed(path),
            "build_index on a cached path would re-register empty expression-variable deps",
        );
        // Snapshot the demand queue so a reference/payload arc to a not-yet-loaded
        // layer — demanded by this build or by an ancestor composed below — is
        // detected after the build and keeps the incomplete index out of the cache.
        let pending_before = self.pending_loads.len();
        // Compose ancestors first so the parent's `CompositionContext` (and
        // its `within_instance` flag, spec 11.3.3) is available. Composition
        // is a pure function of the layer stack, path, and parent context, so
        // building ancestors eagerly only fixes the parent context — it does
        // not change any prim's resolved opinions.
        let parent = path.parent();
        if let Some(parent) = &parent
            && !parent.is_abs_root()
            && !self.is_indexed(parent)
        {
            self.precache_path(graph, parent);
        }

        // The context the cached parent's children inherit, or the default
        // for a root prim or below an uncached parent.
        let cached_ctx = parent.and_then(|parent| self.store.context_at(&parent).copied());
        let parent_ctx = cached_ctx.unwrap_or_default();
        // Computed per path, not inherited from the parent context: two
        // siblings can have different load rules, and a rule authored on an
        // ancestor doesn't by itself determine this path's own decision (see
        // `LoadRules::effective_rule`'s lookahead).
        let load_payloads = self.is_loaded(path);
        let parent_cached = cached_ctx.is_some();
        if let Some(demands) = self.waited_demands(path, &parent_ctx, load_payloads, parent_cached) {
            self.raise(demands);
            return Ok(());
        }

        let built = if let Some(built) = self.take_speculated(path, load_payloads) {
            built
        } else {
            self.tally.builds += 1;
            Built::compose(
                path,
                graph.shared(),
                &parent_ctx,
                &self.variant_fallbacks,
                Seeds::of(self.store.entries(), path),
                load_payloads,
            )?
        };
        let waited = (self.waited.is_some() && built.demands.iter().any(Demand::waits)).then(|| Waited {
            demands: built.demands.clone(),
            context: parent_ctx,
            load_payloads,
            parent_cached,
        });
        let admitted = self.admit(path, &parent_ctx, pending_before, built);
        // Below a prim left uncached, the builds seeded from it do not hold.
        if !self.speculated.entries.is_empty() && !self.is_indexed(path) {
            self.speculated.entries.remove_subtree(path);
        }
        if let Some(waited) = waited {
            self.record_waited(path, waited);
        }
        admitted
    }

    /// The demands of the walk's build of `path` that waited on a layer
    /// ([`Waited`]), when it is the build composing the prim now under
    /// `context` with `load_payloads` would produce, below a cached parent
    /// when `parent_cached`; `None` outside a walk.
    fn waited_demands(
        &mut self,
        path: &Path,
        context: &CompositionContext,
        load_payloads: bool,
        parent_cached: bool,
    ) -> Option<Vec<Demand>> {
        let evictions = self.store.evictions();
        let waited = self.waited.as_mut()?;
        if waited.expire(evictions) {
            return None;
        }
        let build = waited.entries.get(path)?;
        let holds =
            build.context == *context && build.load_payloads == load_payloads && build.parent_cached == parent_cached;
        holds.then(|| build.demands.clone())
    }

    /// Records `waited`, the walk's build of `path` that waited on a layer.
    fn record_waited(&mut self, path: &Path, waited: Waited) {
        let evictions = self.store.evictions();
        let Some(builds) = self.waited.as_mut() else {
            return;
        };
        builds.expire(evictions);
        builds.entries.insert(path.clone(), waited);
    }

    /// Queues `demands` for the stage's load loop, counting each that waits
    /// on a layer in the [`Tally`].
    fn raise(&mut self, demands: Vec<Demand>) {
        self.tally.demands += demands.iter().filter(|demand| demand.waits()).count() as u64;
        self.pending_loads.extend(demands);
    }

    /// The speculated build of `path`, when it is the build composing it
    /// now with `load_payloads` would produce ([`Speculated`]). An entry
    /// dropped since the builds were composed drops them all; a build that
    /// does not hold drops those below it, which were seeded from it.
    fn take_speculated(&mut self, path: &Path, load_payloads: bool) -> Option<Built> {
        if self.speculated.entries.is_empty() {
            return None;
        }
        if self.speculated.expire(self.store.evictions()) {
            self.taken = sdf::PathSet::default();
            return None;
        }
        let speculated = self.speculated.entries.remove(path)?;
        let holds = speculated.load_payloads == load_payloads
            && (!speculated.seeded
                || path
                    .parent()
                    .is_some_and(|parent| self.taken.contains(&parent) && self.store.is_indexed(&parent)));
        if !holds {
            self.speculated.entries.remove_subtree(path);
            return None;
        }
        self.taken.insert(path.clone());
        Some(speculated.built)
    }

    /// Composes the uncached prims of `paths`, which a walk of a settlement
    /// pass is about to settle or step through in their order, parents
    /// before children, ahead of the walk: a prim composes once its parent
    /// is cached, or below its parent's own speculated build, which stands
    /// for the entry the walk will cache from it. Distinct prims compose
    /// independently. With the `rayon` feature they compose on the thread
    /// pool, a namespace level at a time. Each build waits in
    /// [`speculated`](Self::speculated) for the walk to reach its prim, and
    /// is admitted there, in the walk's order
    /// ([`build_index`](Self::build_index)). Nothing is composed below a
    /// build that waits on a layer, fails, or is an instance, whose
    /// descendants the walk serves from its prototype, nor below one that
    /// composes nothing or reads inactive, or a cached prim recorded as
    /// populating no children, whose descendants the walk does not compose.
    /// A prim the walk then does not build, one the population does not
    /// reach, leaves its build unused. Each build composed counts in the
    /// [`Tally`].
    ///
    /// It runs only with threads to share the builds
    /// ([`tf::par::is_parallel`]).
    ///
    /// TODO(perf): the walk holds every build until it takes it, all of them
    /// at once. Speculating a window of subtrees ahead of the walk, and the
    /// next as the walk enters it, would bound what is held.
    ///
    /// TODO(rayon): [`prefetch`](Self::prefetch) composes a namespace a
    /// level at a time below cached parents, and this a level at a time
    /// below speculated builds; one level driver could serve both.
    fn speculate(&mut self, graph: &LayerView<'_>, paths: &[Path]) {
        if !tf::par::is_parallel() {
            return;
        }
        debug_assert!(self.speculated.entries.is_empty(), "a walk speculates once");
        // Each prim the builds may compose, with its payload decision and
        // its children among `paths`, and those of them whose parent is
        // cached, or the pseudo-root, unless the parent is known not to be
        // populated, below which the walk composes nothing.
        let mut below: sdf::PathMap<(bool, Vec<&Path>)> = sdf::PathMap::default();
        let mut roots: Vec<(&Path, CompositionContext)> = Vec::new();
        let mut unpopulated: sdf::PathMap<bool> = sdf::PathMap::default();
        for path in paths {
            if !self.unbuilt(path) || !self.mask_includes(path) {
                continue;
            }
            let Some(parent) = path.parent() else {
                continue;
            };
            if let Some((_, siblings)) = below.get_mut(&parent) {
                siblings.push(path);
            } else if let Some(context) = self.parent_context(path) {
                if *unpopulated
                    .entry(parent)
                    .or_insert_with_key(|parent| self.unpopulated(graph, parent))
                {
                    continue;
                }
                roots.push((path, context));
            }
            below.insert(path.clone(), (self.is_loaded(path), Vec::new()));
        }
        let scope = ar::CacheScope::current().unwrap_or_default();
        let speculation = Speculation {
            builds: Builds {
                layers: graph.shared(),
                fallbacks: &self.variant_fallbacks,
                scope: &scope,
            },
            below: &below,
        };
        let (composed, speculated) = speculation.subtrees(&roots, self.store.entries());
        self.tally.builds += composed;
        self.speculated.at = self.store.evictions();
        for (path, built) in speculated {
            self.speculated.entries.insert(path, built);
        }
    }

    /// Whether `path` is known not to be populated, read off what is cached
    /// without composing anything: its recorded population or own status
    /// says so, or its cached index composes nothing or reads inactive, or
    /// the same holds of an ancestor. A path in a prototype's namespace,
    /// whose prims read their status through the instance that composes
    /// them, is not known so.
    fn unpopulated(&self, graph: &LayerView<'_>, path: &Path) -> bool {
        for at in path.ancestors_below_root() {
            if is_prototype_namespace(&at) {
                return false;
            }
            if let Some(record) = self.records.get(&at) {
                match (record.populated.known(), record.own.known()) {
                    (Some(false), _) | (_, Some(None | Some(OwnStatus { active: false, .. }))) => return true,
                    (Some(true), _) => return false,
                    _ => {}
                }
            }
            if let Some(entry) = self.store.entries().get(&at) {
                let inactive = entry.index.resolve_plain(FieldKey::Active.as_str(), graph.shared());
                if entry.index.is_empty() || matches!(inactive, Some(Ok(Some(Value::Bool(false))))) {
                    return true;
                }
            }
        }
        false
    }

    /// Caches what a build of `path` under `parent_ctx` produced, unless the
    /// work done since the demand queue held `pending_before` entries waits
    /// on a layer.
    fn admit(
        &mut self,
        path: &Path,
        parent_ctx: &CompositionContext,
        pending_before: usize,
        built: Built,
    ) -> Result<(), QueryError> {
        let Built {
            prim,
            demands,
            registration,
            nodes_copied,
            instanceable,
        } = built;
        self.count_copy(nodes_copied);
        self.raise(demands);
        // A reference/payload arc demanded a layer that is not yet loaded — here,
        // or in an ancestor that then seeded this build incompletely —
        // so this index is incomplete: leave `path` uncached for the stage's query
        // loop to load and recompose. Returning before `cache_index` keeps a
        // partial index — and the transient errors composed without the missing
        // layer — out of the cache entirely.
        if self.awaits_load(pending_before) {
            return Ok(());
        }
        // This prim is an instance when its composition declares
        // `instanceable = true` and has an instanceable node; its descendants then
        // inherit `within_instance`. A nested instance therefore re-arms the
        // flag for its own subtree. The answer is recorded on the entry below,
        // where a later `Prim::is_instance` reads it.
        let is_instance = instanceable?;
        let child_context = child_context(prim.index(), path, parent_ctx, is_instance);
        // The prim's errors and the inconsistent property types its build
        // found are carried into its cache entry, replacing any prior entry,
        // so a rebuild never duplicates them and a fixed prim drops its stale
        // ones.
        self.cache_index(path, prim, child_context, registration);
        self.store.seed_instanceable(path, is_instance);
        Ok(())
    }

    /// Composes the prims below `root` that a walk pruning by `descent`
    /// reads, a level at a time, the uncached prims of a level together:
    /// sibling prims compose independently once their parent is cached, so
    /// with the `rayon` feature a level's builds run on the thread pool. Each
    /// prim is then admitted here in the level's order, composed child order
    /// below each parent, as [`ensure_index`](Self::ensure_index) admits it.
    /// Each build runs in a resolver cache scope sharing the one open on the
    /// calling thread, or a cache of the prefetch's own when none is (C++
    /// `PcpCache::ComputePrimIndexesInParallel`).
    ///
    /// It descends below a prim that `descent` descends below
    /// ([`OwnStatus::descends`]) and that is not an instance. A prim whose
    /// build or status read demands a layer is left with its subtree. While
    /// nothing has changed what the stage composes, the next call for `root`
    /// and `descent` resumes from what was left, and returns at once when
    /// nothing was. A prim whose build, admission or status read fails is
    /// left, with its subtree, for the read that asks for it to report.
    pub(crate) fn prefetch(&mut self, graph: &LayerView<'_>, root: &Path, descent: Descent) {
        let key = (root.clone(), descent);
        let stamp = self.prefetch_stamp();
        let mut level = match self.prefetching.at(stamp).get_mut(&key) {
            Some(left) if left.is_empty() => return,
            Some(left) => mem::take(left),
            None => self.child_paths(graph, root).unwrap_or_default(),
        };
        let cache = ar::CacheScope::current().unwrap_or_default();
        let mut waiting = Vec::new();
        while !level.is_empty() {
            let jobs: Vec<(&Path, CompositionContext, bool)> = level
                .iter()
                .filter(|path| self.unbuilt(path))
                .filter_map(|path| Some((path, self.parent_context(path)?, self.is_loaded(path))))
                .collect();
            let builds = Builds {
                layers: graph.shared(),
                fallbacks: &self.variant_fallbacks,
                scope: &cache,
            };
            let entries = self.store.entries();
            let ruled = !self.load_rules().is_empty();
            // TODO(perf): each job opens a scope on the shared cache; one per
            // worker for the whole level would do.
            let compose = |(path, context, load_payloads): &(&Path, CompositionContext, bool)| {
                let built = builds.compose(path, context, Seeds::of(entries, path), *load_payloads)?;
                let expansion = Expansion::read(&built, builds.layers, ruled, *load_payloads, descent);
                Ok((built, expansion))
            };
            let built: Vec<Result<_, QueryError>> = jobs.maybe_par_iter().map(compose).collect();
            self.tally.builds += jobs.len() as u64;
            // Admission runs here, in the level's order, on the calling
            // thread. Each build carries what it read off its prim, so
            // admitting it files its demands and caches its entry. What the
            // level caches is registered as one batch.
            self.store.reserve(jobs.len());
            self.store.defer_filing();
            // The children of each prim admitted with its expansion read.
            let mut expanded: HashMap<&Path, Vec<Token>, sdf::PathHasher> = HashMap::default();
            for ((path, context, _), built) in jobs.into_iter().zip(built) {
                let Ok((built, expansion)) = built else {
                    continue;
                };
                let pending_before = self.pending_loads.len();
                if self.admit(path, &context, pending_before, built).is_err() {
                    continue;
                }
                // Admitted and cached, the prim waits on no layer, and no
                // prefetched prim lies below an instance, where a prototype
                // would redirect it: its read is the cache's answer.
                if !self.is_indexed(path) {
                    waiting.push(path.clone());
                } else if let Some(expansion) = expansion {
                    let record = self.record_mut(path);
                    match expansion.status {
                        ExpansionStatus::Own(own) => record.own = Answer::Known(own),
                        ExpansionStatus::Populated(populated) => record.populated = Answer::Known(populated),
                    }
                    let children = match expansion.children {
                        Some(children) => {
                            self.store.set_child_names(path, children.as_slice().into());
                            children
                        }
                        None => Vec::new(),
                    };
                    expanded.insert(path, children);
                }
            }
            self.store.resume_filing();
            let mut next = Vec::new();
            for path in &level {
                if !self.is_indexed(path) {
                    continue;
                }
                // A prim built here was read where it was built; one cached
                // before, or whose read failed, is read here.
                if let Some(children) = expanded.remove(path) {
                    next.extend(child_paths_of(path, &self.filter_child_names(path, children)));
                    continue;
                }
                // A status read that demands a layer answers provisionally, so
                // the prim waits for the next pass to read it again. One that
                // reports a diagnostic is forgotten, with what it reported,
                // and its subtree left to the walk, which reports it in the
                // walk's own order.
                let pending_before = self.pending_loads.len();
                let reported = self.query_diagnostics.len();
                let children = match self.descends(graph, path, descent) {
                    Ok(true) => self.child_paths(graph, path).unwrap_or_default(),
                    _ => Vec::new(),
                };
                if self.query_diagnostics.len() > reported {
                    self.query_diagnostics.truncate(reported);
                    self.records.remove(path);
                    self.registered.remove(path);
                } else if self.awaits_load(pending_before) {
                    waiting.push(path.clone());
                } else {
                    next.extend(children);
                }
            }
            level = next;
        }
        let stamp = self.prefetch_stamp();
        self.prefetching.at(stamp).insert(key, waiting);
    }

    /// What a [`prefetch`](Self::prefetch) stops under: a change to the
    /// population or an evicted index moves it, and an edit that changes
    /// neither leaves what it composed as it was.
    fn prefetch_stamp(&self) -> (u64, u64) {
        (self.population_epoch, self.store.evictions())
    }

    /// Whether a walk pruning by `descent` reads the prims below the
    /// composed prim `path`, whose ancestors it descends below, reading as
    /// much of the prim's status as that walk does ([`Descent::status`]).
    fn descends(&mut self, graph: &LayerView<'_>, path: &Path, descent: Descent) -> Result<bool, QueryError> {
        let descends = match descent.status {
            true => self.own_status(graph, path)?.is_some_and(|own| own.descends(descent)),
            false => self.is_populated(graph, path)?,
        };
        Ok(descends && !self.is_instance(graph, path)?)
    }

    /// The paths of the child prims the stage holds below `path`.
    ///
    /// TODO(perf): a prefetch after any population change walks the stage
    /// from its root, and reads the status of every prim cached before the
    /// change again.
    fn child_paths(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Path>, QueryError> {
        Ok(child_paths_of(path, &self.populated_children(graph, path)?))
    }

    /// Ensures a path and all its ancestors are cached (built on the fly if needed).
    fn precache_path(&mut self, graph: &LayerView<'_>, path: &Path) {
        let to_build: Vec<Path> = path
            .ancestors_below_root()
            .take_while(|p| !self.is_indexed(p))
            .collect();
        for p in to_build.into_iter().rev() {
            let _ = self.ensure_index(graph, &p);
        }
    }

    /// Composes a prim's property names across its composition index, folding
    /// `propertyChildren` weakest-to-strongest (C++ `_ComposePrimPropertyNames`).
    ///
    /// Nodes are visited weakest first (the reverse of strength order), and
    /// within each node its contributing layers weakest first; each layer appends
    /// its not-yet-seen names in authored order, so a name keeps its weakest
    /// position. `propertyOrder` is not applied — USD value resolution ignores
    /// `reorder properties` — so composed property order follows authoring order
    /// alone. The recursive build already grafts inherit/specialize/reference
    /// targets with their subtrees, so this single structural walk covers class
    /// properties with no separate target rediscovery.
    fn composed_property_names(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        self.ensure_index(graph, path)?;

        let index = self.cached(path);
        let mut result: Vec<Token> = Vec::new();
        let mut seen: HashSet<Token> = HashSet::new();
        // `seen` dedups names in O(1) while `result` preserves the
        // weakest-position order.
        fold_property_children(index, graph, |name, _, _| {
            if seen.insert(name.clone()) {
                result.push(name.clone());
            }
        });
        Ok(result)
    }
}

/// Settlement: each prim the work set holds is composed again, or shown to be
/// gone, so the stacks its dropped index owned are held only while it needs
/// them (C++ `UsdStage::_RecomposePrims`, here bounded to the prims the cache
/// held).
impl IndexCache {
    /// Settles what the work set holds, parents first, in the current
    /// settlement round ([`begin_round`](Self::begin_round)).
    ///
    /// The restaled and rebuilt clip anchors' sets are refreshed last
    /// ([`refresh_clip_sources`](Self::refresh_clip_sources)).
    /// A retired prototype's descendants first move under the groups its
    /// surviving instances settle into. Then the work set composes ahead
    /// ([`speculate`](Self::speculate)), and each prim is decided by
    /// [`settle_prim`](Self::settle_prim): rebuilt, which settles it;
    /// excluded or absent, which retires it with its work subtree; or
    /// pending, which keeps it. An error composing a prim keeps it, with the
    /// layers its last composition used, and records the failure, which a
    /// later round tries again; one that failed in this round is not tried
    /// again in it. A busy store stops the pass, every prim it had not
    /// reached kept. A prim retired, or served from elsewhere, forgets its
    /// clip sets, which resolve afresh when it next composes; a rebuilt one
    /// keeps them until the refresh. A pass that ends with no retired
    /// prototype waiting forgets the retired roots, so a key that
    /// returns after it mints a fresh prototype.
    pub(crate) fn settle_pass(&mut self, graph: &LayerView<'_>) -> Result<(), QueryError> {
        self.transfer_prototypes(graph)?;
        // The work composes ahead of the walk below, which takes each build
        // where it composes the prim.
        let work = self.store.work();
        self.speculate(graph, &work);
        self.begin_walk();
        for path in work {
            // An ancestor's retirement took it already.
            if !self.store.is_unsettled(&path) {
                continue;
            }
            self.tally.visits += 1;
            let retried = self.store.is_retried(&path);
            self.active = self.store.owner_at(&path);
            let demands = self.pending_loads.len();
            let settled = self.settle_prim(graph, &path);
            self.note_demands(demands);
            match settled {
                // A prim served from elsewhere (an instance proxy reads its
                // prototype's index) settles here, its build not at its path.
                Ok(Settlement::Rebuilt) => {
                    if self.store.settle(&path) {
                        self.clip_cache.forget_prim(&path);
                    }
                    // A prim composed again tries the targets it names, as
                    // C++ opens a layer afresh at every index rebuild: one
                    // whose rebuild read a recorded failure drops again, once,
                    // for the stage to forget the failure and settle it anew.
                    if !retried {
                        // The prim drops again for the owner it settled for.
                        let previous = self.store.set_owner(self.active.or(self.store.owner()));
                        self.store.retry_failed(&path);
                        self.store.set_owner(previous);
                    }
                }
                Ok(Settlement::Excluded | Settlement::Absent) => {
                    for anchor in self.store.retire(&path) {
                        self.clip_cache.forget_prim(&anchor);
                    }
                    if !self.speculated.entries.is_empty() {
                        self.speculated.entries.remove_subtree(&path);
                    }
                    if let Some(waited) = &mut self.waited {
                        waited.entries.remove_subtree(&path);
                    }
                }
                Ok(Settlement::Pending) => {}
                Err(error) if error.is_busy() => {
                    self.end_walk();
                    return Err(error);
                }
                Err(error) => self.store.fail(&path, error.to_string()),
            }
        }
        self.end_walk();
        self.walk_pass(graph)?;
        // Every instance this pass registered has taken its root back, so a
        // root still retired has none, unless a transfer still waiting on a
        // load claims it later.
        //
        // TODO: an instance of a retired key that no settlement registers,
        // because nothing has queried it yet, finds its root forgotten: one
        // edit that removes `/A` and defines an unqueried `/Z` with the same
        // arcs leaves `/Z` on a fresh `/__Prototype_N`, and the retired root's
        // cached work and diagnostics are dropped
        // (`tests/stage.rs::prototype_late_instance`). C++ `Usd_InstanceCache`
        // keeps the root because `UsdStage` composes every prim within
        // `ProcessChanges`. Closing it needs a rule for when a key is
        // abandoned rather than not yet rediscovered, deciding identity
        // lifetime, diagnostic retention, invalidation and reclamation of the
        // parked work together.
        if !self.store.has_retired() {
            self.prototypes.forget_retired();
        }
        // The anchors this pass rebuilt refresh against their new indices.
        self.refresh_clip_sources(graph)
    }

    /// Begins a walk of a [`settle_pass`](Self::settle_pass), of its
    /// prototype transfers, its work set or a round of its walk work: what
    /// it caches is registered as one batch, and the builds that wait on a
    /// layer are recorded ([`waited`](Self::waited)).
    fn begin_walk(&mut self) {
        self.store.defer_filing();
        self.waited = Some(WalkTable::new(self.store.evictions()));
    }

    /// Ends a walk of a [`settle_pass`](Self::settle_pass): no owner is
    /// settling, the builds it did not take and those that waited are
    /// dropped, and what it cached is registered.
    fn end_walk(&mut self) {
        self.active = None;
        self.taken = sdf::PathSet::default();
        self.speculated = WalkTable::new(0);
        self.waited = None;
        self.store.resume_filing();
    }

    /// Registers each marked anchor's clip sets again as they resolve now
    /// ([`ClipCache::refresh`]). An anchor the work set holds keeps its
    /// registrations until it settles; one with no index that left the work
    /// set (retired) forgets them; one whose sets fail to resolve reads no
    /// clip, and keeps none. A busy store stops the pass, every anchor it had
    /// not reached kept.
    fn refresh_clip_sources(&mut self, graph: &LayerView<'_>) -> Result<(), QueryError> {
        // TODO(perf): a variable change marks every anchor its stack reaches,
        // whether or not a set there evaluates an expression.
        for anchor in self.clip_cache.stale() {
            if !self.store.is_indexed(&anchor) {
                match self.store.is_unsettled(&anchor) {
                    true => self.clip_cache.unmark(&anchor),
                    false => self.clip_cache.forget_prim(&anchor),
                }
                continue;
            }
            // The read that registers a set reports what resolving it found.
            let current = match self
                .cached(&anchor)
                .resolve_clip_sets(graph, &mut Diagnostics::default())
            {
                Ok(current) => current,
                Err(error) if error.is_busy() => return Err(error),
                Err(_) => Vec::new(),
            };
            self.clip_cache.refresh(graph, &anchor, &current);
        }
        Ok(())
    }

    /// Takes the walk work's steps ([`IndexStore::queue_walk`]), each for
    /// its owner, until none is left that can progress: a step that
    /// demanded a layer waits for the load, and one that failed waits for
    /// the next round. A busy store stops the pass, every walk kept.
    ///
    /// The prims of one round compose ahead of its steps
    /// ([`speculate`](Self::speculate)), and what the round caches is
    /// registered as one batch.
    fn walk_pass(&mut self, graph: &LayerView<'_>) -> Result<(), QueryError> {
        // Under temporary load rules nothing is walked: the walks queued
        // before them settle once the rules are restored. With complete
        // notices off, the walk work only claims namespaces.
        if self.private.is_some() || !self.store.is_complete() {
            return Ok(());
        }
        loop {
            let work = self.store.walk_work();
            self.speculate(graph, &work);
            self.begin_walk();
            let mut progressed = false;
            // TODO(rayon): a step's reads of its prim's population, instancing
            // and children run here, in the round's order, on the calling
            // thread.
            for path in work {
                let Some(item) = self.store.take_walk(&path) else {
                    continue;
                };
                self.active = Some(item.here.owner);
                let demands = self.pending_loads.len();
                let step = self.walk_step(graph, &path, item.below.is_some());
                self.note_demands(demands);
                self.active = None;
                match step {
                    Ok(Some(children)) => {
                        progressed = true;
                        if let Some(below) = item.below {
                            for child in children {
                                self.store.queue_walk(child, true, false, below.owner);
                            }
                        }
                    }
                    Ok(None) => self.store.return_walk(path, item, false),
                    Err(error) if error.is_busy() => {
                        self.store.return_walk(path, item, false);
                        self.end_walk();
                        return Err(error);
                    }
                    Err(_) => self.store.return_walk(path, item, true),
                }
            }
            self.end_walk();
            if !progressed || !self.pending_loads.is_empty() {
                return Ok(());
            }
        }
    }

    /// One step of the walk at `path`: registers the prim's prototype when
    /// it is an instance, whose subtree belongs to the prototype, and
    /// otherwise returns its populated children to walk, when `below`. A
    /// prim the population does not reach has none. `None` when the step
    /// demanded a layer not yet loaded, so its answer is provisional.
    fn walk_step(&mut self, graph: &LayerView<'_>, path: &Path, below: bool) -> Result<Option<Vec<Path>>, QueryError> {
        let pending_before = self.pending_loads.len();
        let children = if !self.is_populated(graph, path)? || self.prototype_of(graph, path)?.is_some() || !below {
            Vec::new()
        } else {
            let names = self.prim_children(graph, path)?;
            names.iter().filter_map(|name| path.append_child(name).ok()).collect()
        };
        if self.awaits_load(pending_before) {
            return Ok(None);
        }
        Ok(Some(children))
    }

    /// Stamps the demands raised since there were `before` of them with
    /// the active owner ([`Demand::owner`]), for the stage to report what
    /// loading their targets causes for.
    fn note_demands(&mut self, before: usize) {
        if let Some(owner) = self.active {
            for demand in &mut self.pending_loads[before..] {
                demand.owner = Some(owner);
            }
        }
    }

    /// Decides the work-set prim at `path`. Deciding it rebuilds its index,
    /// unless the prim is served from elsewhere (an instance proxy reads its
    /// prototype's index) or composes nothing.
    fn settle_prim(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Settlement, QueryError> {
        // Taken before the population decision, whose ancestors' composition
        // can demand a layer too.
        let pending_before = self.pending_loads.len();
        let settlement = if !self.population_reaches(graph, path)? {
            Settlement::Excluded
        } else if !self.has_spec(graph, path)? {
            Settlement::Absent
        } else {
            Settlement::Rebuilt
        };
        Ok(match self.provisional(path, pending_before) {
            true => Settlement::Pending,
            false => settlement,
        })
    }

    /// Moves each retired prototype's descendants' work under the groups the
    /// instances that shared it now belong to, once per group, or under an
    /// instance that left instancing, or retires it when no instance remains.
    /// An enclosing prototype moves first, so a nested instance is found under
    /// the group the enclosing one moved to. A prototype whose instances'
    /// decision is provisional, or failed, keeps its record for the next
    /// pass, and so do the prototypes nested in it. A failure is recorded
    /// on the prototype's work, and not tried again in this round; a busy store
    /// stops the transfers, every record not reached kept. The instances
    /// compose ahead of the transfers ([`speculate`](Self::speculate)), and
    /// what the transfers cache is registered as one batch.
    fn transfer_prototypes(&mut self, graph: &LayerView<'_>) -> Result<(), QueryError> {
        let round = self.store.round();
        let records = self.store.take_retired();
        if tf::par::is_parallel() {
            // The instances deciding where each record's work goes, with
            // their ancestors not cached, compose ahead of the transfers.
            let mut paths: Vec<Path> = records
                .iter()
                .flat_map(|record| &record.instances)
                .flat_map(|instance| {
                    instance
                        .ancestors_below_root()
                        .take_while(|path| !self.is_indexed(path))
                })
                .collect();
            paths.sort_unstable();
            paths.dedup();
            self.speculate(graph, &paths);
        }
        self.begin_walk();
        let order = nesting_order(&records);
        let mut records: Vec<Option<RetiredPrototype>> = records.into_iter().map(Some).collect();
        let mut moved = sdf::PathMap::default();
        let mut kept = sdf::PathSet::default();
        let mut busy = None;
        for at in order {
            let mut record = records[at].take().expect("the nesting order visits each record once");
            let enclosed_kept = record
                .instances
                .iter()
                .any(|instance| instance.root_prim().is_some_and(|root| kept.contains(&root)));
            let targets = if busy.is_some() || enclosed_kept || record.failed_in == Some(round) {
                None
            } else {
                self.active = record.owner;
                let demands = self.pending_loads.len();
                let targets = self.prototype_targets(graph, &record, &moved);
                self.note_demands(demands);
                self.active = None;
                match targets {
                    Ok(targets) => targets,
                    Err(error) if error.is_busy() => {
                        busy = Some(error);
                        None
                    }
                    Err(error) => {
                        self.store.fail_work(&record.root, &error.to_string());
                        record.failed_in = Some(round);
                        None
                    }
                }
            };
            if let Some(mut targets) = targets {
                // A root an instance took back is that prototype's again,
                // and keeps its work.
                if self.prototypes.is_root(&record.root) && !targets.contains(&record.root) {
                    targets.push(record.root.clone());
                }
                // The prototype's anchors leave with its work.
                for anchor in self.store.transfer_work(&record.root, &targets) {
                    self.clip_cache.forget_prim(&anchor);
                }
                moved.insert(record.root, targets);
            } else {
                // Kept with its instances where this pass's transfers placed
                // them: `moved` lasts one pass.
                record.instances = record
                    .instances
                    .iter()
                    .flat_map(|instance| translated(instance, &moved))
                    .collect();
                kept.insert(record.root.clone());
                self.store.retire_prototypes([record]);
            }
        }
        self.end_walk();
        busy.map_or(Ok(()), Err)
    }

    /// The groups `record`'s instances belong to now, as `moved` places
    /// them, each once: an instance's prototype, or the instance itself when
    /// it left instancing; an instance deleted or outside the population has
    /// none. `None` while some instance's decision is provisional.
    fn prototype_targets(
        &mut self,
        graph: &LayerView<'_>,
        record: &RetiredPrototype,
        moved: &sdf::PathMap<Vec<Path>>,
    ) -> Result<Option<Vec<Path>>, QueryError> {
        let mut targets = Vec::new();
        let mut provisional = false;
        for instance in record.instances.iter().flat_map(|instance| translated(instance, moved)) {
            let pending_before = self.pending_loads.len();
            let present = self.population_reaches(graph, &instance)? && self.has_spec(graph, &instance)?;
            let target = match present {
                false => None,
                true if self.is_instance(graph, &instance)? => self.prototype_of(graph, &instance)?,
                true => Some(instance.clone()),
            };
            provisional |= self.provisional(&instance, pending_before);
            targets.extend(target);
        }
        if provisional {
            return Ok(None);
        }
        targets.sort();
        targets.dedup();
        Ok(Some(targets))
    }
}

/// The cached indices and their dependency tables, the bulk of what the
/// cache holds, are freed off the thread that drops it.
impl Drop for IndexCache {
    fn drop(&mut self) {
        tf::drop_async(&mut self.store);
    }
}

/// Calls `visit` with each name a prim's contributing sites list in
/// `propertyChildren`, with the node and site listing it, weakest to strongest:
/// contributing nodes in reverse strength order and, within each, its
/// spec-authoring layers (its run, strongest first) reversed. Each site's
/// names come in authored order.
fn fold_property_children<'a>(
    index: &'a PrimIndex,
    graph: &LayerView<'_>,
    mut visit: impl FnMut(&Token, Node<'a>, &'a SpecSite),
) {
    let field = ChildrenKey::PropertyChildren.as_str();
    for (node, run) in index.spec_runs_weakest_first() {
        if node.is_inert() || node.is_culled() {
            continue;
        }
        for site in run.iter().rev() {
            let Ok(Some(value)) = graph.layer(site.layer).data().try_field(node.path(), field) else {
                continue;
            };
            if let Value::TokenVec(names) = value.as_ref() {
                for name in names {
                    visit(name, node, site);
                }
            }
        }
    }
}

/// The [`CompositionDiagnostic::InconsistentPropertyType`] conflicts among
/// `prim_path`'s property specs, by property in the order a second site is
/// found for it, then by site strongest first.
///
/// The first spec's kind (attribute vs relationship) is the defining type;
/// weaker specs of the other kind are inconsistent (C++
/// `PcpErrorInconsistentPropertyType`).
///
/// Reads the memoized prim spec stack as the candidate set: a property spec
/// requires its owning prim spec, so every layer that authors the property
/// also authors the prim spec the stack records. A property spec of one kind
/// and one of the other need two sites, so only the names more than one live
/// spec site lists can conflict. A site's names are its prim spec's
/// `propertyChildren`, which lists every property spec the prim owns, and a
/// name's specs are read only at the sites that list it. Inert and culled
/// nodes are skipped (matching the structural node walk); permission-denied
/// sites stay.
fn property_type_conflicts(layers: LayerRead<'_>, index: &PrimIndex, prim_path: &Path) -> Diagnostics {
    let mut conflicts = Diagnostics::default();
    if index.live_spec_sites().nth(1).is_none() {
        return conflicts;
    }
    let field = ChildrenKey::PropertyChildren.as_str();
    let lists: Vec<_> = index
        .live_spec_sites()
        .filter_map(|(site, node)| {
            let list = layers.layer(site.layer).data().try_field(node.path(), field).ok()??;
            Some((site, node, list))
        })
        .collect();
    if lists.len() < 2 {
        return conflicts;
    }
    // For each distinct name, the last site listing it and its position among
    // the contested names once a second site lists it.
    let mut slots: FxHashMap<&Token, usize> = FxHashMap::default();
    let mut names: Vec<(usize, Option<usize>)> = Vec::new();
    let mut contested: Vec<&Token> = Vec::new();
    // Each (site, name slot) listing, sites in strongest-first order.
    let mut listings: Vec<(usize, usize)> = Vec::new();
    for (site, (_, _, list)) in lists.iter().enumerate() {
        let Value::TokenVec(list) = list.as_ref() else {
            continue;
        };
        for name in list {
            let slot = *slots.entry(name).or_insert_with(|| {
                names.push((usize::MAX, None));
                names.len() - 1
            });
            let (last_site, at) = &mut names[slot];
            if *last_site == site {
                continue;
            }
            if *last_site != usize::MAX && at.is_none() {
                *at = Some(contested.len());
                contested.push(name);
            }
            *last_site = site;
            listings.push((site, slot));
        }
    }
    if contested.is_empty() {
        return conflicts;
    }
    let mut found: Vec<(DefiningKind, Vec<CompositionDiagnostic>)> =
        contested.iter().map(|_| Default::default()).collect();
    for &(site, slot) in &listings {
        let Some(at) = names[slot].1 else {
            continue;
        };
        let (spec_site, node, _) = &lists[site];
        let name = contested[at];
        let Ok(path) = node.path().append_property(name) else {
            continue;
        };
        let Some(spec_type) = layers.layer(spec_site.layer).data().spec_type(&path) else {
            continue;
        };
        let layer = layers.identifier(spec_site.layer);
        let (defining, reported) = &mut found[at];
        // `name` appended to the node's path, so it appends to `prim_path` too.
        let prop_path = || prim_path.append_property(name).unwrap_or_else(|_| path.clone());
        if let Some(conflict) = defining.admit(spec_type, layer, &path, prop_path, prim_path) {
            reported.push(conflict);
        }
    }
    for conflict in found.into_iter().flat_map(|(_, reported)| reported) {
        conflicts.report(conflict);
    }
    conflicts
}

/// The child names `index` composes, in order, and the names prohibited at
/// it, read from `layers`. `local` marks the instance-local nodes of an
/// instance prim, whose opinions it skips.
///
/// The composition graph is walked weakest-to-strongest. At each contributing
/// node, the relocates authored in that node's layer stack are applied to the
/// names contributed so far (`relocates::apply_child_relocates`) — a child renamed
/// within the same parent keeps the source's position, a child relocated to a
/// different parent is removed, and a child relocated in from elsewhere is
/// appended in the normative element order (spec §8.2) — and then the node's own `primChildren` /
/// `primOrder` compose over the running order (mirroring C++
/// `_ComposePrimChildNamesAtNode`). Every relocation source becomes a
/// prohibited name, removed from the final order.
///
/// Within a node, the contributing layers fold weakest-first: each appends
/// its not-yet-seen names in authored order, then its `primOrder` opinion
/// reshuffles the running list, so several sublayers can contribute partial
/// orderings. The recursive build already grafts inherit/specialize/reference
/// targets with their subtrees, so a single structural walk covers class
/// children.
fn compose_child_names(
    index: &PrimIndex,
    layers: LayerRead<'_>,
    local: Option<&[bool]>,
) -> (Vec<Token>, HashSet<Token>) {
    let has_relocates = layers.has_relocates();
    let mut name_order: Vec<Token> = Vec::new();
    let mut name_set: HashSet<Token> = HashSet::new();
    let mut prohibited: HashSet<Token> = HashSet::new();

    // Contributing nodes are walked in reverse strength order (weak-to-
    // strong) — the order in which C++ `_ComposePrimChildNames` finishes each
    // node, visiting every descendant before its ancestor. A non-contributing
    // node (inert or culled) is skipped (C++ `_ComposePrimChildNamesAtNode`'s
    // `CanContributeSpecs` guard): an inert relocate placeholder or salted-
    // earth source must not inject names or relocates at its site.
    let runs = index.spec_runs_weakest_first().filter(|(node, _)| {
        !(node.is_inert() || node.is_culled() || local.is_some_and(|local| local[node.id().idx()]))
    });

    for (node, run) in runs {
        // Apply this node's layer-stack relocates to the names contributed so
        // far, then compose the node's own children on top. A relocation
        // source is always a namespace child introduced by a composition arc
        // (a strictly weaker node), so by the time this node's relocates run
        // the source name is already in `name_order`; the relocates therefore
        // correctly run before this node's own `primChildren` fold.
        //
        // The pairs are chained within the node's layer stack
        // (`combined_relocates`, C++ `GetRelocatesSourceToTarget`): a same-
        // parent chain `A -> B`, `B -> C` resolves `A` straight to `C`, so the
        // intermediate `B` (a prohibited source) does not survive as the final
        // name. TODO(perf): `combined_relocates` rescans and re-allocates the
        // node's layer-stack relocates on every contributing node (here and in
        // the indexer's arc-map fold), gated on `has_relocates`. Precompute it
        // once per distinct ambient, keyed by `LayerStackId` on the composed
        // stack instance, so this becomes a lookup (C++ caches these on
        // `PcpLayerStack`).
        if has_relocates {
            let pairs = layers.combined_relocates(node.layer_stack_id());
            apply_child_relocates(node.path(), &pairs, &mut name_order, &mut name_set, &mut prohibited);
        }
        // The layers that author the prim fold weakest-first; the run is
        // strongest-first, so it is reversed here.
        for site in run.iter().rev() {
            let layer_data = layers.layer(site.layer).data();
            append_unseen_names(
                layer_data,
                node.path(),
                ChildrenKey::PrimChildren,
                &mut name_order,
                &mut name_set,
            );
            if let Ok(Some(order)) = layer_data.try_field(node.path(), FieldKey::PrimOrder.as_str())
                && let Value::TokenVec(order) = order.as_ref()
            {
                sdf::apply_ordering(&mut name_order, order);
            }
        }
    }

    // Names relocated away cannot reappear here (C++ removes the prohibited
    // set from the composed order after the walk).
    if !prohibited.is_empty() {
        name_order.retain(|name| !prohibited.contains(name));
    }
    (name_order, prohibited)
}

/// Appends a layer's not-yet-seen `field` children to `order` in authored
/// order, recording each in `seen`. A name already present keeps its weaker
/// position. The prim-name fold's append step ([`compose_child_names`], C++
/// `PcpComposeSiteChildNames`).
fn append_unseen_names(
    layer: &dyn sdf::AbstractData,
    path: &Path,
    field: ChildrenKey,
    order: &mut Vec<Token>,
    seen: &mut HashSet<Token>,
) {
    if let Ok(Some(names)) = layer.try_field(path, field.as_str())
        && let Value::TokenVec(names) = names.as_ref()
    {
        for name in names {
            if seen.insert(name.clone()) {
                order.push(name.clone());
            }
        }
    }
}

/// A class-node target that translates, gathered by
/// [`IndexCache::compute_instance_targets`] for the cross-prim instance check.
struct InstanceCandidate {
    /// The authored target, in the authoring (class) node's namespace.
    target: Path,
    /// The owning property, in the authoring node's namespace.
    property: Path,
    /// The target translated to the root namespace (C++
    /// `PcpTranslatePathFromNodeToRoot`).
    translated: Path,
    /// The class node's layer-stack layers, for the cross-prim instance check.
    class_layers: Vec<LayerId>,
    /// The class path, in the node's namespace (the inherit's introduction path).
    class_path: Path,
}

/// Whether `index` (a composed target prim) inherits the class at `class_path`
/// from the same `class_layers` layer stack (C++
/// `_TargetInClassAndTargetsInstance`'s node scan): the target names an instance
/// of the class.
fn target_prim_inherits_class(
    index: &PrimIndex,
    graph: &LayerGraph,
    class_layers: &[LayerId],
    class_path: &Path,
) -> bool {
    index.all_nodes().any(|n| {
        n.arc() == ArcType::Inherit
            && graph
                .layer_stack(n.layer_stack_id())
                .iter()
                .map(|(l, _)| *l)
                .eq(class_layers.iter().copied())
            && n.path().has_prefix(class_path)
    })
}

/// The paths of the children `names` names below `path`.
fn child_paths_of(path: &Path, names: &[Token]) -> Vec<Path> {
    names.iter().filter_map(|name| path.append_child(name).ok()).collect()
}

/// Whether `payload` names a target, by asset path or prim path.
fn payload_has_target(payload: &sdf::Payload) -> bool {
    !payload.asset_path.is_empty() || !payload.prim_path.is_empty()
}

/// A prim's own `active`, from the field `read` resolves: `true` when none
/// is authored, and for a prototype root, which reads no opinions.
fn read_active(
    prototype: bool,
    read: &mut impl FnMut(&str) -> Result<Option<Value>, QueryError>,
) -> Result<bool, QueryError> {
    if prototype {
        return Ok(true);
    }
    match read(FieldKey::Active.as_str())? {
        Some(value) => Ok(bool::try_from(value)?),
        None => Ok(true),
    }
}

/// Whether a non-empty `payload` opinion composes at a prim's own sites,
/// from the field `read` resolves. A prototype root reads no opinions and
/// has none.
fn read_has_payload(
    prototype: bool,
    read: &mut impl FnMut(&str) -> Result<Option<Value>, QueryError>,
) -> Result<bool, QueryError> {
    if prototype {
        return Ok(false);
    }
    Ok(match read(FieldKey::Payload.as_str())? {
        Some(Value::Payload(payload)) => payload_has_target(&payload),
        Some(Value::PayloadListOp(op)) => op.reduced().flatten().iter().any(payload_has_target),
        _ => false,
    })
}

/// What settling one work-set prim decided.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Settlement {
    /// The prim composes, so its index is rebuilt.
    Rebuilt,
    /// The population does not reach the prim: the mask hides it, or its
    /// parent is not populated.
    Excluded,
    /// The prim composes nothing.
    Absent,
    /// The decision demanded a layer not yet loaded, so it is provisional,
    /// whichever way it went.
    Pending,
}

/// The order to transfer `records` in: each after every record whose root
/// encloses one of its instances. A prototype root is a root prim, so an
/// instance's enclosing record is the one rooted at its root prim.
fn nesting_order(records: &[RetiredPrototype]) -> Vec<usize> {
    let by_root: HashMap<&Path, usize, sdf::PathHasher> = records
        .iter()
        .enumerate()
        .map(|(at, record)| (&record.root, at))
        .collect();
    let mut waits = vec![0_usize; records.len()];
    let mut enclosed: Vec<Vec<usize>> = vec![Vec::new(); records.len()];
    for (at, record) in records.iter().enumerate() {
        let outer: HashSet<usize> = record
            .instances
            .iter()
            .filter_map(|instance| by_root.get(&instance.root_prim()?).copied())
            .filter(|&outer| outer != at)
            .collect();
        waits[at] = outer.len();
        for outer in outer {
            enclosed[outer].push(at);
        }
    }
    let mut order: Vec<usize> = (0..records.len()).filter(|&at| waits[at] == 0).collect();
    let mut next = 0;
    while let Some(&at) = order.get(next) {
        next += 1;
        for &inner in &enclosed[at] {
            waits[inner] -= 1;
            if waits[inner] == 0 {
                order.push(inner);
            }
        }
    }
    debug_assert_eq!(order.len(), records.len(), "prototype nesting is acyclic");
    // A record still waiting, which acyclic nesting rules out, goes last.
    order.extend((0..records.len()).filter(|&at| waits[at] > 0));
    order
}

/// `instance` as the transfers in `moved` place it: under each group its
/// enclosing prototype moved to, or itself when no enclosing one moved.
fn translated(instance: &Path, moved: &sdf::PathMap<Vec<Path>>) -> Vec<Path> {
    let enclosing = instance.root_prim().and_then(|root| Some((moved.get(&root)?, root)));
    match enclosing {
        Some((targets, root)) => targets
            .iter()
            .filter_map(|target| instance.replace_prefix(&root, target))
            .collect(),
        None => vec![instance.clone()],
    }
}

/// The context the children of `path`, composed as `index` under
/// `parent_ctx`, inherit. A nested instance re-arms the depth to its own
/// (deeper) level, so an inner instance's descendants drop opinions above
/// its instanceable arc rather than the outer instance's.
fn child_context(
    index: &PrimIndex,
    path: &Path,
    parent_ctx: &CompositionContext,
    is_instance: bool,
) -> CompositionContext {
    let mut context = index.context_for_children(parent_ctx);
    context.instance_depth = if is_instance {
        Some(path.prim_element_count() as u16)
    } else {
        parent_ctx.instance_depth
    };
    context
}

/// An entry for [`IndexCache::compose_unculled`]'s private table: `index`
/// with `context`, and none of the state a cached entry accumulates.
fn unculled_entry(index: PrimIndex, context: CompositionContext) -> PrimEntry {
    PrimEntry {
        index,
        context,
        errors: Diagnostics::default(),
        property_errors: Diagnostics::default(),
        resolved_targets: HashMap::new(),
        children: None,
        instanceable: None,
        revision: PrimRevision::placeholder(),
        built: PrimRevision::placeholder(),
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::Arc;

    use crate::Result;

    use super::super::{Changes, ExpressionContext, LayerChanges, Requested};
    use super::*;
    use crate::pcp::prim_graph::RelocateKind;

    impl<T> Gated<T> {
        /// The answer of a query that asked with no declaration and was not
        /// gated on one.
        fn answer(self) -> T {
            match self {
                Gated::Answer(answer) => answer,
                Gated::NeedsDeclaration { .. } => panic!("the answer needs a declaration"),
            }
        }
    }

    fn manifest_dir() -> String {
        std::env::var("CARGO_MANIFEST_DIR").unwrap()
    }

    /// Projects a spec stack onto the `(layer, path)` pairs these tests compare.
    fn sites(stack: Vec<SpecSiteRecord>) -> Vec<(String, Path)> {
        stack
            .into_iter()
            .map(|site| (site.layer.identifier().to_owned(), site.path))
            .collect()
    }

    /// Builds a stack with the root and the full transitive closure of its
    /// sublayers, references, and payloads collected in, so composition can
    /// resolve them directly without the stage's on-demand load loop (clip
    /// layers are still opened lazily by the cache).
    fn collected_stack(path: &str) -> (LayerGraph, IndexCache) {
        let registry = sdf::LayerRegistry::default();
        let layers = sdf::layer_registry::tests::collect_with_arcs(&registry, path).expect("collect layers");
        let graph = LayerGraph::from_layers(layers, 0, registry);
        (graph, fresh_cache())
    }

    /// Parses in-memory USDA text into a single `root.usda` layer.
    fn parse_layer(text: &str) -> sdf::Layer {
        parse_named_layer("root.usda", text)
    }

    /// Parses in-memory USDA text into a layer with the given identifier, so a
    /// test can build a multi-layer stack whose `subLayers` resolve by name.
    fn parse_named_layer(identifier: &str, text: &str) -> sdf::Layer {
        sdf::Layer::new(identifier, Box::new(sdf::usda::parse(text).expect("parse usda")))
    }

    /// Builds a one-layer graph + cache from in-memory USDA text, for
    /// composition cases that need no on-disk asset.
    fn in_memory_stack(text: &str) -> (LayerGraph, IndexCache) {
        let graph = LayerGraph::from_layers(vec![parse_layer(text)], 0, sdf::LayerRegistry::default());
        (graph, fresh_cache())
    }

    /// The blast radius of a value edit, pinned against a synthetic
    /// reference-heavy graph.
    ///
    /// Editing `/Source/Inner.x` restales the prims that actually read it — the
    /// authored prim and each referrer's copy — and leaves the rest of the cache
    /// standing, the referrer roots included: each reads `/Source` as an
    /// ancestor site, and the translated reach names the descendant that
    /// composes the edit rather than sweeping the root's whole subtree.
    #[test]
    fn value_edit_restale_radius() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(
            r#"#usda 1.0

def "Source"
{
    def "Inner"
    {
        double x = 1
    }
}

def "RefA" (
    references = </Source>
)
{
}

def "RefB" (
    references = </Source>
)
{
}

def "Unrelated"
{
    def "Deep"
    {
        double y = 2
    }
}
"#,
        );
        for path in [
            "/Source",
            "/Source/Inner",
            "/RefA",
            "/RefA/Inner",
            "/RefB",
            "/RefB/Inner",
            "/Unrelated",
            "/Unrelated/Deep",
        ] {
            cache.ensure_index(&graph.read_view(), &sdf::path(path)?)?;
        }
        let before: sdf::PathMap<_> = cache.prim_revisions().into_iter().collect();

        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&sdf::path("/Source/Inner.x")?)
            .note(FieldKey::Default.as_str(), sdf::FieldChange::Value);
        let mut changes = Changes::new();
        let layer = graph.all_ids()[0];
        changes.did_change(&cache, &graph, &[crate::pcp::LayerChanges::plain(layer, &cl)]);
        changes.apply(&mut cache, &mut graph);

        let mut restaled: Vec<String> = cache
            .prim_revisions()
            .into_iter()
            .filter(|(path, revision)| before.get(path) != Some(revision))
            .map(|(path, _)| path.to_string())
            .collect();
        restaled.sort();
        assert_eq!(
            restaled,
            ["/RefA/Inner", "/RefB/Inner", "/Source/Inner"],
            "only the prims that compose the edited site may be restaled"
        );
        // Named on their own: each referrer *root* reads `/Source` as an
        // ancestor site, and translating that reach is what keeps its own
        // composition — which the edit leaves alone — out of the radius.
        let after: sdf::PathMap<_> = cache.prim_revisions().into_iter().collect();
        for root in ["/RefA", "/RefB"] {
            let path = sdf::path(root)?;
            assert_eq!(
                after.get(&path),
                before.get(&path),
                "{root} composes nothing the edit moved, so it keeps its revision"
            );
        }
        Ok(())
    }

    /// `ensure_index` with the demand drain the stage's load barrier
    /// provides: a build that demands a layer is run again once the demand is
    /// answered, until a pass demands nothing new. A demand for an asset no
    /// fixture holds is answered by recording it unresolved, which the next
    /// build reports.
    fn settled_index(graph: &mut LayerGraph, cache: &mut IndexCache, path: &Path) -> Result<()> {
        loop {
            cache.ensure_index(&graph.read_view(), path)?;
            let mut pending = Vec::new();
            cache.swap_pending_loads(&mut pending);
            if !graph.intern_demanded(&pending) {
                return Ok(());
            }
        }
    }

    /// `value_at` with the demand drain the stage's load barrier provides: a
    /// first-touch `(target, context)` pair leaves a [`Demand`] for its
    /// not-yet-interned stack, so mint and retry until a pass demands nothing
    /// new (the fixtures load every layer up front, so a demand only ever needs
    /// interning).
    fn settled_value_at(graph: &mut LayerGraph, cache: &mut IndexCache, path: &Path, time: f64) -> Result<TimedValue> {
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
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

    /// Run `f` as one atomic transaction on `layer` and return the recorded change
    /// list, the test-side spelling of an [`sdf::Layer`] edit. Captures the record
    /// the way any observer would — through an `after_commit` sink — since `edit`
    /// itself returns only whether anything changed.
    fn edit_layer(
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
    fn single_layer_stack(path: &str) -> (LayerGraph, IndexCache) {
        let registry = sdf::LayerRegistry::default();
        let id = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), None, path);
        let layer = registry
            .open_layer(&id, ar::ResolverContext::empty())
            .expect("open root")
            .expect("root resolves");
        let graph = LayerGraph::from_layers(vec![layer], 0, registry);
        (graph, fresh_cache())
    }

    /// A prim inheriting its own grand-descendant (`/A` inherits `/A/B/C`) is a
    /// cycle whose arc is dropped, and composing `/A` leaves `/A/B/C` to be
    /// seeded from its own ancestors. `/A/B` references `</Lib/Ref>`, so
    /// `/A/B/C` exposes the reference's `mark` property.
    #[test]
    fn grandchild_inherit_target_seeds_ancestors() -> Result<()> {
        let text = r#"#usda 1.0
def "Lib" {
    def "Ref" {
        def "C" { custom string mark = "from-ref" }
    }
}
def "A" (
    inherits = </A/B/C>
)
{
    def "B" (
        references = </Lib/Ref>
    )
    {
    }
}
"#;
        let (graph, mut cache) = in_memory_stack(text);
        // /A composes first, with its dropped arc to /A/B/C.
        cache.ensure_index(&graph.read_view(), &sdf::path("/A")?)?;
        assert!(
            cache
                .prim_properties(&graph.read_view(), &sdf::path("/A/B/C")?)?
                .iter()
                .any(|t| t.as_str() == "mark"),
            "/A/B/C must inherit the reference's `mark` via /A/B once /A is composed"
        );
        Ok(())
    }

    /// A child reachable only through a chain of local-class inherits composes
    /// its own inherited grandchildren: `SymArmRig` inherits `_Class_ArmRig`
    /// (whose `ArmRegion` over inherits `Body/_class_Region`), so
    /// `SymArmRig/ArmRegion` must expose `Region`.
    #[test]
    fn inherited_child_chain_composes() -> Result<()> {
        let root = format!(
            "{}vendor/core-spec-supplemental-release_dec2025/composition/tests/assets/\
             TrickyLocalClassHierarchyWithRelocates_root/usda/root.usd",
            env!("CARGO_WORKSPACE_DIR")
        );
        let (graph, mut cache) = collected_stack(&root);
        let arm_region = sdf::path("/C_1/ArmsRig/SymArmRig/ArmRegion")?;
        assert!(
            cache
                .prim_children(&graph.read_view(), &arm_region)?
                .iter()
                .any(|t| t.as_str() == "Region"),
            "deep local-class inherit chain must surface the inherited grandchild"
        );
        Ok(())
    }

    /// Child names fold weakest-to-strongest, reapplying each layer's
    /// `primOrder` as it merges. `sub.usda` (weaker) authors `a b c` reordered
    /// to `c b a`; `root.usda` (stronger) adds `d` and reorders `a d`. The fold
    /// yields `[c, b, a, d]` — a strongest-`primOrder`-wins union would instead
    /// give `[a, d, b, c]`.
    #[test]
    fn child_names_fold_weak_to_strong() -> Result<()> {
        let root = format!("{}/fixtures/child_order_fold/root.usda", manifest_dir());
        let (graph, mut cache) = collected_stack(&root);
        let children = cache.prim_children(&graph.read_view(), &sdf::path("/P")?)?;
        assert_eq!(
            children.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
            ["c", "b", "a", "d"]
        );
        Ok(())
    }

    /// A relocated prim's index carries relocate nodes (tagged
    /// `RELOCATE_SOURCE`) whose grafted source subtree forms a consistent
    /// tree: every stored parent link is mirrored by the parent's child list.
    #[test]
    fn relocate_nodes_form_subtree() -> Result<()> {
        use super::super::prim_graph::NodeFlags;

        let root = format!(
            "{}vendor/core-spec-supplemental-release_dec2025/composition/tests/assets/\
             BasicRelocateToAnimInterface_root/usda/root.usd",
            env!("CARGO_WORKSPACE_DIR")
        );
        let (graph, mut cache) = collected_stack(&root);
        let path = sdf::path("/Model/Anim/Path")?;
        cache.ensure_index(&graph.read_view(), &path)?;
        let index = cache.cached(&path);

        // The relocate source node is composed inert (salted earth, C++
        // `rootNodeShouldContributeSpecs == false`): its own site contributes
        // nothing — its ancestral children carry the relocated opinions — so it
        // is retained in the arena but skipped by `nodes`/`all_nodes`.
        assert!(
            index.arena().any(|n| n.flags().contains(NodeFlags::RELOCATE_SOURCE)),
            "relocated prim has a relocate source node"
        );
        for node in index.all_nodes() {
            let id = node.id();
            if let Some(parent) = node.parent() {
                assert!(
                    index.children(parent).any(|child| child == id),
                    "relocate node {id:?} parent {parent:?} missing it as a child"
                );
            }
        }
        Ok(())
    }

    /// A relocate source spanning several sublayers keeps every member in the
    /// per-site relocate node — the weaker sublayer opinion must not be lost.
    /// `/World/Src` (authored in both `root.usda` and `sub.usda`) relocates to
    /// `/World/Dst`, whose relocate node must carry both layers.
    #[test]
    fn relocate_source_spans_sublayers() -> Result<()> {
        use super::super::prim_graph::NodeFlags;

        let root = format!("{}/fixtures/relocate_multilayer/root.usda", manifest_dir());
        let (graph, mut cache) = collected_stack(&root);
        let path = sdf::path("/World/Dst")?;
        cache.ensure_index(&graph.read_view(), &path)?;
        let index = cache.cached(&path);

        // The relocate source node is composed inert (salted earth), so it is
        // retained in the arena but skipped by `nodes`/`all_nodes`.
        let relocate = index
            .arena()
            .find(|n| n.flags().contains(NodeFlags::RELOCATE_SOURCE))
            .expect("relocated prim has a relocate source node");
        let layers: Vec<LayerId> = graph
            .layer_stack(relocate.layer_stack_id())
            .iter()
            .map(|&(li, _)| li)
            .collect();
        let expected: Vec<LayerId> = graph.root_layer_stack().iter().map(|&(id, _)| id).collect();
        assert_eq!(
            layers, expected,
            "relocate node folds both authoring sublayers, strongest first"
        );
        Ok(())
    }

    /// The dependency nodes an index registers at a site, collected — the tests'
    /// view of [`PrimIndex::dependency_nodes_at`], which appends into a caller's
    /// buffer so a change round can reuse one.
    fn nodes_at_site(
        index: &PrimIndex,
        prim: &Path,
        layer: LayerId,
        site: &Path,
        graph: &LayerView<'_>,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        index.dependency_nodes_at(prim, layer, site, graph, &mut out);
        out
    }

    /// A root prim whose reference declares the same property with the other
    /// spec kind, so composing it reports one `InconsistentPropertyType`.
    const CONFLICT_ROOT: &str =
        "#usda 1.0\ndef \"P\" (\n    references = @model.usd@</R>\n)\n{\n    double x = 1.0\n}\n";

    /// The property-type conflict is detected once at index build and again by
    /// every `property_stack` query — the walk that produces the stack produces
    /// it — so the diagnostic must be reported once however many times it is
    /// detected.
    #[test]
    fn repeat_stack_reports_once() -> Result<()> {
        let (graph, mut cache) = two_layer_stack(CONFLICT_ROOT, "#usda 1.0\ndef \"R\" {\n    add rel x\n}\n");
        let prop = sdf::path("/P.x")?;
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;
        let after_build = conflict_count(&cache);
        assert_eq!(after_build, 1, "the build pass detects it once");

        for _ in 0..3 {
            cache.property_stack(&graph.read_view(), &prop, None)?;
            assert_eq!(
                conflict_count(&cache),
                1,
                "a repeated stack query re-detects the same conflict, which says nothing new"
            );
        }
        Ok(())
    }

    /// Identity is the whole diagnostic, not the property it names: one property
    /// with a defining attribute and two conflicting relationship specs in
    /// different layers yields two diagnostics that share a variant and a
    /// property path.
    #[test]
    fn distinct_conflicts_survive() -> Result<()> {
        let root = "#usda 1.0\n(\n    subLayers = [@mid.usd@]\n)\ndef \"P\" (\n    references = @ref.usd@</R>\n) {\n    custom double x = 1\n}\n";
        let graph = LayerGraph::from_layers(
            vec![
                parse_named_layer("root.usd", root),
                parse_named_layer("mid.usd", "#usda 1.0\nover \"P\" {\n    add rel x\n}\n"),
                parse_named_layer("ref.usd", "#usda 1.0\ndef \"R\" {\n    add rel x\n}\n"),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let mut cache = fresh_cache();
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;
        cache.property_stack(&graph.read_view(), &sdf::path("/P.x")?, None)?;

        assert_eq!(
            conflict_count(&cache),
            2,
            "two conflicting specs are two failures, however alike, got {:?}",
            cache.composition_errors().iter().collect::<Vec<_>>()
        );
        Ok(())
    }

    /// Two sublayers that author a property at the same node in different
    /// kinds conflict, and a third site of the weaker kind conflicts too.
    #[test]
    fn conflicts_within_stack() -> Result<()> {
        let root = "#usda 1.0\n(\n    subLayers = [@mid.usd@]\n)\ndef \"P\" (\n    references = @ref.usd@</R>\n) {\n    custom double x = 1\n}\n";
        let graph = LayerGraph::from_layers(
            vec![
                parse_named_layer("root.usd", root),
                parse_named_layer("mid.usd", "#usda 1.0\nover \"P\" {\n    add rel x\n}\n"),
                parse_named_layer("ref.usd", "#usda 1.0\ndef \"R\" {\n    add rel x\n}\n"),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let mut cache = fresh_cache();
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;

        let found: Vec<_> = cache
            .composition_errors()
            .iter()
            .filter_map(|e| match e {
                CompositionDiagnostic::InconsistentPropertyType {
                    property,
                    conflicting_layer,
                    conflicting_path,
                    ..
                } => Some((
                    property.to_string(),
                    conflicting_layer.clone(),
                    conflicting_path.to_string(),
                )),
                _ => None,
            })
            .collect();
        assert_eq!(found.len(), 2);
        assert_eq!((found[0].0.as_str(), found[0].2.as_str()), ("/P.x", "/P.x"));
        assert!(found[0].1.ends_with("mid.usd"));
        assert_eq!((found[1].0.as_str(), found[1].2.as_str()), ("/P.x", "/R.x"));
        Ok(())
    }

    /// The prim build reports each conflict once, from the sites that list the
    /// property. `/P.x` is listed by `mid.usd` and the reference, `/P.y` by
    /// `root.usd` and the reference, and the reference lists `x` first, so
    /// `x`'s conflict reads first.
    #[test]
    fn conflicts_by_listing_sites() -> Result<()> {
        let root = "#usda 1.0\n(\n    subLayers = [@mid.usd@]\n)\ndef \"P\" (\n    references = @ref.usd@</R>\n) {\n    custom double y = 1\n}\n";
        let reference = "#usda 1.0\ndef \"R\" {\n    custom double x = 1\n    add rel y\n}\n";
        let graph = LayerGraph::from_layers(
            vec![
                parse_named_layer("root.usd", root),
                parse_named_layer("mid.usd", "#usda 1.0\nover \"P\" {\n    add rel x\n}\n"),
                parse_named_layer("ref.usd", reference),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let mut cache = fresh_cache();
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;

        let found: Vec<_> = cache
            .composition_errors()
            .iter()
            .filter_map(|e| match e {
                CompositionDiagnostic::InconsistentPropertyType {
                    property,
                    defining_is_attribute,
                    conflicting_path,
                    ..
                } => Some((
                    property.to_string(),
                    *defining_is_attribute,
                    conflicting_path.to_string(),
                )),
                _ => None,
            })
            .collect();
        assert_eq!(
            found,
            [
                ("/P.x".to_string(), false, "/R.x".to_string()),
                ("/P.y".to_string(), true, "/R.y".to_string()),
            ]
        );
        Ok(())
    }

    /// A build-detected conflict lives as long as the index that produced it.
    /// The change round retires the transient query channel and leaves `/P`'s
    /// index warm, so the conflict must still read — once — without anyone
    /// asking for a property stack again.
    #[test]
    fn conflict_survives_edit() -> Result<()> {
        let (mut graph, mut cache) = two_layer_stack(CONFLICT_ROOT, "#usda 1.0\ndef \"R\" {\n    add rel x\n}\n");
        let prop = sdf::path("/P.x")?;
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;
        cache.property_stack(&graph.read_view(), &prop, None)?;
        assert_eq!(conflict_count(&cache), 1);

        // A value edit on an unrelated prim: the round retires the query
        // channel and leaves `/P`'s index standing.
        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&sdf::path("/P.other")?)
            .note(FieldKey::Default.as_str(), sdf::FieldChange::Value);
        let mut changes = Changes::new();
        let layer = graph.all_ids()[0];
        changes.did_change(&cache, &graph, &[crate::pcp::LayerChanges::plain(layer, &cl)]);
        changes.apply(&mut cache, &mut graph);
        assert!(cache.is_indexed(&sdf::path("/P")?), "the index must stay warm");
        assert_eq!(conflict_count(&cache), 1, "the entry still holds it");

        cache.property_stack(&graph.read_view(), &prop, None)?;
        assert_eq!(conflict_count(&cache), 1, "and the query's own copy folds in");
        Ok(())
    }

    /// A conflict the edit fixed must stop reporting. Removing the conflicting
    /// relationship spec leaves `/P`'s graph — and so its index — standing, so
    /// nothing drops the entry; the property-derived diagnostics are refreshed
    /// because the composed property set is what moved.
    #[test]
    fn conflict_clears_on_removal() -> Result<()> {
        let (mut graph, mut cache) = two_layer_stack(
            CONFLICT_ROOT,
            "#usda 1.0
def \"R\" {
    add rel x
}
",
        );
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;
        assert_eq!(conflict_count(&cache), 1);

        let model = graph.all_ids()[1];
        let cl = edit_layer(graph.handle(model), |e| {
            e.data_mut().erase_spec(&sdf::path("/R.x").unwrap());
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(model, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert!(cache.is_indexed(&sdf::path("/P")?), "the index must stay warm");
        assert_eq!(conflict_count(&cache), 0, "the conflicting spec is gone");
        Ok(())
    }

    /// The same seam in the other direction: authoring a conflicting spec onto a
    /// warm index reports the conflict without waiting for a rebuild or a query.
    #[test]
    fn conflict_appears_on_add() -> Result<()> {
        let (mut graph, mut cache) = two_layer_stack(
            CONFLICT_ROOT,
            "#usda 1.0
def \"R\" {
}
",
        );
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;
        assert_eq!(conflict_count(&cache), 0, "nothing conflicts yet");

        let model = graph.all_ids()[1];
        let cl = edit_layer(graph.handle(model), |e| {
            sdf::RelationshipSpec::new(e.data_mut(), "/R.x", sdf::Variability::Varying, false)?;
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(model, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert_eq!(
            conflict_count(&cache),
            1,
            "the new spec conflicts with the root's attribute"
        );
        Ok(())
    }

    /// A spec authored through the raw data calls conflicts like any other once
    /// its prim lists it in `propertyChildren`.
    #[test]
    fn conflict_from_raw_spec() -> Result<()> {
        let (mut graph, mut cache) = two_layer_stack(
            CONFLICT_ROOT,
            "#usda 1.0
def \"R\" {
}
",
        );
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;
        assert_eq!(conflict_count(&cache), 0, "nothing conflicts yet");

        let model = graph.all_ids()[1];
        let cl = edit_layer(graph.handle(model), |e| {
            let data = e.data_mut();
            data.create_spec(sdf::path("/R.x").unwrap(), sdf::SpecType::Relationship);
            data.set_field(
                &sdf::path("/R").unwrap(),
                ChildrenKey::PropertyChildren.as_str(),
                Value::TokenVec(vec![Token::from("x")]),
            );
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(model, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert_eq!(conflict_count(&cache), 1, "the listed raw spec conflicts");
        Ok(())
    }

    /// A spec authored through the raw data calls in one edit and listed in
    /// `propertyChildren` in the next conflicts on a warm index once it is
    /// listed.
    #[test]
    fn conflict_on_listing() -> Result<()> {
        let (mut graph, mut cache) = two_layer_stack(
            CONFLICT_ROOT,
            "#usda 1.0
def \"R\" {
}
",
        );
        cache.ensure_index(&graph.read_view(), &sdf::path("/P")?)?;

        let model = graph.all_ids()[1];
        let cl = edit_layer(graph.handle(model), |e| {
            e.data_mut()
                .create_spec(sdf::path("/R.x").unwrap(), sdf::SpecType::Relationship);
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(model, &cl)]);
        changes.apply(&mut cache, &mut graph);
        assert_eq!(conflict_count(&cache), 0, "no prim lists the spec yet");

        let cl = edit_layer(graph.handle(model), |e| {
            e.data_mut().set_field(
                &sdf::path("/R").unwrap(),
                ChildrenKey::PropertyChildren.as_str(),
                Value::TokenVec(vec![Token::from("x")]),
            );
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(model, &cl)]);
        changes.apply(&mut cache, &mut graph);
        assert!(cache.is_indexed(&sdf::path("/P")?), "the index must stay warm");
        assert_eq!(conflict_count(&cache), 1, "the listed spec conflicts");
        Ok(())
    }

    /// How many inconsistent-property-type diagnostics the cache currently
    /// reports.
    fn conflict_count(cache: &IndexCache) -> usize {
        cache
            .composition_errors()
            .iter()
            .filter(|e| matches!(e, CompositionDiagnostic::InconsistentPropertyType { .. }))
            .count()
    }

    /// The other repeatable producer: a target read through an *instance proxy*
    /// is never memoized — the proxy maps results back per instance — so every
    /// call re-resolves and re-derives the same diagnostic.
    ///
    /// `/Model/Child.r` targets a prim outside the referenced scope, which
    /// cannot translate through the arc, and `/Inst` is instanceable, so the
    /// read goes through the proxy path on each call.
    #[test]
    fn proxy_targets_report_once() -> Result<()> {
        let (graph, mut cache) = two_layer_stack(
            "#usda 1.0
def \"Inst\" (
    instanceable = true
    references = @model.usd@</Model>
) {}
",
            "#usda 1.0
def \"Outside\" {}
def \"Model\"
{
    def \"Child\"
    {
        add rel r = </Outside>
    }
}
",
        );
        let proxy = sdf::path("/Inst/Child.r")?;
        for _ in 0..3 {
            assert!(
                cache.relationship_targets(&graph.read_view(), &proxy)?.is_empty(),
                "the target cannot translate through the reference"
            );
            let reported = cache
                .composition_errors()
                .iter()
                .filter(|e| matches!(e, CompositionDiagnostic::InvalidExternalTargetPath { .. }))
                .count();
            assert_eq!(
                reported, 1,
                "one untranslatable target is one failure, however often read"
            );
        }
        Ok(())
    }

    /// A relocate grafted at the relocation itself carries the source-to-target
    /// rename in its own map, so a change at the source translates straight
    /// through it (C++ `_ProcessDependentNode`'s ordinary path).
    #[test]
    fn direct_relocate_translates() -> Result<()> {
        let root = format!("{}/fixtures/relocate_cross_hierarchy/root.usda", manifest_dir());
        let (graph, mut cache) = collected_stack(&root);
        let dst = sdf::path("/Dest/Moved")?;
        cache.ensure_index(&graph.read_view(), &dst)?;
        let index = cache.cached(&dst);

        let src = sdf::path("/Source/Inner")?;
        let node = *nodes_at_site(index, &dst, graph.root_id().unwrap(), &src, &graph.read_view())
            .first()
            .expect("the relocate node registers its source site");
        assert_eq!(index.node(node).relocate_kind(), Some(RelocateKind::Direct));
        assert_eq!(index.translate_dependency_path(node, &src), Some(dst.clone()));
        assert_eq!(
            index.translate_dependency_path(node, &sdf::path("/Source/Inner.op")?),
            Some(sdf::path("/Dest/Moved.op")?),
            "the property suffix rides along",
        );
        Ok(())
    }

    /// A relocate propagated up an ancestor arc holds the identity map, so a
    /// path steps out into the parent's namespace instead of mapping through it
    /// — the case C++ handles by walking out of relocate nodes before
    /// translating.
    #[test]
    fn implied_relocate_translates() -> Result<()> {
        let (graph, mut cache) = referenced_relocate_stack();
        let scope = sdf::path("/Ref/Scope")?;
        cache.ensure_index(&graph.read_view(), &sdf::path("/Ref")?)?;
        cache.ensure_index(&graph.read_view(), &scope)?;
        let index = cache.cached(&scope);

        // The placeholder sits at the relocation source mapped into the
        // referrer's namespace, which is the site a change names.
        let rig = sdf::path("/Ref/Rig")?;
        let node = *nodes_at_site(index, &scope, graph.root_id().unwrap(), &rig, &graph.read_view())
            .first()
            .expect("the propagated placeholder registers its source site");
        assert_eq!(index.node(node).relocate_kind(), Some(RelocateKind::Propagated));
        assert_eq!(index.translate_dependency_path(node, &rig), Some(scope.clone()));
        Ok(())
    }

    /// The same placeholder reached inside a materialized prototype still
    /// translates as a placeholder. Its kind is recorded on the node, so it
    /// survives the map rewriting `rebase_root` performs — which is why the
    /// kind is stored rather than read back off the map.
    #[test]
    fn prototype_relocate_translates() -> Result<()> {
        let (graph, mut cache) = instanced_relocate_stack();
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
        cache.ensure_index(&graph.read_view(), &sdf::path("/Inst")?)?;
        // Reading through the proxy mints and materializes the prototype.
        cache
            .value_at(
                &graph.read_view(),
                &sdf::path("/Inst/Scope.x")?,
                Some(0.0),
                &interp,
                ValueRead::default(),
                false,
            )
            .map(Gated::answer)?;

        let scope = sdf::path("/__Prototype_1/Scope")?;
        let index = cache.cached(&scope);
        let rig = sdf::path("/__Prototype_1/Rig")?;
        let node = *nodes_at_site(index, &scope, graph.root_id().unwrap(), &rig, &graph.read_view())
            .first()
            .expect("the placeholder is rebased into the prototype namespace");
        assert_eq!(index.node(node).relocate_kind(), Some(RelocateKind::Propagated));
        assert_eq!(index.translate_dependency_path(node, &rig), Some(scope.clone()));
        Ok(())
    }

    /// The site map skips a prim's own root edge, so the lookup must not
    /// re-find it: translating through it would name a path no registration
    /// ever produced.
    #[test]
    fn self_root_site_skipped() -> Result<()> {
        let (graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"A\" { custom int x = 1 }\n");
        let a = sdf::path("/A")?;
        cache.ensure_index(&graph.read_view(), &a)?;
        assert!(
            nodes_at_site(cache.cached(&a), &a, graph.root_id().unwrap(), &a, &graph.read_view()).is_empty(),
            "the self-Root node registers no site, so it is never re-found",
        );
        Ok(())
    }

    /// A layer stack the node does not read is not its dependency, matching the
    /// layer filter the registration walk applies.
    #[test]
    fn other_layer_no_match() -> Result<()> {
        let (graph, mut cache) = referenced_relocate_stack();
        let scope = sdf::path("/Ref/Scope")?;
        cache.ensure_index(&graph.read_view(), &sdf::path("/Ref")?)?;
        cache.ensure_index(&graph.read_view(), &scope)?;
        let model = graph.id_of("model.usd").unwrap();
        assert!(
            nodes_at_site(
                cache.cached(&scope),
                &scope,
                model,
                &sdf::path("/Ref/Rig")?,
                &graph.read_view()
            )
            .is_empty(),
            "the placeholder reads the root stack, not the referenced one",
        );
        Ok(())
    }

    /// A relocate under a reference: the referenced stack relocates `/Model/Rig`
    /// to `/Model/Scope`, so composing `/Ref/Scope` grafts an implied relocate
    /// placeholder onto the grandparent.
    fn referenced_relocate_stack() -> (LayerGraph, IndexCache) {
        relocate_stack("#usda 1.0\ndef \"Ref\" (\n    references = @model.usd@</Model>\n) {}\n")
    }

    /// [`referenced_relocate_stack`] with the referrer marked instanceable, so a
    /// read through the proxy materializes a prototype.
    fn instanced_relocate_stack() -> (LayerGraph, IndexCache) {
        relocate_stack(
            "#usda 1.0\ndef \"Inst\" (\n    references = @model.usd@</Model>\n    instanceable = true\n) {}\n",
        )
    }

    fn relocate_stack(root: &str) -> (LayerGraph, IndexCache) {
        const MODEL: &str = "#usda 1.0\n(\n    relocates = { </Model/Rig>: </Model/Scope> }\n)\ndef \"Model\" {\n    def \"Rig\" { custom double x = 1 }\n}\n";
        two_layer_stack(root, MODEL)
    }

    /// A graph of `root.usd` over `model.usd`, so the root can reference
    /// `@model.usd@` by name, plus an empty cache over it.
    fn two_layer_stack(root: &str, model: &str) -> (LayerGraph, IndexCache) {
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
    fn fresh_cache() -> IndexCache {
        IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        )
    }

    /// The TODO's other named renaming case: an implied-class graft. `/Ref`
    /// references a prim that inherits a class, so the class node is grafted
    /// into the referrer's namespace and a change under the class site composes
    /// beneath the referrer, not beneath the class.
    #[test]
    fn translates_implied_class() -> Result<()> {
        const ROOT: &str = "#usda 1.0\ndef \"Ref\" (\n    references = @model.usd@</Model>\n) {}\n";
        const MODEL: &str =
            "#usda 1.0\nclass \"Cls\" { custom double x = 1 }\ndef \"Model\" (\n    inherits = </Cls>\n) {}\n";
        let (graph, mut cache) = two_layer_stack(ROOT, MODEL);
        let refp = sdf::path("/Ref")?;
        cache.ensure_index(&graph.read_view(), &refp)?;

        let model = graph.id_of("model.usd").unwrap();
        assert_eq!(
            cache
                .store()
                .graph_ancestor_lookup(&graph, model, &sdf::path("/Cls/Child")?),
            vec![sdf::path("/Ref/Child")?],
            "the inherited class composes under the referrer"
        );
        Ok(())
    }

    /// A cross-hierarchy relocation source is registered as a dependency of the
    /// relocated prim even though its node is inert. `/Source/Inner` relocates to
    /// `/Dest/Moved`; the source's ancestors (`/Source`) are not ancestors of the
    /// target, so only the source-site registration lets an edit at `/Source/Inner`
    /// invalidate `/Dest/Moved`.
    #[test]
    fn relocate_source_registers_dependency() -> Result<()> {
        let root = format!("{}/fixtures/relocate_cross_hierarchy/root.usda", manifest_dir());
        let (graph, mut cache) = collected_stack(&root);
        let dst = sdf::path("/Dest/Moved")?;
        cache.ensure_index(&graph.read_view(), &dst)?;

        let src = sdf::path("/Source/Inner")?;
        assert!(
            cache
                .store()
                .lookup_with_ancestors(&graph, graph.root_id().unwrap(), &src)
                .contains(&dst),
            "an edit at relocation source /Source/Inner must invalidate /Dest/Moved"
        );
        Ok(())
    }

    /// A recoverable composition error on an ancestor must not erase a
    /// descendant's own opinions. `/A` references a missing layer — an error the
    /// cache records and continues past — yet `/A/B`'s local opinion still
    /// composes, rather than the child caching an empty index.
    #[test]
    fn ancestor_error_keeps_child_opinions() -> Result<()> {
        let text = r#"#usda 1.0
def "A" (
    references = @nonexistent.usd@
)
{
    def "B"
    {
        custom string marker = "ok"
    }
}
"#;
        let layer = sdf::Layer::new("root.usda", Box::new(sdf::usda::parse(text).expect("parse usda")));
        let mut graph = LayerGraph::from_layers(vec![layer], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();

        let child = sdf::path("/A/B")?;
        settled_index(&mut graph, &mut cache, &child)?;
        assert!(
            !cache.cached(&child).is_empty(),
            "child local opinion must survive the ancestor's unresolved reference"
        );
        assert!(
            cache
                .take_composition_errors()
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::UnresolvedLayer { .. })),
            "the ancestor's unresolved reference is recorded"
        );
        Ok(())
    }

    /// A prim's recoverable build error is keyed by its path and replaced on
    /// rebuild, so dropping and recomposing the index (as a layer-stack edit
    /// does via a scoped drop + re-query) does not duplicate it, and a prim that
    /// composes cleanly leaves no stale error behind.
    #[test]
    fn prim_errors_replace_on_rebuild() -> Result<()> {
        let (mut graph, mut cache) =
            in_memory_stack("#usda 1.0\ndef \"A\" (\n    references = @nonexistent.usd@\n)\n{\n}\n");
        let a = sdf::path("/A")?;
        let unresolved = |c: &IndexCache| {
            c.composition_errors()
                .iter()
                .filter(|e| matches!(e, CompositionDiagnostic::UnresolvedLayer { .. }))
                .count()
        };

        settled_index(&mut graph, &mut cache, &a)?;
        assert_eq!(unresolved(&cache), 1, "the unresolved reference is recorded once");

        // Drop and rebuild — the bookkeeping a SIGNIFICANT layer-stack edit
        // performs (a scoped drop then a re-query). The error must not double.
        cache.drop_indices([&a]);
        settled_index(&mut graph, &mut cache, &a)?;
        assert_eq!(
            unresolved(&cache),
            1,
            "rebuilding replaces the prim's error, not appends"
        );

        // A prim with no error leaves no entry, so its (absent) errors can't go stale.
        let (clean_graph, mut clean_cache) = in_memory_stack("#usda 1.0\ndef \"A\" {}\n");
        clean_cache.ensure_index(&clean_graph.read_view(), &a)?;
        assert!(
            clean_cache.composition_errors().is_empty(),
            "a cleanly composing prim records no error"
        );
        Ok(())
    }

    /// A reference whose asset path is a variable expression that fails to
    /// evaluate (here a non-string result) is recoverable: the broken arc is
    /// skipped and recorded as `InvalidExpression`, while the prim's own local
    /// opinion still composes — it does not abort the whole prim index.
    #[test]
    fn invalid_expression_arc_recoverable() -> Result<()> {
        let text = r#"#usda 1.0
def "A" (
    references = @`42`@
)
{
    custom string marker = "ok"
}
"#;
        let layer = sdf::Layer::new("root.usda", Box::new(sdf::usda::parse(text).expect("parse usda")));
        let graph = LayerGraph::from_layers(vec![layer], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();

        let a = sdf::path("/A")?;
        cache.ensure_index(&graph.read_view(), &a)?;
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/A.marker")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::String("ok".to_string())),
            "the prim's local opinion survives the broken expression arc"
        );
        assert!(
            cache
                .take_composition_errors()
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::InvalidExpression { .. })),
            "the invalid asset-path expression is recorded as a recoverable error"
        );
        Ok(())
    }

    /// A variant selection whose expression does not evaluate to a string
    /// records `InvalidExpression` with the variant context and falls through,
    /// so the prim itself still composes.
    #[test]
    fn variant_expr_error_reported() -> Result<()> {
        let text = r#"#usda 1.0
def "A" (
    variantSets = "v"
    variants = { string v = "`42`" }
)
{
    custom string marker = "ok"
    variantSet "v" = {
        "hi" { custom double y = 1 }
    }
}
"#;
        let (mut graph, mut cache) = in_memory_stack(text);
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/A.marker")?, 0.0)?,
            TimedValue::Value(Value::String("ok".to_string())),
            "the prim's local opinion survives the failed selection expression"
        );
        assert!(
            cache.take_composition_errors().iter().any(|e| matches!(
                e,
                CompositionDiagnostic::InvalidExpression {
                    context: ExpressionContext::Variant,
                    ..
                }
            )),
            "the failed selection is recorded with the variant context"
        );
        Ok(())
    }

    /// The implied inherit of a referenced sub-root inherit searches for the
    /// ancestral `/Group` selection from the root node. The reference arc
    /// cannot map `/Group`, so the selection the referenced layer authors
    /// there is not read, and the implied site stays unselected.
    #[test]
    fn variant_unmapped_reference() -> Result<()> {
        let root_text = r#"#usda 1.0
over "Group" (
    variantSets = "v"
)
{
    variantSet "v" = {
        "y" { over "Model" { custom double x = 2 } }
    }
}
def "Ref" (
    references = @group.usd@</SubrootInherit>
)
{
}
"#;
        let group_text = r#"#usda 1.0
def "Group" (
    variants = { string v = "y" }
    variantSets = "v"
)
{
    variantSet "v" = {
        "y" { over "Model" { } }
    }
}
def "SubrootInherit" (
    inherits = </Group/Model>
)
{
}
"#;
        let mut graph = LayerGraph::from_layers(
            vec![
                parse_named_layer("root.usd", root_text),
                parse_named_layer("group.usd", group_text),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let mut cache = fresh_cache();
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/Ref.x")?, 0.0)?,
            TimedValue::Fallback,
            "the reference cannot map /Group, so its selection is not read"
        );
        Ok(())
    }

    /// A selection expression authored on the referencing prim evaluates
    /// against the referencing stack's variables and selects inside the
    /// referenced target (spec 12.2 — the stronger site's opinion wins).
    #[test]
    fn variant_seed_across_reference() -> Result<()> {
        let root_text = r#"#usda 1.0
(
    expressionVariables = {
        string SEL = "hi"
    }
)
def "Model" (
    references = @t.usd@</T>
    variants = { string v = "`${SEL}`" }
)
{
}
"#;
        let target_text = r#"#usda 1.0
def "T" (
    variantSets = "v"
)
{
    variantSet "v" = {
        "hi" { custom double x = 1 }
        "lo" { custom double x = 2 }
    }
}
"#;
        let mut graph = LayerGraph::from_layers(
            vec![
                parse_named_layer("root.usd", root_text),
                parse_named_layer("t.usd", target_text),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let mut cache = fresh_cache();
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/Model.x")?, 0.0)?,
            TimedValue::Value(Value::Double(1.0)),
            "the referencing site's evaluated selection picks {{v=hi}} in the target"
        );
        Ok(())
    }

    /// A connection authored in a class that targets another instance of the
    /// class but is removed by a stronger `delete` must not emit a spurious
    /// instance-target diagnostic: `classify_inherit_targets` only reports targets
    /// that survive list-op composition, so a deleted target is neither dropped
    /// again nor reported.
    #[test]
    fn class_instance_target_deleted_no_error() -> Result<()> {
        let text = r#"#usda 1.0
def "Scope"
{
    class "LocalClass"
    {
        double y
        double x
        add double x.connect = </Scope/Instance_2.y>
        delete double x.connect = </Scope/Instance_2.y>
    }

    def "Instance_1" (inherits = </Scope/LocalClass>) {}
    def "Instance_2" (inherits = </Scope/LocalClass>) {}
}
"#;
        let (graph, mut cache) = in_memory_stack(text);
        let (targets, _) =
            cache.compute_attribute_connection_paths(&graph.read_view(), &sdf::path("/Scope/Instance_1.x")?)?;
        assert!(targets.is_empty(), "the deleted connection target composes to nothing");
        let errors = cache.take_composition_errors();
        assert!(
            !errors.iter().any(|e| matches!(
                e,
                CompositionDiagnostic::InvalidInstanceTargetPath { .. }
                    | CompositionDiagnostic::InvalidExternalTargetPath { .. }
            )),
            "a class target removed by a stronger delete must not be reported: {errors:?}"
        );
        Ok(())
    }

    /// An instance-target invalid contribution from a class node drops only that
    /// node's contribution: a stronger local opinion authoring the same target
    /// validly keeps it, while the class's invalid opinion is still reported.
    #[test]
    fn class_instance_target_kept_by_stronger_local() -> Result<()> {
        let text = r#"#usda 1.0
def "Scope"
{
    class "LocalClass"
    {
        double y
        double x
        add double x.connect = </Scope/Instance_2.y>
    }

    def "Instance_1" (inherits = </Scope/LocalClass>)
    {
        add double x.connect = </Scope/Instance_2.y>
    }

    def "Instance_2" (inherits = </Scope/LocalClass>) {}
}
"#;
        let (graph, mut cache) = in_memory_stack(text);
        let (targets, _) =
            cache.compute_attribute_connection_paths(&graph.read_view(), &sdf::path("/Scope/Instance_1.x")?)?;
        assert_eq!(
            targets,
            vec![sdf::path("/Scope/Instance_2.y")?],
            "the stronger local connection keeps the target even though the class's is invalid"
        );
        let errors = cache.take_composition_errors();
        assert!(
            errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::InvalidInstanceTargetPath { .. })),
            "the class node's instance-target contribution is still reported: {errors:?}"
        );
        Ok(())
    }

    /// A class target naming a prim inside an instance is checked against the
    /// prim in the shared prototype it stands for (spec 11.3.3): a prim composed
    /// under an instance drops its instance-local opinions, so the prototype's
    /// subtree is where the target's composition lives. The instance references a
    /// sub-root prim, the shape whose instance-suppressed build loses the arcs
    /// below it.
    #[test]
    fn class_target_proxy_redirects() -> Result<()> {
        let text = r#"#usda 1.0
class "Rig"
{
    rel proxy = </Inst/Child>
}

def "Library"
{
    def "Proto"
    {
        def "Child" {}
    }
}

def "Inst" (
    instanceable = true
    references = </Library/Proto>
) {}

def "Anchor" (inherits = </Rig>) {}
"#;
        let (graph, mut cache) = in_memory_stack(text);
        let (targets, _) = cache.compute_relationship_target_paths(&graph.read_view(), &sdf::path("/Anchor.proxy")?)?;
        assert_eq!(
            targets,
            vec![sdf::path("/Inst/Child")?],
            "the target keeps its stage-namespace path"
        );

        // The check composed the prototype's prim, leaving the proxy path unindexed.
        assert!(!cache.is_indexed(&sdf::path("/Inst/Child")?));
        assert!(cache.is_indexed(&sdf::path("/__Prototype_1/Child")?));
        Ok(())
    }

    /// A reference's asset-path expression authored inside a referenced layer
    /// is evaluated against the composed expression variables, with the
    /// referencing layer stack overriding the referenced one (C++
    /// `PcpExpressionVariables`). The root sets `TARGET = "right.usda"`,
    /// overriding mid.usda's local `TARGET = "wrong.usda"`, so `/Model` resolves
    /// through mid to right.usda — collection must load right.usda for the arc
    /// to compose rather than the locally-named wrong.usda.
    #[test]
    fn expr_vars_compose_across_reference() -> Result<()> {
        let root = format!("{}/fixtures/expr_vars_compose/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/Model.source")?, 0.0)?,
            TimedValue::Value(Value::String("right".to_string())),
            "the referencing layer's TARGET override resolves the nested reference to right.usda"
        );
        Ok(())
    }

    /// The sub-root twin of `expr_vars_compose_across_reference`: `/Model`
    /// references a sub-root target `/Sub/Prim`, so composing it spawns a
    /// nested ancestral sub-index (`Indexer::compose_and_graft`) for `/Sub`
    /// and `/Sub/Prim`. `/Sub`'s own reference expression must still resolve
    /// against the outer (root) layer's `TARGET`, not mid.usda's own local
    /// value, even though it composes inside that disjoint nested build.
    #[test]
    fn expr_vars_subroot_reference() -> Result<()> {
        let root = format!("{}/fixtures/expr_vars_compose_subroot/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/Model.source")?, 0.0)?,
            TimedValue::Value(Value::String("right".to_string())),
            "the outer layer's TARGET override resolves Sub's ancestral reference to right.usda \
             even though it composes inside the sub-root target's nested sub-build"
        );
        Ok(())
    }

    /// Editing a layer stack's `expressionVariables` re-resolves a `${VAR}`
    /// reference asset path and recomposes the cached index: with `PICK = "a"`
    /// the reference draws a.usda's opinion, and editing it to "b" yields
    /// b.usda's — the under-invalidation (stale-read) guard.
    #[test]
    fn expr_var_edit_recomposes_reference() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\n(\n    expressionVariables = {\n        string PICK = \"a\"\n    }\n)\n\
             def \"R\" (\n    references = @`\"${PICK}.usda\"`@</X>\n) {}\n",
        );
        let a = parse_named_layer("a.usda", "#usda 1.0\ndef \"X\" { custom double y = 1 }\n");
        let b = parse_named_layer("b.usda", "#usda 1.0\ndef \"X\" { custom double y = 2 }\n");
        let mut graph = LayerGraph::from_layers(vec![root, a, b], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let root_id = graph.root_id().unwrap();
        let y = sdf::path("/R.y")?;

        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0)),
            "the PICK-valued reference resolves to a.usda"
        );

        let cl = edit_layer(graph.handle(root_id), |e| {
            e.set_expression_variables(HashMap::from([("PICK".to_string(), Value::String("b".into()))]))
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(2.0)),
            "editing PICK re-resolves the reference to b.usda and recomposes the cached index"
        );
        Ok(())
    }

    /// Builds a root layer whose `/User` references `@t.usda@` with no prim path,
    /// so the arc resolves through the target's `defaultPrim`; `/Explicit` names
    /// the same target prim outright, and `/Other` references nothing. Returns
    /// the target layer, the one an edit under test authors.
    fn default_prim_stack(target: &str) -> (LayerGraph, IndexCache, LayerId) {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"User\" (\n    references = @t.usda@\n) {}\n\
             def \"Explicit\" (\n    references = @t.usda@</Source>\n) {}\n\
             def \"Other\" { custom double y = 7 }\n",
        );
        let t = parse_named_layer("t.usda", target);
        let graph = LayerGraph::from_layers(vec![root, t], 0, sdf::LayerRegistry::default());
        let cache = fresh_cache();
        let target_id = graph.id_of("t.usda").expect("the target layer is interned");
        (graph, cache, target_id)
    }

    /// Authors `token` (or clears the field when `None`) as `layer`'s
    /// `defaultPrim` through the unvalidated spec-tier setter, and runs one
    /// change cycle, returning what it resynced. The prior value travels the way
    /// the stage's layer sink captures it, read before the edit lands.
    fn edit_default_prim(
        graph: &mut LayerGraph,
        cache: &mut IndexCache,
        layer: LayerId,
        token: Option<&str>,
    ) -> Result<Vec<Path>> {
        let prior = graph.read_view().shared().default_prim_token(layer);
        let cl = edit_layer(graph.handle(layer), |e| match token {
            Some(name) => {
                e.pseudo_root_mut()?.set_default_prim(name);
                Ok(())
            }
            None => e.clear_default_prim(),
        })?;
        let mut changes = Changes::new();
        changes.did_change(
            cache,
            graph,
            &[LayerChanges {
                layer,
                changes: &cl,
                prior_default_prim: prior,
            }],
        );
        Ok(changes.apply(cache, graph).resynced)
    }

    /// A target with a `defaultPrim`, plus a second prim to repoint it at.
    const TWO_SOURCE_TARGET: &str = "#usda 1.0\n(\n    defaultPrim = \"Source\"\n)\n\
         def \"Source\" { custom double y = 1 }\ndef \"Second\" { custom double y = 2 }\n";

    /// Repointing a target's `defaultPrim` evicts the prim that resolved its
    /// reference through the field, and the arc recomposes against the new
    /// source — the stale-read guard.
    #[test]
    fn default_prim_resyncs_referrer() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack(TWO_SOURCE_TARGET);
        let y = sdf::path("/User.y")?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0))
        );

        edit_default_prim(&mut graph, &mut cache, target, Some("Second"))?;

        assert!(!cache.is_indexed(&sdf::path("/User")?), "the consumer is evicted");
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(2.0)),
            "the reference recomposes against the new default"
        );
        Ok(())
    }

    /// A prim naming the target prim explicitly does not resolve through the
    /// field, so it keeps its cached index — where C++, fanning out from the old
    /// default prim's site, resyncs it.
    #[test]
    fn explicit_target_kept() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack(TWO_SOURCE_TARGET);
        settled_value_at(&mut graph, &mut cache, &sdf::path("/User.y")?, 0.0)?;
        settled_value_at(&mut graph, &mut cache, &sdf::path("/Explicit.y")?, 0.0)?;

        edit_default_prim(&mut graph, &mut cache, target, Some("Second"))?;

        assert!(!cache.is_indexed(&sdf::path("/User")?), "the consumer is evicted");
        assert!(
            cache.is_indexed(&sdf::path("/Explicit")?),
            "an explicit target does not read the default, so it stays cached"
        );
        Ok(())
    }

    /// Clearing the field evicts the consumer, whose arc then resolves to
    /// nothing rather than silently keeping its old composition.
    #[test]
    fn default_prim_cleared_resyncs() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack(TWO_SOURCE_TARGET);
        let y = sdf::path("/User.y")?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0))
        );

        edit_default_prim(&mut graph, &mut cache, target, None)?;

        assert_eq!(settled_value_at(&mut graph, &mut cache, &y, 0.0)?, TimedValue::Fallback);
        assert!(
            cache
                .composition_errors()
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::UnresolvedDefaultPrim { .. })),
            "the unresolved arc is reported"
        );
        Ok(())
    }

    /// The reverse, and the case C++ reaches only through the placeholder arc it
    /// grafts: with no default the arc grafts no node at all, so the recorded
    /// consultation is the only trace that authoring the field must recompose.
    #[test]
    fn absent_default_authored() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack("#usda 1.0\ndef \"Source\" { custom double y = 1 }\n");
        let y = sdf::path("/User.y")?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Fallback,
            "no default to resolve"
        );

        edit_default_prim(&mut graph, &mut cache, target, Some("Source"))?;

        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0)),
            "authoring the default recomposes the arc that had none"
        );
        Ok(())
    }

    /// Re-spelling the same prim leaves the composed default where it was, so
    /// the edit evicts nothing and reports nothing — C++'s equality skip.
    #[test]
    fn default_prim_respelling_inert() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack(TWO_SOURCE_TARGET);
        settled_value_at(&mut graph, &mut cache, &sdf::path("/User.y")?, 0.0)?;
        let pre = cache.indexed_count();

        let resynced = edit_default_prim(&mut graph, &mut cache, target, Some("/Source"))?;

        assert!(resynced.is_empty(), "nothing resynced: {resynced:?}");
        assert_eq!(cache.indexed_count(), pre, "and nothing evicted");
        Ok(())
    }

    /// A malformed value reports the same unresolved error an absent field does,
    /// so the absent-to-malformed edit the equality skip drops leaves behind no
    /// diagnostic that contradicts the cached index.
    #[test]
    fn malformed_default_unresolved() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack("#usda 1.0\ndef \"Source\" { custom double y = 1 }\n");
        settled_value_at(&mut graph, &mut cache, &sdf::path("/User.y")?, 0.0)?;
        let absent: Vec<String> = cache.composition_errors().iter().map(|e| e.to_string()).collect();

        let resynced = edit_default_prim(&mut graph, &mut cache, target, Some("Source.attr"))?;

        assert!(resynced.is_empty(), "absent and malformed name the same prim: none");
        settled_value_at(&mut graph, &mut cache, &sdf::path("/User.y")?, 0.0)?;
        let malformed: Vec<String> = cache.composition_errors().iter().map(|e| e.to_string()).collect();
        assert_eq!(
            absent, malformed,
            "one error covers both states, so neither can go stale"
        );
        Ok(())
    }

    /// A namespace child of the consumer inherits the record through the clone
    /// its ancestral seed makes of the parent's graph, so it carries the
    /// dependency in its own right.
    #[test]
    fn child_inherits_default_dep() -> Result<()> {
        let target = "#usda 1.0\n(\n    defaultPrim = \"Source\"\n)\n\
             def \"Source\" { def \"Child\" { custom double y = 1 } }\n\
             def \"Second\" { def \"Child\" { custom double y = 2 } }\n";
        let (mut graph, mut cache, target_id) = default_prim_stack(target);
        let child_y = sdf::path("/User/Child.y")?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &child_y, 0.0)?,
            TimedValue::Value(Value::Double(1.0))
        );
        assert!(
            cache
                .cached(&sdf::path("/User/Child")?)
                .default_prim_layers()
                .contains(&target_id),
            "the seed carries the parent's record down"
        );

        edit_default_prim(&mut graph, &mut cache, target_id, Some("Second"))?;

        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &child_y, 0.0)?,
            TimedValue::Value(Value::Double(2.0))
        );
        Ok(())
    }

    /// Every descendant beneath a consumer inherits one `NonSiteDeps` allocation
    /// rather than copying it. Finalization deduplicates only what a build owns,
    /// so a descendant that records nothing of its own keeps sharing its
    /// ancestor's value — without that, the copy-on-write buys nothing and the
    /// allocation count grows with subtree depth.
    #[test]
    fn deep_subtree_shares_deps() -> Result<()> {
        let target = "#usda 1.0
(
    defaultPrim = \"Source\"
)
             def \"Source\" { def \"A\" { def \"B\" { def \"C\" { custom double y = 1 } } } }
";
        let (mut graph, mut cache, target_id) = default_prim_stack(target);
        settled_value_at(&mut graph, &mut cache, &sdf::path("/User/A/B/C.y")?, 0.0)?;

        let root = cache
            .cached(&sdf::path("/User")?)
            .graph()
            .non_site_deps_shared()
            .cloned();
        let root = root.expect("the consumer records the consultation");
        assert_eq!(root.default_prim, [target_id]);
        for path in ["/User/A", "/User/A/B", "/User/A/B/C"] {
            let deps = cache.cached(&sdf::path(path)?).graph().non_site_deps_shared();
            let deps = deps.expect("the seed carries the record down");
            assert!(Arc::ptr_eq(&root, deps), "{path} shares its ancestor's allocation");
        }
        Ok(())
    }

    /// A sub-root reference target composes as its own sub-index and is grafted,
    /// so a consultation inside it must merge up into the grafting graph.
    #[test]
    fn grafted_subindex_default_dep() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"User\" (\n    references = @mid.usda@</Group/Inner>\n) {}\n",
        );
        let mid = parse_named_layer(
            "mid.usda",
            "#usda 1.0\ndef \"Group\" {\n    def \"Inner\" (\n        references = @t.usda@\n    ) {}\n}\n",
        );
        let t = parse_named_layer("t.usda", TWO_SOURCE_TARGET);
        let mut graph = LayerGraph::from_layers(vec![root, mid, t], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let target = graph.id_of("t.usda").expect("the target layer is interned");
        let y = sdf::path("/User.y")?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0))
        );
        assert!(
            cache
                .cached(&sdf::path("/User")?)
                .default_prim_layers()
                .contains(&target),
            "the sub-build's record merges into the grafting graph"
        );

        edit_default_prim(&mut graph, &mut cache, target, Some("Second"))?;

        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(2.0)),
            "a consultation two arcs deep still recomposes"
        );
        Ok(())
    }

    /// A materialized prototype is a clone of its canonical instance's index, so
    /// the record has to ride on the graph to survive: the build-output channel
    /// a prototype is cached with is empty by construction.
    #[test]
    fn prototype_carries_default_dep() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    instanceable = true\n    references = @t.usda@\n) {}\n\
             def \"B\" (\n    instanceable = true\n    references = @t.usda@\n) {}\n",
        );
        let t = parse_named_layer("t.usda", TWO_SOURCE_TARGET);
        let mut graph = LayerGraph::from_layers(vec![root, t], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let target = graph.id_of("t.usda").expect("the target layer is interned");
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/A.y")?, 0.0)?,
            TimedValue::Value(Value::Double(1.0))
        );
        // Materializing the shared prototype is what clones the canonical
        // instance's index; a value read alone leaves the registry cold.
        cache
            .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
            .expect("an instance shares a prototype");
        let prototype = cache.prototypes().first().cloned().expect("one shared prototype");
        assert!(
            cache.cached(&prototype).default_prim_layers().contains(&target),
            "the clone carries the canonical instance's record"
        );

        edit_default_prim(&mut graph, &mut cache, target, Some("Second"))?;

        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &sdf::path("/A.y")?, 0.0)?,
            TimedValue::Value(Value::Double(2.0)),
            "the shared prototype recomposes"
        );
        Ok(())
    }

    /// A `defaultPrim` edit on a layer no cached index depends on reports nothing
    /// and evicts nothing: the record answers per layer, so a layer that is
    /// interned but reached by no composition has no registrations to find.
    #[test]
    fn unused_layer_no_resync() -> Result<()> {
        let (mut graph, mut cache, target) = default_prim_stack(TWO_SOURCE_TARGET);
        // Compose only the prim that references nothing, so the target layer is
        // interned but no index reads it.
        settled_value_at(&mut graph, &mut cache, &sdf::path("/Other.y")?, 0.0)?;
        let pre = cache.indexed_count();
        assert!(pre > 0);

        let resynced = edit_default_prim(&mut graph, &mut cache, target, Some("Second"))?;

        assert!(resynced.is_empty(), "no index depends on the layer: {resynced:?}");
        assert_eq!(cache.indexed_count(), pre);
        Ok(())
    }

    /// An internal reference naming no prim resolves through the *root* layer's
    /// `defaultPrim`, not the session layer's, even though the session layer is
    /// the root layer stack's strongest member. Editing the session layer's copy
    /// of the field therefore changes nothing, and editing the root layer's
    /// recomposes — the pair that pins which layer the record names.
    #[test]
    fn session_default_prim_inert() -> Result<()> {
        let session = parse_named_layer("session.usda", "#usda 1.0\n(\n    defaultPrim = \"Ignored\"\n)\n");
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\n(\n    defaultPrim = \"Source\"\n)\n\
             def \"Source\" { custom double y = 1 }\ndef \"Second\" { custom double y = 2 }\n\
             def \"Ignored\" { custom double y = 99 }\n\
             def \"User\" (\n    references = <>\n) {}\n",
        );
        let mut graph = LayerGraph::from_layers(vec![session, root], 1, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let root_id = graph.root_id().unwrap();
        let session_id = graph.id_of("session.usda").expect("the session layer is interned");
        let y = sdf::path("/User.y")?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0)),
            "the internal reference resolves through the root layer's default"
        );

        let resynced = edit_default_prim(&mut graph, &mut cache, session_id, Some("Second"))?;
        assert!(
            resynced.is_empty(),
            "no index reads the session layer's default: {resynced:?}"
        );
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(1.0)),
            "and the composition is unchanged"
        );

        edit_default_prim(&mut graph, &mut cache, root_id, Some("Second"))?;
        assert_eq!(
            settled_value_at(&mut graph, &mut cache, &y, 0.0)?,
            TimedValue::Value(Value::Double(2.0)),
            "editing the layer actually consulted recomposes"
        );
        Ok(())
    }

    /// An asset attribute's `${VAR}` inside a referenced target resolves against
    /// the variable authored on the referencing root. The target has no
    /// expression sublayers, so only the contextual instance the arc minted
    /// carries the variable to value-resolution time.
    #[test]
    fn expr_asset_inherited_context() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\n(\n    expressionVariables = {\n        string A = \"tex.png\"\n    }\n)\ndef \"M\" (\n    references = @base.usda@</B>\n) {}\n",
        );
        let base = parse_named_layer(
            "base.usda",
            "#usda 1.0\ndef \"B\" {\n    custom asset tex = @`${A}`@\n}\n",
        );
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let value = settled_value_at(&mut graph, &mut cache, &sdf::path("/M.tex")?, 0.0)?
            .try_as_value()
            .expect("tex resolves");
        let asset = value.try_as_asset_path().expect("attribute is asset-typed");
        assert_eq!(
            asset.evaluated_path(),
            Some("tex.png"),
            "the referencing root's A evaluates the target's asset expression"
        );
        Ok(())
    }

    /// An `expressionVariables` edit on a referenced layer drops only the indices
    /// that read it: the referencing prim's index is evicted, while a sibling
    /// composed solely from the root keeps its cached index — the
    /// over-invalidation (dropped-sibling) guard.
    #[test]
    fn expr_var_edit_scoped_drop() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Local\" {}\ndef \"Ref\" (\n    references = @base.usda@</Base>\n) {}\n",
        );
        let base = parse_named_layer("base.usda", "#usda 1.0\ndef \"Base\" {}\n");
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let base_id = graph.id_of("base.usda").unwrap();
        let local = sdf::path("/Local")?;
        let refp = sdf::path("/Ref")?;

        cache.ensure_index(&graph.read_view(), &local)?;
        cache.ensure_index(&graph.read_view(), &refp)?;
        assert!(cache.store.index_at(&local).is_some());
        assert!(cache.store.index_at(&refp).is_some());

        let cl = edit_layer(graph.handle(base_id), |e| {
            e.set_expression_variables(HashMap::from([("V".to_string(), Value::String("x".into()))]))
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(base_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert!(
            cache.store.index_at(&local).is_some(),
            "the root-only sibling does not read base.usda, so its index stays warm"
        );
        assert!(
            cache.store.index_at(&refp).is_none(),
            "the referencing prim reads base.usda, so the expr-var edit drops its index"
        );
        Ok(())
    }

    /// A `targetPaths` edit clears only the edited relationship's memo; a sibling
    /// relationship on the same prim keeps its cached resolved-target list — the
    /// suffix-precise target-memo clear.
    #[test]
    fn target_edit_clears_one_memo() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(
            "#usda 1.0\ndef \"P\" {\n    rel relA = [</X>]\n    rel relB = [</Y>]\n}\ndef \"X\" {}\ndef \"Y\" {}\n",
        );
        let root_id = graph.root_id().unwrap();
        let p_prim = sdf::path("/P")?;
        let key = |suffix: &str| TargetMemoKey {
            kind: PropertyTargetKind::Relationship,
            property_suffix: suffix.to_owned(),
        };

        // The first query of each relationship populates its memo on /P's entry.
        cache.relationship_targets(&graph.read_view(), &sdf::path("/P.relA")?)?;
        cache.relationship_targets(&graph.read_view(), &sdf::path("/P.relB")?)?;
        assert!(cache.store.target_memo(&p_prim, &key(".relA")).is_some());
        assert!(cache.store.target_memo(&p_prim, &key(".relB")).is_some());

        let cl = edit_layer(graph.handle(root_id), |e| {
            e.relationship_mut("/P.relA")
                .unwrap()
                .expect("relationship spec")
                .edit_targets()
                .set([sdf::path("/Z").unwrap()])
                .unwrap();
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert!(
            cache.store.target_memo(&p_prim, &key(".relA")).is_none(),
            "the edited relationship's memo is cleared"
        );
        assert!(
            cache.store.target_memo(&p_prim, &key(".relB")).is_some(),
            "the sibling relationship's memo survives the suffix-precise clear"
        );
        Ok(())
    }

    /// Opens into `graph` the clip and manifest layers the clip sets sourcing
    /// `attr` read, as the stage's query loop does between passes.
    fn open_clips(graph: &mut LayerGraph, cache: &mut IndexCache, attr: &str) -> Result<()> {
        let attr = sdf::path(attr)?;
        loop {
            let reported = cache.query_diagnostic_count();
            cache.time_sample_times(&graph.read_view(), &attr, false)?.answer();
            let mut clips = Vec::new();
            cache.swap_clip_loads(&mut clips, reported);
            if clips.is_empty() {
                return Ok(());
            }
            crate::pcp::clip::tests::intern_clips(graph, clips)?;
        }
    }

    /// A template clip set (`templateAssetPath` + start/end/stride) is
    /// expanded to explicit clips and resolves end to end through
    /// `value_at` (spec 12.3.4.1.3): `clip.1.usda` drives t=1, `clip.2.usda`
    /// drives t=2.
    #[test]
    fn resolves_template_clip_values() -> Result<()> {
        let root = format!("{}/fixtures/clip_template/root.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        // Exact-match sampler: each clip authors a single sample at its frame.
        let interp =
            |samples: &sdf::TimeSampleMap, t: f64| samples.iter().find(|(time, _)| *time == t).map(|(_, v)| v.clone());

        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 1.0)?, TimedValue::Value(vt::Value::Float(10.0)));
        assert_eq!(size(&mut cache, 2.0)?, TimedValue::Value(vt::Value::Float(20.0)));
        Ok(())
    }

    /// A template clip set authored in a sublayer with a layer offset has its
    /// derived schedule retimed into stage time (spec 12.3.4): the offset of 10
    /// shifts `clip.1`'s frame to stage t=11 and `clip.2`'s to t=12.
    #[test]
    fn template_clip_schedule_retimed_by_offset() -> Result<()> {
        let root = format!("{}/fixtures/clip_template_offset/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 11.0)?, TimedValue::Value(Value::Float(10.0)));
        assert_eq!(size(&mut cache, 12.0)?, TimedValue::Value(Value::Float(20.0)));
        Ok(())
    }

    /// When a stronger layer authors explicit `assetPaths` and a weaker
    /// sublayer authors `templateAssetPath` for the same set, the explicit
    /// paths win (spec 12.3.4.1.3) and must anchor on the layer that authored
    /// them: `@./clip.usda@` resolves next to the root, not the sublayer.
    #[test]
    fn explicit_asset_paths_anchor_over_template() -> Result<()> {
        let root = format!("{}/fixtures/clip_asset_anchor/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(42.0)));
        Ok(())
    }

    /// Exact-match sampler: a clip resolves only at a frame it authors.
    fn exact(samples: &sdf::TimeSampleMap, t: f64) -> Option<Value> {
        samples.iter().find(|(time, _)| *time == t).map(|(_, v)| v.clone())
    }

    /// Linear sampler over `float` samples, held outside the sample range.
    fn lerp(samples: &sdf::TimeSampleMap, t: f64) -> Option<Value> {
        let as_f = |v: &Value| match v {
            Value::Float(f) => *f as f64,
            Value::Double(d) => *d,
            _ => 0.0,
        };
        let first = samples.first()?;
        if t <= first.0 {
            return Some(first.1.clone());
        }
        let last = samples.last()?;
        if t >= last.0 {
            return Some(last.1.clone());
        }
        let w = samples.windows(2).find(|w| t >= w[0].0 && t <= w[1].0)?;
        let f = (t - w[0].0) / (w[1].0 - w[0].0);
        Some(Value::Float(
            (as_f(&w[0].1) + (as_f(&w[1].1) - as_f(&w[0].1)) * f) as f32,
        ))
    }

    /// A gap in the active clip falls to the manifest's authored default
    /// (spec 12.3.4.6): `t=0` is sampled from the clip, `t=10` (no sample)
    /// resolves to the manifest default `99.0`.
    #[test]
    fn missing_clip_value_uses_manifest_default() -> Result<()> {
        let root = format!("{}/fixtures/clip_missing_default/root.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(5.0)));
        assert_eq!(size(&mut cache, 10.0)?, TimedValue::Value(Value::Float(99.0)));
        Ok(())
    }

    /// A manifest-declared attribute with no default and a gap is
    /// authoritatively absent (spec 12.3.4.6): the clip owns the attribute, so
    /// the gap blocks fall-through to the referenced time samples (`777.0`) and
    /// resolves to `None` rather than the weaker value.
    #[test]
    fn missing_clip_value_without_default_blocks() -> Result<()> {
        let root = format!("{}/fixtures/clip_missing_block/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(5.0)));
        assert_eq!(size(&mut cache, 10.0)?, TimedValue::NoValue);
        Ok(())
    }

    /// `resolve_value_source` gates clips precisely: on a clip-bearing prim, an
    /// attribute the manifest declares (`size`) resolves as
    /// [`AttributeValueSource::PerTime`], while a sibling the manifest does not
    /// declare (`extra`) falls through to its referenced `timeSamples` rather
    /// than being routed conservatively through the per-call clip path.
    #[test]
    fn value_source_skips_undeclared_clip_attr() -> Result<()> {
        let root = format!("{}/fixtures/clip_undeclared_arc/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;

        assert!(matches!(
            cache
                .resolve_value_source(&graph.read_view(), &sdf::path("/Model.size")?, false)?
                .answer()
                .source,
            AttributeValueSource::PerTime
        ));
        // `extra` is not in the manifest, so the clip set does not own it; the
        // source is the reference's time samples, queryable on the fast path.
        let AttributeValueSource::TimeSamples {
            layer, path, offset, ..
        } = cache
            .resolve_value_source(&graph.read_view(), &sdf::path("/Model.extra")?, false)?
            .answer()
            .source
        else {
            panic!("undeclared clip attribute must resolve as arc time samples");
        };
        assert_eq!(
            AttributeValueSource::sample_at(&graph.read_view(), layer, &path, offset, 3.0, &exact)?,
            Some(Value::Float(42.0))
        );
        Ok(())
    }

    /// A clip holds its value across its active interval, so it owns the
    /// attribute even at times where it authors no sample inside that interval.
    /// `resolve_value_source` must agree with `value_at` here: clip0 (active
    /// over stage `[0, 10)`) authors only at clip-time 50, yet holds `50.0` at
    /// stage 5, so the source is `Clips` (deferring to `value_at`) and must not
    /// collapse to the reference's weaker `999.0` time sample — the divergence a
    /// discrete sample-time gate would cache.
    #[test]
    fn value_source_clips_held_manifestless() -> Result<()> {
        let root = format!("{}/fixtures/clip_manifestless_held/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;

        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size")?,
                    Some(5.0),
                    &lerp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Float(50.0))
        );
        assert!(matches!(
            cache
                .resolve_value_source(&graph.read_view(), &sdf::path("/Model.size")?, false)?
                .answer()
                .source,
            AttributeValueSource::PerTime
        ));
        Ok(())
    }

    /// Between two active clips a value interpolates across the activation, as
    /// C++ does: samples 0:1/20:3 and 0:5/20:7 switching at 10 give 3.5 at 5.
    #[test]
    fn clip_switch_interpolates() -> Result<()> {
        let directory = tempfile::tempdir()?;
        fs::write(
            directory.path().join("root.usda"),
            r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@a.usda@, @b.usda@]
            double2[] active = [(0, 0), (10, 1)]
            string primPath = "/Model"
        }
    }
) {
    float size
}
"#,
        )?;
        for (name, first, last) in [("a", 1, 3), ("b", 5, 7)] {
            fs::write(
                directory.path().join(format!("{name}.usda")),
                format!("#usda 1.0\ndef \"Model\" {{\n    float size.timeSamples = {{0: {first}, 20: {last}}}\n}}\n"),
            )?;
        }
        let (mut graph, mut cache) = collected_stack(directory.path().join("root.usda").to_str().unwrap());
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        for (time, expected) in [
            (0.0, 1.0),
            (5.0, 3.5),
            (9.0, 5.5),
            (10.0, 6.0),
            (15.0, 6.5),
            (20.0, 7.0),
        ] {
            assert_eq!(
                cache
                    .value_at(
                        &graph.read_view(),
                        &sdf::path("/Model.size")?,
                        Some(time),
                        &lerp,
                        ValueRead::default(),
                        false
                    )
                    .map(Gated::answer)?,
                TimedValue::Value(Value::Float(expected))
            );
        }
        Ok(())
    }

    /// A participating clip set reports each clip's activation time. The held
    /// set contributes both activations and neither clip's samples — clip0's
    /// sole sample maps to stage 50, outside its `[0, 10)` window, and clip1
    /// authors none. A manifest that omits an attribute does not source it, so
    /// `extra` falls through to the arc's own samples.
    #[test]
    fn clip_sample_times_boundaries() -> Result<()> {
        let held = format!("{}/fixtures/clip_manifestless_held/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&held);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        assert_eq!(
            cache
                .time_sample_times(&graph.read_view(), &sdf::path("/Model.size")?, false)?
                .answer(),
            Some(vec![0.0, 10.0])
        );

        let arc = format!("{}/fixtures/clip_undeclared_arc/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&arc);
        open_clips(&mut graph, &mut cache, "/Model.extra")?;
        let extra = cache
            .time_sample_times(&graph.read_view(), &sdf::path("/Model.extra")?, false)?
            .answer();
        assert_eq!(extra, Some(vec![3.0]));
        Ok(())
    }

    /// With `interpolateMissingClipValues`, a gap is filled by interpolating
    /// across the surrounding contributing clips (spec 12.3.4.7): the empty
    /// middle clip at `t=15` interpolates `0.0` (t=0 clip) and `100.0`
    /// (t=20 clip) to `75.0`.
    #[test]
    fn interpolate_missing_clip_values_across_clips() -> Result<()> {
        let root = format!("{}/fixtures/clip_missing_interp/root.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &lerp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(0.0)));
        assert_eq!(size(&mut cache, 15.0)?, TimedValue::Value(Value::Float(75.0)));
        assert_eq!(size(&mut cache, 20.0)?, TimedValue::Value(Value::Float(100.0)));
        Ok(())
    }

    /// Instances sharing a prototype compose their subtree once: every
    /// instance's descendants redirect into the shared prototype namespace, so
    /// the descendant is indexed under `/__Prototype_N` and never under an
    /// instance's own path (spec 11.3.3).
    #[test]
    fn instances_share_prototype() -> Result<()> {
        let root = format!("{}/fixtures/instancing_shared.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        // Query /A first so it mints /__Prototype_1 for its key.
        let size = |cache: &mut IndexCache, p: &str| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path(p).unwrap(),
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(
            size(&mut cache, "/A/Child.size")?,
            TimedValue::Value(vt::Value::Double(5.0))
        );
        assert_eq!(
            size(&mut cache, "/B/Child.size")?,
            TimedValue::Value(vt::Value::Double(5.0))
        );
        assert_eq!(
            size(&mut cache, "/C/Child.size")?,
            TimedValue::Value(vt::Value::Double(9.0))
        );

        // /A and /B share /__Prototype_1; /C uses /__Prototype_2. The shared
        // subtree composes once in each prototype namespace, and no instance's
        // own descendant path is ever indexed.
        assert!(cache.is_indexed(&sdf::path("/__Prototype_1/Child")?));
        assert!(cache.is_indexed(&sdf::path("/__Prototype_2/Child")?));
        assert!(!cache.is_indexed(&sdf::path("/A/Child")?));
        assert!(!cache.is_indexed(&sdf::path("/B/Child")?));
        assert!(!cache.is_indexed(&sdf::path("/C/Child")?));
        Ok(())
    }

    /// Reading a deep instance-proxy value composes the shared prototype subtree
    /// once: the instance-ness check on an intermediate proxy prim redirects to
    /// the shared `/__Prototype_N` index instead of composing a throwaway literal
    /// index per instance, so no intermediate proxy path is ever indexed (spec
    /// 11.3.3).
    #[test]
    fn proxy_descendants_share_prototype() -> Result<()> {
        let root = format!("{}/fixtures/instancing_deep.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
        let v = |cache: &mut IndexCache, p: &str| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path(p).unwrap(),
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };

        // Reading the deep value walks the proxy ancestors (/A/Mid, /B/Mid),
        // testing each for instance-ness.
        assert_eq!(
            v(&mut cache, "/A/Mid/Leaf.v")?,
            TimedValue::Value(vt::Value::Double(1.0))
        );
        assert_eq!(
            v(&mut cache, "/B/Mid/Leaf.v")?,
            TimedValue::Value(vt::Value::Double(1.0))
        );

        // The shared subtree composes once, under the prototype namespace.
        assert!(cache.is_indexed(&sdf::path("/__Prototype_1/Mid")?));
        assert!(cache.is_indexed(&sdf::path("/__Prototype_1/Mid/Leaf")?));
        // No intermediate proxy prim is composed literally at an instance path.
        for p in ["/A/Mid", "/B/Mid", "/A/Mid/Leaf", "/B/Mid/Leaf"] {
            assert!(!cache.is_indexed(&sdf::path(p)?), "{p} must not be indexed literally");
        }
        Ok(())
    }

    /// A path the population mask hides is not populated, and answering that
    /// composes nothing, not even the parent the mask exposes.
    #[test]
    fn masked_path_composes_nothing() -> Result<()> {
        let (graph, _) = in_memory_stack("#usda 1.0\ndef \"Keep\" {\n    def \"Sub\" {}\n    def \"Other\" {}\n}\n");
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::new(["/Keep/Sub"])?,
            Diagnostics::default(),
        );
        assert!(!cache.is_populated(&graph.read_view(), &sdf::path("/Keep/Other")?)?);
        for path in ["/Keep", "/Keep/Other"] {
            assert!(!cache.is_indexed(&sdf::path(path)?), "{path} must not compose");
        }
        Ok(())
    }

    /// A prototype-namespace path asked about before any instance registers
    /// its prototype composes nothing, and the answer is not kept: once
    /// `/A/Mid` registers the prototype, the same queries see its content.
    #[test]
    fn prototype_path_before_registration() -> Result<()> {
        let root = format!("{}/fixtures/instancing_deep.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let mid = sdf::path("/__Prototype_1/Mid")?;
        assert!(!cache.is_populated(&graph.read_view(), &mid)?);
        assert_eq!(cache.effective_prim(&graph.read_view(), &mid)?, mid);
        assert!(cache.own_status(&graph.read_view(), &mid)?.is_none());

        assert_eq!(cache.effective_prim(&graph.read_view(), &sdf::path("/A/Mid")?)?, mid);
        assert!(
            cache.is_populated(&graph.read_view(), &mid)?,
            "the registered prototype holds Mid"
        );
        assert_eq!(cache.effective_prim(&graph.read_view(), &mid)?, mid);
        assert!(
            cache
                .own_status(&graph.read_view(), &mid)?
                .is_some_and(|own| own.active)
        );
        Ok(())
    }

    /// A nested instance inside a prototype namespace mints its own prototype and
    /// its descendants redirect onto it: both an outer proxy (`/A/Nested/Leaf`)
    /// and the prototype-namespace path (`/__Prototype_1/Nested/Leaf`) resolve
    /// through the nested prototype, so the nested descendant never composes in
    /// place under the outer prototype (spec 11.3.3).
    #[test]
    fn nested_prototype_proxy_redirects() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_in_prototype.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
        let v = |cache: &mut IndexCache, p: &str| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path(p).unwrap(),
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };

        // /A mints /__Prototype_1 (for /Outer); the nested instance mints
        // /__Prototype_2 (for /Inner). Both the outer proxy and the
        // prototype-namespace path resolve the nested leaf.
        assert_eq!(
            v(&mut cache, "/A/Nested/Leaf.v")?,
            TimedValue::Value(vt::Value::Double(3.0))
        );
        assert_eq!(
            v(&mut cache, "/__Prototype_1/Nested/Leaf.v")?,
            TimedValue::Value(vt::Value::Double(3.0))
        );

        // Both redirect to the nested prototype; neither the prototype-namespace
        // nested descendant nor the outer proxy is composed in place.
        assert!(cache.is_indexed(&sdf::path("/__Prototype_2/Leaf")?));
        assert!(!cache.is_indexed(&sdf::path("/__Prototype_1/Nested/Leaf")?));
        assert!(!cache.is_indexed(&sdf::path("/A/Nested/Leaf")?));

        // The nested instance reached via the instance namespace (/A/Nested) and
        // via the prototype namespace (/__Prototype_1/Nested) is the same shared
        // composition, so both resolve to one nested prototype — exactly two
        // prototypes total, not three.
        assert_eq!(
            cache.prototype_of(&graph.read_view(), &sdf::path("/A/Nested")?)?,
            cache.prototype_of(&graph.read_view(), &sdf::path("/__Prototype_1/Nested")?)?,
        );
        assert_eq!(cache.prototypes().len(), 2);
        Ok(())
    }

    /// A nested instance has one registry identity — its prim inside the
    /// enclosing prototype — whatever route reached it (spec 11.3.3). Querying
    /// through each outer instance's proxy and through the prototype namespace,
    /// in any order and on a fresh cache each time, registers that one instance,
    /// while the outer prototype keeps reporting both of its own.
    #[test]
    fn nested_identity_query_order() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_in_prototype.usda", manifest_dir());
        let orders = [
            ["/A/Nested", "/B/Nested", "/__Prototype_1/Nested"],
            ["/B/Nested", "/__Prototype_1/Nested", "/A/Nested"],
            ["/A/Nested", "/__Prototype_1/Nested", "/B/Nested"],
        ];
        for order in orders {
            let (graph, mut cache) = single_layer_stack(&root);
            for queried in order {
                cache.prototype_of(&graph.read_view(), &sdf::path(queried)?)?;
            }
            let outer = cache
                .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
                .expect("/A is an instance");
            let nested = cache
                .prototype_of(&graph.read_view(), &sdf::path("/A/Nested")?)?
                .expect("the nested proxy is an instance");
            assert_eq!(
                cache.instances_of(&nested),
                vec![outer.append_path("Nested")?],
                "nested identity for {order:?}"
            );
            assert_eq!(
                cache.instances_of(&outer),
                vec![sdf::path("/A")?, sdf::path("/B")?],
                "outer instances for {order:?}"
            );
        }
        Ok(())
    }

    /// Prototypes nested three deep are each seeded from the prototype above,
    /// so a change at the outermost instance drops the whole chain (spec
    /// 11.3.3), not just the prototype the change path is registered under.
    #[test]
    fn nested_chain_invalidates() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_chain.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/A/Inner/Nested/Leaf.v")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(1.0))
        );
        assert_eq!(cache.prototypes().len(), 3, "one prototype per nesting level");

        cache.invalidate_prototypes(&[sdf::path("/A")?]);
        assert!(
            cache.prototypes().is_empty(),
            "every prototype in the chain drops: {:?}",
            cache.prototypes()
        );

        // The chain re-registers from scratch and resolves again, so the drop
        // left behind no stale index, redirection, or key.
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/A/Inner/Nested/Leaf.v")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(1.0))
        );
        assert_eq!(cache.prototypes().len(), 3);
        Ok(())
    }

    /// The victim list a drop is given cannot name the prototypes it retires: the
    /// cascade reaches them through the registry, and a `/__Prototype_N` root is
    /// in a namespace no instance path prefixes. `drop_index_victims` hands them
    /// back so a caller reporting the invalidation can name them.
    #[test]
    fn drop_victims_returns_retired() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_chain.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        cache
            .value_at(
                &graph.read_view(),
                &sdf::path("/A/Inner/Nested/Leaf.v")?,
                Some(0.0),
                &interp,
                ValueRead::default(),
                false,
            )
            .map(Gated::answer)?;
        let registered = cache.prototypes();
        assert_eq!(registered.len(), 3, "one prototype per nesting level");

        let mut expected = registered;
        // The instances of each: the victim, and the nested ones inside the
        // enclosing prototypes.
        expected.extend([
            sdf::path("/A")?,
            sdf::path("/__Prototype_1/Inner")?,
            sdf::path("/__Prototype_2/Nested")?,
        ]);
        expected.sort();
        let mut reported = cache.drop_index_victims(vec![sdf::path("/A")?]);
        reported.sort();
        reported.dedup();
        assert_eq!(
            reported, expected,
            "the victim, every root the cascade retired, and their instances"
        );
        Ok(())
    }

    /// A prim that adds no arc of its own holds its parent's node data, and so
    /// does a prim inside an instance, whose opinions at the instance's own
    /// namespace are inerted per prim.
    #[test]
    fn child_shares_node_data() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_chain.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        let (deep, leaf) = (sdf::path("/Deep")?, sdf::path("/Deep/Leaf")?);
        cache.ensure_index(&graph.read_view(), &leaf)?;
        assert!(
            cache
                .cached(&leaf)
                .graph()
                .shares_data_with(cache.cached(&deep).graph())
        );

        cache
            .value_at(
                &graph.read_view(),
                &sdf::path("/A/Inner/Nested/Leaf.v")?,
                Some(0.0),
                &interp,
                ValueRead::default(),
                false,
            )
            .map(Gated::answer)?;
        let shared_below_prototype = cache.prototypes().iter().any(|prototype| {
            let child = prototype.append_path("Leaf").expect("a prim path");
            cache.is_indexed(&child)
                && cache
                    .cached(&child)
                    .graph()
                    .shares_data_with(cache.cached(prototype).graph())
        });
        assert!(
            shared_below_prototype,
            "a prototype's child holds the prototype's node data"
        );

        let stats = cache.graph_stats();
        assert!(stats.shared < stats.graphs, "{stats:?}");
        Ok(())
    }

    /// A nested instance whose reference targets a sub-root prim composes from
    /// its prim inside the enclosing prototype (spec 11.3.3): seeding the nested
    /// prototype from the outer proxy's own namespace instead leaves its
    /// descendants with no contributing specs.
    #[test]
    fn nested_subroot_proxy() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_subroot.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        // /A mints /__Prototype_1 for /Outer; the nested instance mints
        // /__Prototype_2 for /Library/Inner, and the outer proxy's descendant
        // stands in for a prim there.
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/A/Nested/Leaf.v")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(3.0))
        );
        assert_eq!(
            cache.prim_in_prototype(&graph.read_view(), &sdf::path("/A/Nested/Leaf")?)?,
            Some(sdf::path("/__Prototype_2/Leaf")?)
        );

        // The nested instance is never composed at the proxy path, and reaching
        // it through the instance namespace or the prototype namespace yields
        // one prototype — two in total, not three.
        assert!(!cache.is_indexed(&sdf::path("/A/Nested")?));
        assert_eq!(
            cache.prototype_of(&graph.read_view(), &sdf::path("/A/Nested")?)?,
            cache.prototype_of(&graph.read_view(), &sdf::path("/__Prototype_1/Nested")?)?,
        );
        assert_eq!(cache.prototypes().len(), 2);
        Ok(())
    }

    /// A reference nested inside the prototype (below the instanceable arc) is
    /// shared (spec 11.3.3): its opinions reach the instance through the direct
    /// instanceable arc, so they survive in the instance's child names and
    /// descendants. The structural trunk partition keeps it shared on two counts:
    /// the arc is authored on the prim it targets rather than above the instance,
    /// and its parent (the prototype root) is not on the instance trunk.
    #[test]
    fn nested_reference_in_prototype_shared() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_reference.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let inst = sdf::path("/World/Inst")?;

        // The instance is at namespace depth 2 and is a real instance.
        assert!(
            cache.is_instance(&graph.read_view(), &inst)?,
            "/World/Inst resolves as an instance"
        );

        // Child names come from the shared prototype: ProtoChild from /Proto and
        // OtherChild from the nested /Other reference (the leaked case the flat
        // depth proxy dropped).
        let children = cache.prim_children(&graph.read_view(), &inst)?;
        assert!(
            children.iter().any(|t| t.as_str() == "ProtoChild"),
            "prototype child must appear: {children:?}"
        );
        assert!(
            children.iter().any(|t| t.as_str() == "OtherChild"),
            "nested-reference child must appear: {children:?}"
        );

        // The nested reference's opinions resolve on the shared descendant.
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/World/Inst/OtherChild.size")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(7.0)),
            "nested-reference descendant value survives in the shared subtree"
        );
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/World/Inst.otherAttr")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(5.0)),
            "nested-reference attribute survives on the instance root"
        );
        Ok(())
    }

    /// An instanceable prim reached through a reference on a non-root prim
    /// materializes the same prototype as one reached through a reference on a
    /// root prim (spec 11.3.3): the depth of the prim carrying the outer
    /// reference does not change what composes. The instanceable arc is authored
    /// in the referenced namespace, so its namespace depth is shallower than the
    /// nested instance's stage depth and must be told apart from the outer
    /// reference by where its arc was introduced relative to the instance.
    #[test]
    fn ancestral_reference_prototype() -> Result<()> {
        let root = format!("{}/fixtures/instancing_ancestral_reference.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        // The instance one level below the root and the instance at the root are
        // the same shared composition, so they share a single prototype.
        let shallow = cache.prototype_of(&graph.read_view(), &sdf::path("/Shallow/A")?)?;
        let deep = cache.prototype_of(&graph.read_view(), &sdf::path("/Deep/G/A")?)?;
        assert_eq!(shallow, deep, "nesting the referencing prim must not change the key");
        let proto = deep.expect("nested instance resolves a prototype");
        assert_eq!(cache.prototypes(), vec![proto.clone()]);

        // The prototype materializes: the instanceable arc stayed shared, so the
        // referenced subtree is there rather than an empty root.
        assert_eq!(
            cache.prim_children(&graph.read_view(), &proto)?,
            vec![Token::from("ProtoChild")]
        );
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/__Prototype_1.protoAttr")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(3.0)),
        );

        // And the nested instance's own namespace serves that shared content.
        assert_eq!(
            cache.prim_children(&graph.read_view(), &sdf::path("/Deep/G/A")?)?,
            vec![Token::from("ProtoChild")]
        );
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Deep/G/A/ProtoChild.size")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(7.0)),
        );
        Ok(())
    }

    /// A prototype root whose shared content carries `instanceable = true` — the
    /// opinion an asset authors on the prim its referencing layer targets — is
    /// still not an instance (spec 11.3.3). The opinion describes the prims that
    /// share the prototype, so the prototype keeps it as content but mints no
    /// prototype of its own and composes its plain content in place.
    #[test]
    fn prototype_root_instanceable() -> Result<()> {
        let root = format!(
            "{}/fixtures/instancing_prototype_root_instanceable.usda",
            manifest_dir()
        );
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        let proto = cache
            .prototype_of(&graph.read_view(), &sdf::path("/World/Place")?)?
            .expect("the referencing prim is an instance");

        // The opinion resolves true on the prototype root, yet the root is not an
        // instance and so mints nothing further.
        assert_eq!(
            cache.cached(&proto).resolve_field(
                FieldKey::Instanceable.as_str(),
                &graph.read_view(),
                None,
                AssetMode::Resolve,
                &mut Diagnostics::default()
            )?,
            Some(Value::Bool(true)),
            "the instanceable opinion is shared content of the prototype"
        );
        assert!(
            !cache.is_instance(&graph.read_view(), &proto)?,
            "a prototype root is never an instance"
        );
        assert_eq!(cache.prototype_of(&graph.read_view(), &proto)?, None);
        assert_eq!(cache.prototypes(), vec![proto.clone()]);

        // Its content composes in place rather than redirecting back through it.
        assert_eq!(
            cache.prim_children(&graph.read_view(), &proto)?,
            vec![Token::from("BodyChild")]
        );
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/__Prototype_1.bodyAttr")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(4.0)),
        );
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/World/Place.bodyAttr")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(4.0)),
        );
        Ok(())
    }

    /// The single-layer stack of the fixture `name`, and the prototype its
    /// instance `/A` registers.
    fn prototype_of_a(name: &str) -> Result<(LayerGraph, IndexCache, Path)> {
        let (graph, mut cache) = single_layer_stack(&format!("{}/fixtures/{name}", manifest_dir()));
        let proto = cache
            .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
            .expect("A is an instance");
        Ok((graph, cache, proto))
    }

    /// A property authored at an instance root is local to the instance, so
    /// the prototype's index composes only the referenced value (spec 11.3.3).
    /// The stage reads a prototype root through an empty index; this is the
    /// source index its children deepen.
    #[test]
    fn root_inerts_instance_overrides() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_root_override.usda")?;
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        let value = |cache: &mut IndexCache, name: &str| -> Result<TimedValue> {
            Ok(cache
                .value_at(
                    &graph.read_view(),
                    &proto.append_property(name)?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)?)
        };
        assert_eq!(value(&mut cache, "shared")?, TimedValue::Value(Value::Double(1.0)));
        assert_eq!(value(&mut cache, "rootOnly")?, TimedValue::Fallback);
        Ok(())
    }

    /// A variant selected on an instance defines its prototype, so the
    /// prototype's index keeps the opinion authored inside it: rebasing the
    /// root must not move the spec lookup off `/A{v=x}` (spec 11.3.3).
    #[test]
    fn root_keeps_variant_opinions() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_variant_root.usda")?;
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;

        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &proto.append_property("picked")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Double(5.0))
        );
        Ok(())
    }

    /// Targets authored at a prototype's source root translate into the
    /// prototype namespace through the root rebase (`rebase_root`), not into
    /// the canonical instance's (spec 11.3.3 + 12.4).
    #[test]
    fn root_target_remap() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_root_target.usda")?;

        assert_eq!(
            cache.relationship_targets(&graph.read_view(), &proto.append_property("myrel")?)?,
            vec![proto.append_path("Target")?]
        );
        assert_eq!(
            cache.connection_paths(&graph.read_view(), &proto.append_property("inputs:in")?)?,
            vec![proto.append_property("outputs:out")?]
        );
        Ok(())
    }

    /// Every opinion authored on a prototype's referenced source is in the
    /// prototype's index, the one the stage reads as empty for the root (spec
    /// 11.3.3).
    #[test]
    fn root_source_opinions() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_root_empty.usda")?;

        assert_eq!(
            cache.resolve_field(&graph.read_view(), &proto, FieldKey::TypeName.as_str())?,
            Some(Value::Token("Scope".into()))
        );
        assert_eq!(
            cache.api_schemas(&graph.read_view(), &proto)?,
            vec![Token::from("ExampleAPI")]
        );
        assert_eq!(
            cache
                .time_samples(
                    &graph.read_view(),
                    &proto.append_property("animated")?,
                    AssetMode::Resolve,
                    false
                )?
                .map(|samples| samples.len()),
            Some(2)
        );
        assert_eq!(
            cache.relationship_targets(&graph.read_view(), &proto.append_property("myrel")?)?,
            vec![proto.append_path("Child")?]
        );
        assert_eq!(
            cache.connection_paths(&graph.read_view(), &proto.append_property("inputs:in")?)?,
            vec![proto.append_property("outputs:out")?]
        );
        assert_eq!(
            cache.variant_selections(&graph.read_view(), &proto)?,
            vec![("v".to_string(), "x".to_string())]
        );
        assert!(!cache.prim_stack(&graph.read_view(), &proto)?.is_empty());
        assert!(cache.has_composition_arc(&graph.read_view(), &proto)?);
        Ok(())
    }

    /// A prototype root is active and populated whatever its source says: the
    /// instance's `active = true` is instance-local, so the source index still
    /// reads the referenced `false` (spec 11.3.3).
    #[test]
    fn root_active_over_source() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_inactive_source.usda")?;

        assert_eq!(
            cache.resolve_field(&graph.read_view(), &proto, FieldKey::Active.as_str())?,
            Some(Value::Bool(false)),
            "the source keeps the referenced opinion"
        );
        assert!(cache.is_active(&graph.read_view(), &proto)?);
        assert!(cache.is_populated(&graph.read_view(), &proto.append_path("Child")?)?);
        Ok(())
    }

    /// `instances_of` is sorted by path, so the result is independent of the
    /// order instances were registered (spec 11.3.3).
    #[test]
    fn instances_of_sorted() -> Result<()> {
        let root = format!("{}/fixtures/instancing_shared.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);

        // Register /B before /A so registration order is [/B, /A].
        let proto = cache.prototype_of(&graph.read_view(), &sdf::path("/B")?)?.unwrap();
        assert_eq!(
            cache.prototype_of(&graph.read_view(), &sdf::path("/A")?)?,
            Some(proto.clone())
        );

        // The returned instances are still sorted by path.
        assert_eq!(cache.instances_of(&proto), vec![sdf::path("/A")?, sdf::path("/B")?]);
        Ok(())
    }

    /// A significant change (here, flipping `instanceable`) clears the
    /// prototype registry so stale instance-to-prototype mappings do not
    /// persist (spec 11.3.3).
    #[test]
    fn instance_change_invalidates_prototypes() -> Result<()> {
        let root = format!("{}/fixtures/instancing_shared.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        let root_id = graph.root_id().unwrap();

        assert!(cache.prototype_of(&graph.read_view(), &sdf::path("/A")?)?.is_some());
        assert!(!cache.prototypes().is_empty());

        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&sdf::path("/A")?)
            .note(sdf::FieldKey::Instanceable.as_str(), sdf::FieldChange::Value);
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert!(cache.prototypes().is_empty());
        Ok(())
    }

    /// A plain inert `over` authored after a prim was queried as empty must
    /// become visible: the spec-tier rescan refreshes the cached site's
    /// `has_specs` in place (or drops a nodeless stale index), so the next
    /// query sees the spec without a significant subtree rebuild.
    #[test]
    fn inert_add_recomposes() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"A\" {}\n");
        let root_id = graph.root_id().unwrap();

        // Query a prim no layer authors: cached as an empty index.
        assert!(!cache.has_spec(&graph.read_view(), &sdf::path("/Foo")?)?);

        // Author an inert `over "Foo"` into the root layer.
        edit_layer(graph.handle(root_id), |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Foo", sdf::Specifier::Over, "")?;
            Ok(())
        })?;

        // Drive the inert add through the change pipeline.
        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&sdf::path("/Foo")?).flags = sdf::ChangeFlags::ADD_INERT_PRIM;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        // The spec-tier rescan made the new opinion visible.
        assert!(cache.has_spec(&graph.read_view(), &sdf::path("/Foo")?)?);
        Ok(())
    }

    /// An `over` authored together with a composition arc recomposes despite
    /// the inert specifier: the change record surfaces `references` in
    /// `info_changed` (only the auto-stamped `specifier` folds into the add), so
    /// the classifier treats the inert add as significant.
    #[test]
    fn inert_add_with_arc_recomposes() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"Class\" { int x = 5 }\n");
        let root_id = graph.root_id().unwrap();
        let inst = sdf::path("/Inst")?;

        // Query /Inst before it exists: cached as empty, composing no arc.
        assert!(!cache.has_composition_arc(&graph.read_view(), &inst)?);

        // Author `over "Inst" ( references = </Class> )` through the recording proxy.
        let cl = edit_layer(graph.handle(root_id), |l| {
            let data = l.data_mut();
            data.create_spec(inst.clone(), sdf::SpecType::Prim);
            data.set_field(
                &inst,
                sdf::FieldKey::Specifier.as_str(),
                Value::Specifier(sdf::Specifier::Over),
            );
            let refs = sdf::ReferenceListOp::explicit([sdf::Reference {
                prim_path: sdf::path("/Class").unwrap(),
                ..Default::default()
            }]);
            data.set_field(&inst, sdf::FieldKey::References.as_str(), Value::ReferenceListOp(refs));
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        // The reference is composed, not skipped by an in-place spec refresh.
        assert!(cache.has_composition_arc(&graph.read_view(), &inst)?);
        Ok(())
    }

    /// Erasing an `over` that carried a composition arc recomposes: the change
    /// record carries the removed `references` field, so the classifier
    /// treats the inert removal as significant and the arc is torn down.
    #[test]
    fn inert_remove_of_arc_recomposes() -> Result<()> {
        let (mut graph, mut cache) =
            in_memory_stack("#usda 1.0\ndef \"Class\" { int x = 5 }\nover \"Inst\" ( references = </Class> ) {}\n");
        let root_id = graph.root_id().unwrap();
        let inst = sdf::path("/Inst")?;

        // The reference composes initially.
        assert!(cache.has_composition_arc(&graph.read_view(), &inst)?);

        // Erase the /Inst spec through the recording proxy and drive the removal.
        let cl = edit_layer(graph.handle(root_id), |l| {
            l.data_mut().erase_spec(&inst);
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        // The arc is gone, not left dangling by an in-place spec refresh.
        assert!(!cache.has_composition_arc(&graph.read_view(), &inst)?);
        Ok(())
    }

    /// An inert `over` add into a stronger sublayer is a spec-tier change that
    /// refreshes the memoized spec stack in place: the new site joins the prim
    /// stack ahead of the weaker one, and the refreshed stack matches a
    /// from-scratch composition of the edited layers.
    #[test]
    fn spec_tier_refresh_updates_prim_stack() -> Result<()> {
        let root = parse_named_layer("root.usd", "#usda 1.0\n(\n    subLayers = [@weak.usd@]\n)\n");
        let weak = parse_named_layer("weak.usd", "#usda 1.0\ndef \"A\" { custom int x = 1 }\n");
        let mut graph = LayerGraph::from_layers(vec![root, weak], 0, sdf::LayerRegistry::default());
        let root_id = graph.id_of("root.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        // Before the edit only the weak sublayer authors /A.
        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![("weak.usd".to_string(), a.clone())]
        );

        // Author an inert `over "A"` into the strong root layer.
        let cl = edit_layer(graph.handle(root_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/A")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        assert!(
            changes.cache.did_change_specs.contains(&(root_id, a.clone())),
            "an inert over add routes through the spec tier"
        );
        changes.apply(&mut cache, &mut graph);

        // The refreshed spec stack lists the strong site first and equals a fresh
        // composition of the same layers.
        let refreshed = cache.prim_stack(&graph.read_view(), &a)?;
        assert_eq!(
            sites(refreshed.clone()),
            vec![("root.usd".to_string(), a.clone()), ("weak.usd".to_string(), a.clone())],
            "the spec-tier refresh adds the new strong site to the prim stack"
        );
        let mut fresh = fresh_cache();
        assert_eq!(
            refreshed,
            fresh.prim_stack(&graph.read_view(), &a)?,
            "in-place refresh matches a fresh build"
        );
        Ok(())
    }

    /// The splice places each refreshed run by node, not by arrival order.
    ///
    /// `/A` references `/Src`, which inherits `/SrcClass`, so the reference
    /// grafts an implied class node into the *root* layer stack. That node is
    /// created after the reference node it came from, yet inherits outrank
    /// references — so one round refreshing both hands the splice runs whose
    /// arena order contradicts the strength order it walks.
    #[test]
    fn splice_ignores_arena_order() -> Result<()> {
        let root = parse_named_layer(
            "root.usd",
            "#usda 1.0\n(\n    subLayers = [@mid.usd@]\n)\nover \"SrcClass\" { custom int rc = 1 }\ndef \"A\" (\n    references = @src.usd@</Src>\n)\n{\n}\n",
        );
        let mid = parse_named_layer("mid.usd", "#usda 1.0\n");
        let src = parse_named_layer(
            "src.usd",
            "#usda 1.0\n(\n    subLayers = [@srcmid.usd@]\n)\nclass \"SrcClass\" { custom int c = 1 }\ndef \"Src\" (\n    inherits = </SrcClass>\n)\n{\n    custom int x = 1\n}\n",
        );
        let srcmid = parse_named_layer("srcmid.usd", "#usda 1.0\n");
        let mut graph = LayerGraph::from_layers(vec![root, mid, src, srcmid], 0, sdf::LayerRegistry::default());
        let mid_id = graph.id_of("mid.usd").unwrap();
        let srcmid_id = graph.id_of("srcmid.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;
        let class = sdf::path("/SrcClass")?;
        let src_path = sdf::path("/Src")?;
        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![
                ("root.usd".to_string(), a.clone()),
                ("root.usd".to_string(), class.clone()),
                ("src.usd".to_string(), src_path.clone()),
                ("src.usd".to_string(), class.clone()),
            ],
        );

        // One round, two sites: an inert `over` on the implied class node's
        // stack and one on the reference node's, each extending a run whose
        // node keeps the specs it already had.
        let cl_mid = edit_layer(graph.handle(mid_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/SrcClass")?;
            Ok(())
        })
        .unwrap();
        let cl_srcmid = edit_layer(graph.handle(srcmid_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/Src")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(
            &cache,
            &graph,
            &[
                LayerChanges::plain(mid_id, &cl_mid),
                LayerChanges::plain(srcmid_id, &cl_srcmid),
            ],
        );
        changes.apply(&mut cache, &mut graph);

        // Read before the query below would recompose it: the index is still
        // cached, so this round took the in-place refresh the splice serves and
        // not the significant tier's drop.
        assert!(
            cache.store.index_at(&a).is_some(),
            "the spec tier must refresh the index in place",
        );
        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![
                ("root.usd".to_string(), a.clone()),
                ("root.usd".to_string(), class.clone()),
                ("mid.usd".to_string(), class.clone()),
                ("src.usd".to_string(), src_path.clone()),
                ("srcmid.usd".to_string(), src_path),
                ("src.usd".to_string(), class),
            ],
            "each new site joined its own node's run, in strength order",
        );
        Ok(())
    }

    /// The splice keeps the runs of nodes no site named. `/A` composes its own
    /// local node plus a referenced one; an inert `over` added in a sublayer
    /// lands in the local node's run, in strength order, while the referenced
    /// node's entry stays exactly where it was.
    #[test]
    fn splice_keeps_reference_run() -> Result<()> {
        let root = parse_named_layer(
            "root.usd",
            "#usda 1.0\n(\n    subLayers = [@mid.usd@]\n)\ndef \"A\" (\n    references = @src.usd@</Src>\n)\n{\n}\n",
        );
        let mid = parse_named_layer("mid.usd", "#usda 1.0\n");
        let src = parse_named_layer("src.usd", "#usda 1.0\ndef \"Src\" { custom int x = 1 }\n");
        let mut graph = LayerGraph::from_layers(vec![root, mid, src], 0, sdf::LayerRegistry::default());
        let mid_id = graph.id_of("mid.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;
        let src_path = sdf::path("/Src")?;
        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![
                ("root.usd".to_string(), a.clone()),
                ("src.usd".to_string(), src_path.clone())
            ],
        );

        let cl = edit_layer(graph.handle(mid_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/A")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(mid_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![
                ("root.usd".to_string(), a.clone()),
                ("mid.usd".to_string(), a.clone()),
                ("src.usd".to_string(), src_path),
            ],
            "the new site joins the local run; the referenced node keeps its own",
        );
        Ok(())
    }

    /// A node that loses its last spec keeps its place in the graph but
    /// contributes nothing, so the splice must empty its run rather than leave
    /// the removed site standing. The local root never culls, so this refreshes
    /// in place instead of rebuilding.
    #[test]
    fn splice_empties_run() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\nover \"A\"\n{\n}\n");
        let root_id = graph.root_id().unwrap();
        let a = sdf::path("/A")?;
        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![("root.usda".to_string(), a.clone())]
        );

        let cl = edit_layer(graph.handle(root_id), |l| {
            l.data_mut().erase_spec(&sdf::path("/A").unwrap());
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert!(
            cache.prim_stack(&graph.read_view(), &a)?.is_empty(),
            "the removed site must leave the stack, not linger in it",
        );
        Ok(())
    }

    /// A single change round whose inert spec adds reach the same index through
    /// several sites stays correct. `/A` composes across three sublayers; adding an
    /// `over "A"` into two of them in one round produces two `(layer, /A)` sites
    /// that both reach index `/A`, and the batched rescan must compose the prim
    /// stack a fresh build would. Both sites reach the same node, which the
    /// refresh scans once and the splice rewrites once; the debug assert in
    /// `IndexStore::splice_spec_stacks` checks that result against a full
    /// rebuild, so this test guards the composed answer the batching must
    /// preserve.
    #[test]
    fn spec_refresh_multi_site() -> Result<()> {
        let root = parse_named_layer("root.usd", "#usda 1.0\n(\n    subLayers = [@mid.usd@, @weak.usd@]\n)\n");
        let mid = parse_named_layer("mid.usd", "#usda 1.0\n");
        let weak = parse_named_layer("weak.usd", "#usda 1.0\ndef \"A\" { custom int x = 1 }\n");
        let mut graph = LayerGraph::from_layers(vec![root, mid, weak], 0, sdf::LayerRegistry::default());
        let root_id = graph.id_of("root.usd").unwrap();
        let mid_id = graph.id_of("mid.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        // Only the weakest sublayer authors /A before the edit.
        assert_eq!(
            sites(cache.prim_stack(&graph.read_view(), &a)?),
            vec![("weak.usd".to_string(), a.clone())]
        );

        // In one change round author an inert `over "A"` into both the root and
        // the middle sublayer — two spec-tier sites that both reach index /A.
        let cl_root = edit_layer(graph.handle(root_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/A")?;
            Ok(())
        })
        .unwrap();
        let cl_mid = edit_layer(graph.handle(mid_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/A")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(
            &cache,
            &graph,
            &[
                LayerChanges::plain(root_id, &cl_root),
                LayerChanges::plain(mid_id, &cl_mid),
            ],
        );
        assert!(changes.cache.did_change_specs.contains(&(root_id, a.clone())));
        assert!(changes.cache.did_change_specs.contains(&(mid_id, a.clone())));
        changes.apply(&mut cache, &mut graph);

        // Both new sites joined the stack in strength order, matching a fresh
        // composition of the edited layers.
        let refreshed = cache.prim_stack(&graph.read_view(), &a)?;
        assert_eq!(
            sites(refreshed.clone()),
            vec![
                ("root.usd".to_string(), a.clone()),
                ("mid.usd".to_string(), a.clone()),
                ("weak.usd".to_string(), a.clone()),
            ],
            "the batched spec-tier refresh adds both new strong sites"
        );
        let mut fresh = fresh_cache();
        assert_eq!(
            refreshed,
            fresh.prim_stack(&graph.read_view(), &a)?,
            "in-place refresh matches a fresh build"
        );
        Ok(())
    }

    /// Authoring specs below a reference target's spec-less child recomposes
    /// a grandchild that seeded from the child's culled index, found through
    /// the child's site (C++ `DidChangeSpecs`), both when the specs appear in
    /// one round and when the deeper one follows.
    #[test]
    fn inert_add_reaches_descendant() -> Result<()> {
        for rounds in [
            &[&["/Ref/Child", "/Ref/Child/Grand"][..]][..],
            &[&["/Ref/Child"][..], &["/Ref/Child/Grand"][..]],
        ] {
            let root = parse_named_layer(
                "root.usd",
                "#usda 1.0
def \"A\" ( references = @base.usd@</Ref> ) {
  def \"Child\" {
    def \"Grand\" {}
  }
}
",
            );
            let base = parse_named_layer(
                "base.usd",
                "#usda 1.0
def \"Ref\" {}
",
            );
            let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
            let base_id = graph.id_of("base.usd").unwrap();
            let mut cache = fresh_cache();
            let grand = sdf::path("/A/Child/Grand")?;
            for paths in rounds {
                cache.prim_stack(&graph.read_view(), &grand)?;
                let cl = edit_layer(graph.handle(base_id), |l| {
                    let data = l.data_mut();
                    for path in *paths {
                        let path = sdf::path(path).unwrap();
                        data.create_spec(path.clone(), sdf::SpecType::Prim);
                        data.set_field(
                            &path,
                            sdf::FieldKey::Specifier.as_str(),
                            Value::Specifier(sdf::Specifier::Over),
                        );
                    }
                    Ok(())
                })
                .unwrap();
                let mut changes = Changes::new();
                changes.did_change(&cache, &graph, &[LayerChanges::plain(base_id, &cl)]);
                changes.apply(&mut cache, &mut graph);
            }
            assert_eq!(
                cache.prim_stack(&graph.read_view(), &grand)?,
                fresh_cache().prim_stack(&graph.read_view(), &grand)?,
                "{} rounds",
                rounds.len()
            );
        }
        Ok(())
    }

    /// Authoring a spec at a previously-empty arc target recomposes a dependent
    /// that had culled the arc: the spec-tier rescan drops the dependent so its
    /// rebuild un-culls the reference, which an in-place `has_specs` flip cannot.
    #[test]
    fn inert_add_unculls_dependent() -> Result<()> {
        // /A references a prim the base layer does not define, so the reference
        // is culled until the target is authored.
        let root = parse_named_layer(
            "root.usd",
            "#usda 1.0\ndef \"A\" ( references = @base.usd@</Empty> ) {}\n",
        );
        let base = parse_named_layer("base.usd", "#usda 1.0\ndef \"Other\" {}\n");
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let base_id = graph.id_of("base.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        // The empty target makes /A's reference culled — no composition arc.
        assert!(!cache.has_composition_arc(&graph.read_view(), &a)?);

        // Author `over "Empty"` into the base layer so the target now exists.
        let cl = edit_layer(graph.handle(base_id), |l| {
            let data = l.data_mut();
            data.create_spec(sdf::path("/Empty").unwrap(), sdf::SpecType::Prim);
            data.set_field(
                &sdf::path("/Empty").unwrap(),
                sdf::FieldKey::Specifier.as_str(),
                Value::Specifier(sdf::Specifier::Over),
            );
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(base_id, &cl)]);
        // The inert add routes through the spec tier (not a significant fanout),
        // so the rescan's un-cull path is what recomposes /A.
        assert!(
            changes
                .cache
                .did_change_specs
                .contains(&(base_id, sdf::path("/Empty")?))
        );
        changes.apply(&mut cache, &mut graph);

        // The reference un-culled: /A now composes the arc.
        assert!(cache.has_composition_arc(&graph.read_view(), &a)?);
        Ok(())
    }

    /// The same un-cull path works for an empty *inherit* target: authoring the
    /// class via an inert `over` recomposes the dependent, since the spec-tier
    /// rescan now sees the inherit as culled and rebuilds rather than flipping
    /// `has_specs` in place.
    #[test]
    fn inert_add_unculls_inherit() -> Result<()> {
        // /A inherits a class the layer does not define, so the inherit is culled
        // until the class is authored.
        let root = parse_named_layer("root.usd", "#usda 1.0\ndef \"A\" ( inherits = </_class_Foo> ) {}\n");
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        let root_id = graph.id_of("root.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        // The empty class makes /A's inherit culled — no composition arc.
        assert!(!cache.has_composition_arc(&graph.read_view(), &a)?);

        // Author `over "_class_Foo"` so the class now exists.
        let cl = edit_layer(graph.handle(root_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/_class_Foo")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        assert!(
            changes
                .cache
                .did_change_specs
                .contains(&(root_id, sdf::path("/_class_Foo")?))
        );
        changes.apply(&mut cache, &mut graph);

        // The inherit un-culled: /A now composes the arc.
        assert!(cache.has_composition_arc(&graph.read_view(), &a)?);
        Ok(())
    }

    /// An empty *specialize* target un-culls the same way: the culled
    /// copy-to-root node carries the dependency, so authoring the class
    /// recomposes the dependent.
    #[test]
    fn inert_add_unculls_specialize() -> Result<()> {
        let root = parse_named_layer("root.usd", "#usda 1.0\ndef \"A\" ( specializes = </_class_Foo> ) {}\n");
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        let root_id = graph.id_of("root.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        assert!(!cache.has_composition_arc(&graph.read_view(), &a)?);

        let cl = edit_layer(graph.handle(root_id), |l| {
            sdf::PrimSpecMut::over(l.data_mut(), "/_class_Foo")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        assert!(
            changes
                .cache
                .did_change_specs
                .contains(&(root_id, sdf::path("/_class_Foo")?))
        );
        changes.apply(&mut cache, &mut graph);

        assert!(cache.has_composition_arc(&graph.read_view(), &a)?);
        Ok(())
    }

    /// A descendant under an empty ancestral variant selection carries no variant
    /// node and reports no live composition arc. The parent's local variant arc
    /// is culled when its `{set=sel}` site authors nothing and erased from the
    /// parent's graph, which the descendant seeds from.
    #[test]
    fn empty_ancestral_variant_culled() -> Result<()> {
        // /A selects a variant its set never authors; /A/Child is authored
        // directly, so it composes under the empty ancestral selection.
        let (graph, mut cache) = in_memory_stack(
            "#usda 1.0\ndef \"A\" (\n    variantSets = \"v\"\n    variants = { string v = \"missing\" }\n) {\n  def \"Child\" { custom double x = 1 }\n  variantSet \"v\" = {\n    \"present\" {}\n  }\n}\n",
        );
        let child = sdf::path("/A/Child")?;

        // The child composes from its own opinion, not the empty variant.
        assert!(!cache.has_composition_arc(&graph.read_view(), &child)?);
        let index = cache.store.index_at(&child).expect("child index");
        assert!(
            index.all_nodes().all(|n| n.arc() != ArcType::Variant),
            "the empty ancestral variant target is not carried down"
        );
        Ok(())
    }

    /// Removing the final spec at an inherit target re-culls it. The contributing
    /// node loses its last spec, so the spec-tier rescan rebuilds and the now-empty
    /// target is culled and erased, its site recorded — the same representation
    /// as an always-empty target, which keeps a later re-add on the rebuild path
    /// rather than an in-place flip that would skip grafting.
    #[test]
    fn inert_remove_reculls_inherit() -> Result<()> {
        // /A inherits a class that exists only as an inert `over`, so the inherit
        // node contributes a spec.
        let (mut graph, mut cache) =
            in_memory_stack("#usda 1.0\ndef \"A\" ( inherits = </_class_Foo> ) {}\nover \"_class_Foo\" {}\n");
        let root_id = graph.root_id().unwrap();
        let a = sdf::path("/A")?;

        // The class exists, so /A composes the inherit.
        assert!(cache.has_composition_arc(&graph.read_view(), &a)?);

        // Erase the class's only spec — a purely inert removal.
        let cl = edit_layer(graph.handle(root_id), |l| {
            l.data_mut().erase_spec(&sdf::path("/_class_Foo").unwrap());
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        assert!(
            changes
                .cache
                .did_change_specs
                .contains(&(root_id, sdf::path("/_class_Foo")?))
        );
        changes.apply(&mut cache, &mut graph);

        // The emptied inherit composes as a culled node, just like an always-empty
        // target — the rescan rebuilt rather than flipping `has_specs` in place.
        assert!(!cache.has_composition_arc(&graph.read_view(), &a)?);
        let index = cache.store.index_at(&a).expect("index rebuilt on query");
        assert!(
            index.all_nodes().any(|n| n.arc() == ArcType::Inherit && n.is_culled()),
            "the emptied inherit target re-culled"
        );
        Ok(())
    }

    /// A reference to a *nested* missing target also recomposes when the target
    /// is authored. A sub-root target is grafted as a non-culled spec-less node
    /// (not the root case's culled node), so the spec-tier rescan refreshes its
    /// `has_specs` in place — no separate empty-target cull is needed.
    #[test]
    fn inert_add_recomposes_subroot_target() -> Result<()> {
        let root = parse_named_layer(
            "root.usd",
            "#usda 1.0\ndef \"A\" ( references = @base.usd@</Parent/Empty> ) {}\n",
        );
        let base = parse_named_layer("base.usd", "#usda 1.0\ndef \"Other\" {}\n");
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let base_id = graph.id_of("base.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        // The missing nested target makes /A's reference contribute nothing.
        assert!(!cache.has_composition_arc(&graph.read_view(), &a)?);

        // Author the nested target through the recording proxy.
        let cl = edit_layer(graph.handle(base_id), |l| {
            l.data_mut()
                .create_spec(sdf::path("/Parent/Empty").unwrap(), sdf::SpecType::Prim);
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(base_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        // /A now composes the reference.
        assert!(cache.has_composition_arc(&graph.read_view(), &a)?);
        Ok(())
    }

    /// Removing an inert `over` carrying `active = false` reactivates the prim:
    /// the change record carries the removed `active` field, so the classifier
    /// treats the removal as significant, the subtree recomposes from the weaker
    /// `def`, and `active` resolves to its default — the subtree is not left
    /// inactive after the opinion is gone.
    #[test]
    fn inert_remove_of_active_reactivates() -> Result<()> {
        // A strong layer deactivates /World with an inert over; the weak layer
        // it sublayers defines /World and its child.
        let strong = parse_named_layer(
            "strong.usda",
            "#usda 1.0\n(\n    subLayers = [@weak.usda@]\n)\nover \"World\" ( active = false ) {}\n",
        );
        let weak = parse_named_layer("weak.usda", "#usda 1.0\ndef \"World\" {\n  def \"Child\" {}\n}\n");
        let mut graph = LayerGraph::from_layers(vec![strong, weak], 0, sdf::LayerRegistry::default());
        let strong_id = graph.root_id().unwrap();
        let mut cache = fresh_cache();

        let world = sdf::path("/World")?;
        let has_child = |cache: &mut IndexCache, graph: &LayerView<'_>| -> Result<bool> {
            Ok(cache
                .prim_children(&graph.read_view(), &world)?
                .iter()
                .any(|c| c.as_str() == "Child"))
        };

        // The over is in effect: `active` resolves false, the child still composes.
        assert_eq!(
            cache.resolve_field(&graph.read_view(), &world, sdf::FieldKey::Active.as_str())?,
            Some(Value::Bool(false))
        );
        assert!(has_child(&mut cache, &graph.read_view())?);

        // Erase the over spec on the strong layer and drive the change the
        // layer derives from it.
        let cl = edit_layer(graph.handle(strong_id), |l| {
            l.data_mut().erase_spec(&world);
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(strong_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        // The active=false opinion is gone — the prim reactivates by default —
        // and the def-composed subtree survives.
        assert_eq!(
            cache.resolve_field(&graph.read_view(), &world, sdf::FieldKey::Active.as_str())?,
            None
        );
        assert!(cache.has_spec(&graph.read_view(), &world)?);
        assert!(has_child(&mut cache, &graph.read_view())?);
        Ok(())
    }

    /// Builds a sublayer chain authoring `opinions[i]` (strongest first) as
    /// `field` on `/World` of layer `i`.
    fn stacked_graph(field: &str, opinions: &[Value]) -> Result<(LayerGraph, Path)> {
        let world = sdf::path("/World")?;
        let mut layers = Vec::new();
        for (i, opinion) in opinions.iter().enumerate() {
            let text = if i + 1 < opinions.len() {
                format!(
                    "#usda 1.0\n(\n    subLayers = [@layer{}.usda@]\n)\nover \"World\" {{}}\n",
                    i + 1
                )
            } else {
                "#usda 1.0\ndef \"World\" {}\n".to_string()
            };
            let mut layer = parse_named_layer(&format!("layer{i}.usda"), &text);
            layer
                .edit(|l| {
                    l.data_mut().set_field(&world, field, opinion.clone());
                    Ok(())
                })
                .expect("authored");
            layers.push(layer);
        }
        Ok((LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::default()), world))
    }

    /// The field resolved across that stack.
    fn resolve_stacked(field: &str, opinions: &[Value]) -> Result<Option<Value>> {
        let (graph, world) = stacked_graph(field, opinions)?;
        Ok(fresh_cache().resolve_field(&graph.read_view(), &world, field)?)
    }

    /// A custom metadata field authored as a list op composes by folding its
    /// edits across layers (spec 12.2.6), resolving to a baked explicit list
    /// op.
    #[test]
    fn custom_list_op_folds() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "order",
                &[
                    Value::IntListOp(sdf::ListOp::prepended(vec![1])),
                    Value::IntListOp(sdf::ListOp::explicit(vec![2, 3])),
                ]
            )?,
            Some(Value::IntListOp(sdf::ListOp::explicit(vec![1, 2, 3])))
        );
        Ok(())
    }

    /// A path expression's `%_` composes the next-weaker opinion in, and the
    /// walk stops once no weaker reference remains.
    #[test]
    fn path_expr_composes_weaker() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/add// %_")),
                    Value::PathExpression(sdf::PathExpression::parse("/base//")),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/add// /base//")))
        );

        // Without a weaker reference the strongest opinion stands alone.
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/strong//")),
                    Value::PathExpression(sdf::PathExpression::parse("/base//")),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/strong//")))
        );
        Ok(())
    }

    /// A value block stops the `%_` chain; the surviving weaker reference
    /// resolves to the empty expression.
    #[test]
    fn path_expr_block_finalizes() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/add// %_")),
                    Value::ValueBlock,
                    Value::PathExpression(sdf::PathExpression::parse("/base//")),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/add//")))
        );
        Ok(())
    }

    /// An expression authored across an external reference arc translates
    /// into the root namespace: relative patterns anchor to the referenced
    /// prim first, and an atom outside the arc's domain drops to nothing.
    #[test]
    fn path_expr_maps_across_reference() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Inst\" ( references = @ref.usda@</Class> ) {}\n",
        );
        let mut reference = parse_named_layer("ref.usda", "#usda 1.0\ndef \"Class\" {}\n");
        let class = sdf::path("/Class")?;
        reference
            .edit(|l| {
                l.data_mut().set_field(
                    &class,
                    "expr",
                    Value::PathExpression(sdf::PathExpression::parse("child// /Class/Sets// /Elsewhere//")),
                );
                Ok(())
            })
            .unwrap();

        let graph = LayerGraph::from_layers(vec![root, reference], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        assert_eq!(
            cache.resolve_field(&graph.read_view(), &sdf::path("/Inst")?, "expr")?,
            Some(Value::PathExpression(sdf::PathExpression::parse(
                "/Inst/child// /Inst/Sets//"
            )))
        );
        Ok(())
    }

    /// A weaker opinion authored as a plain string parses into the `%_`
    /// chain, matching the lenient reads collection queries accept.
    #[test]
    fn path_expr_weaker_string() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/add// %_")),
                    Value::String("/base//".to_string()),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/add// /base//")))
        );
        Ok(())
    }

    /// Array elements translate across a reference arc like the scalar form,
    /// and a surviving `%_` in an element resolves to the empty expression.
    #[test]
    fn path_expr_vec_maps() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Inst\" ( references = @ref.usda@</Class> ) {}\n",
        );
        let mut reference = parse_named_layer("ref.usda", "#usda 1.0\ndef \"Class\" {}\n");
        let class = sdf::path("/Class")?;
        reference
            .edit(|l| {
                l.data_mut().set_field(
                    &class,
                    "exprs",
                    Value::PathExpressionVec(vec![
                        sdf::PathExpression::parse("child//"),
                        sdf::PathExpression::parse("/Class/Sets// %_"),
                    ]),
                );
                Ok(())
            })
            .unwrap();

        let graph = LayerGraph::from_layers(vec![root, reference], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        assert_eq!(
            cache.resolve_field(&graph.read_view(), &sdf::path("/Inst")?, "exprs")?,
            Some(Value::PathExpressionVec(vec![
                sdf::PathExpression::parse("/Inst/child//"),
                sdf::PathExpression::parse("/Inst/Sets//"),
            ]))
        );
        Ok(())
    }

    /// A local default of a composing kind (here a path expression carrying
    /// `%_`) resolves through full composition instead of winning raw, so
    /// opinions across the reference arc still contribute.
    #[test]
    fn local_default_composes() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Inst\" ( references = @ref.usda@</Class> )\n{\n    custom pathExpression e = \"/local// %_\"\n}\n",
        );
        let reference = parse_named_layer(
            "ref.usda",
            "#usda 1.0\ndef \"Class\"\n{\n    custom pathExpression e = \"/Class/child//\"\n}\n",
        );
        let graph = LayerGraph::from_layers(vec![root, reference], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let interp = |_: &sdf::TimeSampleMap, _: f64| None;
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Inst.e")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::PathExpression(sdf::PathExpression::parse(
                "/local// /Inst/child//"
            )))
        );
        Ok(())
    }

    /// A value block between list-op opinions stops the weaker edits while the
    /// stronger ones still compose.
    #[test]
    fn list_op_block_stops_weaker() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "order",
                &[
                    Value::IntListOp(sdf::ListOp::prepended(vec![1])),
                    Value::ValueBlock,
                    Value::IntListOp(sdf::ListOp::explicit(vec![2])),
                ]
            )?,
            Some(Value::IntListOp(sdf::ListOp::explicit(vec![1])))
        );
        Ok(())
    }

    /// A field composed by dedicated machinery keeps its raw strongest opinion
    /// under generic resolution: the fold never reshapes `default`, whose
    /// value resolution is strongest-wins.
    #[test]
    fn default_field_never_folds() -> Result<()> {
        let strongest = Value::TokenListOp(sdf::ListOp::prepended(vec![Token::new("a")]));
        assert_eq!(
            resolve_stacked(
                FieldKey::Default.as_str(),
                &[
                    strongest.clone(),
                    Value::TokenListOp(sdf::ListOp::explicit(vec![Token::new("b")])),
                ]
            )?,
            Some(strongest)
        );
        Ok(())
    }

    /// `apiSchemas` is declared token-list-op by the core schema, so an
    /// ill-typed strongest opinion (a backend storing the field as a plain
    /// vec) is skipped and the conformant weaker edits still compose.
    #[test]
    fn api_schemas_skips_ill_typed() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                FieldKey::ApiSchemas.as_str(),
                &[
                    Value::TokenVec(vec![Token::new("IllTypedAPI")]),
                    Value::TokenListOp(sdf::ListOp::prepended(vec![Token::new("GoodAPI")])),
                ]
            )?,
            Some(Value::TokenListOp(sdf::ListOp::explicit(vec![Token::new("GoodAPI")])))
        );
        Ok(())
    }

    /// Authors a `layerRelocates` edit on the root layer and drives it through
    /// the change pipeline, returning the graph's diagnostics afterward.
    fn relocate_edit(graph: &mut LayerGraph, cache: &mut IndexCache, text: &str) -> Diagnostics {
        let root_id = graph.root_id().unwrap();
        let relocates = parse_layer(text).relocates();
        graph
            .handle(root_id)
            .edit(|e| e.set_relocates(relocates))
            .expect("the edit commits");
        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&Path::abs_root())
            .note(sdf::FieldKey::LayerRelocates.as_str(), sdf::FieldChange::Value);
        let mut changes = Changes::new();
        changes.did_change(cache, graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(cache, graph);
        graph.errors()
    }

    /// A `layerRelocates` edit that authors an invalid relocate after stage
    /// creation must surface an `InvalidRelocate` diagnostic from the graph,
    /// which the recompute path refreshes in place.
    #[test]
    fn invalid_relocate_edit_surfaces_error() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"A\" {}\n");
        // No relocates authored yet, so the graph holds no diagnostics.
        assert!(graph.errors().is_empty());

        // Author an invalid relocate (the target is an ancestor of the source).
        let errors = relocate_edit(
            &mut graph,
            &mut cache,
            "#usda 1.0\n(\n    relocates = { </A/B/C>: </A> }\n)\ndef \"A\" {}\n",
        );
        assert!(
            errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::InvalidRelocate { .. })),
            "an invalid relocate authored after construction must be retained"
        );
        Ok(())
    }

    /// Re-authoring a valid relocate over an invalid one clears the diagnostic,
    /// and recomputing the same state twice does not duplicate it — the graph's
    /// relocate-error bucket is replaced wholesale on every rebuild.
    #[test]
    fn relocate_error_clears_and_dedups() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"A\" {}\n");

        // Author an invalid relocate, then the same edit twice: still exactly one.
        let invalid = "#usda 1.0\n(\n    relocates = { </A/B/C>: </A> }\n)\ndef \"A\" {}\n";
        let _ = relocate_edit(&mut graph, &mut cache, invalid);
        let errors = relocate_edit(&mut graph, &mut cache, invalid);
        assert_eq!(
            errors
                .iter()
                .filter(|e| matches!(e, CompositionDiagnostic::InvalidRelocate { .. }))
                .count(),
            1,
            "recomputing the same invalid relocate must not duplicate the diagnostic"
        );

        // Re-author a valid relocate; the stale invalid diagnostic disappears.
        let valid = "#usda 1.0\n(\n    relocates = { </A/B>: </A/C> }\n)\ndef \"A\" {}\n";
        let errors = relocate_edit(&mut graph, &mut cache, valid);
        assert!(
            !errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::InvalidRelocate { .. })),
            "fixing the relocate must clear the diagnostic"
        );
        Ok(())
    }

    /// The paths the work set holds, parents before children.
    fn evicted(cache: &IndexCache) -> Vec<String> {
        super::super::index_store::tests::evicted(&cache.store)
    }

    /// Composes each of `paths`.
    fn compose(graph: &LayerGraph, cache: &mut IndexCache, paths: &[impl AsRef<str>]) -> Result<()> {
        for path in paths {
            cache.ensure_index(&graph.read_view(), &sdf::path(path.as_ref())?)?;
        }
        Ok(())
    }

    /// The two-prim scene the work-set tests edit: `/Ref` references
    /// `/Source`, and `/Other` stands apart.
    const REFERENCING: &str = r#"#usda 1.0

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

    /// A value edit drops no index, so the work set stays empty.
    #[test]
    fn value_edit_evicts_nothing() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(REFERENCING);
        compose(&graph, &mut cache, &["/Source", "/Source/Inner", "/Ref", "/Ref/Inner"])?;
        edit_field(&mut graph, &mut cache, "/Source/Inner.x", FieldKey::Default)?;
        assert!(evicted(&cache).is_empty());
        Ok(())
    }

    /// A structural edit records exactly the cached prims it dropped. A prim
    /// composed again leaves the work set, and releasing it empties the rest.
    #[test]
    fn structural_edit_evicts() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(REFERENCING);
        compose(&graph, &mut cache, &["/Ref", "/Ref/Inner", "/Other"])?;
        edit_field(&mut graph, &mut cache, "/Ref", FieldKey::References)?;
        assert_eq!(evicted(&cache), ["/Ref", "/Ref/Inner"]);

        compose(&graph, &mut cache, &["/Ref"])?;
        assert_eq!(evicted(&cache), ["/Ref/Inner"], "a rebuilt prim settles");
        cache.store.retire(&Path::abs_root());
        assert!(evicted(&cache).is_empty());
        Ok(())
    }

    /// A layer-stack invalidation records the cached prims composed from the
    /// layer.
    #[test]
    fn layer_invalidation_evicts() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(REFERENCING);
        compose(&graph, &mut cache, &["/Ref", "/Other"])?;
        let layer = graph.all_ids()[0];
        cache.invalidate_layers(&graph, &HashSet::from([layer]));
        let recorded = evicted(&cache);
        assert!(recorded.iter().any(|path| path == "/Ref"), "{recorded:?}");
        Ok(())
    }

    /// A load-rules change records the prims it unloads.
    #[test]
    fn load_rules_evict() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(
            r#"#usda 1.0

def "Source"
{
    def "Inner"
    {
    }
}

def "P" (
    payload = </Source>
)
{
}
"#,
        );
        compose(&graph, &mut cache, &["/P", "/P/Inner"])?;
        let mut rules = LoadRules::all();
        rules.unload(sdf::path("/P")?);
        cache.set_load_rules(rules, Requested::default());
        let recorded = evicted(&cache);
        assert!(recorded.contains(&"/P".to_owned()), "{recorded:?}");
        assert!(recorded.contains(&"/P/Inner".to_owned()), "{recorded:?}");
        Ok(())
    }

    /// A retired prototype's materialized descendants join the work set once,
    /// under its root, however many instances shared it.
    #[test]
    fn prototype_retire_evicts() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(
            r#"#usda 1.0

def "Model"
{
    def "Part"
    {
    }
}

def "A" (
    instanceable = true
    references = </Model>
)
{
}

def "B" (
    instanceable = true
    references = </Model>
)
{
}
"#,
        );
        compose(&graph, &mut cache, &["/A", "/B"])?;
        let root = cache
            .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
            .expect("an instance");
        let shared = cache.prototype_of(&graph.read_view(), &sdf::path("/B")?)?;
        assert_eq!(shared.as_ref(), Some(&root), "/A and /B share one prototype");
        compose(&graph, &mut cache, &[&format!("{root}/Part")])?;
        let retired = cache.invalidate_prototypes(&[sdf::path("/A")?]);
        assert_eq!(
            retired,
            [root.clone(), sdf::path("/A")?, sdf::path("/B")?],
            "the root, then the instances that shared it"
        );
        let recorded = evicted(&cache);
        let under_root = recorded.iter().filter(|path| path.starts_with(root.as_str()));
        assert_eq!(under_root.count(), 2, "the root and its part, once: {recorded:?}");
        assert!(recorded.contains(&format!("{root}/Part")), "{recorded:?}");
        Ok(())
    }

    /// Applies an edit to `field` at `path` in the stack's one layer.
    fn edit_field(graph: &mut LayerGraph, cache: &mut IndexCache, path: &str, field: FieldKey) -> Result<()> {
        let mut cl = sdf::ChangeList::new();
        cl.entry_mut(&sdf::path(path)?)
            .note(field.as_str(), sdf::FieldChange::Value);
        run_change(graph, cache, &cl);
        Ok(())
    }

    /// Commits `f` to the stack's root layer and runs the change through the
    /// cache.
    fn apply_edit(
        graph: &mut LayerGraph,
        cache: &mut IndexCache,
        f: impl FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    ) -> Result<()> {
        let root = graph.root_id().expect("a root layer");
        let cl = edit_layer(graph.handle(root), f)?;
        run_change(graph, cache, &cl);
        Ok(())
    }

    /// Runs `cl`, a change to the stack's root layer, through the cache.
    fn run_change(graph: &mut LayerGraph, cache: &mut IndexCache, cl: &sdf::ChangeList) {
        let root = graph.root_id().expect("a root layer");
        let mut changes = Changes::new();
        changes.did_change(cache, graph, &[LayerChanges::plain(root, cl)]);
        changes.apply(cache, graph);
    }

    /// A dropped prim that still composes is rebuilt, which settles it.
    #[test]
    fn settle_rebuilds() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(REFERENCING);
        compose(&graph, &mut cache, &["/Ref", "/Ref/Inner"])?;
        edit_field(&mut graph, &mut cache, "/Ref", FieldKey::References)?;
        assert_eq!(evicted(&cache), ["/Ref", "/Ref/Inner"]);
        cache.settle_pass(&graph.read_view())?;
        assert!(evicted(&cache).is_empty());
        assert!(cache.is_indexed(&sdf::path("/Ref")?) && cache.is_indexed(&sdf::path("/Ref/Inner")?));
        Ok(())
    }

    /// Deactivating a parent rebuilds the parent, which still composes, and
    /// retires its child, which the population no longer reaches.
    #[test]
    fn settle_retires_excluded() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"P\" {\n    def \"C\" {}\n}\n");
        compose(&graph, &mut cache, &["/P", "/P/C"])?;
        apply_edit(&mut graph, &mut cache, |e| {
            e.data_mut()
                .set_field(&sdf::path("/P")?, FieldKey::Active.as_str(), Value::Bool(false));
            Ok(())
        })?;
        assert_eq!(evicted(&cache), ["/P", "/P/C"]);
        cache.settle_pass(&graph.read_view())?;
        assert!(evicted(&cache).is_empty());
        assert!(cache.is_indexed(&sdf::path("/P")?), "the inactive prim is rebuilt");
        assert!(
            !cache.is_indexed(&sdf::path("/P/C")?),
            "its child is retired, not built"
        );
        Ok(())
    }

    /// A deleted prim composes nothing, so it is retired, and no index is
    /// left for it.
    #[test]
    fn settle_retires_absent() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"P\" {\n    def \"C\" {}\n}\n");
        compose(&graph, &mut cache, &["/P", "/P/C"])?;
        apply_edit(&mut graph, &mut cache, |e| {
            e.remove_spec(&sdf::path("/P/C")?)?;
            Ok(())
        })?;
        assert!(evicted(&cache).contains(&"/P/C".to_owned()));
        cache.settle_pass(&graph.read_view())?;
        assert!(evicted(&cache).is_empty());
        assert!(!cache.is_indexed(&sdf::path("/P/C")?));
        Ok(())
    }

    /// Authors `active` on `path` as `value` and runs the change through the
    /// cache.
    fn set_active(graph: &mut LayerGraph, cache: &mut IndexCache, path: &str, value: Value) -> Result<()> {
        let path = sdf::path(path)?;
        apply_edit(graph, cache, |e| {
            e.data_mut().set_field(&path, FieldKey::Active.as_str(), value);
            Ok(())
        })
    }

    /// The paths `cache` reports settlement failures at.
    fn settlement_failures(cache: &IndexCache) -> Vec<String> {
        let errors = cache.composition_errors();
        let failed = errors.iter().filter_map(|diagnostic| match diagnostic {
            CompositionDiagnostic::SettlementFailed { path, .. } => Some(path.to_string()),
            _ => None,
        });
        failed.collect()
    }

    /// A prim whose composition fails keeps its entry, reported as a
    /// diagnostic, and is not tried again in the round it failed in; once the
    /// error is fixed, the next round settles it, and the diagnostic goes.
    #[test]
    fn settle_retries_failed() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"P\" {\n    def \"C\" {}\n}\n");
        compose(&graph, &mut cache, &["/P", "/P/C"])?;
        // `/P/C`'s population reads `/P`'s `active`, which no longer decodes.
        set_active(&mut graph, &mut cache, "/P", Value::String("yes".to_owned()))?;
        cache.settle_pass(&graph.read_view())?;
        assert_eq!(evicted(&cache), ["/P/C"]);
        assert_eq!(settlement_failures(&cache), ["/P/C"]);

        set_active(&mut graph, &mut cache, "/P", Value::Bool(true))?;
        cache.settle_pass(&graph.read_view())?;
        assert_eq!(evicted(&cache), ["/P/C"], "not tried again in the round it failed in");
        cache.begin_round();
        cache.settle_pass(&graph.read_view())?;
        assert!(evicted(&cache).is_empty());
        assert!(settlement_failures(&cache).is_empty());
        Ok(())
    }

    /// Instances of one model, grouped under `/G`.
    const GROUPED: &str = r#"#usda 1.0

def "Model"
{
    def "Part"
    {
    }
}

def "G"
{
    def "A" (
        instanceable = true
        references = </Model>
    )
    {
    }

    def "B" (
        instanceable = true
        references = </Model>
    )
    {
    }
}
"#;

    /// A prototype whose instances' groups cannot be decided keeps its
    /// record and reports the failure on its work, without stopping the
    /// pass; once the error is fixed, a later round transfers it.
    #[test]
    fn settle_transfer_failed() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(GROUPED);
        compose(&graph, &mut cache, &["/G", "/G/A", "/G/B"])?;
        let root = cache
            .prototype_of(&graph.read_view(), &sdf::path("/G/A")?)?
            .expect("an instance");
        cache.prototype_of(&graph.read_view(), &sdf::path("/G/B")?)?;
        compose(&graph, &mut cache, &[&format!("{root}/Part")])?;

        set_active(&mut graph, &mut cache, "/G", Value::String("yes".to_owned()))?;
        cache.settle_pass(&graph.read_view())?;
        let part = root.append_path("Part")?.to_string();
        assert!(
            settlement_failures(&cache).contains(&part),
            "{:?}",
            settlement_failures(&cache)
        );

        set_active(&mut graph, &mut cache, "/G", Value::Bool(true))?;
        cache.settle_pass(&graph.read_view())?;
        assert!(
            evicted(&cache).contains(&part),
            "not tried again in the round it failed in"
        );
        cache.begin_round();
        cache.settle_pass(&graph.read_view())?;
        let group = cache
            .prototype_of(&graph.read_view(), &sdf::path("/G/A")?)?
            .expect("an instance");
        assert!(cache.is_indexed(&group.append_path("Part")?));
        assert!(evicted(&cache).is_empty() && cache.store.take_retired().is_empty());
        assert!(settlement_failures(&cache).is_empty());
        Ok(())
    }

    /// Two instances of one model, each with a part, and a second model.
    const INSTANCED: &str = r#"#usda 1.0

def "Model"
{
    def "Part"
    {
    }
}

def "Other"
{
    def "Part"
    {
    }
}

def "A" (
    instanceable = true
    references = </Model>
)
{
}

def "B" (
    instanceable = true
    references = </Model>
)
{
}
"#;

    /// Composes `/A` and `/B` and their shared prototype's part, returning
    /// the prototype's root.
    fn shared_part(graph: &LayerGraph, cache: &mut IndexCache) -> Result<Path> {
        compose(graph, cache, &["/A", "/B"])?;
        let root = cache
            .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
            .expect("an instance");
        cache.prototype_of(&graph.read_view(), &sdf::path("/B")?)?;
        compose(graph, cache, &[&format!("{root}/Part")])?;
        Ok(root)
    }

    /// A retired prototype's descendants move once under the group its
    /// instances settle into, and are rebuilt there.
    #[test]
    fn settle_transfers_prototype() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(INSTANCED);
        shared_part(&graph, &mut cache)?;
        cache.invalidate_prototypes(&[sdf::path("/A")?]);
        cache.settle_pass(&graph.read_view())?;
        let group = cache
            .prototype_of(&graph.read_view(), &sdf::path("/B")?)?
            .expect("an instance");
        assert_eq!(
            cache.prototype_of(&graph.read_view(), &sdf::path("/A")?)?.as_ref(),
            Some(&group)
        );
        assert!(
            cache.is_indexed(&group.append_path("Part")?),
            "the part is rebuilt once, in the group"
        );
        assert!(evicted(&cache).is_empty() && cache.store.take_retired().is_empty());
        Ok(())
    }

    /// Deleting the canonical instance leaves the other to carry the
    /// prototype's work.
    #[test]
    fn settle_canonical_deleted() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(INSTANCED);
        shared_part(&graph, &mut cache)?;
        apply_edit(&mut graph, &mut cache, |e| {
            e.remove_spec(&sdf::path("/A")?)?;
            Ok(())
        })?;
        cache.settle_pass(&graph.read_view())?;
        let group = cache
            .prototype_of(&graph.read_view(), &sdf::path("/B")?)?
            .expect("an instance");
        assert!(cache.is_indexed(&group.append_path("Part")?));
        assert!(evicted(&cache).is_empty() && cache.store.take_retired().is_empty());
        Ok(())
    }

    /// A shared prototype splitting into two groups gives each group one copy
    /// of its descendants' work.
    #[test]
    fn settle_splits_prototype() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(INSTANCED);
        shared_part(&graph, &mut cache)?;
        apply_edit(&mut graph, &mut cache, |e| {
            let references = sdf::ReferenceListOp::explicit([sdf::Reference {
                prim_path: sdf::path("/Other")?,
                ..Default::default()
            }]);
            e.data_mut().set_field(
                &sdf::path("/B")?,
                FieldKey::References.as_str(),
                Value::ReferenceListOp(references),
            );
            Ok(())
        })?;
        cache.settle_pass(&graph.read_view())?;
        let a = cache
            .prototype_of(&graph.read_view(), &sdf::path("/A")?)?
            .expect("an instance");
        let b = cache
            .prototype_of(&graph.read_view(), &sdf::path("/B")?)?
            .expect("an instance");
        assert_ne!(a, b, "two groups");
        assert!(cache.is_indexed(&a.append_path("Part")?) && cache.is_indexed(&b.append_path("Part")?));
        assert!(evicted(&cache).is_empty() && cache.store.take_retired().is_empty());
        Ok(())
    }

    /// Settles the work set once, returning what that cost.
    fn settle_cost(graph: &LayerGraph, cache: &mut IndexCache) -> Result<Tally> {
        cache.tally = Tally::default();
        cache.settle_pass(&graph.read_view())?;
        Ok(cache.tally)
    }

    /// A resynced root with 10,000 cached children settles each once.
    #[test]
    fn settle_bounded_siblings() -> Result<()> {
        const N: usize = 10_000;
        let children: String = (0..N).map(|i| format!("    def \"C{i}\" {{}}\n")).collect();
        let (mut graph, mut cache) = in_memory_stack(&format!("#usda 1.0\ndef \"Root\" {{\n{children}}}\n"));
        let mut paths = vec!["/Root".to_string()];
        paths.extend((0..N).map(|i| format!("/Root/C{i}")));
        compose(&graph, &mut cache, &paths)?;
        edit_field(&mut graph, &mut cache, "/Root", FieldKey::References)?;
        let victims = evicted(&cache).len() as u64;
        assert_eq!(victims, N as u64 + 1);

        let cost = settle_cost(&graph, &mut cache)?;
        assert!(evicted(&cache).is_empty());
        assert_eq!(cost.visits, victims, "{cost:?}");
        assert!(cost.builds <= victims, "{cost:?}");
        assert!(cost.population_checks <= 2 * victims, "{cost:?}");
        Ok(())
    }

    /// A resynced chain 200 prims deep settles each once, each population
    /// decision answered from its parent's.
    #[test]
    fn settle_bounded_depth() -> Result<()> {
        const DEPTH: usize = 200;
        let mut source = String::new();
        for depth in 0..DEPTH {
            source.push_str(&format!("{}def \"D{depth}\" {{\n", " ".repeat(depth)));
        }
        for depth in (0..DEPTH).rev() {
            source.push_str(&format!("{}}}\n", " ".repeat(depth)));
        }
        let (mut graph, mut cache) = in_memory_stack(&format!("#usda 1.0\n{source}"));
        let paths: Vec<String> = (1..=DEPTH)
            .map(|depth| (0..depth).map(|i| format!("/D{i}")).collect())
            .collect();
        compose(&graph, &mut cache, &paths)?;
        edit_field(&mut graph, &mut cache, "/D0", FieldKey::References)?;
        let victims = evicted(&cache).len() as u64;
        assert_eq!(victims, DEPTH as u64);

        let cost = settle_cost(&graph, &mut cache)?;
        assert!(evicted(&cache).is_empty());
        assert_eq!(cost.visits, victims, "{cost:?}");
        assert!(cache.is_indexed(&sdf::path(&paths[DEPTH - 1])?), "the leaf is rebuilt");
        assert!(cost.population_checks <= 3 * victims, "{cost:?}");
        assert!(cost.builds <= victims, "{cost:?}");
        Ok(())
    }

    /// The source of a chain of single children `depth` prims deep, `/D0`
    /// at its top.
    fn chain(depth: usize) -> String {
        let mut source = String::from("#usda 1.0\n");
        for depth in 0..depth {
            source.push_str(&format!("def \"D{depth}\" {{\n"));
        }
        source.push_str(&"}\n".repeat(depth));
        source
    }

    /// A resynced chain 1,000 prims deep settles on two threads, its builds
    /// composed ahead of the walk, as it settles on one.
    #[test]
    fn settle_deep_chain() -> Result<()> {
        use sdf::AbstractData as _;
        const DEPTH: usize = 1_000;
        let settle = |threads| {
            crate::tf::par::tests::on_threads(threads, || {
                // A text layer nests prims at most 256 deep. The chain
                // is written spec by spec.
                let mut data = sdf::usda::parse("#usda 1.0\n")?;
                let mut paths = vec![sdf::Path::abs_root()];
                for depth in 0..DEPTH {
                    let name = format!("D{depth}");
                    let path = paths[depth].append_child(&name)?;
                    let children = Value::TokenVec(vec![Token::from(name)]);
                    data.set_field(&paths[depth], ChildrenKey::PrimChildren.as_str(), children);
                    data.create_spec(path.clone(), SpecType::Prim);
                    data.set_field(
                        &path,
                        FieldKey::Specifier.as_str(),
                        Value::Specifier(sdf::Specifier::Def),
                    );
                    paths.push(path);
                }
                paths.remove(0);
                let layer = sdf::Layer::new("deep.usda", Box::new(data));
                let mut graph = LayerGraph::from_layers(vec![layer], 0, sdf::LayerRegistry::default());
                let mut cache = fresh_cache();
                for path in &paths {
                    cache.ensure_index(&graph.read_view(), path)?;
                }
                edit_field(&mut graph, &mut cache, "/D0", FieldKey::References)?;
                let cost = settle_cost(&graph, &mut cache)?;
                assert!(evicted(&cache).is_empty());
                assert!(cache.is_indexed(&paths[DEPTH - 1]), "the leaf is rebuilt");
                Ok(cost)
            })
        };
        let serial = settle(1)?;
        assert_eq!(serial.builds, DEPTH as u64, "{serial:?}");
        assert_eq!(settle(2)?, serial);
        Ok(())
    }

    /// Settling below a prim an edit deactivated composes, on two threads,
    /// the prims a serial walk composes: the inactive prim, and then,
    /// resyncing prims cached below it, none of them.
    #[test]
    fn settle_inactive_builds() -> Result<()> {
        let below = ["/D0/D1", "/D0/D1/D2", "/D0/D1/D2/D3"];
        let settle = |threads| {
            crate::tf::par::tests::on_threads(threads, || {
                let (mut graph, mut cache) = in_memory_stack(&chain(4));
                compose(&graph, &mut cache, &["/D0"])?;
                compose(&graph, &mut cache, &below)?;
                set_active(&mut graph, &mut cache, "/D0", Value::Bool(false))?;
                let deactivated = settle_cost(&graph, &mut cache)?;
                compose(&graph, &mut cache, &below)?;
                assert!(!cache.is_populated(&graph.read_view(), &sdf::path("/D0/D1")?)?);
                edit_field(&mut graph, &mut cache, "/D0/D1", FieldKey::References)?;
                let resynced = settle_cost(&graph, &mut cache)?;
                Ok((deactivated.builds, resynced.builds))
            })
        };
        let serial = settle(1)?;
        assert_eq!(serial, (1, 0), "only the inactive prim composes");
        assert_eq!(settle(2)?, serial);
        Ok(())
    }

    /// A scene of `instances` instanceable prims, each referencing `/Model`
    /// with `parts` parts, beside `/Other` with as many.
    fn many_instances(parts: usize, instances: usize) -> String {
        let model: String = (0..parts).map(|i| format!("    def \"P{i}\" {{}}\n")).collect();
        let mut source = format!("#usda 1.0\ndef \"Model\" {{\n{model}}}\ndef \"Other\" {{\n{model}}}\n");
        for i in 0..instances {
            source.push_str(&format!(
                "def \"I{i}\" (\n    instanceable = true\n    references = </Model>\n) {{}}\n"
            ));
        }
        source
    }

    /// A retired prototype shared by thousands of instances moves its
    /// descendants' work once per resulting group: its settling scales with
    /// descendants plus instances, and a split into two groups with twice
    /// the descendants.
    #[test]
    fn settle_bounded_prototype() -> Result<()> {
        const PARTS: usize = 2_000;
        const INSTANCES: usize = 2_000;
        let (mut graph, mut cache) = in_memory_stack(&many_instances(PARTS, INSTANCES));
        let instances: Vec<String> = (0..INSTANCES).map(|i| format!("/I{i}")).collect();
        compose(&graph, &mut cache, &instances)?;
        // Each instance joins the prototype as a read finds it.
        let register = |graph: &LayerGraph, cache: &mut IndexCache| -> Result<()> {
            for instance in &instances {
                cache.prototype_of(&graph.read_view(), &sdf::path(instance)?)?;
            }
            Ok(())
        };
        register(&graph, &mut cache)?;
        let root = cache
            .prototype_of(&graph.read_view(), &sdf::path("/I0")?)?
            .expect("an instance");
        let parts: Vec<String> = (0..PARTS).map(|i| format!("{root}/P{i}")).collect();
        compose(&graph, &mut cache, &parts)?;
        let bound = (PARTS + INSTANCES) as u64;

        // One group: every instance keeps sharing the model.
        cache.invalidate_prototypes(&[sdf::path("/I0")?]);
        let cost = settle_cost(&graph, &mut cache)?;
        assert!(evicted(&cache).is_empty());
        assert!(cost.visits >= PARTS as u64, "the parts settled: {cost:?}");
        assert!(cost.visits <= 2 * bound, "{cost:?}");
        assert!(cost.builds <= 2 * bound, "{cost:?}");

        // Two groups: half the instances reference `/Other`.
        register(&graph, &mut cache)?;
        apply_edit(&mut graph, &mut cache, |e| {
            for i in (0..INSTANCES).step_by(2) {
                let references = sdf::ReferenceListOp::explicit([sdf::Reference {
                    prim_path: sdf::path("/Other")?,
                    ..Default::default()
                }]);
                e.data_mut().set_field(
                    &sdf::path(format!("/I{i}"))?,
                    FieldKey::References.as_str(),
                    Value::ReferenceListOp(references),
                );
            }
            Ok(())
        })?;
        let cost = settle_cost(&graph, &mut cache)?;
        assert!(evicted(&cache).is_empty());
        let other = cache
            .prototype_of(&graph.read_view(), &sdf::path("/I0")?)?
            .expect("an instance");
        let model = cache
            .prototype_of(&graph.read_view(), &sdf::path("/I1")?)?
            .expect("an instance");
        assert_ne!(other, model, "two groups");
        assert!(cache.is_indexed(&other.append_path("P0")?) && cache.is_indexed(&model.append_path("P0")?));
        let split = (2 * PARTS + INSTANCES) as u64;
        assert!(cost.visits >= 2 * PARTS as u64, "the parts settled in both: {cost:?}");
        assert!(cost.visits <= 2 * split, "{cost:?}");
        assert!(cost.builds <= 2 * split, "{cost:?}");
        Ok(())
    }

    /// Deactivating the instances' parent retires the prototype's work, and
    /// nothing below the inactive parent is composed to decide it.
    #[test]
    fn settle_transfer_excluded() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(GROUPED);
        compose(&graph, &mut cache, &["/G", "/G/A", "/G/B"])?;
        let root = cache
            .prototype_of(&graph.read_view(), &sdf::path("/G/A")?)?
            .expect("an instance");
        cache.prototype_of(&graph.read_view(), &sdf::path("/G/B")?)?;
        compose(&graph, &mut cache, &[&format!("{root}/Part")])?;

        set_active(&mut graph, &mut cache, "/G", Value::Bool(false))?;
        cache.settle_pass(&graph.read_view())?;
        assert!(evicted(&cache).is_empty() && cache.store.take_retired().is_empty());
        assert!(!cache.is_indexed(&sdf::path("/G/A")?), "the instance is not composed");
        Ok(())
    }

    /// Two instances of a model holding an instance of a second model.
    const NESTED: &str = r#"#usda 1.0

def "Model"
{
    def "Part"
    {
    }
}

def "Outer"
{
    def "In" (
        instanceable = true
        references = </Model>
    )
    {
    }
}

def "A" (
    instanceable = true
    references = </Outer>
)
{
}

def "B" (
    instanceable = true
    references = </Outer>
)
{
}
"#;

    /// A nested prototype's work follows its instance, which lives in the
    /// enclosing prototype, into the group the enclosing one moved to.
    #[test]
    fn settle_nested_prototype() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(NESTED);
        let view = graph.read_view();
        compose(&graph, &mut cache, &["/A", "/B"])?;
        let outer = cache.prototype_of(&view, &sdf::path("/A")?)?.expect("an instance");
        cache.prototype_of(&view, &sdf::path("/B")?)?;
        let inner_instance = outer.append_path("In")?;
        compose(&graph, &mut cache, &[inner_instance.as_str()])?;
        let inner = cache.prototype_of(&view, &inner_instance)?.expect("a nested instance");
        compose(&graph, &mut cache, &[&format!("{inner}/Part")])?;

        let retired = cache.invalidate_prototypes(&[sdf::path("/A")?]);
        let instances = [sdf::path("/A")?, sdf::path("/B")?, inner_instance.clone()];
        assert_eq!(retired[..2], [outer.clone(), inner.clone()], "the cascade retires both");
        assert_eq!(retired[2..], instances, "then the instances that shared them");
        cache.settle_pass(&view)?;

        let outer = cache.prototype_of(&view, &sdf::path("/A")?)?.expect("an instance");
        let inner = cache
            .prototype_of(&view, &outer.append_path("In")?)?
            .expect("a nested instance");
        assert!(
            cache.is_indexed(&inner.append_path("Part")?),
            "the part follows the nested group"
        );
        assert!(evicted(&cache).is_empty() && cache.store.take_retired().is_empty());
        Ok(())
    }

    /// A load-rules change drops a flipped ancestor only when a payload it
    /// composes reads the rule: one without keeps its index and its other
    /// children's, and is named a prim; one with is dropped as a subtree.
    #[test]
    fn rule_flip_reads_payload() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(
            "#usda 1.0
def \"World\" {
    def \"A\" {}
    def \"B\" {}
}
\n             def \"Group\" (payload = @missing.usda@</X>) {
    def \"C\" {}
}
",
        );
        cache.set_load_rules(LoadRules::none(), Requested::default());
        compose(&graph, &mut cache, &["/World/A", "/World/B", "/Group/C"])?;

        let mut rules = cache.load_rules().clone();
        rules.load_with_descendants(sdf::path("/World/A")?);
        rules.load_with_descendants(sdf::path("/Group/C")?);
        let victims = cache.set_load_rules(rules, Requested::default());
        assert_eq!(victims.prims, [sdf::path("/World")?]);
        assert!(
            victims.subtrees.contains(&sdf::path("/Group")?),
            "{:?}",
            victims.subtrees
        );
        assert!(cache.is_indexed(&sdf::path("/World")?) && cache.is_indexed(&sdf::path("/World/B")?));
        assert!(!cache.is_indexed(&sdf::path("/Group/C")?));
        Ok(())
    }
}
