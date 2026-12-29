//! Building one prim's index: a cache miss's composition, the builds a
//! settlement walk composes ahead of it, and their admission into the store.

use rustc_hash::FxHashMap;

use crate::ar;
use crate::sdf::schema::ChildrenKey;
use crate::sdf::{self, Path};
use crate::tf::par::*;
use crate::tf::{self, Token};
use crate::vt::Value;

use crate::pcp::dependencies::Registration;
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::index_store::Cacheable;
use crate::pcp::instancing::is_prototype_namespace;
use crate::pcp::layer_graph::{LayerRead, LayerView};
use crate::pcp::prim_index::{CompositionContext, Demand, PrimEntry, PrimIndex, Seeds};
use crate::pcp::{CompositionDiagnostic, QueryError, VariantFallbackMap};

use super::prim::OwnStatus;
use super::stack::DefiningKind;
use super::{IndexCache, IndexedPrim};

impl IndexCache {
    /// Caches a fully composed `prim` at `path` with the `context` its children
    /// inherit and the `registration` of its dependencies (see
    /// [`IndexStore::insert`](crate::pcp::index_store::IndexStore::insert)).
    /// Shared by the built prims and the materialized prototypes, which have no
    /// spec to build from and so no errors and no variable dependencies: a
    /// variable edit evicts a prototype through its instances' registrations.
    pub(in crate::pcp) fn cache_index(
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
    pub(in crate::pcp) fn ensure_index(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<(), QueryError> {
        if path.is_empty() || !self.unbuilt(path) {
            return Ok(());
        }
        self.build_index(graph, path)
    }

    /// The prim at `prim`, at the path whose index composes it
    /// ([`effective_prim`](Self::effective_prim)), with that index made
    /// ready ([`ensure_index`](Self::ensure_index)).
    pub(crate) fn composing_prim<'p>(
        &mut self,
        graph: &LayerView<'_>,
        prim: &'p Path,
    ) -> Result<IndexedPrim<'p>, QueryError> {
        let composed = self.effective_prim(graph, prim)?;
        self.ensure_index(graph, &composed)?;
        Ok(IndexedPrim {
            requested: prim,
            composed,
        })
    }

    /// Whether a build would compose `path`: no index is cached there, and
    /// it lies in no unregistered prototype's namespace
    /// ([`ensure_index`](Self::ensure_index)).
    pub(super) fn unbuilt(&self, path: &Path) -> bool {
        !self.is_indexed(path) && !self.in_unregistered_prototype(path)
    }

    /// The context a build of `path` composes under: the one its cached
    /// parent's children inherit, or the default for a root prim. `None`
    /// while the parent is uncached.
    pub(super) fn parent_context(&self, path: &Path) -> Option<CompositionContext> {
        let parent = path.parent()?;
        match self.store.context_at(&parent) {
            Some(context) => Some(context.clone()),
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
        // Snapshot the demand queue so a reference/payload arc to a
        // not-yet-loaded layer — demanded by this build or by an ancestor
        // composed below — is detected after the build and keeps the incomplete
        // index out of the cache.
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
        let cached_ctx = parent.and_then(|parent| self.store.context_at(&parent).cloned());
        let parent_cached = cached_ctx.is_some();
        let parent_ctx = cached_ctx.unwrap_or_default();
        // Computed per path, not inherited from the parent context: two
        // siblings can have different load rules, and a rule authored on an
        // ancestor doesn't by itself determine this path's own decision (see
        // `LoadRules::effective_rule`'s lookahead).
        let load_payloads = self.is_loaded(path);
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
            context: parent_ctx.clone(),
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
    /// on a layer in the [`Tally`](crate::pcp::Tally).
    pub(super) fn raise(&mut self, demands: Vec<Demand>) {
        self.tally.demands += demands.iter().filter(|demand| demand.waits()).count() as u64;
        self.pending_loads.extend(demands);
    }

    /// The speculated build of `path`, when it is the build composing it
    /// now with `load_payloads` would produce ([`Speculated`]). An entry
    /// dropped since the builds were composed drops them all; a build that
    /// does not hold drops those below it, which were seeded from it.
    fn take_speculated(&mut self, path: &Path, load_payloads: bool) -> Option<Built> {
        if let Some((parent, rechecked)) = self.rechecked.remove(path)
            && rechecked.load_payloads == load_payloads
            && path.parent().and_then(|at| self.store.revision_at(&at)) == Some(parent)
        {
            return Some(rechecked.built);
        }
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
    /// before children, ahead of the walk. The builds of an earlier call the
    /// walk did not take are dropped. A prim composes once its parent
    /// is cached, or below its parent's own speculated build, which stands
    /// for the entry the walk will cache from it. Distinct prims compose
    /// independently. With the `rayon` feature they compose on the thread
    /// pool, a namespace level at a time. Each build waits in
    /// [`speculated`](Self::speculated) for the walk to reach its prim, and
    /// is admitted there, in the walk's order
    /// ([`build_index`](Self::build_index)). Nothing is composed below a
    /// build that waits on a layer, fails, or is an instance, nor below a
    /// cached instance, whose descendants the walk serves from its
    /// prototype, nor below one that
    /// composes nothing or reads inactive, or a cached prim recorded as
    /// populating no children, whose descendants the walk does not compose.
    /// A prim the walk then does not build, one the population does not
    /// reach, leaves its build unused. Each build composed counts in the
    /// [`Tally`](crate::pcp::Tally).
    ///
    /// It runs only with threads to share the builds
    /// ([`tf::par::is_parallel`]).
    ///
    /// TODO(rayon): [`prefetch`](Self::prefetch) composes a namespace a
    /// level at a time below cached parents, and this a level at a time
    /// below speculated builds; one level driver could serve both.
    pub(super) fn speculate(&mut self, graph: &LayerView<'_>, paths: &[Path]) {
        if !tf::par::is_parallel() {
            return;
        }
        self.speculated = WalkTable::new(self.store.evictions());
        self.taken = sdf::PathSet::default();
        // Each prim the builds may compose, with its payload decision and
        // its children among `paths`, and those of them whose parent is
        // cached, or the pseudo-root, unless the parent is known not to be
        // populated or is an instance, below which the walk composes nothing.
        let mut below: sdf::PathMap<(bool, Vec<&Path>)> = sdf::PathMap::default();
        let mut roots: Vec<(&Path, CompositionContext)> = Vec::new();
        let mut barren: sdf::PathMap<bool> = sdf::PathMap::default();
        for path in paths {
            if !self.unbuilt(path) || !self.mask_includes(path) || self.rechecked.contains_key(path) {
                continue;
            }
            let Some(parent) = path.parent() else {
                continue;
            };
            if let Some((_, siblings)) = below.get_mut(&parent) {
                siblings.push(path);
            } else if let Some(context) = self.parent_context(path) {
                // A prototype root is never an instance.
                if *barren.entry(parent).or_insert_with_key(|parent| {
                    self.unpopulated(graph, parent)
                        || !self.is_prototype(parent)
                            && matches!(self.store.instanceable(graph.shared(), parent), Ok(true))
                }) {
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
            if let Some(entry) = self.store.entries().get(&at)
                && (entry.index.is_empty() || matches!(entry.index.is_inactive(graph.shared()), Ok(true)))
            {
                return true;
            }
        }
        false
    }

    /// Caches what a build of `path` under `parent_ctx` produced, unless the
    /// work done since the demand queue held `pending_before` entries waits
    /// on a layer.
    pub(super) fn admit(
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
        // A reference/payload arc demanded a layer that is not yet loaded —
        // here, or in an ancestor that then seeded this build incompletely — so
        // this index is incomplete: leave `path` uncached for the stage's query
        // loop to load and recompose. Returning before `cache_index` keeps a
        // partial index — and the transient errors composed without the missing
        // layer — out of the cache entirely.
        if self.awaits_load(pending_before) {
            return Ok(());
        }
        // This prim is an instance when its composition declares
        // `instanceable = true` and has an instanceable node; its descendants
        // then inherit `within_instance`. A nested instance therefore re-arms
        // the flag for its own subtree. The answer is recorded on the entry
        // below, where a later `Prim::is_instance` reads it.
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

    /// Ensures a path and all its ancestors are cached (built on the fly if
    /// needed).
    fn precache_path(&mut self, graph: &LayerView<'_>, path: &Path) {
        let to_build: Vec<Path> = path
            .ancestors_below_root()
            .take_while(|p| !self.is_indexed(p))
            .collect();
        for p in to_build.into_iter().rev() {
            let _ = self.ensure_index(graph, &p);
        }
    }
}

/// What a build of one prim produced, for the cache to admit
/// ([`IndexCache::admit`]). Composing one reads no cache state but the
/// parent's entry, so the builds of sibling prims run on any thread.
pub(super) struct Built {
    /// The composed index, with the recoverable errors the build recorded
    /// and its inconsistent property types, which a build that waits on a
    /// layer leaves unread.
    pub(super) prim: Cacheable,
    /// The layers the build demanded.
    pub(super) demands: Vec<Demand>,
    /// The dependencies the index registers.
    pub(super) registration: Registration,
    /// How many nodes the index copied from its parent's.
    nodes_copied: usize,
    /// Whether the prim is an instance ([`PrimIndex::is_instanceable`]),
    /// read where it was built, and taken only once the index is admitted.
    /// A build that waits on a layer is not admitted, and reads `false`.
    pub(super) instanceable: Result<bool, QueryError>,
}

impl Speculated {
    /// `built`, composed from the cached entry of its prim's parent.
    pub(super) fn new(built: Built, load_payloads: bool) -> Self {
        Self {
            built,
            load_payloads,
            seeded: false,
        }
    }
}

impl Built {
    /// Composes the prim at `path` below a parent whose children inherit
    /// `parent_ctx`, reading the parent's index from `seeds`.
    pub(super) fn compose(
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

/// How many prims of a settlement walk, per thread of the pool, one
/// [`IndexCache::speculate`] composes ahead: enough to keep the pool busy
/// through a window's levels, few enough that the builds waiting for the walk
/// stay a small share of the cache.
pub(super) const WINDOW_PER_THREAD: usize = 1024;

/// What the builds composed on the thread pool share
/// ([`IndexCache::speculate`], [`IndexCache::prefetch`]).
#[derive(Clone, Copy)]
pub(super) struct Builds<'a> {
    /// The layers the builds read.
    pub(super) layers: LayerRead<'a>,
    /// The cache's variant fallbacks.
    pub(super) fallbacks: &'a VariantFallbackMap,
    /// The resolver cache each build shares.
    pub(super) scope: &'a ar::CacheHandle,
}

impl Builds<'_> {
    /// Composes `path` under `context` from `seeds`, with `load_payloads`
    /// ([`Built::compose`]), in a resolver cache scope sharing
    /// [`scope`](Self::scope).
    pub(super) fn compose(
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
/// ([`IndexStore::evictions`](crate::pcp::index_store::IndexStore::evictions)).
pub(super) struct WalkTable<T> {
    /// What was composed, by prim.
    pub(super) entries: sdf::PathTable<T>,
    /// [`IndexStore::evictions`](crate::pcp::index_store::IndexStore::evictions)
    /// when [`entries`](Self::entries) were composed.
    at: u64,
}

impl<T> WalkTable<T> {
    /// An empty table, stamped `at`.
    pub(super) fn new(at: u64) -> Self {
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
pub(super) struct Speculated {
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
pub(super) struct Waited {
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
                || !index.is_empty() && !matches!(index.is_inactive(self.builds.layers), Ok(true)));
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
pub(super) fn property_type_conflicts(layers: LayerRead<'_>, index: &PrimIndex, prim_path: &Path) -> Diagnostics {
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

/// The context the children of `path`, composed as `index` under
/// `parent_ctx`, inherit. A nested instance re-arms the depth to its own
/// (deeper) level, so an inner instance's descendants drop opinions above
/// its instanceable arc rather than the outer instance's.
pub(super) fn child_context(
    index: &PrimIndex,
    path: &Path,
    parent_ctx: &CompositionContext,
    is_instance: bool,
) -> CompositionContext {
    let context = index.context_for_children(parent_ctx);
    if !is_instance {
        return context;
    }
    CompositionContext {
        instance_depth: Some(path.prim_element_count() as u16),
        ..context.beneath(index.source_path().expect("an instance composes a root"))
    }
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;

    use crate::{Result, vt};

    use crate::pcp::asset_resolve::AssetMode;
    use crate::pcp::layer_graph::LayerGraph;
    use crate::pcp::load_rules::LoadRules;
    use crate::pcp::population_mask::PopulationMask;
    use crate::pcp::prim_graph::{ArcType, NodeId};
    use crate::pcp::value_resolve::TimedValue;
    use crate::pcp::{ExpressionContext, LayerId};

    use super::*;
    use crate::pcp::index_cache::tests::{
        CONFLICT_ROOT, collected_stack, conflict_count, fresh_cache, in_memory_stack, manifest_dir, parse_named_layer,
        prototype_of_a, settled_value_at, single_layer_stack, two_layer_stack,
    };
    use crate::pcp::index_cache::{Gated, ValueRead};
    use crate::sdf::schema::FieldKey;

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

    /// The clips of a node keep none of the arcs it introduces, and those of a
    /// selected variant or a specialized class keep their own node.
    #[test]
    fn value_clips_per_arc() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(
            r#"#usda 1.0
def "P" (references = [</C>, </V>, </S>]) { def "D" { def "L" {} } }
def "C" (clips = {} references = </E>) {}
def "E" {}
def "V" (variants = { string v = "x" } prepend variantSets = "v") {
    variantSet "v" = { "x" (clips = {}) {} }
}
def "S" (specializes = </Cls>) {}
class "Cls" (clips = {}) {}
"#,
        );
        for (prim, below) in [("/P/D", "D"), ("/P/D/L", "D/L")] {
            let path = sdf::path(prim)?;
            settled_index(&mut graph, &mut cache, &path)?;
            let sites: Vec<_> = cache.cached(&path).nodes().map(|node| node.path().as_str()).collect();
            for kept in ["/C/", "/V{v=x}", "/Cls/"] {
                assert!(
                    sites.contains(&format!("{kept}{below}").as_str()),
                    "{kept} in {sites:?}"
                );
            }
            assert!(!sites.iter().any(|site| site.starts_with("/E/")), "{sites:?}");
        }
        Ok(())
    }

    /// A node an instance silences is restricted at its depth in the instance,
    /// variant selections counted, whether a deeper prim's index culls the node
    /// before it is silenced or after (C++ `PcpNodeRef::SetInert`).
    #[test]
    fn instance_local_restricted() -> Result<()> {
        let root = r#"#usda 1.0
def "R" (references = @m.usda@</M>) {
    def "Arm" { def "Inst" (instanceable = true references = </Src>) { def "A" { def "B" {} } } }
}
def "Src" { def "A" { def "B" {} } }
"#;
        let inherits = r#"#usda 1.0
def "M" {
    def "Arm" (inherits = </M/Sym>) {}
    class "Sym" { def "Inst" { def "A" {} } }
}
"#;
        let specializes = r#"#usda 1.0
def "M" (variants = { string v = "x" } prepend variantSets = "v") {
    variantSet "v" = { "x" { def "Arm" (specializes = </M/Sym>) { def "Inst" {} } } }
    class "Sym" { def "Inst" { def "A" {} } }
}
"#;
        for (target, prim, site, culled, depth) in [
            (inherits, "/R/Arm/Inst/A", "/R/Arm/Inst/A", false, 3),
            (inherits, "/R/Arm/Inst/A/B", "/R/Arm/Inst/A/B", false, 3),
            (inherits, "/R/Arm/Inst/A", "/M/Arm/Inst/A", false, 3),
            (inherits, "/R/Arm/Inst/A/B", "/M/Arm/Inst/A/B", true, 3),
            (inherits, "/R/Arm/Inst/A/B", "/M/Sym/Inst/A/B", true, 3),
            (specializes, "/R/Arm/Inst/A", "/M/Arm/Inst/A", true, 3),
            (specializes, "/R/Arm/Inst/A", "/M{v=x}Arm/Inst/A", true, 4),
        ] {
            let layers = [("root.usda", root), ("m.usda", target)].map(|(name, text)| parse_named_layer(name, text));
            let mut graph = LayerGraph::from_layers(layers.into(), 0, sdf::LayerRegistry::default());
            let mut cache = fresh_cache();
            let path = sdf::path(prim)?;
            settled_index(&mut graph, &mut cache, &path)?;
            let nodes: Vec<_> = cache
                .cached(&path)
                .graph()
                .nodes()
                .map(|node| {
                    let site = node.path().as_str();
                    (site, node.is_inert(), node.is_culled(), node.restriction_depth())
                })
                .collect();
            assert!(
                nodes.contains(&(site, true, culled, depth)),
                "{prim}: {site} in {nodes:?}"
            );
        }
        Ok(())
    }

    /// A culled node kept for the strength order of a propagated specializes is
    /// restricted at its own depth, variant selections counted, and the inert
    /// specializes it orders at 1 (C++ `PcpNodeRef::SetCulled` and `_AddArc`).
    #[test]
    fn retained_culled_restricted() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(
            r#"#usda 1.0
def "P" (references = </C>) { def "D" { def "L" {} } }
def "C" (variants = { string v = "x" } prepend variantSets = "v") {
    variantSet "v" = { "x" (specializes = </Cls>) {} }
}
class "Cls" { def "D" {} }
"#,
        );
        let path = sdf::path("/P/D")?;
        settled_index(&mut graph, &mut cache, &path)?;
        let nodes: Vec<_> = cache
            .cached(&path)
            .graph()
            .nodes()
            .map(|node| (node.path().as_str(), node.is_culled(), node.restriction_depth()))
            .collect();
        for expected in [
            ("/C/D", true, 2),
            ("/C{v=x}D", true, 3),
            ("/Cls/D", true, 1),
            ("/Cls/D", false, 0),
        ] {
            assert!(nodes.contains(&expected), "{expected:?} in {nodes:?}");
        }
        Ok(())
    }

    /// A node with no spec stays while a `clips` field is authored at its site
    /// or above it, and an unrelated one beside it goes. An empty `clips` counts
    /// and `clipSets` does not (C++ `PcpNodeRef::HasValueClips`).
    #[test]
    fn value_clips_keep_nodes() -> Result<()> {
        for (field, kept) in [
            ("", false),
            ("clips = { dictionary default = { string primPath = \"/C\" } }", true),
            ("clips = {}", true),
            ("prepend clipSets = [\"a\"]", false),
        ] {
            let text = format!(
                r#"#usda 1.0
def "P" (references = [</C>, </E>]) {{ def "D" {{ def "L" {{}} }} }}
def "C" ({field}) {{}}
def "E" {{}}
def "Outer" ({field}) {{ def "In" {{}} }}
def "Q" (references = </Outer/In>) {{ def "D" {{ def "L" {{}} }} }}
"#
            );
            let (mut graph, mut cache) = in_memory_stack(&text);
            for (prim, target) in [
                ("/P/D", "/C/D"),
                ("/P/D/L", "/C/D/L"),
                ("/Q/D", "/Outer/In/D"),
                ("/Q/D/L", "/Outer/In/D/L"),
            ] {
                let path = sdf::path(prim)?;
                settled_index(&mut graph, &mut cache, &path)?;
                let sites: Vec<_> = cache.cached(&path).nodes().map(|node| node.path().as_str()).collect();
                assert_eq!(sites.contains(&target), kept, "{prim} with {field:?}: {sites:?}");
                assert!(!sites.iter().any(|site| site.starts_with("/E")), "{prim}: {sites:?}");
            }
        }
        Ok(())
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

    /// A relocated prim's index carries relocate nodes whose grafted source
    /// subtree forms a consistent tree: every stored parent link is mirrored by
    /// the parent's child list.
    #[test]
    fn relocate_nodes_form_subtree() -> Result<()> {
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
            index.arena().any(|n| n.arc() == ArcType::Relocate),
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
        let root = format!("{}/fixtures/relocate_multilayer/root.usda", manifest_dir());
        let (graph, mut cache) = collected_stack(&root);
        let path = sdf::path("/World/Dst")?;
        cache.ensure_index(&graph.read_view(), &path)?;
        let index = cache.cached(&path);

        // The relocate source node is composed inert (salted earth), so it is
        // retained in the arena but skipped by `nodes`/`all_nodes`.
        let relocate = index
            .arena()
            .find(|n| n.arc() == ArcType::Relocate)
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

    /// The dependency nodes an index registers at a site, collected — the
    /// tests' view of [`PrimIndex::dependency_nodes_at`], which appends into a
    /// caller's buffer so a change round can reuse one.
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

    /// Identity is the whole diagnostic, not the property it names: one
    /// property with a defining attribute and two conflicting relationship
    /// specs in different layers yields two diagnostics that share a variant
    /// and a property path.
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

    /// A relocate holds the identity map, so a change at the source steps out
    /// into the target's namespace (C++ `_ProcessDependentNode`).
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
        assert_eq!(index.node(node).arc(), ArcType::Relocate);
        assert_eq!(index.translate_dependency_path(node, &src), Some(dst.clone()));
        assert_eq!(
            index.translate_dependency_path(node, &sdf::path("/Source/Inner.op")?),
            Some(sdf::path("/Dest/Moved.op")?),
            "the property suffix rides along",
        );
        Ok(())
    }

    /// A relocate implied up an ancestor arc translates as the one it is
    /// implied from: a path steps out into the parent's namespace.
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
            .expect("the implied placeholder registers its source site");
        assert_eq!(index.node(node).arc(), ArcType::Relocate);
        assert_eq!(index.translate_dependency_path(node, &rig), Some(scope.clone()));
        Ok(())
    }

    /// The same placeholder inside a prototype registers the site under the
    /// instance the prototype composes as, and a change there is reported in
    /// the prototype.
    #[test]
    fn prototype_relocate_translates() -> Result<()> {
        let (graph, mut cache) = instanced_relocate_stack();
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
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
        let rig = sdf::path("/Inst/Rig")?;
        let node = *nodes_at_site(index, &scope, graph.root_id().unwrap(), &rig, &graph.read_view())
            .first()
            .expect("the placeholder registers its source site");
        assert_eq!(index.node(node).arc(), ArcType::Relocate);
        assert_eq!(
            index.translate_dependency_path(node, &rig),
            Some(sdf::path("/Inst/Scope")?)
        );
        let affected = cache.store.affected_paths(&graph, graph.root_id().unwrap(), &rig);
        assert!(affected.contains(&scope), "{affected:?}");
        Ok(())
    }

    /// The dependents of a layer stack read in a prototype are named in the
    /// prototype, a nested one included, and not beneath the instance it
    /// composes as.
    #[test]
    fn prototype_stack_dependents() -> Result<()> {
        let (graph, mut cache) = two_layer_stack(
            "#usda 1.0\n\
             def \"I\" (\n    instanceable = true\n    references = </B>\n) {}\n\
             def \"B\" {\n\
             def \"Direct\" (\n    references = @model.usd@</Tex>\n) {}\n\
             def \"Nested\" (\n    instanceable = true\n    references = </Inner>\n) {}\n\
             }\n\
             def \"Inner\" {\n\
             def \"Deep\" (\n    references = @model.usd@</Tex>\n) {}\n\
             }\n",
            "#usda 1.0\ndef \"Tex\" { custom double x = 1 }\n",
        );
        let view = graph.read_view();
        let mut expected = Vec::new();
        for proxy in ["/I/Direct", "/I/Nested/Deep"] {
            let shared = cache.effective_path(&view, &sdf::path(proxy)?)?;
            assert!(is_prototype_namespace(&shared), "{shared}");
            cache.ensure_index(&view, &shared)?;
            expected.push(shared);
        }
        let model = graph.id_of("model.usd").expect("loaded");
        let node = cache.cached(&expected[0]).nodes().find(|node| node.layer_id() == model);
        let stack = node.expect("the reference").layer_stack_id();

        let mut affected = cache.store.stack_affected_paths(stack);
        affected.sort();
        expected.sort();
        assert_eq!(affected, expected);
        Ok(())
    }

    /// A node erased from a prim in a prototype keeps being reached through the
    /// node of the prototype's root, and is reported in the prototype.
    #[test]
    fn prototype_erased_translates() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(
            "#usda 1.0\n\
             def \"Ref\" {}\n\
             def \"Other\" { def \"Child\" {} }\n\
             def \"Inst\" (\n    instanceable = true\n    references = [</Ref>, </Other>]\n) {}\n",
        );
        let view = graph.read_view();
        cache.ensure_index(&view, &sdf::path("/Inst")?)?;
        let child = cache.effective_path(&view, &sdf::path("/Inst/Child")?)?;
        assert_eq!(child, sdf::path("/__Prototype_1/Child")?);
        cache.ensure_index(&view, &child)?;

        let site = sdf::path("/Ref/Child")?;
        let index = cache.cached(&child);
        assert!(
            index.dependency_nodes().all(|node| *node.path() != site),
            "the reference without a child is erased"
        );
        let affected = cache.store.affected_paths(&graph, graph.root_id().unwrap(), &site);
        assert!(affected.contains(&child), "{affected:?}");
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

    /// A relocate under a reference: the referenced stack relocates
    /// `/Model/Rig` to `/Model/Scope`, so composing `/Ref/Scope` grafts an
    /// implied relocate placeholder onto the grandparent.
    fn referenced_relocate_stack() -> (LayerGraph, IndexCache) {
        relocate_stack("#usda 1.0\ndef \"Ref\" (\n    references = @model.usd@</Model>\n) {}\n")
    }

    /// [`referenced_relocate_stack`] with the referrer marked instanceable, so
    /// a read through the proxy materializes a prototype.
    fn instanced_relocate_stack() -> (LayerGraph, IndexCache) {
        relocate_stack(
            "#usda 1.0\ndef \"Inst\" (\n    references = @model.usd@</Model>\n    instanceable = true\n) {}\n",
        )
    }

    fn relocate_stack(root: &str) -> (LayerGraph, IndexCache) {
        const MODEL: &str = "#usda 1.0\n(\n    relocates = { </Model/Rig>: </Model/Scope> }\n)\ndef \"Model\" {\n    def \"Rig\" { custom double x = 1 }\n}\n";
        two_layer_stack(root, MODEL)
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
    /// relocated prim even though its node is inert. `/Source/Inner` relocates
    /// to `/Dest/Moved`; the source's ancestors (`/Source`) are not ancestors
    /// of the target, so only the source-site registration lets an edit at
    /// `/Source/Inner` invalidate `/Dest/Moved`.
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
                .graph_ancestor_lookup(&graph, graph.root_id().unwrap(), &src)
                .contains(&dst),
            "an edit at relocation source /Source/Inner must invalidate /Dest/Moved"
        );
        Ok(())
    }

    /// A relocation an enclosing one replaces reaches no referencing prim:
    /// `/Outer/View` depends on `/Outer/Old`, implied by the relocation onto
    /// `/A/New`, and not on `/Outer/Src`, from the one behind the `/B`
    /// reference it replaces (C++ 26.08). Without the enclosing relocation it
    /// depends on `/Outer/Src`.
    #[test]
    fn replaced_relocate_registers_nothing() -> Result<()> {
        let scene = |enclosing: &str| {
            format!(
                "#usda 1.0\n(\n    relocates = {{ {enclosing}</B/Src>: </B/New> }}\n)\n{}",
                r#"
def "Base" {
    def "Old" {
        def "O" {}
    }
}
def "Other" {
    def "Src" {
        def "SChild" {}
    }
}
def "A" (references = [</Base>, </B>]) {
    def "View" (references = </A/New>) {}
}
def "B" (references = </Other>) {}
def "Outer" (references = </A>) {}
"#
            )
        };
        let view = sdf::path("/Outer/View")?;
        for (enclosing, old, src) in [("</A/Old>: </A/New>, ", true, false), ("", false, true)] {
            let (mut graph, mut cache) = in_memory_stack(&scene(enclosing));
            settled_index(&mut graph, &mut cache, &view)?;
            for (site, expected) in [("/Outer/Old", old), ("/Outer/Src", src)] {
                let reached = cache
                    .store()
                    .graph_ancestor_lookup(&graph, graph.root_id().unwrap(), &sdf::path(site)?)
                    .contains(&view);
                assert_eq!(reached, expected, "{enclosing:?} {site}");
            }
        }
        Ok(())
    }

    /// A recoverable composition error on an ancestor must not erase a
    /// descendant's own opinions. `/A` references a missing layer — an error
    /// the cache records and continues past — yet `/A/B`'s local opinion still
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
    /// does via a scoped drop + re-query) does not duplicate it, and a prim
    /// that composes cleanly leaves no stale error behind.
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

        // A prim with no error leaves no entry, so its (absent) errors can't go
        // stale.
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
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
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

    /// A reference's asset-path expression authored inside a referenced layer
    /// is evaluated against the composed expression variables, with the
    /// referencing layer stack overriding the referenced one (C++
    /// `PcpExpressionVariables`). The root sets `TARGET = "right.usda"`,
    /// overriding mid.usda's local `TARGET = "wrong.usda"`, so `/Model`
    /// resolves through mid to right.usda — collection must load right.usda for
    /// the arc to compose rather than the locally-named wrong.usda.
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

    /// Instances sharing a prototype compose their subtree once: every
    /// instance's descendants redirect into the shared prototype namespace, so
    /// the descendant is indexed under `/__Prototype_N` and never under an
    /// instance's own path (spec 11.3.3).
    #[test]
    fn instances_share_prototype() -> Result<()> {
        let root = format!("{}/fixtures/instancing_shared.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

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

    /// Reading a deep instance-proxy value composes the shared prototype
    /// subtree once: the instance-ness check on an intermediate proxy prim
    /// redirects to the shared `/__Prototype_N` index instead of composing a
    /// throwaway literal index per instance, so no intermediate proxy path is
    /// ever indexed (spec 11.3.3).
    #[test]
    fn proxy_descendants_share_prototype() -> Result<()> {
        let root = format!("{}/fixtures/instancing_deep.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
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

    /// A nested instance inside a prototype namespace mints its own prototype
    /// and its descendants redirect onto it: both an outer proxy
    /// (`/A/Nested/Leaf`) and the prototype-namespace path
    /// (`/__Prototype_1/Nested/Leaf`) resolve through the nested prototype, so
    /// the nested descendant never composes in place under the outer prototype
    /// (spec 11.3.3).
    #[test]
    fn nested_prototype_proxy_redirects() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_in_prototype.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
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

        // Both redirect to the nested prototype; neither the
        // prototype-namespace nested descendant nor the outer proxy is composed
        // in place.
        assert!(cache.is_indexed(&sdf::path("/__Prototype_2/Leaf")?));
        assert!(!cache.is_indexed(&sdf::path("/__Prototype_1/Nested/Leaf")?));
        assert!(!cache.is_indexed(&sdf::path("/A/Nested/Leaf")?));

        // The nested instance reached via the instance namespace (/A/Nested)
        // and via the prototype namespace (/__Prototype_1/Nested) is the same
        // shared composition, so both resolve to one nested prototype — exactly
        // two prototypes total, not three.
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
    /// in any order and on a fresh cache each time, registers that one
    /// instance, while the outer prototype keeps reporting both of its own.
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

    /// A prim that adds no arc of its own holds its parent's node data, and so
    /// does a prim inside an instance, whose opinions at the instance's own
    /// namespace are inerted per prim.
    #[test]
    fn child_shares_node_data() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_chain.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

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
        let shared_with_source = cache.prototypes().iter().any(|prototype| {
            cache.instances_of(prototype).first().is_some_and(|source| {
                cache.is_indexed(source)
                    && cache
                        .cached(source)
                        .graph()
                        .shares_data_with(cache.cached(prototype).graph())
            })
        });
        assert!(shared_with_source, "a prototype holds its source instance's node data");

        let stats = cache.graph_stats();
        assert!(stats.shared < stats.graphs, "{stats:?}");
        Ok(())
    }

    /// A nested instance whose reference targets a sub-root prim composes from
    /// its prim inside the enclosing prototype (spec 11.3.3): seeding the
    /// nested prototype from the outer proxy's own namespace instead leaves its
    /// descendants with no contributing specs.
    #[test]
    fn nested_subroot_proxy() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_subroot.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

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
    /// descendants. The structural trunk partition keeps it shared on two
    /// counts: the arc is authored on the prim it targets rather than above the
    /// instance, and its parent (the prototype root) is not on the instance
    /// trunk.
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

        // Child names come from the shared prototype: ProtoChild from /Proto
        // and OtherChild from the nested /Other reference (the leaked case the
        // flat depth proxy dropped).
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
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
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
    /// reference does not change what composes. The instanceable arc is
    /// authored in the referenced namespace, so its namespace depth is
    /// shallower than the nested instance's stage depth and must be told apart
    /// from the outer reference by where its arc was introduced relative to the
    /// instance.
    #[test]
    fn ancestral_reference_prototype() -> Result<()> {
        let root = format!("{}/fixtures/instancing_ancestral_reference.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

        // The instance one level below the root and the instance at the root
        // are the same shared composition, so they share a single prototype.
        let shallow = cache.prototype_of(&graph.read_view(), &sdf::path("/Shallow/A")?)?;
        let deep = cache.prototype_of(&graph.read_view(), &sdf::path("/Deep/G/A")?)?;
        assert_eq!(shallow, deep, "nesting the referencing prim must not change the key");
        let proto = deep.expect("nested instance resolves a prototype");
        assert_eq!(cache.prototypes(), vec![proto.clone()]);

        // The prototype materializes: the instanceable arc stayed shared, so
        // the referenced subtree is there rather than an empty root.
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

    /// A prototype root whose shared content carries `instanceable = true` —
    /// the opinion an asset authors on the prim its referencing layer targets —
    /// is still not an instance (spec 11.3.3). The opinion describes the prims
    /// that share the prototype, so the prototype keeps it as content but mints
    /// no prototype of its own and composes its plain content in place.
    #[test]
    fn prototype_root_instanceable() -> Result<()> {
        let root = format!(
            "{}/fixtures/instancing_prototype_root_instanceable.usda",
            manifest_dir()
        );
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

        let proto = cache
            .prototype_of(&graph.read_view(), &sdf::path("/World/Place")?)?
            .expect("the referencing prim is an instance");

        // The opinion resolves true on the prototype root, yet the root is not
        // an instance and so mints nothing further.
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

        // Its content composes in place rather than redirecting back through
        // it.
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

    /// A property authored at an instance root is local to the instance, so
    /// the prototype's index composes only the referenced value (spec 11.3.3).
    /// The stage reads a prototype root through an empty index; this is the
    /// source index its children deepen.
    #[test]
    fn root_inerts_instance_overrides() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_root_override.usda")?;
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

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
    /// prototype's index reads the opinion authored inside it, at `/A{v=x}`
    /// (spec 11.3.3).
    #[test]
    fn root_keeps_variant_opinions() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_variant_root.usda")?;
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;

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
}
