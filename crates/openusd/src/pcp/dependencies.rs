//! Reverse dependency index from layer sites to composed prim indices.
//!
//! For each composed [`PrimIndex`], records the `(layer stack, site_path)`
//! pairs read by its graph. When an authoring change reports "layer L
//! changed at path P", [`ancestor_sites`](Dependencies::ancestor_sites) (plus
//! [`subtree_lookup`](Dependencies::subtree_lookup) for fanout downward)
//! returns the registrations that change reaches, through the stacks L is a
//! member of. The pairs are untranslated: naming
//! the composed path a dependent is affected at needs that dependent's own
//! composition graph, which this table does not hold, so
//! [`IndexStore`](super::index_store::IndexStore) joins and translates them.
//! [`indices_for_layers`](Dependencies::indices_for_layers) answers the
//! whole-layer question a mute/unmute or layer-stack edit asks, from the
//! indices composing against each stack that holds the layer.
//!
//! This is C++ `Pcp_Dependencies`, which also keys sites by layer stack.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::Hash;
use std::mem;
use std::slice;

use rustc_hash::FxHashSet;

use crate::sdf::{self, Path};
use crate::tf::{self, par::*};

use super::prim_index::{PrimIndex, registers_site};
use super::prim_indexer::ExprVarDeps;
use super::{GraphState, LayerId, LayerStackId};

#[derive(Debug, Default)]
pub(super) struct Dependencies {
    /// `per_stack[stack][site_path]` = prim index paths that read this site
    /// through a node composing against `stack`. A change to a layer reaches
    /// the sites of every stack holding it
    /// ([`stacks_using`](super::layer_graph::GraphState::stacks_using)).
    ///
    /// The inner map is an [`sdf::PathTable`] so
    /// [`subtree_lookup`](Self::subtree_lookup) is a subtree walk rather than a
    /// full scan.
    per_stack: HashMap<LayerStackId, sdf::PathTable<Vec<Path>>>,
    /// Reverse map for cheap removal: `prim_index_path` → list of (stack, site)
    /// it registered. Avoids re-walking the index when invalidating.
    ///
    /// Its keys are also the layer-agnostic registrations of the prims, each
    /// observing exactly its own path: every registered prim has an entry,
    /// so an empty or cache-miss index stays findable when a spec is first
    /// authored at its path on a layer its graph does not yet touch; one
    /// entry per prim covers that prim on every layer.
    by_prim: sdf::PathMap<Vec<(LayerStackId, Path)>>,
    /// Prim-index paths with a dependency node composing against the stage root
    /// layer stack, the self-Root edge included. A change to a layer of the
    /// root stack reaches these
    /// ([`indices_for_layers`](Self::indices_for_layers)); a change to another
    /// stack reaches the indices in its [`by_stack`](Self::by_stack) entry. A
    /// muted reference/payload target reached by nothing is tracked by
    /// canonical identifier in
    /// [`by_muted_canonical`](Self::by_muted_canonical).
    root_users: sdf::PathSet,
    /// Reverse `canonical muted identifier → prim-index-paths` map: which
    /// indices depend on a reference/payload target's *mute state* without
    /// reaching it through a live site. Two cases resolve to one key here — a
    /// target muted before it ever loaded (never interned, so keyed by the
    /// canonical identifier the mute matched), and one muted after loading (its
    /// stack emptied, grafting no node, so keyed by the interned target root's
    /// identifier, which equals that same canonical). Unmuting a target fans
    /// back to these indices
    /// ([`indices_for_mute_toggle`](Self::indices_for_mute_toggle)); muting a
    /// still-loaded target reaches its referrer through the stacks holding the
    /// target's layers.
    by_muted_canonical: HashMap<String, sdf::PathSet>,
    /// The canonical identifiers `prim_index_path` registered under in
    /// `by_muted_canonical`, for O(1) retraction on removal.
    by_prim_muted: sdf::PathMap<HashSet<String>>,
    /// Reverse `layer → prim-index-paths` map for `defaultPrim` consultation:
    /// which indices resolved a reference or payload target through this
    /// layer's default because the arc named no prim. Registered whether or not
    /// the layer named one — an unresolved default grafts no node, so no site
    /// records it — and read by
    /// [`prims_using_default_prim`](Self::prims_using_default_prim) to evict
    /// exactly those indices when the field is edited.
    by_default_prim: HashMap<LayerId, sdf::PathSet>,
    /// The layers `prim_index_path` registered under in `by_default_prim`, for
    /// O(1) retraction on removal.
    by_prim_default_prim: sdf::PathMap<HashSet<LayerId>>,
    /// Reverse `layer stack → prim-index-paths` map over the stacks each
    /// index's dependency nodes compose against. An `expressionVariables` edit
    /// whose stack delta demands a full resync — the variable source changed,
    /// or a changed name is one of the stack's own sublayer dependencies —
    /// collects its victims here (C++ resyncs every prim using the layer
    /// stack). The root stack is never recorded: every prim composes in it, so
    /// its entry would mirror every cached path;
    /// [`prims_for_stack`](Self::prims_for_stack) answers for it with the
    /// pseudo-root instead.
    by_stack: HashMap<LayerStackId, sdf::PathSet>,
    /// The stacks `prim_index_path` registered under — in
    /// [`by_stack`](Self::by_stack), [`by_stack_vars`](Self::by_stack_vars), or
    /// both — for O(1) retraction on removal. Absent for a prim with neither
    /// registration, the common arc-free, expression-free case.
    by_prim_stacks: sdf::PathMap<HashSet<LayerStackId>>,
    /// Per-stack expression-variable dependencies:
    /// `by_stack_vars[stack][prim]` = the variable names `prim`'s build read
    /// from `stack`'s composed set (C++
    /// `PcpExpressionVariablesDependencyData`). A variable edit that changes
    /// neither the stack's source nor its sublayer selection resyncs only the
    /// prims whose recorded names intersect the changed set
    /// ([`prims_using_vars`](Self::prims_using_vars)). Unlike
    /// [`by_stack`](Self::by_stack), the root stack appears here — its per-prim
    /// names are exactly what the targeted lookup needs.
    by_stack_vars: HashMap<LayerStackId, sdf::PathMap<HashSet<String>>>,
}

impl Dependencies {
    /// Adds to `kept` every layer a cached prim index depends on outside its
    /// layer stacks: a reference or payload target read only for its
    /// `defaultPrim`.
    pub(crate) fn mark_live_layers(&self, kept: &mut HashSet<LayerId>) {
        kept.extend(self.by_default_prim.keys());
    }

    /// Registers `registration` as the dependencies of `prim_index_path`,
    /// replacing any prior registration for the same prim. A change to any
    /// member layer of a registered site's stack fans out to this prim.
    pub(super) fn add(&mut self, prim_index_path: &Path, registration: Registration) {
        // Clear any previous registration before adding the new one.
        self.remove(prim_index_path);
        for (stack, site) in &registration.sites {
            self.per_stack
                .entry(*stack)
                .or_default()
                .get_or_insert_default(site)
                .push(prim_index_path.clone());
        }
        let entry = [(prim_index_path.clone(), registration)];
        file_stacks(&mut self.by_stack, &entry);
        file_keyed(
            &entry,
            &mut self.root_users,
            &mut self.by_muted_canonical,
            &mut self.by_default_prim,
        );
        file_owned(
            entry,
            &mut self.by_prim,
            &mut self.by_prim_stacks,
            &mut self.by_prim_muted,
            &mut self.by_prim_default_prim,
            &mut self.by_stack_vars,
        );
    }

    /// [`add`](Self::add) for each prim of `batch`, in order. A batch of
    /// [`PARALLEL_BATCH`](Self::PARALLEL_BATCH) prims or more, with threads
    /// to share it ([`tf::par::is_parallel`]), files on the thread pool
    /// ([`file_batch`](Self::file_batch)); a smaller one, or one without,
    /// files each prim in turn.
    pub(super) fn add_all(&mut self, batch: Vec<(Path, Registration)>) {
        if batch.len() < Self::PARALLEL_BATCH || !tf::par::is_parallel() {
            for (prim, registration) in batch {
                self.add(&prim, registration);
            }
            return;
        }
        self.file_batch(batch);
    }

    /// The size from which [`add_all`](Self::add_all) files a batch on the
    /// thread pool.
    const PARALLEL_BATCH: usize = 64;

    /// [`add`](Self::add) for each prim of `batch`, in order. Each group of
    /// maps is filed in a pass of its own over the batch, in batch order, and
    /// a site's dependents per layer stack, whose tables are independent, so
    /// under the `rayon` feature the passes and the stacks run together on
    /// the thread pool.
    fn file_batch(&mut self, batch: Vec<(Path, Registration)>) {
        debug_assert!(
            batch.iter().map(|(prim, _)| prim).collect::<HashSet<_>>().len() == batch.len(),
            "a batch registers each prim once"
        );
        // Removing and filing distinct prims touch disjoint entries, so the
        // batch's prior registrations all leave before any filing.
        for (prim, _) in &batch {
            self.remove(prim);
        }
        let Self {
            per_stack,
            by_prim,
            root_users,
            by_muted_canonical,
            by_prim_muted,
            by_default_prim,
            by_prim_default_prim,
            by_stack,
            by_prim_stacks,
            by_stack_vars,
        } = self;
        // The passes reading the batch. Its sites are grouped by stack a chunk
        // of the batch per thread, each stack's chunks kept in batch order.
        let group = || {
            let chunks: Vec<_> = batch.chunks(batch.len().div_ceil(threads()).max(1)).collect();
            let grouped: Vec<_> = chunks
                .maybe_into_par_iter()
                .map(|chunk| {
                    let mut sites: HashMap<LayerStackId, Vec<(Path, Path)>> = HashMap::new();
                    for (prim, registration) in chunk {
                        for (stack, site) in &registration.sites {
                            sites.entry(*stack).or_default().push((site.clone(), prim.clone()));
                        }
                    }
                    sites
                })
                .collect();
            let mut sites: HashMap<LayerStackId, Vec<Vec<(Path, Path)>>> = HashMap::new();
            for (stack, pairs) in grouped.into_iter().flatten() {
                sites.entry(stack).or_default().push(pairs);
            }
            sites
        };
        let stacks = || file_stacks(by_stack, &batch);
        let keyed = || file_keyed(&batch, root_users, by_muted_canonical, by_default_prim);
        let (sites, ((), ())) = tf::par::join(group, || tf::par::join(stacks, keyed));

        // The passes consuming the batch. The touched stacks' tables leave
        // the map while they are filed.
        // TODO(rayon): a stack's table files its sites on one thread, so the
        // batch's largest table, that of a stack many prims reference, bounds
        // this pass; filing one table in parallel needs it split by namespace
        // subtree.
        let tables = || {
            let filing: Vec<_> = sites
                .into_iter()
                .map(|(stack, sites)| (stack, per_stack.remove(&stack).unwrap_or_default(), sites))
                .collect();
            let filed: Vec<_> = filing
                .maybe_into_par_iter()
                .map(|(stack, mut table, sites)| {
                    for (site, prim) in sites.into_iter().flatten() {
                        table.get_or_insert_default(&site).push(prim);
                    }
                    (stack, table)
                })
                .collect();
            per_stack.extend(filed);
        };
        let owned = || {
            file_owned(
                batch,
                by_prim,
                by_prim_stacks,
                by_prim_muted,
                by_prim_default_prim,
                by_stack_vars,
            );
        };
        tf::par::join(tables, owned);
    }

    /// Drop all registered `(layer stack, site)` entries for `prim_index_path`.
    pub(super) fn remove(&mut self, prim_index_path: &Path) {
        let Some(sites) = self.retract(prim_index_path) else {
            return;
        };
        for (stack, site) in sites {
            self.retain_dependents(stack, &site, |p| p != prim_index_path);
        }
    }

    /// Drop the registrations of every prim in `prims`. The first prim that
    /// reaches a site drops all of the site's dependents in `prims`, so each
    /// site's dependent list is filtered once.
    ///
    /// The prims are retracted in the order given. A namespace order keeps
    /// consecutive retractions in neighbouring sites.
    pub(super) fn remove_all(&mut self, prims: &[Path]) {
        let removed: sdf::PathSet = prims.iter().cloned().collect();
        // The filtered sites that keep dependents outside `prims`. A site the
        // filter empties leaves the table, so a later prim finds nothing
        // there.
        let mut kept: FxHashSet<(LayerStackId, Path)> = FxHashSet::default();
        for prim in prims {
            for site in self.retract(prim).into_iter().flatten() {
                if !kept.contains(&site) && self.retain_dependents(site.0, &site.1, |p| !removed.contains(p)) {
                    kept.insert(site);
                }
            }
        }
    }

    /// Retracts every registration of `prim_index_path` except its entries in
    /// the per-site dependent lists, and returns the sites whose lists name
    /// it, or `None` for a prim with no registration.
    fn retract(&mut self, prim_index_path: &Path) -> Option<Vec<(LayerStackId, Path)>> {
        // Every registered prim has a `by_prim` entry, empty or not
        // (`file_owned`), so a prim without one has nothing else to retract:
        // a first registration returns here. Removing it drops the prim's
        // layer-agnostic self-registration too.
        let sites = self.by_prim.remove(prim_index_path)?;
        self.root_users.remove(prim_index_path);
        // Retract the two reverse-keyed registrations: the muted targets it
        // depends on the state of, and the layers whose `defaultPrim` it
        // consulted.
        retract(&mut self.by_muted_canonical, &mut self.by_prim_muted, prim_index_path);
        retract(
            &mut self.by_default_prim,
            &mut self.by_prim_default_prim,
            prim_index_path,
        );
        // Retract both stack-keyed registrations — the `by_stack` users and the
        // per-stack variable names — through the one per-prim stack set.
        if let Some(stacks) = self.by_prim_stacks.remove(prim_index_path) {
            for stack in stacks {
                if let Some(set) = self.by_stack.get_mut(&stack) {
                    set.remove(prim_index_path);
                    if set.is_empty() {
                        self.by_stack.remove(&stack);
                    }
                }
                if let Some(map) = self.by_stack_vars.get_mut(&stack) {
                    map.remove(prim_index_path);
                    if map.is_empty() {
                        self.by_stack_vars.remove(&stack);
                    }
                }
            }
        }
        Some(sites)
    }

    /// Keeps the dependents of `(stack, site)` that `keep` accepts, dropping
    /// the site, and then the stack's table, once empty. Returns whether the
    /// site keeps a dependent.
    fn retain_dependents(&mut self, stack: LayerStackId, site: &Path, keep: impl FnMut(&Path) -> bool) -> bool {
        let Some(map) = self.per_stack.get_mut(&stack) else {
            return false;
        };
        let Some(deps) = map.get_mut(site) else {
            return false;
        };
        deps.retain(keep);
        if !deps.is_empty() {
            return true;
        }
        map.remove(site);
        if map.is_empty() {
            self.per_stack.remove(&stack);
        }
        false
    }

    /// The registered `(site, dependent)` pairs a change at
    /// `(layer_id, site_path)` reaches — the site itself and every ancestor of
    /// it, each paired with a prim index that reads it. Untranslated: this
    /// table holds no composition graphs, so it cannot say what composed path a
    /// dependent is affected at. [`IndexStore`](super::index_store::IndexStore)
    /// joins each pair to the dependent's live index and translates there.
    ///
    /// The ancestor walk matches C++ `Pcp_DidChangeDependents` (changes.cpp):
    /// an arc introduced at `/Foo` makes `/Foo/Bar`'s composed index depend
    /// transitively on opinions at `/Foo`, so a change at `/Foo` reaches
    /// `/Foo/Bar` too.
    ///
    /// A dependent reading the site through two stacks that both hold
    /// `layer_id` is paired with it once per stack.
    pub(super) fn ancestor_sites<'a>(
        &'a self,
        graph: &'a GraphState,
        layer_id: LayerId,
        site_path: &'a Path,
    ) -> impl Iterator<Item = (&'a Path, &'a Path)> {
        self.stack_tables(graph, layer_id)
            .flat_map(move |map| ancestors_to_variant_boundary(site_path).filter_map(|p| map.get_key_value(&p)))
            .flat_map(|(site, deps)| deps.iter().map(move |dep| (site, dep)))
    }

    /// Whether `path` or an ancestor of it carries a layer-agnostic
    /// self-registration ([`by_prim`](Self::by_prim)), stopping at a
    /// variant-selection boundary like
    /// [`ancestor_sites`](Self::ancestor_sites).
    ///
    /// A self-registration observes exactly its own path, so an ancestor
    /// holding one says only that the changed path itself is affected — which
    /// is what the caller contributes, at any depth.
    pub(super) fn has_path_ancestor(&self, path: &Path) -> bool {
        ancestors_to_variant_boundary(path).any(|p| self.by_prim.contains_key(&p))
    }

    /// Find prim indices whose graph reads exactly `(layer_id, site_path)`,
    /// with no ancestor or subtree walk. The spec-tier rescan uses this to
    /// reach the nodes sitting at that precise site whose `has_specs` flag an
    /// inert spec add or remove can flip.
    pub(super) fn exact_lookup(&self, graph: &GraphState, layer_id: LayerId, site_path: &Path) -> Vec<Path> {
        let per_stack = self
            .stack_tables(graph, layer_id)
            .filter_map(|map| map.get(site_path))
            .map(Vec::as_slice);
        Self::dedup_paths(
            per_stack
                .chain(std::iter::once(self.path_dependents(site_path)))
                .flatten(),
        )
    }

    /// Whether `prim`'s graph registers the site `(layer_id, site_path)`,
    /// leaving its layer-agnostic self-registration out.
    pub(super) fn registers(&self, graph: &GraphState, layer_id: LayerId, site_path: &Path, prim: &Path) -> bool {
        self.stack_tables(graph, layer_id)
            .any(|map| map.get(site_path).is_some_and(|deps| deps.contains(prim)))
    }

    /// Find prim indices whose graph-derived dependency site is at or below
    /// `prefix` in `layer_index`.
    ///
    /// Used to fan out an invalidation downward to the cross-namespace
    /// dependents a
    /// [`drop_index_subtrees`](super::IndexCache::drop_index_subtrees) of
    /// `prefix` misses: a prim like `/World/Inst` whose own path lies outside
    /// `prefix` but whose graph references `/Foo/Model` under it. Walks the
    /// `prefix` subtree of the dependency [`sdf::PathTable`] of each stack
    /// holding the layer.
    ///
    /// The layer-agnostic self-registrations ([`by_prim`](Self::by_prim))
    /// are not folded in here: a prim whose only registration is its own
    /// path under `prefix` is a namespace descendant of `prefix`, so the
    /// caller's literal-path subtree drop already reaches it.
    pub(super) fn subtree_lookup(&self, graph: &GraphState, layer_id: LayerId, prefix: &Path) -> Vec<Path> {
        Self::dedup_paths(
            self.stack_tables(graph, layer_id)
                .flat_map(|map| map.subtree(prefix).flat_map(|(_, deps)| deps.as_slice())),
        )
    }

    /// The site tables of the stacks holding `layer_id`.
    fn stack_tables<'a>(
        &'a self,
        graph: &'a GraphState,
        layer_id: LayerId,
    ) -> impl Iterator<Item = &'a sdf::PathTable<Vec<Path>>> {
        graph
            .stacks_using(layer_id)
            .filter_map(|stack| self.per_stack.get(&stack))
    }

    /// Prim indices to invalidate for a change to any layer in `affected`:
    /// those composing against a stack that holds one of them, deduplicated.
    /// The victim set for a mute/unmute or a
    /// `subLayers`/offset/relocate/`timeCodesPerSecond`/`expressionVariables`
    /// edit (C++ `PcpChanges` layer-stack fanout), each of which the caller
    /// names by layers that stay members of the stacks the change restructures.
    /// A referrer that only *skipped* a muted target reaches it through
    /// [`indices_for_mute_toggle`](Self::indices_for_mute_toggle).
    pub(super) fn indices_for_layers(&self, graph: &GraphState, affected: &HashSet<LayerId>) -> Vec<Path> {
        let stacks: BTreeSet<LayerStackId> = affected.iter().flat_map(|&layer| graph.stacks_using(layer)).collect();
        Self::dedup_paths(self.stack_users(&stacks))
    }

    /// The prim indices composing against one of `stacks`: the
    /// [`root_users`](Self::root_users) for the root stack and the
    /// [`by_stack`](Self::by_stack) entry for any other, which also holds the
    /// indices that read the stack's expression variables. An index using
    /// several of the stacks repeats.
    fn stack_users<'a>(&'a self, stacks: &'a BTreeSet<LayerStackId>) -> impl Iterator<Item = &'a Path> {
        stacks
            .iter()
            .filter_map(|stack| match *stack {
                LayerStackId::ROOT => Some(&self.root_users),
                stack => self.by_stack.get(&stack),
            })
            .flatten()
    }

    /// Prim indices whose composition uses the layer stack `stack`, as an
    /// invalidation victim list. The victim set for an `expressionVariables`
    /// delta that demands a full per-stack resync: the stack's variable source
    /// changed, or a changed name is one of its own sublayer dependencies (C++
    /// resyncs every prim using the layer stack in both cases). The root
    /// stack's users are every cached prim — [`by_stack`](Self::by_stack)
    /// leaves it unrecorded — named as the single pseudo-root entry, whose
    /// subtree drop is the whole cache.
    pub(super) fn prims_for_stack(&self, stack: LayerStackId) -> Vec<Path> {
        if stack == LayerStackId::ROOT {
            return vec![Path::abs_root()];
        }
        keyed_prims(&self.by_stack, &stack)
    }

    /// Prim indices whose composition resolved a reference or payload target
    /// through `layer`'s `defaultPrim`, because the arc named no prim — the
    /// victim set for an edit to that field.
    ///
    /// Layer-keyed with no ancestor or subtree walk: what was read is layer
    /// metadata, not a site, and a namespace descendant of a consumer inherits
    /// the record through its ancestral seed, so it registers here in its own
    /// right.
    pub(super) fn prims_using_default_prim(&self, layer: LayerId) -> Vec<Path> {
        keyed_prims(&self.by_default_prim, &layer)
    }

    /// Prim indices that recorded reading one of `changed` from `stack`'s
    /// composed expression variables — the targeted victim set for a variable
    /// edit that changed neither the stack's source nor its sublayer selection
    /// (C++ `PcpExpressionVariablesDependencyData` intersection).
    pub(super) fn prims_using_vars(&self, stack: LayerStackId, changed: &HashSet<String>) -> Vec<Path> {
        self.by_stack_vars
            .get(&stack)
            .into_iter()
            .flatten()
            .filter(|(_, names)| !names.is_disjoint(changed))
            .map(|(prim, _)| prim.clone())
            .collect()
    }

    /// Prim indices to invalidate when the entry muted under `keys` toggles
    /// muted state (from [`MuteChange`](super::MuteChange)): the indices
    /// composing against one of `stacks`, which held one of its affected
    /// layers before or after the toggle (a still-loaded target reached
    /// before it), plus those that only *skipped* the target and recorded
    /// it in `by_muted_canonical` under one of `keys` (muted before loading,
    /// or after its stack emptied). Deduplicated in one pass over both
    /// streams.
    pub(super) fn indices_for_mute_toggle(&self, stacks: &BTreeSet<LayerStackId>, keys: &[String]) -> Vec<Path> {
        let by_canonical = keys.iter().filter_map(|key| self.by_muted_canonical.get(key)).flatten();
        Self::dedup_paths(self.stack_users(stacks).chain(by_canonical))
    }

    /// Prim indices that observe exactly `path`, independent of layer.
    ///
    /// [`exact_lookup`](Self::exact_lookup) folds this in, as does a
    /// significant change's fanout through
    /// [`has_path_ancestor`](Self::has_path_ancestor), so a first opinion
    /// authored at `path` reaches the prims registered there regardless of
    /// which layer carried it.
    fn path_dependents(&self, path: &Path) -> &[Path] {
        self.by_prim
            .get_key_value(path)
            .map_or(&[], |(prim, _)| slice::from_ref(prim))
    }

    /// Collects the deduplicated union of dependent paths, preserving
    /// first-seen order. Callers flatten their per-site lists into one path
    /// stream.
    fn dedup_paths<'a>(deps: impl Iterator<Item = &'a Path>) -> Vec<Path> {
        let mut out: Vec<Path> = Vec::new();
        let mut seen = HashSet::<&Path, sdf::PathHasher>::default();
        for d in deps {
            if seen.insert(d) {
                out.push(d.clone());
            }
        }
        out
    }
}

/// What one composed prim index registers in [`Dependencies`]: a value
/// derived from the index alone, so a build computes it wherever it runs and
/// [`Dependencies::add`] only files it.
#[derive(Debug, Default)]
pub(super) struct Registration {
    /// The `(layer stack, site path)` pairs the index's graph reads, each
    /// once, in graph order.
    sites: Vec<(LayerStackId, Path)>,
    /// Whether a node composes against the root stack, the self-Root edge
    /// the site list skips included.
    root_user: bool,
    /// The layer stacks the index composes against or read a variable from.
    /// The root stack appears only for a variable read: every prim composes
    /// in it, so [`Dependencies::prims_for_stack`] answers for it with the
    /// pseudo-root.
    stacks: HashSet<LayerStackId>,
    /// The expression-variable names the build read, per stack.
    vars: Vec<(LayerStackId, HashSet<String>)>,
    /// The canonical identifiers of the muted reference and payload targets
    /// the index depends on the mute state of.
    muted: HashSet<String>,
    /// The layers whose `defaultPrim` the composition consulted.
    defaults: HashSet<LayerId>,
}

impl Registration {
    /// Collects every `(layer stack, node.path)` site `index` references as a
    /// dependency of `prim_index_path`, together with the per-stack
    /// expression-variable names its build read (`expr_var_deps`, from
    /// [`BuildOutput::expr_var_deps`](super::prim_indexer::BuildOutput::expr_var_deps)).
    /// A site registers once, for its node's stack.
    ///
    /// The implicit "self" edge — a Root node whose path equals the prim's
    /// own path — is skipped to keep the map compact. C++
    /// `PcpDependencyTypeRoot` follows the same rule.
    pub(super) fn of(
        prim_index_path: &Path,
        index: &PrimIndex,
        graph: &GraphState,
        expr_var_deps: ExprVarDeps,
    ) -> Self {
        // `seen` provides O(1) dedup as we walk graph nodes; `sites` keeps
        // insertion order (irrelevant to lookups, but it helps debugging).
        let mut seen: FxHashSet<(LayerStackId, Path)> = FxHashSet::default();
        let mut sites: Vec<(LayerStackId, Path)> = Vec::new();
        let mut root_user = false;
        let mut stacks: HashSet<LayerStackId> = HashSet::new();
        // Include the culled nodes the graph keeps and inert relocation-source
        // nodes: authoring a spec at such a site must invalidate this prim so
        // the node un-culls / re-relocates on recomposition. A culled node the
        // graph erased still read its site: a spec authored there can bring it
        // back (C++ `PcpCulledDependency`).
        let live = index.dependency_nodes().map(|node| {
            debug_assert!(
                !node.layer_id().is_valid() || graph.stack_contains(node.layer_stack_id(), node.layer_id()),
                "a node's representative layer is a member of its stack, so the stack lookups reach it",
            );
            // The site list skips the self-Root edge to stay compact;
            // `root_user` keeps it (the prim reads its own root stack).
            (
                node.layer_stack_id(),
                node.path(),
                registers_site(node, prim_index_path),
            )
        });
        let erased = index
            .culled_dependencies()
            .iter()
            .map(|culled| (culled.layer_stack, &culled.site, true));
        for (stack, path, registers) in live.chain(erased) {
            if stack == LayerStackId::ROOT {
                root_user = true;
            } else {
                stacks.insert(stack);
            }
            if !registers {
                continue;
            }
            let key = (stack, path.clone());
            if seen.insert(key.clone()) {
                sites.push(key);
            }
        }
        // Fold the variable-reading stacks into the same retraction set, the
        // root stack included, since its per-prim names are what a targeted
        // variable lookup reads even though `by_stack` leaves it implicit.
        let vars: Vec<_> = expr_var_deps.into_iter().collect();
        stacks.extend(vars.iter().map(|(stack, _)| *stack));

        // A reference/payload target this index depends on the mute state of
        // but has no live site for: one muted before loading (never interned —
        // its canonical identifier is in `NonSiteDeps::muted_unloaded`), or one
        // muted after loading (its stack emptied, so it grafted no node — the
        // interned target root, muted under its location). Register both under
        // the key their mute is kept under so unmuting the target fans back
        // here, without counting it as reached.
        let muted = index
            .muted_unloaded_targets()
            .iter()
            .cloned()
            .chain(
                index
                    .muted_external_targets()
                    .iter()
                    .map(|&t| graph.location(t).to_string()),
            )
            .collect();
        // Collected through a set because one target reached by both a
        // `references` and a `payload` arc records twice.
        let defaults = index.default_prim_layers().iter().copied().collect();

        Self {
            sites,
            root_user,
            stacks,
            vars,
            muted,
            defaults,
        }
    }
}

/// Files each prim of `entries` in `by_stack` under the stacks it composes
/// against, the root stack aside.
fn file_stacks(by_stack: &mut HashMap<LayerStackId, sdf::PathSet>, entries: &[(Path, Registration)]) {
    for (prim, registration) in entries {
        for &stack in &registration.stacks {
            if stack != LayerStackId::ROOT {
                by_stack.entry(stack).or_default().insert(prim.clone());
            }
        }
    }
}

/// Files each prim of `entries` in [`Dependencies::root_users`] and the
/// sets keyed by a muted target or a `defaultPrim` layer.
fn file_keyed(
    entries: &[(Path, Registration)],
    root_users: &mut sdf::PathSet,
    by_muted_canonical: &mut HashMap<String, sdf::PathSet>,
    by_default_prim: &mut HashMap<LayerId, sdf::PathSet>,
) {
    for (prim, registration) in entries {
        if registration.root_user {
            root_users.insert(prim.clone());
        }
        for canonical in &registration.muted {
            by_muted_canonical
                .entry(canonical.clone())
                .or_default()
                .insert(prim.clone());
        }
        for &layer in &registration.defaults {
            by_default_prim.entry(layer).or_default().insert(prim.clone());
        }
    }
}

/// Files the per-prim entries each registration of `entries` moves into:
/// the sites and sets [`Dependencies::retract`] reads back, and the
/// expression-variable names per stack.
fn file_owned(
    entries: impl IntoIterator<Item = (Path, Registration)>,
    by_prim: &mut sdf::PathMap<Vec<(LayerStackId, Path)>>,
    by_prim_stacks: &mut sdf::PathMap<HashSet<LayerStackId>>,
    by_prim_muted: &mut sdf::PathMap<HashSet<String>>,
    by_prim_default_prim: &mut sdf::PathMap<HashSet<LayerId>>,
    by_stack_vars: &mut HashMap<LayerStackId, sdf::PathMap<HashSet<String>>>,
) {
    for (prim, registration) in entries {
        let Registration {
            sites,
            stacks,
            vars,
            muted,
            defaults,
            ..
        } = registration;
        for (stack, names) in vars {
            by_stack_vars.entry(stack).or_default().insert(prim.clone(), names);
        }
        // The common arc-free, expression-free index registers under no stack
        // (its only stack is the implicit root), so skip an empty entry.
        if !stacks.is_empty() {
            by_prim_stacks.insert(prim.clone(), stacks);
        }
        // The common unmuted index depends on no muted target, so an empty
        // entry is skipped.
        if !muted.is_empty() {
            by_prim_muted.insert(prim.clone(), muted);
        }
        // Likewise the common index resolves no `defaultPrim`.
        if !defaults.is_empty() {
            by_prim_default_prim.insert(prim.clone(), defaults);
        }
        // Filed even when empty: `retract` finds a registered prim by it, and
        // the key registers the prim's own path, independent of layer.
        // Without it, cached misses (empty `PrimIndex`) and self-Root-only
        // indices have no reverse-map entry, so an authoring change that
        // names exactly this path on a layer the graph doesn't already touch
        // cannot reach them. The per-layer lookups fold the keys in (see
        // [`Dependencies::path_dependents`]), so one layer-agnostic entry per
        // prim keeps every layer covered.
        by_prim.insert(prim, sites);
    }
}

/// `path` and its ancestors, stopping where a variant selection ends the
/// namespace chain (C++ `Pcp_Dependencies::ForEachDependencyOnSite`, USD mode).
///
/// A variant-selection path is not a namespace child of the prim it sits under,
/// so `/Model{lod=high}/Child` depends on opinions at `/Model{lod=high}` but
/// not on those at `/Model`. The selection path is visited and then ends the
/// walk; a `site_path` that is itself one yields only itself.
fn ancestors_to_variant_boundary(path: &Path) -> impl Iterator<Item = Path> {
    let mut past_boundary = false;
    path.ancestors()
        .take_while(move |p| !mem::replace(&mut past_boundary, p.is_variant_selection()))
}

/// The prim indices registered under `key`, as an invalidation victim list.
fn keyed_prims<K: Eq + Hash>(map: &HashMap<K, sdf::PathSet>, key: &K) -> Vec<Path> {
    map.get(key).into_iter().flatten().cloned().collect()
}

/// Drops `prim`'s registrations from a `key → prims` map and its `prim → keys`
/// reverse, leaving no empty entry behind in either.
fn retract<K: Eq + Hash>(forward: &mut HashMap<K, sdf::PathSet>, reverse: &mut sdf::PathMap<HashSet<K>>, prim: &Path) {
    for key in reverse.remove(prim).into_iter().flatten() {
        if let Some(set) = forward.get_mut(&key) {
            set.remove(prim);
            if set.is_empty() {
                forward.remove(&key);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::Debug;

    use super::*;
    use crate::pcp::LayerGraph;
    use crate::pcp::LayerStackId;
    use crate::pcp::layer_graph::ExternalStack;
    use crate::pcp::mapping::MapFunction;
    use crate::pcp::prim_graph::ArcType;
    use crate::pcp::prim_graph::NodeDesc;

    fn p(s: &str) -> Path {
        Path::new(s).expect("valid path")
    }

    /// Registers `index`'s dependencies for `path`, as a cached build does.
    fn add(deps: &mut Dependencies, path: &Path, index: &PrimIndex, graph: &GraphState, vars: ExprVarDeps) {
        deps.add(path, Registration::of(path, index, graph, vars));
    }

    /// A layer graph of `n` sublayer-free in-memory layers, so the sublayer
    /// stack rooted at the n-th layer is just that layer — the single-layer
    /// stacks a node's site registers against.
    fn graph(n: usize) -> LayerGraph {
        let layers = (0..n)
            .map(|i| sdf::Layer::new_in_memory(format!("l{i}.usda")))
            .collect();
        LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::default())
    }

    /// The dependent paths `ancestor_sites` reports for a site, deduplicated
    /// in first-seen order — what the table knows before any translation.
    fn dependents(deps: &Dependencies, graph: &GraphState, layer: LayerId, site: &Path) -> Vec<Path> {
        let mut out: Vec<Path> = Vec::new();
        for (_, dep) in deps.ancestor_sites(graph, layer, site) {
            if !out.contains(dep) {
                out.push(dep.clone());
            }
        }
        out
    }

    fn make_index(g: &LayerGraph, prim_path: &Path, nodes: Vec<(ArcType, LayerId, Path)>) -> PrimIndex {
        let mut idx = PrimIndex::default();
        for (arc, layer_id, node_path) in nodes {
            // The stack rooted at `layer_id` — `external_stack_id` resolves it
            // to the root or a plain instance the graph minted for each
            // sublayer-free layer. The fixture layers author no variables, so
            // the root stack is the empty context every arc carries.
            let stack = match g.external_stack_id(layer_id, LayerStackId::ROOT) {
                ExternalStack::Ready(id) => id,
                ExternalStack::Demand => panic!("no minted stack for test layer {layer_id:?}"),
            };
            let map = MapFunction::from_pair_identity(node_path.clone(), prim_path.clone());
            idx.push_node(NodeDesc::new(stack, layer_id, node_path, arc, map));
        }
        idx
    }

    /// A recorded `defaultPrim` consultation registers under the layer it named
    /// and retracts cleanly, and a layer recorded twice — one target reached by
    /// both a `references` and a `payload` arc — answers once.
    #[test]
    fn default_prim_register_remove() {
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let mut deps = Dependencies::default();
        let foo = p("/Foo");
        let mut index = make_index(&g, &foo, vec![(ArcType::Root, l0, foo.clone())]);
        index.record_default_prim(l1);
        index.record_default_prim(l1);
        add(&mut deps, &foo, &index, &g, ExprVarDeps::default());

        assert_eq!(deps.prims_using_default_prim(l1), vec![foo.clone()]);
        assert!(deps.prims_using_default_prim(l0).is_empty(), "only the layer consulted");

        deps.remove(&foo);
        assert!(deps.prims_using_default_prim(l1).is_empty());
        assert!(deps.by_default_prim.is_empty(), "the forward map keeps no empty entry");
        assert!(deps.by_prim_default_prim.is_empty(), "nor the reverse one");
    }

    /// The report a `defaultPrim` edit publishes must not fold in the
    /// layer-agnostic self-registrations: a prim cached at `/Source` that never
    /// reads the edited layer is not a dependent of that layer's `/Source`.
    #[test]
    fn ancestor_self_registration() {
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let mut deps = Dependencies::default();
        let source = p("/Source");
        // A prim whose only registration is its own path, on no particular
        // layer.
        let bystander = make_index(&g, &source, vec![(ArcType::Root, l0, source.clone())]);
        add(&mut deps, &source, &bystander, &g, ExprVarDeps::default());
        // A prim whose graph genuinely reads `/Source` on `l1`.
        let user = p("/User");
        let reader = make_index(&g, &user, vec![(ArcType::Reference, l1, source.clone())]);
        add(&mut deps, &user, &reader, &g, ExprVarDeps::default());

        assert_eq!(
            dependents(&deps, &g, l1, &source),
            vec![user.clone()],
            "only the graph reader registers a site here"
        );
        assert!(
            deps.has_path_ancestor(&source),
            "the bystander's self-registration is what the invalidation lookup folds in"
        );
    }

    #[test]
    fn empty_index_self_path() {
        // An index with only a self-Root edge contributes no graph-derived
        // dependencies (the Root-at-own-path is intentionally skipped to keep
        // the map compact). The layer-agnostic `by_prim` entry ensures the
        // prim path is still findable on every layer, so a first opinion
        // authored at `/Foo` invalidates it regardless of which layer carries
        // the change.
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let mut deps = Dependencies::default();
        let foo = p("/Foo");
        let index = make_index(&g, &foo, vec![(ArcType::Root, l0, foo.clone())]);
        add(&mut deps, &foo, &index, &g, ExprVarDeps::default());
        assert!(
            dependents(&deps, &g, l0, &foo).is_empty(),
            "the self-Root edge registers no site"
        );
        assert!(
            deps.has_path_ancestor(&foo),
            "the layer-agnostic entry covers it instead"
        );
        assert_eq!(deps.exact_lookup(&g, l1, &foo), vec![foo.clone()]);
    }

    #[test]
    fn reference_arc_registers_dependency() {
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let mut deps = Dependencies::default();
        let here = p("/World/Inst");
        let there = p("/Model");
        let index = make_index(
            &g,
            &here,
            vec![
                (ArcType::Root, l0, here.clone()),
                (ArcType::Reference, l1, there.clone()),
            ],
        );
        add(&mut deps, &here, &index, &g, ExprVarDeps::default());
        assert_eq!(dependents(&deps, &g, l1, &there), vec![here.clone()]);
    }

    /// `indices_for_layers` scopes a layer-set invalidation to the indices
    /// composing against a stack that holds a changed layer. The root stack's
    /// users include the self-Root edge the site map skips: a local prim
    /// touching only its root layer is found, a sibling reading a different
    /// layer is not, and removal retracts the registrations.
    #[test]
    fn layer_users_scope_invalidation() {
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let mut deps = Dependencies::default();

        let local = p("/Local");
        add(
            &mut deps,
            &local,
            &make_index(&g, &local, vec![(ArcType::Root, l0, local.clone())]),
            &g,
            ExprVarDeps::default(),
        );
        let refp = p("/Ref");
        add(
            &mut deps,
            &refp,
            &make_index(
                &g,
                &refp,
                vec![
                    (ArcType::Root, l0, refp.clone()),
                    (ArcType::Reference, l1, p("/Target")),
                ],
            ),
            &g,
            ExprVarDeps::default(),
        );

        // Both prims' Root edges live on l0; only /Ref reaches l1.
        let mut on_l0 = deps.indices_for_layers(&g, &HashSet::from([l0]));
        on_l0.sort();
        assert_eq!(on_l0, vec![local.clone(), refp.clone()]);
        assert_eq!(deps.indices_for_layers(&g, &HashSet::from([l1])), vec![refp.clone()]);

        // Removal retracts the registrations.
        deps.remove(&refp);
        assert!(deps.indices_for_layers(&g, &HashSet::from([l1])).is_empty());
        assert_eq!(deps.indices_for_layers(&g, &HashSet::from([l0])), vec![local]);
    }

    /// A change below an arc's site reaches the dependent through the ancestor
    /// walk: `/A/B` inheriting `/X/Y` is reported for a change at
    /// `/X/Y/Child`. Which composed path it is affected at is the join's
    /// question, not the table's.
    #[test]
    fn ancestor_walk_pairs() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut deps = Dependencies::default();
        let here = p("/A/B");
        let arc_site = p("/X/Y");
        let index = make_index(
            &g,
            &here,
            vec![
                (ArcType::Root, l0, here.clone()),
                (ArcType::Inherit, l0, arc_site.clone()),
            ],
        );
        add(&mut deps, &here, &index, &g, ExprVarDeps::default());
        assert_eq!(dependents(&deps, &g, l0, &p("/X/Y/Child")), vec![here.clone()]);
        // The site itself reaches the dependent too.
        assert_eq!(dependents(&deps, &g, l0, &arc_site), vec![here]);
    }

    /// A variant selection ends the namespace chain: it is not a child of the
    /// prim it sits under, so a change beneath `/Model{lod=high}` must not
    /// reach a dependent registered on `/Model` (C++ `ForEachDependencyOnSite`,
    /// USD mode). The selection path itself is still visited.
    #[test]
    fn variant_stops_ancestors() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut deps = Dependencies::default();
        let plain = p("/Plain");
        let sel = p("/Sel");
        let model = p("/Model");
        let variant = p("/Model{lod=high}");
        add(
            &mut deps,
            &plain,
            &make_index(&g, &plain, vec![(ArcType::Reference, l0, model.clone())]),
            &g,
            ExprVarDeps::default(),
        );
        add(
            &mut deps,
            &sel,
            &make_index(&g, &sel, vec![(ArcType::Reference, l0, variant.clone())]),
            &g,
            ExprVarDeps::default(),
        );

        let under = p("/Model{lod=high}Child");
        assert_eq!(
            dependents(&deps, &g, l0, &under),
            vec![sel.clone()],
            "the walk stops at the selection, so /Model's dependent is not reached"
        );
        assert_eq!(
            dependents(&deps, &g, l0, &variant),
            vec![sel],
            "a site that is itself a selection reaches only its own dependents"
        );
        assert_eq!(
            dependents(&deps, &g, l0, &p("/Model/Child")),
            vec![plain],
            "an ordinary child still walks up to /Model"
        );
    }

    /// The same boundary through the layer-agnostic channel: a self-registered
    /// `/Model` must not be folded in for a change beneath a variant selection.
    #[test]
    fn variant_stops_by_path() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut deps = Dependencies::default();
        let model = p("/Model");
        add(
            &mut deps,
            &model,
            &make_index(&g, &model, vec![(ArcType::Root, l0, model.clone())]),
            &g,
            ExprVarDeps::default(),
        );
        assert!(deps.has_path_ancestor(&p("/Model/Child")));
        assert!(
            !deps.has_path_ancestor(&p("/Model{lod=high}Child")),
            "the selection ends the chain before /Model's self-registration"
        );
    }

    #[test]
    fn subtree_lookup_finds_descendants() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut deps = Dependencies::default();
        let a = p("/A");
        let b = p("/B");
        let xy = p("/X/Y");
        let xy_child = p("/X/Y/Child");
        add(
            &mut deps,
            &a,
            &make_index(&g, &a, vec![(ArcType::Reference, l0, xy.clone())]),
            &g,
            ExprVarDeps::default(),
        );
        add(
            &mut deps,
            &b,
            &make_index(&g, &b, vec![(ArcType::Reference, l0, xy_child.clone())]),
            &g,
            ExprVarDeps::default(),
        );
        // Subtree at /X/Y catches both sites.
        let mut found = deps.subtree_lookup(&g, l0, &p("/X"));
        found.sort();
        assert_eq!(found, vec![a.clone(), b.clone()]);
    }

    #[test]
    fn remove_drops_all_entries() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut deps = Dependencies::default();
        let here = p("/A");
        let there = p("/X");
        add(
            &mut deps,
            &here,
            &make_index(&g, &here, vec![(ArcType::Reference, l0, there.clone())]),
            &g,
            ExprVarDeps::default(),
        );
        assert!(!dependents(&deps, &g, l0, &there).is_empty());
        deps.remove(&here);
        assert!(dependents(&deps, &g, l0, &there).is_empty());
        assert!(!deps.has_path_ancestor(&here), "the self-registration goes too");
    }

    /// A prim whose index registers no site but reads a `defaultPrim` is
    /// retracted whole when it registers again and when it is removed.
    #[test]
    fn siteless_replace_remove() {
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let mut deps = Dependencies::default();
        let foo = p("/Foo");
        let mut index = make_index(&g, &foo, vec![(ArcType::Root, l0, foo.clone())]);
        index.record_default_prim(l1);
        add(&mut deps, &foo, &index, &g, ExprVarDeps::default());
        assert_eq!(deps.by_prim.get(&foo), Some(&Vec::new()), "an empty site list is filed");
        assert_eq!(deps.prims_using_default_prim(l1), vec![foo.clone()]);

        let plain = make_index(&g, &foo, vec![(ArcType::Root, l0, foo.clone())]);
        add(&mut deps, &foo, &plain, &g, ExprVarDeps::default());
        assert!(
            deps.prims_using_default_prim(l1).is_empty(),
            "the replacement retracts it"
        );
        assert!(deps.has_path_ancestor(&foo));

        deps.remove(&foo);
        assert!(!deps.has_path_ancestor(&foo), "the self-registration goes");
        assert!(deps.by_prim.is_empty() && deps.root_users.is_empty());
        assert!(deps.by_default_prim.is_empty() && deps.by_prim_default_prim.is_empty());
    }

    #[test]
    fn remove_all_keeps_others() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut deps = Dependencies::default();
        let shared = p("/X");
        let inside = [p("/A/B"), p("/A/C")];
        let outside = p("/AB");
        for prim in inside.iter().chain([&outside]) {
            add(
                &mut deps,
                prim,
                &make_index(&g, prim, vec![(ArcType::Reference, l0, shared.clone())]),
                &g,
                ExprVarDeps::default(),
            );
        }
        deps.remove_all(&inside);
        assert_eq!(dependents(&deps, &g, l0, &shared), vec![outside.clone()]);
        assert!(!deps.has_path_ancestor(&inside[0]), "the self-registration goes too");
        deps.remove_all(&[outside]);
        assert!(dependents(&deps, &g, l0, &shared).is_empty());
    }

    /// Every entry of `deps`, one line each in sorted order, a site's
    /// dependents in their filed order and each keyed map's entry counts
    /// included, so two tables compare equal exactly when they hold the same.
    fn entries(deps: &Dependencies) -> Vec<String> {
        fn sets<K: Debug, V: IntoIterator<Item: Debug>>(
            out: &mut Vec<String>,
            name: &str,
            map: impl IntoIterator<Item = (K, V)>,
        ) {
            for (key, set) in map {
                out.push(format!("{name} {key:?}"));
                out.extend(set.into_iter().map(|item| format!("{name} {key:?} {item:?}")));
            }
        }
        let mut out = Vec::new();
        for (stack, table) in &deps.per_stack {
            out.extend(
                table
                    .iter()
                    .map(|(site, dependents)| format!("site {stack:?} {site:?} {dependents:?}")),
            );
        }
        out.extend(
            deps.by_prim
                .iter()
                .map(|(prim, sites)| format!("by_prim {prim:?} {sites:?}")),
        );
        out.extend(deps.root_users.iter().map(|prim| format!("root_users {prim:?}")));
        sets(&mut out, "by_muted_canonical", &deps.by_muted_canonical);
        sets(&mut out, "by_prim_muted", &deps.by_prim_muted);
        sets(&mut out, "by_default_prim", &deps.by_default_prim);
        sets(&mut out, "by_prim_default_prim", &deps.by_prim_default_prim);
        sets(&mut out, "by_stack", &deps.by_stack);
        sets(&mut out, "by_prim_stacks", &deps.by_prim_stacks);
        for (stack, prims) in &deps.by_stack_vars {
            out.push(format!("by_stack_vars {stack:?}"));
            sets(&mut out, &format!("by_stack_vars {stack:?}"), prims);
        }
        out.sort();
        out
    }

    /// A batch files exactly what registering its prims one by one files:
    /// prims registered again among new ones, sharing a site of a non-root
    /// stack, a muted target, a `defaultPrim` layer and variable names.
    #[test]
    fn batch_matches_serial() {
        let g = graph(3);
        let ids = g.all_ids();
        let stack = |layer| match g.external_stack_id(layer, LayerStackId::ROOT) {
            ExternalStack::Ready(id) => id,
            ExternalStack::Demand => panic!("no minted stack for test layer {layer:?}"),
        };
        let (s1, s2) = (stack(ids[1]), stack(ids[2]));
        let registration = |sites: &[(LayerStackId, &str)], muted: &[&str], defaults: &[LayerId], var: &str| {
            let stacks: HashSet<_> = sites
                .iter()
                .map(|(stack, _)| *stack)
                .chain([LayerStackId::ROOT])
                .collect();
            Registration {
                sites: sites.iter().map(|(stack, site)| (*stack, p(site))).collect(),
                root_user: true,
                stacks,
                vars: vec![(LayerStackId::ROOT, HashSet::from([var.to_string()]))],
                muted: muted.iter().map(|canonical| canonical.to_string()).collect(),
                defaults: defaults.iter().copied().collect(),
            }
        };
        let first = || {
            vec![
                (
                    p("/A"),
                    registration(&[(s1, "/X"), (s2, "/Y")], &["m.usda"], &[ids[1]], "a"),
                ),
                (p("/B"), registration(&[(s1, "/X"), (s1, "/X/Z")], &[], &[ids[2]], "b")),
                (p("/C"), registration(&[(s1, "/X")], &["m.usda"], &[], "c")),
            ]
        };
        let second = || {
            vec![
                (p("/B"), registration(&[(s2, "/Y")], &["m.usda"], &[ids[1]], "a")),
                (p("/D"), registration(&[(s1, "/X"), (s2, "/Y/W")], &[], &[ids[2]], "d")),
                (p("/A"), registration(&[(s1, "/X/Z")], &[], &[], "b")),
            ]
        };
        let mut serial = Dependencies::default();
        let mut batched = Dependencies::default();
        for (one_by_one, batch) in [(first(), first()), (second(), second())] {
            for (prim, registration) in one_by_one {
                serial.add(&prim, registration);
            }
            batched.file_batch(batch);
            assert_eq!(entries(&batched), entries(&serial));
        }
        assert_eq!(
            batched.per_stack[&s1].get(&p("/X")),
            Some(&vec![p("/C"), p("/D")]),
            "a site's dependents keep their filed order"
        );
    }
}
