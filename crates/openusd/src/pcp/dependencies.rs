//! Reverse dependency index from layer sites to composed prim indices.
//!
//! For each composed [`PrimIndex`], records the `(layer stack, site_path)`
//! pairs its direct dependencies read: the sites of the arcs introduced at the
//! prim and beneath them. A site the prim reads only through its namespace
//! ancestors is reached through the ancestor's registration, translated
//! through the ancestor's graph, as C++ `PcpCache::FindSiteDependencies`
//! reaches it when it walks the site's ancestors. When an authoring change reports "layer L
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
use std::hash::{BuildHasher, Hash};
use std::{iter, mem, slice};

use rustc_hash::{FxHashMap, FxHashSet};

use crate::sdf::{self, Path};
use crate::tf::{self, par::*};

use super::prim_graph::InstanceSites;
use super::prim_index::{PrimIndex, registers_site};
use super::prim_indexer::ExprVarDeps;
use super::{GraphState, LayerId, LayerStackId};

/// Per layer stack, the prim indices registered at each site of it.
type Tables = HashMap<LayerStackId, sdf::PathTable<Vec<Path>>>;

/// A variant set (`/A{lod=}`) of a layer stack.
type FallbackSet = (LayerStackId, Path);

/// One site a prim index registers: a path in a layer stack, and whether a
/// direct dependency of the index reads it. A direct site is filed in
/// [`Dependencies::direct`], any other in [`Dependencies::ancestral`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Site {
    stack: LayerStackId,
    path: Path,
    direct: bool,
}

#[derive(Debug, Default)]
pub(super) struct Dependencies {
    /// `direct[stack][site_path]` = the prim index paths with a direct
    /// dependency that reads this site through a node composing against
    /// `stack`: the registrations C++ stores (`Pcp_Dependencies::Add`). A
    /// change to a layer reaches the sites of every stack holding it
    /// ([`stacks_using`](super::layer_graph::GraphState::stacks_using)). A
    /// prim reading the changed site through its namespace ancestors is
    /// reached through an ancestor's registration at or above the site. A
    /// composed-change notice projects an edit through these sites
    /// ([`sites_on`](Self::sites_on)).
    ///
    /// The inner map is an [`sdf::PathTable`] so
    /// [`subtree_lookup`](Self::subtree_lookup) walks the `prefix` subtree.
    direct: Tables,
    /// `ancestral[stack][site_path]` = prim index paths that read this site
    /// only through their namespace ancestors, registered for a prim no cached
    /// ancestor's registration reaches: one built below an uncached parent
    /// ([`Registration::add_ancestry`]), or one whose nearest cached ancestor
    /// was dropped on its own ([`promote`](Self::promote)). Usually empty: a
    /// traversal caches each prim after its parent.
    ancestral: Tables,
    /// Reverse map for cheap removal: `prim_index_path` → the [`Site`]s it
    /// registered. Avoids re-walking the index when invalidating.
    ///
    /// Its keys are also the layer-agnostic registrations of the prims, each
    /// observing exactly its own path: every registered prim has an entry,
    /// so an empty or cache-miss index stays findable when a spec is first
    /// authored at its path on a layer its graph does not yet touch; one
    /// entry per prim covers that prim on every layer.
    by_prim: sdf::PathMap<Vec<Site>>,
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
    /// layer's default because the arc named no prim, whether or not the layer
    /// named one. The field is layer metadata, so the map is keyed by layer,
    /// and [`prims_using_default_prim`](Self::prims_using_default_prim) evicts
    /// exactly those indices when the field is edited.
    by_default_prim: HashMap<LayerId, sdf::PathSet>,
    /// The layers `prim_index_path` registered under in `by_default_prim`, for
    /// O(1) retraction on removal.
    by_prim_default_prim: sdf::PathMap<HashSet<LayerId>>,
    /// Reverse `(layer stack, variant set) → prim-index-paths` map over the
    /// sets a prim's variant fallback chose from
    /// ([`PrimIndex::fallback_reads`]): the prims a change to a set's
    /// variants compares against ([`prims_with_fallback`](Self::prims_with_fallback)).
    by_fallback: FxHashMap<FallbackSet, sdf::PathSet>,
    /// The sets `prim_index_path` registered under in `by_fallback`, for O(1)
    /// retraction on removal.
    by_prim_fallback: sdf::PathMap<Vec<FallbackSet>>,
    /// The instance sites the prims read.
    instances: InstanceReads,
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
        for site in &registration.sites {
            file_site(self.table_mut(site.direct), site, prim_index_path);
        }
        let entry = [(prim_index_path.clone(), registration)];
        file_stacks(&mut self.by_stack, &entry);
        file_keyed(
            &entry,
            &mut self.root_users,
            &mut self.by_muted_canonical,
            &mut self.by_default_prim,
            &mut self.by_fallback,
        );
        self.instances.file_all(&entry);
        file_owned(
            entry,
            &mut self.by_prim,
            &mut self.by_prim_stacks,
            &mut self.by_prim_muted,
            &mut self.by_prim_default_prim,
            &mut self.by_prim_fallback,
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
            direct,
            ancestral,
            by_prim,
            root_users,
            by_muted_canonical,
            by_prim_muted,
            by_default_prim,
            by_prim_default_prim,
            by_fallback,
            by_prim_fallback,
            instances,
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
                    let mut sites: HashMap<LayerStackId, Vec<(Site, Path)>> = HashMap::new();
                    for (prim, registration) in chunk {
                        for site in &registration.sites {
                            sites.entry(site.stack).or_default().push((site.clone(), prim.clone()));
                        }
                    }
                    sites
                })
                .collect();
            let mut sites: HashMap<LayerStackId, Vec<Vec<(Site, Path)>>> = HashMap::new();
            for (stack, pairs) in grouped.into_iter().flatten() {
                sites.entry(stack).or_default().push(pairs);
            }
            sites
        };
        let stacks = || file_stacks(by_stack, &batch);
        let keyed = || {
            file_keyed(&batch, root_users, by_muted_canonical, by_default_prim, by_fallback);
            instances.file_all(&batch);
        };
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
                .map(|(stack, sites)| {
                    let taken = [
                        direct.remove(&stack).unwrap_or_default(),
                        ancestral.remove(&stack).unwrap_or_default(),
                    ];
                    (stack, taken, sites)
                })
                .collect();
            let filed: Vec<_> = filing
                .maybe_into_par_iter()
                .map(|(stack, mut tables, sites)| {
                    for (site, prim) in sites.into_iter().flatten() {
                        let table = &mut tables[usize::from(!site.direct)];
                        table.get_or_insert_default(&site.path).push(prim);
                    }
                    (stack, tables)
                })
                .collect();
            for (stack, [narrow, broad]) in filed {
                if !narrow.is_empty() {
                    direct.insert(stack, narrow);
                }
                if !broad.is_empty() {
                    ancestral.insert(stack, broad);
                }
            }
        };
        let owned = || {
            file_owned(
                batch,
                by_prim,
                by_prim_stacks,
                by_prim_muted,
                by_prim_default_prim,
                by_prim_fallback,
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
        for site in &sites {
            retain_in(self.table_mut(site.direct), site.stack, &site.path, |p| {
                p != prim_index_path
            });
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
        let mut kept: FxHashSet<Site> = FxHashSet::default();
        for prim in prims {
            for site in self.retract(prim).into_iter().flatten() {
                let keep = |p: &Path| !removed.contains(p);
                if !kept.contains(&site) && retain_in(self.table_mut(site.direct), site.stack, &site.path, keep) {
                    kept.insert(site);
                }
            }
        }
    }

    /// Retracts every registration of `prim_index_path` except its entries in
    /// the per-site dependent lists, and returns the sites whose lists name
    /// it, or `None` for a prim with no registration.
    fn retract(&mut self, prim_index_path: &Path) -> Option<Vec<Site>> {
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
        retract(&mut self.by_fallback, &mut self.by_prim_fallback, prim_index_path);
        self.instances.retract(prim_index_path);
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

    /// The [`direct`](Self::direct) table for a direct site, else the
    /// [`ancestral`](Self::ancestral) one.
    fn table_mut(&mut self, direct: bool) -> &mut Tables {
        match direct {
            true => &mut self.direct,
            false => &mut self.ancestral,
        }
    }

    /// Whether no prim reads a site other than its own: neither the
    /// [`direct`](Self::direct) nor the [`ancestral`](Self::ancestral) tables
    /// register one.
    pub(super) fn reads_no_site(&self) -> bool {
        (self.tables().iter()).all(|(tables, _)| tables.values().all(|table| table.is_empty()))
    }

    /// The [`direct`](Self::direct) and the [`ancestral`](Self::ancestral)
    /// tables, each with whether its registrations are direct.
    fn tables(&self) -> [(&Tables, bool); 2] {
        [(&self.direct, true), (&self.ancestral, false)]
    }

    /// The direct and the ancestral table of each stack holding `layer_id`.
    fn tables_on<'a>(
        &'a self,
        graph: &'a GraphState,
        layer_id: LayerId,
    ) -> impl Iterator<Item = &'a sdf::PathTable<Vec<Path>>> {
        self.tables()
            .into_iter()
            .flat_map(move |(tables, _)| stack_tables(tables, graph, layer_id).map(|(_, map)| map))
    }

    /// Registers the sites `prim` reads only through its namespace ancestors
    /// in [`ancestral`](Self::ancestral), for a cached prim the registrations
    /// of its cached ancestors stop reaching: a nearest cached descendant of
    /// an index dropped on its own. Files all the instance sites of the prim
    /// too. `index` is the prim's.
    pub(super) fn promote(&mut self, prim: &Path, index: &PrimIndex) {
        self.instances.promote(prim, || index.instance_sites_beyond(None));
        let Some(filed) = self.by_prim.get_mut(prim) else {
            return;
        };
        if filed.iter().any(|site| !site.direct) {
            return;
        }
        let sites = ancestral_sites(prim, index);
        for site in &sites {
            debug_assert!(!site.direct, "a promotion files ancestral sites");
            file_site(&mut self.ancestral, site, prim);
        }
        filed.extend(sites);
    }

    /// Whether any prim holds a registration only an uncached parent calls for:
    /// an [`ancestral`](Self::ancestral) one, or that of an
    /// [orphan](InstanceReads::orphans). A traversal that caches each prim
    /// after its parent files none.
    pub(super) fn has_promoted(&self) -> bool {
        !self.ancestral.is_empty() || !self.instances.orphans.is_empty()
    }

    /// The instance sites the prims read.
    pub(super) fn instances(&self) -> &InstanceReads {
        &self.instances
    }

    /// Takes back the instance sites `prim` filed that its `parent`, cached
    /// again, has too: the reverse of [`promote`](Self::promote) for them.
    /// `index` is the prim's.
    pub(super) fn demote_instances(&mut self, prim: &Path, index: &PrimIndex, parent: &PrimIndex) {
        self.instances
            .demote(prim, || index.instance_sites_beyond(Some(parent)));
    }

    /// Takes back the [`ancestral`](Self::ancestral) sites each of `prims`
    /// filed, once its cached parent's registration reaches them again: the
    /// reverse of [`promote`](Self::promote) and of
    /// [`Registration::add_ancestry`]. Each site's dependents are filtered
    /// once, however many of `prims` share it.
    pub(super) fn demote_all(&mut self, prims: &[Path]) {
        let mut demoted = sdf::PathSet::default();
        let mut sites: FxHashSet<(LayerStackId, Path)> = FxHashSet::default();
        for prim in prims {
            let Some(filed) = self.by_prim.get_mut(prim) else {
                continue;
            };
            if filed.iter().all(|site| site.direct) {
                continue;
            }
            let (direct, ancestral): (Vec<Site>, Vec<Site>) =
                mem::take(filed).into_iter().partition(|site| site.direct);
            *filed = direct;
            demoted.insert(prim.clone());
            sites.extend(ancestral.into_iter().map(|site| (site.stack, site.path)));
        }
        for (stack, path) in sites {
            retain_in(&mut self.ancestral, stack, &path, |p| !demoted.contains(p));
        }
    }

    /// Visits the registered `(site, dependent)` pairs a change at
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
    ///
    /// A dependent reading the site through its namespace ancestors is paired
    /// through the ancestor whose direct dependency introduced the arc, at a
    /// site at or above `site_path`; translating `site_path` through that
    /// ancestor's graph names the dependent.
    pub(super) fn ancestor_sites(
        &self,
        graph: &GraphState,
        layer_id: LayerId,
        site_path: &Path,
        mut visit: impl FnMut(&Path, &Path),
    ) {
        // Built once, for the first stack with a table.
        let mut ancestors: Option<Vec<Path>> = None;
        for map in self.tables_on(graph, layer_id) {
            let ancestors = ancestors.get_or_insert_with(|| ancestors_to_variant_boundary(site_path).collect());
            for (site, deps) in registered_at(map, ancestors) {
                for dep in deps {
                    visit(site, dep);
                }
            }
        }
    }

    /// The registrations a change at `(layer_id, site_path)` selects (C++
    /// `ForEachDependencyOnSite` over what `Pcp_Dependencies::Add` stores):
    /// each site above `site_path`, to the variant boundary, and for a prim,
    /// prim variant or pseudo-root site, the site itself and each beneath it,
    /// through every stack holding the layer. A property's site starts at its
    /// prim, the first site above it, and reaches no prim beneath (C++
    /// `FindSiteDependencies`, cache.cpp:719). The
    /// [`ancestral`](Self::ancestral) registrations count too, for the prims
    /// no ancestor's direct registration reaches.
    ///
    /// Each is visited as `(stack, site, dependents, changed, direct)`,
    /// `changed` the path a dependent translates: the registered site at or
    /// below `site_path`, which names it in the dependent's namespace, and
    /// `site_path` itself above it. `direct` tells a direct registration from
    /// an ancestral one.
    pub(super) fn sites_on(
        &self,
        graph: &GraphState,
        layer_id: LayerId,
        site_path: &Path,
        mut visit: impl FnMut(LayerStackId, &Path, &[Path], &Path, bool),
    ) {
        let below = !site_path.has_property_part();
        // Built once, for the first stack with a table.
        let mut ancestors: Option<Vec<Path>> = None;
        for (tables, direct) in self.tables() {
            for (stack, map) in stack_tables(tables, graph, layer_id) {
                let ancestors =
                    ancestors.get_or_insert_with(|| ancestors_to_variant_boundary(site_path).skip(1).collect());
                if below {
                    for (site, deps) in map.subtree(site_path) {
                        visit(stack, site, deps, site, direct);
                    }
                }
                for (site, deps) in registered_at(map, ancestors) {
                    visit(stack, site, deps, site_path, direct);
                }
            }
        }
    }

    /// The registrations of `stack`, direct and
    /// [`ancestral`](Self::ancestral), as `(site, dependents, direct)`: every
    /// site at or below `/` of the stack (C++ `ForEachDependencyOnSite` on the
    /// pseudo-root with `recurseBelowSite`).
    pub(super) fn stack_sites(&self, stack: LayerStackId) -> impl Iterator<Item = (&Path, &Vec<Path>, bool)> {
        self.tables()
            .into_iter()
            .filter_map(move |(tables, direct)| tables.get(&stack).map(|map| (map, direct)))
            .flat_map(|(map, direct)| map.iter().map(move |(site, deps)| (site, deps, direct)))
    }

    /// Find prim indices registered at exactly `(layer_id, site_path)`, with
    /// no ancestor or subtree walk, and the prim cached at `site_path` itself
    /// (its layer-agnostic self-registration). The spec-tier rescan uses this to reach the nodes sitting at
    /// that precise site whose `has_specs` flag an inert spec add or remove
    /// can flip; a prim reading the site through its namespace ancestors is
    /// reached through [`ancestor_sites`](Self::ancestor_sites).
    pub(super) fn exact_lookup(&self, graph: &GraphState, layer_id: LayerId, site_path: &Path) -> Vec<Path> {
        let registered = self
            .tables_on(graph, layer_id)
            .filter_map(|map| map.get(site_path))
            .map(Vec::as_slice);
        Self::dedup_paths(registered.chain(iter::once(self.path_dependents(site_path))).flatten())
    }

    /// Find prim indices registered at a site at or below `prefix` in
    /// `layer_id`.
    ///
    /// Used to fan out an invalidation downward to the cross-namespace
    /// dependents a
    /// [`drop_index_subtrees`](super::IndexCache::drop_index_subtrees) of
    /// `prefix` misses: a prim like `/World/Inst` whose own path lies outside
    /// `prefix` but whose graph references `/Foo/Model` under it. Walks the
    /// `prefix` subtree of the dependency [`sdf::PathTable`] of each stack
    /// holding the layer. A prim reading a site under `prefix` through its
    /// namespace ancestors is a descendant of a prim reached here, or of one
    /// the caller's [`ancestor_sites`](Self::ancestor_sites) translation
    /// names, and drops with that prim's subtree.
    ///
    /// The layer-agnostic self-registrations ([`by_prim`](Self::by_prim))
    /// are not folded in here: a prim whose only registration is its own
    /// path under `prefix` is a namespace descendant of `prefix`, so the
    /// caller's literal-path subtree drop already reaches it.
    pub(super) fn subtree_lookup(&self, graph: &GraphState, layer_id: LayerId, prefix: &Path) -> Vec<Path> {
        Self::dedup_paths(
            self.tables_on(graph, layer_id)
                .flat_map(|map| map.subtree(prefix).flat_map(|(_, deps)| deps.as_slice())),
        )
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

    /// Prim indices whose variant fallback chose from variant set `set`
    /// (`/A{lod=}`) of `stack` ([`PrimIndex::fallback_reads`]): the
    /// candidates a change to the set's variants compares against.
    pub(super) fn prims_with_fallback(&self, stack: LayerStackId, set: &Path) -> Option<&sdf::PathSet> {
        self.by_fallback.get(&(stack, set.clone()))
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
    /// [`exact_lookup`](Self::exact_lookup) folds this in, so a first opinion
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

/// The prims that filed each site of a layer stack.
type SiteReaders = HashMap<LayerStackId, sdf::PathTable<sdf::PathSet>>;

/// The reverse index from the instance sites a prim read ([`InstanceSites`]) to
/// the prim. It is kept apart from the sites [`Dependencies`] registers: an
/// edit at one names no change of the prim's own, and only an edit that can
/// change what the instance composes recomposes the prim.
///
/// A prim files the sites its cached parent does not have, since an edit that
/// recomposes the parent takes its subtree along. Where the parent is not
/// cached, or was dropped alone, the prim files every one of its sites until
/// the parent is cached again.
#[derive(Debug, Default)]
pub(super) struct InstanceReads {
    /// The prims that silenced a node at each site.
    silenced: SiteReaders,
    /// The prims that read a child of a prim whose shared content each site
    /// can decide.
    shared: SiteReaders,
    /// The sites each prim filed, to take them back on removal.
    by_prim: sdf::PathMap<InstanceSites>,
    /// The prims that filed every site they have because their parent was not
    /// cached. Caching the parent takes back those it has too
    /// ([`demote`](Self::demote)).
    orphans: sdf::PathSet,
}

impl InstanceReads {
    /// Whether no prim read an instance site.
    pub(super) fn is_empty(&self) -> bool {
        self.by_prim.is_empty()
    }

    /// The prims that filed a silenced node of `stack` at or beneath `site`,
    /// which an edit of what `site` composes can reach. Repeats a prim that
    /// filed several.
    pub(super) fn beneath(&self, stack: LayerStackId, site: &Path) -> impl Iterator<Item = &Path> {
        self.silenced
            .get(&stack)
            .into_iter()
            .flat_map(move |table| table.subtree(site))
            .flat_map(|(_, prims)| prims)
    }

    /// The prims that filed `site` of `stack` as one whose spec can decide what
    /// an instance shares, if any did.
    pub(super) fn sharing(&self, stack: LayerStackId, site: &Path) -> Option<&sdf::PathSet> {
        self.shared.get(&stack)?.get(site)
    }

    /// Files every one of `sites`, those of the cached `prim`, whose parent was
    /// dropped on its own.
    fn promote(&mut self, prim: &Path, sites: impl FnOnce() -> InstanceSites) {
        if !self.orphans.contains(prim) {
            self.retract(prim);
            self.file(prim, sites(), true);
        }
    }

    /// Files only `own` for `prim`, the sites its parent does not have, once
    /// the parent is cached again. Does nothing unless the prim is filed as an
    /// [orphan](Self::orphans).
    fn demote(&mut self, prim: &Path, own: impl FnOnce() -> InstanceSites) {
        if self.orphans.contains(prim) {
            self.retract(prim);
            self.file(prim, own(), false);
        }
    }

    /// Files the instance sites of each prim of `entries`.
    fn file_all(&mut self, entries: &[(Path, Registration)]) {
        for (prim, registration) in entries {
            self.file(prim, registration.instances.clone(), registration.orphan);
        }
    }

    /// Files `prim` at each of `sites`, `orphan` when its parent is not cached.
    fn file(&mut self, prim: &Path, sites: InstanceSites, orphan: bool) {
        if sites.is_empty() {
            return;
        }
        for (readers, sites) in [(&mut self.silenced, &sites.silenced), (&mut self.shared, &sites.shared)] {
            for (stack, site) in sites {
                let table = readers.entry(*stack).or_default();
                table.get_or_insert_default(site).insert(prim.clone());
            }
        }
        self.by_prim.insert(prim.clone(), sites);
        if orphan {
            self.orphans.insert(prim.clone());
        }
    }

    /// Takes back the sites `prim` filed.
    fn retract(&mut self, prim: &Path) {
        let Some(sites) = self.by_prim.remove(prim) else {
            return;
        };
        self.orphans.remove(prim);
        for (readers, sites) in [(&mut self.silenced, &sites.silenced), (&mut self.shared, &sites.shared)] {
            for (stack, site) in sites {
                let Some(table) = readers.get_mut(stack) else {
                    continue;
                };
                if let Some(prims) = table.get_mut(site) {
                    prims.remove(prim);
                    if prims.is_empty() {
                        table.remove(site);
                    }
                }
                if table.is_empty() {
                    readers.remove(stack);
                }
            }
        }
    }
}

/// What one composed prim index registers in [`Dependencies`]. A build derives
/// it from the index and its own inputs ([`of`](Self::of)), wherever it runs.
/// The store then completes it with what depends on the cached parent
/// ([`add_ancestry`](Self::add_ancestry),
/// [`add_instances`](Self::add_instances)), and [`Dependencies::add`] files it.
#[derive(Debug, Default)]
pub(super) struct Registration {
    /// The sites the index's direct dependencies read
    /// ([`PrimIndex::direct_subtrees`], or a direct erased culled node), each
    /// once, in graph order, followed by those it reads only through its
    /// namespace ancestors where [`add_ancestry`](Self::add_ancestry) added
    /// them.
    sites: Vec<Site>,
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
    /// The variant sets a variant fallback chose from, each once.
    fallbacks: Vec<FallbackSet>,
    /// Whether the index read an instance site.
    reads_instances: bool,
    /// The instance sites to file, which
    /// [`add_instances`](Self::add_instances) reads off the index.
    instances: InstanceSites,
    /// Whether the prim's parent is not cached.
    orphan: bool,
}

impl Registration {
    /// Collects every `(layer stack, node.path)` site a direct dependency of
    /// `index` reads as a dependency of `prim_index_path`, together with the
    /// per-stack expression-variable names its build read (`expr_var_deps`,
    /// from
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
        let mut seen: FxHashSet<(LayerStackId, &Path)> = FxHashSet::default();
        let mut sites: Vec<Site> = Vec::new();
        let mut root_user = false;
        let mut stacks: HashSet<LayerStackId> = HashSet::new();
        for read in site_reads(prim_index_path, index) {
            debug_assert!(
                read.layer
                    .is_none_or(|layer| !layer.is_valid() || graph.stack_contains(read.stack, layer)),
                "a node's representative layer is a member of its stack, so the stack lookups reach it",
            );
            if read.stack == LayerStackId::ROOT {
                root_user = true;
            } else {
                stacks.insert(read.stack);
            }
            if read.direct && seen.insert((read.stack, read.path)) {
                sites.push(Site {
                    stack: read.stack,
                    path: read.path.clone(),
                    direct: true,
                });
            }
        }
        // Fold the variable-reading stacks into the same retraction set, the
        // root stack included, since its per-prim names are what a targeted
        // variable lookup reads even though `by_stack` leaves it implicit.
        let vars: Vec<_> = expr_var_deps.into_iter().collect();
        stacks.extend(vars.iter().map(|(stack, _)| *stack));
        // A stack a variant fallback chose from is one the index composes
        // against, though the node that read it may be gone. The reads are
        // deduplicated, and a build finds a set's variants alike wherever it
        // looks them up, so each set is named once. The root stack stays
        // implicit, so a prim that reads only root sets files no stack entry.
        let fallbacks: Vec<FallbackSet> = index
            .fallback_reads()
            .iter()
            .map(|read| (read.stack, read.set.clone()))
            .collect();
        stacks.extend(
            fallbacks
                .iter()
                .map(|(stack, _)| *stack)
                .filter(|&stack| stack != LayerStackId::ROOT),
        );
        // Nor may the graph still hold the node of an instance site, so its
        // stack is recorded here.
        let mut reads_instances = false;
        for stack in index.instance_stacks() {
            reads_instances = true;
            if stack == LayerStackId::ROOT {
                root_user = true;
            } else {
                stacks.insert(stack);
            }
        }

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
            fallbacks,
            reads_instances,
            instances: InstanceSites::default(),
            orphan: false,
        }
    }

    /// Whether the index read an instance site for
    /// [`add_instances`](Self::add_instances) to file.
    pub(super) fn reads_instances(&self) -> bool {
        self.reads_instances
    }

    /// Adds the instance sites `index` files: those its cached `parent` does
    /// not have, or all of them where it has no parent to be dropped with.
    /// `orphan` says that the parent is one the store may yet cache.
    pub(super) fn add_instances(&mut self, index: &PrimIndex, parent: Option<&PrimIndex>, orphan: bool) {
        self.instances = index.instance_sites_beyond(parent);
        self.orphan = orphan;
    }

    /// Adds the sites `index` reads only through the namespace ancestors of
    /// `prim_index_path`, for a prim whose parent holds no registration that
    /// would reach them ([`Dependencies::ancestral`]).
    pub(super) fn add_ancestry(&mut self, prim_index_path: &Path, index: &PrimIndex) {
        self.sites.extend(ancestral_sites(prim_index_path, index));
    }
}

/// One site a prim index's composition reads: a node it tracks a dependency
/// on, or a culled node its graph erased.
struct SiteRead<'a> {
    /// The layer stack the node composes against.
    stack: LayerStackId,
    /// The node's path in that stack.
    path: &'a Path,
    /// The node's representative layer, `None` for an erased node.
    layer: Option<LayerId>,
    /// Whether the read registers a site ([`registers_site`]); the
    /// self-Root edge does not.
    registers: bool,
    /// Whether a direct dependency of the index makes the read.
    direct: bool,
}

/// Every site `index` reads as the index of `prim_index_path`, in graph
/// order, then its erased culled nodes. The culled nodes the graph keeps and
/// inert relocation-source nodes count: authoring a spec at such a site must
/// invalidate the prim so the node contributes or re-relocates on
/// recomposition. A culled node the graph erased still read its site: a spec
/// authored there can bring it back (C++ `PcpCulledDependency`).
fn site_reads<'a>(prim_index_path: &'a Path, index: &'a PrimIndex) -> impl Iterator<Item = SiteRead<'a>> {
    let under = index.direct_subtrees();
    let live = index.dependency_nodes().map(move |node| {
        let registers = registers_site(node, prim_index_path);
        SiteRead {
            stack: node.layer_stack_id(),
            path: node.path(),
            layer: Some(node.layer_id()),
            registers,
            direct: registers && under[node.id().idx()],
        }
    });
    let erased = index.culled_dependencies().iter().map(|culled| SiteRead {
        stack: culled.layer_stack,
        path: &culled.site,
        layer: None,
        registers: true,
        direct: culled.direct,
    });
    live.chain(erased)
}

/// The sites `index` reads only through the namespace ancestors of
/// `prim_index_path`, each once: no direct dependency of it reads them.
fn ancestral_sites(prim_index_path: &Path, index: &PrimIndex) -> Vec<Site> {
    let reads: Vec<SiteRead<'_>> = site_reads(prim_index_path, index)
        .filter(|read| read.registers)
        .collect();
    let direct: FxHashSet<(LayerStackId, &Path)> = reads
        .iter()
        .filter(|read| read.direct)
        .map(|read| (read.stack, read.path))
        .collect();
    let mut seen: FxHashSet<(LayerStackId, &Path)> = FxHashSet::default();
    reads
        .iter()
        .filter(|read| !direct.contains(&(read.stack, read.path)) && seen.insert((read.stack, read.path)))
        .map(|read| Site {
            stack: read.stack,
            path: read.path.clone(),
            direct: false,
        })
        .collect()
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
/// sets keyed by a muted target, a `defaultPrim` layer or a variant set a
/// variant fallback chose from.
fn file_keyed(
    entries: &[(Path, Registration)],
    root_users: &mut sdf::PathSet,
    by_muted_canonical: &mut HashMap<String, sdf::PathSet>,
    by_default_prim: &mut HashMap<LayerId, sdf::PathSet>,
    by_fallback: &mut FxHashMap<FallbackSet, sdf::PathSet>,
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
        for set in &registration.fallbacks {
            by_fallback.entry(set.clone()).or_default().insert(prim.clone());
        }
    }
}

/// Files the per-prim entries each registration of `entries` moves into:
/// the sites and sets [`Dependencies::retract`] reads back, and the
/// expression-variable names per stack.
fn file_owned(
    entries: impl IntoIterator<Item = (Path, Registration)>,
    by_prim: &mut sdf::PathMap<Vec<Site>>,
    by_prim_stacks: &mut sdf::PathMap<HashSet<LayerStackId>>,
    by_prim_muted: &mut sdf::PathMap<HashSet<String>>,
    by_prim_default_prim: &mut sdf::PathMap<HashSet<LayerId>>,
    by_prim_fallback: &mut sdf::PathMap<Vec<FallbackSet>>,
    by_stack_vars: &mut HashMap<LayerStackId, sdf::PathMap<HashSet<String>>>,
) {
    for (prim, registration) in entries {
        let Registration {
            sites,
            stacks,
            vars,
            muted,
            defaults,
            fallbacks,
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
        // Nor does it choose a variant by fallback.
        if !fallbacks.is_empty() {
            by_prim_fallback.insert(prim.clone(), fallbacks);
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

/// The tables of `tables` for the stacks holding `layer_id`.
fn stack_tables<'a>(
    tables: &'a Tables,
    graph: &'a GraphState,
    layer_id: LayerId,
) -> impl Iterator<Item = (LayerStackId, &'a sdf::PathTable<Vec<Path>>)> {
    // An empty table, the usual ancestral one, skips the walk over the stacks.
    (!tables.is_empty())
        .then(|| graph.stacks_using(layer_id))
        .into_iter()
        .flatten()
        .filter_map(|stack| Some((stack, tables.get(&stack)?)))
}

/// The registrations of `map` at each of `paths` that has one.
fn registered_at<'a>(
    map: &'a sdf::PathTable<Vec<Path>>,
    paths: &'a [Path],
) -> impl Iterator<Item = (&'a Path, &'a Vec<Path>)> {
    paths.iter().filter_map(|path| map.get_key_value(path))
}

/// Files `prim` as a dependent of `site` in `tables`.
fn file_site(tables: &mut Tables, site: &Site, prim: &Path) {
    tables
        .entry(site.stack)
        .or_default()
        .get_or_insert_default(&site.path)
        .push(prim.clone());
}

/// Keeps the dependents of `(stack, site)` in `tables` that `keep` accepts,
/// dropping the site, and then the stack's table, once empty. Returns whether
/// the site keeps a dependent.
fn retain_in(tables: &mut Tables, stack: LayerStackId, site: &Path, keep: impl FnMut(&Path) -> bool) -> bool {
    let Some(map) = tables.get_mut(&stack) else {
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
        tables.remove(&stack);
    }
    false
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
fn keyed_prims<K: Eq + Hash, S: BuildHasher>(map: &HashMap<K, sdf::PathSet, S>, key: &K) -> Vec<Path> {
    map.get(key).into_iter().flatten().cloned().collect()
}

/// Drops `prim`'s registrations from a `key → prims` map and its `prim → keys`
/// reverse, leaving no empty entry behind in either.
fn retract<K: Eq + Hash, S: BuildHasher, C: IntoIterator<Item = K>>(
    forward: &mut HashMap<K, sdf::PathSet, S>,
    reverse: &mut sdf::PathMap<C>,
    prim: &Path,
) {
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
pub(super) mod tests {
    use std::fmt::Debug;

    use super::*;
    use crate::pcp::LayerGraph;
    use crate::pcp::LayerStackId;
    use crate::pcp::layer_graph::ExternalStack;
    use crate::pcp::mapping::MapFunction;
    use crate::pcp::prim_graph::ArcType;
    use crate::pcp::prim_graph::{NodeDesc, NodeFlags};

    fn p(s: &str) -> Path {
        Path::new(s).expect("valid path")
    }

    /// Whether `path` or an ancestor of it carries a layer-agnostic
    /// self-registration (`by_prim`), stopping at a variant-selection
    /// boundary like [`Dependencies::ancestor_sites`].
    pub(in crate::pcp) fn has_path_ancestor(deps: &Dependencies, path: &Path) -> bool {
        ancestors_to_variant_boundary(path).any(|p| deps.by_prim.contains_key(&p))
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
        deps.ancestor_sites(graph, layer, site, |_, dep| {
            if !out.contains(dep) {
                out.push(dep.clone());
            }
        });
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
            // An arc authored at the prim is a direct dependency of it.
            let mut desc = NodeDesc::new(stack, layer_id, node_path, arc, map);
            if arc != ArcType::Root {
                desc.flags |= NodeFlags::TRANSITIVE_DIRECT;
            }
            idx.push_node(desc);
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
            has_path_ancestor(&deps, &source),
            "the bystander keeps its self-registration"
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
            has_path_ancestor(&deps, &foo),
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
        assert!(has_path_ancestor(&deps, &p("/Model/Child")));
        assert!(
            !has_path_ancestor(&deps, &p("/Model{lod=high}Child")),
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
        assert!(!has_path_ancestor(&deps, &here), "the self-registration goes too");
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
        assert!(has_path_ancestor(&deps, &foo));

        deps.remove(&foo);
        assert!(!has_path_ancestor(&deps, &foo), "the self-registration goes");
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
        assert!(!has_path_ancestor(&deps, &inside[0]), "the self-registration goes too");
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
        for (name, tables) in [("direct", &deps.direct), ("ancestral", &deps.ancestral)] {
            for (stack, table) in tables {
                out.extend(
                    table
                        .iter()
                        .map(|(site, dependents)| format!("{name} {stack:?} {site:?} {dependents:?}")),
                );
            }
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
        sets(&mut out, "by_fallback", &deps.by_fallback);
        sets(&mut out, "by_prim_fallback", &deps.by_prim_fallback);
        sets(&mut out, "by_stack", &deps.by_stack);
        sets(&mut out, "by_prim_stacks", &deps.by_prim_stacks);
        for (name, readers) in [
            ("silenced", &deps.instances.silenced),
            ("shared", &deps.instances.shared),
        ] {
            for (stack, table) in readers {
                sets(&mut out, &format!("{name} {stack:?}"), table.iter());
            }
        }
        for (prim, filed) in &deps.instances.by_prim {
            out.push(format!("instances by_prim {prim:?} {filed:?}"));
        }
        out.extend(deps.instances.orphans.iter().map(|prim| format!("orphans {prim:?}")));
        for (stack, prims) in &deps.by_stack_vars {
            out.push(format!("by_stack_vars {stack:?}"));
            sets(&mut out, &format!("by_stack_vars {stack:?}"), prims);
        }
        out.sort();
        out
    }

    /// A batch files exactly what registering its prims one by one files:
    /// prims registered again among new ones, sharing a site of a non-root
    /// stack, a muted target, a `defaultPrim` layer, a variant set a variant
    /// fallback chose from, an instance site and variable names.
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
                sites: sites
                    .iter()
                    .enumerate()
                    .map(|(at, (stack, site))| Site {
                        stack: *stack,
                        path: p(site),
                        direct: at % 2 == 0,
                    })
                    .collect(),
                root_user: true,
                stacks,
                vars: vec![(LayerStackId::ROOT, HashSet::from([var.to_string()]))],
                muted: muted.iter().map(|canonical| canonical.to_string()).collect(),
                defaults: defaults.iter().copied().collect(),
                // A prim with a `defaultPrim` layer chose variants by fallback
                // from its stacks too, so the two overlap across prims.
                fallbacks: match defaults.is_empty() {
                    true => Vec::new(),
                    false => sites.iter().map(|(stack, site)| (*stack, p(site))).collect(),
                },
                reads_instances: true,
                instances: InstanceSites {
                    silenced: sites.iter().map(|(stack, site)| (*stack, p(site))).collect(),
                    shared: sites.iter().skip(1).map(|(stack, site)| (*stack, p(site))).collect(),
                },
                orphan: muted.is_empty(),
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
            batched.direct[&s1].get(&p("/X")),
            Some(&vec![p("/C"), p("/D")]),
            "a site's dependents keep their filed order"
        );
        assert_eq!(
            batched.ancestral[&s2].get(&p("/Y/W")),
            Some(&vec![p("/D")]),
            "an ancestral registration is filed in the ancestral table"
        );
        assert!(
            batched.direct[&s2].get(&p("/Y/W")).is_none(),
            "and stays out of the direct table"
        );
        // Erasure, one prim at a time or all at once, leaves both tables.
        let prims = [p("/A"), p("/B"), p("/C"), p("/D")];
        batched.remove_all(&prims);
        for prim in &prims {
            serial.remove(prim);
        }
        for deps in [&batched, &serial] {
            assert!(deps.direct.is_empty() && deps.ancestral.is_empty());
            assert!(deps.by_fallback.is_empty() && deps.by_prim_fallback.is_empty());
            let instances = &deps.instances;
            assert!(instances.silenced.is_empty() && instances.shared.is_empty());
            assert!(instances.is_empty() && instances.orphans.is_empty());
        }
    }
}
