//! Settlement: composing again, or retiring, each prim the work set holds
//! after an edit, and moving retired prototypes' instances.

use std::collections::{HashMap, HashSet};

use crate::ar;
use crate::sdf::{self, Path};
use crate::tf;

use crate::pcp::QueryError;
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::instancing::RetiredPrototype;
use crate::pcp::layer_graph::LayerView;

use super::IndexCache;
use super::build::{WINDOW_PER_THREAD, WalkTable};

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
    /// ([`speculate`](Self::speculate)) a window of [`WINDOW_PER_THREAD`]
    /// prims per thread at a time; the window bounds the builds held. Each
    /// prim is decided by [`settle_prim`](Self::settle_prim): rebuilt, which settles it;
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
        // One resolver cache scope spans the pass, as C++
        // `UsdStage::_RecomposePrims` holds one. The builds on the pool and
        // in the walks share the resolver answers and packages it keeps.
        let _scope = ar::CacheScope::begin();
        self.transfer_prototypes(graph)?;
        // The work composes ahead of the walk below, a window at a time, and
        // the walk takes each build where it composes the prim.
        self.begin_walk();
        for window in self.store.work().chunks(WINDOW_PER_THREAD * tf::par::threads()) {
            self.speculate(graph, window);
            for path in window {
                // An ancestor's retirement took it already.
                if !self.store.is_unsettled(path) {
                    continue;
                }
                self.tally.visits += 1;
                let retried = self.store.is_retried(path);
                self.active = self.store.owner_at(path);
                let demands = self.pending_loads.len();
                let settled = self.settle_prim(graph, path);
                self.note_demands(demands);
                match settled {
                    // A prim served from elsewhere (an instance proxy reads
                    // its prototype's index) settles here, its build not at
                    // its path.
                    Ok(Settlement::Rebuilt) => {
                        if self.store.settle(path) {
                            self.clip_cache.forget_prim(path);
                        }
                        // A prim composed again tries the targets it names,
                        // as C++ opens a layer afresh at every index rebuild:
                        // one whose rebuild read a recorded failure drops
                        // again, once, for the stage to forget the failure
                        // and settle it anew.
                        if !retried {
                            // The prim drops again for the owner it settled
                            // for.
                            let previous = self.store.set_owner(self.active.or(self.store.owner()));
                            self.store.retry_failed(path);
                            self.store.set_owner(previous);
                        }
                    }
                    Ok(Settlement::Excluded | Settlement::Absent) => {
                        for anchor in self.store.retire(path) {
                            self.clip_cache.forget_prim(&anchor);
                        }
                        if !self.speculated.entries.is_empty() {
                            self.speculated.entries.remove_subtree(path);
                        }
                        if let Some(waited) = &mut self.waited {
                            waited.entries.remove_subtree(path);
                        }
                    }
                    Ok(Settlement::Pending) => {}
                    Err(error) if error.is_busy() => {
                        self.end_walk();
                        return Err(error);
                    }
                    Err(error) => self.store.fail(path, error.to_string()),
                }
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
    /// ([`ClipCache::refresh`](crate::pcp::clip::ClipCache::refresh)). An
    /// anchor the work set holds keeps its registrations until it settles; one
    /// with no index that left the work set (retired) forgets them; one whose
    /// sets fail to resolve reads no clip, and keeps none. A busy store stops
    /// the pass, every anchor it had not reached kept.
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

    /// Takes the walk work's steps
    /// ([`IndexStore::queue_walk`](crate::pcp::index_store::IndexStore::queue_walk)),
    /// each for its owner, until none is left that can progress: a step that
    /// demanded a layer waits for the load, and one that failed waits for the
    /// next round. A busy store stops the pass, every walk kept.
    ///
    /// The prims of one round compose ahead of its steps
    /// ([`speculate`](Self::speculate)) a window of [`WINDOW_PER_THREAD`]
    /// prims per thread at a time; the window bounds the builds held. What
    /// the round caches is registered as one batch.
    fn walk_pass(&mut self, graph: &LayerView<'_>) -> Result<(), QueryError> {
        // With complete notices off, the walk work only claims namespaces.
        if !self.store.is_complete() {
            return Ok(());
        }
        loop {
            self.begin_walk();
            let mut progressed = false;
            // TODO(rayon): a step's reads of its prim's population, instancing
            // and children run here, in the round's order, on the calling
            // thread.
            for window in self.store.walk_work().chunks(WINDOW_PER_THREAD * tf::par::threads()) {
                self.speculate(graph, window);
                for path in window {
                    let Some(item) = self.store.take_walk(path) else {
                        continue;
                    };
                    self.active = Some(item.here.owner);
                    let demands = self.pending_loads.len();
                    let step = self.walk_step(graph, path, item.below.is_some());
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
                        Ok(None) => self.store.return_walk(path.clone(), item, false),
                        Err(error) if error.is_busy() => {
                            self.store.return_walk(path.clone(), item, false);
                            self.end_walk();
                            return Err(error);
                        }
                        Err(_) => self.store.return_walk(path.clone(), item, true),
                    }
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

    /// Stamps the demands raised since there were `before` of them with the
    /// active owner ([`Demand::owner`](crate::pcp::Demand::owner)), for the
    /// stage to report what loading their targets causes for.
    fn note_demands(&mut self, before: usize) {
        if let Some(owner) = self.active {
            for demand in &mut self.pending_loads[before..] {
                demand.owner = Some(owner);
            }
        }
    }

    /// Decides the work-set prim at `path`. Deciding it rebuilds its index,
    /// unless the prim is served from elsewhere (an instance proxy reads its
    /// prototype's index) or no prim is there.
    fn settle_prim(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Settlement, QueryError> {
        // Taken before the population decision, whose ancestors' composition
        // can demand a layer too.
        let pending_before = self.pending_loads.len();
        let settlement = if !self.population_reaches(graph, path)? {
            Settlement::Excluded
        } else if !self.has_object(graph, path)? {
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
            //
            // TODO(perf): they compose all at once, and every build is held
            // until its transfer takes it. The transfers run in nesting
            // order, not path order, so a window would follow that order.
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
            let present = self.population_reaches(graph, &instance)? && self.has_object(graph, &instance)?;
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

/// What settling one work-set prim decided.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Settlement {
    /// The prim exists, so its index is rebuilt.
    Rebuilt,
    /// The population does not reach the prim: the mask hides it, or its
    /// parent is not populated.
    Excluded,
    /// No prim is there.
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

#[cfg(test)]
mod tests {
    use std::{iter, slice};

    use crate::Result;
    use crate::sdf::SpecType;
    use crate::sdf::schema::{ChildrenKey, FieldKey};
    use crate::tf::Token;
    use crate::vt::Value;

    use crate::pcp::layer_graph::LayerGraph;
    use crate::pcp::{CompositionDiagnostic, Minted};

    use super::*;
    use crate::pcp::index_cache::Tally;
    use crate::pcp::index_cache::tests::{
        REFERENCING, compose, edit_field, edit_layer, evicted, fresh_cache, in_memory_stack, run_change,
    };
    use crate::pcp::index_store::{Owner, PrimRevision};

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

    /// A dropped prim that a relocation alone names is on the stage, so it is
    /// rebuilt with no opinions.
    #[test]
    fn settle_relocation_named() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(
            "#usda 1.0\n(\n    relocates = { </A/X>: </B/K> }\n)\ndef \"A\" {}\ndef \"B\" {}\ndef \"Ref\" {}\n",
        );
        let named = sdf::path("/B/K")?;
        compose(&graph, &mut cache, &["/B", "/B/K"])?;
        edit_field(&mut graph, &mut cache, "/B", FieldKey::References)?;
        assert_eq!(evicted(&cache), ["/B", "/B/K"]);
        cache.settle_pass(&graph.read_view())?;
        assert!(evicted(&cache).is_empty());
        assert!(cache.is_indexed(&named));
        assert!(!cache.has_spec(&graph.read_view(), &named)?);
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
                    let path = paths[depth].append_child("D")?;
                    let children = Value::TokenVec(vec![Token::from("D")].into());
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
                edit_field(&mut graph, &mut cache, "/D", FieldKey::References)?;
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

    /// The owner the window tests credit their settlement to.
    const OWNER: Owner = Owner::new(1);

    /// A prim's dumped index, children and specifier ([`composed`]).
    type Composed = (Path, String, Vec<Token>, Option<Value>);

    /// Every cached prim's stamp, in path order, which tells the stage what
    /// a settlement changed.
    fn revisions(cache: &IndexCache) -> Vec<(Path, PrimRevision)> {
        let mut revisions = cache.prim_revisions();
        revisions.sort_by(|a, b| a.0.cmp(&b.0));
        revisions
    }

    /// Asserts the work set spans more than one speculation window at two
    /// threads.
    fn assert_windows(cache: &IndexCache) {
        let work = evicted(cache).len();
        assert!(work > 2 * WINDOW_PER_THREAD, "{work} prims fit one window");
    }

    /// What composes at each of `paths`: its index, its children and its
    /// specifier.
    fn composed(graph: &LayerGraph, cache: &mut IndexCache, paths: &[String]) -> Result<Vec<Composed>> {
        let view = graph.read_view();
        paths
            .iter()
            .map(|path| {
                let path = sdf::path(path)?;
                let index = cache.index(&view, &path)?.dump();
                let children = cache.prim_children(&view, &path)?;
                let specifier = cache.resolve_field(&view, &path, FieldKey::Specifier.as_str())?;
                Ok((path, index, children, specifier))
            })
            .collect()
    }

    /// A resynced work set spanning several speculation windows, with some
    /// children in a later window than their parents, settles on two
    /// threads as it settles on one: each prim composed once, to the same
    /// index, children, values and stamps, and the resync walked, its
    /// rounds spanning several windows too.
    #[test]
    fn settle_windows() -> Result<()> {
        let children = 3 * WINDOW_PER_THREAD;
        let source: String = (0..children)
            .map(|i| format!("    def \"C{i}\" {{\n        def \"G\" {{}}\n    }}\n"))
            .collect();
        let source = format!("#usda 1.0\ndef \"W\" {{\n{source}}}\n");
        let paths: Vec<String> = iter::once("/W".to_owned())
            .chain((0..children).flat_map(|i| [format!("/W/C{i}"), format!("/W/C{i}/G")]))
            .collect();
        let settle = |threads| {
            crate::tf::par::tests::on_threads(threads, || {
                let (mut graph, mut cache) = in_memory_stack(&source);
                cache.set_complete(true);
                cache.set_owner(Some(OWNER));
                compose(&graph, &mut cache, &paths)?;
                edit_field(&mut graph, &mut cache, "/W", FieldKey::References)?;
                cache.queue_resyncs(&[sdf::path("/W")?], &[]);
                assert_windows(&cache);
                let cost = settle_cost(&graph, &mut cache)?;
                assert!(cache.take_minted().is_empty(), "no prototype");
                assert!(evicted(&cache).is_empty(), "the work set drained");
                assert!(cache.store.walk_work().is_empty(), "the resync is walked");
                for path in &paths {
                    assert!(cache.is_indexed(&sdf::path(path)?), "{path} is rebuilt");
                }
                let revisions = revisions(&cache);
                Ok((cost, revisions, composed(&graph, &mut cache, &paths)?))
            })
        };
        let serial = settle(1)?;
        assert_eq!(serial.0.builds, paths.len() as u64, "{:?}", serial.0);
        assert_eq!(settle(2)?, serial);
        Ok(())
    }

    /// A prim an edit makes an instance, its cached children spanning
    /// several speculation windows, settles on two threads composing what
    /// a serial walk composes: nothing below the instance a window cached,
    /// one prototype minted for it, the same stamps, and the same index and
    /// children.
    #[test]
    fn settle_windows_instance() -> Result<()> {
        let children = 3 * WINDOW_PER_THREAD;
        let model: String = (0..children).map(|i| format!("    def \"C{i}\" {{}}\n")).collect();
        let source = format!("#usda 1.0\ndef \"Model\" {{\n{model}}}\ndef \"I\" (references = </Model>) {{}}\n");
        let paths: Vec<String> = iter::once("/I".to_owned())
            .chain((0..children).map(|i| format!("/I/C{i}")))
            .collect();
        let settle = |threads| {
            crate::tf::par::tests::on_threads(threads, || {
                let (mut graph, mut cache) = in_memory_stack(&source);
                cache.set_complete(true);
                cache.set_owner(Some(OWNER));
                compose(&graph, &mut cache, &paths)?;
                let instance = sdf::path("/I")?;
                apply_edit(&mut graph, &mut cache, |e| {
                    e.data_mut()
                        .set_field(&instance, FieldKey::Instanceable.as_str(), Value::Bool(true));
                    Ok(())
                })?;
                cache.queue_resyncs(slice::from_ref(&instance), &[]);
                assert_windows(&cache);
                let cost = settle_cost(&graph, &mut cache)?;
                let notices = (cache.take_minted(), revisions(&cache));
                assert!(evicted(&cache).is_empty(), "the work set drained");
                assert!(cache.store.walk_work().is_empty(), "the resync is walked");
                assert!(cache.is_instance(&graph.read_view(), &instance)?);
                for path in &paths[1..] {
                    assert!(!cache.is_indexed(&sdf::path(path)?), "{path} is not cached");
                }
                let prototype = cache.prototype_of(&graph.read_view(), &instance)?;
                Ok((cost, notices, prototype, composed(&graph, &mut cache, &paths[..1])?))
            })
        };
        let serial = settle(1)?;
        let prototype = serial.2.clone().expect("/I is an instance");
        let minted = Minted {
            root: prototype,
            owner: OWNER,
        };
        assert_eq!(serial.1.0, [minted], "the settlement mints the prototype");
        assert_eq!(serial.3[0].2.len(), children, "the instance has the model's children");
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
}
