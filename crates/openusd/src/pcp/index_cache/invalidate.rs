//! Invalidation: restaling values, rescanning specs, and dropping the
//! indices, prototypes and memos an edit or load change makes stale.

use std::collections::{BTreeSet, HashSet};

use crate::sdf::{self, Path};

use crate::pcp::LayerId;
use crate::pcp::index_store::{ScopedInvalidation, SpecRescan, ValueScope};
use crate::pcp::instancing::{RetiredPrototype, is_prototype_namespace};
use crate::pcp::layer_graph::{LayerGraph, LayerView, MuteChange};

use super::IndexCache;
use super::build::property_type_conflicts;

impl IndexCache {
    /// Retires the cached answers of the prims a change round named: each is
    /// stamped with a fresh [`PrimRevision`](crate::pcp::PrimRevision), and the
    /// resolved-target memos the round restaled, and the child names of a prim
    /// whose `primChildren` it changed, are dropped with it.
    ///
    /// The graph is untouched — these prims still compose the way they did,
    /// they merely resolve different values — so nothing is evicted. A named
    /// path with no cached entry costs a lookup and nothing else.
    pub(in crate::pcp) fn restale_values(&mut self, graph: &LayerView<'_>, items: Vec<(Path, ScopedInvalidation)>) {
        // The property-derived diagnostics of every prim whose composed
        // property set the round may have moved. Gathered first so the
        // recomputation below runs against fully restaled entries.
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
    /// A prim the round left uncached needs nothing: its next build reports
    /// from scratch.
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

    /// Discards the transient query diagnostics
    /// ([`query_diagnostics`](Self::query_diagnostics)).
    ///
    /// They are re-derived on the next query and must not outlive the mutation
    /// that fixed what they report — an edit that drops no index still reaches
    /// here, which is the only retirement point a value-time asset expression's
    /// failure has: nothing records it as a dependency, so no invalidation is
    /// keyed to it. Its own seam, because a mutation that invalidates nothing
    /// cached can still repair a diagnostic.
    pub(in crate::pcp) fn retire_query_errors(&mut self) {
        self.query_diagnostics.clear();
    }

    /// Records that the composed population may now differ — a prim may have
    /// appeared or vanished, changed activeness, or moved in namespace — by
    /// advancing [`population_epoch`](Self::population_epoch) and retiring the
    /// memos derived from it.
    ///
    /// Its own seam, separate from [`Self::retire_query_errors`], because the
    /// two cover different equivalence classes: an edit that changes only a
    /// value leaves every prim, its ancestry, and its activeness exactly where
    /// they were, so the redirection and eligibility memos — and a completed
    /// population walk — all stay good.
    ///
    /// Called by each operation that can change population, before it drops
    /// anything: `Changes::apply` for a pass that touches any tier but the
    /// property one or changes a `primChildren` list,
    /// [`Self::invalidate_layers`], [`Self::invalidate_muting`],
    /// `set_load_rules`, and [`Self::drop_load_failed_indices`], where a
    /// repaired target can reveal scene the failed one hid. Deliberately not
    /// hung off the invalidation's victim set, which can be empty for an edit
    /// that still changes what would compose — nothing cached reads the edited
    /// layer yet, while a memo recording a prim's absence very much does.
    pub(in crate::pcp) fn invalidate_population(&mut self) {
        self.population_epoch += 1;
        self.clear_population_memos();
    }

    /// Retires the memos that record where a prim composes, whether the
    /// population admits it, and the names its parent gives its children.
    /// Separate from the epoch because dropping a prototype invalidates the
    /// answers that depend on the namespace it owned, without saying anything
    /// about the stage's population having moved.
    pub(in crate::pcp) fn clear_population_memos(&mut self) {
        self.records.clear();
        self.child_sets.clear();
        self.registered.clear();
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

    /// Drop the cached entry (index, child context, and build errors) of each
    /// of `paths`, along with its dependency registrations. Descendants stay.
    ///
    /// The transient query errors are left alone:
    /// [`Self::retire_query_errors`] retires them at every edit seam. The
    /// dropped prims join the work set for settlement.
    pub(in crate::pcp) fn drop_indices<'p>(&mut self, paths: impl IntoIterator<Item = &'p Path>) {
        self.store.remove_all(paths);
    }

    /// Drops every cached index that recorded a failed target, a
    /// [`MalformedLayer`](crate::pcp::CompositionDiagnostic::MalformedLayer) or
    /// an
    /// [`UnresolvedLayer`](crate::pcp::CompositionDiagnostic::UnresolvedLayer).
    /// Each recomposes and demands the target afresh. The arc to a failed
    /// target was dropped, so these indices carry no dependency on it and an
    /// ordinary layer-stack invalidation misses them; the stage calls this when
    /// a target may have become loadable: a retry or a reload cleared the
    /// graph's recorded load failures, or an asset that did not resolve now
    /// does. Only a failure whose asset `failed` accepts counts: an edit that
    /// forgets some assets' failures drops the indices that recorded those.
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

    /// Spec-tier change consumer (C++ `Pcp_RescanForSpecs`) for one change
    /// round's inert spec adds and removes, each a `(layer, path)` site. The
    /// store refreshes every affected index's `has_specs` flags in place per
    /// site, partitioning the indices into those refreshed in place and those
    /// it cannot refresh; the latter are dropped for rebuild, with their
    /// descendants where those compose from other nodes too. The refresh keeps
    /// the spec run it scanned for each touched node, and each
    /// in-place-refreshed index splices those runs into its memoized spec stack
    /// once, however many of this round's sites reached it — so a layer no site
    /// named is never re-probed. The transient query errors are retired by
    /// [`Self::retire_query_errors`] at the edit seam; they may reference a
    /// dropped prim.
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
    /// Whether a node of a prim stays or is culled can decide what the prims
    /// beneath compose ([`PrimIndex::culling_reaches_beneath`]). Where the
    /// rescan drops an index with such a node, it drops the descendants'
    /// indices too and retires the prototypes among them
    /// ([`SpecRescan::reseeded`]). So it does beneath a prim that became an
    /// instance or stopped being one.
    ///
    /// Returns the composed prims the rescan reached, apart by what a
    /// consumer must do ([`Rescanned`]). With `report`, a prim merely
    /// spelled like a site, and no dependent of it, is left out.
    pub(in crate::pcp) fn rescan_specs(
        &mut self,
        graph: &LayerView<'_>,
        sites: &[(LayerId, Path)],
        report: bool,
    ) -> Rescanned {
        let mut rescan = SpecRescan {
            report,
            ..SpecRescan::default()
        };
        for (layer, path) in sites {
            self.store.refresh_specs(graph, *layer, path, &mut rescan);
        }
        let SpecRescan {
            refreshed,
            rebuild,
            mut reseeded,
            dropped,
            rekeyed,
            instances,
            uncached,
            mut appeared,
            kept,
            spelled,
            dependents,
            ..
        } = rescan;
        reseeded.extend(instances.into_iter().filter_map(|(prim, state)| {
            let depth = prim.prim_element_count() as u16;
            let instance = state.filled || self.store.index_at(&prim)?.has_instanceable_node(depth);
            (instance != state.before).then_some(prim)
        }));
        self.store.remove_all(&rebuild);
        self.store.remove_all(&dropped);
        let (reseeded, rebuild): (Vec<Path>, Vec<Path>) = rebuild.into_iter().partition(|prim| reseeded.contains(prim));
        appeared.extend(kept);
        // An index dropped quietly composes as it did, unless the prim itself
        // appeared or vanished (C++ `DidChangeSpecs` changing its spec stack
        // alone).
        let (vanished, dropped): (Vec<Path>, Vec<Path>) = dropped.into_iter().partition(|prim| appeared.contains(prim));
        // An index condemned after an earlier site had already refreshed it
        // kept its runs out of the map, so the two sets are disjoint by
        // construction.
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
        let mut subtrees = if rekeyed.is_empty() {
            Vec::new()
        } else {
            self.invalidate_prototypes(&rekeyed)
        };
        // Runs after the splice, since an index the round refreshed may be
        // among the descendants.
        if !reseeded.is_empty() {
            subtrees.extend(self.drop_retiring(&reseeded));
        }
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
                .chain(&reseeded)
                .chain(&vanished)
                .chain(&dropped)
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
        // A prim reached only by its spelling is no dependent of the site,
        // and is left out of the report.
        let reached = |prim: &Path| dependents.contains(prim) || !spelled.contains(prim);
        subtrees.extend(reseeded.into_iter().filter(reached));
        Rescanned {
            resynced: rebuild
                .into_iter()
                .chain(vanished)
                .filter(reached)
                .chain(uncached)
                .chain(appeared.into_iter().filter(reached))
                .collect(),
            refreshed: refreshed.into_iter().chain(dropped).filter(reached).collect(),
            subtrees,
        }
    }

    /// Drop the cached index of each of `prefixes` and of every namespace
    /// descendant. Used by [`change::Changes`](crate::pcp::change::Changes)
    /// when a significant change touches a prefix — the topology may have
    /// changed for the entire subtree, so every dependent index is invalidated.
    /// The transient query errors are left to [`Self::retire_query_errors`], as
    /// in [`Self::drop_indices`].
    pub(in crate::pcp) fn drop_index_subtrees<'p>(&mut self, prefixes: impl IntoIterator<Item = &'p Path>) {
        self.store.remove_subtrees(prefixes);
    }

    /// Drops each of `retired`'s prototype subtrees into the work set,
    /// keeping the records with it for settlement to transfer their
    /// descendants' work.
    pub(in crate::pcp) fn drop_prototypes(&mut self, retired: Vec<RetiredPrototype>) {
        self.store
            .remove_subtrees(retired.iter().map(|prototype| &prototype.root));
        self.store.retire_prototypes(retired);
    }

    /// Invalidates the cache after a layer-set change restructures only some
    /// prims: retires the query diagnostics and drops just the cached indices
    /// that read one of the `affected` layers, via
    /// [`drop_indices_touching_layers`](Self::drop_indices_touching_layers).
    /// Used for a layer-muting toggle, a
    /// `subLayers`/offset/relocate/`timeCodesPerSecond`/`expressionVariables`
    /// edit (see [`Changes::apply`](crate::pcp::change::Changes::apply)), and a
    /// demanded layer that introduces relocates; in each case the graph's
    /// precomputed layer-stack state is rebuilt by the mutation first, so the
    /// cache is all that remains. Drops exactly the cached indices whose
    /// composition reads an `affected` layer, leaving the rest warm.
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
    /// [`Dependencies::indices_for_mute_toggle`](crate::pcp::dependencies::Dependencies::indices_for_mute_toggle))
    /// — those composing against a stack that held one of its affected layers,
    /// plus those that only skipped the target and recorded its canonical
    /// identifier because it interned no reachable layer. Unmuting such a
    /// target drops the referrer's stale index so it recomposes and the load
    /// barrier finally opens the now-unmuted target.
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

    /// Drop every cached prim index whose composition reads one of the
    /// `affected` layers (per
    /// [`Dependencies::indices_for_layers`](crate::pcp::dependencies::Dependencies::indices_for_layers))
    /// — together with its namespace descendants and any prototype the drops
    /// touch — leaving indices that read none of them cached. Editing a layer
    /// can only restructure prims that compose against a layer stack containing
    /// it (C++ `PcpChanges` layer-stack fanout), so the rest of the cache stays
    /// warm.
    fn drop_indices_touching_layers(&mut self, graph: &LayerGraph, affected: &HashSet<LayerId>) -> Vec<Path> {
        if affected.is_empty() {
            return Vec::new();
        }
        let victims = self.store.dependencies().indices_for_layers(graph, affected);
        self.drop_index_victims(victims)
    }

    /// Drops each victim prim index and the prototypes its drop touches — the
    /// tail shared by
    /// [`drop_indices_touching_layers`](Self::drop_indices_touching_layers),
    /// [`invalidate_muting`](Self::invalidate_muting) and the
    /// `expressionVariables` delta path (`change::apply_vars_deltas`).
    ///
    /// Returns everything the drop invalidated: `victims` and what
    /// [`drop_retiring`](Self::drop_retiring) retired with them.
    pub(in crate::pcp) fn drop_index_victims(&mut self, mut victims: Vec<Path>) -> Vec<Path> {
        if victims.is_empty() {
            return victims;
        }
        let retired = self.drop_retiring(&victims);
        victims.extend(retired);
        victims
    }

    /// Drops the indices at and under `victims` and evicts the prototypes whose
    /// instances or roots are among them, as the prim-tier path in
    /// [`Changes::apply`](crate::pcp::change::Changes::apply) does. Returns
    /// what [`invalidate_prototypes`](Self::invalidate_prototypes) retired: the
    /// prototype roots, which no walk over `victims` could reach, and the
    /// instances that shared them.
    pub(in crate::pcp) fn drop_retiring(&mut self, victims: &[Path]) -> Vec<Path> {
        let retired = self.invalidate_prototypes(victims);
        self.drop_index_subtrees(victims);
        retired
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
    /// lost its last, and a prototype root whose instance was dropped.
    pub(crate) resynced: Vec<Path>,
    /// The prims refreshed in place: a site of theirs gained or lost an
    /// opinion, and they compose as they did otherwise.
    pub(crate) refreshed: Vec<Path>,
    /// The prims to re-resolve with their whole subtrees: those dropped with
    /// their descendants ([`SpecRescan::reseeded`]), and the prototype roots
    /// retired with the instances that shared them
    /// ([`invalidate_prototypes`](IndexCache::invalidate_prototypes)). A root
    /// is retired where a spec moved the instance key of an instance or root
    /// the rescan reached, or where its descendants, or those of a prim at or
    /// above one of its instances, are dropped.
    pub(crate) subtrees: Vec<Path>,
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;
    use std::collections::HashMap;
    use std::sync::Arc;

    use crate::Result;
    use crate::sdf::schema::{ChildrenKey, FieldKey};
    use crate::tf::Token;
    use crate::vt::Value;

    use crate::pcp::diagnostics::Diagnostics;
    use crate::pcp::load_rules::LoadRules;
    use crate::pcp::prim_graph::ArcType;
    use crate::pcp::value_resolve::TimedValue;
    use crate::pcp::{Changes, CompositionDiagnostic, LayerChanges, PopulationMask, Requested, VariantFallbackMap};

    use super::*;
    use crate::pcp::index_cache::tests::{
        CONFLICT_ROOT, REFERENCING, compose, conflict_count, edit_field, edit_layer, evicted, fresh_cache,
        in_memory_stack, manifest_dir, parse_layer, parse_named_layer, settled_value_at, single_layer_stack,
        two_layer_stack,
    };
    use crate::pcp::index_cache::{Gated, SpecSiteRecord, ValueRead};

    /// Projects a spec stack onto the `(layer, path)` pairs these tests
    /// compare.
    fn sites(stack: Vec<SpecSiteRecord>) -> Vec<(String, Path)> {
        stack
            .into_iter()
            .map(|site| (site.layer.identifier().to_owned(), site.path))
            .collect()
    }

    /// The blast radius of a value edit, pinned against a synthetic
    /// reference-heavy graph.
    ///
    /// Editing `/Source/Inner.x` restales the prims that actually read it — the
    /// authored prim and each referrer's copy — and leaves the rest of the
    /// cache standing, the referrer roots included: each reads `/Source` as an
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

    /// The same seam in the other direction: authoring a conflicting spec onto
    /// a warm index reports the conflict without waiting for a rebuild or a
    /// query.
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
                Value::TokenVec(vec![Token::from("x")].into()),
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
                Value::TokenVec(vec![Token::from("x")].into()),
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

    /// Builds a root layer whose `/User` references `@t.usda@` with no prim
    /// path, so the arc resolves through the target's `defaultPrim`;
    /// `/Explicit` names the same target prim outright, and `/Other` references
    /// nothing. Returns the target layer, the one an edit under test authors.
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
    /// change cycle, returning what it resynced. The prior value travels the
    /// way the stage's layer sink captures it, read before the edit lands.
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
    /// field, so it keeps its cached index — where C++, fanning out from the
    /// old default prim's site, resyncs it.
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

    /// The reverse: with no default the arc lands on the placeholder, and the
    /// recorded consultation recomposes the index once the field is
    /// authored.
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

    /// A malformed value reports the same unresolved error an absent field
    /// does, so the absent-to-malformed edit the equality skip drops leaves
    /// behind no diagnostic that contradicts the cached index.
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

    /// Every descendant beneath a consumer inherits one `NonSiteDeps`
    /// allocation rather than copying it. Finalization deduplicates only what a
    /// build owns, so a descendant that records nothing of its own keeps
    /// sharing its ancestor's value — without that, the copy-on-write buys
    /// nothing and the allocation count grows with subtree depth.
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

    /// A sub-root reference target composes as its own sub-index and is
    /// grafted, so a consultation inside it must merge up into the grafting
    /// graph.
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

    /// A materialized prototype is a clone of its canonical instance's index,
    /// so the record has to ride on the graph to survive: the build-output
    /// channel a prototype is cached with is empty by construction.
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

    /// A `defaultPrim` edit on a layer no cached index depends on reports
    /// nothing and evicts nothing: the record answers per layer, so a layer
    /// that is interned but reached by no composition has no registrations to
    /// find.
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
    /// the root layer stack's strongest member. Editing the session layer's
    /// copy of the field therefore changes nothing, and editing the root
    /// layer's recomposes — the pair that pins which layer the record names.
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

    /// An `expressionVariables` edit on a referenced layer drops only the
    /// indices that read it: the referencing prim's index is evicted, while a
    /// sibling composed solely from the root keeps its cached index — the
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

    /// Prototypes nested three deep are each seeded from the prototype above,
    /// so a change at the outermost instance drops the whole chain (spec
    /// 11.3.3), not just the prototype the change path is registered under.
    #[test]
    fn nested_chain_invalidates() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_chain.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, Value)]>, _: f64, _: sdf::LayerOffset| None;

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

    /// The victim list a drop is given cannot name the prototypes it retires:
    /// the cascade reaches them through the registry, and a `/__Prototype_N`
    /// root is in a namespace no instance path prefixes. `drop_index_victims`
    /// hands them back so a caller reporting the invalidation can name them.
    #[test]
    fn drop_victims_returns_retired() -> Result<()> {
        let root = format!("{}/fixtures/instancing_nested_chain.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let interp = |_: Cow<'_, [(f64, Value)]>, _: f64, _: sdf::LayerOffset| None;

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
    /// `info_changed` (only the auto-stamped `specifier` folds into the add),
    /// so the classifier treats the inert add as significant.
    #[test]
    fn inert_add_with_arc_recomposes() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack("#usda 1.0\ndef \"Class\" { int x = 5 }\n");
        let root_id = graph.root_id().unwrap();
        let inst = sdf::path("/Inst")?;

        // Query /Inst before it exists: cached as empty, composing no arc.
        assert!(!cache.has_composition_arc(&graph.read_view(), &inst)?);

        // Author `over "Inst" ( references = </Class> )` through the recording
        // proxy.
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

        // Erase the /Inst spec through the recording proxy and drive the
        // removal.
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

        // The refreshed spec stack lists the strong site first and equals a
        // fresh composition of the same layers.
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

    /// A node that loses its last spec keeps its place in the graph and
    /// contributes nothing, so the splice empties its run.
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
    /// several sites stays correct. `/A` composes across three sublayers;
    /// adding an `over "A"` into two of them in one round produces two
    /// `(layer, /A)` sites that both reach index `/A`, and the batched rescan
    /// must compose the prim stack a fresh build would. Both sites reach the
    /// same node, which the refresh scans once and the splice rewrites once;
    /// the debug assert in `IndexStore::splice_spec_stacks` checks that result
    /// against a full rebuild, so this test guards the composed answer the
    /// batching must preserve.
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

    /// A variant added ahead of the one a fallback chose in a referenced
    /// layer recomposes a grandchild of the referrer whose own graph holds no
    /// node beneath the reference: the grandchild inherits the fallback's
    /// choice and registers under the referenced stack for it.
    #[test]
    fn fallback_reaches_descendant() -> Result<()> {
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
    def \"Ref\" ( prepend variantSets = \"w\" ) {
      variantSet \"w\" = {
    \"b\" {}
      }
    }
    ",
        );
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let base_id = graph.id_of("base.usd").unwrap();
        let fallbacks = || {
            IndexCache::new(
                VariantFallbackMap::new().add("w", ["a", "b"]),
                LoadRules::all(),
                PopulationMask::all(),
                Diagnostics::default(),
            )
        };
        let mut cache = fallbacks();
        let grand = sdf::path("/A/Child/Grand")?;
        cache.prim_stack(&graph.read_view(), &grand)?;
        // The ancestors leave the cache alone, as an exact rescan drops them,
        // so the grandchild's own registration is the one the edit finds.
        let ancestors = [sdf::path("/A")?, sdf::path("/A/Child")?];
        cache.drop_indices(&ancestors);
        assert!(ancestors.iter().all(|path| !cache.store().is_indexed(path)));
        assert!(cache.store().is_indexed(&grand));
        let cl = edit_layer(graph.handle(base_id), |l| {
            sdf::PrimSpec::new(l.data_mut(), "/Ref{w=a}Child/Grand", sdf::Specifier::Over, "")?;
            Ok(())
        })
        .unwrap();
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(base_id, &cl)]);
        changes.apply(&mut cache, &mut graph);
        let stack = cache.prim_stack(&graph.read_view(), &grand)?;
        assert_eq!(stack, fallbacks().prim_stack(&graph.read_view(), &grand)?);
        assert_eq!(stack.len(), 2, "the variant's spec composes");
        Ok(())
    }

    /// The first spec at the empty target of a reference composes the reference
    /// in the prim that reads it. The prim is composed again, which clears its
    /// unresolved prim path.
    #[test]
    fn inert_add_resolves_reference() -> Result<()> {
        // /A references a prim the base layer does not define, so the reference
        // brings it nothing until the target is authored.
        let root = parse_named_layer(
            "root.usd",
            "#usda 1.0\ndef \"A\" ( references = @base.usd@</Empty> ) {}\n",
        );
        let base = parse_named_layer("base.usd", "#usda 1.0\ndef \"Other\" {}\n");
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let base_id = graph.id_of("base.usd").unwrap();
        let mut cache = fresh_cache();
        let a = sdf::path("/A")?;

        // The empty target gives /A nothing to compose.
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
        // The inert add routes through the spec tier.
        assert!(
            changes
                .cache
                .did_change_specs
                .contains(&(base_id, sdf::path("/Empty")?))
        );
        changes.apply(&mut cache, &mut graph);

        assert!(!cache.store().is_indexed(&a));

        // /A now composes the reference.
        assert!(cache.has_composition_arc(&graph.read_view(), &a)?);
        Ok(())
    }

    /// An inert `over` at an empty class target composes in the prim that
    /// reads it, whose index stays cached as in C++ 26.08. For `specializes`,
    /// the copy at the root carries the dependency.
    #[test]
    fn inert_add_composes_class() -> Result<()> {
        for arc in ["inherits", "specializes"] {
            let text = format!("#usda 1.0\ndef \"A\" ( {arc} = </_class_Foo> ) {{}}\n");
            let root = parse_named_layer("root.usd", &text);
            let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
            let root_id = graph.id_of("root.usd").unwrap();
            let mut cache = fresh_cache();
            let a = sdf::path("/A")?;

            assert!(!cache.has_composition_arc(&graph.read_view(), &a)?, "{arc}");

            let class = sdf::path("/_class_Foo")?;
            let cl = edit_layer(graph.handle(root_id), |l| {
                sdf::PrimSpecMut::over(l.data_mut(), &class)?;
                Ok(())
            })
            .unwrap();
            let mut changes = Changes::new();
            changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
            assert!(changes.cache.did_change_specs.contains(&(root_id, class)), "{arc}");
            changes.apply(&mut cache, &mut graph);

            assert!(cache.store().is_indexed(&a), "{arc}");
            assert!(cache.has_composition_arc(&graph.read_view(), &a)?, "{arc}");
        }
        Ok(())
    }

    /// A descendant under an empty ancestral variant selection carries no
    /// variant node and reports no live composition arc: the node it is seeded
    /// with has no spec at its depth either, so it is culled and erased.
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

    /// Removing the last spec at an inherit target leaves the prim that reads
    /// it nothing to compose there, and keeps its index cached as in C++ 26.08.
    #[test]
    fn inert_remove_empties_inherit() -> Result<()> {
        // /A inherits a class that exists only as an inert `over`, so the
        // inherit node contributes a spec.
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

        // The index stays, with the inherit's node emptied in place.
        assert!(cache.store().is_indexed(&a));
        assert!(!cache.has_composition_arc(&graph.read_view(), &a)?);
        let index = cache.store.index_at(&a).expect("the index is cached");
        assert!(
            index.nodes().any(|n| n.arc() == ArcType::Inherit && !n.has_specs()),
            "the node of the emptied inherit target stays live"
        );
        Ok(())
    }

    /// A reference to a missing target beneath another prim also composes once
    /// the target is authored.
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
            sdf::PrimSpec::new(l.data_mut(), "/Parent/Empty", sdf::Specifier::Over, "")?;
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

    /// The first spec at a target that already composes keeps the index of each
    /// prim reading it, as C++ 26.08 does.
    #[test]
    fn first_spec_keeps_readers() -> Result<()> {
        for arc in ["references", "payload", "inherits", "specializes"] {
            let (mut graph, mut cache) = in_memory_stack(&format!(
                "#usda 1.0\n(relocates = {{ </Far/A>: </Far/B> }})\ndef \"Far\" {{}}\n\
                 def \"Lib\" {{\n    def \"Child\" {{}}\n}}\n\
                 def \"Parent\" (references = </Lib>) {{}}\ndef \"A\" ({arc} = </Parent/Child>) {{}}\n"
            ));
            let root = graph.root_id().unwrap();
            let a = sdf::path("/A")?;
            assert!(cache.has_composition_arc(&graph.read_view(), &a)?, "{arc}");
            let cl = edit_layer(graph.handle(root), |l| {
                sdf::PrimSpec::new(l.data_mut(), "/Parent/Child", sdf::Specifier::Over, "")?;
                Ok(())
            })
            .unwrap();
            let mut changes = Changes::new();
            changes.did_change(&cache, &graph, &[LayerChanges::plain(root, &cl)]);
            changes.apply(&mut cache, &mut graph);
            assert!(cache.store().is_indexed(&a), "{arc}");
        }
        Ok(())
    }

    /// Removing an inert `over` carrying `active = false` reactivates the prim:
    /// the change record carries the removed `active` field, so the classifier
    /// treats the removal as significant, the subtree recomposes from the
    /// weaker `def`, and `active` resolves to its default — the subtree is not
    /// left inactive after the opinion is gone.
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

        // The over is in effect: `active` resolves false, the child still
        // composes.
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

        // Author an invalid relocate, then the same edit twice: still exactly
        // one.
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
        assert_eq!(victims.ruled, [sdf::path("/World")?]);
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
