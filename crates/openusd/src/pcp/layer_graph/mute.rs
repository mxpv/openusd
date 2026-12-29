//! Layer muting: the muted set and the recomposition a mute or unmute
//! triggers.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ar::{self, ResolvedPath};
use crate::sdf;
use crate::vt::Value;

use crate::pcp::CompositionDiagnostic;
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::layer_stack::LayerStackId;

use super::sublayers::sublayer_source;
use super::{LayerGraph, LayerId};

/// What a [`mute_layer`](LayerGraph::mute_layer) or
/// [`unmute_layer`](LayerGraph::unmute_layer) actually changed, returned only
/// when the muted set changed.
pub(crate) struct MuteChange {
    /// The entry whose muted state toggled, as
    /// [`muted_layers`](LayerGraph::muted_layers) lists it: the canonical
    /// identifier its mute asked for it by. The stage notifies it, not the
    /// spelling the caller passed, so a listener
    /// mirroring the muted set stays in sync (C++ reports the canonical id it
    /// toggled).
    pub(crate) changed: String,
    /// The keys the prim indices that skipped the toggled entry's target
    /// registered under: a loaded layer's
    /// [`location`](super::GraphState::location) and every name the graph knows
    /// it by, one of which it may have been pending under before it loaded, or
    /// the key a pending mute is kept under.
    pub(crate) keys: Vec<String>,
    /// The stacks whose cached prim indices the change can invalidate: those
    /// holding a layer of the [`mute_fanout`](LayerGraph::mute_fanout), or one
    /// whose relocate pairs the toggle changed, before or after the toggle.
    /// Muting a stack's root empties the stack. Its prims are found through the
    /// stacks that held the root before the recompose, as C++
    /// `PcpChanges::_DidMuteLayer` looks up the layer stacks using the muted
    /// layer before they are recomposed.
    pub(crate) stacks: BTreeSet<LayerStackId>,
}

impl LayerGraph {
    /// Mutes the layer with the given identifier so it contributes no opinions
    /// to composition (C++ `PcpCache::RequestLayerMuting`), recomposing the
    /// muting-dependent graph state. Returns what changed (see [`MuteChange`]),
    /// or `None` when nothing did: the identifier was already muted, or it
    /// resolves to the root layer, which cannot be muted ("would lead to empty
    /// layer stacks").
    ///
    /// The layer need not be loaded; the canonical identifier is stored and
    /// takes effect the moment a later edit interns a matching layer (see
    /// [`rebuild_sublayer_stacks`](Self::rebuild_sublayer_stacks), which
    /// re-materializes the interned muted ids).
    pub(crate) fn mute_layer(&mut self, identifier: String) -> Option<MuteChange> {
        let canonical = self.canonical_muted_id(&identifier, self.anchor_location(self.root));
        let named = self.named_layer(&canonical, self.anchor_location(self.root));
        if self.is_root(named) {
            return None;
        }
        let (key, changed, layer) = if let Some(id) = named {
            // The muted layer leaves every stack, and the graph at the mute's
            // reclaim.
            if self.muted.contains_key(&id) {
                return None;
            }
            self.state.muted.insert(id, canonical.clone());
            (self.identity(id), canonical, Some(id))
        } else {
            if self.pending_of(&canonical, self.anchor_location(self.root)).is_some() {
                return None;
            }
            let key = self.pending_key(&canonical).to_owned();
            if self.pending_mutes.contains_key(&key) {
                return None;
            }
            self.state.pending_mutes.insert(key.clone(), key.clone());
            (key.clone(), key, None)
        };
        Some(self.recompose_for_mute_with_fanout(vec![key], changed, layer))
    }

    /// Unmutes the layer with the given identifier, restoring its opinions and
    /// recomposing. Returns what changed (see [`MuteChange`]), or `None` when
    /// the identifier was not muted. The identifier is anchored the same way
    /// muting anchored it and resolved to the layer's identity. Any spelling
    /// that identifies one layer unmutes it, whichever spelling muted it.
    pub(crate) fn unmute_layer(&mut self, identifier: &str) -> Option<MuteChange> {
        let anchor = self.anchor_location(self.root);
        let canonical = self.canonical_muted_id(identifier, anchor);
        let named = self.named_layer(&canonical, anchor);
        let unmuted = named.and_then(|id| Some((id, self.state.muted.remove(&id)?)));
        let (keys, changed, layer) = if let Some((id, changed)) = unmuted {
            (vec![self.identity(id)], changed, Some(id))
        } else {
            let key = self.pending_of(&canonical, self.anchor_location(self.root))?;
            let changed = self.state.pending_mutes.remove(&key).unwrap_or_else(|| key.clone());
            // A prim that skipped the layer while it was loaded may have
            // recorded it under a name it had then.
            let mut keys: Vec<String> = self
                .freed_aliases
                .iter()
                .filter(|(_, muted)| **muted == key)
                .map(|(alias, _)| alias.clone())
                .collect();
            self.forget_aliases(&key);
            keys.push(key);
            (keys, changed, None)
        };
        Some(self.recompose_for_mute_with_fanout(keys, changed, layer))
    }

    /// Drops the other spellings of the freed muted layer whose mute is kept
    /// under `key`, whose pending mute just ended.
    fn forget_aliases(&mut self, key: &str) {
        self.state.freed_aliases.retain(|_, muted| muted != key);
    }

    /// Recomposes the muting-dependent graph state for a just-changed muted set
    /// and returns the [`MuteChange`] for the toggle of the entry muted under
    /// `keys`, reported as `changed`, of the loaded `layer` or a pending
    /// mute. The
    /// layers it can invalidate are the structural
    /// [`mute_fanout`](Self::mute_fanout) plus any layer whose cached
    /// relocate pairs the recompose changed, and its stacks are those holding
    /// one of them before or after the recompose.
    ///
    /// Relocate extraction omits muted layers and refreshes diagnostics in the
    /// graph. Any layer whose cached relocate pairs change is added to the
    /// fanout so dependent prims rebuild against the current stack state.
    fn recompose_for_mute_with_fanout(
        &mut self,
        mut keys: Vec<String>,
        changed: String,
        layer: Option<LayerId>,
    ) -> MuteChange {
        // The rebuilt stacks demand their failed sublayers.
        self.begin_retries();
        let mut affected = layer.map(|id| self.mute_fanout(id)).unwrap_or_default();
        let mut stacks: BTreeSet<LayerStackId> = affected.iter().flat_map(|&id| self.stacks_using(id)).collect();
        affected.extend(self.recompose_for_mute());
        stacks.extend(affected.iter().flat_map(|&id| self.stacks_using(id)));
        if let Some(id) = layer {
            keys.extend(self.spellings(&HashSet::from([id])).map(str::to_owned));
        }
        MuteChange { changed, keys, stacks }
    }

    /// The interned layers a (un)mute of the loaded layer `id` can
    /// invalidate: the layer itself and every layer whose `subLayers` subtree
    /// contains it. Muting a not-yet-loaded layer changes no composed index.
    ///
    /// A composed prim index is affected by toggling the layer exactly when one
    /// of its nodes resolves against a layer stack containing it, and a
    /// sublayer stack contains a layer iff its root layer does, so the set's
    /// members are the stack roots whose nodes a dependent index would list.
    /// Both the identifier lookup and the subtree edges are independent of the
    /// muted set, so the set is identical whether computed before muting or
    /// after unmuting.
    ///
    /// The stage root layer stack is the one stack that is not a single
    /// sublayer subtree: it glues the session layers (and their subtrees) onto
    /// the root layer's subtree. A toggle anywhere in it can change every prim
    /// that composes locally against it, and such a prim always retains the
    /// root layer in its composition (the root layer is never muted), so when a
    /// session layer is in the set the root layer is added as the anchor a
    /// dependent index is found through.
    fn mute_fanout(&self, id: LayerId) -> HashSet<LayerId> {
        let mut affected = self.ancestors_including(id);
        if let Some(root) = self.root
            && self.session_layers().iter().any(|s| affected.contains(s))
        {
            affected.insert(root);
        }
        affected
    }

    /// Every layer whose `subLayers` subtree contains `target`, including
    /// `target` itself. Derived from the sublayer edges, which `subLayers`
    /// metadata is the single source of truth for and which muting never
    /// alters, so the result does not depend on the current muted set. A
    /// `${VAR}` sublayer is absent from the context-free
    /// [`LayerNode::children`], so the edges only a stack's variables resolve
    /// are supplied by
    /// [`expression_ancestry_edges`](Self::expression_ancestry_edges).
    ///
    /// [`LayerNode::children`]: super::LayerNode::children
    fn ancestors_including(&self, target: LayerId) -> HashSet<LayerId> {
        let mut found = HashSet::from([target]);
        let expr_edges = self.expression_ancestry_edges();
        // The sublayer DAG holds one node per loaded layer, so growing the set
        // to a fixpoint — add any layer with a child already in it, until it
        // stops growing — is cheaper than materializing a reverse-edge index.
        let mut growing = true;
        while growing {
            growing = false;
            for (&id, node) in &self.nodes {
                if found.contains(&id) {
                    continue;
                }
                let reaches = node.children.iter().any(|&(child, _)| found.contains(&child))
                    || expr_edges
                        .get(&id)
                        .is_some_and(|children| children.iter().any(|c| found.contains(c)));
                if reaches {
                    found.insert(id);
                    growing = true;
                }
            }
        }
        found
    }

    /// The sublayer edges only a stack's expression variables resolve, keyed by
    /// the parent layer — the supplement the context-free
    /// [`LayerNode::children`] omit, so
    /// [`ancestors_including`](Self::ancestors_including) still finds a stack
    /// root whose `${VAR}` sublayer selects the target. Each stack's subtree is
    /// resolved against its own variables (the root stack's structural
    /// variables for the stage root stack's root and session regions, a seed
    /// for a target), read regardless of muting so the ancestor set is
    /// identical across the interned stacks before a mute and after the
    /// matching unmute.
    ///
    /// [`LayerNode::children`]: super::LayerNode::children
    fn expression_ancestry_edges(&self) -> HashMap<LayerId, Vec<LayerId>> {
        let mut edges: HashMap<LayerId, Vec<LayerId>> = HashMap::new();
        if !self.sublayers.any_expr {
            return edges;
        }
        // The roots of every stack whose subtree can hold an expression edge:
        // the stage root stack — both its root region and its session region,
        // each resolved against the structural root-stack variables so a
        // session sublayer sees the stage root's variables too — and every
        // interned target stack, resolved against its stored composed set (the
        // same set its `${VAR}` sublayer edges resolved against on the last
        // rebuild).
        let structural = self.root_stack_structural_vars();
        let mut specs: Vec<(LayerId, &HashMap<String, Value>)> = Vec::new();
        if let Some(root) = self.root {
            specs.push((root, &structural));
        }
        if let Some(&session_root) = self.session_layers().first() {
            specs.push((session_root, &structural));
        }
        specs.extend(
            self.stacks
                .targets()
                .into_iter()
                .map(|(id, root, _)| (root, self.stacks.expression_variables(id))),
        );
        let mut resolution = HashMap::new();
        for (root, vars) in specs {
            if !self.has_expr_sublayer(root) {
                continue;
            }
            for (parent, resolved) in self.compose_stack_edges(root, vars, &mut resolution, None) {
                edges
                    .entry(parent)
                    .or_default()
                    .extend(resolved.into_iter().map(|(child, _)| child));
            }
        }
        edges
    }

    /// Seeds the muted set from `identifiers` (open-time muting), then
    /// recomposes once — cheaper than a `mute_layer` per identifier, which
    /// would recompose on each. Canonicalizes each against the root layer and
    /// drops any that names the root (which cannot be muted); the spellings of
    /// one layer collapse onto its identity, so
    /// [`muted_layers`](Self::muted_layers) lists each muted layer once.
    pub(crate) fn set_muted_identifiers(&mut self, identifiers: impl IntoIterator<Item = String>) {
        let root_anchor = self.anchor_location(self.root).cloned();
        // Sorted, so the spelling a layer two of them name is reported under
        // is the same from open to open.
        let mut identifiers: Vec<String> = identifiers.into_iter().collect();
        identifiers.sort();
        for identifier in identifiers {
            let canonical = self.canonical_muted_id(&identifier, root_anchor.as_ref());
            let named = self.named_layer(&canonical, root_anchor.as_ref());
            if self.is_root(named) {
                continue;
            }
            match named {
                Some(id) => {
                    self.state.muted.entry(id).or_insert(canonical);
                }
                None if self.pending_of(&canonical, root_anchor.as_ref()).is_none() => {
                    self.state.pending_mutes.insert(canonical.clone(), canonical);
                }
                None => {}
            }
        }
        self.recompose_for_mute();
    }

    /// Whether the layer named by this identifier is muted, matching by
    /// canonical identifier anchored against the root layer (C++
    /// `PcpCache::IsLayerMuted`), so any spelling of one layer reads alike —
    /// including, for a loaded layer, its identifier and its real path (see
    /// [`id_of`](super::GraphState::id_of)).
    pub(crate) fn is_layer_muted(&self, identifier: &str) -> bool {
        self.has_muted_layers()
            && self
                .muted_identity(identifier, self.anchor_location(self.root))
                .is_some()
    }

    /// The muted-set entry the layer `path`, authored at `anchor`, names (see
    /// [`mute_keys`](Self::mute_keys)), or `None` when it names no muted
    /// layer.
    fn muted_identity(&self, path: &str, anchor: Option<&ResolvedPath>) -> Option<String> {
        let canonical = self.canonical_muted_id(path, anchor);
        self.mute_keys(&canonical, anchor)
            .iter()
            .find_map(|key| self.muted_entry(key))
    }

    /// The loaded layer a mute keyed `canonical`, anchored at `anchor`,
    /// names (see [`mute_keys`](Self::mute_keys)).
    fn named_layer(&self, canonical: &str, anchor: Option<&ResolvedPath>) -> Option<LayerId> {
        self.mute_keys(canonical, anchor).iter().find_map(|key| self.id_of(key))
    }

    /// The pending mute a mute keyed `canonical`, anchored at `anchor`, names
    /// (see [`mute_keys`](Self::mute_keys)), by the key it is kept under.
    fn pending_of(&self, canonical: &str, anchor: Option<&ResolvedPath>) -> Option<String> {
        self.mute_keys(canonical, anchor)
            .iter()
            .map(|key| self.pending_key(key))
            .find(|key| self.pending_mutes.contains_key(*key))
            .map(str::to_owned)
    }

    /// The identifiers a mute keyed `canonical`, anchored at `anchor`, names
    /// a layer by, in the order they are tried: `canonical`, and for a mute
    /// with no anchor, an anonymous root's, keyed by the path as spelled,
    /// the identifier the registry loads that spelling as, anchored where a
    /// path with no anchor is.
    fn mute_keys(&self, canonical: &str, anchor: Option<&ResolvedPath>) -> Vec<String> {
        let mut keys = vec![canonical.to_owned()];
        // TODO(perf): the identifier is derived again on every mute query of
        // an anonymous root's stage, a resolver call apiece; it is
        // fixed per spelling and could be kept beside the pending mute.
        if anchor.is_none() {
            let view = self.read_view();
            let loaded = sdf::absolute_path_with(
                self.registry.view(ar::ResolverContext::empty()),
                None,
                canonical,
                &mut sdf::HeldListing(view.store.packages()),
            );
            if loaded != canonical {
                keys.push(loaded);
            }
        }
        keys
    }

    /// What the graph has of the layer `identifier`, the canonical identifier
    /// a stack open derived, for the loaders. A muted layer contributes
    /// nothing, and the open leaves it out.
    pub(crate) fn presence(&self, identifier: &str) -> sdf::Presence {
        match self.id_of(identifier) {
            Some(id) if self.muted.contains_key(&id) => sdf::Presence::Excluded,
            // A layer held only for value clips joins composition through the
            // open.
            Some(id) if self.clip_only.contains(&id) => sdf::Presence::Absent,
            Some(_) => sdf::Presence::Held,
            None if self.pending_mutes.contains_key(self.pending_key(identifier)) => sdf::Presence::Excluded,
            None => sdf::Presence::Absent,
        }
    }

    /// The muted-set identifier the sublayer entry `asset_path`, authored in
    /// the layer anchored at `anchor`, names (see
    /// [`muted_identity`](Self::muted_identity); C++
    /// `Pcp_MutedLayers::IsLayerMuted`), or `None` when it names no muted
    /// layer. Unlike [`is_muted`](super::GraphState::is_muted), this matches
    /// before the layer is interned, so the on-demand loader can recognize a
    /// muted sublayer and skip opening it.
    pub(crate) fn muted_asset_id(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> Option<String> {
        if !self.has_muted_layers() {
            return None;
        }
        self.muted_identity(asset_path, anchor)
    }

    /// The layers of every composed stack — the effectively-present set the
    /// stage filters muted collection diagnostics against (see
    /// [`retain_contributing`](Self::retain_contributing)). Read from the
    /// composed stacks (muting has pruned their muted subtrees), so it is a
    /// pure function of the muted set and the live stacks. Like the rest of the
    /// lazily composed state, the set reflects the composition performed so
    /// far: reclamation removes an unreferenced stack's members, and
    /// recomposition re-derives them.
    fn effective_layers(&self) -> HashSet<LayerId> {
        self.stacks.member_layers()
    }

    /// Keeps only the collection diagnostics that still describe the composed
    /// state once muting is applied. The loader reports every load failure raw,
    /// unaware of muting, so a sublayer failure under a muted branch has to be
    /// filtered out here rather than discarded at load; unmuting restores it
    /// because the raw copy was never dropped.
    ///
    /// Whether anything can be suppressed is this graph's own knowledge — an
    /// unmuted stage suppresses nothing, and muting only ever reaches sublayer
    /// diagnostics — so the effective-layer set is built only once something in
    /// `diagnostics` could be affected by it.
    pub(crate) fn retain_contributing(&self, mut diagnostics: Diagnostics) -> Diagnostics {
        if !self.has_muted_layers() || !diagnostics.iter().any(|d| sublayer_source(d).is_some()) {
            return diagnostics;
        }
        let effective = self.effective_layers();
        diagnostics.retain(|diagnostic| self.sublayer_diagnostic_contributes(diagnostic, &effective));
        diagnostics
    }

    /// Whether one diagnostic survives the muting filter. A non-sublayer
    /// diagnostic always does. A missing or unreadable sublayer survives only
    /// when its referencing layer is `effective` (a member of some composed
    /// stack) and the sublayer it names is not itself muted; otherwise muting
    /// prunes it and the raw diagnostic is spurious. The `effective` set is a
    /// pure function of the muted set and the live stacks (see
    /// [`effective_layers`](Self::effective_layers)).
    fn sublayer_diagnostic_contributes(
        &self,
        diagnostic: &CompositionDiagnostic,
        effective: &HashSet<LayerId>,
    ) -> bool {
        let Some((asset_path, introduced_by)) = sublayer_source(diagnostic) else {
            return true;
        };
        let Some(referrer) = self.id_of(introduced_by) else {
            return true;
        };
        effective.contains(&referrer)
            && self
                .muted_asset_id(asset_path, self.anchor_location(Some(referrer)))
                .is_none()
    }

    /// The muted layers, each by the canonical identifier its mute asked for
    /// it by — sorted for a deterministic result. Each entry unmutes the
    /// layer it lists.
    pub(crate) fn muted_layers(&self) -> Vec<String> {
        let mut ids: Vec<String> = self
            .muted
            .values()
            .chain(self.pending_mutes.values())
            .cloned()
            .collect();
        ids.sort();
        ids
    }

    /// Refreshes every muting-dependent piece of graph state after the muted
    /// set changes: the sublayer stacks (rebuilding re-resolves the muted ids),
    /// the sublayer-cycle diagnostics (a cycle through a muted layer no longer
    /// composes), and the relocates, whose validation and conflict scopes both
    /// drop muted layers. Returns the layers whose cached relocate pairs
    /// changed (from [`recompute_relocates`](Self::recompute_relocates)).
    fn recompose_for_mute(&mut self) -> HashSet<LayerId> {
        // A mute toggles the muted set rather than the sublayer edges, so the
        // edge-diff scoping `build_sublayer_edges` uses does not apply;
        // re-resolve every instance (an unmuted layer rejoins stacks whose
        // members no longer list it, which a member-set scope would miss).
        // `rebuild_sublayer_stacks` refreshes the muted set and recomputes the
        // root's session-seeded members, so muting a session layer that
        // supplies a root `${VAR}` sublayer's variable re-resolves that
        // sublayer out of (or into, among interned layers) the root stack. The
        // vars deltas a mute can emit are discarded, and that costs neither
        // invalidation nor notice.
        //
        // Only a session-layer toggle can move any stack's composed *values*: a
        // stack's variables come from its own root layer overlaid by the
        // referrer's (`expr::stack_variables`), sublayers contribute none, and
        // a muted root still feeds its own — so `session_expression_variables`
        // is the single muting-sensitive input, and the stage root layer can
        // never be muted. `mute_fanout` answers such a toggle with the root
        // layer, which every prim composing against the root layer stack
        // retains, and `drop_index_victims` retires the prototypes those drops
        // touch. So the asset-path channel `Changes::apply` publishes for a
        // composed-variable move could name only indices the mute has already
        // dropped.
        let _ = self.rebuild_sublayer_stacks(None, &HashSet::new());
        self.recompute_cycle_diagnostics();
        self.recompute_relocates()
    }

    /// Moves every pending mute that now names a loaded layer into
    /// [`muted`](super::GraphState::muted), at the start of every stack
    /// rebuild, so a layer muted before it was loaded takes effect the moment a
    /// later edit interns it. The root is never present: its identifier is
    /// rejected before any entry is recorded (see [`is_root`](Self::is_root)).
    pub(super) fn resolve_muted_ids(&mut self) {
        if self.pending_mutes.is_empty() {
            return;
        }
        // A freed muted layer may join again under any spelling that named it.
        let aliases = self.freed_aliases.iter();
        let promoted: Vec<(String, LayerId)> = self
            .pending_mutes
            .keys()
            .map(|canonical| (canonical, canonical))
            .chain(aliases)
            .filter_map(|(spelling, key)| {
                let id = self.id_of(spelling)?;
                // A freed layer's other spelling promotes only the layer read
                // from the location its mute is kept under: the spelling may
                // name another file by now.
                (spelling == key || self.location(id) == key).then(|| (key.clone(), id))
            })
            .collect();
        // Sorted, so the spelling a layer two keys promote onto is reported
        // under is the same from run to run.
        let mut promoted = promoted;
        promoted.sort();
        for (canonical, id) in promoted {
            let Some(reported) = self.state.pending_mutes.remove(&canonical) else {
                continue;
            };
            // The layer read again answers to the names it was muted under,
            // so the spelling its mute is reported under unmutes it.
            let aliases: Vec<String> = self
                .freed_aliases
                .iter()
                .filter(|(_, key)| **key == canonical)
                .map(|(alias, _)| alias.clone())
                .collect();
            for alias in aliases {
                self.state.by_identifier.entry(alias).or_insert(id);
            }
            self.forget_aliases(&canonical);
            // A spelling another layer took meanwhile names that layer: the
            // mute is reported under this one's location.
            let reported = if self.id_of(&reported).is_some_and(|other| other != id) {
                self.location(id).to_owned()
            } else {
                reported
            };
            self.state.muted.entry(id).or_insert(reported);
        }
    }

    /// Whether `named`, the layer a mute names
    /// ([`named_layer`](Self::named_layer)), is the root layer, which cannot be
    /// muted ("would lead to empty layer stacks"). The single authority for
    /// rejecting a request to mute the root, regardless of the spelling the
    /// caller supplied.
    fn is_root(&self, named: Option<LayerId>) -> bool {
        self.root.is_some_and(|root| named == Some(root))
    }

    /// The canonical identifier a muted-layer path resolves to (C++
    /// `Pcp_MutedLayers::_GetCanonicalLayerId`): the identifier composition
    /// anchors the path to, the one its layer is interned under (see
    /// [`ensure_layer`](Self::ensure_layer)). With no `anchor`, an anonymous
    /// root's, the path keeps its spelling: an in-memory layer is interned
    /// under it, and the layer it loads as from the filesystem is found by
    /// [`named_layer`](Self::named_layer).
    ///
    /// C++ keys a mute by the resolver's identifier for the path instead,
    /// which for a path authored inside a package names a location beside
    /// the package file, so one mute there can match the layers several
    /// packaged layers name by one path. Keyed by the composition
    /// identifier, a mute names the one layer the path loads.
    ///
    /// `anchor` is the layer the path is anchored against: the root layer for
    /// the mute/unmute/query API, the arc's authoring layer for a
    /// reference/payload target. Keying the muted set on this makes two
    /// spellings of one layer collapse to a single entry and lets a
    /// not-yet-loaded target match the identifier it will be interned under.
    /// The result is a pure function of `(path, anchor)`, independent of which
    /// layers are currently loaded — so the same physical layer never keys
    /// under different strings by load order.
    ///
    /// The path is anchored by [`sdf::absolute_path_with`] over the package
    /// listings the store holds, as composition anchors.
    fn canonical_muted_id(&self, path: &str, anchor: Option<&ResolvedPath>) -> String {
        if anchor.is_none() {
            return path.to_string();
        }
        let view = self.read_view();
        sdf::absolute_path_with(
            self.registry.view(ar::ResolverContext::empty()),
            anchor,
            path,
            &mut sdf::HeldListing(view.store.packages()),
        )
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;
    use crate::pcp::layer_graph::Reclaim;
    use crate::pcp::layer_graph::tests::{chain_graph, edit_layer, expr_vars, set_expr_var};
    use crate::pcp::layer_stack::StackMarks;
    use crate::sdf::Path;

    /// Muting a sublayer drops it and its whole subtree from `sublayer_stack`
    /// and `root_layer_stack`; unmuting restores them.
    #[test]
    fn muted_excludes_subtree() {
        let mut graph = chain_graph();
        let root = graph.root_id().unwrap();
        let sub = graph.id_of("sub.usda").unwrap();
        let leaf = graph.id_of("leaf.usda").unwrap();

        let ids: Vec<LayerId> = graph.sublayer_stack(root).iter().map(|&(id, _)| id).collect();
        assert_eq!(ids, vec![root, sub, leaf]);
        assert_eq!(graph.root_layer_stack().len(), 3);

        assert!(graph.mute_layer("sub.usda".to_string()).is_some());
        let ids: Vec<LayerId> = graph.sublayer_stack(root).iter().map(|&(id, _)| id).collect();
        assert_eq!(ids, vec![root], "the muted sublayer and its subtree are pruned");
        assert_eq!(graph.root_layer_stack().len(), 1);

        assert!(graph.unmute_layer("sub.usda").is_some());
        let ids: Vec<LayerId> = graph.sublayer_stack(root).iter().map(|&(id, _)| id).collect();
        assert_eq!(ids, vec![root, sub, leaf], "unmuting restores the subtree");
    }

    /// Muting the root layer is rejected: `mute_layer` reports no change and
    /// the root stack is unchanged.
    #[test]
    fn muted_root_ignored() {
        let mut graph = chain_graph();
        assert!(
            graph.mute_layer("root.usda".to_string()).is_none(),
            "the root layer cannot be muted"
        );
        assert!(!graph.is_layer_muted("root.usda"));
        assert_eq!(graph.root_layer_stack().len(), 3);
    }

    /// Muting a layer in a sublayer cycle clears the cycle diagnostic, since
    /// the muted branch no longer composes; unmuting brings it back.
    #[test]
    fn muted_cycle_clears_error() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["a.usda"]);
        });
        let mut a = sdf::Layer::new_in_memory("a.usda");
        edit_layer(&mut a, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["b.usda"]);
        });
        let mut b = sdf::Layer::new_in_memory("b.usda");
        edit_layer(&mut b, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["a.usda"]);
        });
        let mut graph = LayerGraph::from_layers(vec![root, a, b], 0, sdf::LayerRegistry::default());
        assert!(!graph.errors().is_empty(), "the a → b → a sublayer cycle is reported");

        assert!(graph.mute_layer("b.usda".to_string()).is_some());
        assert!(
            graph.errors().is_empty(),
            "muting a layer in the cycle clears the diagnostic"
        );

        assert!(graph.unmute_layer("b.usda").is_some());
        assert!(!graph.errors().is_empty(), "unmuting restores the cycle diagnostic");
    }

    /// Muting a session layer that supplies a root `${VAR}` sublayer's variable
    /// re-resolves the root edges: the sublayer it selected drops, rather than
    /// the muted layer continuing to resolve it.
    #[test]
    fn mute_session_drops_sublayer() {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        set_expr_var(&mut session, "WHICH", "a");
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${WHICH}.usda"`"#]);
        });
        let a = sdf::Layer::new_in_memory("a.usda");
        let mut graph = LayerGraph::from_layers(vec![session, root, a], 1, sdf::LayerRegistry::default());
        let a_id = graph.id_of("a.usda").unwrap();
        let in_root = |g: &LayerGraph| g.root_layer_stack().iter().any(|&(id, _)| id == a_id);

        assert!(
            in_root(&graph),
            "the session's WHICH=a resolves the root sublayer to a.usda"
        );
        graph.mute_layer("session.usda".to_string());
        assert!(
            !in_root(&graph),
            "muting the session layer drops the variable, so the root sublayer no longer resolves"
        );
    }

    /// Every target stack is keyed by its variable source, even when the
    /// carried variables cannot change its members — here the target's only
    /// expression sublayer is muted. The two sources intern distinct instances
    /// with equal members, and each instance carries its own composed
    /// expression variables (the context an asset attribute inside the target
    /// evaluates against).
    #[test]
    fn muted_expr_sublayer_per_context() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut sa = sdf::Layer::new_in_memory("sa.usda");
        set_expr_var(&mut sa, "V", "a");
        let mut sb = sdf::Layer::new_in_memory("sb.usda");
        set_expr_var(&mut sb, "V", "b");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["muted_expr.usda"]);
        });
        let mut muted_expr = sdf::Layer::new_in_memory("muted_expr.usda");
        edit_layer(&mut muted_expr, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });

        let mut graph =
            LayerGraph::from_layers(vec![root, sa, sb, target, muted_expr], 0, sdf::LayerRegistry::default());
        graph.mute_layer("muted_expr.usda".to_string());
        let sa = graph.id_of("sa.usda").unwrap();
        let sb = graph.id_of("sb.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let sa_stack = graph.intern_external(sa, LayerStackId::ROOT).0;
        let sb_stack = graph.intern_external(sb, LayerStackId::ROOT).0;
        let ia = graph.intern_external(target, sa_stack).0;
        let ib = graph.intern_external(target, sb_stack).0;
        assert_ne!(ia, ib, "each source gets its own instance");
        assert_eq!(
            graph.layer_stack(ia),
            graph.layer_stack(ib),
            "the muted expression sublayer leaves both sources' members equal"
        );
        assert_eq!(
            graph.stack_variables(ia),
            &HashMap::from([("V".to_string(), Value::String("a".to_string()))]),
            "the instance carries its source's variables"
        );
        assert_eq!(
            graph.stack_variables(ib),
            &HashMap::from([("V".to_string(), Value::String("b".to_string()))]),
            "the instance carries its source's variables"
        );
    }

    /// An `expressionVariables` edit on a muted target root still refreshes the
    /// instance's stored composed set: the muted root's member set is empty
    /// (disjoint from every edit), so the rebuild filter must match the target
    /// root itself, not only the members.
    #[test]
    fn muted_target_root_edit() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        set_expr_var(&mut target, "V", "a");
        let mut graph = LayerGraph::from_layers(vec![root, target], 0, sdf::LayerRegistry::default());
        graph.mute_layer("target.usda".to_string());
        let target = graph.id_of("target.usda").unwrap();

        let id = graph.intern_external(target, LayerStackId::ROOT).0;
        assert!(graph.layer_stack(id).is_empty(), "the muted root empties the stack");
        assert_eq!(
            graph.stack_variables(id),
            &HashMap::from([("V".to_string(), Value::String("a".to_string()))]),
            "the muted root's own variables still compose the stored set"
        );

        graph
            .handle(target)
            .edit(|e| e.set_expression_variables(expr_vars("V", "b")))
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([target])));
        assert_eq!(
            graph.stack_variables(id),
            &HashMap::from([("V".to_string(), Value::String("b".to_string()))]),
            "the edit reaches the instance even though its member set is empty"
        );
    }

    /// A `${VAR}` sublayer selected by a reference target's own variable
    /// appears in the expression ancestry edges: the edge resolves against the
    /// target stack's composed variables (its root's own overlaid by the seed),
    /// so mute fanout can find the target root from the selected sublayer.
    #[test]
    fn target_own_var_ancestry_edge() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        set_expr_var(&mut target, "V", "sub");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let sub = sdf::Layer::new_in_memory("sub.usda");
        let graph = LayerGraph::from_layers(vec![root, target, sub], 0, sdf::LayerRegistry::default());
        let target = graph.id_of("target.usda").unwrap();
        let sub = graph.id_of("sub.usda").unwrap();

        let edges = graph.expression_ancestry_edges();
        assert!(
            edges.get(&target).is_some_and(|children| children.contains(&sub)),
            "the target's own V resolves the `${{V}}` ancestry edge: {edges:?}"
        );
    }

    /// A muted layer rooting a target stack stays while the stack lives, and
    /// leaves once a sweep retires the stack.
    #[test]
    fn muted_stack_root_kept() {
        let tmp = tempfile::tempdir().unwrap();
        let registry = sdf::LayerRegistry::default();
        let mut graph = LayerGraph::new(registry.clone());
        let mut open = |name: &str| {
            let path = tmp.path().join(name);
            fs::write(&path, b"#usda 1.0\n").unwrap();
            let handle = registry
                .find_or_open(path.to_str().unwrap(), None)
                .unwrap()
                .expect("the file resolves");
            graph.ensure_layer(handle.into()).0
        };
        let root = open("root.usda");
        // Sublayered by nothing, it roots an eager target stack.
        let target = open("target.usda");
        graph.finalize(0, Some(root));
        graph.mute_layer(graph.identifier(target).to_owned());
        assert!(graph.reclaim_due(Reclaim::Muted));
        let unused = graph
            .unused_layers(HashSet::new(), &HashSet::new(), &HashSet::new(), Reclaim::Muted)
            .unused;
        assert!(unused.is_empty(), "the stack's root stays: {unused:?}");
        graph.sweep_stacks(StackMarks::default());
        let unused = graph
            .unused_layers(HashSet::new(), &HashSet::new(), &HashSet::new(), Reclaim::Muted)
            .unused;
        assert_eq!(unused, HashSet::from([target]), "the swept stack's root leaves");
    }

    /// Relocate conflicts are scoped to the stack being composed. A layer that
    /// is weak in one stack can still contribute when referenced as its own
    /// stack.
    #[test]
    fn mute_keeps_relocate_scope() {
        let reloc = |id: &str, source: &str, target: &str| {
            let mut layer = sdf::Layer::new_in_memory(id);
            edit_layer(&mut layer, |e| {
                e.set_relocates(vec![(Path::new(source).unwrap(), Path::new(target).unwrap())])
                    .unwrap();
            });
            layer
        };
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut combo = sdf::Layer::new_in_memory("combo.usda");
        edit_layer(&mut combo, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["s1.usda", "s2.usda"]);
        });
        // s1 and s2 relocate different sources to the same target, conflicting
        // within combo's stack so both are dropped while combo is present.
        let s1 = reloc("s1.usda", "/W/A", "/W/C");
        let s2 = reloc("s2.usda", "/W/B", "/W/C");
        let mut graph = LayerGraph::from_layers(vec![root, combo, s1, s2], 0, sdf::LayerRegistry::default());
        let combo_id = graph.id_of("combo.usda").unwrap();
        let s1_id = graph.id_of("s1.usda").unwrap();
        let s2_id = graph.id_of("s2.usda").unwrap();
        // The sub-stack handles are minted on demand at the load barrier in
        // production; these direct relocate queries compose nothing, so mint
        // them via `intern_external` under the root context. The handles stay
        // valid across the mute below (the registry refreshes instances in
        // place).
        let combo_stack = graph.intern_external(combo_id, LayerStackId::ROOT).0;
        let s1_stack = graph.intern_external(s1_id, LayerStackId::ROOT).0;
        let s2_stack = graph.intern_external(s2_id, LayerStackId::ROOT).0;

        assert_eq!(
            graph.relocation_source(combo_stack, &Path::new("/W/C").unwrap()),
            None,
            "combo's stack drops the same-target relocates"
        );
        assert_eq!(
            graph.relocation_source(s1_stack, &Path::new("/W/C").unwrap()),
            Some(Path::new("/W/A").unwrap()),
            "s1's own stack keeps its authored relocate active"
        );

        let change = graph
            .mute_layer("combo.usda".to_string())
            .expect("muting combo changed the set");
        assert_eq!(
            change.stacks,
            BTreeSet::from([combo_stack]),
            "muting combo affects only stacks that include combo"
        );
        assert_eq!(
            graph.relocation_source(s2_stack, &Path::new("/W/C").unwrap()),
            Some(Path::new("/W/B").unwrap()),
            "s2's own stack keeps its authored relocate active"
        );

        // Muting s1 alone ends the conflict within combo's stack, and
        // unmuting it brings the conflict back.
        graph
            .unmute_layer("combo.usda")
            .expect("unmuting combo changed the set");
        for (muted, source) in [(true, Some("/W/B")), (false, None)] {
            match muted {
                true => graph.mute_layer("s1.usda".to_string()),
                false => graph.unmute_layer("s1.usda"),
            }
            .expect("toggling s1 changed the set");
            assert_eq!(
                graph.relocation_source(combo_stack, &Path::new("/W/C").unwrap()),
                source.map(|source| Path::new(source).unwrap()),
                "s1 muted: {muted}"
            );
        }
    }
}
