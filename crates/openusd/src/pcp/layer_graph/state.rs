//! What composition reads of a [`LayerGraph`]: the [`GraphState`] it
//! derefs to.

use std::collections::{HashMap, HashSet};
use std::ops::Deref;
use std::sync::Arc;

use crate::ar::{self, ResolvedPath};
use crate::sdf::{self, LayerOffset, Path, RelocateList};
use crate::vt::Value;

use crate::pcp::CompositionDiagnostic;
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::layer_stack::{LayerStackId, LayerStackRegistry, VarsSource};
use crate::pcp::mapping::MapFunction;
use crate::pcp::relocates::{analyze_relocate_occurrences, chain_through_relocates};

use super::sublayers::SublayerState;
use super::{ExternalStack, LayerGraph, LayerId, LayerNode, LoadFailure, StackIdentity};

/// What composition reads of a [`LayerGraph`]: the layers' sublayer DAG and
/// the layer stacks, with no hold on a layer. It is `Send + Sync`, so builds
/// on several threads share one.
pub(crate) struct GraphState {
    /// Every layer, keyed by id.
    pub(super) nodes: HashMap<LayerId, LayerNode>,
    /// How many of the [`nodes`](Self::nodes) have each identifier: two
    /// layers read under two resolver contexts may share one, and a spelling
    /// of a layer that leaves is still in use while another holds it.
    pub(super) identifiers: HashMap<String, u32>,
    /// The node of each store slot the graph holds. A layer joining again
    /// under another spelling collapses onto its node. Two layers sharing an
    /// identifier, read under two resolver contexts, are two slots and two
    /// nodes, as C++ `PcpLayerStack` tells layers apart by handle.
    pub(super) by_slot: HashMap<sdf::SlotKey, LayerId>,
    /// `name → id`: the spellings composition asks for a layer by. A load's
    /// requested spelling names the layer it loaded, and the layer's own
    /// identifier names it unless the registry finds another layer by that
    /// identifier under the stage's resolver context. A layer asked for by
    /// another spelling takes its identifier only where the registry finds it
    /// by it: a layer another context read is reached by its location.
    pub(super) by_identifier: HashMap<String, LayerId>,
    /// `real path → id` for every layer read from a location (C++
    /// `Sdf_LayerRegistry`'s by-real-path index, consulted by
    /// `SdfLayer::Find` after the identifier): a layer found through a
    /// resolver search directory keeps the search path as its identifier and
    /// also answers to the spelling its file has. One location names one
    /// layer: this is the exact index [`id_at`](GraphState::id_at) reads.
    pub(super) by_real_path: HashMap<String, LayerId>,
    /// All layer ids in the order composition opened them, which depends on
    /// how many threads composed; [`listed_ids`](LayerGraph::listed_ids)
    /// orders them independently of it. The first
    /// [`session_layer_count`](Self::session_layer_count) entries are the
    /// session layers collected at open, in strength order; the session root
    /// is `order[0]`. Root-stack membership derives from a sublayer walk
    /// rooted there, not from this prefix, so a session sublayer loaded at
    /// runtime composes without joining it.
    pub(super) order: Vec<LayerId>,
    /// Number of open-time session layers at the front of
    /// [`order`](Self::order).
    pub(super) session_layer_count: usize,
    /// The root layer's id (the first non-session layer), if any.
    pub(super) root: Option<LayerId>,
    /// The muted layers that are loaded, by id — the muted set proper, excluded
    /// when materializing the stacks (C++ `PcpLayerStack::_BuildLayerStack`). A
    /// muted layer and its whole sublayer subtree are pruned from every stack,
    /// and a layer reclamation frees them; one freed stays muted through
    /// [`pending_mutes`](Self::pending_mutes). Keyed by identity, so every
    /// spelling of one layer — its identifier, or the real path of one found
    /// through a search directory — mutes, unmutes and reads as the same entry.
    /// Each maps to the spelling [`muted_layers`](LayerGraph::muted_layers)
    /// reports it under: the canonical identifier the mute asked for it by (C++
    /// `Pcp_MutedLayers` keeps the request), or the spelling of the pending
    /// mute it took over. Never holds the root layer, which cannot be muted
    /// ("would lead to empty layer stacks"). Empty by default, leaving
    /// composition unchanged.
    pub(super) muted: HashMap<LayerId, String>,
    /// Canonical identifiers muted while no loaded layer answers to them (C++
    /// `Pcp_MutedLayers` keeps every request as a string; here a request that
    /// names a loaded layer goes straight into [`muted`](Self::muted)). A path
    /// is reduced to this canonical form by
    /// [`canonical_muted_id`](LayerGraph::canonical_muted_id), anchored against
    /// the root layer, so a not-yet-loaded reference/payload target matches the
    /// identifier it will be interned under, and the entry moves to `muted` the
    /// moment such a layer is interned
    /// ([`resolve_muted_ids`](LayerGraph::resolve_muted_ids)). A muted layer
    /// that left the graph is pending under its location. Each key maps to
    /// the spelling [`muted_layers`](LayerGraph::muted_layers) reports it
    /// under: the key itself, or the spelling a layer that left was reported
    /// under.
    pub(super) pending_mutes: HashMap<String, String>,
    /// Every other spelling of each muted layer that left the graph, the
    /// names the graph knew it by and its real path, to the location its
    /// mute is kept under in [`pending_mutes`](Self::pending_mutes), so each
    /// still reads as the same mute.
    pub(super) freed_aliases: HashMap<String, String>,
    /// Whether any node keeps structurally valid authored relocates. The
    /// indexer reads this to gate its relocate passes without rescanning.
    pub(super) has_relocates: bool,
    /// The diagnostics this graph owns outright — see [`GraphDiagnostics`].
    /// The per-stack sublayer buckets are not here: they belong to
    /// [`SublayerState`], which replaces a stack's diagnostics and its pending
    /// demands together.
    pub(super) diagnostics: GraphDiagnostics,
    /// The registry's resolver, which anchors relative asset paths (its
    /// [`identity`](crate::ar::Resolver::identity) is the resolver component
    /// of a stack's
    /// [`LayerStackIdentifier`](super::LayerStackIdentifier)).
    pub(super) resolver: Arc<dyn ar::Resolver>,
    /// Anchored asset paths whose on-demand open failed, each mapped to what
    /// went wrong ([`LoadFailure`]). Consulted at the reference/payload demand
    /// point so a target that cannot be opened is reported
    /// [`MalformedLayer`](CompositionDiagnostic::MalformedLayer) once (with the
    /// arc's site context and the failure's reason) rather than re-demanded
    /// every pass — without it the demanding prim's index would never cache —
    /// and at sublayer-demand derivation
    /// ([`file_stack_discoveries`](LayerGraph::file_stack_discoveries)), which
    /// regenerates a failed entry's per-referrer diagnostic instead of a
    /// demand. Written only at the stage's load barrier through `&mut self`;
    /// read during composition, and cleared when an edit changes the layers so
    /// a now-readable asset is retried.
    pub(super) failed_loads: HashMap<String, LoadFailure>,
    /// Every composed layer stack against this graph — the stage root stack,
    /// plus each reference/payload target's stack under whatever variable
    /// sources have reached it (see [`LayerStackRegistry`]). The graph composes
    /// a stack's members (it owns the layers) through
    /// [`build_stack_members`](LayerGraph::build_stack_members) and hands them
    /// to the registry, which owns the storage and interning. A
    /// [`LayerStackId`] is an index into it.
    pub(super) stacks: LayerStackRegistry,
    /// The sublayer-resolution subsystem: what the `subLayers` walks derive and
    /// carry beyond the composed edges themselves (see [`SublayerState`]).
    pub(super) sublayers: SublayerState,
    /// The sublayer-DAG-root stacks minted once at finalize
    /// ([`mint_eager_target_stacks`](LayerGraph::mint_eager_target_stacks)),
    /// permanently marked in every sweep: their layers stay open for the
    /// graph's life and nothing else re-mints them.
    pub(super) eager_stacks: Vec<LayerStackId>,
    /// The layers the graph holds only for value clips, which take no part in
    /// composition: no stack holds one, its `subLayers` are not resolved, and
    /// its relocates are neither validated nor reported. A layer joins this set
    /// when a clip opens it ([`join_clip`](LayerGraph::join_clip)) or when a
    /// reclaim finds composition no longer uses it while a clip set reads it
    /// ([`remove_layers`](LayerGraph::remove_layers)). It leaves when a
    /// composition join reaches it
    /// ([`ensure_layer`](LayerGraph::ensure_layer)), which wires it like a
    /// layer newly loaded, or when it leaves the graph.
    pub(super) clip_only: HashSet<LayerId>,
}

/// The diagnostic buckets a [`LayerGraph`] replaces on its own rebuilds.
///
/// Two buckets rather than one because they refresh independently: an edge
/// rebuild replaces the cycles, a relocate recompute replaces the relocates,
/// and a relocate-only edit must not disturb the other. Sublayer diagnostics
/// are absent by the same reasoning — theirs is a *per-stack* lifetime that
/// [`SublayerState`] refreshes alongside that stack's pending demands.
#[derive(Debug, Default)]
pub(super) struct GraphDiagnostics {
    /// Sublayer cycles reachable from the root layer, replaced wholesale by
    /// [`build_sublayer_edges`](LayerGraph::build_sublayer_edges) on every edge
    /// rebuild so a fixed cycle stops being reported.
    pub(super) cycles: Diagnostics,
    /// Validated-relocate diagnostics, replaced wholesale by
    /// [`recompute_relocates`](LayerGraph::recompute_relocates) on every
    /// relocate rebuild.
    pub(super) relocates: Diagnostics,
}

impl GraphDiagnostics {
    /// Both buckets, cycles first. A cycle is why a relocate went unvalidated
    /// far more often than the reverse, so it reads first.
    pub(super) fn iter(&self) -> impl Iterator<Item = &CompositionDiagnostic> {
        self.cycles.iter().chain(&self.relocates)
    }
}

impl GraphState {
    /// The location that anchors the relative asset paths authored in the layer
    /// `anchor`: its resolved real path, recorded when the loader opened it.
    /// Returns `None` when there is no anchor layer or it is anonymous (no
    /// resolvable location, C++ `SdfLayer::GetRealPath` is empty).
    pub(crate) fn anchor_location(&self, anchor: Option<LayerId>) -> Option<&ResolvedPath> {
        self.nodes[&anchor?].anchor.as_ref()
    }

    /// The root layer's id (the first non-session layer), if any.
    pub(crate) fn root_id(&self) -> Option<LayerId> {
        self.root
    }

    /// The layers stage metadata resolves from, strongest first: the session
    /// root unless it is muted, then the root layer, which is never muted
    /// (C++ `_ComposePseudoRootMetadataImpl`). A session sublayer holds no
    /// stage metadata.
    pub(crate) fn stage_metadata_layers(&self) -> impl Iterator<Item = LayerId> + '_ {
        self.session_layers()
            .first()
            .copied()
            .into_iter()
            .chain(self.root_id())
            .filter(|&id| !self.is_muted(id))
    }

    /// The open-time session-layer ids in strength order; the session root is
    /// first. The session region's composed membership is a sublayer walk from
    /// that root (see `rebuild_sublayer_stacks`), so a session sublayer loaded
    /// at runtime is a root-stack member without appearing here.
    pub(crate) fn session_layers(&self) -> &[LayerId] {
        &self.order[..self.session_layer_count]
    }

    /// Whether the layer with this id is muted, i.e. excluded from every stack.
    /// A muted layer contributes nothing to composition — not its opinions, its
    /// stage metadata, or its diagnostics.
    pub(crate) fn is_muted(&self, id: LayerId) -> bool {
        self.muted.contains_key(&id)
    }

    /// Resolves a [`LayerStackId`] back to its members (the
    /// `(layer id, effective offset)` pairs in strength order) from the
    /// registry. Empty for a stack whose root is unknown or muted.
    pub(crate) fn layer_stack(&self, id: LayerStackId) -> &[(LayerId, LayerOffset)] {
        self.stacks.members(id)
    }

    /// Whether any layer keeps structurally valid authored relocates.
    pub(crate) fn has_relocates(&self) -> bool {
        self.has_relocates
    }

    /// The strongest (representative) layer of the stack `id` — its
    /// [`layer_stack`](Self::layer_stack)'s first member — or
    /// [`LayerId::INVALID`] when the stack is empty (an unknown or muted root).
    pub(crate) fn layer_stack_root(&self, id: LayerStackId) -> LayerId {
        self.stacks.members(id).first().map_or(LayerId::INVALID, |&(li, _)| li)
    }

    /// Identifier of the strongest layer in `ambient` that authors a relocate
    /// whose SOURCE is `source`, or `None`.
    pub(crate) fn relocation_source_layer(&self, ambient: LayerStackId, source: &Path) -> Option<&str> {
        self.incremental_relocate_entries(ambient)
            .into_iter()
            .find_map(|(relocate_source, _, layer)| (relocate_source == *source).then(|| self.identifier(layer)))
    }

    /// The identifier of the layer with the given id. Panics if unknown.
    pub(crate) fn identifier(&self, id: LayerId) -> &str {
        self.nodes[&id].identifier.as_str()
    }

    /// The composed expression variables of the layer stack `id` (C++
    /// `PcpExpressionVariables`, stored on the stack like C++
    /// `PcpLayerStack::GetExpressionVariables`): its root layer's own
    /// `expressionVariables` overlaid by the inherited overrides — the arc's
    /// seed for a target, the session root's own for the stage root stack. This
    /// is the single set the stack's `${VAR}` sublayer paths, reference/payload
    /// asset paths, and value-time asset attributes all resolve against; a
    /// sublayer of the root contributes nothing. The same value the stack's
    /// members were resolved with
    /// ([`build_stack_members`](LayerGraph::build_stack_members)), so
    /// membership and asset-path resolution never diverge. Panics on an
    /// unminted handle — composition only reads stacks the graph has built.
    pub(crate) fn stack_variables(&self, id: LayerStackId) -> &HashMap<String, Value> {
        self.stacks.expression_variables(id)
    }

    /// Whether `stack` resolves to a member set containing `layer` — the test
    /// both the dependency registration walk and its lookup apply to decide
    /// whether a node's site belongs to an edited layer.
    pub(crate) fn stack_contains(&self, stack: LayerStackId, layer: LayerId) -> bool {
        self.stacks
            .member_set(stack)
            .is_some_and(|members| members.contains(&layer))
    }

    /// The relocation source for `target` if a layer in `ambient` relocates a
    /// prim onto it (C++ `GetIncrementalRelocatesTargetToSource`). The
    /// strongest layer wins a collision; a deletion relocate has no target and
    /// is skipped.
    pub(crate) fn relocation_source(&self, ambient: LayerStackId, target: &Path) -> Option<Path> {
        self.incremental_relocate_entries(ambient)
            .into_iter()
            .find_map(|(source, relocate_target, _)| {
                (!relocate_target.is_empty() && relocate_target == *target).then_some(source)
            })
    }

    /// The relocation [`MapFunction`] applying at `path` in the layer stack
    /// `ambient` (C++ `PcpLayerStack::GetExpressionForRelocatesAtPath`): every
    /// relocate whose source lies at or below `path`, chained, plus the
    /// `(/, /)` identity catch-all. `None` when no relocate affects `path`.
    /// `exclude_source` drops the relocate whose source is exactly that path.
    pub(crate) fn relocates_expression_at(
        &self,
        ambient: LayerStackId,
        path: &Path,
        exclude_source: Option<&Path>,
    ) -> Option<MapFunction> {
        let mut pairs: Vec<(Path, Path)> = self
            .combined_relocates(ambient)
            .into_iter()
            .filter(|(source, target)| !target.is_empty() && source.has_prefix(path) && Some(source) != exclude_source)
            .collect();
        if pairs.is_empty() {
            return None;
        }
        pairs.push((Path::abs_root(), Path::abs_root()));
        Some(MapFunction::new(pairs))
    }

    /// The muted-set entry the reference or payload target `identifier`
    /// names, or `None` when it names no muted layer. `identifier` is the
    /// target as composition anchored it against the arc's authoring layer,
    /// the one a build looks the target up under, so the mute matches the
    /// layer the arc would load (C++ `_EvalRefOrPayloadArcs` checks the
    /// authoring `srcLayer`).
    ///
    /// The entry is the one an unmute toggles, so a target not yet loaded
    /// records it as the trace an unmute fans out through.
    pub(crate) fn muted_target(&self, identifier: &str) -> Option<String> {
        if !self.has_muted_layers() {
            return None;
        }
        self.muted_entry(identifier)
    }

    /// What a prior on-demand open of `asset_path` recorded as its failure, or
    /// `None` if it never failed.
    pub(crate) fn load_failure(&self, asset_path: &str) -> Option<&LoadFailure> {
        self.failed_loads.get(asset_path)
    }

    /// Whether a layer in `ambient` authors a relocate whose SOURCE is `source`
    /// (the salted-earth prohibition test). Includes deletion relocates.
    pub(crate) fn is_relocation_source(&self, ambient: LayerStackId, source: &Path) -> bool {
        self.relocation_source_layer(ambient, source).is_some()
    }

    /// The id of the layer interned under exactly `identifier` (the canonical,
    /// resolver-produced form), or failing that the layer whose resolved real
    /// path is `identifier`, or `None` (C++ `SdfLayer::Find`: by identifier,
    /// then by real path). An authored relative path must be anchored to its
    /// canonical identifier first (see
    /// [`find_relative`](LayerGraph::find_relative)); this is the registry
    /// lookup the anchored path then resolves through, and the authoring
    /// surface keys a layer this way. The real-path alias is what lets a layer
    /// found through a search directory — interned under the search path — be
    /// named by the file it resolved to.
    pub(crate) fn id_of(&self, identifier: &str) -> Option<LayerId> {
        self.by_identifier
            .get(identifier)
            .or_else(|| self.by_real_path.get(identifier))
            .copied()
    }

    /// The location of the layer `id`, which tells it apart from every other
    /// layer the graph holds: where it was read from, or the identifier of a
    /// layer read from no asset, as its handle's
    /// [`location`](sdf::LayerHandle::location) reads. Two layers sharing an
    /// identifier, read under two resolver contexts, have two locations.
    pub(crate) fn location(&self, id: LayerId) -> &str {
        let node = &self.nodes[&id];
        node.anchor.as_ref().map_or(&node.identifier, ResolvedPath::as_str)
    }

    /// The layer `id` named by value, by its identifier and its
    /// [`location`](Self::location), or `None` when the graph does not hold
    /// it.
    pub(crate) fn layer_key(&self, id: LayerId) -> Option<sdf::LayerKey> {
        let node = self.nodes.get(&id)?;
        Some(sdf::LayerKey {
            identifier: node.identifier.clone(),
            location: node
                .anchor
                .as_ref()
                .map_or(node.identifier.as_str(), ResolvedPath::as_str)
                .to_owned(),
        })
    }

    /// The layer at `location` ([`location`](Self::location)), or `None`.
    /// A name another layer answers to does not stand in for it.
    pub(crate) fn id_at(&self, location: &str) -> Option<LayerId> {
        self.by_real_path
            .get(location)
            .or_else(|| {
                self.by_identifier
                    .get(location)
                    .filter(|id| self.nodes[id].anchor.is_none())
            })
            .copied()
    }

    /// The layer stack a reference/payload arc to external `root` should
    /// compose against, given the arc-carrying stack `context`. Every target
    /// stack is keyed by the source of the arc-carrying stack's composed
    /// expression variables (C++ `primIndex.cpp` builds the target identifier
    /// from `GetExpressionVariables().GetSource()`), so this is a plain
    /// `(root, source)` lookup on its interned id. Read-only: the indexer runs
    /// against `&LayerGraph` and cannot mint, so a not-yet-built stack returns
    /// [`ExternalStack::Demand`] for the load barrier to resolve through
    /// [`intern_external`](LayerGraph::intern_external).
    pub(crate) fn external_stack_id(&self, root: LayerId, context: LayerStackId) -> ExternalStack {
        self.resolve_target_stack(root, self.stacks.vars_source(context))
    }

    /// The layer `identifier` names, as [`id_of`](Self::id_of), when it takes
    /// part in composition. A layer the graph holds only for value clips
    /// ([`clip_only`](Self::clip_only)) answers to `id_of` alone, so an arc or
    /// sublayer entry naming it loads it as any unloaded layer, which joins it
    /// to composition.
    pub(crate) fn composing_id(&self, identifier: &str) -> Option<LayerId> {
        self.id_of(identifier).filter(|id| !self.clip_only.contains(id))
    }

    /// Chains the per-layer authored relocates of `ambient` into a single
    /// source→target map (C++ `GetRelocatesSourceToTarget`): a target that is
    /// itself a relocation source follows on to the final target, and a
    /// relocate authored *under* another's target contributes a combined
    /// pre-relocation-source → final-target pair so a single map application
    /// reaches the final location through nested relocates.
    pub(crate) fn combined_relocates(&self, ambient: LayerStackId) -> RelocateList {
        let mut pairs: RelocateList = self
            .incremental_relocate_entries(ambient)
            .into_iter()
            .map(|(source, target, _)| (source, target))
            .collect();
        let snapshot = pairs.clone();
        for (source, target) in pairs.iter_mut() {
            if target.is_empty() {
                continue;
            }
            *target = chain_through_relocates(target, &snapshot, Some(source));
        }

        // Nested relocates: a relocate `s2 → t2` whose source `s2` lies under
        // another's target `t1` (from `s1 → t1`) means content moved to `t1` is
        // moved on. Express that as a pair from the pre-relocation source
        // (`s1` + the suffix of `s2` below `t1`) straight to `t2`, so one map
        // application covers the whole chain. Iterated to a fixpoint over
        // chains of any depth; bounded by the relocate count.
        // TODO(perf): this is O(relocates⁴) with the linear `.any` membership
        // scans (a `sdf::PathSet` of seen sources would cut it); relocate
        // counts are tiny in practice, and the per-ambient cache TODO at
        // `IndexCache::compose_property_paths` would amortize it away.
        for _ in 0..pairs.len() {
            let mut added: Vec<(Path, Path)> = Vec::new();
            for (s1, t1) in &pairs {
                if t1.is_empty() {
                    continue;
                }
                for (s2, t2) in &pairs {
                    if s2 == s1 {
                        continue;
                    }
                    let Some(combined) = s2.replace_prefix(t1, s1) else {
                        continue;
                    };
                    // `combined == s2` is already excluded by the `pairs`
                    // membership check (`s2` is in `pairs`).
                    if !pairs.iter().any(|(s, _)| *s == combined) && !added.iter().any(|(s, _)| *s == combined) {
                        added.push((combined, t2.clone()));
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            pairs.extend(added);
        }
        pairs
    }

    /// Whether any layer is muted at all. A cheap gate so the per-arc mute
    /// check skips its anchoring work on the common unmuted stage.
    pub(crate) fn has_muted_layers(&self) -> bool {
        !self.muted.is_empty() || !self.pending_mutes.is_empty()
    }

    /// The stack-effective relocates of `ambient`, strongest layer first, after
    /// duplicate-source and conflict dropping (C++ `GetIncrementalRelocates*`).
    /// Not chained.
    fn incremental_relocate_entries(&self, ambient: LayerStackId) -> Vec<(Path, Path, LayerId)> {
        let mut entries: Vec<(Path, Path, LayerId)> = Vec::new();
        for &(layer, _) in self.layer_stack(ambient).iter() {
            let Some(node) = self.nodes.get(&layer) else {
                continue;
            };
            for (source, target) in &node.relocates {
                entries.push((source.clone(), target.clone(), layer));
            }
        }
        let pairs: RelocateList = entries
            .iter()
            .map(|(source, target, _)| (source.clone(), target.clone()))
            .collect();
        let status = analyze_relocate_occurrences(&pairs);
        entries
            .into_iter()
            .zip(status)
            .filter_map(|(entry, status)| status.is_active().then_some(entry))
            .collect()
    }

    /// The key under which the layer with canonical identifier `canonical`
    /// is muted — a loaded layer's location, or the pending key of one not
    /// loaded — or `None` when it is not muted. The identifier and real-path
    /// spellings of a loaded layer (see [`id_of`](Self::id_of)) read alike.
    pub(super) fn muted_entry(&self, canonical: &str) -> Option<String> {
        let loaded = self.id_of(canonical).filter(|id| self.muted.contains_key(id));
        let pending = self.pending_key(canonical);
        loaded
            .map(|id| self.identity(id))
            .or_else(|| self.pending_mutes.contains_key(pending).then(|| pending.to_string()))
    }

    /// The `(root, source)` resolve policy shared by the read path
    /// ([`external_stack_id`](Self::external_stack_id)) and the mint path
    /// ([`intern_target_stack`](LayerGraph::intern_target_stack)): collapse to
    /// the root stack when the identity is the root stack's own
    /// ([`collapses_to_root`](Self::collapses_to_root)), else the interned
    /// `(root, source)` instance, else [`ExternalStack::Demand`]. A key whose
    /// instance a sweep reclaimed simply misses the lookup, so it demands and
    /// re-mints like a key never composed — `${VAR}`-selected sublayers
    /// reopened by the barrier and all.
    pub(super) fn resolve_target_stack(&self, root: LayerId, source: VarsSource) -> ExternalStack {
        if self.collapses_to_root(root, source) {
            return ExternalStack::Ready(LayerStackId::ROOT);
        }
        match self.stacks.lookup_target(root, source) {
            Some(id) => ExternalStack::Ready(id),
            None => ExternalStack::Demand,
        }
    }

    /// Whether an arc to `root` under the variable source `source` composes
    /// against the stage root stack itself — pure key equality with the root
    /// stack's identity (C++ `PcpLayerStackIdentifier` with the root's null
    /// override source): the target is the stage root layer, no session layers
    /// separate the two, and the variables' source is the root. A carried
    /// [`VarsSource::Instance`] — a back-reference through a stack that
    /// authored its own variables — instead mints a contextual instance rooted
    /// at the stage root layer, keeping the outer variables in force.
    fn collapses_to_root(&self, root: LayerId, source: VarsSource) -> bool {
        self.session_layer_count == 0 && self.root == Some(root) && source == VarsSource::Root
    }

    /// The key a loaded layer is muted under, which stays its key once it
    /// leaves the graph: its [`location`](Self::location). A mute of one of
    /// two layers sharing an identifier stays on that layer.
    pub(super) fn identity(&self, id: LayerId) -> String {
        self.location(id).to_owned()
    }

    /// The spelling the loaded layer `id` is reported under, which names it
    /// again: its identifier, or its location where the identifier names
    /// another layer or none.
    /// The key a pending mute of `canonical` is kept under: the identifier a
    /// freed muted layer's other spelling stands for, or `canonical` itself.
    pub(super) fn pending_key<'a>(&'a self, canonical: &'a str) -> &'a str {
        self.freed_aliases.get(canonical).map_or(canonical, String::as_str)
    }

    /// All layer ids in collection order (session layers first).
    pub(crate) fn all_ids(&self) -> &[LayerId] {
        &self.order
    }

    /// Read-only access to a layer node.
    pub(crate) fn get(&self, id: LayerId) -> Option<&LayerNode> {
        self.nodes.get(&id)
    }

    /// The value identity of the stack `id`, for capture into an arc-based edit
    /// target: the root stack as [`StackIdentity::Root`], a target stack as its
    /// root layer plus its variable source chain's root layers, walked
    /// key source by key source down to the root stack and reversed to
    /// outermost-first.
    pub(crate) fn stack_identity(&self, id: LayerStackId) -> StackIdentity {
        let Some((root, mut source)) = self.stacks.target_key(id) else {
            return StackIdentity::Root;
        };
        let mut chain = Vec::new();
        while let VarsSource::Instance(referent) = source {
            let (referent_root, next) = self
                .stacks
                .target_key(referent)
                .expect("a canonical source referent is a target stack");
            chain.push(referent_root);
            source = next;
        }
        chain.reverse();
        StackIdentity::Target {
            root: self.layer_key(root).expect("a stack root is in the graph"),
            source_chain: chain
                .into_iter()
                .map(|id| self.layer_key(id).expect("a source root is in the graph"))
                .collect(),
        }
    }

    /// The composed stacks `layer` is a member of, in id order (C++
    /// `Pcp_LayerStackRegistry::FindAllUsingLayer`). A change to `layer`
    /// reaches the dependencies registered against these stacks.
    pub(crate) fn stacks_using(&self, layer: LayerId) -> impl Iterator<Item = LayerStackId> + '_ {
        self.stacks.stacks_using(layer)
    }

    /// Maps a sequence of layer ids to their identifiers, in order.
    pub(crate) fn identifiers_of(&self, ids: impl IntoIterator<Item = LayerId>) -> Vec<String> {
        ids.into_iter().map(|id| self.identifier(id).to_string()).collect()
    }
}

impl Deref for LayerGraph {
    type Target = GraphState;

    fn deref(&self) -> &GraphState {
        &self.state
    }
}
