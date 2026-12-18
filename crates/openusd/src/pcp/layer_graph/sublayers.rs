//! Sublayer resolution: the edges a layer's `subLayers` metadata derives,
//! the composed stacks over them, and the demands and diagnostics they
//! record.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem;
use std::rc::Rc;

use crate::ar;
use crate::sdf::schema::FieldKey;
use crate::sdf::{self, LayerOffset, Path, expr};
use crate::vt::Value;

use crate::pcp::compose_site::{EvaluatedExpression, evaluate_expression};
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::layer_stack::{ExprVarId, LayerStackId, StackMarks, StackVarsDelta, VarsSource};
use crate::pcp::{CompositionDiagnostic, ExpressionContext};

use super::{LayerGraph, LayerId, LayerNode, LoadFailure, StackIdentity, SublayerEdges, maintenance_read};

/// The [`LayerGraph`]'s sublayer-resolution subsystem: everything the
/// `subLayers` walks derive beyond the composed edges themselves — the shared
/// path-resolution memo, the context-free misses, the pending load demands,
/// and the per-stack diagnostics. One invariant ties the mutable pieces
/// together: a stack's re-resolution supersedes its earlier discoveries
/// ([`replace_stack`](Self::replace_stack)), so demands and diagnostics always
/// reflect each stack's latest rebuild.
#[derive(Default)]
pub(super) struct SublayerState {
    /// Whether any node authors an expression-valued (`${VAR}`) `subLayers`
    /// entry. A false value lets [`LayerGraph::has_expr_sublayer`]
    /// short-circuit to `false` for the overwhelmingly common stage with no
    /// expression sublayers, so `LayerGraph::build_stack_members` never scans a
    /// stack for them. Recomputed with the per-node flags by
    /// `LayerGraph::recompute_expr_sublayer_flags`.
    pub(super) any_expr: bool,
    /// Memoized sublayer-path resolution,
    /// `parent layer → (authored sub-path → resolved identifier)`, keyed by the
    /// entry's authored spelling (`./x` and `x` are different entries: the
    /// resolver anchors the first and treats the second as a search path).
    /// `LayerGraph::resolve_edges` anchors each relative `subLayers` entry
    /// against its parent through the resolver, which looks a search path up
    /// on the filesystem, and re-runs the whole walk on every
    /// `LayerGraph::build_sublayer_edges`, i.e. every `subLayers` edit. Only a stable identifier is memoized — an
    /// absolute one naming an interned layer — so it is computed once and
    /// reused, and looked up live with [`id_of`](super::GraphState::id_of),
    /// which misses once the layer leaves the graph. A search-path or
    /// unresolved entry is never memoized: its identifier follows the
    /// filesystem beside its parent, so `LayerGraph::resolve_sublayer` derives
    /// it afresh on every rebuild, as C++ `_BuildLayerStack` derives every
    /// entry.
    resolution: HashMap<LayerId, HashMap<String, String>>,
    /// Sublayer entries that resolved to no loaded layer under the empty
    /// context, keyed by the authoring parent — the table a stack on the
    /// context-free `collect_plain` fast path consults to record load demands
    /// without re-decoding `subLayers` (its edges are exactly the context-free
    /// ones). Replaced by [`set_plain_misses`](Self::set_plain_misses) for the
    /// parents each edge build re-resolves; a stack with an expression
    /// sublayer records its unresolved entries directly from its contextual
    /// re-resolution instead.
    // TODO(perf): a permanently missing literal keeps this table non-empty, so
    // every plain-stack rebuild re-scans its members to regenerate the
    // diagnostic; a per-parent presence flag on `LayerNode` would shortcut
    // stacks with no unresolved entries.
    pub(super) unresolved_plain: HashMap<LayerId, Vec<String>>,
    /// Parents with a context-free `subLayers` entry that resolved through the
    /// bare in-memory fallback. A layer joining under the entry's anchored
    /// identifier takes it over. With the parents in
    /// [`unresolved_plain`](Self::unresolved_plain), these are the layers whose
    /// edges a join can change ([`LayerGraph::wire_joined`]).
    pub(super) fallback_plain: HashSet<LayerId>,
    /// Stacks whose last composition met an entry naming no layer interned
    /// under its anchored identifier: unresolved, or resolved through the bare
    /// in-memory fallback. A joining layer can extend such a stack without
    /// changing any context-free edge (a `${VAR}`-selected entry).
    /// [`LayerGraph::wire_joined`] recomposes them.
    unsettled: HashSet<LayerStackId>,
    /// The [`SublayerDemand`]s the last stack recompose or mint discovered,
    /// awaiting the stage's load barrier
    /// ([`LayerGraph::take_sublayer_demands`]). A plain `Vec` mutated through
    /// `&mut self`, like the cache's pending arc demands; each stack's entries
    /// reflect its latest rebuild ([`replace_stack`](Self::replace_stack)).
    pub(super) pending_demands: Vec<SublayerDemand>,
    /// Per-stack sublayer diagnostics: `${VAR}` expression failures
    /// ([`CompositionDiagnostic::InvalidExpression`] with the sublayer context)
    /// and the per-referrer load failures of unresolved entries
    /// ([`CompositionDiagnostic::UnresolvedSublayer`] /
    /// [`CompositionDiagnostic::MalformedSublayer`]). Each stack's bucket is
    /// replaced on its contextual re-resolution — load failures re-derived from
    /// `LayerGraph::failed_loads` — so a fixed expression or a removed entry
    /// stops being reported; the load barrier appends a freshly discovered
    /// failure between rebuilds ([`record_failure`](Self::record_failure)).
    /// Keyed by stack in mint order; [`LayerGraph::stack_errors`] lists them by
    /// stack identity.
    pub(super) errors: BTreeMap<LayerStackId, Diagnostics>,
    /// The entries of each stack whose load failed, beside their diagnostics
    /// in [`errors`](Self::errors), replaced and appended with them: what
    /// [`LayerGraph::requeue_failed_sublayers`] demands again, by the parent
    /// layer that authored each.
    failed: BTreeMap<LayerStackId, Vec<SublayerDemand>>,
}

impl SublayerState {
    /// Replaces `stack`'s discoveries — its pending demands and its error
    /// bucket — with a fresh re-resolution's. The supersession invariant: a
    /// stale demand or diagnostic could name an entry a mute or edit just
    /// removed, so both always reflect the stack's latest rebuild.
    fn replace_stack(
        &mut self,
        stack: LayerStackId,
        demands: Vec<SublayerDemand>,
        errors: Diagnostics,
        failed: Vec<SublayerDemand>,
    ) {
        self.pending_demands.retain(|demand| demand.stack != stack);
        self.pending_demands.extend(demands);
        if errors.is_empty() {
            self.errors.remove(&stack);
        } else {
            self.errors.insert(stack, errors);
        }
        if failed.is_empty() {
            self.failed.remove(&stack);
        } else {
            self.failed.insert(stack, failed);
        }
    }

    /// Appends the failure of `demand`'s load to its stack's bucket — the
    /// load barrier's channel for a failure discovered between rebuilds; the
    /// stack's next re-resolution re-derives or drops it
    /// ([`replace_stack`](Self::replace_stack)).
    fn record_failure(&mut self, demand: &SublayerDemand, error: CompositionDiagnostic) {
        self.errors.entry(demand.stack).or_default().report(error);
        let failed = self.failed.entry(demand.stack).or_default();
        if !failed
            .iter()
            .any(|known| known.parent == demand.parent && known.evaluated == demand.evaluated)
        {
            failed.push(demand.clone());
        }
    }

    /// Marks the stack of every pending demand live for a sweep: the load
    /// barrier is about to read those stacks' variables, so a demanded stack
    /// always survives the sweep it is marked for.
    pub(super) fn mark_demanded(&self, marks: &mut StackMarks) {
        for demand in &self.pending_demands {
            marks.mark(demand.stack);
        }
    }

    /// Drops the diagnostic buckets of stacks a sweep removed, so
    /// [`LayerGraph::errors`] and the failure requeue never
    /// resurrect a reclaimed stack.
    pub(super) fn retire_stacks(&mut self, removed: &[LayerStackId]) {
        for id in removed {
            self.errors.remove(id);
            self.failed.remove(id);
            self.unsettled.remove(id);
        }
    }

    /// Drops what the sublayer resolution recorded for the parents in `dead`,
    /// layers leaving the graph. A memoized identifier naming a departed layer
    /// is looked up live, so it reads as unresolved.
    pub(super) fn forget(&mut self, dead: &HashSet<LayerId>) {
        self.resolution.retain(|parent, _| !dead.contains(parent));
        self.unresolved_plain.retain(|parent, _| !dead.contains(parent));
        self.fallback_plain.retain(|parent| !dead.contains(parent));
        for failed in self.failed.values_mut() {
            failed.retain(|demand| !dead.contains(&demand.parent));
        }
    }

    /// Drains the pending demands for the stage's load barrier.
    fn take_demands(&mut self) -> Vec<SublayerDemand> {
        mem::take(&mut self.pending_demands)
    }

    /// Replaces the context-free unresolved and fallback-resolved entries of
    /// `parents` — every parent when `None` — with those one edge build's
    /// `sink` recorded for them.
    fn set_plain_misses(&mut self, parents: Option<&HashSet<LayerId>>, sink: EdgeSink) {
        match parents {
            None => {
                self.unresolved_plain.clear();
                self.fallback_plain.clear();
            }
            Some(parents) => {
                self.unresolved_plain.retain(|parent, _| !parents.contains(parent));
                self.fallback_plain.retain(|parent| !parents.contains(parent));
            }
        }
        for (parent, evaluated) in sink.demands {
            self.unresolved_plain.entry(parent).or_default().push(evaluated);
        }
        self.fallback_plain.extend(sink.fallbacks);
    }
}

/// A composed stack's unresolved `subLayers` entry — `${VAR}`-selected or
/// literal — naming a layer not yet in the graph. Recorded while a stack's
/// members are composed (a
/// [`rebuild_sublayer_stacks`](LayerGraph::rebuild_sublayer_stacks) pass or a
/// mint) and drained by the stage's load barrier
/// ([`take_sublayer_demands`](LayerGraph::take_sublayer_demands)), which opens
/// the layer under the demanding stack's composed expression variables and
/// recomposes — the sublayer analog of a reference/payload [`Demand`].
///
/// [`Demand`]: crate::pcp::prim_index::Demand
#[derive(Debug, Clone)]
pub(crate) struct SublayerDemand {
    /// The layer whose `subLayers` entry did not resolve: the anchor for the
    /// entry's relative path, and the referrer diagnostics name.
    pub(crate) parent: LayerId,
    /// The stack the entry composes into. Its composed expression variables are
    /// the context the demanded layer's own sublayers resolve under, and the
    /// barrier dedups open attempts per `(identifier, stack)`.
    pub(crate) stack: LayerStackId,
    /// The entry's evaluated asset path (the authored path for a literal).
    pub(crate) evaluated: String,
}

/// What [`LayerGraph::recompute_sublayers`] found: the layers whose composed
/// state shifted (the cache-eviction scope) and the per-stack composed
/// expression-variable changes the rebuild emitted. Change processing
/// (`pcp::Changes::apply`) consumes both; the mute and load paths use only
/// [`affected`](Self::affected) — a mute's blanket fanout already covers any
/// variable shift, and a load never changes a stack's composed variables (they
/// read only the root layer and seed, both already present).
pub(crate) struct SublayerRecompute {
    /// The layers whose composed edges or relocate pairs changed, unioned with
    /// the edited set.
    pub(crate) affected: HashSet<LayerId>,
    /// The stacks whose composed expression variables (or their source)
    /// changed, in dependency order.
    pub(crate) vars_deltas: Vec<StackVarsDelta>,
}

/// Which layers an edge rebuild ([`LayerGraph::build_sublayer_edges`])
/// re-resolves, and which stacks it recomposes.
#[derive(Clone, Copy)]
pub(super) enum EdgeScope<'a> {
    /// Every layer and every stack.
    All,
    /// Every layer, and the stacks reaching either a layer whose edges changed
    /// or one of these layers, whose `subLayers` or `expressionVariables` were
    /// authored.
    Edited(&'a HashSet<LayerId>),
    /// These layers, which just joined the graph, and the parents whose
    /// entries a join can take over ([`SublayerState::unresolved_plain`],
    /// [`SublayerState::fallback_plain`]). The stacks it recomposes are those
    /// reaching a joined layer or a layer whose edges changed, and those a join
    /// can extend ([`SublayerState::unsettled`]).
    Joined(&'a HashSet<LayerId>),
}

/// What a sublayer-edge resolution pass discovers beyond the edges themselves,
/// tagged by the authoring parent so the consumer can drop what a muted branch
/// keeps out of the composed stack. The default sink records demands only —
/// the shape the context-free pass wants, whose empty context legitimately
/// fails every expression and must record neither the failures nor their names
/// as dependencies.
#[derive(Default)]
pub(super) struct EdgeSink {
    /// Unresolved entries as `(parent, evaluated path)`.
    demands: Vec<(LayerId, String)>,
    /// Parents of entries that resolved through the bare in-memory fallback.
    fallbacks: Vec<LayerId>,
    /// The buckets only a stack's contextual re-resolution fills, or `None` to
    /// skip recording them.
    contextual: Option<ContextualSink>,
}

/// The [`EdgeSink`] buckets a stack's contextual re-resolution fills beyond
/// the load demands: `${VAR}` evaluation diagnostics and the variable names
/// those evaluations read — successes and failures alike, an undefined name
/// being a dependency too.
#[derive(Default)]
struct ContextualSink {
    /// Expression diagnostics as `(parent, diagnostic)`. Tagged staging state:
    /// the key is needed until `drain` keeps only the entries whose parent
    /// composes into the stack's members, which is where they become a
    /// [`Diagnostics`].
    diagnostics: Vec<(LayerId, CompositionDiagnostic)>,
    /// Variable names the `${VAR}` evaluations requested, as `(parent, name)`.
    used_vars: Vec<(LayerId, String)>,
}

impl EdgeSink {
    /// A sink for a stack's contextual re-resolution: demands, diagnostics, and
    /// used variable names.
    pub(super) fn contextual() -> Self {
        Self {
            demands: Vec::new(),
            fallbacks: Vec::new(),
            contextual: Some(ContextualSink::default()),
        }
    }

    /// Splits the sink into stack-stamped demands, bare diagnostics, and the
    /// deduplicated used-variable names, keeping only entries whose parent
    /// composes into `members`.
    fn drain(
        self,
        stack: LayerStackId,
        members: &HashSet<LayerId>,
    ) -> (Vec<SublayerDemand>, Diagnostics, HashSet<String>) {
        let demands = self
            .demands
            .into_iter()
            .filter(|(parent, _)| members.contains(parent))
            .map(|(parent, evaluated)| SublayerDemand {
                parent,
                stack,
                evaluated,
            })
            .collect();
        let ContextualSink { diagnostics, used_vars } = self.contextual.unwrap_or_default();
        let errors = diagnostics
            .into_iter()
            .filter(|(parent, _)| members.contains(parent))
            .map(|(_, diagnostic)| diagnostic)
            .collect();
        let used_vars = used_vars
            .into_iter()
            .filter(|(parent, _)| members.contains(parent))
            .map(|(_, name)| name)
            .collect();
        (demands, errors, used_vars)
    }
}

impl LayerGraph {
    /// Resolves the `subLayers` of the layers `scope` names (every layer,
    /// except for a join) into [`LayerNode::children`], the context-free edges,
    /// folding the per-hop time-codes-per-second retiming into each edge
    /// offset, then recomposes the stacks `scope` names. Replaces
    /// [`cycles`](super::state::GraphDiagnostics::cycles) with the
    /// sublayer-cycle errors reachable from the root layer (C++
    /// `PcpErrorSublayerCycle`).
    ///
    /// A layer stack's expression variables come from its root layer, not its
    /// sublayers (C++ `PcpExpressionVariables`), so `children` carry no
    /// expression-variable context: each layer's `subLayers` resolve
    /// independently against the empty variable set, a literal sublayer
    /// resolving and an expression (`${VAR}`) sublayer dropping out. Expression
    /// sublayers are resolved per-stack against the stack's variables in
    /// [`compose_stack_edges`](Self::compose_stack_edges); the shared
    /// context-free `children` feed only the stacks that have none.
    ///
    /// Returns the affected layer set for an edit (the layers whose composed
    /// edges changed, unioned with the edited ones) so the caller can scope
    /// cache eviction to the same stacks the re-resolution touched — `None` for
    /// a full pass or a join — together with the [`StackVarsDelta`]s the stack
    /// rebuild emitted.
    pub(super) fn build_sublayer_edges(
        &mut self,
        scope: EdgeScope<'_>,
    ) -> (Option<HashSet<LayerId>>, Vec<StackVarsDelta>) {
        // The layers whose edges this pass re-resolves, every layer when
        // `None`. A join changes another layer's edges only through an entry
        // that names no layer under its anchored identifier. Beside the joined
        // layers, the parents of such entries re-resolve.
        let resolved: Option<HashSet<LayerId>> = match scope {
            EdgeScope::All | EdgeScope::Edited(_) => None,
            EdgeScope::Joined(joined) => Some(
                joined
                    .iter()
                    .chain(self.sublayers.unresolved_plain.keys())
                    .chain(&self.sublayers.fallback_plain)
                    .copied()
                    .collect(),
            ),
        };
        // Refresh the expression-sublayer flags first, so the stack rebuild
        // below reads them through `has_expr_sublayer` for its `collect_plain`
        // fast-path gate. A join leaves every other layer's `subLayers`
        // unchanged.
        match scope {
            EdgeScope::All | EdgeScope::Edited(_) => self.recompute_expr_sublayer_flags(None),
            EdgeScope::Joined(joined) => self.recompute_expr_sublayer_flags(Some(joined)),
        }
        // Edges are resolved into a side buffer so the immutable
        // `resolve_edges` borrow does not clash with the per-node mutation that
        // applies them.
        let mut all_edges: Vec<(LayerId, SublayerEdges)> = Vec::new();
        // Take the resolution cache out so `resolve_edges` (which borrows
        // `self` immutably) can fill it; it carries forward across rebuilds, so
        // a `subLayers` edit only resolves paths it has not seen before.
        let mut resolution = mem::take(&mut self.state.sublayers.resolution);

        // Each layer's context-free edges depend only on its own `subLayers`
        // resolved against the empty variable set, so one per-layer pass builds
        // them all. The sink collects the entries that resolved to no loaded
        // layer, which become the per-parent table plain stacks consult for
        // load demands ([`SublayerState::unresolved_plain`]), and the parents
        // resolved through the bare fallback.
        let empty = HashMap::new();
        let mut plain_sink = EdgeSink::default();
        for &id in &self.order {
            // A layer held only for value clips composes nothing, its sublayers
            // included.
            if self.clip_only.contains(&id) || resolved.as_ref().is_some_and(|resolved| !resolved.contains(&id)) {
                continue;
            }
            let edges = self.resolve_edges(id, &empty, &mut resolution, Some(&mut plain_sink));
            all_edges.push((id, edges));
        }
        self.state.sublayers.resolution = resolution;
        self.state.sublayers.set_plain_misses(resolved.as_ref(), plain_sink);

        // Apply the composed edges. A full pass (`None`, at finalize or after a
        // load that can extend a stack with a newly opened member) re-resolves
        // every stack, so the edges are assigned outright. For an edit, the
        // layers whose composed edges actually changed — folded together with
        // the authored layers (`edited`) — scope the stack re-resolution to the
        // affected instances: the edge diff catches a layer whose own
        // `subLayers` resolution changed, while `edited` catches an authored
        // `${VAR}` sublayer or `expressionVariables` edit that shifts a stack's
        // members without changing its plain edges.
        let affected = match scope {
            EdgeScope::All => {
                for (id, edges) in all_edges {
                    self.state.nodes.get_mut(&id).expect("edge source exists").children = edges;
                }
                None
            }
            EdgeScope::Edited(touched) | EdgeScope::Joined(touched) => {
                let mut changed: HashSet<LayerId> = HashSet::new();
                for (id, edges) in all_edges {
                    let node = self.state.nodes.get_mut(&id).expect("edge source exists");
                    if node.children != edges {
                        node.children = edges;
                        changed.insert(id);
                    }
                }
                changed.extend(touched);
                Some(changed)
            }
        };

        // A join also recomposes the stacks it can extend without changing a
        // context-free edge.
        let unsettled = match scope {
            EdgeScope::Joined(_) => self.sublayers.unsettled.clone(),
            EdgeScope::All | EdgeScope::Edited(_) => HashSet::new(),
        };
        let vars_deltas = self.rebuild_sublayer_stacks(affected.as_ref(), &unsettled);
        self.recompute_cycle_diagnostics();
        match scope {
            EdgeScope::Joined(_) => (None, vars_deltas),
            EdgeScope::All | EdgeScope::Edited(_) => (affected, vars_deltas),
        }
    }

    /// Resolves `id`'s `subLayers` into `(child, effective offset)` edges,
    /// evaluating each expression (`${VAR}`) path against `context` — the
    /// stack's single expression-variable set, or the empty set for the shared
    /// context-free [`LayerNode::children`]. Reads only `id`'s own
    /// `subLayers`/`subLayerOffsets`; `id`'s own `expressionVariables` do not
    /// contribute — only the stack root's do (C++ `PcpExpressionVariables`),
    /// and the caller has already folded them into `context`. `sink`, when
    /// given, receives what the resolution drops: entries that resolved to no
    /// loaded layer (load-demand candidates), the parent of each entry resolved
    /// through the bare in-memory fallback, and — when it carries the
    /// contextual buckets — `${VAR}` evaluation diagnostics and the variable
    /// names those evaluations read.
    fn resolve_edges(
        &self,
        id: LayerId,
        context: &HashMap<String, Value>,
        resolution: &mut HashMap<LayerId, HashMap<String, String>>,
        mut sink: Option<&mut EdgeSink>,
    ) -> SublayerEdges {
        let root_path = Path::abs_root();
        let view = self.read_view();
        let layer = view.layer(id);
        let Ok(Value::StringVec(sub_paths)) = layer
            .data()
            .field(&root_path, FieldKey::SubLayers.as_str())
            .map(|v| v.into_owned())
        else {
            return Vec::new();
        };
        let offsets: Vec<LayerOffset> = layer
            .data()
            .field(&root_path, FieldKey::SubLayerOffsets.as_str())
            .ok()
            .and_then(|v| match v.into_owned() {
                Value::LayerOffsetVec(v) => Some(v),
                _ => None,
            })
            .unwrap_or_default();

        let parent_tcps = sdf::effective_time_codes_per_second(layer.data());
        let mut edges = Vec::with_capacity(sub_paths.len());
        for (i, sub_path) in sub_paths.into_iter().enumerate() {
            let sub_path = if expr::is_expression(&sub_path) {
                // Evaluate through the shared expression seam, recording — when
                // the sink carries the contextual buckets — a failure as an
                // `InvalidExpression` diagnostic with the sublayer context (C++
                // `_BuildLayerStack`) and the variable names the evaluation
                // read. A successful expression-language `None` selects no
                // sublayer and stays silent; either outcome resolves to no
                // edge.
                let mut expr_errors = Diagnostics::default();
                let mut expr_used = HashSet::new();
                let record = sink.as_deref_mut().is_some_and(|s| s.contextual.is_some());
                let outcome = evaluate_expression(
                    &sub_path,
                    context,
                    ExpressionContext::Sublayer,
                    layer.identifier(),
                    &root_path,
                    record.then_some(&mut expr_errors),
                    record.then_some(&mut expr_used),
                );
                if let Some(contextual) = sink.as_deref_mut().and_then(|s| s.contextual.as_mut()) {
                    contextual
                        .diagnostics
                        .extend(expr_errors.into_iter().map(|diagnostic| (id, diagnostic)));
                    contextual
                        .used_vars
                        .extend(expr_used.into_iter().map(|name| (id, name)));
                }
                match outcome {
                    EvaluatedExpression::Value(resolved) => resolved,
                    EvaluatedExpression::None | EvaluatedExpression::Failed => continue,
                }
            } else {
                sub_path
            };
            let Ok((sub_id, anchored)) = self.resolve_sublayer(id, &sub_path, resolution) else {
                // No loaded layer at the entry's anchored (or bare) identifier:
                // record a load-demand candidate for the stacks whose members
                // include `id`, so the stage's load barrier can open it. An
                // empty entry names nothing to open and stays skipped.
                if !sub_path.is_empty()
                    && let Some(sink) = sink.as_deref_mut()
                {
                    sink.demands.push((id, sub_path));
                }
                continue;
            };
            if !anchored && let Some(sink) = sink.as_deref_mut() {
                sink.fallbacks.push(id);
            }
            let ratio = parent_tcps / sdf::effective_time_codes_per_second(view.layer(sub_id).data());
            let effective = offsets
                .get(i)
                .copied()
                .unwrap_or_default()
                .sanitized()
                .concatenate(&LayerOffset::scale_only(ratio));
            edges.push((sub_id, effective));
        }
        edges
    }

    /// Resolves an authored `subLayers` entry `sub_path` against its parent
    /// layer `parent` to the interned sublayer (the memoizing form of
    /// [`find_relative`](Self::find_relative) for the per-rebuild
    /// [`resolve_edges`](Self::resolve_edges) walk), or `Err` with the anchored
    /// canonical identifier the entry would intern under. The anchored
    /// identifier — the asset USD resolves the relative entry to — is tried
    /// first; only when no layer is interned there does it fall back to the
    /// bare authored string, so a filesystem-backed parent never resolves to an
    /// unrelated layer interned under the bare string, while an in-memory layer
    /// keyed under that literal name (no filesystem anchor) still resolves. The
    /// resolver receives the authored spelling, so a leading `./` keeps its
    /// file-relative meaning; the bare fallback looks up the resolver's
    /// [`in_memory_identifier`](crate::ar::Resolver::in_memory_identifier) for
    /// it. The sublayer is paired with whether its anchored identifier matched.
    ///
    /// An identifier is memoized in `cache` once it is stable — made from an
    /// entry the resolver does not call
    /// [context dependent](crate::ar::Resolver::is_context_dependent_path), and
    /// naming an interned layer, looked up live — so the resolver anchors
    /// each such `(parent, sub_path)` once. A
    /// search-path or unresolved entry is anchored afresh on every rebuild, as
    /// C++ `_BuildLayerStack` derives every entry: its identifier follows the
    /// filesystem beside its parent (see [`SublayerState::resolution`]).
    fn resolve_sublayer(
        &self,
        parent: LayerId,
        sub_path: &str,
        cache: &mut HashMap<LayerId, HashMap<String, String>>,
    ) -> Result<(LayerId, bool), String> {
        if let Some(anchored) = cache.get(&parent).and_then(|paths| paths.get(sub_path)) {
            return self
                .anchored_or_bare(anchored, sub_path)
                .ok_or_else(|| anchored.clone());
        }
        let anchored = self.read_view().shared().absolute_path(parent, sub_path);
        let Some(resolved) = self.anchored_or_bare(&anchored, sub_path) else {
            return Err(anchored);
        };
        // A relative path in a layer on a URI scheme is anchored by the
        // scheme's resolver, which `is_context_dependent_path` does not ask:
        // it is anchored afresh.
        let resolver = self.registry.resolver();
        let on_scheme = !resolver.is_uri(sub_path)
            && self
                .anchor_location(Some(parent))
                .is_some_and(|anchor| resolver.is_uri(anchor.as_str()));
        if !on_scheme && !self.registry.is_context_dependent_path(sub_path) {
            cache.entry(parent).or_default().insert(sub_path.to_string(), anchored);
        }
        Ok(resolved)
    }

    /// Replaces [`cycles`](super::state::GraphDiagnostics::cycles) with the
    /// sublayer cycles reachable from the root layer through non-muted edges.
    /// Run after an edge rebuild and after a mute change, since muting a layer
    /// breaks any cycle running through it.
    pub(super) fn recompute_cycle_diagnostics(&mut self) {
        let mut errors = Diagnostics::default();
        // Detect over the same edges the root stack's members are built from,
        // one scan per region root — the session root's subtree and the root
        // layer's: a region with an expression sublayer resolves against the
        // stack's single variable set — the root instance's stored composed
        // variables, which `rebuild_sublayer_stacks` refreshed just before this
        // runs — so a `${VAR}` sublayer pointing back at an ancestor is caught;
        // otherwise the context-free `children` are the region's edges.
        //
        // TODO(perf): a stage with an expression sublayer recomputes the stack
        // edges here after `rebuild_sublayer_stacks` already resolved them for
        // the members; threading the edge map through both would remove the
        // duplication.
        let region_roots: Vec<LayerId> = self
            .session_layers()
            .first()
            .copied()
            .into_iter()
            .chain(self.root)
            .collect();
        for root in region_roots {
            let mut ancestors: HashSet<LayerId> = HashSet::new();
            if self.has_expr_sublayer(root) {
                let mut resolution = mem::take(&mut self.state.sublayers.resolution);
                let stack_vars = self.stacks.expression_variables(LayerStackId::ROOT);
                let edges = self.compose_stack_edges(root, stack_vars, &mut resolution, None);
                self.state.sublayers.resolution = resolution;
                self.detect_cycles(
                    root,
                    |id| edges.get(&id).map_or(&[][..], |e| e.as_slice()),
                    &mut ancestors,
                    &mut errors,
                );
            } else {
                let nodes = &self.nodes;
                self.detect_cycles(
                    root,
                    |id| nodes.get(&id).map_or(&[][..], |n| n.children.as_slice()),
                    &mut ancestors,
                    &mut errors,
                );
            }
        }
        // A sublayer reached twice off-path (a diamond), or from both region
        // roots, reaches the same cycle twice; the `(root_layer, seen_layer)`
        // pair is the whole diagnostic, so it is reported once.
        self.state.diagnostics.cycles = errors;
    }

    /// Refreshes the registry's composed stacks from the current edges. Run
    /// after any edge mutation so
    /// [`layer_stack`](super::GraphState::layer_stack) and its callers read
    /// up-to-date members, keeping every [`LayerStackId`] stable so a handle
    /// held by a surviving prim index stays valid.
    ///
    /// The stage root stack (registry instance 0) and every already-interned
    /// target stack — plain and contextual — are re-resolved in place. A
    /// reference/payload target a `subLayers` edit cannot have minted yet is
    /// left for the demand path ([`intern_external`](Self::intern_external)).
    /// Work stays proportional to the composed stacks rather than the sum over
    /// every layer (O(n²) for a deep chain): a sublayer-only layer participates
    /// through its root's stack, never its own.
    ///
    /// With `affected`, the stacks in `unsettled` rebuild as well.
    ///
    /// Returns one [`StackVarsDelta`] per stack whose composed expression
    /// variables (or their source) changed, in ascending stack order —
    /// dependency order, so a consumer processing them in sequence sees a
    /// source's delta before the deltas it cascaded into (the C++ step-5
    /// propagation to stacks whose override source resolves here).
    pub(super) fn rebuild_sublayer_stacks(
        &mut self,
        affected: Option<&HashSet<LayerId>>,
        unsettled: &HashSet<LayerStackId>,
    ) -> Vec<StackVarsDelta> {
        // Re-resolve the muted identifiers to ids first, so a layer muted
        // before it was loaded takes effect the moment a later edit interns it
        // and rebuilds the stacks.
        self.resolve_muted_ids();

        // One delta per stack whose composed expression variables (or their
        // source) changed this pass — the return value, and the membership the
        // targets loop consults to cascade: a stack seeds from its key source's
        // referent, so a change there must rebuild it even when the edit
        // touched none of its own layers. A source referent always precedes the
        // stacks keyed by it, so the single ascending-index pass below reads
        // every seed after its referent was refreshed.
        let mut vars_deltas: Vec<StackVarsDelta> = Vec::new();

        // The stage root stack (session layers at identity offset minus a muted
        // session subtree, then the root layer and its sublayers) is rebuilt on
        // a full pass, or when an edited layer is one of its members — an edit
        // elsewhere leaves it unchanged. A not-yet-built root (finalize) always
        // rebuilds.
        let rebuild_root = match affected {
            None => true,
            Some(affected) => {
                unsettled.contains(&LayerStackId::ROOT)
                    || self
                        .stacks
                        .member_set(LayerStackId::ROOT)
                        .is_none_or(|members| !members.is_disjoint(affected))
            }
        };
        if rebuild_root {
            // Both regions of the stage root stack — the session root's
            // sublayer subtree and the root layer's — expand against the
            // stack's single composed expression-variable context (C++
            // `PcpExpressionVariables`): the root layer's own variables
            // overlaid by the session root's own, the session winning, a muted
            // session root contributing none. The root layer itself is never
            // muted (the Stage API rejects it). Each region is a member walk
            // from its region root, so a runtime `subLayers` edit or `${VAR}`
            // re-selection re-resolves session membership exactly like root
            // membership, and an unresolved entry in either region files a load
            // demand through the sink.
            let session_vars = self.session_expression_variables();
            let stack_vars = match self.root {
                Some(root) => self.composed_stack_vars(root, &session_vars),
                None => session_vars,
            };
            let mut sink = EdgeSink::contextual();
            let mut resolution = mem::take(&mut self.state.sublayers.resolution);
            let mut root_members: Vec<(LayerId, LayerOffset)> = Vec::new();
            if let Some(&session_root) = self.session_layers().first() {
                root_members.extend(self.stack_members_uncached(
                    session_root,
                    &stack_vars,
                    &mut resolution,
                    Some(&mut sink),
                ));
            }
            if let Some(root) = self.root {
                root_members.extend(self.stack_members_uncached(root, &stack_vars, &mut resolution, Some(&mut sink)));
            }
            self.state.sublayers.resolution = resolution;
            if let Some(delta) = self.state.stacks.set_root(root_members, stack_vars) {
                vars_deltas.push(delta);
            }
            self.file_stack_discoveries(LayerStackId::ROOT, sink);
        }

        // The stacks holding an edited layer, read from the registry's
        // layer-to-stacks index. A target's members change only when it
        // rebuilds, so the set holds for the whole loop.
        let reached: HashSet<LayerStackId> = affected
            .into_iter()
            .flatten()
            .flat_map(|&layer| self.stacks.stacks_using(layer))
            .collect();
        // Re-resolve each already-interned target stack whose composition an
        // edited layer can reach; a full pass (`None`) re-resolves them all. A
        // target rebuilds when an edited layer is its target root (checked
        // explicitly because a muted root's stack has no members, so the index
        // lists it under no layer, while its layer data still feeds the
        // stack's composed variables), a member, or when its seed shifted: its
        // key source's referent changed this pass. The seed is read live from
        // that referent, already refreshed by this pass's ascending order.
        //
        // TODO(perf): each pass visits every interned target and scans
        // `vars_deltas` for its referent. The candidates are `unsettled`,
        // `reached`, the stacks rooted at an edited layer and the stacks
        // seeded from one that emitted a delta; walking those alone needs an
        // index from a root layer and from a source referent to their stacks.
        for (id, root, source) in self.stacks.targets() {
            let rebuild = match affected {
                None => true,
                Some(affected) => {
                    unsettled.contains(&id)
                        || affected.contains(&root)
                        || reached.contains(&id)
                        || vars_deltas.iter().any(|delta| delta.stack == source.referent())
                }
            };
            if !rebuild {
                continue;
            }
            let seed_vars = self.stacks.expression_variables(source.referent()).clone();
            let mut sink = EdgeSink::contextual();
            let (members, expr_vars) = self.build_stack_members(root, &seed_vars, Some(&mut sink));
            if let Some(delta) = self.state.stacks.set_composed(id, members, expr_vars) {
                vars_deltas.push(delta);
            }
            self.file_stack_discoveries(id, sink);
        }
        vars_deltas
    }

    /// Classifies one stack composition's [`EdgeSink`] discoveries and files
    /// them into the sublayer subsystem
    /// ([`SublayerState::replace_stack`], which supersedes the stack's earlier
    /// demands and diagnostics). Each unresolved entry becomes one of three
    /// things: nothing when its target is muted (membership pruning would
    /// drop the opened layer right back out — the sublayer analog of the
    /// indexer's muted-arc-target check; an unmute rebuilds the stack, which
    /// re-derives the entry), a regenerated per-referrer
    /// diagnostic when its identifier already failed to open (the barrier
    /// would refuse it; a retry, or a `subLayers` or `expressionVariables`
    /// edit, clears the
    /// failure and the next rebuild demands again), or a demand. A resolve
    /// failure holds only while the
    /// asset stays unresolvable: once the resolver finds it again, the entry
    /// demands rather than reporting — the sublayer analog of the arc demand
    /// gate's retry.
    pub(super) fn file_stack_discoveries(&mut self, stack: LayerStackId, sink: EdgeSink) {
        // A stack with an entry naming no layer under its anchored identifier
        // stays open to a join ([`SublayerState::unsettled`]), unless the entry
        // names a muted layer, which joins no stack.
        let mut unsettled = !sink.fallbacks.is_empty();
        let members = self.stacks.member_set(stack).expect("a filed stack is minted");
        let (demands, mut errors, used_vars) = sink.drain(stack, members);
        // The names this composition's `${VAR}` entries read replace the
        // stack's recorded sublayer dependencies, superseding a fixed or
        // removed entry's.
        self.state.stacks.set_sublayer_var_deps(stack, used_vars);
        let muted = self.has_muted_layers();
        let mut pending = Vec::new();
        // Canonical identifiers already reported for a parent this pass, so a
        // second authored spelling of one entry reports once, like open-time
        // collection.
        let mut seen: HashSet<(LayerId, String)> = HashSet::new();
        let mut failed = Vec::new();
        for demand in demands {
            if muted
                && self
                    .muted_asset_id(&demand.evaluated, self.anchor_location(Some(demand.parent)))
                    .is_some()
            {
                continue;
            }
            unsettled = true;
            if !self.failed_loads.is_empty() {
                // An unresolved entry's identifier is derived afresh each
                // rebuild (nothing memoizes it): under the resolver's
                // look-here-first rule it is the bare search path until the
                // asset appears beside its parent, and the anchored one from
                // then on (C++ `_BuildLayerStack` derives every entry per
                // rebuild). A recorded resolve failure is retried once the
                // resolver finds the asset; any other failure is regenerated
                // per referrer.
                let anchored = self
                    .read_view()
                    .shared()
                    .absolute_path(demand.parent, &demand.evaluated);
                match self.failed_loads.get(&anchored) {
                    Some(LoadFailure::Unresolved)
                        if self
                            .registry
                            .resolver()
                            .resolve(&anchored, ar::ResolverContext::empty())
                            .is_some() =>
                    {
                        self.state.failed_loads.remove(&anchored);
                    }
                    Some(failure) => {
                        if seen.insert((demand.parent, anchored.clone())) {
                            errors.report(failure.sublayer_error(&demand.evaluated, self.identifier(demand.parent)));
                            failed.push(demand);
                        }
                        continue;
                    }
                    None => {}
                }
            }
            pending.push(demand);
        }
        if unsettled {
            self.state.sublayers.unsettled.insert(stack);
        } else {
            self.state.sublayers.unsettled.remove(&stack);
        }
        self.state.sublayers.replace_stack(stack, pending, errors, failed);
    }

    /// Records the failure of `demand`'s load in its stack's bucket
    /// ([`SublayerState::record_failure`]) — the load barrier's channel for a
    /// failure discovered between rebuilds.
    pub(crate) fn record_sublayer_failure(&mut self, demand: &SublayerDemand, error: CompositionDiagnostic) {
        self.state.sublayers.record_failure(demand, error);
    }

    /// Drains the pending [`SublayerDemand`]s the last recompose or mint
    /// discovered. The stage's load barrier resolves them
    /// (`StageComposition::resolve_sublayer_demands`), opening each demanded
    /// layer under its stack's composed variables and recomposing.
    pub(crate) fn take_sublayer_demands(&mut self) -> Vec<SublayerDemand> {
        self.state.sublayers.take_demands()
    }

    /// The sublayer entries whose load failed, as fresh [`SublayerDemand`]s
    /// by the layer that authored each, for the stage's load barrier after a
    /// retry clears the failure memo
    /// ([`clear_failed_loads`](Self::clear_failed_loads),
    /// [`retry_failed_sublayers`](Self::retry_failed_sublayers)), so a
    /// repaired asset reloads even when the edit itself rebuilds no stack. A
    /// retry that fails records the identical failure again, so requeueing
    /// is idempotent.
    pub(crate) fn requeue_failed_sublayers(&self) -> Vec<SublayerDemand> {
        self.sublayers.failed.values().flatten().cloned().collect()
    }

    /// Adds to `kept` every sublayer, transitively, of the layers in `walk`.
    pub(super) fn keep_sublayers(&self, kept: &mut HashSet<LayerId>, mut walk: Vec<LayerId>) {
        while let Some(id) = walk.pop() {
            for &(child, _) in self.nodes.get(&id).map_or(&[][..], |node| &node.children) {
                // A muted sublayer contributes nothing to its parent's stack.
                if !self.muted.contains_key(&child) && kept.insert(child) {
                    walk.push(child);
                }
            }
        }
    }

    /// Depth-first cycle scan recording
    /// [`CompositionDiagnostic::SublayerCycle`] for any edge that re-enters a
    /// layer already on the path from the root. Runs on an explicit work stack
    /// so a deep chain does not overflow the native stack; an `Exit` frame pops
    /// the layer back out of the `ancestors` path after its subtree.
    /// `children_of` supplies a layer's resolved edges — the shared
    /// context-free [`LayerNode::children`], or a stack's expression-resolved
    /// edges — and a sublayer diamond re-scans off-path rather than looking
    /// like a cycle.
    fn detect_cycles<'e>(
        &self,
        root: LayerId,
        children_of: impl Fn(LayerId) -> &'e [(LayerId, LayerOffset)],
        ancestors: &mut HashSet<LayerId>,
        errors: &mut Diagnostics,
    ) {
        enum Step {
            Enter(LayerId),
            Exit(LayerId),
        }
        let mut work = vec![Step::Enter(root)];
        while let Some(step) = work.pop() {
            let id = match step {
                Step::Exit(id) => {
                    ancestors.remove(&id);
                    continue;
                }
                Step::Enter(id) => id,
            };
            ancestors.insert(id);
            work.push(Step::Exit(id));
            // Iterate forward to record cycle errors in declared order,
            // gathering the non-cycle children; they are pushed reversed so
            // they pop in declared order.
            let mut to_visit = Vec::new();
            for &(child, _) in children_of(id) {
                // A muted child is pruned from every stack, so a cycle through
                // it never composes and is not reported.
                if self.is_muted(child) {
                    continue;
                }
                if ancestors.contains(&child) {
                    errors.report(CompositionDiagnostic::SublayerCycle {
                        root_layer: self.nodes[&id].identifier.as_str().to_string(),
                        seen_layer: self.nodes[&child].identifier.as_str().to_string(),
                    });
                    continue;
                }
                to_visit.push(child);
            }
            for &child in to_visit.iter().rev() {
                work.push(Step::Enter(child));
            }
        }
    }

    /// Whether any layer in `root`'s plain sublayer subtree authors an
    /// expression-valued `${VAR}` `subLayers` entry — the only sublayer whose
    /// resolution depends on the expression-variable context inherited across a
    /// reference/payload arc. The load barrier reads this to decide whether a
    /// demanded context must (re)open the target's sublayers
    /// ([`needs_contextual_open`](Self::needs_contextual_open)), and
    /// [`stack_members_uncached`](Self::stack_members_uncached) to gate a stack
    /// onto the context-free `collect_plain` fast path. The whole subtree is
    /// scanned so an expression sublayer nested below the target root — under a
    /// literal sublayer — is still caught.
    ///
    /// The walk reads the current [`LayerNode::children`] rather than a
    /// registry stack's interned members: those members can predate the edit
    /// driving a stack rebuild (they are replaced only after every stack is
    /// recomposed), so scanning them would miss a freshly added expression
    /// branch and wrongly gate the stack onto `collect_plain`. The children
    /// (and the per-node flags) are already rebuilt by
    /// [`build_sublayer_edges`](Self::build_sublayer_edges) before the rebuild
    /// reads this. Muted layers (and any subtree reached only through them) are
    /// skipped, matching the composed members: an expression sublayer that
    /// mutes out contributes nothing, so a demand for a target that only
    /// reaches one skips the reopen. [`SublayerState::any_expr`] short-circuits
    /// the common stage with no expression sublayer at all to `O(1)`.
    //
    // TODO(perf): this runs a fresh subtree walk (allocating a work stack +
    // visited set) per empty-seed stack rebuilt in `rebuild_sublayer_stacks`
    // once any layer authors an expression sublayer. A transitive per-node
    // "subtree authors one" flag computed with the local flags would make it an
    // `O(1)` field read.
    pub(crate) fn has_expr_sublayer(&self, root: LayerId) -> bool {
        if !self.sublayers.any_expr {
            return false;
        }
        let mut work = vec![root];
        let mut visited = HashSet::new();
        while let Some(id) = work.pop() {
            if self.is_muted(id) || !visited.insert(id) {
                continue;
            }
            let Some(node) = self.nodes.get(&id) else { continue };
            if node.has_expr_sublayer {
                return true;
            }
            work.extend(node.children.iter().map(|&(child, _)| child));
        }
        false
    }

    /// Recomputes the exact [`LayerNode::has_expr_sublayer`] flags and their
    /// graph-level union [`SublayerState::any_expr`] from each layer's own
    /// `subLayers`. Run on every edge rebuild so an edit that adds or removes
    /// the last expression `subLayers` entry is reflected exactly. With `only`,
    /// refreshes just those layers' flags and folds them into the union, for
    /// layers that joined with every other layer's `subLayers` unchanged.
    //
    // TODO(perf): this re-decodes each layer's `subLayers`, which
    // `resolve_edges` already decodes (and already runs `is_expression` over)
    // in the same `build_sublayer_edges` pass. Returning the flag from
    // `resolve_edges` and folding it in as `children` are applied would drop
    // this second decode.
    fn recompute_expr_sublayer_flags(&mut self, only: Option<&HashSet<LayerId>>) {
        let root_path = Path::abs_root();
        let store = Rc::clone(&self.store);
        let content = maintenance_read(&store);
        let has_expr = |node: &LayerNode| {
            matches!(
                content.contents().get(node.slot).data().try_field(&root_path, FieldKey::SubLayers.as_str()),
                Ok(Some(subs)) if matches!(&*subs, Value::StringVec(paths) if paths.iter().any(|p| expr::is_expression(p)))
            )
        };
        let state = &mut self.state;
        match only {
            None => {
                let mut any = false;
                for (id, node) in &mut state.nodes {
                    node.has_expr_sublayer = !state.clip_only.contains(id) && has_expr(node);
                    any |= node.has_expr_sublayer;
                }
                state.sublayers.any_expr = any;
            }
            Some(only) => {
                for id in only {
                    let node = state.nodes.get_mut(id).expect("a refreshed layer is live");
                    node.has_expr_sublayer = has_expr(node);
                    state.sublayers.any_expr |= node.has_expr_sublayer;
                }
            }
        }
    }

    /// The cached composer for a rebuild: composes the stack's expression
    /// variables ([`composed_stack_vars`](Self::composed_stack_vars)), then
    /// expands members against them via the [`stack_members_uncached`] policy
    /// with the graph's shared sublayer-resolution cache threaded through, so a
    /// `subLayers` edit only re-anchors paths it has not seen before.
    /// Returns both so the caller stores them on the stack instance together.
    /// Read-only queries call [`stack_members_uncached`] directly with a
    /// scratch cache ([`sublayer_stack`]).
    ///
    /// [`stack_members_uncached`]: Self::stack_members_uncached
    /// [`sublayer_stack`]: Self::sublayer_stack
    pub(super) fn build_stack_members(
        &mut self,
        root: LayerId,
        seed_vars: &HashMap<String, Value>,
        sink: Option<&mut EdgeSink>,
    ) -> (Vec<(LayerId, LayerOffset)>, HashMap<String, Value>) {
        let stack_vars = self.composed_stack_vars(root, seed_vars);
        let mut resolution = mem::take(&mut self.state.sublayers.resolution);
        let members = self.stack_members_uncached(root, &stack_vars, &mut resolution, sink);
        self.state.sublayers.resolution = resolution;
        (members, stack_vars)
    }

    /// The composed expression variables of a stack rooted at `root` under
    /// `seed_vars`: the root layer's own `expressionVariables` overlaid by the
    /// seed, the seed winning (C++ `PcpExpressionVariables`). The loader
    /// validated the `expressionVariables` read at open time; this
    /// composition-time read of the same already-loaded layer cannot abort, so
    /// an unreadable field degrades to no variables.
    fn composed_stack_vars(&self, root: LayerId, seed_vars: &HashMap<String, Value>) -> HashMap<String, Value> {
        expr::stack_variables(self.read_view().layer(root).data(), seed_vars).unwrap_or_default()
    }

    /// The single member-expansion policy for every "stack rooted at `root`
    /// under the composed variables `stack_vars`" query, cached
    /// ([`build_stack_members`](Self::build_stack_members)) or on demand
    /// ([`sublayer_stack`](Self::sublayer_stack)): resolves `root`'s subtree
    /// and composes offsets, pruning muted layers, sharing
    /// [`collect_sublayers`].
    ///
    /// A stack with no expression sublayer
    /// ([`has_expr_sublayer`](Self::has_expr_sublayer) false) walks the shared
    /// context-free [`LayerNode::children`], resolved once per `subLayers`
    /// edit. A stack with one re-resolves its subtree against `stack_vars`
    /// ([`compose_stack_edges`](Self::compose_stack_edges)) so every `${VAR}`
    /// sublayer resolves the same way throughout the stack (C++
    /// `PcpExpressionVariables`). `resolution` memoizes the anchoring of
    /// sublayer paths — the graph's cache on a rebuild, a scratch map on a
    /// read query.
    fn stack_members_uncached(
        &self,
        root: LayerId,
        stack_vars: &HashMap<String, Value>,
        resolution: &mut HashMap<LayerId, HashMap<String, String>>,
        sink: Option<&mut EdgeSink>,
    ) -> Vec<(LayerId, LayerOffset)> {
        if !self.has_expr_sublayer(root) {
            let members = self.collect_plain(root);
            // A plain stack's edges are the context-free ones, so its
            // unresolved entries are exactly the recorded per-parent table;
            // scanning the members costs nothing on the common fully-resolved
            // stage, where the table is empty.
            if let Some(sink) = sink.filter(|_| !self.sublayers.unresolved_plain.is_empty()) {
                for &(member, _) in &members {
                    if let Some(entries) = self.sublayers.unresolved_plain.get(&member) {
                        sink.demands
                            .extend(entries.iter().map(|evaluated| (member, evaluated.clone())));
                    }
                }
            }
            return members;
        }
        let edges = self.compose_stack_edges(root, stack_vars, resolution, sink);
        let muted = &self.muted;
        let mut members = Vec::new();
        let mut ancestors = HashSet::new();
        collect_sublayers(
            root,
            LayerOffset::IDENTITY,
            &mut members,
            &mut ancestors,
            |id| muted.contains_key(&id),
            |id| edges.get(&id).map_or(&[][..], |e| e.as_slice()),
        );
        members
    }

    /// Resolves the sublayer edges of the stack rooted at `root` against
    /// `stack_vars`, the stack's single composed expression-variable set, into
    /// a per-`LayerId` edge map. Every `${VAR}` sublayer in the stack resolves
    /// against that one set (C++ `PcpExpressionVariables`); a sublayer's own
    /// `expressionVariables` contribute nothing. Unlike the shared context-free
    /// [`LayerNode::children`], these edges carry the stack's variables.
    /// `resolution` memoizes the anchoring of sublayer paths.
    pub(super) fn compose_stack_edges(
        &self,
        root: LayerId,
        stack_vars: &HashMap<String, Value>,
        resolution: &mut HashMap<LayerId, HashMap<String, String>>,
        mut sink: Option<&mut EdgeSink>,
    ) -> HashMap<LayerId, SublayerEdges> {
        let mut edges: HashMap<LayerId, SublayerEdges> = HashMap::new();
        let mut visited: HashSet<LayerId> = HashSet::new();
        let mut work = vec![root];
        while let Some(id) = work.pop() {
            if !visited.insert(id) {
                continue;
            }
            let resolved = self.resolve_edges(id, stack_vars, resolution, sink.as_deref_mut());
            for &(child, _) in resolved.iter().rev() {
                work.push(child);
            }
            edges.insert(id, resolved);
        }
        edges
    }

    /// The session layer's own `expressionVariables` — the overrides the root
    /// stage stack composes over the stage root layer's own (C++
    /// `PcpExpressionVariables` reads the root and session layers, not their
    /// sublayers). Seeds the root layer's `${VAR}` sublayer resolution (see
    /// [`rebuild_sublayer_stacks`](Self::rebuild_sublayer_stacks)). Empty when
    /// the session root authors none, the common case that keeps the root on
    /// the sessionless path.
    ///
    /// The session root is the first session layer; a muted session root
    /// contributes nothing, matching the members the root stack drops. The
    /// session root is `order[0]`, the top of the session region, so muting
    /// drops it exactly when it is itself muted.
    fn session_expression_variables(&self) -> HashMap<String, Value> {
        match self.session_layers().first() {
            Some(&session_root) if !self.is_muted(session_root) => {
                expr::read_variables(self.read_view().layer(session_root).data())
                    .map(|dict| dict.into_owned())
                    .unwrap_or_default()
            }
            _ => HashMap::new(),
        }
    }

    /// The stage root stack's expression variables read regardless of muting:
    /// the stage root layer's own overlaid by the session root's own (session
    /// wins). The structural walk
    /// [`expression_ancestry_edges`](Self::expression_ancestry_edges) resolves
    /// the root stage stack's `${VAR}` sublayers against this one set (both
    /// regions of a single stack, C++ `PcpExpressionVariables`), so muting a
    /// layer leaves the walk's edges unchanged: the ancestor set is identical
    /// before a mute and after the matching unmute. The composition context a
    /// muted session root drops out of is
    /// [`stack_variables`](super::GraphState::stack_variables).
    pub(super) fn root_stack_structural_vars(&self) -> HashMap<String, Value> {
        let session = match self.session_layers().first() {
            Some(&session_root) => expr::read_variables(self.read_view().layer(session_root).data())
                .map(|dict| dict.into_owned())
                .unwrap_or_default(),
            None => HashMap::new(),
        };
        match self.root {
            Some(root) => expr::stack_variables(self.read_view().layer(root).data(), &session).unwrap_or_default(),
            None => session,
        }
    }

    /// The context-free members of the stack rooted at `root`, composing
    /// offsets and pruning muted layers over the shared
    /// [`LayerNode::children`]. The fast path
    /// [`stack_members_uncached`](Self::stack_members_uncached) takes when the
    /// stack has no expression sublayer
    /// ([`has_expr_sublayer`](Self::has_expr_sublayer)).
    fn collect_plain(&self, root: LayerId) -> Vec<(LayerId, LayerOffset)> {
        let muted = &self.muted;
        let nodes = &self.nodes;
        let mut members = Vec::new();
        let mut ancestors = HashSet::new();
        collect_sublayers(
            root,
            LayerOffset::IDENTITY,
            &mut members,
            &mut ancestors,
            |id| muted.contains_key(&id),
            |id| nodes.get(&id).map_or(&[][..], |n| n.children.as_slice()),
        );
        members
    }

    /// Forgets the recorded failure of every failed sublayer entry and demands
    /// each again, for the stage's load barrier: a `subLayers` or
    /// `expressionVariables` edit can select a repaired asset again, and no
    /// prim index records a sublayer's failure for its rebuild to retry.
    /// Called once the stacks the edit
    /// stranded are swept, so no entry is demanded for a stack nothing uses.
    ///
    /// Returns the demands with the assets whose failures it forgot, which
    /// a prim index may have recorded too.
    pub(crate) fn retry_failed_sublayers(&mut self) -> (Vec<SublayerDemand>, HashSet<String>) {
        let demands = self.requeue_failed_sublayers();
        let mut forgotten = HashSet::new();
        for demand in &demands {
            let asset = self
                .read_view()
                .shared()
                .absolute_path(demand.parent, &demand.evaluated);
            if self.state.failed_loads.remove(&asset).is_some() {
                forgotten.insert(asset);
            }
        }
        (demands, forgotten)
    }

    /// The layer ids + effective offsets of the root-sourced sublayer stack
    /// rooted at `root_layer` (spec 10.3.1.1) — its sublayer edges resolved
    /// under the layer's own `expressionVariables` overlaid by the stage root
    /// stack's composed set (a stack with no explicit override source composes
    /// under the root's, C++ `PcpExpressionVariables`), the depth-first
    /// pre-order walk with offsets composed through nested sublayers. A layer
    /// that sublayers itself transitively is a cycle and is skipped; an
    /// off-path duplicate is expanded again. Empty for an unknown layer.
    ///
    /// The query goes through the same expansion policy as a rebuilt stack
    /// ([`stack_members_uncached`](Self::stack_members_uncached)): it reads the
    /// registry's interned `{root_layer, Root}` instance when one exists, and
    /// otherwise composes on demand with a scratch resolution cache — so a
    /// sublayer diamond whose shared layer resolves `${VAR}` differently per
    /// arm expands per ancestry here exactly as it does in the interned
    /// members. A variable a layer inherits only from a parent that sublayers
    /// it is not in scope — those members appear in the parent's stack, not in
    /// the layer's own.
    pub(crate) fn sublayer_stack(&self, root_layer: LayerId) -> Cow<'_, [(LayerId, LayerOffset)]> {
        if let Some(id) = self.stacks.lookup_target(root_layer, VarsSource::Root) {
            return Cow::Borrowed(self.stacks.members(id));
        }
        if !self.nodes.contains_key(&root_layer) {
            return Cow::Borrowed(&[]);
        }
        // Only a `${VAR}` sublayer reads the stack's variables — the layer's
        // own seeded by the root stack's composed set; the plain fast path
        // never touches them. A true `has_expr_sublayer` implies an edge build
        // ran, which minted the root stack first, so its composed set is
        // present.
        let stack_vars = if self.has_expr_sublayer(root_layer) {
            let seed = self.stacks.expression_variables(LayerStackId::ROOT);
            self.composed_stack_vars(root_layer, seed)
        } else {
            HashMap::new()
        };
        let mut resolution = HashMap::new();
        Cow::Owned(self.stack_members_uncached(root_layer, &stack_vars, &mut resolution, None))
    }

    /// Rebuilds the sublayer edges and relocate data from the current layer
    /// data, refreshing both [`cycles`](super::state::GraphDiagnostics::cycles)
    /// and [`relocates`](super::state::GraphDiagnostics::relocates). Called
    /// after a `subLayers`/`subLayerOffsets` edit, where the graph's edges may
    /// be stale.
    ///
    /// `edited` names the layers whose root metadata the edit authored;
    /// together with the edges the rebuild finds changed, it scopes the stack
    /// re-resolution to the instances the change can affect. `None` re-resolves
    /// every stack. Layers that joined the graph are wired by
    /// [`wire_joined`](Self::wire_joined).
    ///
    /// Returns the affected layer set the caller drops cached indices against —
    /// the layers whose composed edges shifted (unioned with `edited`) plus
    /// those whose relocate pairs changed, so eviction covers exactly the
    /// stacks the rebuild re-resolved; empty when `edited` is `None` apart from
    /// the relocate set (a full pass scopes nothing) — together with the
    /// [`StackVarsDelta`]s the stack rebuild emitted, which only an
    /// `expressionVariables` edit's change processing consumes.
    pub(crate) fn recompute_sublayers(&mut self, edited: Option<&HashSet<LayerId>>) -> SublayerRecompute {
        let scope = edited.map_or(EdgeScope::All, EdgeScope::Edited);
        let (affected, vars_deltas) = self.build_sublayer_edges(scope);
        let mut affected = affected.unwrap_or_default();
        affected.extend(self.recompute_relocates());
        SublayerRecompute { affected, vars_deltas }
    }

    /// Wires the layers in `joined`, which just joined the graph, into the
    /// sublayer edges and the composed stacks. Only the joined layers and the
    /// parents whose entries a join can take over are re-resolved, and only
    /// the stacks reaching a changed edge or open to a join
    /// ([`SublayerState::unsettled`]) recompose; a layer that joined earlier
    /// keeps the edges it has.
    ///
    /// Returns the layers whose relocate pairs changed, which the caller drops
    /// cached indices against. Relocates are revalidated when a loaded layer
    /// holds valid pairs or a joined layer authors some. A joined layer
    /// authoring none still opens a conflict scope over the loaded layers it
    /// sublayers.
    pub(crate) fn wire_joined(&mut self, joined: &HashSet<LayerId>) -> HashSet<LayerId> {
        // Stack deltas matter only to `expressionVariables` change processing,
        // which a join is not.
        let _ = self.build_sublayer_edges(EdgeScope::Joined(joined));
        let joined_relocates = {
            let view = self.read_view();
            joined.iter().any(|id| !view.layer(*id).relocates().is_empty())
        };
        if self.has_relocates || joined_relocates {
            self.recompute_relocates()
        } else {
            HashSet::new()
        }
    }

    /// The variable names whose value differs between the interned
    /// expression-variable contexts `old` and `new` — how change processing
    /// resolves a [`StackVarsDelta`]'s before/after pair into the C++
    /// changed-name predicate
    /// (`PcpChanges::_DidChangeLayerStackExpressionVariables`).
    pub(crate) fn changed_var_names(&self, old: ExprVarId, new: ExprVarId) -> HashSet<String> {
        self.stacks.changed_var_names(old, new)
    }

    /// The variable names the stack's `${VAR}` `subLayers` entries read when
    /// its members were last composed. A variable edit hitting one of these can
    /// swap the stack's membership, so change processing treats it as
    /// significant for every prim using the stack (C++
    /// `GetExpressionVariableDependencies`).
    pub(crate) fn stack_sublayer_var_deps(&self, id: LayerStackId) -> &HashSet<String> {
        self.stacks.sublayer_var_deps(id)
    }

    /// Each stack's sublayer errors ([`SublayerState::errors`]), the root
    /// stack's first, then each stack's in the order of its
    /// [`stack_identity`](super::GraphState::stack_identity): its root layer's
    /// identifier, then its variable source chain's. The order depends only
    /// on which stacks are composed.
    pub(super) fn stack_errors(&self) -> Vec<(LayerStackId, &Diagnostics)> {
        let mut stacks: Vec<(LayerStackId, &Diagnostics)> =
            self.sublayers.errors.iter().map(|(&id, errors)| (id, errors)).collect();
        stacks.sort_by_cached_key(|&(id, _)| {
            let identity = match self.stack_identity(id) {
                StackIdentity::Root => None,
                StackIdentity::Target { root, source_chain } => Some((root, source_chain)),
            };
            (identity, id)
        });
        stacks
    }

    /// [`resolve_sublayer`](Self::resolve_sublayer) for a demanded sublayer
    /// entry at the load barrier, over the graph's own memo
    /// ([`SublayerState::resolution`]): the entry resolves to the layer the
    /// barrier already interned, or yields the anchored identifier to open.
    pub(crate) fn refresh_demanded_sublayer(&mut self, parent: LayerId, sub_path: &str) -> Result<LayerId, String> {
        let mut resolution = mem::take(&mut self.state.sublayers.resolution);
        let resolved = self.resolve_sublayer(parent, sub_path, &mut resolution);
        self.state.sublayers.resolution = resolution;
        resolved.map(|(id, _)| id)
    }
}

/// Depth-first pre-order walk of a sublayer subtree, composing each hop's
/// offset and pruning muted layers, the shared traversal behind every composed
/// stack. `children_of` supplies a layer's resolved sublayer edges — the shared
/// context-free [`LayerNode::children`], or a stack's expression-resolved edges
/// — so both build paths stay locked together. Runs on an explicit work stack
/// so a deep chain does not overflow the native stack; an `Exit` frame pops the
/// layer back out of the `ancestors` path after its subtree. A layer that
/// sublayers itself transitively is a cycle and is skipped; an off-path
/// duplicate (a sublayer diamond) is expanded again.
fn collect_sublayers<'a>(
    root: LayerId,
    effective: LayerOffset,
    members: &mut Vec<(LayerId, LayerOffset)>,
    ancestors: &mut HashSet<LayerId>,
    is_muted: impl Fn(LayerId) -> bool,
    children_of: impl Fn(LayerId) -> &'a [(LayerId, LayerOffset)],
) {
    enum Step {
        Enter(LayerId, LayerOffset),
        Exit(LayerId),
    }
    let mut work = vec![Step::Enter(root, effective)];
    while let Some(step) = work.pop() {
        let (id, effective) = match step {
            Step::Exit(id) => {
                ancestors.remove(&id);
                continue;
            }
            Step::Enter(id, effective) => (id, effective),
        };
        // A muted layer contributes nothing: skip it and its whole subtree.
        if is_muted(id) {
            continue;
        }
        members.push((id, effective));
        ancestors.insert(id);
        work.push(Step::Exit(id));
        for &(child, edge_offset) in children_of(id).iter().rev() {
            if !ancestors.contains(&child) {
                work.push(Step::Enter(child, effective.concatenate(&edge_offset)));
            }
        }
    }
}

/// The asset path a sublayer load diagnostic names and the identifier of the
/// layer that authored it, or `None` for any other diagnostic.
pub(super) fn sublayer_source(diagnostic: &CompositionDiagnostic) -> Option<(&String, &String)> {
    match diagnostic {
        CompositionDiagnostic::UnresolvedSublayer {
            asset_path,
            introduced_by,
        }
        | CompositionDiagnostic::MalformedSublayer {
            asset_path,
            introduced_by,
            ..
        } => Some((asset_path, introduced_by)),
        _ => None,
    }
}

/// The identifier of the layer that introduced a sublayer diagnostic (an
/// unresolvable or malformed sublayer, or a sublayer expression that does not
/// evaluate), or `None` for any other diagnostic.
pub(in crate::pcp) fn sublayer_introducer(diagnostic: &CompositionDiagnostic) -> Option<&String> {
    match diagnostic {
        CompositionDiagnostic::InvalidExpression {
            context: ExpressionContext::Sublayer,
            source_layer,
            ..
        } => Some(source_layer),
        _ => sublayer_source(diagnostic).map(|(_, introduced_by)| introduced_by),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcp::layer_graph::tests::{edit_layer, expr_vars, join, set_expr_var};
    use crate::sdf;

    /// A variable authored on a **sublayer** is ignored: a layer stack's
    /// expression variables come from its root layer, not its sublayers (C++
    /// `PcpExpressionVariables`). `a` sublayers the root and authors `V`, but
    /// `b`'s `${V}` sublayer resolves against the stack root's variables (none
    /// here), so it does not resolve and `leaf` never enters the stack.
    #[test]
    fn sublayer_var_ignored() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["a.usda"]);
        });
        let mut a = sdf::Layer::new_in_memory("a.usda");
        set_expr_var(&mut a, "V", "leaf");
        edit_layer(&mut a, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["b.usda"]);
        });
        let mut b = sdf::Layer::new_in_memory("b.usda");
        edit_layer(&mut b, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let leaf = sdf::Layer::new_in_memory("leaf.usda");

        let graph = LayerGraph::from_layers(vec![root, a, b, leaf], 0, sdf::LayerRegistry::default());
        let root = graph.root_id().unwrap();
        let leaf = graph.id_of("leaf.usda").unwrap();
        let ids: Vec<LayerId> = graph.sublayer_stack(root).iter().map(|&(id, _)| id).collect();
        assert!(
            !ids.contains(&leaf),
            "`a` is a sublayer, so its `V` is ignored and `b`'s ${{V}} does not resolve: {ids:?}",
        );
    }

    /// A `${VAR}` root sublayer resolved by a session variable back onto the
    /// root is a cycle, and it is reported: the session-seeded root edges feed
    /// cycle detection, not just member collection, so the diagnostic surfaces
    /// rather than the edge being silently pruned.
    #[test]
    fn session_var_sublayer_cycle() {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        set_expr_var(&mut session, "WHICH", "root");
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${WHICH}.usda"`"#]);
        });
        let graph = LayerGraph::from_layers(vec![session, root], 1, sdf::LayerRegistry::default());
        assert!(
            graph
                .errors()
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::SublayerCycle { .. })),
            "the session-resolved self-sublayer is reported as a cycle: {:?}",
            graph.errors()
        );
    }

    /// A failing `${VAR}` sublayer expression — a bare reference to an
    /// undefined variable errors, where a quoted string substitutes the name in
    /// place — records one `InvalidExpression` diagnostic with the sublayer
    /// context from the stack's contextual re-resolution (C++
    /// `_BuildLayerStack`); the context-free edge pass stays silent. Authoring
    /// the variable clears it on the next rebuild.
    #[test]
    fn sublayer_expr_error_reported() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["`${WHICH}`"]);
        });
        let sub = sdf::Layer::new_in_memory("sub.usda");
        let mut graph = LayerGraph::from_layers(vec![root, sub], 0, sdf::LayerRegistry::default());
        let errors = graph.errors();
        let expression_errors = errors
            .iter()
            .filter(|e| {
                matches!(
                    e,
                    CompositionDiagnostic::InvalidExpression {
                        context: ExpressionContext::Sublayer,
                        ..
                    }
                )
            })
            .count();
        assert_eq!(
            expression_errors, 1,
            "one failing evaluation, one diagnostic: {errors:?}"
        );

        let root_id = graph.root_id().unwrap();
        graph
            .handle(root_id)
            .edit(|e| e.set_expression_variables(expr_vars("WHICH", "sub.usda")))
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([root_id])));
        assert!(
            graph.errors().is_empty(),
            "authoring WHICH resolves the expression and clears the diagnostic"
        );
        let sub_id = graph.id_of("sub.usda").unwrap();
        assert!(
            graph.root_layer_stack().iter().any(|&(id, _)| id == sub_id),
            "the resolved selection joins the root stack"
        );
    }

    /// A degenerate empty `subLayers` entry names nothing to open: it resolves
    /// to no edge and records no load demand.
    #[test]
    fn empty_entry_no_demand() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([""]);
        });
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        assert!(graph.take_sublayer_demands().is_empty());
    }

    /// An anonymous parent's unresolved entry records a load demand like any
    /// other parent's: the entry resolves without an anchor, as C++
    /// `SdfComputeAssetPathRelativeToLayer` does for an anonymous layer.
    #[test]
    fn anon_parent_demands() {
        let mut root = sdf::Layer::new_anonymous("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["ghost.usda"]);
        });
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        let demands = graph.take_sublayer_demands();
        assert_eq!(demands.len(), 1);
        assert_eq!(demands[0].evaluated, "ghost.usda");
    }

    /// A variable authored on a session **sublayer** is ignored; only the
    /// session root layer's own reaches the root stack (C++
    /// `PcpExpressionVariables` reads the session layer, not its sublayers).
    /// The mirror — the session root itself authoring the variable — does
    /// apply.
    #[test]
    fn session_sublayer_var_ignored() {
        let sublayer_authored = |on_root: bool| -> bool {
            let mut session = sdf::Layer::new_in_memory("session.usda");
            if on_root {
                set_expr_var(&mut session, "V", "leaf");
            }
            edit_layer(&mut session, |e| {
                e.pseudo_root_mut().unwrap().set_sublayers(["session_sub.usda"]);
            });
            let mut session_sub = sdf::Layer::new_in_memory("session_sub.usda");
            if !on_root {
                set_expr_var(&mut session_sub, "V", "leaf");
            }
            let mut root = sdf::Layer::new_in_memory("root.usda");
            edit_layer(&mut root, |e| {
                e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
            });
            let leaf = sdf::Layer::new_in_memory("leaf.usda");
            let graph =
                LayerGraph::from_layers(vec![session, session_sub, root, leaf], 2, sdf::LayerRegistry::default());
            let leaf_id = graph.id_of("leaf.usda").unwrap();
            graph.root_layer_stack().iter().any(|&(id, _)| id == leaf_id)
        };
        assert!(
            !sublayer_authored(false),
            "a session sublayer's V is ignored, so the root's `${{V}}` does not resolve",
        );
        assert!(
            sublayer_authored(true),
            "the session root's own V applies, so the root's `${{V}}` resolves",
        );
    }

    /// A stack uses its **root** layer's own variables. `a` authors `V` and
    /// sublayers `b`; a stack rooted at `a` resolves `b`'s `${V}` sublayer to
    /// `leaf` (`a` is that stack's root). A stack rooted at `b` does not: `b`
    /// authors no variables, and `a` — which merely sublayers `b` — contributes
    /// none (C++ `PcpExpressionVariables`). The result is independent of `b`
    /// being interned before `a`.
    #[test]
    fn stack_root_var_applies() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut a = sdf::Layer::new_in_memory("a.usda");
        set_expr_var(&mut a, "V", "leaf");
        edit_layer(&mut a, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["b.usda"]);
        });
        let mut b = sdf::Layer::new_in_memory("b.usda");
        edit_layer(&mut b, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let leaf = sdf::Layer::new_in_memory("leaf.usda");

        // `root` sublayers none of them, so `a`/`b`/`leaf` are an orphan
        // subtree; `b` precedes `a` in collection order.
        let graph = LayerGraph::from_layers(vec![root, b, a, leaf], 0, sdf::LayerRegistry::default());
        let a_id = graph.id_of("a.usda").unwrap();
        let b_id = graph.id_of("b.usda").unwrap();
        let leaf_id = graph.id_of("leaf.usda").unwrap();

        let a_stack: Vec<LayerId> = graph.sublayer_stack(a_id).iter().map(|&(id, _)| id).collect();
        assert!(
            a_stack.contains(&leaf_id),
            "`a`'s stack threads `a`'s `V` into `b`, so `b`'s ${{V}} resolves to `leaf`: {a_stack:?}",
        );
        let b_stack: Vec<LayerId> = graph.sublayer_stack(b_id).iter().map(|&(id, _)| id).collect();
        assert!(
            !b_stack.contains(&leaf_id),
            "`b`'s own stack has no inherited context, so its ${{V}} stays unresolved: {b_stack:?}",
        );
    }

    /// A deep single-sublayer chain composes without overflowing the native
    /// stack: the edge walk, the cycle scan, and the stack collection all run
    /// on explicit stacks. Each layer sublayers the next; the root's composed
    /// sublayer stack contains the whole chain. Only the root's stack is
    /// precomputed (the chain has one sublayer-DAG root), so this is O(n).
    #[test]
    fn deep_sublayer_chain_no_overflow() {
        crate::tf::par::tests::on_small_stack(|| {
            const DEPTH: usize = 16_000;
            let mut layers = Vec::with_capacity(DEPTH);
            for i in 0..DEPTH {
                let mut layer = sdf::Layer::new_in_memory(format!("layer{i}.usda"));
                if i + 1 < DEPTH {
                    edit_layer(&mut layer, |e| {
                        e.pseudo_root_mut()
                            .unwrap()
                            .set_sublayers([format!("layer{}.usda", i + 1)]);
                    });
                }
                layers.push(layer);
            }
            let graph = LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::default());
            let root_id = graph.root_id().unwrap();
            assert_eq!(graph.sublayer_stack(root_id).len(), DEPTH, "the whole chain composes");
        });
    }

    /// `sublayer_stack` composes a non-precomputed layer's stack on demand: a
    /// layer that is sublayered (so not a sublayer-DAG root, not precomputed)
    /// still reports its own stack when queried — the case of a layer that is
    /// both sublayered and used as a reference/payload target.
    #[test]
    fn sublayer_stack_computed_on_demand() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["a.usda"]);
        });
        let mut a = sdf::Layer::new_in_memory("a.usda");
        edit_layer(&mut a, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["b.usda"]);
        });
        let b = sdf::Layer::new_in_memory("b.usda");

        let graph = LayerGraph::from_layers(vec![root, a, b], 0, sdf::LayerRegistry::default());
        let a_id = graph.id_of("a.usda").unwrap();
        let b_id = graph.id_of("b.usda").unwrap();
        // `a` is sublayered by root, so it is not a precomputed DAG root.
        let ids: Vec<LayerId> = graph.sublayer_stack(a_id).iter().map(|&(id, _)| id).collect();
        assert_eq!(ids, vec![a_id, b_id], "a's stack composes on demand");
    }

    /// A `${VAR}` sublayer on a reference/payload target resolves against the
    /// expression variables inherited across the arc, held on the target's
    /// source-keyed stack instance. The root-sourced
    /// [`sublayer_stack`](LayerGraph::sublayer_stack) (no variables anywhere in
    /// the root stack) cannot resolve it; the instance interned for an arc from
    /// a var-authoring source can.
    #[test]
    fn contextual_var_sublayer() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "over");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let over = sdf::Layer::new_in_memory("over.usda");

        let mut graph = LayerGraph::from_layers(vec![root, src, target, over], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();
        let over = graph.id_of("over.usda").unwrap();

        let ids: Vec<LayerId> = graph.sublayer_stack(target).iter().map(|&(id, _)| id).collect();
        assert!(!ids.contains(&over), "the root-sourced stack cannot resolve `${{V}}`");

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let id = graph.intern_external(target, src_stack).0;
        let ids: Vec<LayerId> = graph.layer_stack(id).iter().map(|&(id, _)| id).collect();
        assert!(
            ids.contains(&over),
            "the contextual instance resolves the `${{V}}` sublayer edge"
        );
    }

    /// The same `${VAR}`-sublayer target reached from two sources authoring
    /// different variables resolves its sublayer independently: each source
    /// gets its own stack instance with its own resolved member.
    #[test]
    fn contextual_var_sublayer_per_context() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut sa = sdf::Layer::new_in_memory("sa.usda");
        set_expr_var(&mut sa, "V", "a");
        let mut sb = sdf::Layer::new_in_memory("sb.usda");
        set_expr_var(&mut sb, "V", "b");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let a = sdf::Layer::new_in_memory("a.usda");
        let b = sdf::Layer::new_in_memory("b.usda");

        let mut graph = LayerGraph::from_layers(vec![root, sa, sb, target, a, b], 0, sdf::LayerRegistry::default());
        let sa = graph.id_of("sa.usda").unwrap();
        let sb = graph.id_of("sb.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();
        let a = graph.id_of("a.usda").unwrap();
        let b = graph.id_of("b.usda").unwrap();

        let sa_stack = graph.intern_external(sa, LayerStackId::ROOT).0;
        let sb_stack = graph.intern_external(sb, LayerStackId::ROOT).0;
        let ia = graph.intern_external(target, sa_stack).0;
        let ib = graph.intern_external(target, sb_stack).0;
        assert_ne!(ia, ib, "different sources get distinct instances");

        let members = |id| {
            graph
                .layer_stack(id)
                .iter()
                .map(|&(layer, _)| layer)
                .collect::<Vec<_>>()
        };
        assert!(
            members(ia).contains(&a) && !members(ia).contains(&b),
            "V=a resolves a.usda"
        );
        assert!(
            members(ib).contains(&b) && !members(ib).contains(&a),
            "V=b resolves b.usda"
        );
    }

    /// The stored composed set is the target root's own variables overlaid by
    /// the seed (seed winning), and an `expressionVariables` edit on the target
    /// root refreshes it through the scoped rebuild.
    #[test]
    fn stored_composed_refreshed() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "W", "x");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        set_expr_var(&mut target, "V", "a");
        let mut graph = LayerGraph::from_layers(vec![root, src, target], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let id = graph.intern_external(target, src_stack).0;
        assert_eq!(
            graph.stack_variables(id),
            &HashMap::from([
                ("V".to_string(), Value::String("a".to_string())),
                ("W".to_string(), Value::String("x".to_string())),
            ]),
            "the stored set is the target's own V overlaid by the source's W"
        );

        graph
            .handle(target)
            .edit(|e| e.set_expression_variables(expr_vars("V", "b")))
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([target])));
        assert_eq!(
            graph.stack_variables(id),
            &HashMap::from([
                ("V".to_string(), Value::String("b".to_string())),
                ("W".to_string(), Value::String("x".to_string())),
            ]),
            "editing the target root's V refreshes the stored set in place"
        );
    }

    /// An `expressionVariables` edit on a source stack's root refreshes every
    /// stack keyed by it in place: the seed is read live from the source
    /// instance during the rebuild, so the dependent's stored composed set and
    /// members follow the edit while its id — and thus its arc keying — stays
    /// stable.
    #[test]
    fn source_chain_rebuild() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "a");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let a = sdf::Layer::new_in_memory("a.usda");
        let b = sdf::Layer::new_in_memory("b.usda");
        let mut graph = LayerGraph::from_layers(vec![root, src, target, a, b], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();
        let a = graph.id_of("a.usda").unwrap();
        let b = graph.id_of("b.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let t_stack = graph.intern_external(target, src_stack).0;
        let members = |graph: &LayerGraph, id: LayerStackId| -> Vec<LayerId> {
            graph.layer_stack(id).iter().map(|&(l, _)| l).collect()
        };
        assert!(members(&graph, t_stack).contains(&a), "V=a selects a.usda");

        graph
            .handle(src)
            .edit(|e| e.set_expression_variables(expr_vars("V", "b")))
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([src])));

        let (resolved, fresh) = graph.intern_external(target, src_stack);
        assert!(!fresh, "the edit re-keys nothing; the instance is reused");
        assert_eq!(resolved, t_stack, "the arc still resolves the same instance");
        assert_eq!(
            graph.stack_variables(t_stack),
            &HashMap::from([("V".to_string(), Value::String("b".to_string()))]),
            "the stored composed set follows the source edit"
        );
        let m = members(&graph, t_stack);
        assert!(
            m.contains(&b) && !m.contains(&a),
            "the members re-resolve under the new seed: {m:?}"
        );
    }

    /// The arms of a sublayer diamond: `x_arm` and `y_arm` each author a
    /// conflicting `V` on themselves and sublayer `shared`, whose `${V}`
    /// sublayer resolves against the stack root's variables — not these
    /// sublayer-authored ones. Add them under a root that sublayers
    /// `[x_arm.usda, y_arm.usda]`.
    fn diamond_arms() -> Vec<sdf::Layer> {
        let mut x_arm = sdf::Layer::new_in_memory("x_arm.usda");
        set_expr_var(&mut x_arm, "V", "x_leaf");
        edit_layer(&mut x_arm, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["shared.usda"]);
        });
        let mut y_arm = sdf::Layer::new_in_memory("y_arm.usda");
        set_expr_var(&mut y_arm, "V", "y_leaf");
        edit_layer(&mut y_arm, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["shared.usda"]);
        });
        let mut shared = sdf::Layer::new_in_memory("shared.usda");
        edit_layer(&mut shared, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let x_leaf = sdf::Layer::new_in_memory("x_leaf.usda");
        let y_leaf = sdf::Layer::new_in_memory("y_leaf.usda");
        vec![x_arm, y_arm, shared, x_leaf, y_leaf]
    }

    /// A sublayer diamond whose two arms author conflicting `${V}` values
    /// resolves to neither leaf: the arms are sublayers, so their `V` is
    /// ignored (a stack's variables come from its root, C++
    /// `PcpExpressionVariables`) and `shared`'s `${V}` has nothing to resolve
    /// against. The public `sublayer_stack` query and the composed
    /// `root_layer_stack` agree, both going through the one stack-level
    /// expansion.
    #[test]
    fn diamond_sublayer_vars_ignored() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["x_arm.usda", "y_arm.usda"]);
        });
        let mut layers = vec![root];
        layers.extend(diamond_arms());
        let graph = LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::default());
        let x_leaf = graph.id_of("x_leaf.usda").unwrap();
        let y_leaf = graph.id_of("y_leaf.usda").unwrap();

        let ids: Vec<LayerId> = graph.root_layer_stack().iter().map(|&(id, _)| id).collect();
        assert!(
            !ids.contains(&x_leaf) && !ids.contains(&y_leaf),
            "the arms' `V` is sublayer-authored, so `${{V}}` resolves to neither leaf: {ids:?}",
        );

        let root_id = graph.root_id().unwrap();
        let queried: Vec<LayerId> = graph.sublayer_stack(root_id).iter().map(|&(id, _)| id).collect();
        assert_eq!(queried, ids, "sublayer_stack matches the composed root stack");
    }

    /// Overrides win over the stack root's own variables, but an unrelated
    /// override leaves the root's variable in place (C++
    /// `PcpExpressionVariables`). A reference target authoring `V=a` and a
    /// `${V}` sublayer resolves to `b` under a source authoring `V=b`, and back
    /// to `a` under a source authoring an unrelated variable.
    #[test]
    fn override_precedence() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut over = sdf::Layer::new_in_memory("over.usda");
        set_expr_var(&mut over, "V", "b");
        let mut unrelated = sdf::Layer::new_in_memory("unrelated.usda");
        set_expr_var(&mut unrelated, "OTHER", "z");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        set_expr_var(&mut target, "V", "a");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let a = sdf::Layer::new_in_memory("a.usda");
        let b = sdf::Layer::new_in_memory("b.usda");
        let mut graph = LayerGraph::from_layers(
            vec![root, over, unrelated, target, a, b],
            0,
            sdf::LayerRegistry::default(),
        );
        let over = graph.id_of("over.usda").unwrap();
        let unrelated = graph.id_of("unrelated.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();
        let a_id = graph.id_of("a.usda").unwrap();
        let b_id = graph.id_of("b.usda").unwrap();

        let members = |graph: &LayerGraph, id: LayerStackId| -> Vec<LayerId> {
            graph.layer_stack(id).iter().map(|&(l, _)| l).collect()
        };

        let over_stack = graph.intern_external(over, LayerStackId::ROOT).0;
        let id = graph.intern_external(target, over_stack).0;
        let m = members(&graph, id);
        assert!(
            m.contains(&b_id) && !m.contains(&a_id),
            "the source's V=b wins over the root's V=a: {m:?}"
        );

        let unrelated_stack = graph.intern_external(unrelated, LayerStackId::ROOT).0;
        let id = graph.intern_external(target, unrelated_stack).0;
        let m = members(&graph, id);
        assert!(
            m.contains(&a_id) && !m.contains(&b_id),
            "an unrelated override keeps the root's V=a: {m:?}"
        );
    }

    /// A `${VAR}` sublayer resolved by a **root**-authored variable back to an
    /// ancestor is a cycle, and it is reported once. The root authors
    /// `BACK=root` and sublayers `a`, whose `${BACK}` sublayer resolves to
    /// `root.usda`, closing a `root → a → root` cycle. Each layer still
    /// composes once.
    #[test]
    fn root_var_sublayer_cycle() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        set_expr_var(&mut root, "BACK", "root");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["a.usda"]);
        });
        let mut a = sdf::Layer::new_in_memory("a.usda");
        edit_layer(&mut a, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${BACK}.usda"`"#]);
        });

        let graph = LayerGraph::from_layers(vec![root, a], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        let a_id = graph.id_of("a.usda").unwrap();

        let cycles = graph
            .errors()
            .iter()
            .filter(|e| matches!(e, CompositionDiagnostic::SublayerCycle { .. }))
            .count();
        assert_eq!(cycles, 1, "the root<->a cycle is reported once: {:?}", graph.errors());

        let ids: Vec<LayerId> = graph.root_layer_stack().iter().map(|&(id, _)| id).collect();
        assert_eq!(
            ids.iter().filter(|&&id| id == root_id).count(),
            1,
            "root composes once: {ids:?}"
        );
        assert_eq!(
            ids.iter().filter(|&&id| id == a_id).count(),
            1,
            "a composes once: {ids:?}"
        );
    }

    /// Editing the **stack root**'s `expressionVariables` re-resolves its
    /// `${V}` sublayer: the root is a member of its stack, so the scoped
    /// rebuild recomposes it. (A sublayer's variables would be ignored; only
    /// the root's apply.)
    #[test]
    fn edit_root_var_rebuilds() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        set_expr_var(&mut root, "V", "leaf");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let leaf = sdf::Layer::new_in_memory("leaf.usda");
        let leaf2 = sdf::Layer::new_in_memory("leaf2.usda");
        let mut graph = LayerGraph::from_layers(vec![root, leaf, leaf2], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        let leaf = graph.id_of("leaf.usda").unwrap();
        let leaf2 = graph.id_of("leaf2.usda").unwrap();

        let ids: Vec<LayerId> = graph.root_layer_stack().iter().map(|&(id, _)| id).collect();
        assert!(
            ids.contains(&leaf) && !ids.contains(&leaf2),
            "the root's V starts at leaf: {ids:?}"
        );

        graph
            .handle(root_id)
            .edit(|e| e.set_expression_variables(expr_vars("V", "leaf2")))
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([root_id])));

        let ids: Vec<LayerId> = graph.root_layer_stack().iter().map(|&(id, _)| id).collect();
        assert!(
            ids.contains(&leaf2) && !ids.contains(&leaf),
            "the edit to the root's V re-resolves `${{V}}` to leaf2: {ids:?}",
        );
    }

    /// A plain target stack, rebuilt after an edit adds a branch reaching an
    /// expression sublayer, picks it up: `has_expr_sublayer` gates on the
    /// current `children`, and the branch's `${V}` resolves against the target
    /// root's own variable.
    #[test]
    fn plain_target_new_branch() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        set_expr_var(&mut target, "V", "leaf");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["base.usda"]);
        });
        let base = sdf::Layer::new_in_memory("base.usda");
        let mut expr_mid = sdf::Layer::new_in_memory("expr_mid.usda");
        edit_layer(&mut expr_mid, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let leaf = sdf::Layer::new_in_memory("leaf.usda");
        let mut graph = LayerGraph::from_layers(
            vec![root, target, base, expr_mid, leaf],
            0,
            sdf::LayerRegistry::default(),
        );
        let target_id = graph.id_of("target.usda").unwrap();
        let base_id = graph.id_of("base.usda").unwrap();
        let leaf = graph.id_of("leaf.usda").unwrap();

        // `target` is a DAG root, so its plain stack is interned; no expression
        // sublayer is reachable yet.
        let ids: Vec<LayerId> = graph.sublayer_stack(target_id).iter().map(|&(id, _)| id).collect();
        assert!(!ids.contains(&leaf), "no expression branch reachable yet: {ids:?}");

        // Add the expression branch under `base` and rebuild with `base`
        // edited: it is a member of the interned target stack, so that stack
        // rebuilds.
        graph
            .handle(base_id)
            .edit(|e| {
                e.pseudo_root_mut()?.set_sublayers(["expr_mid.usda"]);
                Ok(())
            })
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([base_id])));

        let ids: Vec<LayerId> = graph.sublayer_stack(target_id).iter().map(|&(id, _)| id).collect();
        assert!(
            ids.contains(&leaf),
            "the rebuilt target reaches `${{V}}` and resolves it against the target root's V: {ids:?}",
        );
    }

    /// A sublayer interned after the first edge build is picked up on the next
    /// rebuild. `resolve_edges` resolves the authored `./leaf.usda` through the
    /// memoizing [`resolve_sublayer`](LayerGraph::resolve_sublayer) and looks
    /// the resolved identifier up live, so a target missing at first resolves
    /// once it is interned — the cache never pins the earlier miss.
    #[test]
    fn rebuild_resolves_newly_interned_sublayer() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["./leaf.usda"]);
        });
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        assert_eq!(
            graph.sublayer_stack(root_id).len(),
            1,
            "the not-yet-interned sublayer contributes no edge"
        );

        join(&mut graph, sdf::Layer::new_in_memory("leaf.usda"));
        graph.recompute_sublayers(None);
        let leaf = graph.id_of("leaf.usda").unwrap();
        let ids: Vec<LayerId> = graph.sublayer_stack(root_id).iter().map(|&(id, _)| id).collect();
        assert_eq!(
            ids,
            vec![root_id, leaf],
            "the newly interned sublayer resolves on rebuild"
        );
    }

    /// The ids of the stage root stack's members, strongest first.
    fn root_members(graph: &LayerGraph) -> Vec<LayerId> {
        graph
            .layer_stack(LayerStackId::ROOT)
            .iter()
            .map(|&(id, _)| id)
            .collect()
    }

    /// A join wires a literal sublayer entry that named no loaded layer: the
    /// parent re-resolves and the stack reaching it recomposes.
    #[test]
    fn join_wires_missing_sublayer() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["./leaf.usda"]);
        });
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();

        let (leaf, _) = join(&mut graph, sdf::Layer::new_in_memory("leaf.usda"));
        graph.wire_joined(&HashSet::from([leaf]));
        assert_eq!(root_members(&graph), vec![root_id, leaf]);
    }

    /// A join extends a stack through a `${VAR}`-selected entry, which no
    /// context-free edge names: the stack recomposes because its last
    /// composition left the entry unresolved.
    #[test]
    fn join_extends_expr_stack() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["`${WHICH}`"]);
        });
        set_expr_var(&mut root, "WHICH", "sub.usda");
        let mut graph = LayerGraph::from_layers(vec![root], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        assert_eq!(root_members(&graph), vec![root_id]);

        let (sub, _) = join(&mut graph, sdf::Layer::new_in_memory("sub.usda"));
        graph.wire_joined(&HashSet::from([sub]));
        assert_eq!(root_members(&graph), vec![root_id, sub]);
    }

    /// A layer joining under an entry's anchored identifier takes over the
    /// edge the bare in-memory fallback had resolved. On-disk files give the
    /// parent a location for its relative entry to anchor beside.
    #[test]
    fn join_takes_over_fallback() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("root.usda"), b"#usda 1.0\n").unwrap();
        std::fs::write(tmp.path().join("sub.usda"), b"#usda 1.0\n").unwrap();
        let canonical = |leaf: &str| {
            tmp.path()
                .join(leaf)
                .canonicalize()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        };
        let mut root = sdf::Layer::new(canonical("root.usda"), Box::new(sdf::Data::new()));
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["sub.usda"]);
        });
        let bare = sdf::Layer::new("sub.usda", Box::new(sdf::Data::new()));
        let mut graph = LayerGraph::from_layers(vec![root, bare], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        let bare = graph.id_of("sub.usda").unwrap();
        assert_eq!(root_members(&graph), vec![root_id, bare]);

        let (anchored, _) = join(
            &mut graph,
            sdf::Layer::new(canonical("sub.usda"), Box::new(sdf::Data::new())),
        );
        graph.wire_joined(&HashSet::from([anchored]));
        assert_eq!(root_members(&graph), vec![root_id, anchored]);
    }

    /// A joined layer authoring no relocates brings the loaded layers it
    /// sublayers into one conflict scope, and their same-target relocates are
    /// reported.
    #[test]
    fn join_scopes_relocate_conflict() {
        let reloc = |id: &str, source: &str, target: &str| {
            let mut layer = sdf::Layer::new_in_memory(id);
            edit_layer(&mut layer, |e| {
                e.set_relocates(vec![(Path::new(source).unwrap(), Path::new(target).unwrap())])
                    .unwrap();
            });
            layer
        };
        let same_target = |graph: &LayerGraph| {
            graph
                .errors()
                .iter()
                .any(|error| matches!(error, CompositionDiagnostic::SameTargetRelocations { .. }))
        };
        let root = sdf::Layer::new_in_memory("root.usda");
        let s1 = reloc("s1.usda", "/W/A", "/W/C");
        let s2 = reloc("s2.usda", "/W/B", "/W/C");
        let mut graph = LayerGraph::from_layers(vec![root, s1, s2], 0, sdf::LayerRegistry::default());
        assert!(!same_target(&graph), "s1 and s2 share no stack yet");

        let mut combo = sdf::Layer::new_in_memory("combo.usda");
        edit_layer(&mut combo, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["s1.usda", "s2.usda"]);
        });
        let (combo, _) = join(&mut graph, combo);
        graph.wire_joined(&HashSet::from([combo]));
        assert!(same_target(&graph), "combo's stack holds both relocates");
    }
}
