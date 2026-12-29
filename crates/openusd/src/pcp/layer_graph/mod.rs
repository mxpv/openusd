//! Layer DAG: the loaded layers and their sublayer structure.
//!
//! [`LayerGraph`] owns every [`sdf::Layer`] a stage depends on and the sublayer
//! edges between them, keyed by the stable [`LayerId`]. It is the Rust analog
//! of C++ `PcpLayerStack` for the layer-ownership half of composition; the
//! composition index itself lives in
//! [`IndexCache`](super::index_cache::IndexCache).
//!
//! Holding layers here (rather than inside the cache) lets a
//! [`Stage`](crate::usd::Stage) borrow the layer data and the composition index
//! independently. Composition reads the graph through a shared `&LayerGraph`
//! parameter, so every per-prim build stays a pure function of
//! `(graph, context, cached indices)`.
//!
//! A composed sublayer stack (the depth-first pre-order walk of a root's
//! sublayer edges, with offsets composed) is interned in the
//! [`LayerStackRegistry`] of the [`layer_stack`](super::layer_stack) module and
//! addressed by a [`LayerStackId`]; only composition roots get an instance, so
//! a sublayer-only layer participates through its root's members rather than
//! its own stack. The edges are always derived from each layer's `subLayers`
//! metadata by [`recompute_sublayers`](LayerGraph::recompute_sublayers): both
//! an ordinary `subLayers` authoring edit and the public
//! [`Stage::insert_layer`](crate::usd::Stage::insert_layer) /
//! [`remove_layer`](crate::usd::Stage::remove_layer) route through it, so
//! editing `subLayers` updates the edges and the metadata stays the single
//! source of truth — no DFS on every query, and no edge that fails to persist
//! on save.

use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::mem;
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;

mod mute;
mod state;
mod sublayers;
mod view;

use crate::ar::{self, ResolvedPath};
use crate::sdf::{self, LayerOffset, RelocateList};
use crate::tf;

use super::CompositionDiagnostic;
use super::diagnostics::Diagnostics;
use super::layer_stack::{LayerStackId, LayerStackRegistry, StackMarks, VarsSource};
use super::prim_index::Demand;
use super::relocates::validate_layer_relocates;

use state::GraphDiagnostics;
use sublayers::{EdgeScope, EdgeSink, SublayerState};

pub(crate) use mute::MuteChange;
pub(crate) use state::GraphState;
pub(crate) use sublayers::SublayerDemand;
pub(super) use sublayers::sublayer_introducer;
pub(crate) use view::{LayerRead, LayerView};

/// A cheap, `Copy` handle identifying a layer within a `LayerGraph`.
///
/// Graph-assigned (interned) as layers are added, not derived from content, so
/// it is unique by construction — no hashing and no collision. It is opaque:
/// resolve it back to an identifier with
/// [`Stage::layer_identifier`](crate::usd::Stage::layer_identifier). Authoring
/// callers address layers by identifier string instead; this handle is what
/// composition introspection (the [`PrimIndex`](super::PrimIndex) nodes) hands
/// back.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct LayerId(u32);

impl LayerId {
    /// A sentinel never assigned to a real layer, for degenerate fallbacks (an
    /// empty layer stack's synthetic root, an unresolvable edit target).
    pub(crate) const INVALID: LayerId = LayerId(u32::MAX);

    /// Wraps a raw graph-assigned index. Only [`LayerGraph`] mints ids in
    /// production; tests use it to build synthetic handles.
    pub(crate) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Whether this names a real layer rather than [`INVALID`](Self::INVALID).
    pub(crate) const fn is_valid(self) -> bool {
        self.0 != Self::INVALID.0
    }
}

/// Stable identity of a stage's root layer stack, by composition input.
///
/// The Rust analog of C++ `PcpLayerStackIdentifier`, which keys a
/// `PcpLayerStack` by `(rootLayer, sessionLayer, pathResolverContext)`. Two
/// stages opened from the same root and session under a resolver with the same
/// [`identity`](crate::ar::Resolver::identity) are the same composition input,
/// so their identifiers compare equal. Used to tag a stage-bound
/// [`EditTarget`](crate::usd::EditTarget) so one built against a stage's
/// composition is rejected by an unrelated stage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayerStackIdentifier {
    /// Location of the root layer: where it was read from, or the identifier
    /// of a layer read from no asset, so two layers sharing an identifier are
    /// told apart.
    pub root_layer: String,
    /// Location of the strongest session layer, if any.
    pub session_layer: Option<String>,
    /// The [`identity`](crate::ar::Resolver::identity) token of the resolver
    /// the stack's asset paths resolve through, the registry's
    /// [`ar::Dispatcher`]: the configuration they
    /// resolve under.
    pub resolver: String,
}

/// A composed layer stack by value — the transferable counterpart of the
/// graph-local `LayerStackId`, the value form of C++ `PcpLayerStackIdentifier`
/// with its recursive `expressionVariablesOverrideSource`. An arc-based edit
/// target carries one so the stack resolves by content on whichever equal-input
/// stage installs it, where the numeric handles differ. Total over every stack,
/// the root included, so capture and resolve sites need no root special case.
/// Captured by `LayerGraph::stack_identity` and resolved by
/// `LayerGraph::resolve_stack_identity`.
#[derive(Debug, Clone, PartialEq)]
pub enum StackIdentity {
    /// The stage root layer stack.
    Root,
    /// A reference/payload target stack: the target root layer plus its
    /// variable source chain — each element a source stack's target root,
    /// ordered outermost (seeded by the stage root stack) first, with an
    /// empty chain meaning the root source.
    Target {
        /// The target root layer.
        root: sdf::LayerKey,
        /// The variable source chain's target roots, outermost first.
        source_chain: Vec<sdf::LayerKey>,
    },
}

/// A layer's resolved sublayer edges in declared order: each child paired with
/// the effective layer offset for that hop (the authored `subLayerOffset` with
/// the time-codes-per-second retiming folded in, per spec 10.3.1.1 / 12.3.2).
type SublayerEdges = Vec<(LayerId, LayerOffset)>;

/// A single layer in the [`LayerGraph`].
pub(crate) struct LayerNode {
    /// The slot of the registry's store that holds the layer, which a read
    /// finds its content by.
    slot: sdf::SlotKey,
    /// The layer's identifier, which never changes while the graph holds it.
    identifier: String,
    /// The location anchoring the layer's relative asset paths, fixed with
    /// its identifier.
    anchor: Option<ResolvedPath>,
    /// This layer's context-free [`SublayerEdges`]: its `subLayers` resolved
    /// against the empty expression-variable set, so literal sublayers resolve
    /// and `${VAR}` sublayers drop out. Shared by every stack with no
    /// expression sublayer, where the members are context-independent; a stack
    /// with an expression sublayer re-resolves its subtree against the stack's
    /// variables in [`compose_stack_edges`](LayerGraph::compose_stack_edges)
    /// instead, so these are not duplicated per stack instance.
    pub children: SublayerEdges,
    /// Whether this layer authors at least one expression-valued (`${VAR}`)
    /// `subLayers` entry — a purely local property of its own `subLayers`, not
    /// its composed subtree. Recomputed by
    /// [`build_sublayer_edges`](LayerGraph::build_sublayer_edges), it lets
    /// [`has_expr_sublayer`](LayerGraph::has_expr_sublayer) decide whether a
    /// stack's members depend on the expression-variable context by reading a
    /// bool per member rather than re-decoding `subLayers`.
    pub has_expr_sublayer: bool,
    /// The structurally valid authored `layerRelocates` pairs
    /// `(source, target)` in this layer's own namespace. Stack queries apply
    /// duplicate-source and conflict rules for the ambient layer stack. Empty
    /// when the layer authors none.
    pub relocates: RelocateList,
}

/// The layers [`LayerGraph::remove_layers`] took out of the graph, held until
/// the caller drops this with every composition borrow released: each node's
/// subscription ends, then its handle drops, and the registry frees the layer
/// at its next sweep unless something else holds it. A freed layer's sinks
/// drop with it, and a sink's drop may reach the stage.
pub(crate) struct DepartedLayers {
    /// The spellings that named the layers: every name the graph knew them
    /// by, and the real paths they were read from.
    pub(crate) spellings: Vec<String>,
    /// The layers, held so no read of the store frees one early.
    _held: Vec<HeldLayer>,
}

/// A layer the graph holds open, kept beside its [`LayerNode`], which names
/// it without holding it.
struct HeldLayer {
    /// The stage's subscription to the layer's commits, ended before the
    /// handle is released (fields drop in declaration order).
    subscription: Option<sdf::Subscription>,
    /// The loaded layer, held in the registry's store.
    handle: sdf::LayerHandle,
}

impl LayerNode {
    /// A node naming the layer `handle` holds, with no edges and no
    /// relocates. The sublayer edges, expression-sublayer flag, and relocates
    /// are filled in by [`LayerGraph::recompute_sublayers`].
    fn new(handle: &sdf::LayerHandle) -> Self {
        Self {
            slot: handle.key(),
            identifier: handle.identifier().to_owned(),
            anchor: handle.anchor_location().cloned(),
            children: Vec::new(),
            has_expr_sublayer: false,
            relocates: Vec::new(),
        }
    }
}

/// The loaded layers and their sublayer DAG.
///
/// Corresponds to a simplified C++ `PcpLayerStack`: it owns the layers but not
/// the composed prim indices. Composition queries reach a layer by its
/// [`LayerId`] in O(1). It derefs to its [`GraphState`], which holds what
/// composition reads.
pub(crate) struct LayerGraph {
    /// What composition reads.
    state: GraphState,
    /// Next id to mint. Monotonic for the life of the graph, so a removed id is
    /// never reused for a different layer within a session.
    next_id: u32,
    /// Whether a stack sweep removed a stack, or a clip set released a
    /// layer ([`mark_reclaim_due`](Self::mark_reclaim_due)), since the layers
    /// were last reclaimed.
    reclaim_due: bool,
    /// The layers the last reclaim kept only for a pin that can lapse
    /// ([`Reclaimable::lapsing`]): a reclaim is due once one lapses.
    lapsing: Vec<LayerId>,
    /// The layers the graph holds open, by id: one for each node.
    held: HashMap<LayerId, HeldLayer>,
    /// Loads layers: the resolver that anchors relative asset paths and the
    /// format registry. Composition opens a reference/payload target on
    /// demand through it.
    registry: sdf::LayerRegistry,
    /// The registry's store, which holds every layer the graph's nodes name,
    /// shared with every stage on the registry. Held so a [`view`](Self::view)
    /// can borrow it for as long as it borrows the graph.
    store: Rc<sdf::LayerStore>,
}

/// What a reclaim found ([`LayerGraph::unused_layers`]).
pub(crate) struct Reclaimable {
    /// The layers nothing keeps, to leave the graph.
    pub(crate) unused: HashSet<LayerId>,
    /// The layers composition no longer uses that value clips read, to take
    /// out of composition ([`LayerGraph::remove_layers`]).
    pub(crate) demoted: HashSet<LayerId>,
    /// Whether the next reclaim runs whether or not a sweep removes a stack.
    pub(crate) retry: bool,
    /// The layers kept only for a pin that can lapse: one in `pins`, or one
    /// with unsaved edits.
    pub(crate) lapsing: Vec<LayerId>,
}

/// Which layers a reclaim ([`LayerGraph::unused_layers`]) may free.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Reclaim {
    /// Every layer nothing keeps.
    Unused,
    /// Only the muted layers still in the graph, and the sublayers only they
    /// brought in.
    Muted,
}

/// The layer stack a reference/payload arc to an external target should compose
/// against, the result of [`external_stack_id`](GraphState::external_stack_id).
/// Centralizes the stack-selection decision so the indexer and the load barrier
/// do not each re-encode it.
pub(crate) enum ExternalStack {
    /// The stack is composed and ready; compose the arc against this handle.
    Ready(LayerStackId),
    /// No instance exists yet for this `(target, source)`; the arc must record
    /// a [`Demand`] so the load barrier mints it (and opens any `${VAR}`
    /// sublayers the context resolves), after which the query re-runs.
    Demand,
}

/// Why a prior on-demand open of an asset failed, memoized in
/// [`failed_loads`](GraphState::failed_loads) so composition stops retrying
/// the asset and every referrer's diagnostic can be re-derived from it. An
/// [`Unreadable`](Self::Unreadable) failure stands until a change of the stage
/// has the asset tried again ([`LayerGraph::begin_retries`]), a retry or a
/// reload. An [`Unresolved`](Self::Unresolved) one stops the load barriers only
/// while the asset does not resolve.
#[derive(Debug, Clone)]
pub(crate) enum LoadFailure {
    /// The asset path did not resolve to a physical location.
    Unresolved,
    /// It resolved but could not be read or parsed, with what went wrong,
    /// shared by every referrer the failure is reported to.
    Unreadable(Arc<sdf::layer_registry::LoadError>),
}

/// An asset that failed to load.
#[derive(Debug, Clone)]
pub(crate) struct FailedLoad {
    /// Why its last open failed.
    failure: LoadFailure,
    /// Whether that open came after the last change of the stage
    /// ([`LayerGraph::begin_retries`]). Another is demanded as an asset never
    /// opened.
    tried: bool,
}

impl LoadFailure {
    /// Whether a prim that reported `other` reports this failure alike.
    pub(crate) fn reads_as(&self, other: &Self) -> bool {
        match (self, other) {
            (LoadFailure::Unresolved, LoadFailure::Unresolved) => true,
            (LoadFailure::Unreadable(a), LoadFailure::Unreadable(b)) => tf::error_chain(&**a) == tf::error_chain(&**b),
            _ => false,
        }
    }

    /// The per-referrer sublayer diagnostic for this failure: the entry
    /// `asset_path`, authored by `introduced_by`, names an asset that did not
    /// resolve or could not be read.
    pub(crate) fn sublayer_error(&self, asset_path: &str, introduced_by: &str) -> CompositionDiagnostic {
        match self {
            LoadFailure::Unresolved => CompositionDiagnostic::UnresolvedSublayer {
                asset_path: asset_path.to_string(),
                introduced_by: introduced_by.to_string(),
            },
            LoadFailure::Unreadable(error) => CompositionDiagnostic::MalformedSublayer {
                asset_path: asset_path.to_string(),
                introduced_by: introduced_by.to_string(),
                reason: tf::error_chain(&**error),
            },
        }
    }
}

impl LayerGraph {
    /// An empty graph that opens layers through `registry`. Layers join via
    /// [`ensure_layer`](Self::ensure_layer) in strength order (session layers
    /// first, then the root layer and the rest), and
    /// [`finalize`](Self::finalize) wires the sublayer DAG once they are all
    /// added. The recoverable layer-stack errors the graph detects (sublayer
    /// cycles, invalid relocates) are stored on it and read back through
    /// [`errors`](Self::errors). The stage builds a graph this way so it can
    /// attach a change sink to each layer as it joins.
    pub(crate) fn new(registry: sdf::LayerRegistry) -> Self {
        let state = GraphState {
            nodes: HashMap::new(),
            identifiers: HashMap::new(),
            by_slot: HashMap::new(),
            by_identifier: HashMap::new(),
            by_real_path: HashMap::new(),
            order: Vec::new(),
            session_layer_count: 0,
            root: None,
            pending_mutes: HashMap::new(),
            freed_aliases: HashMap::new(),
            muted: HashMap::new(),
            has_relocates: false,
            diagnostics: GraphDiagnostics::default(),
            resolver: registry.shared_resolver(),
            failed_loads: HashMap::new(),
            stacks: LayerStackRegistry::default(),
            sublayers: SublayerState::default(),
            eager_stacks: Vec::new(),
            clip_only: HashSet::new(),
        };
        Self {
            state,
            next_id: 0,
            reclaim_due: false,
            lapsing: Vec::new(),
            held: HashMap::new(),
            store: registry.store(),
            registry,
        }
    }

    /// Set the session/root layers and wire the sublayer DAG from each layer's
    /// authored `subLayers` metadata (resolving relocates), after the layers
    /// have been added. `root` is the stage root layer's id and
    /// `session_layer_count` the number of distinct session layers at the front
    /// of the collection. The post-add half of construction, run once every
    /// layer has joined through [`ensure_layer`](Self::ensure_layer).
    ///
    /// `session_count` counts only the distinct session-region layers that
    /// survive into [`order`](GraphState::order), so
    /// [`session_layers`](GraphState::session_layers) (which slices the prefix)
    /// never over-reads when the caller passed duplicate identifiers (the same
    /// dependency reached through both the session and root collections).
    /// `root` is captured at the original root slot rather than derived from
    /// `order`, so a root identifier that already appeared in the session
    /// collection still points at the right layer.
    pub(crate) fn finalize(&mut self, session_layer_count: usize, root: Option<LayerId>) {
        self.state.session_layer_count = session_layer_count;
        self.state.root = root;
        // A full pass returns no scoped set; finalize re-resolves every stack.
        // The first composition's vars deltas are discarded too — nothing is
        // cached yet, so there is nothing to invalidate against them.
        let _ = self.build_sublayer_edges(EdgeScope::All);
        self.mint_eager_target_stacks();
        self.recompute_relocates();
    }

    /// Adds the layer `handle` names as a node, minting a fresh [`LayerId`] and
    /// recording it in the graph's indexes and [`order`](GraphState::order).
    /// Returns `(id, fresh)`: a layer the graph already holds, whatever
    /// spelling it is asked for by, is left untouched (its existing node,
    /// children, and relocates survive) and reported as not fresh, so a
    /// re-added layer collapses onto its existing id. Callers key one-time
    /// per-layer setup (e.g. subscribing the stage's recorder) off `fresh` so
    /// a re-added layer is not set up twice. A layer held only for value
    /// clips joins composition here ([`clip_only`](GraphState::clip_only))
    /// and is reported fresh, so the caller wires it as a layer newly loaded;
    /// it is subscribed already ([`is_subscribed`](Self::is_subscribed)).
    ///
    /// The node must exist before a `subLayers` edit naming its asset path is
    /// rebuilt, so that [`build_sublayer_edges`](Self::build_sublayer_edges)'s
    /// [`find_relative`](Self::find_relative) resolves the path to it.
    pub(crate) fn ensure_layer(&mut self, layer: sdf::LoadedLayer) -> (LayerId, bool) {
        let sdf::LoadedLayer {
            identifier: requested,
            handle,
        } = layer;
        debug_assert_eq!(
            self.registry.in_memory_identifier(&requested),
            requested,
            "a layer joins the graph under its canonical identifier"
        );
        // The registry may hand back a layer it holds under another spelling
        // of the requested file, which the graph may already hold: the
        // spelling names that node.
        if let Some(&id) = self.by_slot.get(&handle.key()) {
            self.name(requested, &handle, id);
            return (id, self.state.clip_only.remove(&id));
        }
        let id = LayerId::from_raw(self.next_id);
        self.next_id += 1;
        self.state.by_slot.insert(handle.key(), id);
        if let Some(real_path) = handle.anchor_location() {
            self.state.by_real_path.insert(real_path.as_str().to_owned(), id);
        }
        let identifier = handle.identifier();
        // A layer asked for by another spelling takes its identifier only
        // where the stage finds it by it: a layer another context read under
        // the identifier is reached by its location.
        if requested != identifier
            && matches!(
                handle.found_by(identifier, ar::ResolverContext::empty()),
                Ok(Some(true))
            )
        {
            self.state.by_identifier.insert(identifier.to_owned(), id);
        }
        self.name(requested, &handle, id);
        *self.state.identifiers.entry(identifier.to_owned()).or_default() += 1;
        self.state.nodes.insert(id, LayerNode::new(&handle));
        self.held.insert(
            id,
            HeldLayer {
                subscription: None,
                handle,
            },
        );
        self.state.order.push(id);
        (id, true)
    }

    /// Names the node `id` holding the layer `handle` by `requested`, the
    /// spelling a load asked for it by. A spelling other than the layer's
    /// identifier is one the load resolved to the layer. The identifier
    /// itself names it unless the stage finds another layer by it, which an
    /// edit of the store in progress hides.
    fn name(&mut self, requested: String, handle: &sdf::LayerHandle, id: LayerId) {
        if requested != handle.identifier()
            || !matches!(
                handle.found_by(&requested, ar::ResolverContext::empty()),
                Ok(Some(false))
            )
        {
            self.state.by_identifier.insert(requested, id);
        }
    }

    /// Whether enough registry churn accumulated since the last sweep for
    /// another to be worthwhile ([`LayerStackRegistry::ripe_for_sweep`]) —
    /// the creation-churn half of the stage's sweep trigger, polled at the
    /// edit seams before [`sweep_stacks`](Self::sweep_stacks).
    pub(crate) fn sweep_ripe(&self) -> bool {
        self.stacks.ripe_for_sweep()
    }

    /// Removes every layer-stack instance `marks` did not reach — extended here
    /// with the stacks pending sublayer demands reference and the eagerly
    /// minted sublayer-DAG roots whose root is not muted, and closed over
    /// variable-source ancestry by the registry ([`LayerStackRegistry::sweep`])
    /// — and retires the removed stacks' sublayer diagnostics with them, so
    /// [`errors`](Self::errors) and
    /// [`requeue_failed_sublayers`](Self::requeue_failed_sublayers) never
    /// resurrect a reclaimed stack. The next arc deriving a reclaimed key
    /// composes a fresh instance through the ordinary demand path, re-deriving
    /// its diagnostics if the problem still exists.
    pub(crate) fn sweep_stacks(&mut self, mut marks: StackMarks) {
        self.sublayers.mark_demanded(&mut marks);
        // An eager stack whose root is muted composes nothing. It is left
        // unmarked, and the next arc to it mints it again through the demand
        // path.
        let state = &mut self.state;
        let (stacks, muted) = (&state.stacks, &state.muted);
        state
            .eager_stacks
            .retain(|&id| stacks.target_key(id).is_none_or(|(root, _)| !muted.contains_key(&root)));
        for &id in &self.eager_stacks {
            marks.mark(id);
        }
        let removed = self.state.stacks.sweep(marks);
        self.state.sublayers.retire_stacks(&removed);
        self.reclaim_due |= !removed.is_empty();
    }

    /// Makes a [`Reclaim::Unused`] reclaim due: a layer something released
    /// may now be unused.
    pub(crate) fn mark_reclaim_due(&mut self) {
        self.reclaim_due = true;
    }

    /// Whether a `reclaim` may find a layer to free: a stack sweep removed a
    /// stack since the layers were last reclaimed
    /// ([`remove_layers`](Self::remove_layers)), or the last reclaim kept a
    /// layer it may free later; or, for [`Reclaim::Muted`], a loaded layer is
    /// muted. A pin the last reclaim kept a layer for can lapse too
    /// ([`lapsed`](Self::lapsed)).
    pub(crate) fn reclaim_due(&self, reclaim: Reclaim) -> bool {
        match reclaim {
            Reclaim::Unused => self.reclaim_due,
            Reclaim::Muted => !self.muted.is_empty(),
        }
    }

    /// Whether a layer the last reclaim kept only for a pin is neither in
    /// `pins` nor has unsaved edits any more, so a reclaim may free it. The
    /// pins are asked for only when such a layer exists.
    pub(crate) fn lapsed(&self, pins: &impl Deref<Target = HashSet<LayerId>>) -> bool {
        if self.lapsing.is_empty() {
            return false;
        }
        let (pins, view) = (&**pins, self.read_view());
        let lapsed = |id: &LayerId| self.nodes.contains_key(id) && !pins.contains(id) && !view.layer(*id).is_dirty();
        self.lapsing.iter().any(lapsed)
    }

    /// The layers no live layer stack holds and nothing else keeps, for the
    /// caller to drop with [`remove_layers`](Self::remove_layers)
    /// once the stage's observers have heard of them. Kept are the root and
    /// session layers, the members of every stack the last
    /// [`sweep_stacks`](Self::sweep_stacks) left, the root of every target
    /// stack, the parents of pending sublayer demands, the layers in `kept`
    /// and `pins`, a layer with unsaved edits or no file to read it from
    /// again, and every unmuted sublayer beneath one of those other than a
    /// session layer or a target stack's root. A
    /// [`Reclaim::Muted`] returns only those among the muted layers and their
    /// sublayers.
    ///
    /// A layer in `clips`, which value clips read, is never unused: when
    /// nothing above keeps it for composition, it is returned to be demoted
    /// to clips only ([`remove_layers`](Self::remove_layers)), pinned or not.
    ///
    /// Also returns, for [`remove_layers`](Self::remove_layers), the layers
    /// kept only for a pin that can lapse, one in `pins` or one with unsaved
    /// edits, and whether to retry at the next reclaim: a
    /// [`Reclaim::Muted`] left out an unused layer.
    pub(crate) fn unused_layers(
        &self,
        mut kept: HashSet<LayerId>,
        clips: &HashSet<LayerId>,
        pins: &HashSet<LayerId>,
        reclaim: Reclaim,
    ) -> Reclaimable {
        kept.extend(self.stacks.member_layers());
        kept.extend(self.root);
        kept.extend(self.sublayers.pending_demands.iter().map(|demand| demand.parent));
        let seeds = kept.iter().copied().collect();
        // The stage owns its session layers, muted or not. A contributing
        // session layer's sublayers are root-stack members already.
        kept.extend(self.session_layers());
        // A live target stack is keyed by its root, which stays though muted:
        // the stack composes nothing from it.
        kept.extend(self.stacks.targets().into_iter().map(|(_, root, _)| root));
        self.keep_sublayers(&mut kept, seeds);
        let mut demoted: HashSet<LayerId> = clips
            .iter()
            .copied()
            .filter(|id| !kept.contains(id) && !self.clip_only.contains(id))
            .collect();
        // Only a layer nothing else keeps is read for whether it could be
        // read back: one with unsaved edits, or with no file to read it from.
        let view = self.read_view();
        let mut lapsing = Vec::new();
        let pinned: Vec<LayerId> = self
            .order
            .iter()
            .copied()
            .filter(|id| !kept.contains(id) && !clips.contains(id))
            .filter(|id| {
                let layer = view.layer(*id);
                let lapses = pins.contains(id) || layer.is_dirty();
                if lapses {
                    lapsing.push(*id);
                }
                lapses || !layer.is_rereadable()
            })
            .collect();
        let mut retry = false;
        kept.extend(&pinned);
        self.keep_sublayers(&mut kept, pinned);
        // A clip layer stays for its clip after the walk, which reaches past
        // it to the sublayers of a pinned parent.
        kept.extend(clips);
        let mut unused: HashSet<LayerId> = self.order.iter().copied().filter(|id| !kept.contains(id)).collect();
        if reclaim == Reclaim::Muted {
            // Every muted layer is a seed. The walk skips a muted child, which
            // is a seed of its own.
            let mut reach: HashSet<LayerId> = self.muted.keys().copied().collect();
            self.keep_sublayers(&mut reach, self.muted.keys().copied().collect());
            let all = unused.len() + demoted.len();
            unused.retain(|id| reach.contains(id));
            demoted.retain(|id| reach.contains(id));
            // A layer the mute did not prune leaves, or leaves composition, at
            // a later reclaim.
            retry |= unused.len() + demoted.len() < all;
        }
        Reclaimable {
            unused,
            demoted,
            retry,
            lapsing,
        }
    }

    /// Takes the layers in `dead` out of the graph, every spelling of their
    /// identifiers with them, and returns them as [`DepartedLayers`] with the
    /// identifiers that named them. Takes the layers in `demoted`, which
    /// composition no longer uses but a clip set still reads, out of
    /// composition ([`clip_only`](GraphState::clip_only)): each keeps its node
    /// and drops its sublayer edges and relocates until a composition join
    /// promotes it again. With `retry`, the next reclaim runs whether or not a
    /// sweep removes a stack; one runs too once a layer in `lapsing` lapses
    /// ([`reclaim_due`](Self::reclaim_due)).
    pub(crate) fn remove_layers(
        &mut self,
        Reclaimable {
            unused: dead,
            demoted,
            retry,
            lapsing,
        }: &Reclaimable,
    ) -> DepartedLayers {
        self.reclaim_due = *retry;
        self.lapsing.clone_from(lapsing);
        let mut departed = Vec::new();
        if dead.is_empty() && demoted.is_empty() {
            return DepartedLayers {
                spellings: departed,
                _held: Vec::new(),
            };
        }
        // Every spelling that named each departing muted layer, its identifiers
        // and its real path.
        let mut spellings: HashMap<LayerId, Vec<String>> = HashMap::new();
        let state = &mut self.state;
        let muted = &state.muted;
        // TODO(perf): this visits every spelling of every layer; a node
        // recording the spellings it was asked for by would name its own.
        state.by_identifier.retain(|identifier, id| {
            let keep = !dead.contains(id);
            if !keep {
                departed.push(identifier.clone());
                if muted.contains_key(id) {
                    spellings.entry(*id).or_default().push(identifier.clone());
                }
            }
            keep
        });
        // A departing layer's slot and real path are on its node.
        for id in dead {
            let Some(node) = state.nodes.get(id) else {
                continue;
            };
            state.by_slot.remove(&node.slot);
            state.clip_only.remove(id);
            let Some(real_path) = node.anchor.as_ref().map(ResolvedPath::as_str) else {
                continue;
            };
            if state.by_real_path.get(real_path) == Some(id) {
                state.by_real_path.remove(real_path);
                departed.push(real_path.to_owned());
                if muted.contains_key(id) {
                    spellings.entry(*id).or_default().push(real_path.to_owned());
                }
            }
        }
        self.state.order.retain(|id| !dead.contains(id));
        // A muted layer leaving the graph stays muted under its location and
        // answers to every other spelling the graph named it by.
        for id in dead {
            let Some(reported) = self.state.muted.remove(id) else {
                continue;
            };
            let key = self.identity(*id);
            for spelling in spellings.remove(id).into_iter().flatten() {
                if spelling != key {
                    self.state.freed_aliases.insert(spelling, key.clone());
                }
            }
            self.state.pending_mutes.insert(key, reported);
        }
        // The parents of a departing or demoted layer re-resolve their
        // `subLayers` once it is gone from composition: the entry reads as
        // unresolved, which a mute leaves out of the stack and the next stack
        // to use it demands again, joining it to composition.
        // TODO(perf): this scans every node's edges; an index of each layer's
        // parents would name them directly.
        let leaving = |id: &LayerId| dead.contains(id) || demoted.contains(id);
        let parents: HashSet<LayerId> = self
            .nodes
            .iter()
            .filter(|(id, node)| !leaving(id) && node.children.iter().any(|(child, _)| leaving(child)))
            .map(|(&id, _)| id)
            .collect();
        let (mut relocates, mut expr) = (false, false);
        for &id in demoted {
            if !self.state.clip_only.insert(id) {
                continue;
            }
            let node = self.state.nodes.get_mut(&id).expect("a demoted layer is in the graph");
            node.children = SublayerEdges::default();
            relocates |= !node.relocates.is_empty();
            expr |= mem::take(&mut node.has_expr_sublayer);
            self.state.sublayers.unresolved_plain.remove(&id);
            self.state.sublayers.fallback_plain.remove(&id);
        }
        let mut held = Vec::new();
        for id in dead {
            if let Some(node) = self.state.nodes.remove(id) {
                relocates |= !node.relocates.is_empty();
                expr |= node.has_expr_sublayer;
                if let Some(count) = self.state.identifiers.get_mut(&node.identifier) {
                    *count -= 1;
                    if *count == 0 {
                        self.state.identifiers.remove(&node.identifier);
                    }
                }
            }
            held.extend(self.held.remove(id));
        }
        if expr {
            self.state.sublayers.any_expr = self.nodes.values().any(|node| node.has_expr_sublayer);
        }
        self.state.sublayers.forget(dead);
        // A departed or demoted layer's relocate errors leave the diagnostics
        // with it, those of a layer whose every relocate is invalid included.
        if !parents.is_empty() {
            // Re-resolving the edges recomputes the relocates too. A kept
            // parent keeps every unmuted child unless it is muted itself (a
            // session layer or a target stack's root stays muted), so the
            // child that leaves contributes to no composed stack, and the
            // rebuild changes none: the mute filter drops the demand it files.
            // TODO(perf): this re-resolves every layer's edges, rebuilds the
            // stacks reaching the parents and revalidates every relocate, where
            // only the parents' edges changed, and `apply_mute` has just
            // rebuilt every stack.
            self.recompute_sublayers(Some(&parents));
        } else if relocates || !self.diagnostics.relocates.is_empty() {
            // TODO(perf): this revalidates every layer's relocates; a departed
            // layer retracts only its own diagnostics and pairs.
            self.recompute_relocates();
        }
        // An identifier a layer staying in the graph shares still names it.
        departed.retain(|spelling| !self.state.identifiers.contains_key(spelling));
        DepartedLayers {
            spellings: departed,
            _held: held,
        }
    }

    /// Mints a root-sourced stack instance for every sublayer-DAG root that
    /// lacks one — a reference/payload target interned before finalize,
    /// outside the demand path. The stacks are keyed `{root, Root}`
    /// and seeded by the root stack's composed variables: a stack whose
    /// variable source is the root composes under the root stack's set (C++
    /// `PcpLayerStackIdentifier` with no explicit override source), so a
    /// var-authoring stage root reaches into every such target. Run once at
    /// [`finalize`](Self::finalize): a production target loads after finalize
    /// and is minted by [`intern_external`](Self::intern_external) under its
    /// own context, so it never reaches here, and an edit-time recompose never
    /// re-mints a never-queried instance for a contextual-only target. The
    /// minted ids are recorded as permanent sweep marks
    /// ([`sweep_stacks`](Self::sweep_stacks)): the layers stay open for the
    /// graph's life, and this one-shot mint is the only holder of their
    /// composed view and its open-time diagnostics.
    fn mint_eager_target_stacks(&mut self) {
        let sublayered: HashSet<LayerId> = self
            .order
            .iter()
            .flat_map(|&id| self.nodes[&id].children.iter().map(|&(child, _)| child))
            .collect();
        let dag_roots: Vec<LayerId> = self
            .order
            .iter()
            .copied()
            .filter(|&id| !sublayered.contains(&id) && Some(id) != self.root)
            .collect();
        for root in dag_roots {
            let (id, _) = self.intern_target_stack(root, VarsSource::Root);
            self.state.eager_stacks.push(id);
        }
    }

    /// The layer with the given id, as a handle. Panics if the id is unknown.
    pub(crate) fn handle(&self, id: LayerId) -> &sdf::LayerHandle {
        &self.held[&id].handle
    }

    /// Hold `subscription` to the layer `id`'s commits for as long as the
    /// layer is in the graph.
    pub(crate) fn subscribe(&mut self, id: LayerId, subscription: sdf::Subscription) {
        self.held.get_mut(&id).expect("the layer is in the graph").subscription = Some(subscription);
    }

    /// Whether the stage's recorder is subscribed to the layer `id`.
    pub(crate) fn is_subscribed(&self, id: LayerId) -> bool {
        self.held[&id].subscription.is_some()
    }

    /// The store that holds every layer this graph's nodes name.
    pub(crate) fn store(&self) -> &Rc<sdf::LayerStore> {
        &self.store
    }

    /// The layers named by `ids`, in `ids` order, skipping any id with no live
    /// layer and any id named before (a layer a stack includes twice): the
    /// handles a batched edit commits through, all-or-nothing.
    pub(crate) fn handles(&self, ids: &[LayerId]) -> Vec<(LayerId, &sdf::LayerHandle)> {
        let mut seen = HashSet::new();
        ids.iter()
            .filter(|id| seen.insert(**id))
            .filter_map(|id| self.held.get(id).map(|held| (*id, &held.handle)))
            .collect()
    }

    /// The registry that opens reference/payload targets on demand.
    pub(crate) fn layer_registry(&self) -> &sdf::LayerRegistry {
        &self.registry
    }

    /// The identifier of the layer with the given id, or `None` when the id
    /// names no layer in this graph — the presence-checking counterpart of
    /// [`identifier`](GraphState::identifier), for a caller holding an id that
    /// may have outlived its layer.
    pub(crate) fn try_identifier(&self, id: LayerId) -> Option<&str> {
        self.nodes.get(&id).map(|node| node.identifier.as_str())
    }

    /// Every identifier and real path that names one of the layers `ids`
    /// ([`id_of`](GraphState::id_of) answers to each).
    pub(crate) fn spellings<'a>(&'a self, ids: &'a HashSet<LayerId>) -> impl Iterator<Item = &'a str> {
        self.by_identifier
            .iter()
            .chain(&self.by_real_path)
            .filter(|(_, id)| ids.contains(id))
            .map(|(spelling, _)| spelling.as_str())
    }

    /// Records that an on-demand open of `asset_path` failed, so composition
    /// stops demanding it and reports it —
    /// [`MalformedLayer`](CompositionDiagnostic::MalformedLayer) at a
    /// reference/payload arc, a per-referrer sublayer diagnostic at each stack
    /// rebuild. Called from the stage's load barriers.
    pub(crate) fn mark_load_failed(&mut self, asset_path: &str, failure: LoadFailure) {
        let load = FailedLoad { failure, tried: true };
        self.state.failed_loads.insert(asset_path.to_string(), load);
    }

    /// Forgets each recorded resolve failure whose asset the resolver now
    /// finds, returning those assets.
    pub(crate) fn forget_resolvable_failures(&mut self) -> HashSet<String> {
        let registry = &self.registry;
        let resolvable: HashSet<String> = self
            .failed_loads
            .iter()
            .filter(|(asset_path, load)| {
                matches!(load.failure, LoadFailure::Unresolved)
                    && registry
                        .resolver()
                        .resolve(asset_path, ar::ResolverContext::empty())
                        .is_some()
            })
            .map(|(asset_path, _)| asset_path.clone())
            .collect();
        self.state
            .failed_loads
            .retain(|asset_path, _| !resolvable.contains(asset_path));
        resolvable
    }

    /// Builds and interns the layer stack for a reference/payload arc to `root`
    /// demanded under the context of the stack `context` (the `&mut self`
    /// counterpart to [`external_stack_id`](GraphState::external_stack_id)),
    /// returning its handle and whether a new instance was created so the load
    /// barrier can drive a re-run. Idempotent. Called from the load barrier
    /// once the target and the sublayers its context resolves have been
    /// interned.
    pub(crate) fn intern_external(&mut self, root: LayerId, context: LayerStackId) -> (LayerStackId, bool) {
        self.intern_target_stack(root, self.stacks.vars_source(context))
    }

    /// Whether the load barrier must (re)open `root`'s sublayers for a
    /// reference/payload demanded under the context of the stack `context`: the
    /// inherited context selects a contextual stack that is not yet built, so
    /// its `${VAR}` sublayers — possibly nested below a literal sublayer an
    /// earlier context left unopened — need loading. A context-free arc, a
    /// target with no `${VAR}` sublayer (a keying-only demand the barrier
    /// interns without reloading), or a context already built needs no reopen.
    ///
    /// The stage's own root layer is never reopened: its stack is already
    /// loaded, and the layer may be in-memory or carry unsaved edits a disk
    /// re-read would discard. A back-reference to it interns from the loaded
    /// graph, and any `${VAR}` sublayer its carried context newly selects loads
    /// through the mint's [`SublayerDemand`]s instead.
    //
    // TODO: retire this whole-tree reopen in favor of `SublayerDemand` coverage
    // — the demand-driven loader opens a context's unresolved selections
    // individually (nested-below-literal ones converge across recompose
    // rounds), which should make the reload redundant once that coverage is
    // proven.
    pub(crate) fn needs_contextual_open(&self, root: LayerId, context: LayerStackId) -> bool {
        self.root != Some(root)
            && !self.stacks.expression_variables(context).is_empty()
            && self.has_expr_sublayer(root)
            && matches!(self.external_stack_id(root, context), ExternalStack::Demand)
    }

    /// Resolves a captured [`StackIdentity`] to a stack handle on this graph,
    /// walking the source chain outside-in so the same content derives the same
    /// source-keyed identities the capturing graph held — including on a
    /// different stage with equal composition inputs, where the numeric handles
    /// number differently.
    ///
    /// Read-only, like the arc path: the first chain element whose layer is not
    /// loaded or whose stack is not yet composed comes back as `Err` with the
    /// [`Demand`] the load barrier must satisfy, and the caller re-runs the
    /// walk after each load until it resolves or loading stops progressing.
    /// Minting is left to the barrier so a `${VAR}`-selected sublayer the
    /// context resolves is opened before the stack is interned (the barrier's
    /// contextual-open check), and a walk that ultimately fails interns
    /// nothing.
    pub(crate) fn resolve_stack_identity(&self, identity: &StackIdentity) -> Result<LayerStackId, Demand> {
        let StackIdentity::Target { root, source_chain } = identity else {
            return Ok(LayerStackId::ROOT);
        };
        let mut context = LayerStackId::ROOT;
        for layer in source_chain.iter().chain([root]) {
            let stack = self
                .id_at(&layer.location)
                .map(|id| self.external_stack_id(id, context));
            let Some(ExternalStack::Ready(id)) = stack else {
                // A layer the graph holds is named by its location. One it
                // does not opens by its identifier, unless that names another
                // layer here or resolves to nothing, which the location then
                // stands in for.
                let other = self
                    .id_of(&layer.identifier)
                    .is_some_and(|id| self.location(id) != layer.location);
                let held = self.id_at(&layer.location).is_some();
                let unresolved = || {
                    self.resolver
                        .resolve(&layer.identifier, ar::ResolverContext::empty())
                        .is_none()
                };
                let asset_path = if held || other || unresolved() {
                    &layer.location
                } else {
                    &layer.identifier
                };
                return Err(Demand {
                    asset_path: asset_path.clone(),
                    context,
                    recheck: false,
                    owner: None,
                });
            };
            context = id;
        }
        Ok(context)
    }

    /// The single mint policy for an external target stack: resolve through the
    /// shared policy
    /// ([`resolve_target_stack`](GraphState::resolve_target_stack)) and, on
    /// [`ExternalStack::Demand`], compose the members and variables under the
    /// source referent's composed set and intern a fresh instance. Distinct
    /// sources to the same target intern distinct instances even when their
    /// composed maps and members are equal — the source is the identity, so
    /// sharing would collapse sites C++ keeps apart.
    fn intern_target_stack(&mut self, root: LayerId, source: VarsSource) -> (LayerStackId, bool) {
        if let ExternalStack::Ready(id) = self.resolve_target_stack(root, source) {
            return (id, false);
        }
        let seed_vars = self.stacks.expression_variables(source.referent()).clone();
        // A mint can itself discover unloaded selections — a `${VAR}` sublayer
        // the fresh context resolves to a layer nothing else has opened — so it
        // files demands like a rebuild does.
        let mut sink = EdgeSink::contextual();
        let (members, expr_vars) = self.build_stack_members(root, &seed_vars, Some(&mut sink));
        let id = self.state.stacks.intern_target(root, source, members, expr_vars);
        self.state.refresh_relocates(id);
        self.file_stack_discoveries(id, sink);
        (id, true)
    }

    /// Whether a prior on-demand open of `asset_path` failed.
    pub(crate) fn load_failed(&self, asset_path: &str) -> bool {
        self.failed_loads.contains_key(asset_path)
    }

    /// The recorded failure that still keeps `asset_path` from being opened
    /// again: an unreadable one until the stage changes, an unresolved one only
    /// while the asset neither resolves nor names a layer the registry holds
    /// (an adopted or anonymous one is found without resolving).
    ///
    /// TODO(perf): an unresolved asset is resolved again on every ask, a
    /// filesystem probe per clipped read for a clip that stays missing; the
    /// load barrier's `forget_resolvable_failures` could clear the record
    /// instead.
    pub(crate) fn blocking_failure(&self, asset_path: &str) -> Option<&LoadFailure> {
        self.load_failure(asset_path, true).filter(|failure| match failure {
            LoadFailure::Unreadable(_) => true,
            LoadFailure::Unresolved => {
                self.registry
                    .resolver()
                    .resolve(asset_path, ar::ResolverContext::empty())
                    .is_none()
                    && !matches!(
                        self.registry.find(asset_path, ar::ResolverContext::empty()),
                        Ok(Some(_))
                    )
            }
        })
    }

    /// Lets each asset that failed to load be opened once more, by the first
    /// prim or sublayer entry composed, or clip read, that names it. Called at
    /// each change the stage's caller makes. C++ opens a layer afresh at every
    /// rebuild of an index, also one between two changes.
    pub(crate) fn begin_retries(&mut self) {
        for load in self.state.failed_loads.values_mut() {
            load.tried = false;
        }
    }

    /// Forgets every recorded load failure so a now-readable asset is demanded
    /// again. Called by a retry of the failed loads, explicit or a reload's.
    pub(crate) fn clear_failed_loads(&mut self) {
        self.state.failed_loads.clear();
    }

    /// Number of layers in the graph.
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the graph has no layers.
    #[allow(dead_code)]
    pub(crate) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// The composed session layers: the root layer stack's members ahead of
    /// the root layer, `${VAR}` sublayers included (C++
    /// `PcpLayerStack::GetSessionLayers`).
    pub(crate) fn session_stack(&self) -> &[(LayerId, LayerOffset)] {
        let stack = self.root_layer_stack();
        let end = stack
            .iter()
            .position(|&(id, _)| Some(id) == self.root)
            .unwrap_or(stack.len());
        &stack[..end]
    }

    /// The layers the stage uses: every live stack's members and the layers
    /// held for value clips alone (C++ `UsdStage::GetUsedLayers`). A layer
    /// the graph keeps only for a pin, or one beneath a muted layer, is not
    /// among them.
    pub(crate) fn used_layers(&self) -> HashSet<LayerId> {
        let mut used = self.stacks.member_layers();
        used.extend(&self.clip_only);
        used
    }

    /// The identifiers of the loaded layers, in
    /// [`listed_ids`](Self::listed_ids) order.
    pub(crate) fn identifiers(&self) -> Vec<String> {
        self.identifiers_of(self.listed_ids())
    }

    /// The loaded layers: the session and root layer stack's members first,
    /// in strength order and each once, then the rest in lexicographic
    /// identifier order, two sharing one by location. The order depends only
    /// on which layers are loaded.
    pub(crate) fn listed_ids(&self) -> Vec<LayerId> {
        let loaded: HashSet<LayerId> = self.order.iter().copied().collect();
        let mut listed = HashSet::new();
        let mut ids: Vec<LayerId> = self
            .root_layer_stack()
            .iter()
            .map(|&(id, _)| id)
            .filter(|id| loaded.contains(id) && listed.insert(*id))
            .collect();
        let mut rest: Vec<LayerId> = self.order.iter().copied().filter(|id| !listed.contains(id)).collect();
        rest.sort_unstable_by_key(|&id| (self.identifier(id), self.location(id)));
        ids.extend(rest);
        ids
    }

    /// The identifiers of the stage's root layer stack (session layers, the
    /// root layer, and its sublayers) in strength order. Backs C++
    /// `UsdStage::GetLayerStack`.
    pub(crate) fn root_layer_stack_identifiers(&self) -> Vec<String> {
        self.identifiers_of(self.root_layer_stack().iter().map(|&(id, _)| id))
    }

    /// The stage's root layer stack (registry instance 0): session layers
    /// (identity offset) followed by the root layer and its sublayers with
    /// their effective offsets (spec 10.3.1). The set of layers a top-level
    /// prim index scans for local opinions.
    pub(crate) fn root_layer_stack(&self) -> &[(LayerId, LayerOffset)] {
        self.stacks.members(LayerStackId::ROOT)
    }

    /// Whether `layer` is a member of the root layer stack (C++
    /// `PcpLayerStack::HasLayer`).
    pub(crate) fn in_root_stack(&self, layer: LayerId) -> bool {
        self.root_layer_stack().iter().any(|&(id, _)| id == layer)
    }

    /// The layers of `id`'s stack, strongest first, each once: a stack lists a
    /// sublayer two of its sublayers share at each place it is reached.
    pub(crate) fn distinct_members(&self, id: LayerStackId) -> Vec<LayerId> {
        let mut seen = HashSet::new();
        self.layer_stack(id)
            .iter()
            .map(|&(layer, _)| layer)
            .filter(|layer| seen.insert(*layer))
            .collect()
    }

    /// The members of `id`'s stack, or `None` when the registry no longer holds
    /// the instance — the presence-aware read for introspection over a handle
    /// that may be a stale view (a node cloned out of a dropped index whose
    /// stack a sweep reclaimed).
    pub(crate) fn try_layer_stack(&self, id: LayerStackId) -> Option<&[(LayerId, LayerOffset)]> {
        self.stacks.try_members(id)
    }

    /// Re-derives every node's structurally valid relocate pairs from its
    /// current layer data, replacing [`relocates`](GraphDiagnostics::relocates)
    /// with the recoverable relocate diagnostics (C++
    /// `PcpErrorInvalidAuthoredRelocation` and conflict diagnostics). Run once
    /// at construction and again whenever a `subLayers`/`layerRelocates` edit
    /// lands.
    ///
    /// Each layer stack whose members or their relocates changed then takes the
    /// relocates in force in it. Every rebuild of a stack's members ends here,
    /// unless no layer holds a relocate before or after it.
    ///
    /// Returns the layers whose cached relocate pairs changed, so a mute toggle
    /// can fan out to the prims reading them (see
    /// [`recompose_for_mute_with_fanout`](Self::recompose_for_mute_with_fanout))
    /// without a separate before/after snapshot. Validation reads only authored
    /// layer data, so each layer's new pairs are moved out of `relocates` into
    /// the node cache.
    pub(crate) fn recompute_relocates(&mut self) -> HashSet<LayerId> {
        let (mut relocates, errors) = validate_layer_relocates(&self.read_view());
        let state = &mut self.state;
        state.has_relocates = false;
        let mut changed = HashSet::new();
        for &id in &state.order {
            let pairs = relocates.remove(&id).unwrap_or_default();
            state.has_relocates |= !pairs.is_empty();
            let node = state.nodes.get_mut(&id).expect("layer node exists");
            if node.relocates != pairs {
                changed.insert(id);
            }
            node.relocates = pairs;
        }
        for id in state.stacks.to_relocate(&changed) {
            state.refresh_relocates(id);
        }
        state.diagnostics.relocates = errors;
        changed
    }

    /// The current layer-graph diagnostics — sublayer cycles
    /// ([`cycles`](GraphDiagnostics::cycles)), relocate errors
    /// ([`relocates`](GraphDiagnostics::relocates)), then per-stack sublayer
    /// errors in [`stack_errors`](Self::stack_errors) order. Always reflects
    /// the present graph state: a fixed cycle, relocate, expression, or
    /// removed entry stops appearing and a recompute never duplicates one,
    /// since each bucket is replaced on rebuild.
    pub(crate) fn errors(&self) -> Diagnostics {
        let mut held: Diagnostics = self.diagnostics.iter().cloned().collect();
        // A parent composing into several stacks derives the same per-referrer
        // diagnostic into each stack's bucket, which the collection folds back
        // into one.
        held.extend(
            self.stack_errors()
                .into_iter()
                .flat_map(|(_, errors)| errors.iter())
                .cloned(),
        );
        held
    }

    /// The ordered layer-id stacks, one per sublayer stack (one rooted at each
    /// layer) plus the stage root stack. Used to scope relocate conflicts and
    /// duplicate-source strength to a single layer stack (C++
    /// `Pcp_ComputeRelocationsForLayerStack`).
    pub(crate) fn relocate_conflict_scopes(&self) -> Vec<Vec<LayerId>> {
        let mut scopes: Vec<Vec<LayerId>> = self
            .listed_ids()
            .into_iter()
            .map(|id| self.sublayer_stack(id).iter().map(|&(layer, _)| layer).collect())
            .collect();
        scopes.push(self.root_layer_stack().iter().map(|&(id, _)| id).collect());
        scopes
    }

    /// The id of the layer `handle` names, or `None` when this graph does not
    /// hold it.
    pub(crate) fn id_of_handle(&self, handle: &sdf::LayerHandle) -> Option<LayerId> {
        self.by_slot
            .get(&handle.key())
            .copied()
            .filter(|&id| self.handle(id) == handle)
    }

    /// The layer interned under the resolver-anchored identifier `anchored`, or
    /// — when nothing is interned there — under the authored `asset_path`'s
    /// [`in_memory_identifier`](crate::ar::Resolver::in_memory_identifier).
    /// Anchoring wins so a relative path against a filesystem-backed layer
    /// never resolves to an unrelated layer interned under the bare string,
    /// while an in-memory layer keyed under that literal name (no filesystem
    /// anchor) still resolves. The layer comes paired with whether the anchored
    /// identifier matched. The shared lookup behind
    /// [`find_relative`](Self::find_relative) and
    /// [`resolve_sublayer`](Self::resolve_sublayer).
    fn anchored_or_bare(&self, anchored: &str, asset_path: &str) -> Option<(LayerId, bool)> {
        match self.composing_id(anchored) {
            Some(id) => Some((id, true)),
            None => self
                .composing_id(&self.registry.in_memory_identifier(asset_path))
                .map(|id| (id, false)),
        }
    }

    /// Whether the graph holds `id` only for value clips, so it takes no part
    /// in composition.
    pub(crate) fn is_clip_only(&self, id: LayerId) -> bool {
        self.clip_only.contains(&id)
    }

    /// Adds `layer`, opened for a value clip, to the graph as a layer that
    /// takes no part in composition, returning its id and whether it newly
    /// joined. A layer the graph already holds keeps what it takes part in.
    pub(crate) fn join_clip(&mut self, layer: sdf::LoadedLayer) -> (LayerId, bool) {
        if let Some(id) = self.id_of_handle(&layer.handle) {
            self.name(layer.identifier, &layer.handle, id);
            return (id, false);
        }
        let (id, fresh) = self.ensure_layer(layer);
        if fresh {
            self.state.clip_only.insert(id);
            // A mute recorded while the layer was not held takes hold now, so
            // a later open leaves it out.
            self.resolve_muted_ids();
        }
        (id, fresh)
    }

    /// Forgets the recorded failure to open `asset_path`, returning the asset
    /// where there was one: it has since opened.
    pub(crate) fn forget_load_failure(&mut self, asset_path: &str) -> Option<String> {
        self.state.failed_loads.remove_entry(asset_path).map(|(asset, _)| asset)
    }

    /// Forgets the recorded failure to open the layer `id`, which has since
    /// joined, alone or among the sublayers of another, as
    /// [`forget_load_failure`](Self::forget_load_failure) does.
    pub(crate) fn forget_layer_failure(&mut self, id: LayerId) -> Option<String> {
        if self.failed_loads.is_empty() {
            return None;
        }
        let identifier = self.identifier(id).to_owned();
        self.forget_load_failure(&identifier)
    }

    /// Resolves `asset_path` as authored in `anchor`, anchoring it through the
    /// resolver to an identifier, then looking that up exactly (C++
    /// `SdfLayer::FindRelativeToLayer`). The resolver owns anchoring and
    /// normalization, so a `..` path resolves to the identifier the load path
    /// (`LayerRegistry::open_sublayers`) interned the layer under — the lookup
    /// is an exact registry hit that agrees with the load path by construction.
    ///
    /// The anchored identifier — the asset USD resolves a relative path to — is
    /// tried first. Only when no layer is interned there does it fall back to
    /// the bare authored string, which lets an in-memory layer keyed under that
    /// literal name (with no filesystem location to anchor against) resolve.
    /// Anchoring first means a relative path against a filesystem-backed layer
    /// never resolves to an unrelated layer that merely happens to be interned
    /// under the bare string.
    pub(crate) fn find_relative(&self, asset_path: &str, anchor: LayerId) -> Option<LayerId> {
        self.resolve_relative(asset_path, anchor).ok()
    }

    /// The resolution behind [`find_relative`](Self::find_relative), keeping
    /// the miss: returns the interned layer, or `Err` with the anchored
    /// canonical identifier the asset would intern under — the form the
    /// on-demand loader opens a sublayer demand at, and the key load failures
    /// and open attempts are recorded by.
    pub(crate) fn resolve_relative(&self, asset_path: &str, anchor: LayerId) -> Result<LayerId, String> {
        let anchored = self.read_view().shared().absolute_path(anchor, asset_path);
        self.anchored_or_bare(&anchored, asset_path)
            .map(|(id, _)| id)
            .ok_or(anchored)
    }
}

/// The graph releases its layers when it drops: a handle kept past it (one
/// a stage gave out, such as [`Stage::layer`](crate::usd::Stage::layer)'s)
/// holds only its own layer, not every layer the graph loaded.
impl Drop for LayerGraph {
    fn drop(&mut self) {
        self.held.clear();
        self.store.sweep();
    }
}

/// Borrow `store`'s layers for the graph's own maintenance, which runs from
/// stage operations between edits of the layers, never from inside one.
fn maintenance_read(store: &sdf::LayerStore) -> sdf::StoreRead<'_> {
    store
        .read()
        .expect("the graph is maintained only between edits of its layers")
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;
    use std::io;
    use std::path::Path as FsPath;
    use std::time::SystemTime;

    use super::*;
    use crate::ar;
    use crate::vt::Value;

    /// Author through a layer's `edit` API and commit, for building test
    /// fixtures.
    pub(crate) fn edit_layer(layer: &mut sdf::Layer, f: impl FnOnce(&mut sdf::LayerEdit<'_>)) {
        layer
            .edit(|e| {
                f(e);
                Ok(())
            })
            .expect("authored");
    }

    /// Adds `layer` to the graph's store and the graph, as a stage does when a
    /// layer joins it.
    pub(crate) fn join(graph: &mut LayerGraph, layer: sdf::Layer) -> (LayerId, bool) {
        let handle = graph
            .store
            .insert(layer, Vec::new())
            .expect("the layer is new to the store");
        graph.ensure_layer(handle.into())
    }

    impl LayerGraph {
        /// Build a graph from `layers` in one step: intern each, then
        /// [`finalize`](Self::finalize). The first `session_layer_count` layers
        /// are the session layers; the next is the root. A test convenience —
        /// the stage builds its graph through [`new`](Self::new) +
        /// [`ensure_layer`](Self::ensure_layer) so it can attach a change sink
        /// to each layer as it joins.
        pub(crate) fn from_layers(
            layers: Vec<sdf::Layer>,
            session_layer_count: usize,
            registry: sdf::LayerRegistry,
        ) -> Self {
            let mut graph = Self::new(registry);
            let mut root = None;
            let mut session_count = 0;
            for (i, layer) in layers.into_iter().enumerate() {
                let layer = sdf::layer_registry::tests::hold(&graph.store, layer);
                let (id, fresh) = graph.ensure_layer(layer);
                if i == session_layer_count {
                    root = Some(id);
                }
                if fresh && i < session_layer_count {
                    session_count += 1;
                }
            }
            graph.finalize(session_count, root);
            graph
        }

        /// The id of a loaded layer whose identifier ends with the path
        /// component `leaf` (its file name), or `None`. A test convenience for
        /// locating a layer in a stack built from on-disk assets, where the
        /// identifier is the full resolved path rather than the authored leaf;
        /// production code keys layers by canonical identifier
        /// ([`id_of`](Self::id_of)) or anchors an authored path first
        /// ([`find_relative`](Self::find_relative)).
        pub(crate) fn find_by_leaf(&self, leaf: &str) -> Option<LayerId> {
            self.order
                .iter()
                .copied()
                .find(|&id| FsPath::new(self.identifier(id)).ends_with(leaf))
        }
    }

    impl LayerGraph {
        /// Mints the layer stack each demand resolves against, once its target
        /// layer is interned: `id_of` the demanded asset, then
        /// [`intern_external`](Self::intern_external) under the demand's
        /// context. The demand drain the test harnesses run in place of the
        /// stage's load barrier (whose own mint loop additionally re-checks
        /// contextual opens for targets that joined mid-pass); their fixtures
        /// load every layer up front, so a demand for a loaded target only ever
        /// needs interning, and one for a target no fixture holds is an asset
        /// that does not resolve. Returns whether anything changed, a new
        /// instance or a first recorded failure, so the caller re-runs the
        /// composition pass that recorded the demands.
        pub(crate) fn intern_demanded(&mut self, demands: &[Demand]) -> bool {
            let mut progressed = false;
            for demand in demands {
                match self.id_of(demand.asset_path.as_str()) {
                    Some(root) => progressed |= self.intern_external(root, demand.context).1,
                    None if !self.load_failed(&demand.asset_path) => {
                        self.mark_load_failed(&demand.asset_path, LoadFailure::Unresolved);
                        progressed = true;
                    }
                    None => {}
                }
            }
            progressed
        }

        /// Whether the registry still holds the stack's instance, for tests
        /// asserting reclamation and re-minting.
        pub(crate) fn stack_is_live(&self, id: LayerStackId) -> bool {
            self.stacks.member_set(id).is_some()
        }

        /// The number of stack instances the registry currently holds, for
        /// tests asserting reclamation keeps the registry bounded.
        pub(crate) fn live_stack_count(&self) -> usize {
            self.stacks.instance_count()
        }

        /// The number of per-stack sublayer diagnostic buckets, for tests
        /// asserting reclamation retires diagnostics with their stacks.
        pub(crate) fn diagnostic_bucket_count(&self) -> usize {
            self.sublayers.errors.len()
        }
    }

    /// A `root → sub → leaf` sublayer chain, each layer named verbatim so the
    /// authored `subLayers` entries resolve by exact identifier match.
    pub(crate) fn chain_graph() -> LayerGraph {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["sub.usda"]);
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["leaf.usda"]);
        });
        let leaf = sdf::Layer::new_in_memory("leaf.usda");
        LayerGraph::from_layers(vec![root, sub, leaf], 0, sdf::LayerRegistry::default())
    }

    /// Authors an `expressionVariables` dictionary on a layer's pseudo-root.
    pub(crate) fn set_expr_var(layer: &mut sdf::Layer, name: &str, value: &str) {
        edit_layer(layer, |e| e.set_expression_variables(expr_vars(name, value)).unwrap());
    }

    /// `name = value` as a layer's only expression variable.
    pub(crate) fn expr_vars(name: &str, value: &str) -> HashMap<String, Value> {
        HashMap::from([(name.to_string(), Value::String(value.to_string()))])
    }

    /// A back-reference to a sessionless stage root collapses to the ROOT
    /// instance exactly when the identity keys agree: the arc carries the Root
    /// variable source (a non-authoring chain, or an arc from inside the root
    /// stack itself). A carried `Instance` source — the arc runs through a
    /// var-authoring stack — mints a contextual instance rooted at the stage
    /// root layer that keeps the outer variables in force.
    #[test]
    fn root_backref_identity() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        set_expr_var(&mut root, "V", "r");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "EXTRA", "e");
        let mut graph = LayerGraph::from_layers(vec![root, src], 0, sdf::LayerRegistry::default());
        let root = graph.root_id().unwrap();
        let src = graph.id_of("src.usda").unwrap();

        let id = graph.intern_external(root, LayerStackId::ROOT).0;
        assert_eq!(
            id,
            LayerStackId::ROOT,
            "the Root source collapses to ROOT by key equality"
        );

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let id = graph.intern_external(root, src_stack).0;
        assert_ne!(
            id,
            LayerStackId::ROOT,
            "a back-reference through a var-authoring source stays contextual"
        );
        assert_eq!(
            graph.stack_variables(id),
            &HashMap::from([
                ("V".to_string(), Value::String("r".to_string())),
                ("EXTRA".to_string(), Value::String("e".to_string())),
            ]),
            "the contextual instance keeps the carried variables over the root's own"
        );
    }

    /// Two source stacks each authoring the same variables into the same target
    /// keep distinct target instances: identity keys by the variables' source,
    /// not their value (C++ `PcpLayerStackIdentifier` with
    /// `expressionVariablesOverrideSource`), and each source changed the
    /// dictionary, so each is its own source.
    #[test]
    fn equal_map_distinct_source() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut s1 = sdf::Layer::new_in_memory("s1.usda");
        set_expr_var(&mut s1, "V", "x");
        let mut s2 = sdf::Layer::new_in_memory("s2.usda");
        set_expr_var(&mut s2, "V", "x");
        let target = sdf::Layer::new_in_memory("target.usda");
        let mut graph = LayerGraph::from_layers(vec![root, s1, s2, target], 0, sdf::LayerRegistry::default());
        let s1 = graph.id_of("s1.usda").unwrap();
        let s2 = graph.id_of("s2.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let s1_stack = graph.intern_external(s1, LayerStackId::ROOT).0;
        let s2_stack = graph.intern_external(s2, LayerStackId::ROOT).0;
        assert_ne!(s1_stack, s2_stack, "the sources are distinct stacks");

        let (t1, fresh1) = graph.intern_external(target, s1_stack);
        let (t2, fresh2) = graph.intern_external(target, s2_stack);
        assert!(fresh1 && fresh2, "each authoring source mints its own instance");
        assert_ne!(t1, t2, "equal composed maps do not coalesce distinct sources");
        assert_eq!(
            graph.stack_variables(t1),
            graph.stack_variables(t2),
            "both instances compose the same variables"
        );
    }

    /// Non-authoring stacks propagate their source: a stack whose own variables
    /// change nothing reuses its seed's source (the C++
    /// `Pcp_ComposeExpressionVariables` rule), so arcs into the same target
    /// through a parallel intermediate and through a chained one all carry the
    /// Root source and share the Root-sourced instance.
    #[test]
    fn source_propagates_noop() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let m1 = sdf::Layer::new_in_memory("m1.usda");
        let m2 = sdf::Layer::new_in_memory("m2.usda");
        let target = sdf::Layer::new_in_memory("target.usda");
        let mut graph = LayerGraph::from_layers(vec![root, m1, m2, target], 0, sdf::LayerRegistry::default());
        let m1 = graph.id_of("m1.usda").unwrap();
        let m2 = graph.id_of("m2.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let m1_stack = graph.intern_external(m1, LayerStackId::ROOT).0;
        let m2_stack = graph.intern_external(m2, m1_stack).0;
        assert_ne!(m1_stack, m2_stack, "the intermediates are distinct stacks");

        let t1 = graph.intern_external(target, m1_stack).0;
        let t2 = graph.intern_external(target, m2_stack).0;
        assert_eq!(t1, t2, "the parallel and chained routes key the same instance");
        assert_eq!(
            t1,
            graph.intern_external(target, LayerStackId::ROOT).0,
            "the shared instance is the Root-sourced one"
        );
    }

    /// A stack's value identity round-trips: the captured source chain resolves
    /// back to the same instance on the same graph, re-deriving each hop from
    /// live content rather than trusting the numeric handle; the root stack's
    /// identity is total and maps to ROOT.
    #[test]
    fn stack_identity_roundtrip() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "x");
        let target = sdf::Layer::new_in_memory("target.usda");
        let mut graph = LayerGraph::from_layers(vec![root, src, target], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let t = graph.intern_external(target, src_stack).0;
        let identity = graph.stack_identity(t);
        assert_eq!(
            identity,
            StackIdentity::Target {
                root: sdf::LayerKey {
                    identifier: "target.usda".to_string(),
                    location: "target.usda".to_string(),
                },
                source_chain: vec![sdf::LayerKey {
                    identifier: "src.usda".to_string(),
                    location: "src.usda".to_string(),
                }],
            }
        );
        assert_eq!(graph.resolve_stack_identity(&identity).ok(), Some(t));

        let root_identity = graph.stack_identity(LayerStackId::ROOT);
        assert_eq!(root_identity, StackIdentity::Root);
        assert_eq!(
            graph.resolve_stack_identity(&root_identity).ok(),
            Some(LayerStackId::ROOT)
        );
    }

    /// A graph whose source stack's authored variables were just removed —
    /// the variable source flipped back to its seed's, re-keying future arcs
    /// away from the stranded contextual target instance. Returns the graph,
    /// the source stack, and the stranded pre-flip target instance; the layer
    /// ids for `target.usda` and `a.usda` are resolvable via `id_of`.
    fn flipped_source_graph() -> (LayerGraph, LayerStackId, LayerStackId) {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "a");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let a = sdf::Layer::new_in_memory("a.usda");
        let mut graph = LayerGraph::from_layers(vec![root, src, target, a], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let (old_t, fresh) = graph.intern_external(target, src_stack);
        assert!(fresh, "the authoring source mints a contextual instance");
        graph
            .handle(src)
            .edit(|e| e.set_expression_variables(HashMap::new()))
            .expect("authored");
        graph.recompute_sublayers(Some(&HashSet::from([src])));
        (graph, src_stack, old_t)
    }

    /// Removing a source's authored variables flips its variable source back to
    /// its seed's, re-keying future arcs: the previously minted contextual
    /// target instance is stranded — still interned and rebuilt in place —
    /// while new arcs resolve the Root-sourced instance.
    #[test]
    fn vars_source_flip() {
        let (mut graph, src_stack, old_t) = flipped_source_graph();
        let target = graph.id_of("target.usda").unwrap();
        let a = graph.id_of("a.usda").unwrap();

        let new_t = graph.intern_external(target, src_stack).0;
        assert_ne!(
            new_t, old_t,
            "the flipped source re-keys the arc to the Root-sourced instance"
        );
        assert!(
            !graph.layer_stack(old_t).iter().any(|&(l, _)| l == a),
            "the stranded instance was still rebuilt: its seed no longer selects a.usda"
        );
    }

    /// The `vars_source_flip` fixture with a sweep after the flip: the
    /// old-keyed instance no arc can reach again is removed, while the marked
    /// re-keyed instance — and the root stack — survive.
    #[test]
    fn sweep_removes_stranded() {
        let (mut graph, src_stack, old_t) = flipped_source_graph();
        let target = graph.id_of("target.usda").unwrap();
        let new_t = graph.intern_external(target, src_stack).0;

        // The flip re-derived the stranded stack's `${V}` entry as an
        // unresolved pending demand; the stage resolves demands before it
        // sweeps, so the test drains them the same way — a pending demand is a
        // mark root and would (correctly) keep its stack.
        let _ = graph.take_sublayer_demands();
        let mut marks = StackMarks::default();
        marks.mark(new_t);
        graph.sweep_stacks(marks);
        assert!(
            !graph.stack_is_live(old_t),
            "the stranded old-keyed instance is removed"
        );
        assert!(graph.stack_is_live(new_t), "the marked instance survives");
        assert!(
            graph.stack_is_live(LayerStackId::ROOT),
            "the root stack is never removed"
        );
    }

    /// A live stack's variable-source ancestry survives a sweep even when no
    /// cached index references the ancestor directly: the mark closure follows
    /// the key source, so the survivor's rebuild seed stays readable.
    #[test]
    fn source_ancestor_kept() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "x");
        let target = sdf::Layer::new_in_memory("target.usda");
        let mut graph = LayerGraph::from_layers(vec![root, src, target], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let t = graph.intern_external(target, src_stack).0;

        let mut marks = StackMarks::default();
        marks.mark(t);
        graph.sweep_stacks(marks);
        assert!(graph.stack_is_live(t));
        assert!(
            graph.stack_is_live(src_stack),
            "the live instance's key-source referent survives"
        );
    }

    /// A stack referenced by an unresolved pending sublayer demand survives a
    /// sweep — the load barrier is about to read its variables — and becomes
    /// reclaimable once the demand is drained.
    #[test]
    fn pending_demand_survives() {
        let (mut graph, _, old_t) = flipped_source_graph();
        graph.sweep_stacks(StackMarks::default());
        assert!(
            graph.stack_is_live(old_t),
            "the flip's unresolved `${{V}}` demand keeps its stack"
        );
        let _ = graph.take_sublayer_demands();
        graph.sweep_stacks(StackMarks::default());
        assert!(!graph.stack_is_live(old_t), "draining the demand releases the stack");
    }

    /// A reclaimed instance stays gone through a full rebuild pass — the pass
    /// every on-demand load runs — because the rebuild walks only interned
    /// instances; only an arc demanding its key composes a successor.
    #[test]
    fn rebuild_not_resurrects() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "x");
        let target = sdf::Layer::new_in_memory("target.usda");
        let mut graph = LayerGraph::from_layers(vec![root, src, target], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target = graph.id_of("target.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let t = graph.intern_external(target, src_stack).0;
        graph.sweep_stacks(StackMarks::default());
        assert!(!graph.stack_is_live(t));

        graph.recompute_sublayers(None);
        assert!(
            !graph.stack_is_live(t),
            "a full pass does not resurrect the reclaimed instance"
        );
    }

    /// An eagerly minted sublayer-DAG-root stack survives every sweep: no
    /// prim index composes through it, but its layers stay open for the
    /// graph's life and this one-shot mint is the only holder of its composed
    /// view and open-time diagnostics.
    #[test]
    fn eager_stack_kept() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let extra = sdf::Layer::new_in_memory("extra.usda");
        let mut graph = LayerGraph::from_layers(vec![root, extra], 0, sdf::LayerRegistry::default());
        let extra = graph.id_of("extra.usda").unwrap();

        let (stack, fresh) = graph.intern_external(extra, LayerStackId::ROOT);
        assert!(!fresh, "the DAG root was minted eagerly at finalize");
        graph.sweep_stacks(StackMarks::default());
        assert!(graph.stack_is_live(stack), "the eager mint is a permanent sweep mark");
    }

    /// An arc reaching a reclaimed key comes back as a demand, and interning
    /// that demand mints a fresh instance — a new id, never the reclaimed one —
    /// with the same composed members and variables.
    #[test]
    fn reclaimed_key_remints() {
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "x");
        let target = sdf::Layer::new_in_memory("target.usda");
        let mut graph = LayerGraph::from_layers(vec![root, src, target], 0, sdf::LayerRegistry::default());
        let src = graph.id_of("src.usda").unwrap();
        let target_id = graph.id_of("target.usda").unwrap();

        let src_stack = graph.intern_external(src, LayerStackId::ROOT).0;
        let t = graph.intern_external(target_id, src_stack).0;
        let members: Vec<LayerId> = graph.layer_stack(t).iter().map(|&(l, _)| l).collect();
        let vars = graph.stack_variables(t).clone();

        // Keep the demanding context alive; only the target instance sweeps.
        let mut marks = StackMarks::default();
        marks.mark(src_stack);
        graph.sweep_stacks(marks);
        assert!(!graph.stack_is_live(t));

        assert!(
            matches!(graph.external_stack_id(target_id, src_stack), ExternalStack::Demand),
            "a reclaimed key misses the lookup and demands"
        );
        let demand = Demand {
            asset_path: "target.usda".to_string(),
            context: src_stack,
            recheck: false,
            owner: None,
        };
        assert!(graph.intern_demanded(&[demand]), "the re-mint reports progress");
        let (reminted, fresh) = graph.intern_external(target_id, src_stack);
        assert!(!fresh, "the reminted instance now resolves ready");
        assert_ne!(reminted, t, "the reclaimed id is never reused");
        assert!(!graph.stack_is_live(t), "the reclaimed handle stays dead");
        assert_eq!(
            graph.layer_stack(reminted).iter().map(|&(l, _)| l).collect::<Vec<_>>(),
            members,
            "the reminted members match the reclaimed composition"
        );
        assert_eq!(
            graph.stack_variables(reminted),
            &vars,
            "the reminted composed variables match the reclaimed set"
        );
    }

    /// A back-reference to the stage root layer does not collapse to ROOT when
    /// session layers are present: the identities differ (the ROOT instance
    /// carries the session region), so a `{root layer, Root}` instance is
    /// minted without the session layers.
    #[test]
    fn backref_no_session_collapse() {
        let session = sdf::Layer::new_in_memory("session.usda");
        let root = sdf::Layer::new_in_memory("root.usda");
        let mut graph = LayerGraph::from_layers(vec![session, root], 1, sdf::LayerRegistry::default());
        let session = graph.id_of("session.usda").unwrap();
        let root = graph.root_id().unwrap();

        let id = graph.intern_external(root, LayerStackId::ROOT).0;
        assert_ne!(id, LayerStackId::ROOT, "session layers keep the identities apart");
        let members: Vec<LayerId> = graph.layer_stack(id).iter().map(|&(l, _)| l).collect();
        assert!(
            members.contains(&root) && !members.contains(&session),
            "the back-reference stack is the root region without the session: {members:?}"
        );
    }

    /// A sublayer-DAG root's eagerly minted stack composes under the stage root
    /// stack's variables: its identity's variable source is the root (C++: an
    /// identifier with no explicit override source), so a var-authoring stage
    /// root selects `${V}` sublayers inside plain targets too, and an arc from
    /// the root stack shares the eager instance instead of minting a duplicate.
    #[test]
    fn eager_mint_root_vars() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        set_expr_var(&mut root, "V", "leaf");
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let leaf = sdf::Layer::new_in_memory("leaf.usda");
        let mut graph = LayerGraph::from_layers(vec![root, target, leaf], 0, sdf::LayerRegistry::default());
        let target = graph.id_of("target.usda").unwrap();
        let leaf = graph.id_of("leaf.usda").unwrap();

        let ids: Vec<LayerId> = graph.sublayer_stack(target).iter().map(|&(id, _)| id).collect();
        assert!(
            ids.contains(&leaf),
            "the root's V seeds the eager target stack, selecting leaf.usda: {ids:?}"
        );
        let (id, fresh) = graph.intern_external(target, LayerStackId::ROOT);
        assert!(!fresh, "an arc from the root stack resolves the eager instance");
        assert_eq!(graph.layer_stack(id), &*graph.sublayer_stack(target));
    }

    /// The stage's own root layer is never contextually reopened: a
    /// context-bearing back-reference to a root with a `${VAR}` sublayer
    /// interns from the loaded graph instead of demanding a disk re-read, which
    /// would fail for an in-memory root and discard unsaved edits for a dirty
    /// one.
    #[test]
    fn root_never_reopened() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${V}.usda"`"#]);
        });
        let mut src = sdf::Layer::new_in_memory("src.usda");
        set_expr_var(&mut src, "V", "x");
        let mut graph = LayerGraph::from_layers(vec![root, src], 0, sdf::LayerRegistry::default());
        let root = graph.root_id().unwrap();
        let src = graph.id_of("src.usda").unwrap();

        let ctx = graph.intern_external(src, LayerStackId::ROOT).0;
        assert!(
            !graph.needs_contextual_open(root, ctx),
            "a context-bearing back-reference to the stage root must not trigger a reopen"
        );
    }

    /// An authored relative path anchors against its parent's identifier and
    /// resolves to the layer interned under the canonical (absolute) identifier
    /// the load path would have produced; an unrelated leaf resolves to `None`.
    /// On-disk files are used so the resolver anchors the `./` and bare
    /// spellings to the same absolute identifier the sublayer is interned
    /// under.
    #[test]
    fn find_relative_resolves_authored() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("root.usda"), b"#usda 1.0\n").unwrap();
        std::fs::write(tmp.path().join("sub.usda"), b"#usda 1.0\n").unwrap();
        let canonical = |leaf: &str| tmp.path().join(leaf).to_string_lossy().into_owned();

        let graph = LayerGraph::from_layers(
            vec![
                sdf::Layer::new(canonical("root.usda"), Box::new(sdf::Data::new())),
                sdf::Layer::new(canonical("sub.usda"), Box::new(sdf::Data::new())),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let root_id = graph.root_id().unwrap();
        let sub_id = graph.id_of(&canonical("sub.usda")).unwrap();

        assert_eq!(graph.find_relative("sub.usda", root_id), Some(sub_id));
        assert_eq!(graph.find_relative("./sub.usda", root_id), Some(sub_id));
        assert_eq!(graph.find_relative("missing.usda", root_id), None);
    }

    /// When anchoring finds no interned layer, resolution falls back to the
    /// bare authored string, so an in-memory graph keyed by literal identifiers
    /// still composes. A directory-bearing parent (`/proj/root.usda`) anchors
    /// the bare `sub.usda` to `/proj/sub.usda`; with nothing interned there,
    /// the fallback matches the child interned under the literal `sub.usda`.
    #[test]
    fn find_relative_falls_back_to_bare_interned() {
        let mut root = sdf::Layer::new_in_memory("/proj/root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["sub.usda"]);
        });
        let sub = sdf::Layer::new_in_memory("sub.usda");

        let graph = LayerGraph::from_layers(vec![root, sub], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        let sub_id = graph.id_of("sub.usda").unwrap();

        assert_eq!(graph.find_relative("sub.usda", root_id), Some(sub_id));
        let ids: Vec<LayerId> = graph.sublayer_stack(root_id).iter().map(|&(id, _)| id).collect();
        assert_eq!(
            ids,
            vec![root_id, sub_id],
            "the bare-named sublayer edge forms via the bare-id fallback"
        );
    }

    /// When both the anchored target and an unrelated layer interned under the
    /// bare authored string are present, the anchored identifier wins: a
    /// relative sublayer resolves to the asset USD anchors it to, not to the
    /// colliding bare-named layer. On-disk files give the parent a real
    /// location so its relative `sub.usda` anchors to the interned
    /// anchored layer.
    #[test]
    fn find_relative_prefers_anchored_over_bare_collision() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("root.usda"), b"#usda 1.0\n").unwrap();
        std::fs::write(tmp.path().join("sub.usda"), b"#usda 1.0\n").unwrap();
        let canonical = |leaf: &str| tmp.path().join(leaf).to_string_lossy().into_owned();

        let graph = LayerGraph::from_layers(
            vec![
                sdf::Layer::new(canonical("root.usda"), Box::new(sdf::Data::new())),
                sdf::Layer::new(canonical("sub.usda"), Box::new(sdf::Data::new())),
                // An unrelated layer interned under the bare authored string.
                sdf::Layer::new("sub.usda", Box::new(sdf::Data::new())),
            ],
            0,
            sdf::LayerRegistry::default(),
        );
        let root_id = graph.root_id().unwrap();
        let anchored_id = graph.id_of(&canonical("sub.usda")).unwrap();

        assert_eq!(
            graph.find_relative("sub.usda", root_id),
            Some(anchored_id),
            "the relative entry resolves to the anchored on-disk asset, not the colliding bare layer",
        );
    }

    /// A leading `./` is normalized before resolution, so a dot-relative entry
    /// resolves to a bare-interned child. Anchoring `./sub.usda` against
    /// `/proj/root.usda` yields `/proj/sub.usda`; with nothing interned there,
    /// the normalized bare `sub.usda` matches via the fallback.
    #[test]
    fn find_relative_strips_dot() {
        let mut root = sdf::Layer::new_in_memory("/proj/root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["./sub.usda"]);
        });
        let sub = sdf::Layer::new_in_memory("sub.usda");

        let graph = LayerGraph::from_layers(vec![root, sub], 0, sdf::LayerRegistry::default());
        let root_id = graph.root_id().unwrap();
        let sub_id = graph.id_of("sub.usda").unwrap();

        assert_eq!(graph.find_relative("./sub.usda", root_id), Some(sub_id));
        assert_eq!(
            graph.find_relative("././sub.usda", root_id),
            Some(sub_id),
            "repeated leading `./` is normalized too"
        );
        let ids: Vec<LayerId> = graph.sublayer_stack(root_id).iter().map(|&(id, _)| id).collect();
        assert_eq!(
            ids,
            vec![root_id, sub_id],
            "the dot-relative entry resolves to the bare-interned child"
        );
    }

    /// `find_relative` follows the resolver's canonicalization rather than raw
    /// path matching: a resolver that aliases an authored `link.usda` to a
    /// fixed canonical leaf resolves the authored name to the layer interned
    /// under that different leaf — what a symlinked or repository-aliased
    /// sublayer needs.
    #[test]
    fn find_relative_follows_resolver_canonicalization() {
        let registry = sdf::LayerRegistry::new(Box::new(LinkResolver {
            inner: ar::DefaultResolver::new(),
        }));
        let graph = LayerGraph::from_layers(
            vec![
                sdf::Layer::new("/canonical/root.usda", Box::new(sdf::Data::new())),
                sdf::Layer::new("/canonical/real.usda", Box::new(sdf::Data::new())),
            ],
            0,
            registry,
        );
        let root_id = graph.root_id().unwrap();
        let real_id = graph.id_of("/canonical/real.usda").unwrap();

        assert_eq!(
            graph.find_relative("link.usda", root_id),
            Some(real_id),
            "the authored leaf resolves through the resolver to the canonical layer"
        );
    }

    /// A graph over in-memory layers named `names`, the first one the root.
    pub(crate) fn named_graph(names: &[&str], resolver: impl ar::Resolver + 'static) -> LayerGraph {
        let layers = names.iter().map(|name| sdf::Layer::new_in_memory(*name)).collect();
        LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::new(Box::new(resolver)))
    }

    /// Under a resolver that leaves the trait's defaults, an authored path is
    /// looked up as written: the two separator spellings name two layers, and
    /// a `./` entry does not reach the layer named without it.
    #[test]
    fn opaque_resolver_keeps_spelling() {
        let mut graph = named_graph(
            &["root.usda", r"a\b.usda", "a/b.usda", "sub.usda"],
            ar::tests::TestResolver(|| Err(io::Error::from(io::ErrorKind::NotFound))),
        );
        let root = graph.root_id().unwrap();
        let back = graph.id_of(r"a\b.usda").unwrap();
        let forward = graph.id_of("a/b.usda").unwrap();
        assert_ne!(back, forward);

        assert_eq!(graph.refresh_demanded_sublayer(root, r"a\b.usda"), Ok(back));
        assert_eq!(graph.refresh_demanded_sublayer(root, "a/b.usda"), Ok(forward));
        assert!(graph.refresh_demanded_sublayer(root, "./sub.usda").is_err());
        assert_eq!(graph.find_relative("./sub.usda", root), None);
    }

    /// A resolver that gives `./sub.usda` the in-memory identifier `sub.usda`
    /// reaches the layer of that name.
    #[test]
    fn in_memory_identifier_override() {
        let mut graph = named_graph(&["root.usda", "sub.usda"], DotResolver);
        let root = graph.root_id().unwrap();
        let sub = graph.id_of("sub.usda").unwrap();

        assert_eq!(graph.refresh_demanded_sublayer(root, "./sub.usda"), Ok(sub));
        assert_eq!(graph.find_relative("./sub.usda", root), Some(sub));
    }

    /// Under the default resolver every spelling of a relative path names
    /// the one in-memory layer, as a sublayer entry of any parent and as an
    /// arc target.
    #[test]
    fn separator_spellings_share_layer() {
        let mut graph = named_graph(
            &["root.usda", "p1.usda", "p2.usda", "sub/layer.usda"],
            ar::DefaultResolver::new(),
        );
        let target = graph.id_of("sub/layer.usda").unwrap();
        let spellings = [r"sub\layer.usda", "sub/layer.usda", r".\sub\layer.usda"];
        for (parent, spelling) in ["root.usda", "p1.usda", "p2.usda"].into_iter().zip(spellings) {
            let parent = graph.id_of(parent).unwrap();
            assert_eq!(
                graph.refresh_demanded_sublayer(parent, spelling),
                Ok(target),
                "{spelling}"
            );
            assert_eq!(graph.find_relative(spelling, parent), Some(target), "{spelling}");
        }
    }

    /// A resolver that wraps the default one and forwards its identifier
    /// rules keeps them: every spelling still names the one in-memory layer.
    #[test]
    fn wrapper_forwards_identifier_rules() {
        let mut graph = named_graph(
            &["root.usda", "sub/layer.usda"],
            LinkResolver {
                inner: ar::DefaultResolver::new(),
            },
        );
        let root = graph.root_id().unwrap();
        let target = graph.id_of("sub/layer.usda").unwrap();
        for spelling in [r"sub\layer.usda", r".\sub\layer.usda", "./sub/layer.usda"] {
            assert_eq!(
                graph.refresh_demanded_sublayer(root, spelling),
                Ok(target),
                "{spelling}"
            );
        }
        assert!(graph.layer_registry().is_context_dependent_path("lib/sub.usda"));
    }

    /// A resolver under which an asset path is its own identifier wherever
    /// it is authored, and an in-memory layer's identifier is the path
    /// without its leading `./` segments.
    struct DotResolver;

    impl ar::Resolver for DotResolver {
        fn create_identifier(
            &self,
            asset_path: &str,
            _anchor: Option<&ResolvedPath>,
            _context: &ar::ResolverContext,
        ) -> String {
            asset_path.to_string()
        }
        fn resolve(&self, asset_path: &str, _context: &ar::ResolverContext) -> Option<ResolvedPath> {
            Some(ResolvedPath::new(asset_path))
        }
        fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
            self.resolve(asset_path, ar::ResolverContext::empty())
        }
        fn open_asset(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
            Err(io::Error::new(io::ErrorKind::NotFound, resolved_path.to_string()))
        }
        fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
            Cow::Borrowed(asset_path.trim_start_matches("./"))
        }

        fn open_asset_for_write(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }

    /// A resolver whose `create_identifier` aliases an authored `link.usda` to
    /// a fixed canonical leaf, modeling a symlinked or repository-aliased asset
    /// the resolver canonicalizes away. Every other path falls through to the
    /// default filesystem behavior.
    struct LinkResolver {
        inner: ar::DefaultResolver,
    }

    impl ar::Resolver for LinkResolver {
        fn create_identifier(
            &self,
            asset_path: &str,
            anchor: Option<&ResolvedPath>,
            context: &ar::ResolverContext,
        ) -> String {
            if asset_path.ends_with("link.usda") {
                "/canonical/real.usda".to_string()
            } else {
                self.inner.create_identifier(asset_path, anchor, context)
            }
        }
        fn resolve(&self, asset_path: &str, context: &ar::ResolverContext) -> Option<ResolvedPath> {
            self.inner.resolve(asset_path, context)
        }
        fn create_default_context(&self) -> ar::ResolverContext {
            self.inner.create_default_context()
        }

        fn create_default_context_for_asset(&self, asset_path: &str) -> ar::ResolverContext {
            self.inner.create_default_context_for_asset(asset_path)
        }

        fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
            self.inner.resolve_for_new_asset(asset_path)
        }
        fn open_asset(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
            self.inner.open_asset(resolved_path)
        }
        fn is_context_dependent_path(&self, asset_path: &str) -> bool {
            self.inner.is_context_dependent_path(asset_path)
        }
        fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
            self.inner.in_memory_identifier(asset_path)
        }
        fn modification_timestamp(&self, asset_path: &str, resolved_path: &ResolvedPath) -> Option<SystemTime> {
            self.inner.modification_timestamp(asset_path, resolved_path)
        }

        fn open_asset_for_write(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
            self.inner.open_asset_for_write(resolved_path)
        }
    }
}
