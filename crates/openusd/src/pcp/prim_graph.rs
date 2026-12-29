//! Composition graph: arena-backed node tree and strength ordering.
//!
//! [`PrimIndexGraph`] stores the composition [`Node`]s of a single prim in an
//! append-only arena plus a separate strength-order projection. A prim's graph
//! shares the arena with its parent's until it adds a node of its own, and
//! holds each node's site path and contribution flags for itself. See the
//! [module-level docs](super) for the composition overview and
//! [`PrimIndex`](crate::pcp::PrimIndex) for value resolution over the graph.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::sync::Arc;
use std::{fmt, iter};

use bitflags::bitflags;
use rustc_hash::FxHashMap;

use crate::sdf::{LayerOffset, Path};

use super::LayerId;
use super::layer_stack::LayerStackId;
use super::mapping::MapFunction;

/// Whether an arc introduces a class hierarchy node — an inherit or a
/// specializes (C++ `PcpIsClassBasedArc`).
pub(crate) fn is_class_based_arc(arc: ArcType) -> bool {
    matches!(arc, ArcType::Inherit | ArcType::Specialize)
}

/// The type of composition arc that introduced a [`Node`].
///
/// Variants are ordered by LIVERPS strength (strongest first). The
/// derived `PartialOrd`/`Ord` use the discriminant, so
/// `Root < Inherit < … < Specialize`.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArcType {
    /// Direct opinions from the root layer stack (sublayers).
    Root,
    /// Inherited from a class prim.
    Inherit,
    /// Contributed by a selected variant.
    Variant,
    /// Contributed by a relocate (non-destructive namespace remapping).
    Relocate,
    /// Brought in via a reference arc.
    Reference,
    /// Brought in via a payload arc.
    Payload,
    /// Contributed by a specializes arc (weakest).
    Specialize,
}

/// Stable handle to a [`Node`] within a [`PrimIndex`](crate::pcp::PrimIndex)'s
/// composition graph (C++ `PcpNodeRef`).
///
/// A handle stays valid for the life of the index: the node arena is only
/// ever appended to, never reordered, so a `NodeId` is safe to store in
/// another node's `parent`/`children`/`origin`. The sentinel value
/// [`INVALID`](Self::INVALID) represents the absence of a node.
///
/// `Ord` is by arena index, which the task queue uses for a deterministic
/// tiebreak among equal-priority tasks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(pub(crate) u32);

impl NodeId {
    /// Sentinel: no node.
    pub const INVALID: Self = Self(u32::MAX);

    /// Returns `true` if this handle points to an actual node.
    pub fn is_valid(self) -> bool {
        self.0 != u32::MAX
    }

    /// Converts to a `usize` for indexing into the arena.
    pub(crate) fn idx(self) -> usize {
        self.0 as usize
    }

    /// This handle, or `None` for the [`INVALID`](Self::INVALID) sentinel.
    pub(crate) fn valid(self) -> Option<Self> {
        self.is_valid().then_some(self)
    }
}

impl Default for NodeId {
    /// The default handle is the [`INVALID`](Self::INVALID) sentinel.
    fn default() -> Self {
        Self::INVALID
    }
}

bitflags! {
    /// Per-node composition state, mirroring the booleans carried by C++
    /// `PcpNodeRef`.
    ///
    /// Most bits are reserved for parity features not yet wired up; only the
    /// flags set during composition today affect resolution. Reserving the
    /// full surface now keeps later work from re-editing [`Node`].
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct NodeFlags: u16 {
        /// Contributes no spec of its site. The restriction depth says whether
        /// it still supplies ancestral opinions.
        const INERT = 1 << 0;
        /// Hidden from value resolution but retained for change tracking.
        const CULLED = 1 << 1;
        /// Has an arc this prim's own indexing added on its way to the root
        /// (C++ `HasTransitiveDirectDependency`), rather than only arcs its
        /// graph was seeded with from its parent's.
        const TRANSITIVE_DIRECT = 1 << 2;
        /// A reference or payload arc to the pseudo-root of a layer stack
        /// whose root layer names no usable `defaultPrim`, or `.` (C++
        /// `_EvalRefOrPayloadArcs`'s dependency placeholder). It is inert and
        /// starts unrestricted, so it composes no spec and still supplies
        /// variant selections to the prims below.
        const DEFAULT_PLACEHOLDER = 1 << 3;
        /// Children are prohibited (e.g. an unloaded payload).
        const PROHIBITED_CHILDREN = 1 << 4;
        /// Added by implied inherit/specialize propagation.
        const IMPLIED_CLASS = 1 << 5;
        /// Introduced by a directly-authored arc (not implied).
        const DIRECT = 1 << 6;
        /// Introduced through a specializes arc; globally weak (spec 10.4.1).
        const HAS_SPECIALIZES = 1 << 7;
        /// Lies inside a selected variant branch.
        const VARIANT_BRANCH = 1 << 8;
        /// A layer authors `clips` at the node's contributing site, or at a
        /// namespace ancestor of it the node stood at (C++
        /// `PcpNodeRef::HasValueClips`). An empty dictionary counts.
        const HAS_VALUE_CLIPS = 1 << 9;
        /// Culled by a relocation, which supersedes the node or moves its
        /// content away, whatever specs its subtree holds (C++
        /// `_ElideSubtree`).
        const ELIDED = 1 << 10;
    }
}

/// The bits of [`NodeFlags`] each prim holds for itself ([`NodeSite`]),
/// because they say what a node contributes at that prim's depth. The rest
/// describe the arc, and a prim's children share them with it ([`NodeData`]).
const PER_PRIM: NodeFlags = NodeFlags::INERT
    .union(NodeFlags::CULLED)
    .union(NodeFlags::TRANSITIVE_DIRECT)
    .union(NodeFlags::PROHIBITED_CHILDREN)
    .union(NodeFlags::HAS_VALUE_CLIPS)
    .union(NodeFlags::ELIDED);

/// A single node in the composition graph (C++ `PcpNodeRef`): a view of one
/// node of a [`PrimIndex`](crate::pcp::PrimIndex), borrowed from the index.
///
/// Each node represents a site (layer stack + path) contributing opinions to
/// a composed prim. The identity getters ([`layer_id`](Self::layer_id),
/// [`path`](Self::path), [`arc`](Self::arc)) say *what* it contributes. The
/// namespace mappings ([`map_to_parent`](Self::map_to_parent),
/// [`map_to_root`](Self::map_to_root)) translate paths across composition
/// arcs. The links ([`parent`](Self::parent), [`children`](Self::children),
/// [`origin`](Self::origin)) record its place in the composition tree.
///
/// The view is `Copy`, and what a getter borrows lives as long as the index,
/// so `index.node(id).path()` outlives the view it was read through.
#[derive(Clone, Copy)]
pub struct Node<'a> {
    graph: &'a PrimIndexGraph,
    id: NodeId,
}

impl<'a> Node<'a> {
    fn data(self) -> &'a NodeData {
        &self.graph.shared.nodes[self.id.idx()]
    }

    fn site(self) -> &'a NodeSite {
        &self.graph.sites[self.id.idx()]
    }

    /// This node's handle in its index.
    pub fn id(self) -> NodeId {
        self.id
    }

    /// Id of the strongest layer contributing at this site. A representative
    /// for callers that key on a single layer (dependencies, dumps); value
    /// resolution iterates the node's resolved layer-stack members instead.
    pub fn layer_id(self) -> LayerId {
        self.data().representative
    }

    /// Handle to this node's layer stack (C++ `PcpNodeRef::GetLayerStack`).
    /// Resolve it to members through the owning
    /// [`GraphState::layer_stack`](crate::pcp::layer_graph::GraphState::layer_stack);
    /// for value resolution fold each member's sublayer offset onto this node's
    /// arc offset (`map_to_root.time_offset()`).
    pub(crate) fn layer_stack_id(self) -> LayerStackId {
        self.data().layer_stack
    }

    /// The path within this node's layer stack (C++ `PcpNodeRef::GetPath`); may
    /// differ from the composed path due to arc remapping.
    pub fn path(self) -> &'a Path {
        &self.site().path
    }

    /// The composition arc that introduced this node (C++ `GetArcType`).
    pub fn arc(self) -> ArcType {
        self.data().arc
    }

    /// Maps paths from this node's namespace to its parent's (C++
    /// `GetMapToParent`).
    pub fn map_to_parent(self) -> &'a MapFunction {
        &self.data().map_to_parent
    }

    /// Maps paths from this node's namespace directly to the root namespace
    /// (C++ `GetMapToRoot`), which for a prim in a prototype is that of the
    /// instance the prototype composes as.
    pub fn map_to_root(self) -> &'a MapFunction {
        &self.data().map_to_root
    }

    /// Structural parent, or `None` for a root node.
    pub fn parent(self) -> Option<NodeId> {
        self.data().parent.valid()
    }

    /// Structural children, in strength order among siblings.
    pub fn children(self) -> impl Iterator<Item = NodeId> + 'a {
        self.graph.children(self.id)
    }

    /// Node that introduced this arc (C++ `GetOriginNode`): the parent for a
    /// direct arc, the propagated-from node for an implied class or graft, or
    /// `None` for the synthetic root.
    pub fn origin(self) -> Option<NodeId> {
        self.data().origin.valid()
    }

    /// Namespace depth at which the introducing arc was authored (C++
    /// `PcpNode::GetNamespaceDepth`): the prim-element count of the parent
    /// site's path when this node was added.
    pub fn namespace_depth(self) -> u16 {
        self.data().namespace_depth
    }

    /// This node's index among the same-arc-type siblings at its origin (C++
    /// `GetSiblingNumAtOrigin`).
    pub(crate) fn sibling_num_at_origin(self) -> u16 {
        self.data().sibling_num_at_origin
    }

    /// Whether any layer in this node's stack authors a spec at its path (C++
    /// `PcpNode::HasSpecs`). A node carrying its full site layer stack may
    /// author nothing at a deepened child path; such a node contributes no
    /// opinions and is not counted as content.
    pub fn has_specs(self) -> bool {
        self.site().has_specs
    }

    /// How many of the node's stack's strongest layers are known to author no
    /// spec at its path: the position of the first that does, when the
    /// indexer found [`has_specs`](Self::has_specs) by probing them in order,
    /// and 0 otherwise. A layer before it holds no field at the path either.
    /// It is 0 for an inert node, whose site an edit may change without
    /// reaching the index.
    pub(crate) fn spec_from(self) -> u16 {
        let site = self.site();
        if site.has_specs && !self.is_inert() {
            site.spec_from
        } else {
            0
        }
    }

    /// Namespace depth at which this node's spec contribution was restricted
    /// (C++ `PcpNode::GetSpecContributionRestrictedDepth`), or 0 when
    /// unrestricted.
    pub(crate) fn restriction_depth(self) -> u16 {
        self.site().restriction_depth
    }

    /// Whether the node may contribute the specs at its site (C++
    /// `PcpNodeRef::CanContributeSpecs`): it is neither inert nor culled.
    pub(crate) fn can_contribute_specs(self) -> bool {
        !self.site().flags.intersects(NodeFlags::INERT | NodeFlags::CULLED)
    }

    /// Whether a relocation can act on the node in the prims beneath: it is
    /// neither inert nor [elided](NodeFlags::ELIDED), as it would stay there.
    pub(crate) fn relocates_beneath(self) -> bool {
        !self.site().flags.intersects(NodeFlags::INERT | NodeFlags::ELIDED)
    }

    /// Whether the node contributes an opinion: it
    /// [may](Self::can_contribute_specs), and its site holds a spec.
    pub(crate) fn contributes(self) -> bool {
        self.can_contribute_specs() && self.has_specs()
    }

    /// Composition state bits.
    pub fn flags(self) -> NodeFlags {
        self.data().flags | self.site().flags
    }

    /// True when this node is marked to contribute no spec of its site (C++
    /// `SetInert`), such as the synthetic tree root or a class placeholder
    /// added by implied-class propagation. A node that is only culled is not.
    pub fn is_inert(self) -> bool {
        self.site().flags.contains(NodeFlags::INERT)
    }

    /// True when this node is retained for composition structure (so an editor
    /// or change tracking can see its arc) but contributes no opinions to value
    /// resolution. Set on a subtree a relocation elides, and on a subtree
    /// without specs that an ancestor's arc brought (C++
    /// `PcpNodeRef::IsCulled`).
    pub fn is_culled(self) -> bool {
        self.site().flags.contains(NodeFlags::CULLED)
    }

    /// Whether an arc this prim's own indexing added lies on this node's way
    /// to the root (C++ `HasTransitiveDirectDependency`).
    pub(crate) fn is_transitive_direct(self) -> bool {
        self.site().flags.contains(NodeFlags::TRANSITIVE_DIRECT)
    }

    /// Whether this node brings a prototype of the prim content to share: an
    /// arc the prim's own indexing added leads to it, and it contributes a
    /// spec.
    pub(crate) fn is_shared_content(self) -> bool {
        self.may_share_content() && self.has_specs()
    }

    /// Whether this node brings a prototype of the prim content to share, or
    /// may with a spec at its site.
    fn may_share_content(self) -> bool {
        self.is_transitive_direct() && self.can_contribute_specs()
    }

    /// Whether this node stands for a dependency of the prim on its site (C++
    /// `PcpNodeIntroducesDependency`). An inert class node does only where its
    /// arc is authored, not where the class was implied or propagated to.
    ///
    /// An inert specialize whose parent is not the local root also needs a site
    /// that no instance silences; [`NonSiteDeps::instances`] records those that
    /// one does. C++ never counts such a specialize, since it has a copy under
    /// the root. Where that copy is inert too, C++ keeps the prim's index when
    /// the class goes.
    pub(crate) fn introduces_dependency(self) -> bool {
        if !self.is_inert() {
            return true;
        }
        let direct = self.origin() == self.parent();
        match self.arc() {
            ArcType::Inherit => direct,
            ArcType::Specialize => {
                direct && (self.parent() == self.graph.local_root().valid() || !self.is_instance_silenced())
            }
            _ => true,
        }
    }

    /// Whether the node's site lies at or beneath one an instance silences
    /// ([`NonSiteDeps::instances`]).
    fn is_instance_silenced(self) -> bool {
        self.graph.non_site_deps().is_some_and(|deps| {
            deps.instances
                .iter()
                .any(|(stack, path)| *stack == self.layer_stack_id() && self.path().has_prefix(path))
        })
    }

    /// True when this node is a `defaultPrim` target at the pseudo-root
    /// ([`DEFAULT_PLACEHOLDER`](NodeFlags::DEFAULT_PLACEHOLDER)). It is inert,
    /// but its site is a dependency, so an edit in the target layer stack
    /// reaches the prim.
    pub(crate) fn is_default_placeholder(self) -> bool {
        self.data().flags.contains(NodeFlags::DEFAULT_PLACEHOLDER)
    }
}

impl fmt::Debug for Node<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Node")
            .field("id", &self.id)
            .field("data", self.data())
            .field("site", self.site())
            .finish()
    }
}

/// Everything [`PrimIndexGraph::add_child`] needs to insert a node. The
/// fields with defaults are the ones most arcs leave alone.
#[derive(Debug, Clone)]
pub(crate) struct NodeDesc {
    /// Handle to the layer stack contributing opinions at the site.
    pub(crate) layer_stack: LayerStackId,
    /// The strongest layer of [`layer_stack`](Self::layer_stack).
    pub(crate) representative: LayerId,
    /// The site's path within that layer stack.
    pub(crate) path: Path,
    /// The composition arc introducing the node.
    pub(crate) arc: ArcType,
    /// Maps paths from the node's namespace to its parent's.
    pub(crate) map_to_parent: MapFunction,
    /// The node that introduced the arc, or `None` for the structural parent,
    /// which is the origin of a directly authored arc.
    pub(crate) origin: Option<NodeId>,
    /// The namespace depth the arc was introduced at, or `None` for the
    /// prim-element count of the parent site's path.
    pub(crate) namespace_depth: Option<u16>,
    /// The node's index among the same-arc-type siblings at its origin.
    pub(crate) sibling_num_at_origin: u16,
    /// Whether a layer of the stack authors a spec at the path.
    pub(crate) has_specs: bool,
    /// How many of the stack's strongest layers are known to author no spec
    /// at the path ([`Node::spec_from`]).
    pub(crate) spec_from: u16,
    /// The depth the node's spec contribution is restricted at, 0 for none.
    pub(crate) restriction_depth: u16,
    /// The node's state bits, of either half.
    pub(crate) flags: NodeFlags,
}

impl NodeDesc {
    /// A spec-bearing, unrestricted node for a directly authored arc.
    pub(crate) fn new(
        layer_stack: LayerStackId,
        representative: LayerId,
        path: Path,
        arc: ArcType,
        map_to_parent: MapFunction,
    ) -> Self {
        Self {
            layer_stack,
            representative,
            path,
            arc,
            map_to_parent,
            origin: None,
            namespace_depth: None,
            sibling_num_at_origin: 0,
            has_specs: true,
            spec_from: 0,
            restriction_depth: 0,
            flags: NodeFlags::empty(),
        }
    }

    /// Records the position in the node's stack of the strongest layer that
    /// authors a spec at its path, `None` when no layer does.
    pub(crate) fn set_first_spec(&mut self, first: Option<u16>) {
        self.has_specs = first.is_some();
        self.spec_from = first.unwrap_or(0);
    }
}

/// The half of a node that a prim's children share with it: the arc, the
/// links, the maps and the bits that describe the arc.
#[derive(Debug, Clone, PartialEq)]
struct NodeData {
    /// Handle to the layer stack contributing opinions at this site (C++
    /// `PcpNode::GetLayerStack`). Resolve it to members through the owning
    /// layer graph's
    /// [`layer_stack`](crate::pcp::layer_graph::GraphState::layer_stack) rather
    /// than storing them on each node. The stack also carries the composed
    /// expression variables this node's opinions resolve against
    /// (`LayerGraph::stack_variables`).
    layer_stack: LayerStackId,
    /// The strongest (representative) layer of
    /// [`layer_stack`](Self::layer_stack) (C++
    /// `PcpNode::GetLayerStack()->GetLayers().front()`). Cached so
    /// [`Node::layer_id`] — the member handle dependencies and dumps key on —
    /// resolves without the layer graph. Structural identity
    /// ([`same_site`](PrimIndexGraph::same_site),
    /// [`node_using_site`](PrimIndexGraph::node_using_site)) keys on
    /// [`layer_stack`](Self::layer_stack) instead.
    representative: LayerId,
    /// The composition arc that introduced this node.
    arc: ArcType,
    /// Maps paths from this node's namespace to its parent's namespace.
    map_to_parent: MapFunction,
    /// Maps paths from this node's namespace directly to the root namespace.
    /// Computed as `parent.map_to_root.compose(self.map_to_parent)`.
    map_to_root: MapFunction,
    /// Structural parent, or [`NodeId::INVALID`] for a root node.
    parent: NodeId,
    /// Node that introduced this arc (C++ `GetOriginNode`): the parent for a
    /// direct arc, or the propagated-from node for an implied class or graft.
    /// [`NodeId::INVALID`] only for the synthetic root.
    origin: NodeId,
    /// The first of this node's children, or [`NodeId::INVALID`] for none. With
    /// [`last_child`](Self::last_child) and each child's
    /// [`next_sibling`](Self::next_sibling) it forms the child list (C++
    /// `_Node::_Indexes`), in strength order.
    first_child: NodeId,
    /// The last of this node's children.
    last_child: NodeId,
    /// The next child of this node's parent.
    next_sibling: NodeId,
    /// Namespace depth at which the introducing arc was authored (C++
    /// `PcpNode::GetNamespaceDepth`): the prim-element count of the parent
    /// site's path when this node was added. Used by implied
    /// inherits/specializes that propagate toward the root, and by
    /// [`PrimIndexGraph::depth_below_introduction`].
    namespace_depth: u16,
    /// This node's index among the same-arc-type siblings at its origin (C++
    /// `GetSiblingNumAtOrigin`): the place of the arc in its composed list, or
    /// of the variant set. Carried onto implied copies so their relative
    /// strength is preserved.
    sibling_num_at_origin: u16,
    /// The bits of [`NodeFlags`] outside [`PER_PRIM`].
    flags: NodeFlags,
}

/// The half of a node each prim holds for itself: where the node sits in that
/// prim's namespace, and what it contributes there.
///
/// C++ `PcpPrimIndex_Graph::_UnsharedData` holds the same, except that it
/// keeps `inert` with the shared node. Here [`INERT`](NodeFlags::INERT) is per
/// prim: a prim inside an instance inerts nodes it took from its parent, and
/// its graph still shares the parent's [`GraphData`].
#[derive(Debug, Clone)]
struct NodeSite {
    /// The path within the node's layer stack (may differ from the composed
    /// path due to remapping).
    path: Path,
    /// Namespace depth at which this node's spec contribution was restricted
    /// (C++ `PcpNode::GetSpecContributionRestrictedDepth`), or 0 when
    /// unrestricted.
    ///
    /// A relocate source / salted-earth root is restricted at its own depth
    /// (`path.element_count()`): its direct site contributes nothing, but the
    /// ancestral opinions above it — the "spooky ancestors" a relocation pulls
    /// through — still do. A non-zero depth allows ancestral opinions only at
    /// paths shallower than it (see
    /// [`node_can_contribute_ancestral`](crate::pcp::prim_indexer)).
    restriction_depth: u16,
    /// Whether any layer in the node's stack authors a spec at
    /// [`path`](Self::path) (C++ `PcpNode::HasSpecs`). Under the
    /// full-site-stack model a node may carry its whole layer stack yet author
    /// no spec at its path — a seeded ancestral site deepened to a child that
    /// has no opinion there. Such a node is kept for structure (it may still
    /// introduce arcs at the deepened path) but contributes nothing to value
    /// resolution and is not counted by
    /// [`is_empty`](crate::pcp::PrimIndex::is_empty). The node of an empty arc
    /// target likewise carries `false`.
    has_specs: bool,
    /// How many of the stack's strongest layers are known to author no spec
    /// at [`path`](Self::path), where [`has_specs`](Self::has_specs) was
    /// established by probing them in order ([`Node::spec_from`]).
    spec_from: u16,
    /// The bits of [`NodeFlags`] inside [`PER_PRIM`].
    flags: NodeFlags,
}

/// One contributing prim spec in a [`PrimIndex`](crate::pcp::PrimIndex)'s
/// memoized spec stack (C++ `PcpPrimIndex`'s spec stack): the node it came
/// from, the layer that authored it, and that layer's time offset folded to the
/// root namespace.
///
/// An entry exists for each `(node, layer)` where the layer authors a spec at
/// the node's path; the stack collects them in strength order.
/// [`node`](Self::node) indexes the arena; resolve it through
/// [`PrimIndex::node`](crate::pcp::PrimIndex::node). [`offset`](Self::offset)
/// is the member's sublayer offset composed onto the node's arc offset
/// (`map_to_root().time_offset()`), the value-resolution view of the member's
/// retiming to root. See
/// [`PrimIndex::finalize_spec_stack`](crate::pcp::PrimIndex) for how the stack
/// is built and read.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct SpecSite {
    /// The contributing node, by arena handle.
    pub(crate) node: NodeId,
    /// The layer that authored the spec at the node's path.
    pub(crate) layer: LayerId,
    /// The contributing layer's time offset folded to the root namespace.
    pub(crate) offset: LayerOffset,
}

/// The map from a node's site to the composed prim's namespace that a change at
/// the site is reported through ([`PrimIndexGraph::dependency_map`]).
#[derive(Debug, Clone)]
pub(crate) struct DependencyMap<'a> {
    map: Cow<'a, MapFunction>,
    /// Whether a path is dropped where another pair of the map owns the target
    /// it lands on. An arc in a variant keeps what it brings there.
    check_owner: bool,
}

impl<'a> DependencyMap<'a> {
    /// A node's whole `map_to_root`.
    pub(crate) fn of(map: &'a MapFunction) -> Self {
        Self {
            map: Cow::Borrowed(map),
            check_owner: true,
        }
    }

    /// The composed path a change at `changed` lands on, if any.
    pub(crate) fn translate(&self, changed: &Path) -> Option<Path> {
        match self.check_owner {
            true => self.map.translate_to_target(changed),
            false => self.map.map_source_to_target(&changed.strip_variant_selections()),
        }
    }

    /// This map, owning its mapping.
    pub(crate) fn into_owned(self) -> DependencyMap<'static> {
        DependencyMap {
            map: Cow::Owned(self.map.into_owned()),
            check_owner: self.check_owner,
        }
    }
}

/// The nodes of a composition graph with everything a prim's children take
/// from it unchanged: the arena of [`NodeData`], the strength order over it,
/// and the root.
#[derive(Debug, Clone, Default, PartialEq)]
struct GraphData {
    /// The node arena in insertion order.
    nodes: Vec<NodeData>,
    /// The arena's handles, strongest first.
    strength_order: Vec<NodeId>,
    /// The synthetic tree root, or [`NodeId::INVALID`] before
    /// [`PrimIndexGraph::init_root`].
    root: NodeId,
    /// Whether a relocate or an arc map holding a relocation was ever added, to
    /// this graph, one grafted into it or an ancestor's it was seeded from.
    has_relocates: bool,
}

/// Arena-based composition graph.
///
/// The node arena is in insertion (structural) order: it is only ever
/// appended to, never reordered, so a [`NodeId`] (an index into it) stays
/// valid for the life of the index and is safe to store in another node's
/// links. Strongest-to-weakest strength order is a separate projection,
/// [`strength_order`](Self::strength_order), holding the same handles permuted
/// — value resolution walks it, not the arena.
///
/// A node is stored in two halves (C++ `PcpPrimIndex_Graph`'s node pool and
/// its unshared data). [`GraphData`] holds what a child prim's graph takes
/// from its parent's unchanged, behind an `Arc` both graphs hold until one of
/// them adds a node or rewrites a map. `sites` holds what each prim has of its
/// own, one [`NodeSite`] per node.
///
/// The root is the synthetic, inert tree root created by
/// [`init_root`](Self::init_root): every otherwise-parentless node attaches
/// under it, so the graph is a single rooted tree rather than a forest. It is
/// [`NodeId::INVALID`] for the hand-built test graphs that never call
/// `init_root`.
#[derive(Debug, Clone, Default)]
pub(crate) struct PrimIndexGraph {
    /// Nodes, links, maps and arc flags, shared with the graph this one was
    /// seeded from until either changes them ([`data_mut`](Self::data_mut)).
    shared: Arc<GraphData>,
    /// One entry per node of `shared`, by [`NodeId`].
    sites: Vec<NodeSite>,
    /// This index's dependencies that the sites of its nodes do not express,
    /// or `None` when it has none — the common case, which the single
    /// pointer keeps to one machine word.
    ///
    /// Shared, not owned: a child prim seeds from its parent's graph
    /// ([`Indexer::seed`](super::prim_indexer::Indexer)), so a referenced
    /// asset's whole subtree inherits one non-empty value. Copy-on-write
    /// through [`non_site_deps_mut`](Self::non_site_deps_mut) means only a
    /// descendant that records a dependency of its own pays for a copy.
    non_site_deps: Option<Arc<NonSiteDeps>>,
    /// Whether the strength order is the pre-order walk of the tree. Inserting
    /// a node, or making room for one ([`reserve`](Self::reserve)), clears it.
    finalized: bool,
    /// Whether the prim composes `instanceable` to `true`, which makes it an
    /// instance where it has content to share. Recorded only for a graph that
    /// holds relocations.
    instanceable: bool,
}

/// Dependencies of a prim index that the site registration of its nodes does
/// not express: the arc that created them grafted no node, what was read is
/// layer metadata, or the node may introduce no dependency.
///
/// [`Dependencies`](super::dependencies::Dependencies) registers each so a
/// later edit can still find the index to recompose; each skipped arc is
/// separately surfaced as its own
/// [`CompositionDiagnostic`](super::CompositionDiagnostic).
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct NonSiteDeps {
    /// Layer ids of reference/payload target roots a composition arc resolved
    /// to but skipped because the target layer was muted (its sublayer stack
    /// came out empty). A muted target contributes no node, so without this the
    /// index keeps no trace of the dependency and unmuting the target could not
    /// find it to recompose.
    pub(crate) muted_external: Vec<LayerId>,
    /// Canonical identifiers of reference/payload targets a composition arc
    /// resolved to but skipped because the target was muted *before it was ever
    /// loaded* — the target has no interned [`LayerId`], so
    /// [`muted_external`](Self::muted_external) cannot record it. The
    /// identifier is the one the muted set matched (C++ `Pcp_MutedLayers`), so
    /// unmuting that same canonical identifier fans the invalidation back to
    /// this index.
    pub(crate) muted_unloaded: Vec<String>,
    /// Layers whose `defaultPrim` a reference or payload consulted because the
    /// arc named no target prim.
    ///
    /// Recorded whether or not a default was found: an edit of the field must
    /// recompose this prim and its namespace descendants, wherever the default
    /// led. Held as a layer id because that is
    /// what the field is keyed by: the ancestral seed deepens every node path
    /// ([`append_child_name_to_all_sites`](PrimIndexGraph::append_child_name_to_all_sites)),
    /// which a site-shaped record would not survive.
    pub(crate) default_prim: Vec<LayerId>,
    /// The variant sets whose selection the build left to a variant
    /// fallback, with the variant it chose, sorted by stack and set once the
    /// graph is built. A variant added to or removed from such a set can
    /// change the selection without touching any site the graph reads.
    pub(crate) fallbacks: Vec<FallbackRead>,
    /// The sites of the nodes the build silenced as local to an instance, each
    /// at the instance the prim reads a child of. Such a node may stand for no
    /// dependency of the prim ([`Node::introduces_dependency`]), yet an edit
    /// of its site can change what the instance shares, or make it an ordinary
    /// prim, and with it what the prim composes.
    pub(crate) instances: Vec<InstanceSite>,
    /// The sites whose spec can decide what an instanceable prim shares, and
    /// so whether it is an instance, for each such prim the prim reads a child
    /// of ([`PrimIndexGraph::shared_reads`]).
    pub(crate) shared: Vec<SharedRead>,
}

/// The site of a node local to an instance: a layer stack and the node's path
/// in it.
pub(crate) type InstanceSite = (LayerStackId, Path);

/// A site whose spec can give a prototype of an instanceable prim content to
/// share, and whether one was there when the prim composed. The first spec at
/// the site, or the loss of the last, may change what the prim shares.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct SharedRead {
    /// The site of the node the arc leads to.
    pub(crate) site: InstanceSite,
    /// Whether a layer of the stack held a spec at the site.
    pub(crate) present: bool,
}

/// The instance sites a prim's composition read, by how an edit reaches the
/// prim through one.
#[derive(Debug, Clone, Default)]
pub(crate) struct InstanceSites {
    /// The sites of the nodes silenced as local to an instance
    /// ([`NonSiteDeps::instances`]).
    pub(crate) silenced: Vec<InstanceSite>,
    /// The sites whose spec can decide what an instance shares
    /// ([`NonSiteDeps::shared`]).
    pub(crate) shared: Vec<InstanceSite>,
}

impl InstanceSites {
    /// Whether the prim read no instance site.
    pub(crate) fn is_empty(&self) -> bool {
        self.silenced.is_empty() && self.shared.is_empty()
    }
}

/// A variant set whose selection a build left to the cache's variant fallbacks
/// (C++ `_EvalNodeFallbackVariant`), and the fallback it chose.
///
/// The choice is a position in the cache's fallback list for the set, which
/// stays fixed for the cache's lifetime
/// ([`IndexCache::new`](super::IndexCache::new)).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct FallbackRead {
    /// The layer stack the set's variants were composed in.
    pub(crate) stack: LayerStackId,
    /// The variant set's path, with an empty selection (`/A{lod=}`).
    pub(crate) set: Path,
    /// The position of the first fallback the set holds a variant for, or
    /// `None` when it holds none of them.
    pub(crate) chosen: Option<usize>,
}

impl NonSiteDeps {
    /// Sorts and deduplicates every vector. One target reached through both a
    /// `references` and a `payload` arc, or through several sub-builds, records
    /// once.
    fn dedup(&mut self) {
        self.muted_external.sort_unstable();
        self.muted_external.dedup();
        self.muted_unloaded.sort_unstable();
        self.muted_unloaded.dedup();
        self.default_prim.sort_unstable();
        self.default_prim.dedup();
        self.fallbacks.sort_unstable();
        self.fallbacks.dedup();
        self.instances.sort_unstable();
        self.instances.dedup();
        self.shared.sort_unstable();
        self.shared.dedup();
    }
}

impl PrimIndexGraph {
    /// Whether a child seeded from `other` would be seeded alike from this.
    pub(crate) fn hands_down_as(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.shared, &other.shared) || self.shared == other.shared)
            && self.sites.len() == other.sites.len()
            && self.sites.iter().zip(&other.sites).all(|(a, b)| {
                a.path == b.path
                    && a.restriction_depth == b.restriction_depth
                    && a.flags.difference(NodeFlags::TRANSITIVE_DIRECT)
                        == b.flags.difference(NodeFlags::TRANSITIVE_DIRECT)
            })
            && self.non_site_deps == other.non_site_deps
    }

    /// The sites of the nodes one of this graph and `other` holds and the other
    /// lacks, where a child with no spec at them erases each: none
    /// [stays without specs](Self::stays_without_specs) in a child, and both
    /// graphs hand down the same without them. `None` where the graphs differ
    /// otherwise, or a node of one acts on others beneath it.
    pub(crate) fn erasable_difference(&self, other: &Self) -> Option<Vec<(LayerStackId, Path)>> {
        let acts_beneath = |node: Node<'_>| node.is_default_placeholder() || node.arc() == ArcType::Relocate;
        if self.non_site_deps != other.non_site_deps || self.nodes().chain(other.nodes()).any(acts_beneath) {
            return None;
        }
        let (mine, theirs) = (self.missing_from(other)?, other.missing_from(self)?);
        fn without<'g>(graph: &'g PrimIndexGraph, extra: &[bool]) -> Cow<'g, PrimIndexGraph> {
            let mut graph = Cow::Borrowed(graph);
            if extra.contains(&true) {
                graph.to_mut().erase(extra);
            }
            graph
        }
        if !without(self, &mine).hands_down_as(&without(other, &theirs)) {
            return None;
        }
        let sites = |graph: &Self, extra: &[bool]| -> Vec<(LayerStackId, Path)> {
            let nodes = graph.nodes().filter(|node| extra[node.id().idx()]);
            nodes.map(|node| (node.layer_stack_id(), node.path().clone())).collect()
        };
        let mut found = sites(self, &mine);
        found.extend(sites(other, &theirs));
        Some(found)
    }

    /// Marks the nodes `other` has no counterpart of, by [`NodeId`]. `None`
    /// where another node hangs on a marked one, or where a child could keep a
    /// marked one.
    fn missing_from(&self, other: &Self) -> Option<Vec<bool>> {
        let local = self.local_root();
        if !local.is_valid() {
            return None;
        }
        let root_stack = self.node(local).layer_stack_id();
        type Key<'a> = (ArcType, LayerStackId, u16, &'a Path);
        fn key(node: Node<'_>) -> Key<'_> {
            (node.arc(), node.layer_stack_id(), node.namespace_depth(), node.path())
        }
        let mut unmatched: FxHashMap<Key<'_>, usize> = FxHashMap::default();
        for node in other.nodes() {
            *unmatched.entry(key(node)).or_default() += 1;
        }
        let mut missing = vec![false; self.len()];
        for node in self.nodes() {
            if let Some(count) = unmatched.get_mut(&key(node)).filter(|count| **count > 0) {
                *count -= 1;
                continue;
            }
            if self.stays_beneath(node.id(), root_stack) {
                return None;
            }
            missing[node.id().idx()] = true;
        }
        let hangs = |id: Option<NodeId>| id.is_some_and(|id| missing[id.idx()]);
        let kept = self.nodes().filter(|node| !missing[node.id().idx()]);
        for node in kept {
            if hangs(node.parent()) || hangs(node.origin()) {
                return None;
            }
        }
        Some(missing)
    }

    /// Whether this graph, a child's, added nothing to the one it was seeded
    /// from beyond the nodes it dropped: no arc of its own, and no node it
    /// keeps though it is culled.
    pub(crate) fn only_inherits(&self) -> bool {
        self.nodes().all(|node| {
            !node.is_culled() && (node.arc() == ArcType::Root || self.depth_below_introduction(node.id()) != 0)
        })
    }

    /// Number of nodes in the arena.
    pub(crate) fn len(&self) -> usize {
        self.sites.len()
    }

    /// Whether the arena holds no node.
    pub(crate) fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    /// The synthetic tree root, or [`NodeId::INVALID`] before
    /// [`init_root`](Self::init_root).
    pub(crate) fn root(&self) -> NodeId {
        self.shared.root
    }

    /// The arena's handles, strongest first, as the last
    /// [`finalize_strength_order`](Self::finalize_strength_order) left them.
    pub(crate) fn strength_order(&self) -> &[NodeId] {
        &self.shared.strength_order
    }

    /// Each node's place in the strength order, by arena index; `usize::MAX`
    /// for a node the order omits.
    pub(crate) fn strength_ranks(&self) -> Vec<usize> {
        let mut ranks = vec![usize::MAX; self.len()];
        for (rank, id) in self.strength_order().iter().enumerate() {
            ranks[id.idx()] = rank;
        }
        ranks
    }

    /// The map that carries a change at or beneath `id`'s site to the composed
    /// prim: the node's `map_to_root`, or a map of that site alone where a
    /// relocation comes between the two.
    ///
    /// A relocate holds the identity map, and so does a variant beneath one, so
    /// `map_to_root` alone can leave a change at the relocation's source. Here
    /// each relocate on the way up moves what is still at its source to its
    /// target, and leaves what an arc beneath it has moved already. C++
    /// `_ProcessDependentNode` steps out of a relocate node only, and so names
    /// no prim, or its path before the relocation, for a relocated variant.
    ///
    /// A prim can also read a relocation's source by an arc of its own. The
    /// arcs beneath map to the relocation's target, which that prim does not
    /// read, so they are taken as authored. C++ names the target alone.
    ///
    /// A specialize copied under the root composes there, past the relocations
    /// of the arcs its origin lies beneath. Its site maps as the site of the
    /// topmost of those arcs. Where that arc lies in a variant, a relocation at
    /// the root does not hide the path, though it hides the copy.
    ///
    /// The site is blocked when an arc on the way hides it behind a relocation
    /// to the path it lands on. An arc in a variant hides nothing: C++
    /// `_EvalNodeRelocations` keeps the variants of a relocation's target,
    /// though a path a value there holds can still fail to translate.
    ///
    /// The relocations of a node that [`is_silent`](Self::is_silent) do not move
    /// what the arcs beneath it bring, so those arcs are taken as authored.
    pub(crate) fn dependency_map(&self, id: NodeId) -> DependencyMap<'_> {
        let own = self.node(id).map_to_root();
        if !self.shared.has_relocates {
            return DependencyMap::of(own);
        }
        let shares = self.instanceable && self.nodes().any(Node::is_shared_content);
        let above = |id: NodeId| self.node(id).parent();
        let is_arc = |id: &NodeId| self.arc_of(*id) != ArcType::Root;
        let is_unmoved = |id| self.arc_parent(id).is_some_and(|parent| self.is_silent(parent, shares));
        let is_plain = |id| {
            !matches!(self.arc_of(id), ArcType::Relocate | ArcType::Variant)
                && !self.is_propagated_specializes(id)
                && !is_unmoved(id)
        };
        let site = self.node(id).path().strip_variant_selections();
        if iter::successors(Some(id), |&id| above(id))
            .take_while(is_arc)
            .all(is_plain)
            && own.map_source_to_target(&site).as_ref() == Some(self.node(self.local_root()).path())
        {
            return DependencyMap::of(own);
        }
        let mut map = MapFunction::from_pair(site.clone(), site);
        let mut check_owner = true;
        let mut next = Some(id);
        while let Some(mut at) = next.filter(is_arc) {
            if self.is_propagated_specializes(at) {
                let top = self.topmost_arc(at);
                let site = |id: NodeId| self.node(id).path().strip_variant_selections();
                map = MapFunction::from_pair(site(at), site(top)).compose_exact(&map, false);
                at = top;
            }
            next = above(at);
            if self.arc_of(at) == ArcType::Relocate {
                let (source, target) = self.authored_arc(at);
                map = map.rebase_target(&source, &target);
                continue;
            }
            let hides = next.is_none_or(|parent| self.arc_of(parent) != ArcType::Variant);
            check_owner &= hides;
            let to_parent = self.node(at).map_to_parent();
            if to_parent.is_identity() {
                continue;
            }
            map = if is_unmoved(at) || self.leads_to_source(at) {
                let (source, target) = self.authored_arc(at);
                MapFunction::from_pair(source, target).compose_exact(&map, hides)
            } else {
                to_parent.compose_exact(&map, hides)
            };
        }
        DependencyMap {
            map: Cow::Owned(map),
            check_owner,
        }
    }

    /// The nearest node above `id` that is no relocate and no variant: the one
    /// whose relocations apply to what `id`'s arc brings.
    fn arc_parent(&self, id: NodeId) -> Option<NodeId> {
        iter::successors(self.node(id).parent(), |&id| self.node(id).parent())
            .find(|&id| !matches!(self.arc_of(id), ArcType::Relocate | ArcType::Variant))
    }

    /// Whether the relocations of the node `id` move and hide nothing, because
    /// it can contribute no specs: it is inert, or the prim `shares` content as
    /// an instance and `id` is among its
    /// [`unshared_nodes`](Self::unshared_nodes), which go inert for the
    /// children.
    fn is_silent(&self, id: NodeId, shares: bool) -> bool {
        let mut up = iter::successors(Some(id), |&id| self.node(id).parent());
        self.node(id).is_inert() || (shares && !up.any(|id| self.node(id).is_shared_content()))
    }

    /// The topmost arc over the origin of `copy`, a specialize copied under the
    /// root: the origin itself where no arc lies above it. Relocates and
    /// variants, which bring no site of their own, do not count.
    fn topmost_arc(&self, copy: NodeId) -> NodeId {
        let above = |&id: &NodeId| self.node(id).parent().map(|parent| self.unpropagated(parent));
        iter::successors(Some(self.unpropagated(copy)), above)
            .filter(|&id| !matches!(self.arc_of(id), ArcType::Root | ArcType::Relocate | ArcType::Variant))
            .last()
            .expect("a copied specialize has an origin")
    }

    /// Whether the next arc above the node `id`, past the relocates and
    /// variants, reads another path than the node's own map takes the site to.
    /// That map has relocations folded in.
    fn leads_to_source(&self, id: NodeId) -> bool {
        let site = |id: NodeId| self.node(id).path().strip_variant_selections();
        self.arc_parent(id)
            .is_some_and(|read| self.node(id).map_to_parent().map_source_to_target(&site(id)) != Some(site(read)))
    }

    /// The source and target of `id`'s arc as authored, with no relocation
    /// folded in.
    fn authored_arc(&self, id: NodeId) -> (Path, Path) {
        (
            self.path_at_introduction(id).strip_variant_selections(),
            self.intro_path(id).strip_variant_selections(),
        )
    }

    /// The node behind `id`.
    pub(crate) fn node(&self, id: NodeId) -> Node<'_> {
        debug_assert!(id.idx() < self.len(), "node handle out of range");
        Node { graph: self, id }
    }

    /// Every node, in arena (insertion) order.
    pub(crate) fn nodes(&self) -> impl DoubleEndedIterator<Item = Node<'_>> + ExactSizeIterator + Clone {
        (0..self.len() as u32).map(|i| Node {
            graph: self,
            id: NodeId(i),
        })
    }

    /// The children of `id`, first to last.
    pub(crate) fn children(&self, id: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        let nodes = &self.shared.nodes;
        iter::successors(nodes[id.idx()].first_child.valid(), move |child| {
            nodes[child.idx()].next_sibling.valid()
        })
    }

    /// The shared half for writing, taking a private copy first when another
    /// graph still holds it.
    fn data_mut(&mut self) -> &mut GraphData {
        Arc::make_mut(&mut self.shared)
    }

    /// The shared half for inserting `additional` nodes. When another graph
    /// still holds it, the private copy is made with room for them (a quarter
    /// of the arena when `additional` is 0, as C++
    /// `_DetachSharedNodePoolForNewNodes`), so the insert does not grow it
    /// again. The copy leaves the strength order behind: an insert makes it
    /// stale, and [`finalize_strength_order`](Self::finalize_strength_order)
    /// rebuilds it.
    fn data_for_insert(&mut self, additional: usize) -> &mut GraphData {
        if Arc::strong_count(&self.shared) > 1 {
            let shared = &*self.shared;
            let len = shared.nodes.len();
            let room = if additional == 0 { (len / 4).max(1) } else { additional };
            let mut nodes = Vec::with_capacity(len + room);
            nodes.extend(shared.nodes.iter().cloned());
            self.shared = Arc::new(GraphData {
                nodes,
                strength_order: Vec::new(),
                root: shared.root,
                has_relocates: shared.has_relocates,
            });
        }
        self.finalized = false;
        Arc::get_mut(&mut self.shared).expect("no other graph holds the shared half")
    }

    /// Makes room for `additional` more nodes, copying the shared half once if
    /// another graph holds it. A graft calls this with its node count. It
    /// counts as the insert it prepares: the strength order is left to be
    /// rebuilt.
    pub(crate) fn reserve(&mut self, additional: usize) {
        self.data_for_insert(additional).nodes.reserve(additional);
        self.sites.reserve(additional);
    }

    /// Whether this graph, or one it was made from, holds a relocation.
    pub(crate) fn has_relocates(&self) -> bool {
        self.shared.has_relocates
    }

    /// Records that the prim composes `instanceable` to `true`.
    pub(crate) fn mark_instanceable(&mut self) {
        self.instanceable = true;
    }

    /// Records that an arc map of this graph holds a relocation.
    pub(crate) fn mark_relocated(&mut self) {
        if !self.shared.has_relocates {
            self.data_mut().has_relocates = true;
        }
    }

    /// Sets per-prim `flags` on the node behind `id`. The flags that describe
    /// the arc are given at insertion ([`NodeDesc::flags`]).
    pub(crate) fn mark(&mut self, id: NodeId, flags: NodeFlags) {
        debug_assert!(PER_PRIM.contains(flags), "an arc flag is set as its node is inserted");
        self.sites[id.idx()].flags |= flags;
    }

    /// Records whether a layer of the node's stack authors a spec at its path,
    /// without recording which, so a reader probes the stack from its
    /// strongest layer.
    pub(crate) fn set_has_specs(&mut self, id: NodeId, has_specs: bool) {
        self.set_first_spec(id, has_specs.then_some(0));
    }

    /// Records the position in the node's stack of the strongest layer that
    /// authors a spec at its path, `None` when no layer does.
    pub(crate) fn set_first_spec(&mut self, id: NodeId, first: Option<u16>) {
        let site = &mut self.sites[id.idx()];
        site.has_specs = first.is_some();
        site.spec_from = first.unwrap_or(0);
    }

    /// Restricts the node `id` at its own namespace depth, and returns whether
    /// it did. A node that is inert, or restricted above, stays as it is (C++
    /// `PcpNodeRef::_RecordRestrictionDepth`).
    pub(crate) fn restrict(&mut self, id: NodeId) -> bool {
        let node = self.node(id);
        if node.is_inert() || node.restriction_depth() != 0 {
            return false;
        }
        let depth = node.path().element_count() as u16;
        self.set_restriction_depth(id, depth);
        true
    }

    /// Makes the node `id` inert, restricted at its own namespace depth unless
    /// it already is. A node inert already stays as it is (C++
    /// `PcpNodeRef::SetInert`).
    pub(crate) fn set_inert(&mut self, id: NodeId) {
        self.restrict(id);
        self.mark(id, NodeFlags::INERT);
    }

    /// Records the depth the node's spec contribution is restricted at.
    pub(crate) fn set_restriction_depth(&mut self, id: NodeId, depth: u16) {
        self.sites[id.idx()].restriction_depth = depth;
    }

    /// Whether this graph and `other` hold one [`GraphData`].
    pub(crate) fn shares_data_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.shared, &other.shared)
    }

    /// How many distinct [`GraphData`] `graphs` hold between them.
    pub(crate) fn distinct_data<'a>(graphs: impl Iterator<Item = &'a Self>) -> usize {
        graphs
            .map(|graph| Arc::as_ptr(&graph.shared))
            .collect::<HashSet<_>>()
            .len()
    }

    /// The seed for the index of the child prim at `child_path`: this graph
    /// with every site deepened by the child's name
    /// ([`append_child_name_to_all_sites`](Self::append_child_name_to_all_sites)),
    /// holding the same shared half. No node of the seed is
    /// [`TRANSITIVE_DIRECT`](NodeFlags::TRANSITIVE_DIRECT): the child reads
    /// each through its parent (C++ `_ConvertNodeForChild`).
    pub(crate) fn seed_child(&self, child_path: &Path) -> Self {
        let deepen_to = child_path.parent().zip(child_path.name());
        let sites = self
            .sites
            .iter()
            .map(|site| NodeSite {
                path: match &deepen_to {
                    Some((parent_path, child_name)) => deepen(&site.path, parent_path, child_path, child_name),
                    None => site.path.clone(),
                },
                flags: site.flags - NodeFlags::TRANSITIVE_DIRECT,
                ..*site
            })
            .collect();
        Self {
            shared: Arc::clone(&self.shared),
            sites,
            non_site_deps: self.non_site_deps.clone(),
            finalized: self.finalized,
            instanceable: false,
        }
    }

    /// The recorded [`NonSiteDeps`], or `None` when this index has none.
    pub(crate) fn non_site_deps(&self) -> Option<&NonSiteDeps> {
        self.non_site_deps.as_deref()
    }

    /// The recorded [`NonSiteDeps`] as the shared handle, so a graph with none
    /// of its own can adopt another's without copying.
    pub(crate) fn non_site_deps_shared(&self) -> Option<&Arc<NonSiteDeps>> {
        self.non_site_deps.as_ref()
    }

    /// Takes `deps` as this graph's own, sharing the allocation. Only valid
    /// when it has none — [`non_site_deps_mut`](Self::non_site_deps_mut) is the
    /// copy-on-write path for merging into an existing value.
    pub(crate) fn adopt_non_site_deps(&mut self, deps: Arc<NonSiteDeps>) {
        debug_assert!(self.non_site_deps.is_none(), "adopting over recorded deps");
        self.non_site_deps = Some(deps);
    }

    /// The recorded [`NonSiteDeps`] for writing, materializing them on first
    /// use and taking a private copy if they are still shared with the ancestor
    /// this graph was seeded from.
    pub(crate) fn non_site_deps_mut(&mut self) -> &mut NonSiteDeps {
        Arc::make_mut(self.non_site_deps.get_or_insert_default())
    }

    /// Sorts and deduplicates the recorded [`NonSiteDeps`]. Called once per
    /// built graph.
    ///
    /// Deduplicates only what this build owns. A value still shared with the
    /// ancestor graph this one was seeded from was already finalized there, and
    /// taking a copy of it just to re-sort would defeat the sharing — the cost
    /// would land on every descendant of a prim with a non-site dependency.
    pub(crate) fn finalize_non_site_deps(&mut self) {
        if let Some(owned) = self.non_site_deps.as_mut().and_then(Arc::get_mut) {
            owned.dedup();
        }
    }

    /// Returns the prim's local root node — the `Root`-arc child of the
    /// synthetic inert root, carrying the prim's own (sublayer) opinions. An
    /// implied class anchors here so it ranks among the prim's direct arcs (C++
    /// `_AddClassBasedArc` adds it under the node owning the prim), regardless
    /// of how deep the arc that implied it sits or whether an ancestral arc was
    /// grafted as a separate root-level sibling. [`NodeId::INVALID`] when the
    /// prim has no local opinion (composed purely through arcs).
    pub(crate) fn local_root(&self) -> NodeId {
        let root = self.shared.root;
        if !root.is_valid() {
            return NodeId::INVALID;
        }
        self.children(root)
            .find(|&c| self.shared.nodes[c.idx()].arc == ArcType::Root)
            .unwrap_or_default()
    }

    /// Creates the synthetic, inert tree root (C++ unified graph root) and
    /// records it as the [`root`](Self::root). Must be the first node, so it
    /// takes [`NodeId`] 0.
    ///
    /// Its identity `map_to_parent`/`map_to_root` make re-parenting an
    /// otherwise-parentless node under it offset-neutral
    /// (`identity ∘ child.map_to_parent == child.map_to_parent`), so a former
    /// forest root keeps the `map_to_root` it had with no parent. The node is
    /// flagged [`INERT`](NodeFlags::INERT) and skipped by value resolution.
    pub(crate) fn init_root(&mut self, layer_stack: LayerStackId, representative: LayerId, path: Path) -> NodeId {
        debug_assert!(self.is_empty(), "synthetic root must be the first node");
        let mut desc = NodeDesc::new(
            layer_stack,
            representative,
            path,
            ArcType::Root,
            MapFunction::identity(),
        );
        desc.flags = NodeFlags::INERT;
        let id = self.add_child(NodeId::INVALID, desc);
        self.data_mut().root = id;
        id
    }

    /// Appends the node `desc` describes, linking it under `parent`.
    ///
    /// `parent` identifies the structural parent in the composition graph. An
    /// [`INVALID`](NodeId::INVALID) `parent` attaches the node under the
    /// synthetic [`root`](Self::root) when one exists, keeping the graph a
    /// single tree; `map_to_root` then composes through that identity-mapped
    /// root, leaving it equal to `map_to_parent`. The new node is appended to
    /// the arena and linked among its parent's children in strength order; the
    /// strength projection is built once at the end of the build by
    /// [`finalize_strength_order`](Self::finalize_strength_order). The returned
    /// handle stays valid for the life of the index.
    pub(crate) fn add_child(&mut self, parent: NodeId, desc: NodeDesc) -> NodeId {
        let id = self.add_unlinked(parent, desc);
        if let Some(parent) = self.node(id).parent() {
            self.link_child(parent, id);
        }
        id
    }

    /// Appends the node `desc` describes under `parent` as
    /// [`add_child`](Self::add_child) does, and leaves it out of its parent's
    /// child list. The caller links it, by [`link_child`](Self::link_child) or
    /// [`link_grafted`](Self::link_grafted).
    pub(crate) fn add_unlinked(&mut self, parent: NodeId, desc: NodeDesc) -> NodeId {
        // A caller-supplied `INVALID` parent means "a root site": the arc is
        // introduced at this prim. Such nodes re-parent under the synthetic
        // root for structure, but their namespace depth still derives from
        // their own path (the conceptual parent site), not the synthetic root.
        let root_site = !parent.is_valid();
        let struct_parent = if root_site { self.shared.root } else { parent };

        let map_to_root = if struct_parent.is_valid() {
            self.shared.nodes[struct_parent.idx()]
                .map_to_root
                .compose(&desc.map_to_parent)
        } else {
            desc.map_to_parent.clone()
        };
        // Namespace depth is the prim-element count of the parent site path at
        // arc introduction (C++ `PcpNode_GetNonVariantPathElementCount`); a
        // root site uses its own path.
        let parent_depth = struct_parent
            .valid()
            .map(|parent| self.sites[parent.idx()].path.prim_element_count() as u16);
        let namespace_depth = desc.namespace_depth.unwrap_or_else(|| match parent_depth {
            Some(depth) if !root_site => depth,
            _ => desc.path.prim_element_count() as u16,
        });
        let id = NodeId(self.len() as u32);
        let data = self.data_for_insert(0);
        data.has_relocates |= desc.arc == ArcType::Relocate;
        data.nodes.push(NodeData {
            layer_stack: desc.layer_stack,
            representative: desc.representative,
            arc: desc.arc,
            map_to_parent: desc.map_to_parent,
            map_to_root,
            parent: struct_parent,
            // A directly-authored arc's origin is its parent (C++
            // `GetOriginNode`), which makes `origin` total.
            origin: desc.origin.unwrap_or(struct_parent),
            first_child: NodeId::INVALID,
            last_child: NodeId::INVALID,
            next_sibling: NodeId::INVALID,
            namespace_depth,
            sibling_num_at_origin: desc.sibling_num_at_origin,
            flags: desc.flags - PER_PRIM,
        });
        self.sites.push(NodeSite {
            path: desc.path,
            restriction_depth: desc.restriction_depth,
            has_specs: desc.has_specs,
            spec_from: desc.spec_from,
            flags: desc.flags & PER_PRIM,
        });
        id
    }

    /// Links `child` among the children of `parent` in strength order (C++
    /// `PcpPrimIndex_Graph::_InsertChildInStrengthOrder`). The place it takes
    /// is final: a walk made while the index is built and the finished strength
    /// order both read it.
    pub(crate) fn link_child(&mut self, parent: NodeId, child: NodeId) {
        let stronger = |other: NodeId| self.compare_sibling_node_strength(child, other) == Ordering::Less;
        let (first, last) = {
            let parent = &self.shared.nodes[parent.idx()];
            (parent.first_child, parent.last_child)
        };
        // Specializes do not compare transitively, so the order of these tests
        // decides the place: the first sibling, the last, then those between.
        let (prev, next) = if !first.is_valid() || stronger(first) {
            (NodeId::INVALID, first)
        } else if !stronger(last) {
            (last, NodeId::INVALID)
        } else {
            let mut prev = first;
            loop {
                let next = self.shared.nodes[prev.idx()].next_sibling;
                if next == last || stronger(next) {
                    break (prev, next);
                }
                prev = next;
            }
        };
        let nodes = &mut self.data_mut().nodes;
        nodes[child.idx()].next_sibling = next;
        if prev.is_valid() {
            nodes[prev.idx()].next_sibling = child;
        } else {
            nodes[parent.idx()].first_child = child;
        }
        if !next.is_valid() {
            nodes[parent.idx()].last_child = child;
        }
    }

    /// Links the nodes a graft copied from `source` in the order their
    /// siblings hold there, as C++ `_CreateNodesForSubgraph` copies a
    /// subgraph's links. `copies` gives the copy of each node of `source`. The
    /// children of a node with no copy are left to the caller.
    pub(crate) fn link_grafted(&mut self, source: &PrimIndexGraph, copies: &[Option<NodeId>]) {
        if source.shared.has_relocates {
            self.mark_relocated();
        }
        let nodes = &mut self.data_mut().nodes;
        for node in source.nodes() {
            let Some(parent) = copies[node.id().idx()] else {
                continue;
            };
            link_all(nodes, parent, node.children().filter_map(|child| copies[child.idx()]));
        }
    }

    /// Finds a non-inert, non-culled node already on this graph whose site
    /// matches `(layer_stack, path)` (C++
    /// `PcpPrimIndex_Graph::GetNodeUsingSite`).
    ///
    /// Matches on the node's layer-stack handle directly (C++'s `layerStack ==
    /// site.layerStack` test). The task-queue indexer uses this for opt-in
    /// duplicate-node skipping by the class-based arcs (inherits/specializes);
    /// reference/payload arcs keep diamonds.
    pub(crate) fn node_using_site(&self, layer_stack: LayerStackId, path: &Path) -> Option<NodeId> {
        self.sites
            .iter()
            .zip(&self.shared.nodes)
            .position(|(site, node)| {
                !site.flags.intersects(NodeFlags::INERT | NodeFlags::CULLED)
                    && node.layer_stack == layer_stack
                    && &site.path == path
            })
            .map(|i| NodeId(i as u32))
    }

    /// Deepens every node's site path by one namespace element, from the parent
    /// prim to a child (C++ `PcpPrimIndex_Graph::AppendChildNameToAllSites`).
    ///
    /// A node sitting exactly at the parent path moves to `child_path`; every
    /// other node has the child name appended to its own (already deeper or
    /// arc-mapped) path. The namespace mappings are untouched — deepening does
    /// not change how paths translate across arcs, only the depth. Used to
    /// adapt a parent graph into the seed for its child's index. It writes
    /// only the per-prim half, so the two graphs go on sharing the rest, and
    /// clears [`TRANSITIVE_DIRECT`](NodeFlags::TRANSITIVE_DIRECT) as
    /// [`seed_child`](Self::seed_child) does.
    ///
    /// The strength order stays current (C++ notes the same of
    /// `AppendChildNameToAllSites`).
    pub(crate) fn append_child_name_to_all_sites(&mut self, child_path: &Path) {
        let deepen_to = child_path.parent().zip(child_path.name());
        for site in &mut self.sites {
            site.flags -= NodeFlags::TRANSITIVE_DIRECT;
            if let Some((parent_path, child_name)) = &deepen_to {
                site.path = deepen(&site.path, parent_path, child_path, child_name);
            }
        }
    }

    /// Whether `x` is a namespace ancestor of `y` in the composition tree,
    /// walking `y` up its parent chain and stopping before the local root (C++
    /// `Task::PriorityOrder`'s `isAncestorAndDescendant`). The local root and
    /// the synthetic tree root are never reported as ancestors.
    pub(crate) fn is_ancestor_of(&self, x: NodeId, y: NodeId) -> bool {
        let root = self.local_root();
        let mut cur = y;
        while cur.is_valid() && cur != root && cur != self.shared.root {
            if cur == x {
                return true;
            }
            cur = self.shared.nodes[cur.idx()].parent;
        }
        false
    }

    /// The two siblings `a` and `b` descend from, or are, where their paths to
    /// the root part. Where one node is an ancestor of the other, how the two
    /// rank instead: the ancestor is stronger.
    fn diverging(&self, a: NodeId, b: NodeId) -> Result<(NodeId, NodeId), Ordering> {
        let depth = |id| iter::successors(Some(id), |&id| self.parent_of(id).valid()).count();
        let (a_depth, b_depth) = (depth(a), depth(b));
        let above = |mut id, levels| {
            for _ in 0..levels {
                id = self.parent_of(id);
            }
            id
        };
        let mut a = above(a, a_depth.saturating_sub(b_depth));
        let mut b = above(b, b_depth.saturating_sub(a_depth));
        if a == b {
            return Err(a_depth.cmp(&b_depth));
        }
        while self.parent_of(a) != self.parent_of(b) {
            (a, b) = (self.parent_of(a), self.parent_of(b));
        }
        Ok((a, b))
    }

    /// Whether `id` has its place among its siblings: each has a next one but
    /// the last. A root needs none.
    fn is_linked(&self, id: NodeId) -> bool {
        let node = &self.shared.nodes[id.idx()];
        let parent = node.parent.valid();
        node.next_sibling.is_valid() || parent.is_none_or(|parent| self.shared.nodes[parent.idx()].last_child == id)
    }

    /// Which of two nodes a pre-order walk of the linked tree meets first (C++
    /// `_OriginIsStronger`): [`Ordering::Less`] for `a`. The walk meets no
    /// node that is still being linked, so the other one comes first. It reads
    /// the places the siblings were given, which
    /// [`compare_node_strength`](Self::compare_node_strength) may rank the
    /// other way once the graph has deepened.
    fn linked_order(&self, a: NodeId, b: NodeId) -> Ordering {
        let (a_linked, b_linked) = (self.is_linked(a), self.is_linked(b));
        if !a_linked || !b_linked {
            return b_linked.cmp(&a_linked);
        }
        let (a, b) = match self.diverging(a, b) {
            Ok(siblings) => siblings,
            Err(order) => return order,
        };
        let Some(parent) = self.parent_of(a).valid() else {
            return Ordering::Equal;
        };
        // Where the arcs do not tell the order the two were linked in, the
        // links do.
        let order = self.arc_order(a, b);
        if order.is_ne() {
            return order;
        }
        match self.children(parent).find(|&child| child == a || child == b) {
            Some(child) if child == a => Ordering::Less,
            Some(_) => Ordering::Greater,
            None => Ordering::Equal,
        }
    }

    /// The order two siblings have by their arcs alone: by arc type (lower
    /// discriminant stronger), then by namespace depth (deeper stronger), then,
    /// where one node introduced both, by arc number (C++
    /// `GetSiblingNumAtOrigin`, lower stronger). Two specializes tie, since the
    /// copy-to-root structure ranks them.
    fn arc_order(&self, a: NodeId, b: NodeId) -> Ordering {
        let (na, nb) = (&self.shared.nodes[a.idx()], &self.shared.nodes[b.idx()]);
        let mut order = na.arc.cmp(&nb.arc);
        if na.arc != ArcType::Specialize {
            order = order.then(nb.namespace_depth.cmp(&na.namespace_depth));
            if na.origin == nb.origin {
                order = order.then(na.sibling_num_at_origin.cmp(&nb.sibling_num_at_origin));
            }
        }
        order
    }

    /// Compares two sibling nodes (nodes sharing a parent) by strength,
    /// porting C++ `PcpCompareSiblingNodeStrength`. Returns [`Ordering::Less`]
    /// when `a` is the stronger sibling.
    ///
    /// Keys, in priority order (spec 10.3): arc type (lower discriminant
    /// stronger); namespace depth (deeper stronger); origin strength (the
    /// stronger origin wins); finally the sibling arc number at the origin (C++
    /// `GetSiblingNumAtOrigin`, lower stronger). Two specializes use the
    /// specializes comparator
    /// ([`compare_specialize_siblings`](Self::compare_specialize_siblings)),
    /// which reads the copy-to-root structure
    /// [`propagate_node_to_root`](crate::pcp::prim_indexer) produces.
    pub(crate) fn compare_sibling_node_strength(&self, a: NodeId, b: NodeId) -> Ordering {
        // 1. Arc type, namespace depth, and the arc number of two arcs one node
        // introduced.
        let order = self.arc_order(a, b);
        if order.is_ne() {
            return order;
        }

        let na = &self.shared.nodes[a.idx()];
        let nb = &self.shared.nodes[b.idx()];

        // Two specializes are copied under the local root (C++
        // `_PropagateNodeToRoot`), so they sort by the specializes branch of
        // C++ `PcpCompareSiblingNodeStrength`, which reads that copy-to-root
        // structure.
        if na.arc == ArcType::Specialize {
            return self.compare_specialize_siblings(a, b);
        }

        // 2. Origin strength, only when the two origins differ. `origin` is
        // total (C++ `GetOriginNode`): the node an implied arc was propagated
        // from, or the parent for a directly-authored arc, so two direct
        // siblings share an origin and fall through to the tiebreak below. The
        // synthetic root is the sole node without an origin; it stands in for
        // itself.
        let oa = na.origin.valid().unwrap_or(a);
        let ob = nb.origin.valid().unwrap_or(b);
        if oa != ob && (oa != a || ob != b) {
            let ord = self.linked_order(oa, ob);
            if ord != Ordering::Equal {
                return ord;
            }
        }

        // 3. Origin sibling arc number, then arena index (C++
        // `GetSiblingNumAtOrigin`, with the arena index as the deterministic
        // tiebreak where C++ returns equal).
        self.sibling_then_index(a, b)
    }

    /// Compares two specializes siblings under the copy-to-root model, porting
    /// the specializes branch of C++ `PcpCompareSiblingNodeStrength`. Returns
    /// [`Ordering::Less`] when `a` is stronger.
    // TODO(perf): invoked for each sibling a new node passes in `link_child`,
    // and `origin_root_node` / `origins_are_nested` /
    // `namespace_depth_for_class_hierarchy` re-walk origin/parent chains while
    // `is_propagated_specializes` re-scans the root's children (`local_root`)
    // on each call. The per-node chain results could be precomputed into a side
    // table.
    fn compare_specialize_siblings(&self, a: NodeId, b: NodeId) -> Ordering {
        let (a_root, a_hops) = self.origin_root_node(a);
        let (b_root, b_hops) = self.origin_root_node(b);

        // Origin namespace depth (skipped when the origin roots are nested
        // arcs: a specializes source must stay weaker than its target
        // regardless of namespace depth, C++ `_OriginsAreNestedArcs`).
        if !self.origins_are_nested(a_root, b_root) {
            let da = self.shared.nodes[a.idx()].namespace_depth;
            let db = self.shared.nodes[b.idx()].namespace_depth;
            if da != db {
                return db.cmp(&da);
            }
        }

        let oa = self.origin_of(a);
        let ob = self.origin_of(b);
        let a_authored = oa == self.parent_of(a);
        let b_authored = ob == self.parent_of(b);

        if oa == ob {
            // Same origin: either both authored arcs (fall through to sibling
            // number) or both copied to the root — the implied node (site
            // differs from its origin's) is the more local, stronger opinion.
            if !a_authored && !b_authored {
                return self
                    .implied_beats_propagated(a, oa, b, ob)
                    .unwrap_or_else(|| a.0.cmp(&b.0));
            }
        } else if a_root != b_root {
            // Different authored specialize arcs: order by the strength of the
            // origin roots.
            return self.linked_order(a_root, b_root).then(a.0.cmp(&b.0));
        } else {
            // Same origin root, different origins: both children of the root.
            // First the namespace depth of the node that inherits/specializes
            // the class hierarchy the origin belongs to (accounts for
            // specializes implied to ancestral hierarchies).
            let a_depth = if a_authored {
                0
            } else {
                self.namespace_depth_for_class_hierarchy(oa)
            };
            let b_depth = if b_authored {
                0
            } else {
                self.namespace_depth_for_class_hierarchy(ob)
            };
            if a_depth != b_depth {
                return a_depth.cmp(&b_depth);
            }
            // Then the longer origin chain (implied further up, more local)
            // wins.
            if a_hops != b_hops {
                return b_hops.cmp(&a_hops);
            }
            // An implied opinion local to the root layer stack beats a
            // propagated one (C++ `TrickySpecializesAndInherits3`).
            if !a_authored
                && !b_authored
                && self.same_layer_stack_as_root(a)
                && self.same_layer_stack_as_root(b)
                && let Some(ord) = self.implied_beats_propagated(a, oa, b, ob)
            {
                return ord;
            }
            // Finally, order by the strength of the two origins themselves.
            return self.linked_order(oa, ob).then(a.0.cmp(&b.0));
        }

        self.sibling_then_index(a, b)
    }

    /// When exactly one of `a`/`b` is an implied copy — its site differs from
    /// its origin's — and the other a propagated original, the implied node is
    /// the more local, stronger opinion (the implied-vs-propagated tiebreak in
    /// C++ `PcpCompareSiblingNodeStrength`). `None` when both or neither are
    /// implied.
    fn implied_beats_propagated(&self, a: NodeId, oa: NodeId, b: NodeId, ob: NodeId) -> Option<Ordering> {
        match (!self.same_site(a, oa), !self.same_site(b, ob)) {
            (true, false) => Some(Ordering::Less),
            (false, true) => Some(Ordering::Greater),
            _ => None,
        }
    }

    /// Sibling arc number at the origin (C++ `GetSiblingNumAtOrigin`, lower
    /// stronger), with the arena index as the final deterministic tiebreak.
    fn sibling_then_index(&self, a: NodeId, b: NodeId) -> Ordering {
        self.shared.nodes[a.idx()]
            .sibling_num_at_origin
            .cmp(&self.shared.nodes[b.idx()].sibling_num_at_origin)
            .then(a.0.cmp(&b.0))
    }

    /// Arc type of a node.
    fn arc_of(&self, id: NodeId) -> ArcType {
        self.shared.nodes[id.idx()].arc
    }

    /// Structural parent, or [`NodeId::INVALID`] for a root node.
    fn parent_of(&self, id: NodeId) -> NodeId {
        self.shared.nodes[id.idx()].parent
    }

    /// Introducing node (C++ `GetOriginNode`), or [`NodeId::INVALID`].
    fn origin_of(&self, id: NodeId) -> NodeId {
        self.shared.nodes[id.idx()].origin
    }

    /// Number of namespace levels a node's site sits below the level at which
    /// its arc was introduced (C++ `PcpNode::GetDepthBelowIntroduction`): the
    /// prim-element count of the *parent* site's path minus this node's
    /// [`namespace_depth`](Node::namespace_depth). A direct arc node has depth
    /// 0; a node reached by extending that arc into a child has 1, and so on.
    ///
    /// The measurement is anchored on the parent because a node's namespace
    /// depth records the parent site's depth at arc introduction, and deepening
    /// a graph to a child appends the same name to every site
    /// ([`append_child_name_to_all_sites`](Self::append_child_name_to_all_sites)).
    /// The parent's path therefore grows by exactly the number of levels the
    /// graph has been deepened since the arc was introduced, whatever namespace
    /// depth the arc's own target happens to sit at. A reference or payload
    /// whose target is shallower or deeper than the prim that authored it —
    /// `@ref@</Deep/Target>` on a root prim, say — is the case that
    /// distinguishes this from measuring on the node's own path.
    ///
    /// A root node has no parent and so is never below its introduction.
    pub(crate) fn depth_below_introduction(&self, id: NodeId) -> u16 {
        let parent = self.parent_of(id);
        if !parent.is_valid() {
            return 0;
        }
        (self.sites[parent.idx()].path.prim_element_count() as u16)
            .saturating_sub(self.shared.nodes[id.idx()].namespace_depth)
    }

    /// The nodes the composed prim's own arcs introduced among `id` and the
    /// nodes above it, innermost first.
    pub(crate) fn own_arcs(&self, id: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        iter::successors(Some(id), |&id| self.node(id).parent())
            .filter(|&id| self.arc_of(id) != ArcType::Root && self.depth_below_introduction(id) == 0)
    }

    /// Whether a node's arc was introduced above the prim this graph composes
    /// (C++ `PcpNodeRef::IsDueToAncestor`), rather than authored on the prim
    /// itself: its [`depth_below_introduction`](Self::depth_below_introduction)
    /// is non-zero.
    pub(crate) fn is_due_to_ancestor(&self, id: NodeId) -> bool {
        self.depth_below_introduction(id) > 0
    }

    /// A node's path at the level where its arc was introduced (C++
    /// `PcpNode::GetPathAtIntroduction`): the node path with its
    /// [`depth_below_introduction`](Self::depth_below_introduction) trailing
    /// namespace levels stripped.
    pub(crate) fn path_at_introduction(&self, id: NodeId) -> Path {
        path_at_intro_depth(&self.sites[id.idx()].path, self.depth_below_introduction(id))
    }

    /// The path of the site that introduced a node's arc (C++
    /// `PcpNodeRef::GetIntroPath`): its parent's path at the level the arc was
    /// introduced, or the absolute root for a node with no parent.
    pub(crate) fn intro_path(&self, id: NodeId) -> Path {
        let parent = self.parent_of(id);
        if !parent.is_valid() {
            return Path::abs_root();
        }
        path_at_intro_depth(&self.sites[parent.idx()].path, self.depth_below_introduction(id))
    }

    /// Whether two nodes carry the same site: same layer stack and path
    /// (C++ `GetSite() ==`).
    pub(crate) fn same_site(&self, a: NodeId, b: NodeId) -> bool {
        a.is_valid()
            && b.is_valid()
            && self.shared.nodes[a.idx()].layer_stack == self.shared.nodes[b.idx()].layer_stack
            && self.sites[a.idx()].path == self.sites[b.idx()].path
    }

    /// Whether `a`'s layer stack is the local root's layer stack (C++
    /// `GetLayerStack() == GetRootNode().GetLayerStack()`).
    fn same_layer_stack_as_root(&self, a: NodeId) -> bool {
        let root = self.local_root();
        root.is_valid() && self.shared.nodes[a.idx()].layer_stack == self.shared.nodes[root.idx()].layer_stack
    }

    /// Whether a node is a specializes node copied under the local root for
    /// strength ordering (C++ `Pcp_IsPropagatedSpecializesNode`): a specialize
    /// arc whose parent is the local root and whose site equals its origin's.
    pub(crate) fn is_propagated_specializes(&self, id: NodeId) -> bool {
        self.arc_of(id) == ArcType::Specialize
            && self.parent_of(id) == self.local_root()
            && self.same_site(id, self.origin_of(id))
    }

    /// `id`, or for a specialize copied under the root, the node it copies.
    fn unpropagated(&self, mut id: NodeId) -> NodeId {
        while self.is_propagated_specializes(id) {
            id = self.origin_of(id);
        }
        id
    }

    /// Start of a node's origin chain and the number of hops to it (C++
    /// `PcpNodeRef::GetOriginRootNode`): follows `origin` while it differs from
    /// `parent` (an authored arc has `origin == parent`).
    fn origin_root_node(&self, id: NodeId) -> (NodeId, usize) {
        let mut cur = id;
        let mut hops = 0;
        loop {
            let origin = self.origin_of(cur);
            if !origin.is_valid() || origin == self.parent_of(cur) {
                break;
            }
            cur = origin;
            hops += 1;
        }
        (cur, hops)
    }

    /// Whether `a` is a descendant of `b` or vice versa in the mixed
    /// origin/parent chain (C++ `_OriginsAreNestedArcs`): a propagated
    /// specializes node walks up via its origin, every other node via its
    /// parent.
    fn origins_are_nested(&self, a: NodeId, b: NodeId) -> bool {
        self.is_nested_under(a, b) || self.is_nested_under(b, a)
    }

    fn is_nested_under(&self, x: NodeId, y: NodeId) -> bool {
        let mut n = x;
        while n.is_valid() {
            if n == y {
                return true;
            }
            n = if self.is_propagated_specializes(n) {
                self.origin_of(n)
            } else {
                self.parent_of(n)
            };
        }
        false
    }

    /// Namespace depth of the node that inherits or specializes the class
    /// hierarchy `n` belongs to (C++ `_GetNamespaceDepthForClassHierarchy`),
    /// skipping past relocate placeholders.
    fn namespace_depth_for_class_hierarchy(&self, n: NodeId) -> u16 {
        let (mut instance, _class) = self.starting_node_of_class_hierarchy(n);
        while instance.is_valid() && self.arc_of(instance) == ArcType::Relocate {
            instance = self.parent_of(instance);
        }
        if instance.is_valid() {
            self.shared.nodes[instance.idx()].namespace_depth
        } else {
            0
        }
    }

    /// Walks up the chain of class arcs at the same depth-below-introduction
    /// from `n`, returning `(instance node, topmost class node)` (C++
    /// `Pcp_FindStartingNodeOfClassHierarchy`), stepping across a propagated
    /// specializes node via its origin.
    pub(crate) fn starting_node_of_class_hierarchy(&self, n: NodeId) -> (NodeId, NodeId) {
        let mut instance = n;
        if self.is_propagated_specializes(instance) {
            instance = self.origin_of(instance);
        }
        let mut class_node = NodeId::INVALID;
        let depth = self.depth_below_introduction(instance);
        while instance.is_valid()
            && is_class_based_arc(self.arc_of(instance))
            && self.depth_below_introduction(instance) == depth
        {
            class_node = instance;
            let parent = self.parent_of(instance);
            if !parent.is_valid() {
                break;
            }
            instance = parent;
            if self.is_propagated_specializes(instance) {
                instance = self.origin_of(instance);
            }
        }
        (instance, class_node)
    }

    /// The specializes node copied under the local root for `node`, if any (C++
    /// `_GetPropagatedSpecializesNode`): a local-root child whose origin is
    /// `node` and which is itself a propagated specializes node. Returns `None`
    /// for a non-specializes node.
    pub(crate) fn get_propagated_specializes_node(&self, node: NodeId) -> Option<NodeId> {
        if self.arc_of(node) != ArcType::Specialize {
            return None;
        }
        let root = self.local_root();
        if !root.is_valid() {
            return None;
        }
        self.children(root)
            .find(|&rc| self.origin_of(rc) == node && self.is_propagated_specializes(rc))
    }

    /// Compares two arbitrary nodes in the same tree by strength, porting C++
    /// `PcpCompareNodeStrength`. Returns [`Ordering::Less`] when `a` is
    /// stronger.
    ///
    /// An ancestor is stronger than its descendants. Any other two nodes rank
    /// as the siblings they descend from do
    /// ([`compare_sibling_node_strength`](Self::compare_sibling_node_strength)).
    pub(crate) fn compare_node_strength(&self, a: NodeId, b: NodeId) -> Ordering {
        match self.diverging(a, b) {
            Ok((a, b)) => self.compare_sibling_node_strength(a, b),
            Err(order) => order,
        }
    }

    /// Rebuilds the strength-order projection as a pre-order DFS of the tree,
    /// whose siblings are linked in strength order. The result runs strongest
    /// to weakest; reversing it gives weak-to-strong.
    ///
    /// Specializes are copied under the local root (C++ `_PropagateNodeToRoot`
    /// / `_EvalImpliedSpecializes`) and specialize is the weakest arc, so the
    /// DFS already trails the globally-weak band (spec 10.4.1) at the end.
    ///
    /// Returns at once on a graph seeded from a finalized one that gained no
    /// node. The shared half is written only where the order moved.
    pub(crate) fn finalize_strength_order(&mut self) {
        if !self.shared.root.is_valid() || self.finalized {
            return;
        }
        let order = self.walk();
        if order != self.shared.strength_order {
            self.data_mut().strength_order = order;
        }
        self.finalized = true;
    }

    /// The sites whose spec can decide what this prim shares: those of the
    /// nodes that bring a prototype content to share, and of those that may
    /// with a spec at their site. The prim shares content where one of them
    /// holds a spec (the first half of C++ `Pcp_PrimIndexIsInstanceable`).
    /// While the graph keeps its nodes and their flags, that and
    /// [`unshared_nodes`](Self::unshared_nodes) change only when a site gains
    /// its first spec or loses its last.
    ///
    /// Reads [`TRANSITIVE_DIRECT`](NodeFlags::TRANSITIVE_DIRECT), so it holds
    /// for the graph of the prim itself, before a child is seeded from it.
    pub(crate) fn shared_reads(&self) -> impl Iterator<Item = SharedRead> {
        self.nodes()
            .filter(|node| node.may_share_content())
            .map(|node| SharedRead {
                site: (node.layer_stack_id(), node.path().clone()),
                present: node.has_specs(),
            })
    }

    /// The nodes that bring a prototype of this prim nothing to share: those
    /// outside the subtree of a node that does (C++
    /// `Pcp_TraverseInstanceableStrongToWeak`).
    pub(crate) fn unshared_nodes(&self) -> Vec<NodeId> {
        let mut local = Vec::new();
        let mut open: Vec<NodeId> = self.root().valid().into_iter().collect();
        while let Some(id) = open.pop() {
            if self.node(id).is_shared_content() {
                continue;
            }
            local.push(id);
            open.extend(self.children(id));
        }
        local
    }

    /// Marks culled every subtree that contributes no opinion to the prim (C++
    /// `_CullSubtreesWithNoOpinions`), children before their parents, so a
    /// node whose subtree is all culled culls in turn. See
    /// [`can_cull`](Self::can_cull) for the nodes that stay.
    ///
    /// Runs on a finalized graph, whose strength order it reads.
    pub(crate) fn cull_subtrees_without_opinions(&mut self) {
        let root = self.shared.root;
        let local = self.local_root();
        if !root.is_valid() || !local.is_valid() {
            return;
        }
        let root_stack = self.shared.nodes[local.idx()].layer_stack;
        debug_assert!(self.finalized, "culling reads the strength order");
        for at in (0..self.shared.strength_order.len()).rev() {
            let id = self.shared.strength_order[at];
            if id != root && self.can_cull(id, root_stack) {
                self.sites[id.idx()].flags |= NodeFlags::CULLED;
            }
        }
    }

    /// Whether `id` contributes nothing to the prim and can be culled (C++
    /// `_NodeCanBeCulled`): it does not [stay without
    /// specs](Self::stays_without_specs), its children are all culled, and it
    /// authors no spec it can contribute.
    fn can_cull(&self, id: NodeId, root_stack: LayerStackId) -> bool {
        let site = &self.sites[id.idx()];
        if site.flags.contains(NodeFlags::CULLED) {
            return true;
        }
        if self.stays_without_specs(id, root_stack) {
            return false;
        }
        if self
            .children(id)
            .any(|child| !self.sites[child.idx()].flags.contains(NodeFlags::CULLED))
        {
            return false;
        }
        !site.has_specs || site.flags.contains(NodeFlags::INERT)
    }

    /// Whether culling keeps `id` even where neither it nor a node beneath it
    /// holds a spec. That is a node that:
    ///
    /// - is a [`Root`](ArcType::Root) node;
    /// - introduces its arc at this prim, so the arc stays discoverable for
    ///   dependencies even with an empty target;
    /// - is a subroot inherit in the root layer stack, which the composed
    ///   scene still holds as a base;
    /// - has value clips, which can hold values for a prim it has no spec for.
    ///
    /// C++ also keeps a node with symmetry, which this port does not compose.
    // Hot in the per-node culling pass of every prim-index build.
    #[inline(always)]
    fn stays_without_specs(&self, id: NodeId, root_stack: LayerStackId) -> bool {
        self.depth_below_introduction(id) == 0 || self.stays_beneath(id, root_stack)
    }

    /// Whether [`stays_without_specs`](Self::stays_without_specs) holds for
    /// `id` in the prims beneath the one that introduces its arc.
    #[inline(always)]
    fn stays_beneath(&self, id: NodeId, root_stack: LayerStackId) -> bool {
        let data = &self.shared.nodes[id.idx()];
        if data.arc == ArcType::Root || self.sites[id.idx()].flags.contains(NodeFlags::HAS_VALUE_CLIPS) {
            return true;
        }
        if data.arc != ArcType::Inherit || data.layer_stack != root_stack {
            return false;
        }
        // The origin's introduction is what decides: an implied inherit
        // propagated from an ancestral one sits at a subroot path even when
        // the inherit it came from names a root prim.
        let (origin, _) = self.origin_root_node(id);
        !self.path_at_introduction(origin).is_root_prim()
    }

    /// Restricts each culled node `erased` does not name at its own namespace
    /// depth, unless it is restricted already (C++ `PcpNodeRef::SetCulled`).
    /// Its site and deeper ones then supply no ancestral opinion, and
    /// shallower ones still can.
    pub(crate) fn restrict_culled(&mut self, erased: &[bool]) {
        for (site, erased) in self.sites.iter_mut().zip(erased) {
            if !erased && site.restriction_depth == 0 && site.flags.contains(NodeFlags::CULLED) {
                site.restriction_depth = site.path.element_count() as u16;
            }
        }
    }

    /// Whether `id` is live and could be culled with its children as they are
    /// flagged now.
    pub(crate) fn is_cullable(&self, id: NodeId) -> bool {
        let local = self.local_root();
        local.is_valid() && !self.node(id).is_culled() && self.can_cull(id, self.node(local).layer_stack_id())
    }

    /// Whether a spec stands at the site of `id` or of any descendant, an inert
    /// one included. A reference or payload whose target has none names an
    /// unresolved prim path.
    pub(crate) fn subtree_has_specs(&self, id: NodeId) -> bool {
        let node = self.node(id);
        node.has_specs() || node.children().any(|child| self.subtree_has_specs(child))
    }

    /// Which nodes [`erase`](Self::erase) may drop, by [`NodeId`]: the culled
    /// ones, less any a live node's origin chain reaches, and the parents of
    /// those (C++ `_ComputeEraseCulledNodeIndexMapping`). Strength ordering
    /// follows origins, so a chain that leads from a live node must stay whole.
    ///
    /// Three kinds of culled node stay too, each with its ancestors:
    ///
    /// - one that authors specs: content a relocation masks is culled where it
    ///   is elided, and the namespace editor reads it to tell a masking
    ///   relocate target. The specs of an inert node count for nothing, and
    ///   keep only a relocation's source;
    /// - one that introduces its arc at this prim, so an arc a relocation
    ///   elides stays discoverable;
    /// - the parent of any node that stays.
    pub(crate) fn erasable(&self) -> Vec<bool> {
        let mut erasable: Vec<bool> = (0..self.len())
            .map(|i| {
                let site = &self.sites[i];
                let id = NodeId(i as u32);
                let node = self.node(id);
                let ignored = !site.has_specs || (node.is_inert() && node.arc() != ArcType::Relocate);
                node.is_culled() && ignored && self.depth_below_introduction(id) != 0
            })
            .collect();
        if !erasable.contains(&true) {
            return erasable;
        }
        // A climb stops at a kept ancestor, whose own climb covers the rest.
        for id in 0..self.len() {
            if !erasable[id] {
                let mut parent = self.parent_of(NodeId(id as u32));
                while parent.is_valid() && erasable[parent.idx()] {
                    erasable[parent.idx()] = false;
                    parent = self.parent_of(parent);
                }
            }
        }
        for id in 0..self.len() {
            if self.shared.nodes[id].origin.is_valid() {
                self.keep_origin_chain(NodeId(id as u32), &mut erasable);
            }
        }
        erasable
    }

    /// Clears `erasable` along the origin chain from `id` from the first live
    /// node on, together with the culled parents of each node it clears.
    fn keep_origin_chain(&self, id: NodeId, erasable: &mut [bool]) {
        let mut keep_rest = false;
        let mut at = id;
        loop {
            if !erasable[at.idx()] {
                keep_rest = true;
            } else if keep_rest {
                let mut parent = at;
                while parent.is_valid() && erasable[parent.idx()] {
                    erasable[parent.idx()] = false;
                    // A node kept for its child keeps its own origins too.
                    if parent != at {
                        self.keep_origin_chain(parent, erasable);
                    }
                    parent = self.parent_of(parent);
                }
            }
            let origin = self.origin_of(at);
            if !origin.is_valid() || origin == self.parent_of(at) {
                break;
            }
            at = origin;
        }
    }

    /// Drops the nodes `erase` marks, renumbering the rest in arena order and
    /// rewriting every link and the strength order to the new handles (C++
    /// `PcpPrimIndex_Graph::Finalize`'s culled-node erasure). The graph takes
    /// its own shared half.
    ///
    /// The kept nodes stay sorted: a parent's children keep their relative
    /// order, and the strength order is the old one with the dropped handles
    /// removed. A kept node's parent and origin are kept, which
    /// [`erasable`](Self::erasable) guarantees.
    ///
    /// Returns how many nodes that copied: the kept ones when another graph
    /// held the shared half, 0 otherwise.
    // TODO(perf): a shared half this graph alone holds is still rebuilt into a
    // fresh arena; it could be compacted in place.
    pub(crate) fn erase(&mut self, erase: &[bool]) -> usize {
        let mut remap = vec![NodeId::INVALID; self.len()];
        let mut next = 0u32;
        for (old, &drop) in erase.iter().enumerate() {
            if !drop {
                remap[old] = NodeId(next);
                next += 1;
            }
        }
        let map = |id: NodeId| if id.is_valid() { remap[id.idx()] } else { id };
        let shared = &*self.shared;
        let mut nodes: Vec<NodeData> = Vec::with_capacity(next as usize);
        for (old, data) in shared.nodes.iter().enumerate() {
            if erase[old] {
                continue;
            }
            debug_assert!(
                !data.parent.is_valid() || !erase[data.parent.idx()],
                "a kept node's parent is erased"
            );
            debug_assert!(
                !data.origin.is_valid() || !erase[data.origin.idx()],
                "a kept node's origin is erased"
            );
            let mut data = data.clone();
            data.parent = map(data.parent);
            data.origin = map(data.origin);
            data.first_child = NodeId::INVALID;
            data.last_child = NodeId::INVALID;
            data.next_sibling = NodeId::INVALID;
            nodes.push(data);
        }
        // Relink each kept parent's kept children in their old order.
        for (old, &drop) in erase.iter().enumerate() {
            if drop {
                continue;
            }
            let kept = self.children(NodeId(old as u32)).filter(|child| !erase[child.idx()]);
            link_all(&mut nodes, remap[old], kept.map(|child| remap[child.idx()]));
        }
        let strength_order = shared
            .strength_order
            .iter()
            .filter(|id| !erase[id.idx()])
            .map(|&id| remap[id.idx()])
            .collect();
        let root = map(shared.root);
        let has_relocates = shared.has_relocates;
        let copied = if Arc::strong_count(&self.shared) > 1 {
            nodes.len()
        } else {
            0
        };
        let mut kept = erase.iter();
        self.sites.retain(|_| !kept.next().copied().unwrap_or(false));
        self.shared = Arc::new(GraphData {
            nodes,
            strength_order,
            root,
            has_relocates,
        });
        copied
    }

    /// Gives back the room this graph's vectors hold beyond their nodes, for
    /// a graph that is done growing. Node data another graph also holds is
    /// left as it is.
    pub(crate) fn shrink_to_fit(&mut self) {
        self.sites.shrink_to_fit();
        if let Some(data) = Arc::get_mut(&mut self.shared) {
            data.nodes.shrink_to_fit();
        }
    }

    /// The pre-order walk of the tree from the root, each node's children in
    /// link order: the strength order.
    fn walk(&self) -> Vec<NodeId> {
        // Specializes were copied under the local root (C++
        // `_PropagateNodeToRoot`); specialize is the weakest arc, so those
        // copies and their subtrees sort last among the root's children and
        // the walk places the globally-weak band (spec 10.4.1) at the end.
        let mut order = Vec::with_capacity(self.len());
        let mut stack = vec![self.shared.root];
        while let Some(id) = stack.pop() {
            order.push(id);
            extend_reversed(&mut stack, self.children(id));
        }
        order
    }
}

/// The path `site` takes when its graph deepens from `parent_path` to
/// `child_path`, whose last element is `child_name`. A site at the parent path
/// moves to the child path; any other has the name appended, and keeps its path
/// where it cannot take one.
pub(crate) fn deepen(site: &Path, parent_path: &Path, child_path: &Path, child_name: &str) -> Path {
    if site == parent_path {
        return child_path.clone();
    }
    site.append_child(child_name).unwrap_or_else(|_| site.clone())
}

/// Links `children`, in order, as the whole child list of `parent`.
fn link_all(nodes: &mut [NodeData], parent: NodeId, children: impl Iterator<Item = NodeId>) {
    let mut prev = NodeId::INVALID;
    for child in children {
        if prev.is_valid() {
            nodes[prev.idx()].next_sibling = child;
        } else {
            nodes[parent.idx()].first_child = child;
        }
        nodes[parent.idx()].last_child = child;
        prev = child;
    }
}

/// Pushes `items` onto `stack` last to first, so the first pops first.
pub(crate) fn extend_reversed<T>(stack: &mut Vec<T>, items: impl Iterator<Item = T>) {
    let first = stack.len();
    stack.extend(items);
    stack[first..].reverse();
}

/// Strips `depth` namespace levels from `path` (C++ `_GetPathAtIntroDepth`).
/// A variant selection is not a namespace level, so the selections above each
/// stripped prim go with it, while those ancestral to the result stay.
fn path_at_intro_depth(path: &Path, depth: u16) -> Path {
    let mut path = path.clone();
    for _ in 0..depth {
        while path.is_variant_selection() {
            match path.parent() {
                Some(parent) => path = parent,
                None => return path,
            }
        }
        match path.parent() {
            Some(parent) => path = parent,
            None => break,
        }
    }
    path
}

#[cfg(test)]
mod tests {
    use super::*;

    impl PrimIndexGraph {
        /// Appends a parentless node and ranks it weakest in the strength
        /// order, or strongest when `strongest`, for a synthetic index that
        /// never runs
        /// [`finalize_strength_order`](Self::finalize_strength_order).
        pub(crate) fn push_detached(&mut self, desc: NodeDesc, strongest: bool) -> NodeId {
            debug_assert!(!self.root().is_valid(), "a detached node needs a graph with no root");
            let id = self.add_child(NodeId::INVALID, desc);
            let order = &mut self.data_mut().strength_order;
            let at = if strongest { 0 } else { order.len() };
            order.insert(at, id);
            id
        }
    }

    /// A spec-bearing node at `path` in the tests' one layer stack, mapped by
    /// the identity.
    fn desc(path: &str, arc: ArcType) -> NodeDesc {
        NodeDesc::new(
            LayerStackId::from_raw(1),
            LayerId::from_raw(0),
            Path::new(path).unwrap(),
            arc,
            MapFunction::identity(),
        )
    }

    /// A graph rooted at `local` carrying a single `arc` node onto `target`, as
    /// [`add_child`](PrimIndexGraph::add_child) would build it, then deepened
    /// by each name in `deepen`.
    fn arc_graph(local: &str, arc: ArcType, target: &str, deepen: &[&str]) -> (PrimIndexGraph, NodeId) {
        let stack = LayerStackId::from_raw(1);
        let layer = LayerId::from_raw(0);
        let mut g = PrimIndexGraph::default();
        g.init_root(stack, layer, Path::new(local).unwrap());
        let root = g.add_child(NodeId::INVALID, desc(local, ArcType::Root));
        let id = g.add_child(root, desc(target, arc));
        let mut prim = Path::new(local).unwrap();
        for name in deepen {
            prim = prim.append_path(*name).expect("child path");
            g.append_child_name_to_all_sites(&prim);
        }
        (g, id)
    }

    /// A finalized graph for `/Model` with one node of each arc kind the
    /// strength order treats differently: a reference, an inherit with the
    /// class implied across the reference, and a specialize under the root.
    fn model_graph() -> (PrimIndexGraph, NodeId) {
        let stack = LayerStackId::from_raw(1);
        let layer = LayerId::from_raw(0);
        let mut g = PrimIndexGraph::default();
        g.init_root(stack, layer, Path::new("/Model").unwrap());
        let local = g.add_child(NodeId::INVALID, desc("/Model", ArcType::Root));
        let reference = g.add_child(local, desc("/Ref", ArcType::Reference));
        let class = g.add_child(reference, desc("/Class", ArcType::Inherit));
        let mut implied = desc("/Class", ArcType::Inherit);
        implied.origin = Some(class);
        implied.flags = NodeFlags::IMPLIED_CLASS;
        g.add_child(local, implied);
        let mut special = desc("/Base", ArcType::Specialize);
        special.flags = NodeFlags::HAS_SPECIALIZES;
        g.add_child(local, special);
        g.finalize_strength_order();
        (g, local)
    }

    /// The children of every node and the strength order, for comparing two
    /// graphs' structure.
    fn structure(g: &PrimIndexGraph) -> (Vec<Vec<NodeId>>, Vec<NodeId>) {
        let children = g.nodes().map(|node| node.children().collect()).collect();
        (children, g.strength_order().to_vec())
    }

    /// Each node is linked among its siblings by strength as it is inserted.
    #[test]
    fn insert_links_by_strength() {
        let (mut g, local) = model_graph();
        let class = g.add_child(local, desc("/Local", ArcType::Inherit));
        let mut second = desc("/Second", ArcType::Reference);
        second.sibling_num_at_origin = 1;
        let second = g.add_child(local, second);
        let children: Vec<NodeId> = g.node(local).children().collect();
        assert_eq!(children.len(), 5);
        assert_eq!((children[0], children[3]), (class, second));
    }

    /// The arcs of two nodes tell their places in a walk as the links do.
    #[test]
    fn linked_order_matches_walk() {
        let (mut g, local) = model_graph();
        for at in 0..3 {
            let mut reference = desc(&format!("/Ref{at}"), ArcType::Reference);
            reference.sibling_num_at_origin = 3 - at;
            let reference = g.add_child(local, reference);
            for depth in [1, 2] {
                let mut class = desc("/Inner", ArcType::Inherit);
                class.namespace_depth = Some(depth);
                let class = g.add_child(reference, class);
                let mut implied = desc("/Inner", ArcType::Inherit);
                implied.origin = Some(class);
                g.add_child(local, implied);
            }
        }
        g.add_child(local, desc("/Special2", ArcType::Specialize));
        let walk = g.walk();
        for (i, &a) in walk.iter().enumerate() {
            for (j, &b) in walk.iter().enumerate() {
                assert_eq!(g.linked_order(a, b), i.cmp(&j), "{a:?} {b:?}");
            }
        }
    }

    /// Inserting a node leaves the strength order to be rebuilt.
    #[test]
    fn insert_clears_order() {
        let (mut g, local) = model_graph();
        assert!(g.finalized);
        g.add_child(local, desc("/Other", ArcType::Reference));
        assert!(!g.finalized);
    }

    /// A child's own path, spec flag, restriction depth and per-prim flags are
    /// written without copying the data it shares, and leave its parent and
    /// its sibling as they were.
    #[test]
    fn site_writes_keep_sharing() {
        let (parent, local) = model_graph();
        let sibling = parent.clone();
        let mut child = parent.seed_child(&Path::new("/Model/Rig").unwrap());
        child.set_has_specs(local, false);
        child.set_restriction_depth(local, 3);
        child.mark(local, NodeFlags::INERT | NodeFlags::CULLED);
        child.finalize_strength_order();

        assert!(child.shares_data_with(&parent));
        assert_eq!(child.node(local).path().as_str(), "/Model/Rig");
        assert!(child.node(local).is_inert() && child.node(local).is_culled());
        for other in [&parent, &sibling] {
            let node = other.node(local);
            assert_eq!(node.path().as_str(), "/Model");
            assert!(node.has_specs());
            assert_eq!(node.restriction_depth(), 0);
            assert!(!node.is_inert() && !node.is_culled());
        }
    }

    /// Inserting a node gives the child its own data. The parent keeps its
    /// nodes, its sibling order and its strength order, also once the child
    /// has linked a stronger arc in front of the ones it took over.
    #[test]
    fn insert_detaches() {
        let (parent, local) = model_graph();
        let before = structure(&parent);
        let mut child = parent.seed_child(&Path::new("/Model/Rig").unwrap());
        let added = child.add_child(local, desc("/Local", ArcType::Inherit));
        child.finalize_strength_order();

        assert!(!child.shares_data_with(&parent));
        assert_eq!(structure(&parent), before);
        assert_eq!(parent.len() + 1, child.len());
        assert!(child.strength_order().contains(&added));
    }

    /// A child prim keeps its parent's order, as C++
    /// `AppendChildNameToAllSites` does, also where the comparison ranks two
    /// siblings the other way at the deeper paths.
    #[test]
    fn deepening_keeps_order() {
        let mut parent = PrimIndexGraph::default();
        parent.init_root(
            LayerStackId::from_raw(1),
            LayerId::from_raw(0),
            Path::new("/Model").unwrap(),
        );
        let mut root = desc("/Model", ArcType::Root);
        root.namespace_depth = Some(0);
        let local = parent.add_child(NodeId::INVALID, root);
        let class = parent.add_child(local, desc("/Class", ArcType::Inherit));
        let other = parent.add_child(local, desc("/Other", ArcType::Inherit));
        // An implied class introduced deeper than its parent sits: it starts
        // level with `class`, and falls a level behind once the graph deepens.
        let mut implied = desc("/Other", ArcType::Inherit);
        implied.origin = Some(other);
        implied.namespace_depth = Some(5);
        let implied = parent.add_child(class, implied);
        let specialize = |origin| {
            let mut special = desc("/Base", ArcType::Specialize);
            special.origin = Some(origin);
            special.flags = NodeFlags::HAS_SPECIALIZES;
            special
        };
        let far = parent.add_child(local, specialize(implied));
        let near = parent.add_child(local, specialize(other));
        parent.finalize_strength_order();
        let before = structure(&parent);
        let rank = |g: &PrimIndexGraph, id| g.strength_order().iter().position(|&n| n == id);
        assert!(rank(&parent, far) < rank(&parent, near));

        let mut child = parent.seed_child(&Path::new("/Model/Rig").unwrap());
        child.finalize_strength_order();
        assert_eq!(child.compare_sibling_node_strength(near, far), Ordering::Less);
        assert!(child.shares_data_with(&parent));
        assert_eq!(structure(&child), before);
    }

    #[test]
    fn introduction_depth_and_path() {
        // An arc introduced at the prim's own level: depth 0, path unchanged.
        let (g, id) = arc_graph("/Model", ArcType::Inherit, "/_class_Model", &[]);
        assert_eq!(g.depth_below_introduction(id), 0);
        assert!(!g.is_due_to_ancestor(id));
        assert_eq!(g.path_at_introduction(id), Path::new("/_class_Model").unwrap());

        // The same arc deepened two levels into a descendant: depth 2, and the
        // introduction path strips the two trailing elements.
        let (g, id) = arc_graph("/Model", ArcType::Inherit, "/_class_Model", &["Rig", "Anim"]);
        assert_eq!(g.depth_below_introduction(id), 2);
        assert!(g.is_due_to_ancestor(id));
        assert_eq!(g.path_at_introduction(id), Path::new("/_class_Model").unwrap());
    }

    /// The depth is measured on the introducing parent's site, so an arc whose
    /// target sits at a different namespace depth than the prim that authored
    /// it still reports the number of levels the graph has been deepened.
    #[test]
    fn introduction_depth_uneven_target() {
        // A reference from a depth-2 prim onto a depth-1 target.
        let (g, id) = arc_graph("/World/G", ArcType::Reference, "/Ref", &[]);
        assert_eq!(g.depth_below_introduction(id), 0);
        assert_eq!(g.path_at_introduction(id), Path::new("/Ref").unwrap());

        let (g, id) = arc_graph("/World/G", ArcType::Reference, "/Ref", &["A"]);
        assert_eq!(g.depth_below_introduction(id), 1);
        assert_eq!(g.path_at_introduction(id), Path::new("/Ref").unwrap());

        // And the reverse: a depth-1 prim referencing a depth-2 target.
        let (g, id) = arc_graph("/World", ArcType::Reference, "/Ref/Inner", &["A"]);
        assert_eq!(g.depth_below_introduction(id), 1);
        assert_eq!(g.path_at_introduction(id), Path::new("/Ref/Inner").unwrap());
    }
}
