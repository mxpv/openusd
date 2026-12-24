//! Arc validity checks (C++ `primIndex.cpp`'s `_CheckForCycle` and the
//! spec-contribution tests): cycle errors and whether a node or site can
//! contribute opinions.

use std::iter;

use crate::sdf::Path;

use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::prim_graph::{ArcType, Node, NodeId, PrimIndexGraph, is_class_based_arc};
use crate::pcp::prim_index::stack_has_spec;
use crate::pcp::{CompositionDiagnostic, CycleChain, CycleHop, LayerId};

use super::{Indexer, MAX_DEPTH};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Builds the cycle chain for a [`CompositionDiagnostic::ArcCycle`] (the end
    /// of C++ `_CheckForCycle`): the site of each node above `parent`, up
    /// through the builds in progress around this one to the composing prim,
    /// then the arc to `(closing_layer, closing_path)` that closes the cycle.
    fn cycle_error(
        &self,
        parent: NodeId,
        closing_arc: ArcType,
        closing_layer: LayerId,
        closing_path: Path,
    ) -> CycleChain {
        let identifier = |layer| self.inputs.stack.layer(layer).identifier().to_owned();
        let mut chain = CycleChain {
            composing: Path::default(),
            root_layer: String::new(),
            hops: vec![CycleHop {
                arc: closing_arc,
                layer: identifier(closing_layer),
                path: closing_path,
            }],
        };
        for (node, arc) in self.above(parent) {
            let (layer, path) = (identifier(node.layer_id()), node.path().clone());
            if let Some(arc) = arc {
                chain.hops.push(CycleHop { arc, layer, path });
            } else {
                (chain.root_layer, chain.composing) = (layer, path);
            }
        }
        chain.hops.reverse();
        chain
    }

    /// The nodes from `node` up, through the builds in progress around this one
    /// to the composing prim, each with the arc it is reached by (C++
    /// `PcpPrimIndex_StackFrameIterator`). The local root of a build is reached
    /// by the arc that build is for, and that of the composing prim by none.
    pub(super) fn above(&self, node: NodeId) -> impl Iterator<Item = (Node<'_>, Option<ArcType>)> {
        iter::successors(Some((&self.output, node, self.frame)), |&(graph, id, frame)| {
            let node = graph.node(id);
            match node.parent().filter(|_| node.arc() != ArcType::Root) {
                Some(parent) => Some((graph, parent, frame)),
                None => frame.map(|outer| (outer.graph, outer.parent, outer.previous)),
            }
        })
        .map(|(graph, id, frame)| {
            let node = graph.node(id);
            let arc = match node.arc() {
                ArcType::Root => frame.map(|outer| outer.arc),
                arc => Some(arc),
            };
            (node, arc)
        })
    }

    /// Whether an arc to `(layer_stack, path)` under `parent` is within the
    /// depth bound and closes no cycle ([`closes_cycle`](Self::closes_cycle)).
    pub(super) fn arc_target_in_bounds(&self, parent: NodeId, layer_stack: LayerStackId, path: &Path) -> bool {
        // The arc target itself, each node above it, and each parent frame.
        let above = iter::successors(parent.valid(), |&id| self.node(id).parent()).count();
        let frames = iter::successors(self.frame, |frame| frame.previous).count();
        1 + above + frames <= MAX_DEPTH && !self.closes_cycle(parent, layer_stack, path)
    }

    /// Whether an arc to `(layer_stack, path)` under `parent` closes a
    /// composition cycle (C++ `_CheckForCycle`): a node above it, in this graph
    /// or in the graph of a build in progress around this one, sits in the same
    /// layer stack at a path nested with the target's. An inert node counts, as
    /// the arcs beneath it compose all the same.
    pub(super) fn closes_cycle(&self, parent: NodeId, layer_stack: LayerStackId, path: &Path) -> bool {
        let nests = |graph: &PrimIndexGraph, from: NodeId, path: &Path| {
            iter::successors(from.valid(), |&id| graph.node(id).parent()).any(|id| {
                let node = graph.node(id);
                node.layer_stack_id() == layer_stack && node.path().is_nested_with(path)
            })
        };
        nests(&self.output, parent, path)
            || self.any_frame(path, |frame, search| nests(frame.graph, frame.parent, search))
    }

    /// Whether an arc of type `arc` under `parent` to `path`, in the layer
    /// stack `stack`, closes a cycle ([`closes_cycle`](Self::closes_cycle)),
    /// which is then reported.
    pub(super) fn refuse_cycle(
        &mut self,
        parent: NodeId,
        arc: ArcType,
        (stack, rep): (LayerStackId, LayerId),
        path: &Path,
    ) -> bool {
        if !self.closes_cycle(parent, stack, path) {
            return false;
        }
        self.report_cycle(parent, arc, rep, path.clone());
        true
    }

    /// Reports the arc of type `arc` under `parent` to `path` as one that
    /// closes a cycle.
    pub(super) fn report_cycle(&mut self, parent: NodeId, arc: ArcType, rep: LayerId, path: Path) {
        self.hit_cycle = true;
        let error = self.cycle_error(parent, arc, rep, path);
        self.errors.report(CompositionDiagnostic::ArcCycle(error));
    }

    /// Refuses a class arc that closes a cycle
    /// ([`refuse_cycle`](Self::refuse_cycle)).
    ///
    /// An arc implied by another node, `origin`, is not checked under a
    /// relocate (C++ `_CheckForCycle`): its path takes in the relocation, where
    /// the relocate stands at the source.
    pub(super) fn refuse_class_cycle(
        &mut self,
        parent: NodeId,
        origin: NodeId,
        arc: ArcType,
        site: (LayerStackId, LayerId),
        path: &Path,
    ) -> bool {
        (parent == origin || !self.is_under_relocate(parent)) && self.refuse_cycle(parent, arc, site, path)
    }

    /// Whether the first arc above `node` that is not class-based, its own
    /// included, is a relocate. A graph being composed for an arc of another
    /// goes on above its root with that arc.
    fn is_under_relocate(&self, node: NodeId) -> bool {
        let arc = self
            .above(node)
            .find_map(|(_, arc)| arc.filter(|&arc| !is_class_based_arc(arc)));
        arc == Some(ArcType::Relocate)
    }

    /// Whether any layer in the stack `stack` authors a spec at `path`.
    pub(super) fn stack_has_spec(&self, stack: LayerStackId, path: &Path) -> bool {
        stack_has_spec(self.inputs.stack, stack, path)
    }

    /// Whether `node` may contribute opinions to the ancestral site `path` (C++
    /// `_NodeCanContributeAncestralOpinions`).
    ///
    /// A node restricted at depth `d` contributes only at paths shallower than
    /// `d`, so a relocate source (restricted at its own depth) still feeds the
    /// spooky-ancestor opinions above it while suppressing its own site. An
    /// inert node carrying no explicit restriction depth (an implied
    /// placeholder, the synthetic root) is treated as fully restricted.
    pub(super) fn node_can_contribute_ancestral(&self, node: NodeId, path: &Path) -> bool {
        let n = self.node(node);
        if n.restriction_depth() == 0 {
            return !n.is_inert();
        }
        n.restriction_depth() as usize > path.element_count()
    }
}
