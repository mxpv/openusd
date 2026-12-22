//! Arc validity checks (C++ `primIndex.cpp`'s `_CheckForCycle` and the
//! spec-contribution tests): cycle errors and whether a node or site can
//! contribute opinions.

use std::iter;

use crate::sdf::Path;

use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::prim_graph::{ArcType, NodeId, PrimIndexGraph};
use crate::pcp::prim_index::stack_has_spec;
use crate::pcp::{CycleChain, CycleHop, LayerId};

use super::{Indexer, MAX_DEPTH};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Builds the cycle chain for a [`CompositionDiagnostic::ArcCycle`] (the end
    /// of C++ `_CheckForCycle`): the site of each node above `parent`, up
    /// through the builds in progress around this one to the composing prim,
    /// then the arc to `(closing_layer, closing_path)` that closes the cycle.
    ///
    /// [`CompositionDiagnostic::ArcCycle`]: crate::pcp::CompositionDiagnostic::ArcCycle
    pub(super) fn cycle_error(
        &self,
        parent: NodeId,
        closing_arc: ArcType,
        closing_layer: LayerId,
        closing_path: Path,
    ) -> CycleChain {
        let identifier = |layer| self.inputs.stack.layer(layer).identifier().to_owned();
        let mut hops = vec![CycleHop {
            arc: closing_arc,
            layer: identifier(closing_layer),
            path: closing_path,
        }];
        let (mut graph, mut id, mut frame) = (&self.output, parent, self.frame);
        loop {
            let node = graph.node(id);
            let site = (identifier(node.layer_id()), node.path().clone());
            // The arc a build's root is reached by is the one its frame adds.
            let above = node.parent().filter(|_| node.arc() != ArcType::Root);
            let arc = match (above, frame) {
                (Some(above), _) => {
                    id = above;
                    node.arc()
                }
                (None, Some(outer)) => {
                    (graph, id, frame) = (outer.graph, outer.parent, outer.previous);
                    outer.arc
                }
                (None, None) => {
                    hops.reverse();
                    let (root_layer, composing) = site;
                    return CycleChain {
                        composing,
                        root_layer,
                        hops,
                    };
                }
            };
            let (layer, path) = site;
            hops.push(CycleHop { arc, layer, path });
        }
    }

    /// Whether `node` or any descendant contributes a spec — used to tell a
    /// sub-root arc whose target composed real opinions from one whose target
    /// was elided to nothing (e.g. by a cycle in its own ancestral chain),
    /// which is an unresolved prim path.
    pub(super) fn subtree_has_specs(&self, node: NodeId) -> bool {
        let n = self.node(node);
        if n.has_specs() {
            return true;
        }
        n.children().any(|c| self.subtree_has_specs(c))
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

    /// Whether any layer in the stack `stack` authors a spec at `path`.
    pub(super) fn stack_has_spec(&self, stack: LayerStackId, path: &Path) -> bool {
        stack_has_spec(self.inputs.stack, stack, path)
    }

    /// Whether `node` can contribute opinions (C++
    /// `PcpNodeRef::CanContributeSpecs`): a non-inert site that authors a spec
    /// at its path.
    pub(super) fn node_can_contribute_specs(&self, node: NodeId) -> bool {
        let n = self.node(node);
        !n.is_inert() && n.has_specs()
    }

    /// Whether `node` may contribute opinions to the ancestral site `path` (C++
    /// `_NodeCanContributeAncestralOpinions`).
    ///
    /// A node restricted at depth `d` contributes only at paths shallower than
    /// `d`, so a relocate source (restricted at its own depth) still feeds the
    /// spooky-ancestor opinions above it while suppressing its own site. An
    /// inert node carrying no explicit restriction depth (an implied
    /// placeholder, an elided subtree, the synthetic root) is treated as fully
    /// restricted.
    pub(super) fn node_can_contribute_ancestral(&self, node: NodeId, path: &Path) -> bool {
        let n = self.node(node);
        if n.restriction_depth() == 0 {
            return !n.is_inert();
        }
        n.restriction_depth() as usize > path.element_count()
    }
}
