//! Arc validity checks (C++ `primIndex.cpp`'s `_CheckForCycle` and the
//! spec-contribution tests): cycle errors and whether a node or site can
//! contribute opinions.

use crate::sdf::Path;

use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::prim_graph::{ArcType, NodeId};
use crate::pcp::prim_index::stack_has_spec;
use crate::pcp::{CycleChain, CycleHop, LayerId};

use super::{Indexer, MAX_DEPTH};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Builds the cycle chain for a [`CompositionDiagnostic::ArcCycle`]: the
    /// arcs from the composing prim down to the cycle-closing arc
    /// `(closing_arc, closing_layer, closing_path)`. Walks `parent`'s ancestry
    /// (the no-parent node is the chain root), records each intermediate site's
    /// arc, then appends the closing arc.
    ///
    /// [`CompositionDiagnostic::ArcCycle`]: crate::pcp::CompositionDiagnostic::ArcCycle
    pub(super) fn cycle_error(
        &self,
        parent: NodeId,
        closing_arc: ArcType,
        closing_layer: LayerId,
        closing_path: Path,
    ) -> CycleChain {
        // Walk up to the local root — the node whose parent is the synthetic,
        // inert graph root (or which has no parent). The local root is the
        // chain root, displayed on its own line, not a hop.
        let mut hops = Vec::new();
        let mut cur = parent;
        let root_node = loop {
            let n = self.node(cur);
            match n.parent() {
                Some(p) if !self.node(p).is_inert() => {
                    hops.push(CycleHop {
                        arc: n.arc(),
                        layer: self.introducing_layer(cur),
                        path: n.path().clone(),
                    });
                    cur = p;
                }
                _ => break cur,
            }
        };
        hops.reverse();
        // When the local root sits inside a parent frame (its site comes in
        // through a sub-build), the chain begins above this build: prepend each
        // frame's introduced site, outermost first, so the chain root is the
        // top-level composing prim.
        let mut composing = self.site.path.clone();
        let mut root_layer = self.introducing_layer(root_node);
        let mut frame_hops = Vec::new();
        let mut frame = self.frame;
        while let Some(f) = frame {
            frame_hops.push(CycleHop {
                arc: f.arc,
                layer: self.inputs.stack.layer(f.requested_layer).identifier().to_owned(),
                path: composing.clone(),
            });
            composing = f.root_path.clone();
            root_layer = self.inputs.stack.layer(f.requested_layer).identifier().to_owned();
            frame = f.previous;
        }
        frame_hops.reverse();
        frame_hops.extend(hops);
        let mut hops = frame_hops;
        hops.push(CycleHop {
            arc: closing_arc,
            layer: self.inputs.stack.layer(closing_layer).identifier().to_owned(),
            path: closing_path,
        });
        CycleChain {
            composing,
            root_layer,
            hops,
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

    /// Returns `true` when an arc to `(root_layer, path)` under `parent` is
    /// within the depth bound and is not a composition cycle (C++
    /// `_CheckForCycle`). The walk crosses stack frames: it visits the target's
    /// ancestor sites in this graph, then each parent frame still under
    /// composition, rejecting an arc that lands back on an active ancestor
    /// site. An ancestor site in the same layer stack that is nested with
    /// `path` (its path a prefix of, or prefixed by, the target) closes the
    /// cycle — covering the ancestral reference cycle
    /// `AnotherChild → Model → AnotherParent`, where the target is a namespace
    /// ancestor of the composing prim.
    pub(super) fn arc_target_in_bounds(&self, parent: NodeId, layer_stack: LayerStackId, path: &Path) -> bool {
        // Count the arc target node itself, then each ancestor up to the root.
        let mut depth = 1;
        let mut cur = parent;
        while cur.is_valid() {
            let n = self.node(cur);
            if n.layer_stack_id() == layer_stack && n.path().is_nested_with(path) {
                return false;
            }
            depth += 1;
            cur = n.parent().unwrap_or(NodeId::INVALID);
        }
        // Continue across parent frames (C++
        // `PcpPrimIndex_StackFrameIterator`): each frame is a sub-build still
        // in progress, so an arc landing back on a frame's build root targets
        // an ancestor under composition — a cycle.
        for (f, search) in self.frame_sites(path) {
            // The arc lands on a frame's build root (a node already composing
            // there) or on a namespace ancestor of it — both are sites still
            // under composition in a parent frame. The ancestor case closes the
            // sub-root-reference cycle where the target's own ancestral chain
            // re-introduces a prim above the referrer.
            let at_root = search == f.root_path && f.graph.node_using_site(layer_stack, &search).is_some();
            let above_root = search != f.root_path
                && f.root_path.has_prefix(&search)
                && f.graph.node_using_site(layer_stack, &f.root_path).is_some();
            if at_root || above_root {
                return false;
            }
            depth += 1;
        }
        depth <= MAX_DEPTH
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
