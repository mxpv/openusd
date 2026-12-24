//! Relocation arcs (C++ `primIndex.cpp`'s `_EvalNodeRelocations` and
//! `_EvalImpliedRelocations`), with the elision of relocated and prohibited
//! subtrees.

use crate::sdf::Path;

use crate::pcp::CompositionDiagnostic;
use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::mapping::MapFunction;
use crate::pcp::prim_graph::{ArcType, NodeDesc, NodeFlags, NodeId};
use crate::pcp::prim_index::first_spec_layer;

use super::{BuildResult, Indexer, Task, TaskKind};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Enqueues an `EvalNodeRelocations` task for a node that can contribute
    /// specs when the stack has any relocates, whether or not it holds one (C++
    /// `_ScanArcs`). The handler itself decides whether the node sits at a
    /// relocation target.
    pub(super) fn enqueue_relocations(&mut self, node: NodeId) {
        if self.inputs.stack.has_relocates() && self.node(node).can_contribute_specs() {
            self.tasks.push(Task::new(TaskKind::EvalNodeRelocations, node));
        }
    }

    /// Adds a relocate arc back to the source for a node sitting at a
    /// relocation target (C++ `_EvalNodeRelocations`). The source is composed
    /// as a sub-index with ancestral opinions, its direct site inert (salted
    /// earth), and grafted as a `Relocate` arc with the identity map. Ancestral
    /// child subtrees the relocation supersedes are elided first.
    pub(super) fn eval_node_relocations(&mut self, node: NodeId) -> BuildResult<()> {
        // A node relocates whether or not it authors a spec.
        if !self.node(node).can_contribute_specs() {
            return Ok(());
        }
        // Relocates are resolved against the node's own layer stack (C++
        // `node.GetLayerStack()->GetIncrementalRelocatesTargetToSource()`),
        // keyed by the node's path in that layer stack's namespace. This
        // handles both stage-level relocates and relocates authored inside a
        // referenced asset (the node then carries that asset's layers and
        // namespace).
        let node_ambient = self.node(node).layer_stack_id();
        let node_path = self.node(node).path().clone();
        let Some(source) = self.inputs.stack.relocation_source(node_ambient, &node_path) else {
            return Ok(());
        };

        // Ancestral arcs superseded by this relocation contribute nothing; a
        // variant may still override a relocated prim, so keep variant children
        // (C++ `_EvalNodeRelocations`'s per-child-arc-type switch).
        //
        // At the top-level build the elided sites are this prim's direct
        // dependencies. The relocate shadows the path an ancestor's arc would
        // name for them, and no ancestor's registration reaches this prim
        // through them. A spec there decides whether the relocate masks
        // content. A nested build leaves the bit to the graft.
        let direct = match self.frame {
            None => NodeFlags::TRANSITIVE_DIRECT,
            Some(_) => NodeFlags::empty(),
        };
        for child in self.node(node).children().collect::<Vec<_>>() {
            if self.node(child).arc() != ArcType::Variant {
                self.elide_subtree(child, direct);
            }
        }

        // An arc of the source can lead to the prim the target stands beneath,
        // whose children would then hold the target again, without end.
        if self.refuse_cycle(node, ArcType::Relocate, self.node_site(node), &source) {
            return Ok(());
        }

        // Compose the source as a sub-index (the relocation moves its content
        // to the target). Its root is salted-earth inert.
        let out = self.compose_subindex(node, &source, node_ambient, self.frame_skip(), false, ArcType::Relocate)?;
        let has_payloads = out.has_payloads;
        let authors_instanceable = out.authors_instanceable;
        let Some(sub) = self.merge_subindex(out) else {
            return Ok(());
        };

        // Where a reference or payload node of the source at its own namespace
        // level is itself relocated away, `source` is a prohibited child, and
        // the relocation is reported (C++ `PcpErrorArcToProhibitedChild`,
        // "CANNOT be relocated from"). The
        // relocate node stays, for the opinions of the variants above it and of
        // the classes implied to it. A relocation source reached by an inherit
        // (a symmetric-rig sibling) or sitting on a descendant is a different,
        // handled relocation, and a node an instance above made inert has no
        // part in the source.
        //
        // TODO: report a prohibited target in the build that finds it, for any
        // arc, as C++ `_ComposeIsProhibitedPrimChild` does. This check, and
        // those of the other arcs, miss a target that is prohibited through an
        // arc of its own. This one also reports a source that composes, where
        // a relocation above superseded the relocated node.
        let source_depth = source.prim_element_count();
        if let Some((reloc_source, reloc_layer)) = sub.nodes().find_map(|n| {
            if *n.path() != source
                && (!n.is_inert() || n.is_culled())
                && matches!(n.arc(), ArcType::Reference | ArcType::Payload)
                && n.path().prim_element_count() == source_depth
            {
                self.inputs
                    .stack
                    .relocation_source_layer(n.layer_stack_id(), n.path())
                    .map(|l| (n.path().clone(), l.to_string()))
            } else {
                None
            }
        }) {
            let site_layer = self.introducing_layer(node);
            self.errors.report(CompositionDiagnostic::ProhibitedRelocationSource {
                arc: ArcType::Relocate,
                site: node_path.clone(),
                site_layer: site_layer.clone(),
                target: source.clone(),
                target_layer: site_layer,
                reloc_source,
                reloc_layer,
                composing: self.site.path.clone(),
            });
        }

        // The relocate node maps by the identity. The maps of the arcs beneath
        // it carry the relocation already (see `fold_relocates_into`), a
        // variant's aside: a target authored inside a variant keeps the source
        // spelling, as in C++.
        let Some(grafted) = self.graft_subindex(
            &sub,
            node,
            ArcType::Relocate,
            MapFunction::identity(),
            node,
            0,
            None,
            NodeFlags::empty(),
            false,
        ) else {
            return Ok(());
        };
        self.has_payloads |= has_payloads;
        self.authors_instanceable |= authors_instanceable;
        // A direct opinion authored at the source path (in the node's own layer
        // stack, not the content the relocation moves in) is invalid and
        // ignored, and each layer that authors one is reported (C++
        // `PcpErrorOpinionAtRelocationSource`). `composing` is stamped by the
        // cache.
        if self.node(grafted).has_specs() {
            let stack = self.inputs.stack;
            for &(li, _) in stack.layer_stack(node_ambient) {
                let layer = stack.layer(li);
                if layer.data().has_spec(&source) {
                    self.errors.report(CompositionDiagnostic::OpinionAtRelocationSource {
                        source_path: source.clone(),
                        layer: layer.identifier().to_owned(),
                        composing: self.site.path.clone(),
                    });
                }
            }
        }
        self.add_grafted_subtree_tasks(grafted);
        self.elide_relocated_subtrees(grafted);
        Ok(())
    }

    /// Carries a non-ancestral relocate up to the grandparent (C++
    /// `_EvalImpliedRelocations`): when the relocation source maps through the
    /// parent's arc into the grandparent's namespace, an inert `Relocate`
    /// placeholder is added on the grandparent so the class-based arcs implied
    /// up the graph still cross the relocation, and a sub-root reference to the
    /// grandparent still sees the relocated prim.
    ///
    /// The placeholder contributes no specs itself (C++ `_AddArc` with
    /// `directNodeShouldContributeSpecs = false`); its purpose is to give
    /// [`eval_implied_class_tree`](Self::eval_implied_class_tree)'s relocate
    /// branch a node to carry the classes past, and to record the dependency
    /// on the source site. The grandparent mapping can fail — a sub-root
    /// reference whose domain excludes the source has no corresponding site
    /// there — and then there is no implied relocation (C++
    /// `gpRelocSource.IsEmpty()`, the `SubrootReferenceAndRelocates` case).
    pub(super) fn eval_implied_relocations(&mut self, node: NodeId) -> BuildResult<()> {
        // The task is enqueued solely for the relocates of a freshly-grafted
        // subtree and the placeholders below, so `node` is always a direct
        // (non-ancestral) relocate here (C++
        // `node.GetArcType() == PcpArcTypeRelocate && !node.IsDueToAncestor()`).
        debug_assert_eq!(
            self.node(node).arc(),
            ArcType::Relocate,
            "EvalImpliedRelocations is enqueued only for relocate nodes"
        );
        let Some(parent) = self.node(node).parent() else {
            return Ok(());
        };
        let Some(gp) = self.node(parent).parent() else {
            return Ok(());
        };
        // The synthetic tree root stands in for C++'s parentless root node:
        // when the relocate's parent is the local root, C++ sees no grandparent
        // and grafts nothing (a stage-level relocate onto a root-level prim).
        if gp == self.output.root() {
            return Ok(());
        }

        // Map the relocation source (the relocate node's own path) up through
        // the parent's arc into the grandparent's namespace.
        let Some(gp_reloc_source) = self
            .node(parent)
            .map_to_parent()
            .translate_to_target(self.node(node).path())
        else {
            return Ok(());
        };

        // Skip if the grandparent already carries this implied relocate, which
        // happens when the same relocation rides up several arcs (C++ scans the
        // grandparent's `Relocate` children for one at `gpRelocSource`).
        let already = self.node(gp).children().any(|c| {
            let cn = self.node(c);
            cn.arc() == ArcType::Relocate && *cn.path() == gp_reloc_source
        });
        if already {
            return Ok(());
        }

        let (gp_stack, gp_rep) = self.node_site(gp);
        if self.refuse_cycle(gp, ArcType::Relocate, (gp_stack, gp_rep), &gp_reloc_source) {
            return Ok(());
        }

        // Add the inert placeholder with an identity map and the relocate node
        // as its origin. Its site is exactly `(gp_layers, gp_reloc_source)`, so
        // its first spec is found from those before they move into the node.
        let first_spec = first_spec_layer(self.inputs.stack, gp_stack, &gp_reloc_source);
        let mut desc = NodeDesc::new(
            gp_stack,
            gp_rep,
            gp_reloc_source,
            ArcType::Relocate,
            MapFunction::identity(),
        );
        desc.origin = Some(node);
        // Inert for value resolution. As a relocate it stays in
        // `dependency_nodes`: an edit at the source must recompose the prim
        // reached through the relocation.
        desc.flags = NodeFlags::INERT;
        // The placeholder contributes neither directly nor ancestrally (C++
        // `SetSpecContributionRestrictedDepth(1)`).
        desc.restriction_depth = 1;
        desc.set_first_spec(first_spec);
        let new_node = self.add_arc(gp, desc);
        // Cascade: the placeholder is itself a relocate node, so the relocation
        // keeps propagating up the next ancestor arc (C++ `AddTasksForNode`
        // keeps `EvalImpliedRelocations` for a relocate arc; `_ScanArcs` strips
        // the expressed-arc and `EvalNodeRelocations` tasks on this inert
        // node). The chain climbs one ancestor per step and stops at the
        // `gp == root` guard, so it terminates in the finite graph depth; the
        // `already` dedup keeps two relocations that converge on one
        // grandparent from grafting twice.
        self.tasks.push(Task::new(TaskKind::EvalImpliedRelocations, new_node));
        Ok(())
    }

    /// Whether `node` is a live (non-inert, non-culled) node whose path is a
    /// relocation source in its OWN layer stack (C++
    /// `node.GetLayerStack()->GetIncrementalRelocatesSourceToTarget().find(node.GetPath())`).
    /// The per-node layer stack matters: a node from a referenced asset is in
    /// that asset's namespace, so it must not match a stage-namespace source
    /// that merely shares its path string.
    fn node_is_relocation_source(&self, node: NodeId) -> bool {
        let n = self.node(node);
        if !n.can_contribute_specs() {
            return false;
        }
        self.inputs.stack.is_relocation_source(n.layer_stack_id(), n.path())
    }

    /// Marks `root` and its whole subtree culled so they contribute no opinions
    /// (C++ `_ElideSubtree`). Each node's restriction depth becomes 1, so a
    /// later ancestral task (notably an ancestral variant re-evaluated at the
    /// top level) sees the elided node as non-contributing and does not graft
    /// a live arc beneath it.
    ///
    /// Each elided node also takes `flags`.
    fn elide_subtree(&mut self, root: NodeId, flags: NodeFlags) {
        for id in self.subtree_nodes(root) {
            self.output.mark(id, NodeFlags::CULLED | flags);
            self.output.set_restriction_depth(id, 1);
        }
    }

    /// Elides any subtree in a freshly-grafted relocation source whose own site
    /// is a relocation source moved elsewhere, so its opinions are not also
    /// attributed here (C++ `_ElideRelocatedSubtrees`).
    fn elide_relocated_subtrees(&mut self, root: NodeId) {
        if !self.inputs.stack.has_relocates() {
            return;
        }
        let mut stack: Vec<NodeId> = self.node(root).children().collect::<Vec<_>>();
        while let Some(id) = stack.pop() {
            // A relocate child already elided its own relocated subtrees.
            if self.node(id).arc() == ArcType::Relocate {
                continue;
            }
            if self.node_is_relocation_source(id) {
                self.elide_subtree(id, NodeFlags::empty());
                continue;
            }
            stack.extend(self.node(id).children());
        }
    }

    /// Returns true and elides the whole index when a non-inert node sits at a
    /// relocation source in its layer stack — the prim is a prohibited
    /// namespace child under the salted-earth policy (C++
    /// `_ElidePrimIndexIfProhibited` / `_ComposeIsProhibitedPrimChild`). The
    /// local root stays as an inert placeholder, and every node beneath it is
    /// culled, so neither passes on what an ancestor of the prim holds.
    pub(super) fn elide_if_prohibited(&mut self) -> bool {
        if !self.inputs.stack.has_relocates() {
            return false;
        }
        let prohibited = (0..self.output.len()).any(|i| self.node_is_relocation_source(NodeId(i as u32)));
        if !prohibited {
            return false;
        }
        let (root, local) = (self.output.root(), self.output.local_root());
        self.output.restrict(local);
        self.output.mark(root, NodeFlags::INERT);
        self.output.mark(local, NodeFlags::INERT);
        for child in self.node(local).children().collect::<Vec<_>>() {
            self.elide_subtree(child, NodeFlags::empty());
        }
        true
    }

    /// The relocation source making `path` (or its nearest ancestor) a
    /// prohibited child in `ambient` — the path itself if it is relocated away,
    /// else the closest ancestor that is, paired with the layer authoring that
    /// relocation. `None` when neither `path` nor any ancestor is a relocation
    /// source.
    pub(super) fn prohibiting_relocation_source(&self, ambient: LayerStackId, path: &Path) -> Option<(Path, String)> {
        let relocates = self.inputs.stack.relocates(ambient)?;
        path.ancestors().find_map(|cur| {
            let layer = relocates.moving(&cur)?.layer;
            Some((cur, self.inputs.stack.identifier(layer).to_string()))
        })
    }

    /// Folds the relocations affecting `parent`'s site into an arc map whose
    /// target is `parent`'s namespace (C++ `_CreateMapExpressionForArc`'s
    /// `reloMapExpr.Compose(arcExpr)`).
    ///
    /// An arc anchored at a site with relocations at or below it carries
    /// opinions from across the arc to their post-relocation paths.
    pub(super) fn fold_relocates_into(&mut self, map: MapFunction, parent: NodeId) -> MapFunction {
        if !self.inputs.stack.has_relocates() {
            return map;
        }
        let layers = self.node(parent).layer_stack_id();
        let site = self.node(parent).path().strip_variant_selections();
        match self.inputs.stack.relocates_expression_at(layers, &site) {
            Some(reloc) => {
                self.output.mark_relocated();
                reloc.compose(&map)
            }
            None => map,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{compose_chain, multi_stack, stack};
    use super::*;
    use crate::pcp::prim_graph::PrimIndexGraph;

    /// The implied relocate placeholder grafted by `eval_implied_relocations`:
    /// a `Relocate` node whose origin is itself a `Relocate` node (the relocate
    /// it was implied from), which tells it apart from a real relocate node
    /// (whose origin is the relocation target). Searches the whole graph, since
    /// the placeholder is grafted onto the relocate's grandparent — the local
    /// root in these tests, but any ancestor in the general case.
    fn implied_placeholder(graph: &PrimIndexGraph) -> Option<NodeId> {
        graph.nodes().enumerate().find_map(|(i, n)| {
            (n.arc() == ArcType::Relocate && n.origin().is_some_and(|o| graph.node(o).arc() == ArcType::Relocate))
                .then_some(NodeId(i as u32))
        })
    }

    /// A relocate composed beneath a reference grafts an inert relocate
    /// placeholder onto the grandparent at the source mapped into the
    /// grandparent's namespace, so implied class arcs keep crossing the
    /// relocation (C++ `_EvalImpliedRelocations`).
    #[test]
    fn implied_relocation_grafts_placeholder() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Ref\" (\n    references = @model.usd@</Model>\n) {}\n",
            ),
            (
                "model.usd",
                "#usda 1.0\n(\n    relocates = { </Model/Rig>: </Model/Scope> }\n)\ndef \"Model\" {\n  def \"Rig\" { custom double x = 1 }\n}\n",
            ),
        ]);
        let graph = compose_chain(&mut s, "/Ref/Scope");
        let id = implied_placeholder(&graph).expect("an implied relocate placeholder is grafted onto the grandparent");
        let placeholder = graph.node(id);
        assert_eq!(
            placeholder.path().as_str(),
            "/Ref/Rig",
            "the source maps through the reference into the grandparent's namespace"
        );
        assert!(placeholder.is_inert(), "the placeholder contributes no specs");
    }

    /// A reference to a nested prim brings along the relocations the arcs of
    /// that prim's ancestors carry: what a variant above it brings to a
    /// relocation's target still lands there.
    #[test]
    fn grafted_relocation_maps_target() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Out\" (references = @asset.usd@</S/View>) {}\n",
            ),
            (
                "asset.usd",
                r#"#usda 1.0
(
    relocates = { </S/View/Spare>: </S/View/New> }
)
def "A" {
    def "View" {
        def "New" {}
    }
}
def "S" (
    prepend variantSets = "w"
    variants = { string w = "y" }
) {
    variantSet "w" = {
        "y" (references = </A>) {}
    }
}
"#,
            ),
        ]);
        let graph = compose_chain(&mut s, "/Out");
        let node = graph
            .nodes()
            .find(|node| node.path().as_str() == "/A/View")
            .expect("a node at /A/View");
        let image = |path: &str| graph.dependency_map(node.id()).translate(&Path::new(path).unwrap());
        assert_eq!(image("/A/View/New"), Some(Path::new("/Out/New").unwrap()));
    }

    /// When the relocation source lies outside a sub-root reference's domain it
    /// has no image in the grandparent's namespace, so no implied relocate is
    /// grafted (C++ `gpRelocSource.IsEmpty()`, the
    /// `SubrootReferenceAndRelocates` case).
    #[test]
    fn implied_relocation_skips_outside_domain() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"P\" (\n    references = @groups.usd@</Group/Dst>\n) {}\n",
            ),
            (
                "groups.usd",
                "#usda 1.0\n(\n    relocates = { </Group/Src/Child>: </Group/Dst/Child> }\n)\ndef \"Group\" {\n  def \"Src\" {\n    def \"Child\" { custom double x = 1 }\n  }\n  def \"Dst\" {}\n}\n",
            ),
        ]);
        let graph = compose_chain(&mut s, "/P/Child");
        assert!(
            implied_placeholder(&graph).is_none(),
            "no implied relocate is grafted when the source is outside the reference domain"
        );
    }

    /// A source whose image another relocation owns has no site in the
    /// grandparent's namespace either, so none is grafted (C++
    /// `MapSourceToTarget`).
    #[test]
    fn implied_relocation_owned_image() {
        let mut s = stack(
            r#"#usda 1.0
(
    relocates = { </A/Old>: </A/New>, </View/X>: </View/Old> }
)
def "A" (references = </Base>) {}
def "Base" {
    def "Old" {}
    def "X" {}
}
def "View" (references = </A>) {}
"#,
        );
        let graph = compose_chain(&mut s, "/View/New");
        assert!(implied_placeholder(&graph).is_none(), "`/View/X` owns `/View/Old`");
    }

    /// A stage-level relocate onto a root-level prim has no grandparent above
    /// the local root (C++'s root node is parentless), so no implied relocate
    /// is grafted onto the synthetic tree root.
    #[test]
    fn implied_relocation_skips_root_prim() {
        let mut s = stack(
            "#usda 1.0\n(\n    relocates = { </Group/Rig>: </Group/Scope> }\n)\ndef \"Group\" {\n  def \"Rig\" { custom double x = 1 }\n}\n",
        );
        let graph = compose_chain(&mut s, "/Group/Scope");
        assert!(
            implied_placeholder(&graph).is_none(),
            "a relocate whose target sits directly under the local root grafts no implied relocate"
        );
    }
}
