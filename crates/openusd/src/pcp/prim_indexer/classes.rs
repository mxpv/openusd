//! Class-based arcs (C++ `primIndex.cpp`'s `_EvalNodeInherits`,
//! `_EvalNodeSpecializes` and `_AddClassBasedArc`), implied classes
//! (`_EvalImpliedClasses`) and the propagation of specializes to the root
//! (`_EvalImpliedSpecializes`, `_PropagateNodeToRoot`).

use crate::sdf::Path;
use crate::sdf::schema::FieldKey;

use crate::pcp::compose_site::compose_arc_list_in;
use crate::pcp::mapping::MapFunction;
use crate::pcp::prim_graph::{ArcType, NodeDesc, NodeFlags, NodeId, is_class_based_arc};
use crate::pcp::prim_index::first_spec_layer;
use crate::pcp::prim_resolve::absolute_target;
use crate::pcp::{CompositionDiagnostic, LayerId};

use super::{BuildResult, Indexer};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Composes the class-based arcs (inherits or specializes) authored at
    /// `node`'s site, one node per arc (C++ `_EvalNodeInherits` /
    /// `_EvalNodeSpecializes` → `_AddClassBasedArcs`). `field` selects the arc
    /// list ([`FieldKey::InheritPaths`] or [`FieldKey::Specializes`]) and `arc`
    /// the arc type; [`add_class_based_arc`](Self::add_class_based_arc) routes
    /// a specializes through the inert-placeholder / copy-to-root path.
    pub(super) fn eval_class_arcs(&mut self, node: NodeId, field: FieldKey, arc: ArcType) -> BuildResult<()> {
        // An inert node (a non-contributing implied placeholder) contributes
        // nothing, nor does one a relocation elided after this task was queued.
        if !self.node(node).can_contribute_specs() {
            return Ok(());
        }
        let arcs = compose_arc_list_in::<Path>(&[self.node(node)], field, self.inputs.stack)?;
        let node_path = self.node(node).path().clone();
        let node_ambient = self.node(node).layer_stack_id();
        for (arc_num, authored) in arcs.iter().enumerate() {
            let resolved = absolute_target(&node_path, authored);
            // A class arc must target a prim, not a variant selection. A target
            // that resolves to a variant-selection path is left uncomposed. One
            // that climbs above the pseudo-root names no class.
            if resolved.is_empty() || resolved.is_variant_selection() {
                continue;
            }
            // Inheriting/specializing a prim that is itself a relocation source
            // — or a child of one — is prohibited (salted earth, C++
            // `PcpErrorArcToProhibitedChild`), which is reported. The arc keeps
            // an inert node, and the classes beneath it are still implied.
            if let Some((reloc_source, reloc_layer)) = self.prohibiting_relocation_source(node_ambient, &resolved) {
                let site_layer = self.introducing_layer(node);
                self.errors.report(CompositionDiagnostic::ProhibitedRelocationSource {
                    arc,
                    site: node_path.clone(),
                    site_layer: site_layer.clone(),
                    target: resolved.clone(),
                    target_layer: site_layer,
                    reloc_source,
                    reloc_layer,
                    composing: self.site.path.clone(),
                });
            }
            // The class-arc map sends the class to the instance; every other
            // path (notably root classes) maps through the added root identity.
            // Selections never enter a mapping function (C++
            // `_CreateMapExpressionForArc`).
            let class_path = resolved.strip_variant_selections();
            let class_map = self
                .fold_relocates_into(
                    MapFunction::from_pair(class_path.clone(), node_path.strip_variant_selections()),
                    node,
                )
                .with_root_identity();
            self.add_class_based_arc(class_path, node, node, class_map, arc_num as u16, arc)?;
        }
        Ok(())
    }

    /// Adds a single class-based arc from `parent` to the class at
    /// `inherit_path`, in the parent's layer stack (C++ `_AddClassBasedArc`),
    /// returning the new or existing node. An `origin` other than `parent` is
    /// the class node in another subtree the arc is implied by (C++
    /// `_IsImpliedClassBasedArc`).
    ///
    /// A sub-root class target is composed as its own ancestral sub-index
    /// (`includeAncestralOpinions`) and grafted under `parent`; a class reached
    /// both directly and through an ancestral reference grafts once thanks to
    /// duplicate-node skipping (C++ `skipDuplicateNodes`).
    fn add_class_based_arc(
        &mut self,
        inherit_path: Path,
        parent: NodeId,
        origin: NodeId,
        inherit_map: MapFunction,
        arc_num: u16,
        arc: ArcType,
    ) -> BuildResult<Option<NodeId>> {
        let implied = origin != parent;
        let (parent_stack, rep) = self.node_site(parent);

        // Dedup: a matching child already inherits this site.
        if let Some(existing) = self.find_matching_child(parent, rep, &inherit_path, arc, &inherit_map, origin) {
            // A specializes implied to the root keeps the arc of the stronger
            // origin. An inert subtree is no duplicate of the one added below.
            let weaker = implied
                && arc == ArcType::Specialize
                && parent == self.output.local_root()
                && self
                    .node(existing)
                    .origin()
                    .is_some_and(|other| self.output.compare_node_strength(origin, other).is_lt());
            if !weaker {
                return Ok(Some(existing));
            }
            self.inert_subtree(existing);
            // An arc at its origin's own site reads as a propagated copy, which
            // `find_implied_child` passes over, so the arc is implied again
            // each time. Keep the child already implied from `origin` here.
            let added = self.node(parent).children().find(|&c| {
                let c = self.node(c);
                c.origin() == Some(origin) && c.layer_id() == rep && *c.path() == inherit_path
            });
            if added.is_some() {
                return Ok(added);
            }
        }

        // A class nested with a prim above the arc would contain that prim, or
        // be contained by it, without end. The arc is dropped and the rest of
        // the prim still composes.
        if self.refuse_class_cycle(parent, origin, arc, (parent_stack, rep), &inherit_path) {
            return Ok(None);
        }

        // Specializes need the inert-placeholder / copy-to-root structure (C++
        // `_AddClassBasedArc`). Unless the parent is the local root at the top
        // level — in which case a contributing specialize is added directly
        // below — add an inert placeholder where the arc is authored; at the
        // top level copy it under the root immediately (a sub-build defers that
        // to the `EvalImpliedSpecializes` task run after its graph is grafted).
        let placeholder = arc == ArcType::Specialize && (parent != self.output.local_root() || self.frame.is_some());
        let source = self.node(origin);
        let same_as_origin = implied && source.layer_id() == rep && *source.path() == inherit_path;
        let contributes = !placeholder && inherit_path != *self.node(parent).path() && !same_as_origin;
        // A contributing class arc skips a duplicate site; an inert placeholder
        // (mapping unchanged) is kept to keep propagating. The skip also
        // carries in from a parent frame (C++ `_AddArc`'s
        // `|= previousFrame->skipDuplicateNodes`).
        let skip = contributes || self.frame_skip();
        if skip && self.find_duplicate(parent_stack, &inherit_path) {
            return Ok(None);
        }

        // A sub-root class needs the opinions above it: compose the target as
        // its own ancestral sub-index and graft it under the parent.
        if contributes && !inherit_path.is_root_prim() {
            let grafted = self
                .compose_and_graft(
                    &inherit_path,
                    parent_stack,
                    skip,
                    parent,
                    arc,
                    inherit_map,
                    origin,
                    arc_num,
                    None,
                    if implied {
                        NodeFlags::IMPLIED_CLASS
                    } else {
                        NodeFlags::empty()
                    },
                    false,
                )?
                .node;
            return Ok(grafted);
        }

        let first_spec = first_spec_layer(self.inputs.stack, parent_stack, &inherit_path);
        let mut desc = NodeDesc::new(parent_stack, rep, inherit_path, arc, inherit_map);
        desc.origin = Some(origin);
        desc.sibling_num_at_origin = arc_num;
        desc.set_first_spec(first_spec);
        if arc == ArcType::Specialize {
            desc.flags |= NodeFlags::HAS_SPECIALIZES;
        }
        if implied {
            desc.flags |= NodeFlags::IMPLIED_CLASS;
        }
        // A redundant arc (mapping the site unchanged, or onto its origin's) is
        // kept to propagate but contributes no opinions, its own or an
        // ancestor's (C++ `_AddArc`).
        if !contributes {
            desc.flags |= NodeFlags::INERT;
            desc.restriction_depth = 1;
        }
        let new_node = self.add_arc(parent, desc);
        if placeholder {
            if self.frame.is_some() || self.is_relocates_placeholder_implied_arc(new_node) {
                return Ok(Some(new_node));
            }
            let propagated = self.propagate_node_to_root(new_node)?;
            // A node propagated earlier (whose origin is not this placeholder)
            // leaves the placeholder's classes to be implied upward by its own
            // tasks.
            if matches!(propagated, Some(p) if self.node(p).origin() != Some(new_node)) {
                let start = self.find_starting_node_for_implied_classes(new_node);
                self.enqueue_implied(start);
            }
            return Ok(propagated);
        }
        self.add_tasks_for_node(new_node);
        Ok(Some(new_node))
    }

    /// Propagates `node`'s class-based children one level up to its parent (C++
    /// `_EvalImpliedClasses`): the queue repeats this, carrying a class brought
    /// in through a reference up the arc chain into the referencing namespace.
    pub(super) fn eval_implied_classes(&mut self, node: NodeId) -> BuildResult<()> {
        let Some(parent) = self.node(node).parent() else {
            return Ok(());
        };
        // The local root stands in for C++'s parentless root node (whose
        // `_EvalImpliedClasses` early-returns). Its only parent is the
        // synthetic inert tree root, which is not a composition site, so
        // classes must not be propagated up into it.
        if parent == self.output.root() {
            return Ok(());
        }
        if !self.has_class_based_child(node) {
            return Ok(());
        }
        // The map to the parent gets the root identity so a root class still
        // maps across a restricted (reference) arc domain.
        let transfer = self.node(node).map_to_parent().with_root_identity();
        self.eval_implied_class_tree(parent, node, &transfer, true)
    }

    /// Propagates the class hierarchy under `src` to `dest`, conjugating each
    /// class arc through `transfer` (C++ `_EvalImpliedClassTree`).
    fn eval_implied_class_tree(
        &mut self,
        dest: NodeId,
        src: NodeId,
        transfer: &MapFunction,
        start_of_tree: bool,
    ) -> BuildResult<()> {
        // Implied classes are not propagated onto a relocate node (its class
        // children are only placeholders); instead they go directly to the
        // relocate node's parent. A relocate maps by the identity, so the
        // transfer function carries over (C++ `_EvalImpliedClassTree`'s
        // relocate branch). The relocate node still needs its own ancestral
        // class hierarchies propagated, so re-enqueue `EvalImpliedClasses` on
        // it.
        if self.node(dest).arc() == ArcType::Relocate {
            if let Some(dest_parent) = self.node(dest).parent() {
                self.eval_implied_class_tree(dest_parent, src, transfer, start_of_tree)?;
            }
            self.enqueue_implied(dest);
            return Ok(());
        }

        let src_is_class = is_class_based_arc(self.node(src).arc());
        let src_depth = self.output.depth_below_introduction(src);
        // A specializes node keeps its children on the copy under the root, so
        // iterate those (C++ `_EvalImpliedClassTree` reads the propagated
        // node's children when `srcNode` is a specializes node).
        let src_owner = self.output.get_propagated_specializes_node(src).unwrap_or(src);
        let src_children = self.node(src_owner).children().collect::<Vec<_>>();

        for child in src_children {
            let c = self.node(child);
            if !is_class_based_arc(c.arc()) {
                continue;
            }
            // Skip the arc that continues an ancestral class chain rather than
            // a true namespace child: it must not be implied directly to dest.
            if start_of_tree && src_is_class && src_depth == self.output.depth_below_introduction(child) {
                continue;
            }

            // Reuse the implied node already propagated for this child, else
            // add it; either may be absent (no appropriate site to inherit).
            let dest_child = if let Some(existing) = self.find_implied_child(dest, child) {
                Some(existing)
            } else if let Some(path) = determine_inherit_path(self.node(dest).path(), c.path(), transfer) {
                let map = transfer.implied_class(c.map_to_parent());
                self.add_class_based_arc(path, dest, child, map, c.sibling_num_at_origin(), c.arc())?
            } else {
                None
            };

            // Recurse into nested classes under the child.
            if let Some(dest_child) = dest_child
                && self.has_class_based_child(child)
            {
                // A specializes destination keeps its children on the copy
                // under the root, so recurse there (C++ invariant: only
                // propagated specializes nodes have children).
                let recurse_into = self
                    .output
                    .get_propagated_specializes_node(dest_child)
                    .unwrap_or(dest_child);
                self.eval_implied_class_tree(recurse_into, child, transfer, false)?;
            }
        }
        Ok(())
    }

    /// Finds the node where implied-class propagation for class-based node `n`
    /// should start, so the whole class hierarchy propagates as a unit (C++
    /// `_FindStartingNodeForImpliedClasses`).
    pub(super) fn find_starting_node_for_implied_classes(&self, n: NodeId) -> NodeId {
        let mut start = n;
        while is_class_based_arc(self.node(start).arc()) {
            let (instance, class) = self.output.starting_node_of_class_hierarchy(start);
            start = instance;
            if is_class_based_arc(self.node(instance).arc()) {
                let ancestral = self.output.path_at_introduction(instance);
                if self.node(class).path().has_prefix(&ancestral) {
                    break;
                }
            }
        }
        start
    }

    /// Returns an existing child of `parent` that already represents the arc
    /// being added. Reached only from the class-based arc adds, so a variant
    /// arc — whose map is the shared identity — never dedups through here.
    ///
    /// Normally a child matches by site `(rep_layer, path)` (C++
    /// `_FindMatchingChild`). Under a relocate parent the site is not
    /// meaningful (implied classes beneath a relocate source map identically),
    /// so a child matches by arc type, map-to-parent, and its origin's depth
    /// below introduction instead (C++ `_AddClassBasedArc`'s
    /// `findMatchingChild` relocate branch) — keeping two classes inherited by
    /// the same relocated prim from collapsing into one.
    ///
    /// The local root of a sub-index becomes the node of the arc the sub-index
    /// is built for, so that arc decides for it.
    fn find_matching_child(
        &self,
        parent: NodeId,
        rep_layer: LayerId,
        path: &Path,
        arc: ArcType,
        map: &MapFunction,
        origin: NodeId,
    ) -> Option<NodeId> {
        let parent_arc = self.above(parent).next().and_then(|(_, arc)| arc);
        let parent_is_relocate = parent_arc == Some(ArcType::Relocate);
        let origin_depth = self.output.depth_below_introduction(origin);
        self.node(parent).children().find(|&c| {
            let cn = self.node(c);
            if parent_is_relocate {
                cn.arc() == arc
                    && cn.map_to_parent() == map
                    && cn.origin().map(|o| self.output.depth_below_introduction(o)) == Some(origin_depth)
            } else {
                cn.layer_id() == rep_layer && cn.path() == path
            }
        })
    }

    /// Marks `root` and every node beneath it inert, each restricted at its own
    /// depth unless it already is (C++ `_InertSubtree`).
    fn inert_subtree(&mut self, root: NodeId) {
        for id in self.subtree_nodes(root) {
            self.output.set_inert(id);
        }
    }

    /// Returns the child of `dest` already propagated for the implied class
    /// `src_child`, identified by its origin (C++ `_EvalImpliedClassTree`'s
    /// origin dedup). A propagated specializes node for `src_child` is skipped:
    /// it is the copy made for strength ordering, not a previously-implied
    /// node, so treating it as one would drop valid implied opinions.
    fn find_implied_child(&self, dest: NodeId, src_child: NodeId) -> Option<NodeId> {
        self.node(dest)
            .children()
            .find(|&c| self.node(c).origin() == Some(src_child) && !self.output.is_propagated_specializes(c))
    }

    /// Whether `node` has any class-based (inherit/specialize) child (C++
    /// `_HasClassBasedChild`). A specializes node keeps its children on the
    /// copy under the root, so that copy is checked instead.
    pub(super) fn has_class_based_child(&self, node: NodeId) -> bool {
        let target = self.output.get_propagated_specializes_node(node).unwrap_or(node);
        self.node(target)
            .children()
            .any(|c| is_class_based_arc(self.node(c).arc()))
    }

    /// Whether `node` or any node in its subtree is a specializes node (C++
    /// `_HasSpecializesChildInSubtree`).
    // TODO(perf): re-walks the subtree on every `add_implied_tasks_for_node`; a
    // node high in the tree is re-scanned as composition grows. Could track a
    // "has specialize below" flag incrementally instead.
    pub(super) fn has_specialize_in_subtree(&self, node: NodeId) -> bool {
        let mut stack = vec![node];
        while let Some(id) = stack.pop() {
            if self.node(id).arc() == ArcType::Specialize {
                return true;
            }
            stack.extend(self.node(id).children());
        }
        false
    }

    /// Whether `node` is only a placeholder implied under a relocate node (C++
    /// `_IsRelocatesPlaceholderImpliedArc`): its parent is a relocate at the
    /// same site and is not its origin. Such placeholders are not valid opinion
    /// sources, so specializes propagation skips them.
    fn is_relocates_placeholder_implied_arc(&self, node: NodeId) -> bool {
        let n = self.node(node);
        let Some(parent) = n.parent() else {
            return false;
        };
        n.origin() != Some(parent)
            && self.node(parent).arc() == ArcType::Relocate
            && self.node(parent).layer_id() == n.layer_id()
            && self.node(parent).path() == n.path()
    }

    /// Copies a specializes node under the local root for strength ordering
    /// (C++ `_PropagateNodeToRoot`). The copy carries the source's map to it,
    /// site, sibling number, and the source as its origin, so it is recognised
    /// as a propagated specializes node. A sub-root target is composed with its
    /// ancestral opinions and grafted; a root-prim target is added directly.
    /// Returns the existing or new node, or `None` when a duplicate site is
    /// skipped.
    fn propagate_node_to_root(&mut self, src: NodeId) -> BuildResult<Option<NodeId>> {
        let root = self.output.local_root();
        if !root.is_valid() {
            return Ok(None);
        }
        let map = self.node(src).map_to_root().clone();
        let (src_stack, rep) = self.node_site(src);
        let src_path = self.node(src).path().clone();
        let sibling = self.node(src).sibling_num_at_origin();

        if let Some(existing) = self.find_matching_child(root, rep, &src_path, ArcType::Specialize, &map, src) {
            return Ok(Some(existing));
        }
        if self.refuse_class_cycle(root, src, ArcType::Specialize, (src_stack, rep), &src_path) {
            return Ok(None);
        }
        // C++ `_AddArc` with `skipDuplicateNodes`: a site already reached by
        // another path is not copied again (the inert placeholder at `src` is
        // skipped by `node_using_site`, so it is not its own duplicate).
        if self.find_duplicate(src_stack, &src_path) {
            return Ok(None);
        }

        // A sub-root specialize target needs the opinions above it (C++
        // `includeAncestralOpinions = !IsRootPrimPath`).
        if !src_path.is_root_prim() {
            return Ok(self
                .compose_and_graft(
                    &src_path,
                    src_stack,
                    true,
                    root,
                    ArcType::Specialize,
                    map,
                    src,
                    sibling,
                    None,
                    NodeFlags::empty(),
                    true,
                )?
                .node);
        }

        let first_spec = first_spec_layer(self.inputs.stack, src_stack, &src_path);
        let mut desc = NodeDesc::new(src_stack, rep, src_path, ArcType::Specialize, map);
        desc.origin = Some(src);
        desc.sibling_num_at_origin = sibling;
        desc.set_first_spec(first_spec);
        desc.flags = NodeFlags::HAS_SPECIALIZES;
        // The copy is as direct as the node it copies (C++ `_AddArc` with
        // `copyAncestorFlagFromOrigin`).
        desc.flags
            .set(NodeFlags::TRANSITIVE_DIRECT, self.node(src).is_transitive_direct());
        let new_node = self.output.add_child(root, desc);
        self.add_tasks_for_node(new_node);
        Ok(Some(new_node))
    }

    /// Copies every specializes node in a grafted subtree under the root (C++
    /// `_EvalImpliedSpecializes`). A no-op at the root node, which has no
    /// parent.
    pub(super) fn eval_implied_specializes(&mut self, node: NodeId) -> BuildResult<()> {
        if self.node(node).parent().is_none() {
            return Ok(());
        }
        self.find_specializes_to_propagate_to_root(node)
    }

    /// Walks the subtree under `node`, copying each specializes node to the
    /// root (C++ `_FindSpecializesToPropagateToRoot`).
    fn find_specializes_to_propagate_to_root(&mut self, node: NodeId) -> BuildResult<()> {
        if self.is_relocates_placeholder_implied_arc(node) {
            return Ok(());
        }
        if self.node(node).arc() == ArcType::Specialize {
            self.propagate_node_to_root(node)?;
        }
        let children = self.node(node).children().collect::<Vec<_>>();
        for child in children {
            self.find_specializes_to_propagate_to_root(child)?;
        }
        Ok(())
    }
}

/// The nearest namespace ancestor of `path` (inclusive) whose final component
/// is a variant selection, or `None` if there is none (C++
/// `_FindContainingVariantSelection`).
fn find_containing_variant_selection(path: &Path) -> Option<Path> {
    path.ancestors().find(Path::is_variant_selection)
}

/// Maps the class site `source` across `transfer` to the site an implied class
/// arc from `dest_parent` inherits (C++ `_DetermineInheritPath`), returning
/// `None` when `source` is outside the transfer's domain, or the transfer
/// brings another path to the one it would map to.
///
/// Variant selections address opinion storage in a layer but are not part of
/// composed namespace, so they must never appear in mapping-function paths. The
/// class path is stripped of them before it maps. A mapped path beneath the
/// prim of the nearest selection containing `dest_parent` takes that selection.
fn determine_inherit_path(dest_parent: &Path, source: &Path, transfer: &MapFunction) -> Option<Path> {
    let mapped = transfer.translate_to_target(source)?;
    if !dest_parent.has_variant_selection() {
        return Some(mapped);
    }
    let var_path = find_containing_variant_selection(dest_parent)?;
    Some(
        mapped
            .replace_prefix(&var_path.strip_variant_selections(), &var_path)
            .unwrap_or(mapped),
    )
}

#[cfg(test)]
mod tests {
    use super::super::tests::{build, multi_stack, stack};
    use super::*;

    #[test]
    fn local_inherit_composed() {
        let mut s =
            stack("#usda 1.0\nclass \"C\" { custom double x = 1 }\ndef \"World\" (\n    inherits = </C>\n) {\n}\n");
        let graph = build(&mut s, "/World").expect("a local inherit to a root class is composed");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Inherit && n.path().as_str() == "/C" && n.has_specs()),
            "the inherit arc to /C contributes the class opinion"
        );
    }

    /// A local specializes arc to a root class composes as a globally-weak
    /// `Specialize` node copied under the local root (C++
    /// `_PropagateNodeToRoot`), after every other opinion in the strength
    /// order.
    #[test]
    fn local_specialize_composed() {
        let mut s =
            stack("#usda 1.0\nclass \"C\" { custom double x = 1 }\ndef \"World\" (\n    specializes = </C>\n) {\n}\n");
        let graph = build(&mut s, "/World").expect("a local specialize to a root class is composed");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Specialize && n.path().as_str() == "/C" && n.has_specs() && !n.is_inert()),
            "the specialize arc to /C contributes the class opinion"
        );
        // The specialize node is globally weak: it sorts last in strength
        // order.
        let order: Vec<ArcType> = graph.strength_order().iter().map(|&id| graph.node(id).arc()).collect();
        assert_eq!(
            order.last(),
            Some(&ArcType::Specialize),
            "the specialize opinion is weakest, got {order:?}"
        );
    }

    #[test]
    fn subroot_inherit_composed() {
        // A class nested under another prim composes through the ancestral
        // sub-index build (C++ `includeAncestralOpinions`).
        let mut s = stack(
            "#usda 1.0\ndef \"Scope\" {\n  class \"C\" { custom double x = 1 }\n}\ndef \"World\" (\n    inherits = </Scope/C>\n) {\n}\n",
        );
        let graph = build(&mut s, "/World").expect("a sub-root class inherit is composed");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Inherit && n.path().as_str() == "/Scope/C" && n.has_specs()),
            "the sub-root inherit arc to /Scope/C contributes the class opinion"
        );
    }

    /// A class brought in through a reference is mirrored into the referencing
    /// namespace as an implied class node, so an outer opinion on the class
    /// contributes (C++ `_EvalImpliedClassTree`).
    #[test]
    fn implied_class_from_reference() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Model\" (\n    references = @ref.usd@</Model>\n) {}\nclass \"Class\" { custom double x = 1 }\n",
            ),
            (
                "ref.usd",
                "#usda 1.0\ndef \"Model\" (\n    inherits = </Class>\n) {}\nclass \"Class\" {}\n",
            ),
        ]);
        let graph = build(&mut s, "/Model").expect("reference + class is composed by the indexer");
        // The referenced class node, plus the implied class node in root.usd.
        let class_layers: Vec<LayerId> = graph
            .nodes()
            .filter(|n| n.arc() == ArcType::Inherit && n.path().as_str() == "/Class")
            .map(|n| n.layer_id())
            .collect();
        let root_id = s.id_of("root.usd").expect("root.usd present");
        let ref_id = s.id_of("ref.usd").expect("ref.usd present");
        assert!(
            class_layers.contains(&root_id) && class_layers.contains(&ref_id),
            "the class is composed in both the referenced and referencing layers, got {class_layers:?}"
        );
    }
}
