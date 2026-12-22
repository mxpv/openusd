//! Class-based arcs (C++ `primIndex.cpp`'s `_EvalNodeInherits`,
//! `_EvalNodeSpecializes` and `_AddClassBasedArc`), implied classes
//! (`_EvalImpliedClasses`) and the propagation of specializes to the root
//! (`_EvalImpliedSpecializes`, `_PropagateNodeToRoot`).

use crate::sdf::Path;
use crate::sdf::schema::FieldKey;

use crate::pcp::compose_site::compose_arc_list_in;
use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::mapping::MapFunction;
use crate::pcp::prim_graph::{ArcType, NodeDesc, NodeFlags, NodeId, is_class_based_arc};
use crate::pcp::prim_index::first_spec_layer;
use crate::pcp::{CompositionDiagnostic, LayerId};

use super::{BuildResult, Indexer, determine_inherit_path};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Composes the class-based arcs (inherits or specializes) authored at
    /// `node`'s site, one node per arc (C++ `_EvalNodeInherits` /
    /// `_EvalNodeSpecializes` → `_AddClassBasedArcs`). `field` selects the arc
    /// list ([`FieldKey::InheritPaths`] or [`FieldKey::Specializes`]) and `arc`
    /// the arc type; [`add_class_based_arc`](Self::add_class_based_arc) routes
    /// a specializes through the inert-placeholder / copy-to-root path.
    pub(super) fn eval_class_arcs(&mut self, node: NodeId, field: FieldKey, arc: ArcType) -> BuildResult<()> {
        // An inert node (a non-contributing implied placeholder) authors
        // nothing.
        if self.node(node).is_inert() {
            return Ok(());
        }
        let arcs = compose_arc_list_in::<Path>(&[self.node(node)], field, self.inputs.stack)?;
        let node_path = self.node(node).path().clone();
        let node_ambient = self.node(node).layer_stack_id();
        for (arc_num, class_path) in arcs.iter().enumerate() {
            let resolved = node_path.make_absolute(class_path);
            // A class arc must target a prim, not a variant selection. A target
            // that resolves to a variant-selection path is left uncomposed (the
            // strip/re-add of selections is future work, see
            // `add_class_based_arc`).
            if resolved.is_variant_selection() {
                continue;
            }
            // Inheriting/specializing a prim that is itself a relocation source
            // — or a child of one — is prohibited (salted earth, C++
            // `PcpErrorArcToProhibitedChild`): the source is empty after
            // relocation, so the arc is dropped and reported.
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
                continue;
            }
            // The class-arc map sends the class to the instance; every other
            // path (notably root classes) maps through the added root identity.
            // Both endpoints strip variant selections — a relative inherit
            // authored inside a variant resolves to a qualified class path —
            // since selections never enter mapping functions (C++
            // `_CreateMapExpressionForArc`); the class node's qualified storage
            // site is re-derived from the map by `determine_inherit_path`.
            let class_map = self
                .fold_relocates_into(
                    MapFunction::from_pair(
                        resolved.strip_variant_selections(),
                        node_path.strip_variant_selections(),
                    ),
                    node,
                )
                .with_root_identity();
            self.add_class_based_arc(node, node, class_map, arc_num as u16, None, arc, false)?;
        }
        Ok(())
    }

    /// Adds a single class-based arc under `parent` (C++ `_AddClassBasedArc`),
    /// returning the new or existing node. The arc may be a directly-authored
    /// inherit or an implied class propagated from `origin` in another subtree.
    ///
    /// A sub-root class target is composed as its own ancestral sub-index
    /// (`includeAncestralOpinions`) and grafted under `parent`; a class reached
    /// both directly and through an ancestral reference grafts once thanks to
    /// duplicate-node skipping (C++ `skipDuplicateNodes`).
    #[allow(clippy::too_many_arguments)]
    fn add_class_based_arc(
        &mut self,
        parent: NodeId,
        origin: NodeId,
        inherit_map: MapFunction,
        arc_num: u16,
        ignore_if_same_as_site: Option<(LayerId, Path)>,
        arc: ArcType,
        implied: bool,
    ) -> BuildResult<Option<NodeId>> {
        let parent_path = self.node(parent).path().clone();
        // Map the parent site back across the arc to find the site to inherit.
        // An empty result means there is no appropriate site (the parent is
        // outside the arc's co-domain); that is not an error, just no node.
        let Some(inherit_path) = determine_inherit_path(&parent_path, &inherit_map) else {
            return Ok(None);
        };

        let (parent_stack, rep) = self.node_site(parent);

        // A class arc whose target is nested with an ancestor node's site — in
        // the same layer stack, the target path being a prefix of, or prefixed
        // by, that site — is a composition cycle: the inheriting prim would
        // contain, or be contained by, what it inherits, so following the arc
        // re-introduces the same prim forever (the self- and co-recursive
        // inherits in `ErrorArcCycle`). Record the cycle and drop the arc; the
        // rest of the prim still composes (C++ `_CheckForCycle` /
        // `_HasAncestorCycle`). Only directly-authored arcs are checked: an
        // implied class arc is a propagated copy of one already vetted where it
        // was authored, and propagation deliberately lands it at nested
        // namespace sites (the spooky / symmetric-rig inherits), which the
        // cycle test would otherwise reject (C++ excludes implied class-based
        // arcs under relocates from the check).
        if !implied && self.class_arc_is_cycle(parent, parent_stack, &inherit_path) {
            self.hit_cycle = true;
            self.errors.report(CompositionDiagnostic::ArcCycle(self.cycle_error(
                parent,
                arc,
                rep,
                inherit_path,
            )));
            return Ok(None);
        }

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
        }

        // Specializes need the inert-placeholder / copy-to-root structure (C++
        // `_AddClassBasedArc`). Unless the parent is the local root at the top
        // level — in which case a contributing specialize is added directly
        // below — add an inert placeholder where the arc is authored; at the
        // top level copy it under the root immediately (a sub-build defers that
        // to the `EvalImpliedSpecializes` task run after its graph is grafted).
        if arc == ArcType::Specialize {
            let add_placeholder = parent != self.output.local_root() || self.frame.is_some();
            if add_placeholder {
                let first_spec = first_spec_layer(self.inputs.stack, parent_stack, &inherit_path);
                let has_specs = first_spec.is_some();
                let mut desc = NodeDesc::new(parent_stack, rep, inherit_path, arc, inherit_map);
                desc.origin = Some(origin);
                desc.sibling_num_at_origin = arc_num;
                desc.has_specs = has_specs;
                desc.spec_from = first_spec.unwrap_or(0);
                desc.flags = NodeFlags::HAS_SPECIALIZES | NodeFlags::INERT;
                if implied {
                    desc.flags |= NodeFlags::IMPLIED_CLASS;
                }
                let placeholder = self.add_arc(parent, desc);
                // An implied placeholder still seeds the
                // implied-class/specializes propagation its own arc triggers,
                // the same way the contributing path below does through
                // `add_tasks_for_node`. Without it the chain stops here: a
                // specializes authored in a variant under an outer
                // `/A specializes /_class_` would never imply
                // `/A/defaultImplementation` across that outer arc.
                if implied {
                    self.add_implied_tasks_for_node(placeholder);
                }
                if self.frame.is_none() && !self.is_relocates_placeholder_implied_arc(placeholder) {
                    let propagated = self.propagate_node_to_root(placeholder)?;
                    // A pre-existing propagated node (whose origin is not this
                    // placeholder) still needs the placeholder's classes
                    // implied upward, which its own propagation would otherwise
                    // skip.
                    if matches!(propagated, Some(p) if self.node(p).origin() != Some(placeholder)) {
                        self.enqueue_implied(placeholder);
                    }
                    return Ok(propagated);
                }
                return Ok(Some(placeholder));
            }
        }

        let same_as_ignore = ignore_if_same_as_site
            .as_ref()
            .is_some_and(|(li, p)| *li == rep && *p == inherit_path);
        let direct_should = inherit_path != parent_path && !same_as_ignore;
        // A contributing class arc skips a duplicate site; an inert placeholder
        // (mapping unchanged) is kept to keep propagating. The skip also
        // carries in from a parent frame (C++ `_AddArc`'s
        // `|= previousFrame->skip`).
        let skip = direct_should || self.frame_skip();
        if skip && self.find_duplicate(parent_stack, &inherit_path) {
            return Ok(None);
        }

        // A sub-root class needs the opinions above it: compose the target as
        // its own ancestral sub-index and graft it under the parent.
        if direct_should && !inherit_path.is_root_prim() {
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
        let has_specs = first_spec.is_some();
        let mut desc = NodeDesc::new(parent_stack, rep, inherit_path, arc, inherit_map);
        desc.origin = Some(origin);
        desc.sibling_num_at_origin = arc_num;
        desc.has_specs = has_specs;
        desc.spec_from = first_spec.unwrap_or(0);
        if arc == ArcType::Specialize {
            desc.flags |= NodeFlags::HAS_SPECIALIZES;
        }
        if implied {
            desc.flags |= NodeFlags::IMPLIED_CLASS;
        }
        // A redundant arc (mapping the site unchanged, or onto the ignored
        // site) is kept to propagate but contributes no opinions.
        if !direct_should {
            desc.flags |= NodeFlags::INERT;
        }
        let new_node = self.add_arc(parent, desc);
        // A target authoring no spec is culled like an empty reference/payload
        // target, so a later inert spec at the site rebuilds rather than
        // flipping `has_specs` in place. The node still drives implied-class
        // propagation through the tasks below, so the cull only adds the flag.
        if !has_specs {
            self.cull_empty(new_node);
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
        // relocate node's parent, with the relocate's map folded into the
        // transfer function (C++ `_EvalImpliedClassTree`'s relocate branch).
        // The relocate node still needs its own ancestral class hierarchies
        // propagated, so re-enqueue `EvalImpliedClasses` on it.
        if self.node(dest).arc() == ArcType::Relocate {
            if let Some(dest_parent) = self.node(dest).parent() {
                let new_transfer = self
                    .node(dest)
                    .map_to_parent()
                    .clone()
                    .with_root_identity()
                    .compose(transfer);
                self.eval_implied_class_tree(dest_parent, src, &new_transfer, start_of_tree)?;
            }
            self.enqueue_implied(dest);
            return Ok(());
        }

        let src_is_class = is_class_based_arc(self.node(src).arc());
        let src_depth = self.output.depth_below_introduction(src);
        // Crossing a sub-root arc (a reference/payload to a non-root prim)
        // collapses depth: the transfer maps the deep target (`/Set/Model`) to
        // the referencing prim, but a class the seed deepened keeps its map at
        // the introduction level (`/Inherit → /Set`). For such an arc, align
        // each class child's map to its node's true depth
        // (`/Inherit/Model → /Set/Model`) so the conjugation lands the implied
        // node at the deepened class site instead of the arc's own prim (see
        // `MapFunction::deepen_to`). A depth-preserving root reference
        // (`/CharRig → /Char`) needs no deepening — and deepening there would
        // shrink the implied class map's domain and break ancestral
        // variant-selection lookups. Only a reference/payload collapses depth
        // this way; crossing an inherit or specialize keeps the class at its
        // namespace level.
        let crosses_subroot_ref = matches!(self.node(src).arc(), ArcType::Reference | ArcType::Payload)
            && !self.node(src).path().is_root_prim();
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

            let child_arc = c.arc();
            let child_map = if crosses_subroot_ref {
                c.map_to_parent().deepen_to(c.path())
            } else {
                c.map_to_parent().clone()
            };
            let child_site = (c.layer_id(), c.path().clone());
            let sibling = c.sibling_num_at_origin();
            // A reference or inherit moves both the class and its instance, so
            // the class arc conjugates through the transfer. A relocate moves
            // only the instance — the class keeps its pre-relocation path — so
            // the transfer post-composes onto the class arc's target instead,
            // preserving a relocated leaf (e.g. `Seg2 -> Knee`) on the instance
            // while the class stays `Seg2`. The relocation's own
            // `source -> target` pair is not a class-to-instance mapping, so it
            // is dropped (it would otherwise alias the instance and make the
            // inherit-path lookup ambiguous).
            let dest_class_func = if self.node(src).arc() == ArcType::Relocate {
                transfer.compose(&child_map).dropping_source(self.node(src).path())
            } else {
                transfer.implied_class(&child_map)
            };

            // Reuse the implied node already propagated for this child, else
            // add it; either may be absent (no appropriate site to inherit).
            let dest_child = match self.find_implied_child(dest, child) {
                Some(existing) => Some(existing),
                None => self.add_class_based_arc(
                    dest,
                    child,
                    dest_class_func.clone(),
                    sibling,
                    Some(child_site),
                    child_arc,
                    true,
                )?,
            };

            // Recurse into nested classes under the child.
            if let Some(dest_child) = dest_child
                && self.has_class_based_child(child)
            {
                let child_transfer = dest_class_func.inverse().compose(&transfer.compose(&child_map));
                // A specializes destination keeps its children on the copy
                // under the root, so recurse there (C++ invariant: only
                // propagated specializes nodes have children).
                let recurse_into = self
                    .output
                    .get_propagated_specializes_node(dest_child)
                    .unwrap_or(dest_child);
                self.eval_implied_class_tree(recurse_into, child, &child_transfer, false)?;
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
    /// A relocate-source sub-index's own local root counts as a relocate
    /// parent: once grafted it becomes the relocate node, and the relocation
    /// folded into its arcs makes two distinct classes map to the same site
    /// there.
    fn find_matching_child(
        &self,
        parent: NodeId,
        rep_layer: LayerId,
        path: &Path,
        arc: ArcType,
        map: &MapFunction,
        origin: NodeId,
    ) -> Option<NodeId> {
        let parent_is_relocate = self.node(parent).arc() == ArcType::Relocate
            || (!self.root_contributes && parent == self.output.local_root());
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
            let node = self.node(id);
            if !node.is_inert() && node.restriction_depth() == 0 {
                let depth = node.path().element_count() as u16;
                self.output.set_restriction_depth(id, depth);
            }
            self.output.mark(id, NodeFlags::INERT);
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
    /// (C++ `_PropagateNodeToRoot`). The copy carries the source's map-to-root,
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
        let has_specs = first_spec.is_some();
        let mut desc = NodeDesc::new(src_stack, rep, src_path, ArcType::Specialize, map);
        desc.origin = Some(src);
        desc.sibling_num_at_origin = sibling;
        desc.has_specs = has_specs;
        desc.spec_from = first_spec.unwrap_or(0);
        desc.flags = NodeFlags::HAS_SPECIALIZES;
        // The copy is as direct as the node it copies (C++ `_AddArc` with
        // `copyAncestorFlagFromOrigin`).
        desc.flags
            .set(NodeFlags::TRANSITIVE_DIRECT, self.node(src).is_transitive_direct());
        let new_node = self.output.add_child(root, desc);
        // An empty specialize target is culled like an empty reference/payload
        // target so a later inert spec at the site rebuilds the index.
        if !has_specs {
            self.cull_empty(new_node);
        }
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

    /// Whether a class-based arc (inherit/specialize) to `(rep, path)` under
    /// `parent` closes a composition cycle (C++ `_CheckForCycle` /
    /// `_HasAncestorCycle`): walking the parent chain, an ancestor node in the
    /// same layer stack whose site is nested with `path` — its path a prefix
    /// of, or prefixed by, `path` — means the arc would re-introduce a prim
    /// that contains or is contained by the inheriting one. Variant arcs are
    /// not class-based and never reach here.
    fn class_arc_is_cycle(&self, parent: NodeId, layer_stack: LayerStackId, path: &Path) -> bool {
        let mut cur = parent;
        while cur.is_valid() {
            let n = self.node(cur);
            if n.layer_stack_id() == layer_stack && n.path().is_nested_with(path) {
                return true;
            }
            cur = n.parent().unwrap_or(NodeId::INVALID);
        }
        // Continue across parent frames: a class arc landing back on a frame's
        // build root inherits from an ancestor still under composition — the
        // cross-frame mutual-inherit cycle (e.g. `Child1` inherits `Child2`,
        // which inherits `Child1`, each composed as the other's sub-build).
        for (f, search) in self.frame_sites(path) {
            if search == f.root_path && f.graph.node_using_site(layer_stack, &search).is_some() {
                return true;
            }
        }
        false
    }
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
