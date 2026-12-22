//! Variant arcs (C++ `primIndex.cpp`'s `_EvalNodeVariantSets`,
//! `_EvalNodeAuthoredVariant`, `_EvalNodeFallbackVariant`,
//! `_ComposeVariantSelection` and `_AddVariantArc`), local and ancestral.

use std::collections::HashSet;

use crate::sdf::schema::{ChildrenKey, FieldKey};
use crate::sdf::{self, Path};
use crate::tf::Token;
use crate::vt::Value;

use crate::pcp::compose_site::evaluate_expression;
use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::mapping::MapFunction;
use crate::pcp::prim_graph::{ArcType, FallbackRead, NodeDesc, NodeFlags, NodeId, extend_reversed, is_class_based_arc};
use crate::pcp::prim_index::first_spec_layer;
use crate::pcp::{CompositionDiagnostic, ExpressionContext, VariantFallbackMap};

use super::{BuildResult, Indexer, Task, TaskKind, VariantTask};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Finds the variant sets authored at `node`'s own site and enqueues an
    /// authored-selection task for each (C++ `_EvalNodeVariantSets` →
    /// `_EvalVariantSetsAtSite`).
    pub(super) fn eval_node_variant_sets(&mut self, node: NodeId) -> BuildResult<()> {
        if !self.node_can_contribute_specs(node) {
            return Ok(());
        }
        let site_path = self.node(node).path().clone();
        self.eval_variant_sets_at_site(node, &site_path, false)
    }

    /// Finds the variant sets authored at `node`'s namespace ancestors and
    /// enqueues an ancestral authored-selection task for each (C++
    /// `_EvalNodeAncestralVariantSets`). Walks from the node's parent path up
    /// to the root, stopping at the first variant-selection path — variant sets
    /// above it were already handled when that selection was made.
    pub(super) fn eval_node_ancestral_variant_sets(&mut self, node: NodeId) -> BuildResult<()> {
        for p in self.node(node).path().strict_ancestors_below_root() {
            // A node restricted below this depth (a relocate source past its
            // own site) contributes no opinions here, so skip the set scan (C++
            // `_NodeCanContributeAncestralOpinions`).
            if self.node_can_contribute_ancestral(node, &p) {
                self.eval_variant_sets_at_site(node, &p, true)?;
            }
            if p.is_variant_selection() {
                break;
            }
        }
        Ok(())
    }

    /// Enqueues an authored-selection task for each variant set composed at
    /// `site_path` across `node`'s layer stack (C++ `_EvalVariantSetsAtSite`).
    /// The sets keep their declaration order, so a lower `vset_num` is
    /// stronger; `is_ancestral` selects the ancestral task band when the set
    /// sits above the node's own path.
    fn eval_variant_sets_at_site(&mut self, node: NodeId, site_path: &Path, is_ancestral: bool) -> BuildResult<()> {
        let sets = self.compose_variant_sets(node, site_path)?;
        let kind = if is_ancestral {
            TaskKind::EvalNodeAncestralVariantAuthored
        } else {
            TaskKind::EvalNodeVariantAuthored
        };
        for (vset_num, vset_name) in sets.into_iter().enumerate() {
            self.tasks.push(Task::variant(
                kind,
                node,
                VariantTask {
                    vset_path: site_path.clone(),
                    vset_name,
                    vset_num: vset_num as u16,
                },
            ));
        }
        Ok(())
    }

    /// Resolves the authored selection for a variant set and adds the variant
    /// arc, deferring to the fallback when none is authored (C++
    /// `_EvalNodeAuthoredVariant`). `is_ancestral` routes the selection through
    /// the ancestral variant arc and the ancestral fallback task.
    pub(super) fn eval_node_authored_variant(
        &mut self,
        node: NodeId,
        vt: &Option<VariantTask>,
        is_ancestral: bool,
    ) -> BuildResult<()> {
        let Some(vt) = vt else { return Ok(()) };
        if !self.node_can_contribute_variant(node, &vt.vset_path, is_ancestral) {
            return Ok(());
        }
        match self.compose_variant_selection(node, &vt.vset_path, &vt.vset_name)? {
            // An explicit empty selection chooses no variant, the same as no
            // authored selection — both defer to the fallback (C++ treats an
            // empty `vsel` as unauthored).
            Some(sel) if !sel.is_empty() => self.add_variant_arc(node, vt, &sel, is_ancestral)?,
            _ => {
                let kind = if is_ancestral {
                    TaskKind::EvalNodeAncestralVariantFallback
                } else {
                    TaskKind::EvalNodeVariantFallback
                };
                self.tasks.push(Task::variant(kind, node, vt.clone()));
            }
        }
        Ok(())
    }

    /// Selects the fallback variant for a set with no authored selection (C++
    /// `_EvalNodeFallbackVariant`). Adds the variant arc when a fallback
    /// applies, else enqueues a none-found placeholder for
    /// [`retry_variant_tasks`](Self::retry_variant_tasks).
    pub(super) fn eval_node_fallback_variant(
        &mut self,
        node: NodeId,
        vt: &Option<VariantTask>,
        is_ancestral: bool,
    ) -> BuildResult<()> {
        let Some(vt) = vt else { return Ok(()) };
        if !self.node_can_contribute_variant(node, &vt.vset_path, is_ancestral) {
            return Ok(());
        }
        // The set's variants, composed across `node`'s layer stack (C++
        // `PcpComposeSiteVariantSetOptions`). An invalid set name cannot
        // address variant storage, so its set holds none.
        let set = vt.vset_path.append_variant_selection(&vt.vset_name, "").ok();
        let options = match &set {
            Some(set) => self.compose_token_children(node, set, ChildrenKey::VariantChildren)?,
            None => Vec::new(),
        };
        // A configured fallback selects the first of its ordered options that
        // exists in the set. With no authored selection and no applicable
        // fallback the set stays unselected (C++ `_EvalNodeFallbackVariant`
        // enqueues a none-found placeholder); there is no implicit
        // first-variant default.
        let preferred = self.inputs.variant_fallbacks.get(&vt.vset_name);
        let rank = VariantFallbackMap::rank(preferred, &options);
        // A variant added ahead of the chosen one, or the chosen one removed,
        // changes the selection without touching a site the graph reads, so
        // the choice is this index's dependency. It is recorded at every
        // lookup, a retried one included: an earlier lookup's outcome decides
        // which selections later ones see.
        if let Some(set) = set.filter(|_| !preferred.is_empty()) {
            let stack = self.node(node).layer_stack_id();
            let read = FallbackRead {
                stack,
                set,
                chosen: rank,
            };
            self.output.non_site_deps_mut().fallbacks.push(read);
        }
        if let Some(sel) = rank.map(|at| preferred[at].clone()) {
            self.add_variant_arc(node, vt, &sel, is_ancestral)?;
        } else {
            let kind = if is_ancestral {
                TaskKind::EvalNodeAncestralVariantNoneFound
            } else {
                TaskKind::EvalNodeVariantNoneFound
            };
            self.tasks.push(Task::variant(kind, node, vt.clone()));
        }
        Ok(())
    }

    /// The selection for variant set `vset` (C++ `_ComposeVariantSelection`):
    /// the one an earlier task made, else the strongest authored. A selection
    /// authored on a stronger site (a referencing layer) overrides a weaker one
    /// (spec 12.2), but only among the sites that namespace-map to `vset_path`.
    /// For an ancestral variant set, the search is rooted at the strongest node
    /// the set path maps to, so an arc boundary that blocks the mapping also
    /// blocks stronger frames' selections from leaking in. An expression-valued
    /// opinion evaluates against the reading node's own stack variables; a
    /// failed one records [`CompositionDiagnostic::InvalidExpression`] and
    /// falls through to the next-weaker opinion (C++ skip semantics), while one
    /// evaluating to the expression-language `None` is the accepted empty
    /// selection, deferring to the fallback like an authored empty selection.
    /// Returns the selection, or `None` when none was made or is authored.
    fn compose_variant_selection(
        &mut self,
        origin: NodeId,
        vset_path: &Path,
        vset: &str,
    ) -> BuildResult<Option<String>> {
        // The strongest node the set path maps to, and the path in its
        // namespace (C++ `Pcp_TranslatePathFromNodeToRootOrClosestNode`).
        let (start, path_in_start) = self.translate_path_to_root_or_closest(origin, vset_path);
        if let Some(selection) = self.prior_variant_selection(start, &path_in_start, vset) {
            return Ok(Some(selection));
        }
        // The nodes are read as they are linked, a node before its children.
        // Each candidate's site is the set path mapped from `start` down the
        // arc chain to that candidate (C++
        // `_ComposeVariantSelectionAcrossNodes`), one arc's reverse map
        // (`map_target_to_source`) per step. A path that leaves an arc's
        // co-domain drops that node's whole subtree, as C++ `PruneChildren`
        // does, so an ancestral selection does not cross a reference boundary
        // that cannot map the set path. A node restricted from contributing at
        // the set path is not read but still passes the mapped path to its
        // children.
        let mut pending = vec![(start, path_in_start)];
        while let Some((n, site)) = pending.pop() {
            if let Some(selection) = self.node_variant_selection(n, &site, vset)? {
                return Ok(Some(selection));
            }
            let node = self.node(n);
            extend_reversed(
                &mut pending,
                node.children().filter_map(|child| {
                    let child_node = self.node(child);
                    // A leaf restricted at every prim path (inert with no
                    // recorded depth, or restricted at depth 1) neither holds
                    // an opinion nor passes a path on.
                    let restricted = match child_node.restriction_depth() {
                        0 => child_node.is_inert(),
                        depth => depth == 1,
                    };
                    if restricted && child_node.children().next().is_none() {
                        return None;
                    }
                    let in_child = child_node.map_to_parent().map_target_to_source(&site)?;
                    Some((child, in_child))
                }),
            );
        }
        Ok(None)
    }

    /// The selection an earlier task made for variant set `vset` of the prim at
    /// `path`, a path in the namespace of `start`: that of the first variant
    /// node beneath `start` that stands for it (C++
    /// `_FindPriorVariantSelection`). A selection a later variant authors does
    /// not change it.
    fn prior_variant_selection(&self, start: NodeId, path: &Path, vset: &str) -> Option<String> {
        let path = path.strip_variant_selections();
        let mut pending = vec![start];
        while let Some(n) = pending.pop() {
            let node = self.node(n);
            if node.arc() == ArcType::Variant && node.path().selects(vset) {
                let intro = self.output.path_at_introduction(n);
                if let Some((set, selection)) = intro.variant_selection()
                    && set == vset
                {
                    // A path that does not reach this node reaches none beneath
                    // it.
                    let Some(path) = self.path_beneath(start, n, &path) else {
                        continue;
                    };
                    if path == intro.nearest_prim_path() {
                        return Some(selection.to_owned());
                    }
                }
            }
            extend_reversed(&mut pending, node.children());
        }
        None
    }

    /// Maps `path` from the namespace of `start` to that of `n`, a node beneath
    /// it, or gives `None` where an arc between them does not map it.
    fn path_beneath(&self, start: NodeId, n: NodeId, path: &Path) -> Option<Path> {
        if n == start {
            return Some(path.clone());
        }
        let node = self.node(n);
        let in_parent = self.path_beneath(start, node.parent()?, path)?;
        node.map_to_parent().map_target_to_source(&in_parent)
    }

    /// The selection for variant set `vset` that `n` authors for the prim at
    /// `site`, a path in its namespace, from the strongest layer whose opinion
    /// evaluates (C++ `_ComposeVariantSelectionForNode`).
    fn node_variant_selection(&mut self, n: NodeId, site: &Path, vset: &str) -> BuildResult<Option<String>> {
        let stack = self.inputs.stack;
        let node = self.node(n);
        // The mapped path may carry an enclosing variant's `{set=sel}`
        // qualifier; the namespace path is its variant-free form.
        let path_in_node = site.strip_variant_selections();
        if !self.node_can_contribute_ancestral(n, &path_in_node) {
            return Ok(None);
        }
        // The storage site (C++ `_ComposeVariantSelectionAcrossNodes`'s
        // `info.sitePath`): a class or reference node reads its selection
        // at the namespace path. A variant node inserts the selections of
        // its path at introduction, so a selection authored inside one
        // variant (`/Ref{v1=a}` authoring `v2`) is read at the `{set=sel}`
        // site.
        let site = if node.arc() == ArcType::Variant {
            let intro = self.output.path_at_introduction(n);
            path_in_node
                .replace_prefix(&intro.strip_variant_selections(), &intro)
                .unwrap_or(path_in_node)
        } else {
            path_in_node
        };
        // The layers before the node's first spec hold no field at its own
        // site.
        let from = if site == *node.path() {
            if !node.has_specs() {
                return Ok(None);
            }
            usize::from(node.spec_from())
        } else {
            0
        };
        let node_stack = node.layer_stack_id();
        for &(layer, _) in stack.layer_stack(node_stack).iter().skip(from) {
            let value = stack
                .layer(layer)
                .data()
                .try_field(&site, FieldKey::VariantSelection.as_str())?;
            let Some(Value::VariantSelectionMap(map)) = value.as_deref() else {
                continue;
            };
            let Some(sel) = map.get(vset) else {
                continue;
            };
            // Evaluate against the reading node's own stack variables (C++
            // `PcpComposeSiteVariantSelection`); indexing time is the sole
            // diagnostic emitter. An accepted selection — including the
            // empty one an expression-language `None` yields, which defers
            // to the fallback — stops the search; only a failed evaluation
            // falls through to the next-weaker opinion, its read names
            // recorded all the same (a later edit to one can flip the
            // result).
            let mut used_vars = HashSet::new();
            let selection = evaluate_expression(
                sel,
                stack.stack_variables(node_stack),
                ExpressionContext::Variant,
                stack.identifier(layer),
                &site,
                Some(&mut self.errors),
                Some(&mut used_vars),
            )
            .into_selection();
            self.expr_var_deps.record(node_stack, used_vars);
            if let Some(selection) = selection {
                return Ok(Some(selection));
            }
        }
        Ok(None)
    }

    /// Translates `path` from `node`'s namespace up to the root node, or to the
    /// closest node where the translation last succeeded (C++
    /// `Pcp_TranslatePathFromNodeToRootOrClosestNode`). For an ancestral
    /// variant set, the mapping can fail at an arc boundary, marking the
    /// strongest site that could carry a relevant selection.
    fn translate_path_to_root_or_closest(&self, node: NodeId, path: &Path) -> (NodeId, Path) {
        let local_root = self.output.local_root();
        // Namespace mappings never include variant selections.
        let mut cur_path = path.strip_variant_selections();
        let mut cur_node = node;
        // Walk up one arc at a time via `map_to_parent`, resting at the first
        // arc whose domain does not contain the path (C++ walks the node chain
        // rather than jumping through the composed `map_to_root`). A shortcut
        // through `map_to_root` would follow its `(/, /)` catch-all straight to
        // the root and let a stronger frame's ancestral selection leak across a
        // reference boundary the per-arc maps actually block.
        while cur_node != local_root && cur_node != self.output.root() {
            let Some(in_parent) = self.node(cur_node).map_to_parent().map_source_to_target(&cur_path) else {
                break;
            };
            let Some(parent) = self.node(cur_node).parent() else {
                break;
            };
            cur_node = parent;
            cur_path = in_parent;
        }
        // Re-apply a variant selection the resting node carries at
        // introduction, so the storage site lookup hits the right `{set=sel}`
        // namespace.
        let intro = self.output.path_at_introduction(cur_node);
        let stripped = intro.strip_variant_selections();
        if intro != stripped
            && let Some(p) = cur_path.replace_prefix(&stripped, &intro)
        {
            cur_path = p;
        }
        (cur_node, cur_path)
    }

    /// Collects `root` and all its descendants (C++ `Pcp_GetSubtreeRange`).
    pub(super) fn subtree_nodes(&self, root: NodeId) -> Vec<NodeId> {
        let mut out = Vec::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            out.push(id);
            stack.extend(self.node(id).children());
        }
        out
    }

    /// Adds the selected variant `{vset=vsel}` site as a `Variant` arc node
    /// under `node` and re-enqueues its arc and nested-variant tasks (C++
    /// `_AddVariantArc` / `_AddAncestralVariantArc`). A variant that may bring
    /// in a selection has the pending fallback/none-found variant tasks retried
    /// as authored ([`retry_variant_tasks`](Self::retry_variant_tasks)).
    ///
    /// A local variant set selects at the node's own path; an ancestral one
    /// (`is_ancestral`) inserts the selection at `vt.vset_path` above the node,
    /// keeps the node's deeper path below it, and composes the result as a
    /// sub-index with ancestral opinions before grafting it.
    fn add_variant_arc(&mut self, node: NodeId, vt: &VariantTask, vsel: &str, is_ancestral: bool) -> BuildResult<()> {
        if is_ancestral {
            return self.add_ancestral_variant_arc(node, vt, vsel);
        }
        let n = self.node(node);
        let stack_id = n.layer_stack_id();
        let rep = n.layer_id();
        let site_path = n.path().clone();
        let Ok(var_path) = site_path.append_variant_selection(&vt.vset_name, vsel) else {
            self.errors.report(CompositionDiagnostic::InvalidVariantSelection {
                set: vt.vset_name.to_string(),
                selection: vsel.to_string(),
                site_path,
            });
            return Ok(());
        };
        let first_spec = first_spec_layer(self.inputs.stack, stack_id, &var_path);
        let has_specs = first_spec.is_some();
        // A variant does not remap the scenegraph namespace — it branches into
        // a different section of layer storage — so its map is the
        // whole-namespace identity (C++ `_AddVariantArc`). The `{vset=vsel}`
        // segment lives only in the node's site path; path translation strips
        // it before mapping and re-derives it from the node path where the
        // storage site is needed.
        let map = MapFunction::identity();
        let mut desc = NodeDesc::new(stack_id, rep, var_path.clone(), ArcType::Variant, map);
        desc.sibling_num_at_origin = vt.vset_num;
        desc.has_specs = has_specs;
        desc.spec_from = first_spec.unwrap_or(0);
        let new_node = self.add_arc(node, desc);
        // A selected variant whose `{vset=vsel}` site authors no spec is culled
        // like an empty reference/payload target so a later inert spec at the
        // site rebuilds the index.
        if !has_specs {
            self.cull_empty(new_node);
        }
        self.add_tasks_for_node(new_node);
        self.retry_variant_tasks(stack_id, &var_path);
        Ok(())
    }

    /// Inserts an ancestral variant selection at `vt.vset_path` with the node's
    /// deeper path below it and grafts it as a sub-index carrying ancestral
    /// opinions (C++ `_AddAncestralVariantArc`). The arc's namespace depth is
    /// the set path's prim-element count (C++
    /// `PcpNode_GetNonVariantPathElementCount(vsetPath)`), so the node's path
    /// at introduction is the `{set=sel}` site.
    fn add_ancestral_variant_arc(&mut self, node: NodeId, vt: &VariantTask, vsel: &str) -> BuildResult<()> {
        let n = self.node(node);
        let node_path = n.path().clone();
        let stack_id = n.layer_stack_id();
        let Ok(selected) = vt.vset_path.append_variant_selection(&vt.vset_name, vsel) else {
            self.errors.report(CompositionDiagnostic::InvalidVariantSelection {
                set: vt.vset_name.to_string(),
                selection: vsel.to_string(),
                site_path: vt.vset_path.clone(),
            });
            return Ok(());
        };
        let Some(var_path) = node_path.replace_prefix(&vt.vset_path, &selected) else {
            return Ok(());
        };
        // A variant arc's map is the whole-namespace identity (C++
        // `_AddAncestralVariantArc`); the `{vset=vsel}` segment lives only in
        // the node's site path.
        let map = MapFunction::identity();
        // Skip duplicate nodes when the variant descends from a class-based arc
        // introduced at this namespace level, matching the skip the class arc
        // set.
        let skip = self.variant_arc_skips_duplicates(node);
        // The grafted variant *root* site is not dup-checked by the sub-build
        // (that guards only the arcs composed inside it), so cull it here when
        // skipping: an implied class propagated across a variant arc reaches
        // the same `{set=sel}` target the direct class already grafted, and
        // grafting it again would duplicate that site (C++ `_AddArc`'s
        // `skipDuplicateNodes` covering the arc's own target node).
        if skip && self.find_duplicate(stack_id, &var_path) {
            return Ok(());
        }
        let grafted = self
            .compose_and_graft(
                &var_path,
                stack_id,
                skip,
                node,
                ArcType::Variant,
                map,
                node,
                vt.vset_num,
                Some(vt.vset_path.prim_element_count() as u16),
                NodeFlags::empty(),
                false,
            )?
            .node;
        // The tasks of sets deeper in namespace have not run yet, so what the
        // variant holds at the set's own level decides.
        if grafted.is_some() {
            self.retry_variant_tasks(stack_id, &selected);
        }
        Ok(())
    }

    /// Whether an ancestral variant arc added under `node` should skip
    /// duplicate nodes — true when `node` descends from a contributing
    /// class-based arc introduced at this namespace level (C++
    /// `_AddAncestralVariantArc`'s `skipDuplicateNodes` predicate).
    fn variant_arc_skips_duplicates(&self, node: NodeId) -> bool {
        let mut cur = node;
        loop {
            let n = self.node(cur);
            if is_class_based_arc(n.arc()) && !self.output.is_due_to_ancestor(cur) && !n.is_inert() {
                return true;
            }
            match n.parent() {
                Some(p) if p != self.output.root() => cur = p,
                _ => return false,
            }
        }
    }

    /// Whether the variant at `site` may bring a selection to a pending task:
    /// it authors one, or an arc to a prim that may (C++
    /// `_SiteMightIntroducePendingVariantSelections`). Without either, a set
    /// left to its fallback keeps it.
    fn may_introduce_selections(&self, stack: LayerStackId, site: &Path) -> bool {
        const FIELDS: [&str; 5] = [
            FieldKey::VariantSelection.as_str(),
            FieldKey::References.as_str(),
            FieldKey::InheritPaths.as_str(),
            FieldKey::Specializes.as_str(),
            FieldKey::Payload.as_str(),
        ];
        let graph = self.inputs.stack;
        let mut layers = graph.layer_stack(stack).iter();
        layers.any(|&(layer, _)| graph.layer(layer).data().field_mask(site, &FIELDS) != 0)
    }

    /// Promotes every pending fallback/none-found variant task back to authored
    /// (C++ `RetryVariantTasks`) where the newly selected variant at `site` may
    /// have introduced a selection those sets should now see.
    fn retry_variant_tasks(&mut self, stack: LayerStackId, site: &Path) {
        let retried = |kind| match kind {
            TaskKind::EvalNodeVariantFallback | TaskKind::EvalNodeVariantNoneFound => {
                Some(TaskKind::EvalNodeVariantAuthored)
            }
            TaskKind::EvalNodeAncestralVariantFallback | TaskKind::EvalNodeAncestralVariantNoneFound => {
                Some(TaskKind::EvalNodeAncestralVariantAuthored)
            }
            _ => None,
        };
        // The layers are read only where a task waits.
        if !self.tasks.iter().any(|task| retried(task.kind).is_some()) || !self.may_introduce_selections(stack, site) {
            return;
        }
        for task in &mut self.tasks {
            task.kind = retried(task.kind).unwrap_or(task.kind);
        }
    }

    /// Whether `node` may contribute a variant selection. A local variant set
    /// must be authored at the node's own contributing site; an ancestral set
    /// sits above the node at `vset_path`, gated by
    /// [`node_can_contribute_ancestral`](Self::node_can_contribute_ancestral).
    fn node_can_contribute_variant(&self, node: NodeId, vset_path: &Path, is_ancestral: bool) -> bool {
        if is_ancestral {
            self.node_can_contribute_ancestral(node, vset_path)
        } else {
            self.node_can_contribute_specs(node)
        }
    }

    /// The variant sets `path` declares across `node`'s layer stack: the
    /// `variantSetNames` list ops, composed (C++ `PcpComposeSiteVariantSets`).
    fn compose_variant_sets(&self, node: NodeId, path: &Path) -> BuildResult<Vec<Token>> {
        let n = self.node(node);
        // The layers before the node's first spec hold no field at its own
        // site.
        let from = match path == n.path() {
            true => usize::from(n.spec_from()),
            false => 0,
        };
        let mut ops = Vec::new();
        for &(layer, _) in self.inputs.stack.layer_stack(n.layer_stack_id()).iter().skip(from) {
            let field = self
                .inputs
                .stack
                .layer(layer)
                .data()
                .try_field(path, FieldKey::VariantSetNames.as_str())?;
            if let Some(Ok(op)) = field.map(|value| sdf::StringListOp::try_from(value.into_owned())) {
                ops.push(op);
            }
        }
        Ok(sdf::StringListOp::compose_all(&ops)
            .into_iter()
            .map(Token::from)
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{build, build_full, multi_stack, session_stack, stack};
    use super::*;
    use crate::pcp::prim_index::tests::build_with_fallbacks;
    use crate::pcp::{CompositionDiagnostic, VariantFallbackMap};

    /// An authored variant selection grafts the `{set=sel}` site as a `Variant`
    /// arc node carrying the selected branch's opinions.
    #[test]
    fn authored_variant_composed() {
        let mut s = stack(
            "#usda 1.0\ndef \"World\" (\n    variantSets = \"v\"\n    variants = { string v = \"hi\" }\n) {\n  variantSet \"v\" = {\n    \"hi\" { custom double x = 1 }\n    \"lo\" { custom double x = 2 }\n  }\n}\n",
        );
        let graph = build(&mut s, "/World").expect("a prim with an authored variant selection is composed");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Variant && n.path().as_str() == "/World{v=hi}" && n.has_specs()),
            "the selected variant {{v=hi}} contributes a node, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }

    /// With no authored selection and no configured fallback, the set stays
    /// unselected — no variant arc is added (C++ `_EvalNodeFallbackVariant`).
    #[test]
    fn variant_no_selection_unselected() {
        let mut s = stack(
            "#usda 1.0\ndef \"World\" (\n    variantSets = \"v\"\n) {\n  variantSet \"v\" = {\n    \"a\" { custom double x = 1 }\n    \"b\" { custom double x = 2 }\n  }\n}\n",
        );
        let graph = build(&mut s, "/World").expect("a prim with an unselected variant set is composed");
        assert!(
            graph.nodes().all(|n| n.arc() != ArcType::Variant),
            "no variant arc is added without a selection, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }

    /// An expression-valued variant selection evaluates against the stack's
    /// composed variables and selects the resulting variant.
    #[test]
    fn variant_expr_selection() {
        let mut s = stack(
            "#usda 1.0\n(\n    expressionVariables = {\n        string SEL = \"hi\"\n    }\n)\ndef \"World\" (\n    variantSets = \"v\"\n    variants = { string v = \"`${SEL}`\" }\n) {\n  variantSet \"v\" = {\n    \"hi\" { custom double x = 1 }\n    \"lo\" { custom double x = 2 }\n  }\n}\n",
        );
        let graph = build(&mut s, "/World").expect("an expression-selected variant composes");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Variant && n.path().as_str() == "/World{v=hi}" && n.has_specs()),
            "the evaluated selection {{v=hi}} contributes a node, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }

    /// A selection expression authored in a referenced layer evaluates against
    /// the reading node's own stack variables — the referencing stack's
    /// override, inherited into the target's composed set, wins over the
    /// target layer's own value.
    #[test]
    fn variant_expr_across_reference() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string SEL = \"hi\"\n    }\n)\ndef \"Model\" (\n    references = @t.usd@</T>\n) {}\n",
            ),
            (
                "t.usd",
                "#usda 1.0\n(\n    expressionVariables = {\n        string SEL = \"lo\"\n    }\n)\ndef \"T\" (\n    variantSets = \"v\"\n    variants = { string v = \"`${SEL}`\" }\n) {\n  variantSet \"v\" = {\n    \"hi\" { custom double x = 1 }\n    \"lo\" { custom double x = 2 }\n  }\n}\n",
            ),
        ]);
        let graph = build(&mut s, "/Model").expect("the referenced variant composes");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Variant && n.path().as_str().ends_with("{v=hi}")),
            "the override's {{v=hi}} wins over the target's own SEL, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }

    /// A root layer authoring a hi/lo variant set with a literal `lo`
    /// selection, overlaid in tests by a session layer whose expression
    /// selection varies.
    const VARIANT_HI_LO_ROOT: &str = "#usda 1.0\ndef \"World\" (\n    variantSets = \"v\"\n    variants = { string v = \"lo\" }\n) {\n  variantSet \"v\" = {\n    \"hi\" { custom double x = 1 }\n    \"lo\" { custom double x = 2 }\n  }\n}\n";

    /// A stronger opinion whose expression fails to evaluate records a
    /// variant-context diagnostic and falls through to the next-weaker
    /// authored opinion (C++ skip semantics).
    #[test]
    fn variant_expr_error_skips() {
        let mut s = session_stack(
            &[
                (
                    "session.usd",
                    "#usda 1.0\nover \"World\" (\n    variants = { string v = \"`${UNDEF}`\" }\n) {\n}\n",
                ),
                ("root.usd", VARIANT_HI_LO_ROOT),
            ],
            1,
        );
        let out = build_full(&mut s, "/World");
        let graph = out.graph.expect("the prim composes past the failed expression");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Variant && n.path().as_str() == "/World{v=lo}"),
            "the weaker literal opinion wins after the failed expression, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
        assert!(
            out.errors.iter().any(|e| matches!(
                e,
                CompositionDiagnostic::InvalidExpression {
                    context: ExpressionContext::Variant,
                    ..
                }
            )),
            "the failed selection records a variant-context error, got {:?}",
            out.errors
        );
    }

    /// A stronger opinion that successfully evaluates to `None` is the
    /// accepted empty selection: it blocks weaker authored opinions and
    /// defers to the fallback, with no diagnostic (C++
    /// `PcpComposeSiteVariantSelection` accepts the empty result).
    #[test]
    fn variant_none_blocks_weaker() {
        let mut s = session_stack(
            &[
                (
                    "session.usd",
                    "#usda 1.0\nover \"World\" (\n    variants = { string v = \"`None`\" }\n) {\n}\n",
                ),
                ("root.usd", VARIANT_HI_LO_ROOT),
            ],
            1,
        );
        let out = build_full(&mut s, "/World");
        let graph = out.graph.expect("the prim composes");
        assert!(
            graph.nodes().all(|n| n.arc() != ArcType::Variant),
            "the accepted empty selection blocks the weaker `lo` opinion, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
        assert!(
            !out.errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::InvalidExpression { .. })),
            "a successful `None` records no diagnostic, got {:?}",
            out.errors
        );

        // With a fallback configured, the empty selection defers to it.
        let index = build_with_fallbacks(&mut s, "/World", VariantFallbackMap::new().add("v", ["hi"]));
        assert!(
            index
                .nodes()
                .any(|n| n.arc() == ArcType::Variant && n.path().as_str() == "/World{v=hi}"),
            "the fallback selects past the accepted empty selection, got {:?}",
            index.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }

    /// One failing expression records one diagnostic, even though the
    /// selection search re-runs when a sibling set's arc promotes pending
    /// variant tasks.
    #[test]
    fn variant_expr_error_once() {
        let mut s = stack(
            "#usda 1.0\ndef \"World\" (\n    variantSets = [\"v\", \"a\"]\n    variants = {\n        string a = \"x\"\n        string v = \"`${UNDEF}`\"\n    }\n) {\n  variantSet \"a\" = {\n    \"x\" (\n      inherits = </Empty>\n    ) { custom double y = 1 }\n  }\n  variantSet \"v\" = {\n    \"hi\" { custom double x = 1 }\n    \"lo\" { custom double x = 2 }\n  }\n}\ndef \"Empty\" {}\n",
        );
        let out = build_full(&mut s, "/World");
        assert_eq!(
            out.errors
                .iter()
                .filter(|e| matches!(e, CompositionDiagnostic::InvalidExpression { .. }))
                .count(),
            1,
            "the re-run selection search does not repeat the diagnostic, got {:?}",
            out.errors
        );
    }

    /// A configured fallback is matched literally against the set's options —
    /// an expression-shaped fallback is never evaluated, so it selects
    /// nothing.
    #[test]
    fn variant_fallback_not_evaluated() {
        let mut s = stack(
            "#usda 1.0\n(\n    expressionVariables = {\n        string SEL = \"hi\"\n    }\n)\ndef \"World\" (\n    variantSets = \"v\"\n) {\n  variantSet \"v\" = {\n    \"hi\" { custom double x = 1 }\n  }\n}\n",
        );
        let index = build_with_fallbacks(&mut s, "/World", VariantFallbackMap::new().add("v", ["`${SEL}`"]));
        assert!(
            index.nodes().all(|n| n.arc() != ArcType::Variant),
            "an expression-shaped fallback stays literal and matches no option, got {:?}",
            index.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }
}
