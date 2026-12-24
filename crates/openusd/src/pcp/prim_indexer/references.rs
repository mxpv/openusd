//! Reference and payload arcs (C++ `primIndex.cpp`'s `_EvalNodeReferences`,
//! `_EvalNodePayloads` and `_AddArc` for them), with the `defaultPrim` and
//! unresolved-target handling of their targets.

use crate::sdf::schema::FieldKey;
use crate::sdf::{self, LayerOffset, Path};
use crate::tf;

use crate::pcp::layer_graph::{ExternalStack, LoadFailure};
use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::mapping::MapFunction;
use crate::pcp::prim_graph::{ArcType, NodeDesc, NodeFlags, NodeId};
use crate::pcp::prim_index::{Demand, first_spec_layer};
use crate::pcp::{CompositionDiagnostic, LayerId};

use super::{BuildResult, Indexer};

impl<'a, 'f> Indexer<'a, 'f> {
    /// Resolves a reference or payload to its target layer stack, adds the
    /// target node under `parent`, and enqueues that node's own
    /// reference/payload tasks (C++ `_AddArc` for an arc without ancestral
    /// opinions). `arc_num` is the arc's place in its composed list (C++
    /// `PcpArcInfo::arcNum`).
    pub(super) fn add_ref_or_payload_arc(
        &mut self,
        parent: NodeId,
        asset_path: &str,
        prim_path: &Path,
        arc: ArcType,
        arc_offset: LayerOffset,
        arc_num: u16,
    ) -> BuildResult<()> {
        let is_internal = asset_path.is_empty();
        let parent_path = self.node(parent).path().clone();
        // A reference/payload prim path must be a plain prim path — one
        // carrying a variant selection is invalid (C++
        // `_EvalRefOrPayloadArcs`'s `PcpErrorInvalidPrimPath` validation). The
        // text parser rejects it at read time; binary input reaches composition
        // unchecked, and an unchecked selection would land on the arc map's
        // source side, which map functions never carry.
        if prim_path.has_variant_selection() {
            self.errors.report(CompositionDiagnostic::InvalidPrimPath {
                arc,
                prim_path: prim_path.clone(),
                site_path: parent_path,
            });
            return Ok(());
        }
        // The arc's full inherited expression-variable context is the parent
        // node's own stack — target-stack selection keys by the source of its
        // composed variables, and a demand carries the handle to the load
        // barrier.
        let context = self.node(parent).layer_stack_id();

        // Resolve the target layer stack. An internal reference targets the
        // referencing node's own layer stack (C++ `node.GetLayerStack()`); an
        // external one resolves the asset's sublayer stack. `external_target`
        // carries the resolved external root layer for the muted-target trace.
        let mut external_target = None;
        let target_stack = if is_internal {
            context
        } else {
            let Some(layer_index) = self.inputs.stack.composing_id(asset_path) else {
                // The target is not loaded. A muted target contributes nothing
                // and is never opened: drop the arc (it then composes as if
                // absent) and record both the muted reference as a diagnostic
                // and the matched canonical identifier as the dependency trace
                // an unmute fans out through (the target never interns, so
                // there is no `LayerId` to key on, unlike a loaded target whose
                // muted root empties its stack). Checked before the load demand
                // so a muted target's file is not read.
                if let Some(canonical) = self.inputs.stack.muted_target(asset_path) {
                    self.output.non_site_deps_mut().muted_unloaded.push(canonical);
                    self.errors.report(CompositionDiagnostic::MutedAssetPath {
                        asset_path: asset_path.to_string(),
                        arc,
                        introduced_by: self.introducing_layer(parent),
                        site_path: parent_path,
                    });
                    return Ok(());
                }
                // A target not yet loaded is demanded, not an error: record it
                // in `pending_loads` and leave the arc uncomposed this pass.
                // The stage's load barrier opens the layer and the query
                // recomposes, so composition drives layer loading and an
                // un-visited subtree never loads. Whether the asset resolves
                // at all is the barrier's to find out; the build reads only
                // what an earlier attempt recorded.
                match self.inputs.stack.load_failure(asset_path) {
                    None => {
                        self.pending_loads.push(Demand {
                            asset_path: asset_path.to_string(),
                            context,
                            recheck: false,
                            owner: None,
                        });
                        return Ok(());
                    }
                    // A target the barrier resolved but could not read or
                    // parse is not demanded again: report it with the
                    // underlying reason and skip the arc, which lets the
                    // prim's index cache.
                    Some(LoadFailure::Unreadable(reason)) => {
                        self.errors.report(CompositionDiagnostic::MalformedLayer {
                            asset_path: asset_path.to_string(),
                            arc,
                            introduced_by: self.introducing_layer(parent),
                            site_path: parent_path,
                            reason: tf::error_chain(&**reason),
                        });
                        return Ok(());
                    }
                    // A target that did not resolve is reported below, and
                    // the barrier is asked to look once more: the asset may
                    // have appeared since.
                    Some(LoadFailure::Unresolved) => self.pending_loads.push(Demand {
                        asset_path: asset_path.to_string(),
                        context,
                        recheck: true,
                        owner: None,
                    }),
                }
                // An unresolvable asset is a recoverable error (C++ "Could not
                // open asset … for {arc}"): record it and skip the arc so the
                // rest of the prim — including its own local opinions — still
                // composes.
                self.errors.report(CompositionDiagnostic::UnresolvedLayer {
                    asset_path: asset_path.to_string(),
                    arc,
                    introduced_by: self.introducing_layer(parent),
                    site_path: parent_path,
                });
                return Ok(());
            };
            external_target = Some(layer_index);
            // The layer graph resolves which stack this arc composes against —
            // every target stack is keyed by the source of the parent stack's
            // composed expression variables. A stack not yet built is demanded:
            // the load barrier mints it (opening any `${VAR}` sublayers the
            // context resolves) and the query re-runs to find it (this build is
            // discarded while a load is pending, so abandoning the arc here is
            // harmless).
            match self.inputs.stack.external_stack_id(layer_index, context) {
                ExternalStack::Ready(id) => id,
                ExternalStack::Demand => {
                    self.pending_loads.push(Demand {
                        asset_path: asset_path.to_string(),
                        context,
                        recheck: false,
                        owner: None,
                    });
                    return Ok(());
                }
            }
        };

        // A muted target root drops out of its own `sublayer_stack`, leaving
        // the stack empty. Skip the arc rather than indexing the empty stack,
        // recording both the muted target (so unmuting it can find this index
        // to recompose — a skipped arc grafts no node, so the recorded id is
        // the only other trace of the dependency) and the diagnostic.
        let Some(rep) = self.inputs.stack.layer_stack(target_stack).first().map(|&(li, _)| li) else {
            if let Some(layer_index) = external_target {
                self.output.non_site_deps_mut().muted_external.push(layer_index);
                self.errors.report(CompositionDiagnostic::MutedAssetPath {
                    asset_path: asset_path.to_string(),
                    arc,
                    introduced_by: self.introducing_layer(parent),
                    site_path: parent_path,
                });
            }
            return Ok(());
        };
        let target_root = self.target_root_layer(target_stack);

        // Resolve the source prim path, falling back to the target layer's
        // `defaultPrim` when the arc names no prim (C++ `_GetDefaultPrimPath`).
        let (source, placeholder) = if prim_path.is_empty() {
            // Record the consultation before resolving it: whether or not the
            // layer names a prim, editing its `defaultPrim` must recompose this
            // index.
            if target_root.is_valid() {
                self.output.non_site_deps_mut().default_prim.push(target_root);
            }
            // An unusable target `defaultPrim` is recoverable: record it, and
            // keep the arc as a placeholder on the target's pseudo-root (C++
            // `_EvalRefOrPayloadArcs`). A default of `.` lands there too. The
            // placeholder composes nothing, and its dependency names this
            // prim to an edit anywhere in the target stack.
            let source = if let Some(path) = self.resolve_default_prim(target_root)? {
                path
            } else {
                self.errors.report(CompositionDiagnostic::UnresolvedDefaultPrim {
                    layer_id: self.inputs.stack.layer(target_root).identifier().to_owned(),
                    arc,
                    site_path: parent_path.clone(),
                });
                Path::abs_root()
            };
            let placeholder = source.is_abs_root();
            (source, placeholder)
        } else {
            (prim_path.clone(), false)
        };

        // A reference/payload that lands back on an active ancestor site closes
        // a composition cycle (C++ `_CheckForCycle`): record it and skip just
        // this arc, leaving the chain composed so far intact. The reference
        // diamond `GroupRoot → A → B → A` keeps its
        // `[GroupRoot, GroupA, GroupB]` stack and drops only the closing
        // `B → A`. The site that closes a cycle can already be in the graph,
        // so this comes ahead of the duplicate search.
        if !self.arc_target_in_bounds(parent, target_stack, &source) {
            self.hit_cycle = true;
            self.errors.report(CompositionDiagnostic::ArcCycle(self.cycle_error(
                parent,
                arc,
                target_root,
                source,
            )));
            return Ok(());
        }
        // A duplicate site reached inside a skip sub-build is skipped, keeping
        // a class reached both directly and through this arc from grafting
        // twice.
        if self.frame_skip() && self.find_duplicate(target_stack, &source) {
            return Ok(());
        }
        // Referencing a prim that is a relocation source — or a child of one —
        // is prohibited (C++ `PcpErrorArcToProhibitedChild`, "CANNOT
        // reference"): the target is empty after relocation, and the arc keeps
        // an inert node.
        if let Some((reloc_source, reloc_layer)) = self.prohibiting_relocation_source(target_stack, &source) {
            self.errors.report(CompositionDiagnostic::ProhibitedRelocationSource {
                arc,
                site: parent_path.clone(),
                site_layer: self.introducing_layer(parent),
                target: source.clone(),
                target_layer: self.inputs.stack.layer(target_root).identifier().to_owned(),
                reloc_source,
                reloc_layer,
                composing: self.site.path.clone(),
            });
        }

        // Variant selections address opinion storage but are not part of
        // composed namespace, so the arc map's target strips them (C++
        // `_CreateMapExpressionForArc`) — map functions never carry
        // selections, and a variant node between here and the root maps as
        // the identity, so the stripped target composes through unchanged.
        let mut map =
            MapFunction::from_pair(source.clone(), parent_path.strip_variant_selections()).with_time_offset(arc_offset);
        // Opinions reached across this arc land at their post-relocation paths
        // (folded before the root identity, matching C++
        // `_CreateMapExpressionForArc`).
        map = self.fold_relocates_into(map, parent);
        if is_internal {
            // Internal references keep full namespace visibility outside the
            // source and target (C++ `mapExpr.AddRootIdentity()`).
            map = map.with_root_identity();
        }

        // The placeholder at the target's pseudo-root composes nothing
        // (C++ `_AddArc` making a node at the pseudo-root inert), and its arcs
        // are never evaluated. It is culled, so the prim's index erases it and
        // keeps only its dependency
        // ([`PrimIndex::culled_dependencies`](crate::pcp::PrimIndex)), which
        // no child seeds. An unresolved default's diagnostic is recorded
        // above.
        if placeholder {
            let first_spec = first_spec_layer(self.inputs.stack, target_stack, &source);
            let mut desc = NodeDesc::new(target_stack, rep, source, arc, map);
            desc.flags = NodeFlags::INERT | NodeFlags::CULLED | NodeFlags::DEFAULT_PLACEHOLDER;
            desc.set_first_spec(first_spec);
            desc.sibling_num_at_origin = arc_num;
            self.add_arc(parent, desc);
            return Ok(());
        }

        // A sub-root target needs the opinions above it: compose it as its own
        // ancestral sub-index and graft it under the parent. A `None` result
        // means the target could not be composed — e.g. its own ancestral chain
        // closes a cycle — leaving the reference prim path unresolved (C++
        // `PcpErrorUnresolvedPrimPath`).
        if !source.is_root_prim() {
            let grafted = self.compose_and_graft(
                &source,
                target_stack,
                self.frame_skip(),
                parent,
                arc,
                map,
                parent,
                arc_num,
                None,
                NodeFlags::empty(),
                false,
            )?;
            // A grafted target is checked by the unresolved-prim-path task. One
            // whose own ancestral chain closed a cycle grafts no node to check,
            // so it is reported here.
            if grafted.node.is_none() && grafted.hit_cycle {
                let diagnostic = self.unresolved_prim_path(arc, target_root, &source, parent, &parent_path);
                self.errors.report(diagnostic);
            }
            return Ok(());
        }

        // An arc target authoring no spec contributes no opinions, so it is
        // culled unless a relocation reads or empties its namespace. The
        // unresolved-prim-path task reports one that composes nothing.
        let first_spec = first_spec_layer(self.inputs.stack, target_stack, &source);
        let mut desc = NodeDesc::new(target_stack, rep, source, arc, map);
        desc.set_first_spec(first_spec);
        desc.sibling_num_at_origin = arc_num;
        let new_node = self.add_arc(parent, desc);
        self.enqueue_unresolved_check(new_node);
        if first_spec.is_none() {
            self.cull_empty(new_node);
        }

        // The new node may itself author references, payloads, and inherits.
        self.add_tasks_for_node(new_node);
        Ok(())
    }

    /// The root layer of an arc's target stack, used for `defaultPrim`
    /// resolution and target diagnostics, or [`LayerId::INVALID`] for an
    /// empty stack.
    ///
    /// `defaultPrim` is root-layer metadata (spec 12.2.7) and does not compose
    /// with sublayers or session layers. The stage root layer stack carries its
    /// session region ahead of the root layer — which an internal reference's
    /// `target_stack[0]` would wrongly name — so for that stack the lookup uses
    /// the graph's root layer; any other stack's strongest member is its root.
    ///
    /// Each arc computes it once and passes it to its dependency record, its
    /// diagnostics, and its `defaultPrim` read, which all name the same layer.
    pub(super) fn target_root_layer(&self, target_stack: LayerStackId) -> LayerId {
        (target_stack == LayerStackId::ROOT)
            .then(|| self.inputs.stack.root_id())
            .flatten()
            .unwrap_or_else(|| self.inputs.stack.layer_stack_root(target_stack))
    }

    /// The unresolved-prim-path diagnostic (C++ `PcpErrorUnresolvedPrimPath`)
    /// for a reference or payload under `parent` whose `target` in the stack
    /// rooted at `target_root` composes nothing.
    pub(super) fn unresolved_prim_path(
        &self,
        arc: ArcType,
        target_root: LayerId,
        target: &Path,
        parent: NodeId,
        parent_path: &Path,
    ) -> CompositionDiagnostic {
        CompositionDiagnostic::UnresolvedPrimPath {
            arc,
            target_layer: self.inputs.stack.layer(target_root).identifier().to_owned(),
            prim_path: target.clone(),
            introduced_by: self.introducing_layer(parent),
            site_path: parent_path.clone(),
        }
    }

    /// Resolves `layer`'s `defaultPrim` to the prim path an arc naming no
    /// target prim composes against (C++ `_GetDefaultPrimPath`), `/` for `.`,
    /// or `None` when the field is absent, holds a non-token value, or names
    /// no prim.
    ///
    /// The three cases share one answer deliberately. A caller cannot tell them
    /// apart from the result, and neither can the change machinery, which
    /// compares the field's converted prim path across an edit: distinguishing
    /// them here would leave a cached index reporting whichever it saw first.
    fn resolve_default_prim(&self, layer: LayerId) -> BuildResult<Option<Path>> {
        let Some(value) = self
            .inputs
            .stack
            .layer(layer)
            .data()
            .try_field(&Path::abs_root(), FieldKey::DefaultPrim.as_str())?
        else {
            return Ok(None);
        };
        Ok(value
            .into_owned()
            .try_as_token()
            .and_then(|name| sdf::default_prim_path(name.as_str())))
    }

    /// Identifier of the layer that authored an arc on `node` — its
    /// representative (strongest) layer. Used to name the introducing layer in
    /// recoverable arc errors.
    pub(super) fn introducing_layer(&self, node: NodeId) -> String {
        self.inputs
            .stack
            .layer(self.node(node).layer_id())
            .identifier()
            .to_owned()
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{build, multi_stack, session_stack, stack};
    use super::*;
    use crate::pcp::VariantFallbackMap;
    use crate::pcp::prim_index::{CompositionContext, PrimIndex, Seeds};

    /// An internal default reference (`references = <>`) resolves `defaultPrim`
    /// from the root layer, not the stronger session layer that authors none
    /// (spec 12.2.7). With the session at `target_stack[0]`, reading the
    /// session would find no `defaultPrim` and drop the reference.
    #[test]
    fn internal_default_ref_skips_session() {
        let mut s = session_stack(
            &[
                ("session.usd", "#usda 1.0\n"),
                (
                    "root.usd",
                    "#usda 1.0\n(\n    defaultPrim = \"Target\"\n)\ndef \"Target\" { custom double x = 1 }\ndef \"P\" (\n    references = <>\n) {}\n",
                ),
            ],
            1,
        );
        let graph = build(&mut s, "/P").expect("an internal default reference resolves via the root layer");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Reference && n.path().as_str() == "/Target" && n.has_specs()),
            "the internal default reference targets the root layer's defaultPrim, got {:?}",
            graph.nodes().map(|n| n.path().as_str()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn internal_reference_composed() {
        let mut s = stack(
            "#usda 1.0\ndef \"Base\" { custom double x = 1 }\ndef \"World\" (\n    references = </Base>\n) {\n}\n",
        );
        let graph = build(&mut s, "/World").expect("an internal reference to a root prim is composed");
        assert!(
            graph
                .nodes()
                .any(|n| n.arc() == ArcType::Reference && n.path().as_str() == "/Base" && n.has_specs()),
            "the internal reference arc to /Base contributes its opinion"
        );
    }

    /// The task queue composes a reference diamond: `/Root` references `A` and
    /// `B`, both of which reference `C`. The shared target `C` is reached by
    /// two arc paths, so it contributes a node on each — the no-dedup behavior
    /// that distinguishes the queue from the recursive indexer's global set.
    #[test]
    fn reference_diamond_two_targets() {
        let mut s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Root\" (\n    references = [@A.usd@</A>, @B.usd@</B>]\n) {}\n",
            ),
            ("A.usd", "#usda 1.0\ndef \"A\" (\n    references = @C.usd@</C>\n) {}\n"),
            ("B.usd", "#usda 1.0\ndef \"B\" (\n    references = @C.usd@</C>\n) {}\n"),
            ("C.usd", "#usda 1.0\ndef \"C\" { custom double x = 1 }\n"),
        ]);
        let graph = build(&mut s, "/Root").expect("a pure reference diamond is composed by the indexer");
        let c_nodes = graph.nodes().filter(|n| n.path().as_str() == "/C").count();
        assert_eq!(c_nodes, 2, "the shared reference target appears once per arc path");
    }

    /// Ancestral references propagate to a child through the graph-clone seed:
    /// `/Root` references `A`, and `A/Child` is reachable at the deepened site
    /// `/A/Child` in the referenced layer.
    #[test]
    fn ancestral_reference_propagates_to_child() {
        let s = multi_stack(&[
            (
                "root.usd",
                "#usda 1.0\ndef \"Root\" (\n    references = @A.usd@</A>\n) {}\n",
            ),
            (
                "A.usd",
                "#usda 1.0\ndef \"A\" {\n    def \"Child\" { custom double x = 1 }\n}\n",
            ),
        ]);
        let ctx = CompositionContext::default();
        let ambient = LayerStackId::ROOT;
        // Seed the child build with the parent's composed index, as the cache
        // does.
        let root_index = PrimIndex::build_with_context(&Path::new("/Root").unwrap(), s.read_view().shared(), &ctx)
            .expect("root index build");
        let seeds = Seeds {
            own: None,
            parent: Some(&root_index),
        };
        let child = Indexer::new(
            s.read_view().shared(),
            &ctx,
            &VariantFallbackMap::new(),
            seeds,
            ambient,
            true,
        )
        .build(&Path::new("/Root/Child").unwrap())
        .expect("indexer build")
        .graph
        .expect("child composed by indexer");
        assert!(
            child
                .nodes()
                .any(|n| n.path().as_str() == "/A/Child" && n.arc() == ArcType::Reference && n.has_specs()),
            "the ancestral reference contributes the child's opinion at the deepened site"
        );
    }
}
