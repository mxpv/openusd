//! Relationship targets and attribute connections, composed across a
//! property's sites and translated to the root namespace.

use std::collections::HashSet;

use crate::sdf::schema::FieldKey;
use crate::sdf::{self, Path, SpecType};
use crate::vt::Value;

use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::layer_graph::{LayerGraph, LayerView};
use crate::pcp::prim_graph::ArcType;
use crate::pcp::prim_index::{PrimIndex, PropertyTargetKind, TargetMemo, TargetMemoKey};
use crate::pcp::prim_resolve::{self, InstanceTargets, InvalidTargetKind};
use crate::pcp::{CompositionDiagnostic, LayerId, QueryError};

use super::IndexCache;

impl IndexCache {
    /// Returns the composed `connectionPaths` list for an attribute path,
    /// folding list-op edits (prepend / append / add / delete) across every
    /// contributing layer. Non-property paths trivially return an empty list.
    pub fn connection_paths(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Path>, QueryError> {
        self.property_targets(graph, path, FieldKey::ConnectionPaths)
    }

    /// Returns the composed raw `targetPaths` list for a relationship path,
    /// folding list-op edits (prepend / append / add / delete) across every
    /// contributing layer. Non-property paths trivially return an empty list.
    ///
    /// These are the raw targets (the resolved `targetPaths` list op, spec
    /// 12.4); target forwarding — recursively chasing relationship-to-
    /// relationship chains — is not applied here.
    pub fn relationship_targets(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Path>, QueryError> {
        self.property_targets(graph, path, FieldKey::TargetPaths)
    }

    /// Returns the forwarded `targetPaths` for a relationship (spec 12.4):
    /// a target that resolves to a relationship is replaced, recursively, by
    /// that relationship's own forwarded targets. Every other target is kept
    /// as-is — prim paths, attribute paths, and any target that does not
    /// resolve to a relationship (a dangling or unloaded path). This matches
    /// C++ `UsdRelationship::GetForwardedTargets`, which forwards only through
    /// live relationships. Cycles are broken (each relationship is followed
    /// once) and duplicates collapse, keeping first occurrence.
    ///
    /// The walk uses an explicit stack rather than recursion (mirroring
    /// [`crate::usd::ConnectionGraph::resolve_chain`]) so a deep relationship
    /// chain cannot overflow the call stack.
    ///
    /// A target on a prim the stage does not hold — outside the population
    /// mask, or below an inactive prim — is kept as-is without composing that
    /// prim, as C++ keeps a target whose `GetPrimAtPath` is invalid.
    pub fn forwarded_relationship_targets(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Vec<Path>, QueryError> {
        let mut out = Vec::new();
        let mut emitted = sdf::PathSet::default();
        let mut followed = sdf::PathSet::default();
        followed.insert(path.clone());

        // Seed with the queried relationship's raw targets. Targets are pushed
        // reversed so the strongest (first) target is popped and resolved
        // first, preserving authored order in `out`.
        let mut stack: Vec<Path> = self.relationship_targets(graph, path)?.into_iter().rev().collect();
        while let Some(target) = stack.pop() {
            // Only property targets can be relationships; a prim-path target is
            // always terminal. Classify property targets by composed spec type,
            // once the population is known to reach the prim. A prototype root
            // has no properties at the stage tier (C++ reads it through an
            // empty prim index), so a target on one is terminal too.
            let is_relationship = target.is_property() && {
                let prim = target.prim_path();
                self.population_reaches(graph, &prim)?
                    && !self.is_prototype(&prim)
                    && matches!(self.spec_type(graph, &target)?, Some(SpecType::Relationship))
            };
            if is_relationship {
                if !followed.insert(target.clone()) {
                    continue; // already followed — break the cycle
                }
                stack.extend(self.relationship_targets(graph, &target)?.into_iter().rev());
            } else if emitted.insert(target.clone()) {
                out.push(target);
            }
        }
        Ok(out)
    }

    /// Composes a path-list-op property field (`connectionPaths` or
    /// `targetPaths`) by folding list-op edits across every contributing layer
    /// and mapping targets through composition arcs into the stage namespace.
    /// Both fields follow generic list-op value resolution (spec 12.2.6).
    fn property_targets(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: FieldKey,
    ) -> Result<Vec<Path>, QueryError> {
        self.compose_property_paths(graph, path, field, false)
    }

    /// Composes a path-list-op property field into stage namespace. With
    /// `deleted` it returns the field's deleted entries (the `delete`-op
    /// paths); otherwise the resolved targets/connections. On an instance proxy
    /// both resolve against the shared prototype's subtree and map the
    /// prototype-namespace results back to the queried instance (spec 11.3.4
    /// under 11.3.3).
    fn compose_property_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: FieldKey,
        deleted: bool,
    ) -> Result<Vec<Path>, QueryError> {
        if !path.is_property() {
            return Ok(Vec::new());
        }
        let prim = path.prim_path();
        let prop_suffix = path.property_suffix().to_owned();
        let anchor = self.redirect_anchor(graph, &prim)?;

        let resolved_prim = match &anchor {
            Some((origin, canonical)) => prim.replace_prefix(origin, canonical).unwrap_or_else(|| prim.clone()),
            None => prim.clone(),
        };
        self.ensure_index(graph, &resolved_prim)?;

        // A property whose prim composes in place (no instance redirect), read
        // by the non-deleted walk, resolves into its own namespace, so its
        // targets can memoize on the prim's own entry. Instance proxies map
        // results back per instance and the deleted-paths walk is rare, so both
        // resolve live. Whether the result is actually cacheable also turns on
        // it not reading cross-prim instance state, decided once
        // `compute_instance_targets` runs.
        let is_connection = matches!(field, FieldKey::ConnectionPaths);
        let memo_candidate = !deleted && anchor.is_none();
        let memo_key = memo_candidate.then(|| TargetMemoKey {
            kind: if is_connection {
                PropertyTargetKind::Connection
            } else {
                PropertyTargetKind::Relationship
            },
            property_suffix: prop_suffix.clone(),
        });
        if let Some(key) = &memo_key
            && let Some(hit) = self.store.target_memo(&resolved_prim, key)
        {
            let TargetMemo { targets, errors } = hit.clone();
            // Re-surface the cached errors: an unrelated index invalidation may
            // have cleared `query_diagnostics` since, so push any it now lacks.
            self.query_diagnostics.extend(errors);
            return Ok(targets);
        }

        // A connection/relationship target authored in a class that translates
        // but names a different instance of that class is dropped from that
        // class node's contribution (C++ `_TargetInClassAndTargetsInstance`).
        // The cache precomputes the cross-prim instance set; the per-node
        // target walk consults it so a valid stronger opinion for the same path
        // survives.
        let (instance_targets, read_cross_prim) = if deleted {
            (HashSet::default(), false)
        } else {
            self.compute_instance_targets(graph, &resolved_prim, field, &prop_suffix)?
        };

        // Both walks translate each path through its contributing node's map,
        // relocates folded in.
        let index = self.cached(&resolved_prim);
        let (mut targets, invalid) = if deleted {
            (
                index.resolve_path_list_op_deleted(field, graph, Some(&prop_suffix))?,
                Vec::new(),
            )
        } else {
            index.resolve_path_list_op_validated(field, graph, Some(&prop_suffix), &instance_targets)?
        };
        // Targets dropped during composition are reported in authored order,
        // the `invalid` list already honoring list-op composition (a target
        // shadowed by a stronger explicit, or retracted by a delete, is not
        // reported).
        let mut errs = Diagnostics::default();
        for inv in invalid {
            errs.report(match inv.kind {
                InvalidTargetKind::External => CompositionDiagnostic::InvalidExternalTargetPath {
                    is_connection,
                    target: inv.target,
                    property: inv.property,
                    layer: graph.identifier(inv.layer).to_string(),
                    arc: inv.arc,
                    arc_root: inv.arc_root,
                    composing: prim.clone(),
                },
                InvalidTargetKind::Instance => CompositionDiagnostic::InvalidInstanceTargetPath {
                    is_connection,
                    target: inv.target,
                    property: inv.property,
                    layer: graph.identifier(inv.layer).to_string(),
                    composing: prim.clone(),
                },
            });
        }

        // Targets resolved in the shared prototype's namespace map back to the
        // queried instance (spec 11.3.4 under 11.3.3).
        if let Some((origin, target_prefix)) = &anchor {
            for target in &mut targets {
                if let Some(remapped) = target.replace_prefix(target_prefix, origin) {
                    *target = remapped;
                }
            }
        }
        // Cache the in-place result for repeat queries, the errors travelling
        // with it so a later cache hit can re-surface them. A resolution that
        // read cross-prim instance state is excluded: a target prim's later
        // instance-status change is not tracked by this property's
        // invalidation, so it must resolve live. The deleted walk and instance
        // proxies (no `memo_key`) just append to the transient channel.
        if let Some(key) = memo_key.filter(|_| !read_cross_prim) {
            let memo = TargetMemo {
                targets: targets.clone(),
                errors: errs.clone(),
            };
            self.store.set_target_memo(&resolved_prim, key, memo);
        }
        self.query_diagnostics.extend(errs);
        Ok(targets)
    }

    /// Computes the cross-prim set of connection/relationship targets authored
    /// in a class (an inherit node) that name a *different* instance of that
    /// class (C++ `_TargetInClassAndTargetsInstance`), keyed by the
    /// `(target, property)` node-namespace pair the target walk matches on.
    ///
    /// This is the purely structural fact "is this class target an instance
    /// target"; list-op composition (delete / explicit shadowing) and the
    /// actual dropping/reporting are left to `resolve_path_list_op_validated`,
    /// which consults this set per node contribution. A target inside the class
    /// itself (`connectionPathInsideInheritedClass`) is never an instance
    /// target.
    ///
    /// Each candidate target prim is composed at the path that actually
    /// composes it ([`Self::effective_path`]), so a target inside an instance
    /// is checked against its shared prototype's subtree.
    ///
    /// Returns the set paired with whether any candidate was gathered — i.e.
    /// whether the resolution read cross-prim instance state by composing
    /// target prims. The target memo is unsafe in that case (a target prim's
    /// later instance-status change is not tracked by the property's own
    /// value-tier restale), so the caller skips memoization when it is `true`.
    fn compute_instance_targets(
        &mut self,
        graph: &LayerView<'_>,
        resolved_prim: &Path,
        field: FieldKey,
        prop_suffix: &str,
    ) -> Result<(InstanceTargets, bool), QueryError> {
        // Phase 1: gather candidates that translate, releasing the index borrow
        // before the cross-prim composition in phase 2.
        let mut candidates: Vec<InstanceCandidate> = Vec::new();
        let mut seen = InstanceTargets::default();
        {
            let index = self.cached(resolved_prim);
            for node in index.all_nodes() {
                if node.arc() != ArcType::Inherit || !node.has_specs() {
                    continue;
                }
                let class_path = index.graph().path_at_introduction(node.id());
                // The selection-free form for the within-class test below: a
                // class defined inside a variant has a qualified introduction
                // path, while target paths compare selection-free.
                let class_prefix = class_path.strip_variant_selections();
                let members = graph.layer_stack(node.layer_stack_id());
                let class_layers: Vec<LayerId> = members.iter().map(|(l, _)| *l).collect();
                // The node's map to the root namespace (C++
                // `PcpNodeRef::GetMapToRoot`).
                let map = node.map_to_root();
                let property = Path::new(&format!("{}{prop_suffix}", node.path()))?;
                for &(layer, _) in members.iter() {
                    let Some(value) = graph.layer(layer).data().try_field(&property, field.as_str())? else {
                        continue;
                    };
                    let list_op = match value.into_owned() {
                        Value::PathListOp(op) => op,
                        Value::PathVec(paths) => sdf::PathListOp::explicit(paths),
                        _ => continue,
                    };
                    for path in list_op.iter() {
                        let target = prim_resolve::absolute_target(&property, path);
                        // A target inside the class itself is a normal
                        // within-class target (C++
                        // `connectionPathInsideInheritedClass`); only a target
                        // that translates can name an instance. A relative
                        // target anchors at the class node's qualified site, so
                        // both sides compare selection-free.
                        if target.prim_path().strip_variant_selections().has_prefix(&class_prefix) {
                            continue;
                        }
                        if !seen.insert((target.clone(), property.clone())) {
                            continue;
                        }
                        let Some(translated) = map.translate_to_target(&target) else {
                            continue;
                        };
                        candidates.push(InstanceCandidate {
                            target,
                            property: property.clone(),
                            translated,
                            class_layers: class_layers.clone(),
                            class_path: class_path.clone(),
                        });
                    }
                }
            }
        }

        // Phase 2: compose each target prim for the cross-prim inherit check. A
        // non-empty candidate set means the result read another prim's instance
        // status, so the caller must not memoize it.
        let read_cross_prim = !candidates.is_empty();
        let mut instance_targets = InstanceTargets::default();
        for c in candidates {
            // A target naming a prim inside an instance stands for a prim in
            // that instance's shared prototype, so the class check reads the
            // index that composes it (spec 11.3.3).
            let target_prim = self.effective_path(graph, &c.translated.prim_path())?;
            self.ensure_index(graph, &target_prim)?;
            if target_prim_inherits_class(self.cached(&target_prim), graph, &c.class_layers, &c.class_path) {
                instance_targets.insert((c.target, c.property));
            }
        }
        Ok((instance_targets, read_cross_prim))
    }

    /// Composes a relationship's target paths together with the paths its
    /// list-op deletes, returned as `(targets, deleted)` (C++
    /// `PcpBuildFilteredTargetIndex` and its `deletedPaths` out-param). Both
    /// are mapped into stage namespace; a non-property path yields two empty
    /// lists.
    pub fn compute_relationship_target_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Path>, Vec<Path>), QueryError> {
        self.compute_target_paths(graph, path, FieldKey::TargetPaths)
    }

    /// Composes an attribute's connection paths together with the paths its
    /// list-op deletes (the connection analog of
    /// [`Self::compute_relationship_target_paths`]).
    pub fn compute_attribute_connection_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Path>, Vec<Path>), QueryError> {
        self.compute_target_paths(graph, path, FieldKey::ConnectionPaths)
    }

    /// Composes both the resolved and the deleted entries of a path-list-op
    /// property field. TODO(perf): C++ surfaces both from a single target-index
    /// build; this composes the field twice.
    fn compute_target_paths(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: FieldKey,
    ) -> Result<(Vec<Path>, Vec<Path>), QueryError> {
        let targets = self.compose_property_paths(graph, path, field, false)?;
        let deleted = self.compose_property_paths(graph, path, field, true)?;
        Ok((targets, deleted))
    }
}

/// A class-node target that translates, gathered by
/// [`IndexCache::compute_instance_targets`] for the cross-prim instance check.
struct InstanceCandidate {
    /// The authored target, in the authoring (class) node's namespace.
    target: Path,
    /// The owning property, in the authoring node's namespace.
    property: Path,
    /// The target translated to the root namespace (C++
    /// `PcpTranslatePathFromNodeToRoot`).
    translated: Path,
    /// The class node's layer-stack layers, for the cross-prim instance check.
    class_layers: Vec<LayerId>,
    /// The class path, in the node's namespace (the inherit's introduction
    /// path).
    class_path: Path,
}

/// Whether `index` (a composed target prim) inherits the class at `class_path`
/// from the same `class_layers` layer stack (C++
/// `_TargetInClassAndTargetsInstance`'s node scan): the target names an
/// instance of the class.
fn target_prim_inherits_class(
    index: &PrimIndex,
    graph: &LayerGraph,
    class_layers: &[LayerId],
    class_path: &Path,
) -> bool {
    index.all_nodes().any(|n| {
        n.arc() == ArcType::Inherit
            && graph
                .layer_stack(n.layer_stack_id())
                .iter()
                .map(|(l, _)| *l)
                .eq(class_layers.iter().copied())
            && n.path().has_prefix(class_path)
    })
}

#[cfg(test)]
mod tests {
    use crate::Result;

    use crate::pcp::{Changes, LayerChanges};

    use super::*;
    use crate::pcp::index_cache::tests::{edit_layer, in_memory_stack, prototype_of_a, two_layer_stack};

    /// The other repeatable producer: a target read through an *instance proxy*
    /// is never memoized — the proxy maps results back per instance — so every
    /// call re-resolves and re-derives the same diagnostic.
    ///
    /// `/Model/Child.r` targets a prim outside the referenced scope, which
    /// cannot translate through the arc, and `/Inst` is instanceable, so the
    /// read goes through the proxy path on each call.
    #[test]
    fn proxy_targets_report_once() -> Result<()> {
        let (graph, mut cache) = two_layer_stack(
            "#usda 1.0
    def \"Inst\" (
    instanceable = true
    references = @model.usd@</Model>
    ) {}
    ",
            "#usda 1.0
    def \"Outside\" {}
    def \"Model\"
    {
    def \"Child\"
    {
        add rel r = </Outside>
    }
    }
    ",
        );
        let proxy = sdf::path("/Inst/Child.r")?;
        for _ in 0..3 {
            assert!(
                cache.relationship_targets(&graph.read_view(), &proxy)?.is_empty(),
                "the target cannot translate through the reference"
            );
            let reported = cache
                .composition_errors()
                .iter()
                .filter(|e| matches!(e, CompositionDiagnostic::InvalidExternalTargetPath { .. }))
                .count();
            assert_eq!(
                reported, 1,
                "one untranslatable target is one failure, however often read"
            );
        }
        Ok(())
    }

    /// A connection authored in a class that targets another instance of the
    /// class but is removed by a stronger `delete` must not emit a spurious
    /// instance-target diagnostic: `classify_inherit_targets` only reports
    /// targets that survive list-op composition, so a deleted target is neither
    /// dropped again nor reported.
    #[test]
    fn class_instance_target_deleted_no_error() -> Result<()> {
        let text = r#"#usda 1.0
    def "Scope"
    {
    class "LocalClass"
    {
        double y
        double x
        add double x.connect = </Scope/Instance_2.y>
        delete double x.connect = </Scope/Instance_2.y>
    }

    def "Instance_1" (inherits = </Scope/LocalClass>) {}
    def "Instance_2" (inherits = </Scope/LocalClass>) {}
    }
    "#;
        let (graph, mut cache) = in_memory_stack(text);
        let (targets, _) =
            cache.compute_attribute_connection_paths(&graph.read_view(), &sdf::path("/Scope/Instance_1.x")?)?;
        assert!(targets.is_empty(), "the deleted connection target composes to nothing");
        let errors = cache.take_composition_errors();
        assert!(
            !errors.iter().any(|e| matches!(
                e,
                CompositionDiagnostic::InvalidInstanceTargetPath { .. }
                    | CompositionDiagnostic::InvalidExternalTargetPath { .. }
            )),
            "a class target removed by a stronger delete must not be reported: {errors:?}"
        );
        Ok(())
    }

    /// An instance-target invalid contribution from a class node drops only
    /// that node's contribution: a stronger local opinion authoring the same
    /// target validly keeps it, while the class's invalid opinion is still
    /// reported.
    #[test]
    fn class_instance_target_kept_by_stronger_local() -> Result<()> {
        let text = r#"#usda 1.0
    def "Scope"
    {
    class "LocalClass"
    {
        double y
        double x
        add double x.connect = </Scope/Instance_2.y>
    }

    def "Instance_1" (inherits = </Scope/LocalClass>)
    {
        add double x.connect = </Scope/Instance_2.y>
    }

    def "Instance_2" (inherits = </Scope/LocalClass>) {}
    }
    "#;
        let (graph, mut cache) = in_memory_stack(text);
        let (targets, _) =
            cache.compute_attribute_connection_paths(&graph.read_view(), &sdf::path("/Scope/Instance_1.x")?)?;
        assert_eq!(
            targets,
            vec![sdf::path("/Scope/Instance_2.y")?],
            "the stronger local connection keeps the target even though the class's is invalid"
        );
        let errors = cache.take_composition_errors();
        assert!(
            errors
                .iter()
                .any(|e| matches!(e, CompositionDiagnostic::InvalidInstanceTargetPath { .. })),
            "the class node's instance-target contribution is still reported: {errors:?}"
        );
        Ok(())
    }

    /// A class target naming a prim inside an instance is checked against the
    /// prim in the shared prototype it stands for (spec 11.3.3): a prim
    /// composed under an instance drops its instance-local opinions, so the
    /// prototype's subtree is where the target's composition lives. The
    /// instance references a sub-root prim, the shape whose instance-suppressed
    /// build loses the arcs below it.
    #[test]
    fn class_target_proxy_redirects() -> Result<()> {
        let text = r#"#usda 1.0
    class "Rig"
    {
    rel proxy = </Inst/Child>
    }

    def "Library"
    {
    def "Proto"
    {
        def "Child" {}
    }
    }

    def "Inst" (
    instanceable = true
    references = </Library/Proto>
    ) {}

    def "Anchor" (inherits = </Rig>) {}
    "#;
        let (graph, mut cache) = in_memory_stack(text);
        let (targets, _) = cache.compute_relationship_target_paths(&graph.read_view(), &sdf::path("/Anchor.proxy")?)?;
        assert_eq!(
            targets,
            vec![sdf::path("/Inst/Child")?],
            "the target keeps its stage-namespace path"
        );

        // The check composed the prototype's prim, leaving the proxy path
        // unindexed.
        assert!(!cache.is_indexed(&sdf::path("/Inst/Child")?));
        assert!(cache.is_indexed(&sdf::path("/__Prototype_1/Child")?));
        Ok(())
    }

    /// A deleted path the arc brings elsewhere is no deleted path of the
    /// property, as a target it brings elsewhere is no target (C++ 26.08
    /// `PcpCache::ComputeRelationshipTargetPaths`).
    #[test]
    fn deleted_drops_displaced_path() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(
            r#"#usda 1.0
def "B" {
    delete rel r = [</K/C>, </B/D>]
    prepend rel r = </B/T>
}
def "K" (references = </B>) {}
"#,
        );
        let composed = cache.compute_relationship_target_paths(&graph.read_view(), &sdf::path("/K.r")?)?;
        assert_eq!(composed, (vec![sdf::path("/K/T")?], vec![sdf::path("/K/D")?]));
        Ok(())
    }

    /// A delete is translated once, through its own node's map with the
    /// relocations folded in: one authored where the relocation applies keeps
    /// its path, and one across the arc names the relocated prim by its
    /// original path alone. The rows are what C++ 26.08 reports.
    #[test]
    fn deleted_relocated_path() -> Result<()> {
        for (on_b, on_k, deleted) in [
            ("", "/K/Old", vec!["/K/Old"]),
            ("/B/Old", "", vec!["/K/New"]),
            ("/B/New", "", vec![]),
            ("/K/Old", "", vec![]),
            ("/K/New", "", vec![]),
        ] {
            let delete = |path: &str| match path {
                "" => String::new(),
                path => format!("delete rel r = <{path}>"),
            };
            let (graph, mut cache) = in_memory_stack(&format!(
                "#usda 1.0\n(\n    relocates = {{ </K/Old>: </K/New> }}\n)\n\
                 def \"B\" {{\n    {}\n    def \"Old\" {{}}\n}}\n\
                 def \"K\" (references = </B>) {{\n    {}\n}}\n",
                delete(on_b),
                delete(on_k),
            ));
            let (_, read) = cache.compute_relationship_target_paths(&graph.read_view(), &sdf::path("/K.r")?)?;
            let read: Vec<_> = read.iter().map(Path::as_str).collect();
            assert_eq!(read, deleted, "{on_b} {on_k}");
        }

        // Beneath a nested relocation, from the path the content is authored
        // at.
        for (authored, deleted) in [("/B/Old/Child", vec!["/K/Deep/New/R"]), ("/B/Deep/New/Child", vec![])] {
            let (graph, mut cache) = in_memory_stack(&format!(
                r#"#usda 1.0
(
    relocates = {{
        </K/Old>: </K/Deep/New>,
        </K/Deep/New/Child>: </K/Deep/New/R>
    }}
)
def "B" {{
    delete rel r = <{authored}>
    def "Deep" {{
    }}
    def "Old" {{
        def "Child" {{
        }}
    }}
}}
def "K" (
    references = </B>
) {{
}}
"#,
            ));
            let (_, read) = cache.compute_relationship_target_paths(&graph.read_view(), &sdf::path("/K.r")?)?;
            let read: Vec<_> = read.iter().map(Path::as_str).collect();
            assert_eq!(read, deleted, "{authored}");
        }
        Ok(())
    }

    /// Deletes are listed weakest first, and an explicit list or a block
    /// discards those weaker than it. The rows are what C++ 26.08 reports.
    #[test]
    fn deleted_beneath_explicit() -> Result<()> {
        for (stronger, deleted) in [
            ("delete rel r = </K/One>", vec!["/K/Two", "/K/One"]),
            ("rel r = </K/X>", vec![]),
            ("rel r = None", vec![]),
        ] {
            let (graph, mut cache) = in_memory_stack(&format!(
                "#usda 1.0\ndef \"B\" {{\n    delete rel r = </B/Two>\n}}\n\
                 def \"K\" (references = </B>) {{\n    {stronger}\n}}\n",
            ));
            let (_, read) = cache.compute_relationship_target_paths(&graph.read_view(), &sdf::path("/K.r")?)?;
            let read: Vec<_> = read.iter().map(Path::as_str).collect();
            assert_eq!(read, deleted, "{stronger}");
        }
        Ok(())
    }

    /// A `targetPaths` edit clears only the edited relationship's memo; a
    /// sibling relationship on the same prim keeps its cached resolved-target
    /// list — the suffix-precise target-memo clear.
    #[test]
    fn target_edit_clears_one_memo() -> Result<()> {
        let (mut graph, mut cache) = in_memory_stack(
            "#usda 1.0\ndef \"P\" {\n    rel relA = [</X>]\n    rel relB = [</Y>]\n}\ndef \"X\" {}\ndef \"Y\" {}\n",
        );
        let root_id = graph.root_id().unwrap();
        let p_prim = sdf::path("/P")?;
        let key = |suffix: &str| TargetMemoKey {
            kind: PropertyTargetKind::Relationship,
            property_suffix: suffix.to_owned(),
        };

        // The first query of each relationship populates its memo on /P's
        // entry.
        cache.relationship_targets(&graph.read_view(), &sdf::path("/P.relA")?)?;
        cache.relationship_targets(&graph.read_view(), &sdf::path("/P.relB")?)?;
        assert!(cache.store.target_memo(&p_prim, &key(".relA")).is_some());
        assert!(cache.store.target_memo(&p_prim, &key(".relB")).is_some());

        let cl = edit_layer(graph.handle(root_id), |e| {
            e.relationship_mut("/P.relA")
                .unwrap()
                .expect("relationship spec")
                .edit_targets()
                .set([sdf::path("/Z").unwrap()])
                .unwrap();
            Ok(())
        })?;
        let mut changes = Changes::new();
        changes.did_change(&cache, &graph, &[LayerChanges::plain(root_id, &cl)]);
        changes.apply(&mut cache, &mut graph);

        assert!(
            cache.store.target_memo(&p_prim, &key(".relA")).is_none(),
            "the edited relationship's memo is cleared"
        );
        assert!(
            cache.store.target_memo(&p_prim, &key(".relB")).is_some(),
            "the sibling relationship's memo survives the suffix-precise clear"
        );
        Ok(())
    }

    /// Targets authored at a prototype's source root translate into the
    /// prototype namespace through the root rebase (`rebase_root`), not into
    /// the canonical instance's (spec 11.3.3 + 12.4).
    #[test]
    fn root_target_remap() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_root_target.usda")?;

        assert_eq!(
            cache.relationship_targets(&graph.read_view(), &proto.append_property("myrel")?)?,
            vec![proto.append_path("Target")?]
        );
        assert_eq!(
            cache.connection_paths(&graph.read_view(), &proto.append_property("inputs:in")?)?,
            vec![proto.append_property("outputs:out")?]
        );
        Ok(())
    }
}
