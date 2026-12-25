//! Prim queries: a prim's own status, its composed fields and metadata, and
//! the names of its children and properties.

use std::collections::{HashMap, HashSet};
use std::iter;

use crate::sdf::schema::{ChildrenKey, FieldKey};
use crate::sdf::{self, Path, SpecType};
use crate::tf::Token;
use crate::vt::Value;

use crate::pcp::asset_resolve::{self, AssetMode, AssetSite};
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::instancing::{Answer, is_prototype_root};
use crate::pcp::layer_graph::{LayerGraph, LayerRead, LayerView};
use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::prim_graph::{ArcType, Node, NodeId, SpecSite};
use crate::pcp::prim_index::PrimIndex;
use crate::pcp::prim_resolve::{Composing, RequiredRule};
use crate::pcp::relocates::apply_child_relocates;
use crate::pcp::value_resolve::SelectedSite;
use crate::pcp::{LayerId, MapFunction, QueryError};

use super::prefetch::Descent;
use super::{EditTargetNodeInfo, IndexCache, IndexedPrim};

impl IndexCache {
    /// Returns `true` if any layer has a spec at the given composed path.
    ///
    /// For property paths (e.g. `/Prim.attr`), checks whether the property
    /// exists in any layer contributing to the owning prim's composition index.
    pub fn has_spec(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.has_spec_at(graph, path)
    }

    /// Whether `path` and every ancestor below the pseudo-root resolve active
    /// (C++ `UsdPrim::IsActive`). An unauthored `active` defaults to `true`, so
    /// an ancestor blocks only by authoring `false`; a path with no prim is
    /// inactive, since nothing exists to be active.
    ///
    /// Mask-independent — the population mask is the stage's policy, applied by
    /// the query gate before this is ever reached — and existence-aware, which
    /// is what separates it from [`Self::is_populated`].
    pub(crate) fn is_active(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_abs_root() {
            return Ok(true);
        }
        if !self.has_object(graph, path)? {
            return Ok(false);
        }
        for ancestor in path.ancestors_below_root() {
            if !self.active_locally(graph, &ancestor)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `path`'s own contribution to its inherited status, or `None` for a
    /// path nothing composes: the inputs a caller combines with the parent's
    /// status as C++ `Usd_PrimData::_ComposeAndCacheFlags` does, read in one
    /// borrow after one redirection onto the index that composes the prim.
    ///
    /// What the prim's opinions say is recorded on its
    /// [`PrimRecord`](crate::pcp::instancing::PrimRecord) under the rule
    /// [`Self::is_populated`] follows, and the load rules decide its payload on
    /// each call. The rules are keyed by the prim's own path, not by the index
    /// it reads through.
    pub(crate) fn own_status(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<OwnStatus>, QueryError> {
        let own = match self.records.get(path).and_then(|record| record.own.known().copied()) {
            Some(hit) => hit,
            None => self.compose_own_status(graph, path)?,
        };
        Ok(own.map(|own| own.include(|| self.is_loaded(path))))
    }

    /// What [`own_status`](Self::own_status) reads of `path`'s opinions, from
    /// the prim that composes it, recorded at `path`. An instance proxy reads
    /// the prototype prim's record, and composes and records it there when it
    /// is missing, unless the composition reported a diagnostic, which every
    /// proxy then reports on its own read.
    fn compose_own_status(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<OwnStatus>, QueryError> {
        let pending_before = self.pending_loads.len();
        let at = &self.effective_path(graph, path)?;
        let own = if let Some(shared) = self.records.get(at).and_then(|record| record.own.known().copied()) {
            shared
        } else {
            let reported = self.query_diagnostics.len();
            let own = self.read_own_status(graph, at)?;
            if at != path && self.query_diagnostics.len() == reported && !self.provisional(at, pending_before) {
                self.record_mut(at).own = Answer::Known(own);
            }
            own
        };
        if !self.provisional(path, pending_before) {
            self.record_mut(path).own = Answer::Known(own);
        }
        Ok(own)
    }

    /// [`OwnStatus::read`] of the prim at `at`, a path already redirected
    /// onto the index that composes it, or `None` where nothing composes.
    fn read_own_status(&mut self, graph: &LayerView<'_>, at: &Path) -> Result<Option<OwnStatus>, QueryError> {
        if !self.has_object_at(graph, at)? {
            return Ok(None);
        }
        let prototype = self.is_prototype(at);
        // No rule anywhere means every path resolves loaded (`LoadRules`'
        // documented default).
        let ruled = !self.load_rules().is_empty();
        let own = OwnStatus::read(prototype, ruled, &mut |field| {
            self.resolve_field_at(graph, at, at, field, AssetMode::Resolve)
        })?;
        Ok(Some(own))
    }

    /// This prim's own composed `active` opinion, defaulting to `true`. The
    /// per-prim read [`Self::is_active`] walks and [`Self::is_populated`] takes
    /// for the prim it is deciding, its ancestors having been decided already.
    fn active_locally(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.active_at(graph, path)
    }

    /// [`active_locally`](Self::active_locally) for a path already redirected
    /// onto the index that composes it, for a caller holding that redirection.
    ///
    /// A prototype root is active whatever its source index says, as C++
    /// `Usd_PrimData` sets it: the instance-local opinion that activated the
    /// instance is inert in the prototype, so the source can read `false`.
    pub(in crate::pcp) fn active_at(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let prototype = self.is_prototype(path);
        read_active(prototype, &mut |field| {
            self.resolve_field_at(graph, path, path, field, AssetMode::Resolve)
        })
    }

    /// Resolves a value over the sites of a property's owning prim, strongest
    /// first, reading each contributing layer live. `path` must be a property
    /// path: it is re-anchored onto each site's node path (crossing the `.`
    /// separator) and `probe` is called with that site's layer and the
    /// re-anchored property path; the first `Some` wins.
    ///
    /// Walks the prim's spec stack ([`PrimIndex::live_spec_sites`]). A property
    /// spec lives under a prim spec in its own layer, and only the layers that
    /// author the prim can author the property. Reading those layers live
    /// keeps results correct after a property spec is authored: authoring a
    /// property never reshapes the owning prim's composition graph, and the
    /// prim index stays valid.
    fn find_property_node<T>(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        mut probe: impl FnMut(&sdf::Layer, &Path) -> Option<T>,
    ) -> Result<Option<T>, QueryError> {
        let prim_path = path.prim_path();
        self.ensure_index(graph, &prim_path)?;
        let Some(index) = self.store.index_at(&prim_path) else {
            return Ok(None);
        };
        // A node's sites are adjacent in the stack. Its re-anchored path is
        // computed once per node.
        let mut anchored: Option<(NodeId, Option<Path>)> = None;
        for (site, node) in index.live_spec_sites() {
            if anchored.as_ref().is_none_or(|(id, _)| *id != site.node) {
                anchored = Some((site.node, path.replace_prefix(&prim_path, node.path())));
            }
            let Some((_, Some(prop_path))) = &anchored else {
                continue;
            };
            if let Some(found) = probe(graph.layer(site.layer), prop_path) {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Like [`Self::has_spec`], but assumes `path` has already been redirected
    /// through [`Self::effective_path`]. Callers that redirected the path
    /// themselves (e.g. [`Self::value_at`]) use this to avoid redirecting
    /// twice.
    pub(in crate::pcp) fn has_spec_at(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_property() {
            return Ok(self
                .find_property_node(graph, path, |layer, p| layer.data().has_spec(p).then_some(()))?
                .is_some());
        }
        self.ensure_index(graph, path)?;
        Ok(self.store.index_at(path).is_some_and(|idx| !idx.is_empty()))
    }

    /// Whether an object composes at `path`: for a property, a spec
    /// ([`Self::has_spec`]); for a prim, a spec or a name among its parent's
    /// composed children. C++ `UsdStage::_ComposeChildren` makes a prim of
    /// each name `PcpPrimIndex::ComputePrimChildNames` gives, so a prim that
    /// a relocation alone names is one with no opinions.
    ///
    /// Reads neither the population mask nor any `active` opinion, as
    /// [`Self::has_spec`] does not.
    pub(crate) fn has_object(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.has_object_at(graph, path)
    }

    /// [`has_object`](Self::has_object) for a path already redirected onto
    /// the index that composes it.
    pub(in crate::pcp) fn has_object_at(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if self.has_spec_at(graph, path)? {
            return Ok(true);
        }
        if !self.is_named(graph, path)? {
            return Ok(false);
        }
        // An absent parent's index can still name the target of a relocation,
        // and gives no prim there.
        match path.parent() {
            Some(parent) if !parent.is_abs_root() => self.has_object_at(graph, &parent),
            _ => Ok(true),
        }
    }

    /// For a prim no layer has a spec for, at a `path` already redirected onto
    /// the index that composes it: whether its parent's composed children hold
    /// its name, on a stage with relocations, which alone can name a prim
    /// without a spec in a well-formed layer. The parent itself may be absent.
    pub(in crate::pcp) fn is_named(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        // A prim with no index waits on a layer, or lies in a prototype no
        // instance has registered, and its parent's names are no answer yet.
        if !graph.has_relocates() || !path.is_prim() || self.is_prototype(path) || !self.is_indexed(path) {
            return Ok(false);
        }
        let (Some(parent), Some(name)) = (path.parent(), path.name()) else {
            return Ok(false);
        };
        if let Some(names) = self.child_sets.get(&parent) {
            return Ok(names.contains(name));
        }
        let pending_before = self.pending_loads.len();
        let names: HashSet<Token> = match self.store.child_names(&parent) {
            Some(names) => names.iter().cloned().collect(),
            None => self.child_names_at(graph, &parent)?.0.into_iter().collect(),
        };
        let named = names.contains(name);
        if !self.provisional(&parent, pending_before) {
            self.child_sets.insert(parent, names);
        }
        Ok(named)
    }

    /// Returns the spec type at a composed path from the strongest site of the
    /// owning prim's spec stack ([`PrimIndex::live_spec_sites`]).
    ///
    /// For a property path the type is read live from those layers (see
    /// [`Self::find_property_node`]), so a property spec authored after this
    /// path was first queried is found.
    pub fn spec_type(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<SpecType>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        if path.is_property() {
            return self.find_property_node(graph, path, |layer, p| layer.data().spec_type(p));
        }
        self.ensure_index(graph, path)?;
        Ok(self.store.index_at(path).and_then(|index| {
            index
                .live_spec_sites()
                .find_map(|(site, node)| graph.layer(site.layer).data().spec_type(node.path()))
        }))
    }

    /// Returns `true` if the composed prim index contains any non-local arc.
    pub(crate) fn has_composition_arc(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        self.ensure_index(graph, path)?;
        Ok(self
            .store
            .index_at(path)
            .is_some_and(|index| index.has_composition_arc()))
    }

    /// Captures the target layer identifier and namespace mapping of the
    /// strongest node on `prim_path` whose arc satisfies `matches`, for
    /// building an arc-based edit target (C++ `UsdEditTarget(UsdPrim, ...)`).
    ///
    /// Considers only nodes that author a spec, in strength order. A variant
    /// node counts as the arc whose target selects it, since the variant holds
    /// opinions of that target prim. Returns `None` when none match. The
    /// mapping is the node's `map_to_root`, and for a node whose site sits
    /// inside a variant it is composed over the node-path qualifier pair
    /// `{site → stripped site}` (C++ `_ComposeMappingForNode`) — map functions
    /// never carry variant selections, so the qualifier must be re-attached for
    /// the edit target to author at the variant-qualified spec path. Oriented
    /// spec → scene, queried in reverse for authoring.
    ///
    /// An instance-proxy path redirects to its shared prototype (the same
    /// [`effective_path`](Self::effective_path) redirection value resolution
    /// uses), so the arc captured is the prototype's, not an instance-local
    /// opinion that composition discards. The returned mapping is oriented in
    /// the namespace of the prototype's canonical instance, where the prototype
    /// composes.
    pub(crate) fn edit_target_node_info(
        &mut self,
        graph: &LayerView<'_>,
        prim_path: &Path,
        matches: impl Fn(ArcType) -> bool,
    ) -> Result<Option<EditTargetNodeInfo>, QueryError> {
        let prim_path = self.effective_path(graph, prim_path)?.prim_path();
        self.ensure_index(graph, &prim_path)?;
        let Some(index) = self.store.index_at(&prim_path) else {
            return Ok(None);
        };
        Ok(index.nodes().find_map(|node| {
            if !node.has_specs() {
                return None;
            }
            // The arc that brings in the prim, past the variants it selects.
            let mut up = iter::successors(Some(node), |node| node.parent().map(|parent| index.node(parent)));
            let introducing = up.find(|node| node.arc() != ArcType::Variant)?;
            matches(introducing.arc()).then(|| {
                // A node inside a variant stores its specs at the qualified
                // site path; compose the qualifier onto the map so the edit
                // target reaches it (C++ `_ComposeMappingForNode`). The
                // qualifier pair adapts the storage location only, so the arc
                // map's root identity survives the composition — composing
                // would otherwise drop it, since the pair itself carries none —
                // keeping paths outside the arc's explicit domain visible to
                // the target, as they are for every other arc whose map has the
                // root identity.
                let mapping = if node.path().has_variant_selection() {
                    let composed = node.map_to_root().compose(&MapFunction::from_pair(
                        node.path().clone(),
                        node.path().strip_variant_selections(),
                    ));
                    if node.map_to_root().has_root_identity() {
                        composed.with_root_identity()
                    } else {
                        composed
                    }
                } else {
                    node.map_to_root().clone()
                };
                // The layer stack the node composes in, captured by value
                // identity so the edit target authors into it exactly rather
                // than re-inferring it from layer membership — a contextual
                // instance's `${VAR}`-resolved members reach a relocate plan
                // unchanged. The value form resolves on any equal-input stage,
                // where a graph-local handle would name an unrelated instance.
                (node.layer_id(), mapping, graph.stack_identity(node.layer_stack_id()))
            })
        }))
    }

    /// Resolves a field value from the strongest opinion across all composition
    /// nodes.
    ///
    /// Layer metadata authored on the pseudo-root is resolved directly from
    /// the root layer and does not compose with sublayers or arcs. The
    /// pseudo-root's `primChildren` field remains a child-list query and is
    /// handled by normal composition.
    pub fn resolve_field(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: &str,
    ) -> Result<Option<Value>, QueryError> {
        self.resolve_field_with(graph, path, field, AssetMode::Resolve)
    }

    /// [`resolve_field`](Self::resolve_field) with `assets` saying whether an
    /// `asset` path in the value is resolved or only anchored.
    pub(crate) fn resolve_field_with(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        let at = &self.effective_path(graph, path)?;
        self.resolve_field_at(graph, path, at, field, assets)
    }

    /// [`resolve_field_with`](Self::resolve_field_with) of `requested`, for a
    /// caller holding `path`, its redirection onto the index that composes it.
    fn resolve_field_at(
        &mut self,
        graph: &LayerView<'_>,
        requested: &Path,
        path: &Path,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        if path.is_abs_root() && field != ChildrenKey::PrimChildren.as_str() {
            let value = graph.shared().root_layer_field(field)?;
            return Ok(match (value, graph.root_id()) {
                // The root layer's metadata takes its asset paths against the
                // root layer, as every other opinion does against its own.
                (Some(value), Some(root)) if assets.reaches(&value) => {
                    let site = AssetSite::in_graph(graph, LayerStackId::ROOT, root, path);
                    Some(self.resolve_asset_values(graph, value, Some(&site), assets))
                }
                (value, _) => value,
            });
        }

        let (prim_path, prop_suffix) = match path.is_property() {
            true => (path.prim_path(), Some(path.property_suffix())),
            false => (path.clone(), None),
        };
        self.ensure_index(graph, &prim_path)?;
        let prim = IndexedPrim {
            requested,
            composed: prim_path,
        };
        self.field_in(graph, &prim, prop_suffix, field, assets)
    }

    /// [`resolve_field_with`](Self::resolve_field_with) of `field` on `prim`,
    /// or on its property `prop_suffix` names, for a prim other than the
    /// pseudo-root.
    pub(crate) fn field_in(
        &mut self,
        graph: &LayerView<'_>,
        prim: &IndexedPrim<'_>,
        prop_suffix: Option<&str>,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        let mut errors = Diagnostics::default();
        let mut value = self
            .cached(prim.path())
            .resolve_field(field, graph, prop_suffix, assets, &mut errors)?;
        self.query_diagnostics.extend(errors);
        self.name_expressions(prim.requested, prim.path(), &mut value);
        Ok(value)
    }

    /// The `field` of `prim`'s property `suffix` that `rule` reads
    /// ([`PrimIndex::required_field`]), or `None` where no spec of the
    /// property exists.
    pub(crate) fn required_in(
        &self,
        graph: &LayerView<'_>,
        prim: &IndexedPrim<'_>,
        suffix: &str,
        field: &str,
        rule: RequiredRule,
    ) -> Result<Option<Value>, QueryError> {
        self.cached(prim.path())
            .required_field(graph.shared(), Some(suffix), field, rule)
    }

    /// Pseudo-root stage metadata, composing the session layers' opinions over
    /// the root layer's (C++ `UsdStage::GetMetadata`, through
    /// `_ComposePseudoRootMetadataImpl`): the strongest wins, dictionaries
    /// merge, and a [`Value::ValueBlock`] blocks weaker opinions.
    ///
    /// See also [`resolve_field`](Self::resolve_field) on the pseudo-root.
    ///
    /// Each opinion's `asset` paths are taken as `assets` says, against the
    /// layer that authored it, before the opinion folds in.
    pub(crate) fn stage_metadata(
        &mut self,
        graph: &LayerView<'_>,
        field: &str,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        let root = Path::abs_root();
        let mut composing = Composing::new();
        for id in graph.stage_metadata_layers() {
            let Some(value) = graph.layer(id).data().try_field(&root, field)? else {
                continue;
            };
            let mut value = value.into_owned();
            if assets.reaches(&value) {
                let site = AssetSite::in_graph(graph, LayerStackId::ROOT, id, &root);
                value = self.resolve_asset_values(graph, value, Some(&site), assets);
            }
            if composing.fold_rooted(value).step().stop() {
                break;
            }
        }
        Ok(composing.close())
    }

    /// Resolves, anchors or evaluates the `asset` paths in `value` as `assets`
    /// says, against `site`, the site the shared value-resolution walk
    /// selected for it.
    pub(super) fn resolve_asset_at(
        &mut self,
        graph: &LayerGraph,
        value: Option<Value>,
        site: &SelectedSite,
        assets: AssetMode,
    ) -> Option<Value> {
        let asset_site = value
            .as_ref()
            .filter(|value| assets.reaches(value))
            .map(|_| AssetSite::in_graph(graph, site.layer_stack, site.layer, &site.query_path));
        value.map(|value| self.resolve_asset_values(graph, value, asset_site.as_ref(), assets))
    }

    /// Fills the evaluated and resolved paths on an `asset` value authored at
    /// `site`, recording any expression failure in the cache's query
    /// diagnostics — the error channel a value query has, since it answers
    /// through a value rather than a diagnostic.
    ///
    /// The seam a value read after its walk shares: a sample map through the
    /// provenance its resolver carries out, and a value replayed from a cached
    /// [`AttributeValueSource::TimeSamples`](crate::pcp::AttributeValueSource::TimeSamples)
    /// through the stage. A clip resolves against its own layer inside the clip
    /// cache instead, and merges its diagnostics into the same query
    /// diagnostics.
    pub(crate) fn resolve_asset_values(
        &mut self,
        graph: &LayerGraph,
        value: Value,
        site: Option<&AssetSite>,
        assets: AssetMode,
    ) -> Value {
        let mut errors = Diagnostics::default();
        let resolved = asset_resolve::resolve_values(graph, value, site, assets, &mut errors);
        self.query_diagnostics.extend(errors);
        resolved
    }

    /// Returns the composed `apiSchemas` list for a prim: the items of the
    /// generic list-op fold over the field.
    pub fn api_schemas(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        match self.index(graph, path)?.resolve_field(
            FieldKey::ApiSchemas.as_str(),
            graph,
            None,
            AssetMode::Resolve,
            &mut Diagnostics::default(),
        )? {
            Some(Value::TokenListOp(op)) => Ok(op.into_items(sdf::ListOpType::Explicit)),
            _ => Ok(Vec::new()),
        }
    }

    /// Resolves the `clipSets` strength-ordering list-op on the prim at `path`,
    /// folding the list-op edits across every contributing layer (spec 12.2.6).
    /// `None` when `clipSets` is unauthored (clip sets fall back to name
    /// order).
    pub fn clip_sets_list_op(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Option<sdf::StringListOp>, QueryError> {
        self.index(graph, path)?.clip_sets_list_op(graph)
    }

    /// Returns the composed list of child names for a prim path (C++
    /// `PcpPrimIndex::ComputePrimChildNames`'s `nameOrder` out-param).
    ///
    /// The names of a prim whose index is not instanceable, which is no
    /// instance wherever the population reaches, are memoized on the cached
    /// entry of the prim whose index composes them
    /// ([`PrimEntry::children`](crate::pcp::prim_index::PrimEntry::children)).
    /// The instance proxies standing for one prototype prim compose its names
    /// once, and a change to the population keeps them. A
    /// [`provisional`](Self::provisional) answer is not memoized.
    pub fn prim_children(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        let pending_before = self.pending_loads.len();
        let at = &self.effective_path(graph, path)?;
        let names = if let Some(names) = self.store.child_names(at) {
            names.to_vec()
        } else {
            let names = self.child_names_at(graph, at)?.0;
            if !self.cached_instanceable(graph, at)? && !self.provisional(at, pending_before) {
                self.store.set_child_names(at, names.as_slice().into());
            }
            names
        };
        // Filtered here, where the list is produced, so no caller can compose a
        // child list the population mask has not been applied to — C++ masks
        // inside `_ComposeChildren` for the same reason. Activeness is applied
        // by [`Self::populated_children`].
        Ok(self.filter_child_names(path, names))
    }

    /// Composes a prim's child names alongside the names prohibited at it (C++
    /// `PcpPrimIndex::ComputePrimChildNames` / `_ComposePrimChildNames`, whose
    /// `nameOrder` and `prohibitedNames` out-params this returns as a pair),
    /// the prohibited names in the normative element order (spec §8.2), as
    /// [`child_names_at`](Self::child_names_at) composes them at the prim
    /// whose index composes `path`.
    pub fn compute_prim_child_names(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Token>, Vec<Token>), QueryError> {
        let path = &self.effective_path(graph, path)?;
        let (names, prohibited) = self.child_names_at(graph, path)?;
        let mut prohibited: Vec<Token> = prohibited.into_iter().collect();
        // Order the prohibited set the same way as the child names (spec §8.2),
        // so the two outputs of this function stay consistent.
        prohibited.sort_by(|a, b| sdf::element_cmp(a.as_str(), b.as_str()));
        Ok((names, prohibited))
    }

    /// The fold [`compose_child_names`] runs over the index of `path`, a path
    /// already redirected onto the index that composes it. On an instance
    /// prim, locally-authored children are dropped (spec 11.3.3) so the
    /// children come only from the composition arcs.
    fn child_names_at(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<(Vec<Token>, HashSet<Token>), QueryError> {
        self.ensure_index(graph, path)?;

        // An instance's children, and its prototype's, come only from the nodes
        // that bring content to share (spec 11.3.3).
        let shared = is_prototype_root(path) || self.is_instance(graph, path)?;
        Ok(compose_child_names(self.cached(path), graph.shared(), shared))
    }

    /// Returns the composed list of property names for a prim path.
    ///
    /// Merges `propertyChildren` weakest-to-strongest. `propertyOrder` is not
    /// applied: USD value resolution ignores `reorder properties` (C++
    /// `_ComposePrimPropertyNames` passes a null order field in USD mode), so
    /// composed property order follows authoring order alone.
    pub fn prim_properties(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.composed_property_names(graph, path)
    }

    /// Returns the composed property names of a prim path, as
    /// [`Self::prim_properties`] orders them, each with the spec type its
    /// strongest spec authors (`None` where that layer lists the name without
    /// holding its spec).
    pub(crate) fn prim_property_kinds(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Vec<(Token, Option<SpecType>)>, QueryError> {
        let path = &self.effective_path(graph, path)?;
        self.ensure_index(graph, path)?;
        let index = self.cached(path);
        let mut names: Vec<Token> = Vec::new();
        // The strongest site listing each name, by position in `names`. The
        // fold runs weakest to strongest, and each listing replaces the one
        // before.
        let mut strongest: Vec<(&Path, LayerId)> = Vec::new();
        let mut position: HashMap<Token, usize> = HashMap::new();
        fold_property_children(index, graph, |name, node, site| {
            if let Some(&at) = position.get(name) {
                strongest[at] = (node.path(), site.layer);
            } else {
                position.insert(name.clone(), names.len());
                names.push(name.clone());
                strongest.push((node.path(), site.layer));
            }
        });
        Ok(names
            .into_iter()
            .zip(strongest)
            .map(|(name, (prim, layer))| {
                let kind = prim
                    .append_property(&name)
                    .ok()
                    .and_then(|property| graph.layer(layer).data().spec_type(&property));
                (name, kind)
            })
            .collect())
    }

    /// Composes a prim's property names across its composition index, folding
    /// `propertyChildren` weakest-to-strongest (C++
    /// `_ComposePrimPropertyNames`).
    ///
    /// Nodes are visited weakest first (the reverse of strength order), and
    /// within each node its contributing layers weakest first; each layer
    /// appends its not-yet-seen names in authored order, so a name keeps its
    /// weakest position. `propertyOrder` is not applied — USD value resolution
    /// ignores `reorder properties` — so composed property order follows
    /// authoring order alone. The recursive build already grafts
    /// inherit/specialize/reference targets with their subtrees, so this single
    /// structural walk covers class properties with no separate target
    /// rediscovery.
    fn composed_property_names(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        self.ensure_index(graph, path)?;

        let index = self.cached(path);
        let mut result: Vec<Token> = Vec::new();
        let mut seen: HashSet<Token> = HashSet::new();
        // `seen` dedups names in O(1) while `result` preserves the
        // weakest-position order.
        fold_property_children(index, graph, |name, _, _| {
            if seen.insert(name.clone()) {
                result.push(name.clone());
            }
        });
        Ok(result)
    }
}

/// A prim's own contribution to its inherited status: the inputs C++
/// `Usd_PrimData::_ComposeAndCacheFlags` reads from the prim itself before
/// combining them with its parent's flags, which [`IndexCache::own_status`]
/// answers in one borrow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OwnStatus {
    /// The prim's composed `active`, `true` when unauthored.
    pub active: bool,
    /// Whether the prim's specifier defines it (`def` or `class`).
    pub defining: bool,
    /// Whether the prim's specifier is `class`.
    pub class: bool,
    /// Whether the load rules include the prim's own payload: `true` for a
    /// prim without one, and under no rules at all.
    pub payload_included: bool,
}

impl OwnStatus {
    /// The own status of a prim that composes, each field resolved through
    /// `read`, short of the load rules: when `ruled`, a prim with a payload
    /// reads as excluded, for [`include`](Self::include) to decide. A
    /// prototype root (`prototype`) reads no opinions: it is an active `def`
    /// without a payload, as C++ `Usd_PrimData` sets it.
    pub(crate) fn read(
        prototype: bool,
        ruled: bool,
        read: &mut impl FnMut(&str) -> Result<Option<Value>, QueryError>,
    ) -> Result<Self, QueryError> {
        if prototype {
            return Ok(Self {
                active: true,
                defining: true,
                class: false,
                payload_included: true,
            });
        }
        let active = read_active(false, read)?;
        let specifier = read(FieldKey::Specifier.as_str())?
            .map(sdf::Specifier::try_from)
            .transpose()?;
        let payload_included = !ruled || !read_has_payload(read)?;
        Ok(Self {
            active,
            defining: matches!(specifier, Some(sdf::Specifier::Def | sdf::Specifier::Class)),
            class: specifier == Some(sdf::Specifier::Class),
            payload_included,
        })
    }

    /// The status with the load rules' answer for a prim whose payload they
    /// decide, which `loaded` gives and is asked for only then.
    pub(crate) fn include(mut self, loaded: impl FnOnce() -> bool) -> Self {
        if !self.payload_included {
            self.payload_included = loaded();
        }
        self
    }

    /// Whether a walk pruning by `descent` descends below the prim, unless
    /// the prim is an instance: it is active and passes each of `descent`'s
    /// tests.
    pub(crate) fn descends(&self, descent: Descent) -> bool {
        self.active
            && (self.payload_included || !descent.loaded)
            && (self.defining || !descent.defined)
            && (!self.class || !descent.concrete)
    }
}

/// Calls `visit` with each name a prim's contributing sites list in
/// `propertyChildren`, with the node and site listing it, weakest to strongest:
/// contributing nodes in reverse strength order and, within each, its
/// spec-authoring layers (its run, strongest first) reversed. Each site's
/// names come in authored order.
fn fold_property_children<'a>(
    index: &'a PrimIndex,
    graph: &LayerView<'_>,
    mut visit: impl FnMut(&Token, Node<'a>, &'a SpecSite),
) {
    let field = ChildrenKey::PropertyChildren.as_str();
    for (node, run) in index.spec_runs_weakest_first() {
        if !node.can_contribute_specs() {
            continue;
        }
        for site in run.iter().rev() {
            let Ok(Some(value)) = graph.layer(site.layer).data().try_field(node.path(), field) else {
                continue;
            };
            if let Value::TokenVec(names) = value.as_ref() {
                for name in names {
                    visit(name, node, site);
                }
            }
        }
    }
}

/// The child names `index` composes, in order, and the names prohibited at
/// it, read from `layers`. `local` marks the instance-local nodes of an
/// instance prim, whose opinions it skips.
///
/// The composition graph is walked weakest-to-strongest. At each contributing
/// node, the relocates authored in that node's layer stack are applied to the
/// names contributed so far (`relocates::apply_child_relocates`) — a child
/// renamed within the same parent keeps the source's position, a child
/// relocated to a different parent is removed, and a child relocated in from
/// elsewhere is appended in the normative element order (spec §8.2) — and then
/// the node's own `primChildren` / `primOrder` compose over the running order
/// (mirroring C++ `_ComposePrimChildNamesAtNode`). Every relocation source
/// becomes a prohibited name, removed from the final order.
///
/// Within a node, the contributing layers fold weakest-first: each appends
/// its not-yet-seen names in authored order, then its `primOrder` opinion
/// reshuffles the running list, so several sublayers can contribute partial
/// orderings. The recursive build already grafts inherit/specialize/reference
/// targets with their subtrees, so a single structural walk covers class
/// children.
///
/// Where `shared`, the prim is an instance or a prototype root, and only the
/// nodes that bring content to share give names and relocations (C++
/// `_ComposePrimChildNamesForInstance`).
pub(super) fn compose_child_names(
    index: &PrimIndex,
    layers: LayerRead<'_>,
    shared: bool,
) -> (Vec<Token>, HashSet<Token>) {
    let mut name_order: Vec<Token> = Vec::new();
    let mut name_set: HashSet<Token> = HashSet::new();
    let mut prohibited: HashSet<Token> = HashSet::new();

    // Contributing nodes are walked in reverse strength order (weak-to-
    // strong) — the order in which C++ `_ComposePrimChildNames` finishes each
    // node, visiting every descendant before its ancestor. A non-contributing
    // node (inert or culled) is skipped (C++ `_ComposePrimChildNamesAtNode`'s
    // `CanContributeSpecs` guard): an inert relocate placeholder or salted-
    // earth source must not inject names or relocates at its site.
    let runs = index
        .spec_runs_weakest_first()
        .filter(|(node, _)| node.can_contribute_specs() && (!shared || node.is_shared_content()));

    for (node, run) in runs {
        // Apply this node's layer-stack relocates to the names contributed so
        // far, then compose the node's own children on top. A relocation
        // source is always a namespace child introduced by a composition arc
        // (a strictly weaker node), so by the time this node's relocates run
        // the source name is already in `name_order`; the relocates therefore
        // correctly run before this node's own `primChildren` fold.
        //
        // The pairs are the authored ones (C++
        // `GetIncrementalRelocatesSourceToTarget`): one whose source is
        // another's target is a conflict and takes no part.
        if let Some(relocates) = layers.relocates(node.layer_stack_id()) {
            let pairs = relocates
                .of_children(node.path())
                .map(|relocate| (&relocate.source, &relocate.target));
            apply_child_relocates(node.path(), pairs, &mut name_order, &mut name_set, &mut prohibited);
        }
        // The layers that author the prim fold weakest-first; the run is
        // strongest-first, so it is reversed here.
        for site in run.iter().rev() {
            let layer_data = layers.layer(site.layer).data();
            append_unseen_names(
                layer_data,
                node.path(),
                ChildrenKey::PrimChildren,
                &mut name_order,
                &mut name_set,
            );
            if let Ok(Some(order)) = layer_data.try_field(node.path(), FieldKey::PrimOrder.as_str())
                && let Value::TokenVec(order) = order.as_ref()
            {
                sdf::apply_ordering(&mut name_order, order);
            }
        }
    }

    // Names relocated away cannot reappear here (C++ removes the prohibited
    // set from the composed order after the walk).
    if !prohibited.is_empty() {
        name_order.retain(|name| !prohibited.contains(name));
    }
    (name_order, prohibited)
}

/// Appends a layer's not-yet-seen `field` children to `order` in authored
/// order, recording each in `seen`. A name already present keeps its weaker
/// position. The prim-name fold's append step ([`compose_child_names`], C++
/// `PcpComposeSiteChildNames`).
fn append_unseen_names(
    layer: &dyn sdf::AbstractData,
    path: &Path,
    field: ChildrenKey,
    order: &mut Vec<Token>,
    seen: &mut HashSet<Token>,
) {
    if let Ok(Some(names)) = layer.try_field(path, field.as_str())
        && let Value::TokenVec(names) = names.as_ref()
    {
        for name in names {
            if seen.insert(name.clone()) {
                order.push(name.clone());
            }
        }
    }
}

/// Whether `payload` names a target, by asset path or prim path.
fn payload_has_target(payload: &sdf::Payload) -> bool {
    !payload.asset_path.is_empty() || !payload.prim_path.is_empty()
}

/// A prim's own `active`, from the field `read` resolves: `true` when none
/// is authored, and for a prototype root, which reads no opinions.
pub(super) fn read_active(
    prototype: bool,
    read: &mut impl FnMut(&str) -> Result<Option<Value>, QueryError>,
) -> Result<bool, QueryError> {
    if prototype {
        return Ok(true);
    }
    match read(FieldKey::Active.as_str())? {
        Some(value) => Ok(bool::try_from(value)?),
        None => Ok(true),
    }
}

/// Whether a non-empty `payload` opinion composes at a prim's own sites,
/// from the field `read` resolves.
fn read_has_payload(read: &mut impl FnMut(&str) -> Result<Option<Value>, QueryError>) -> Result<bool, QueryError> {
    Ok(match read(FieldKey::Payload.as_str())? {
        Some(Value::Payload(payload)) => payload_has_target(&payload),
        Some(Value::PayloadListOp(op)) => op.reduced().flatten().iter().any(payload_has_target),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use crate::Result;

    use super::*;
    use crate::pcp::index_cache::tests::{
        collected_stack, fresh_cache, in_memory_stack, manifest_dir, parse_named_layer, prototype_of_a,
        single_layer_stack,
    };

    /// A child reachable only through a chain of local-class inherits composes
    /// its own inherited grandchildren: `SymArmRig` inherits `_Class_ArmRig`
    /// (whose `ArmRegion` over inherits `Body/_class_Region`), so
    /// `SymArmRig/ArmRegion` must expose `Region`.
    #[test]
    fn inherited_child_chain_composes() -> Result<()> {
        let root = format!(
            "{}vendor/core-spec-supplemental-release_dec2025/composition/tests/assets/\
             TrickyLocalClassHierarchyWithRelocates_root/usda/root.usd",
            env!("CARGO_WORKSPACE_DIR")
        );
        let (graph, mut cache) = collected_stack(&root);
        let arm_region = sdf::path("/C_1/ArmsRig/SymArmRig/ArmRegion")?;
        assert!(
            cache
                .prim_children(&graph.read_view(), &arm_region)?
                .iter()
                .any(|t| t.as_str() == "Region"),
            "deep local-class inherit chain must surface the inherited grandchild"
        );
        Ok(())
    }

    /// Child names fold weakest-to-strongest, reapplying each layer's
    /// `primOrder` as it merges. `sub.usda` (weaker) authors `a b c` reordered
    /// to `c b a`; `root.usda` (stronger) adds `d` and reorders `a d`. The fold
    /// yields `[c, b, a, d]` — a strongest-`primOrder`-wins union would instead
    /// give `[a, d, b, c]`.
    #[test]
    fn child_names_fold_weak_to_strong() -> Result<()> {
        let root = format!("{}/fixtures/child_order_fold/root.usda", manifest_dir());
        let (graph, mut cache) = collected_stack(&root);
        let children = cache.prim_children(&graph.read_view(), &sdf::path("/P")?)?;
        assert_eq!(
            children.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
            ["c", "b", "a", "d"]
        );
        Ok(())
    }

    /// A prototype-namespace path asked about before any instance registers
    /// its prototype composes nothing, and the answer is not kept: once
    /// `/A/Mid` registers the prototype, the same queries see its content.
    #[test]
    fn prototype_path_before_registration() -> Result<()> {
        let root = format!("{}/fixtures/instancing_deep.usda", manifest_dir());
        let (graph, mut cache) = single_layer_stack(&root);
        let mid = sdf::path("/__Prototype_1/Mid")?;
        assert!(!cache.is_populated(&graph.read_view(), &mid)?);
        assert_eq!(cache.effective_prim(&graph.read_view(), &mid)?, mid);
        assert!(cache.own_status(&graph.read_view(), &mid)?.is_none());

        assert_eq!(cache.effective_prim(&graph.read_view(), &sdf::path("/A/Mid")?)?, mid);
        assert!(
            cache.is_populated(&graph.read_view(), &mid)?,
            "the registered prototype holds Mid"
        );
        assert_eq!(cache.effective_prim(&graph.read_view(), &mid)?, mid);
        assert!(
            cache
                .own_status(&graph.read_view(), &mid)?
                .is_some_and(|own| own.active)
        );
        Ok(())
    }

    /// A relocation's name makes a prim beneath a parent that exists, and
    /// none beneath one that does not.
    #[test]
    fn relocation_named_parent() -> Result<()> {
        let (graph, mut cache) = in_memory_stack(
            "#usda 1.0\n(\n    relocates = { </A/X>: </B/K>, </A/Y>: </Missing/Gone> }\n)\ndef \"A\" {}\ndef \"B\" {}\n",
        );
        for (path, exists) in [("/B/K", true), ("/Missing", false), ("/Missing/Gone", false)] {
            let path = sdf::path(path)?;
            assert_eq!(cache.has_object(&graph.read_view(), &path)?, exists, "{path}");
            assert_eq!(cache.is_active(&graph.read_view(), &path)?, exists, "{path}");
            assert!(!cache.has_spec(&graph.read_view(), &path)?, "{path}");
        }
        Ok(())
    }

    /// Every opinion authored on a prototype's referenced source is in the
    /// prototype's index, the one the stage reads as empty for the root (spec
    /// 11.3.3).
    #[test]
    fn root_source_opinions() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_root_empty.usda")?;

        assert_eq!(
            cache.resolve_field(&graph.read_view(), &proto, FieldKey::TypeName.as_str())?,
            Some(Value::Token("Scope".into()))
        );
        assert_eq!(
            cache.api_schemas(&graph.read_view(), &proto)?,
            vec![Token::from("ExampleAPI")]
        );
        assert_eq!(
            cache
                .time_samples(
                    &graph.read_view(),
                    &proto.append_property("animated")?,
                    AssetMode::Resolve,
                    false
                )?
                .map(|samples| samples.len()),
            Some(2)
        );
        assert_eq!(
            cache.relationship_targets(&graph.read_view(), &proto.append_property("myrel")?)?,
            vec![proto.append_path("Child")?]
        );
        assert_eq!(
            cache.connection_paths(&graph.read_view(), &proto.append_property("inputs:in")?)?,
            vec![proto.append_property("outputs:out")?]
        );
        assert_eq!(
            cache.variant_selections(&graph.read_view(), &proto)?,
            vec![("v".to_string(), "x".to_string())]
        );
        assert!(!cache.prim_stack(&graph.read_view(), &proto)?.is_empty());
        assert!(cache.has_composition_arc(&graph.read_view(), &proto)?);
        Ok(())
    }

    /// A prototype root is active and populated whatever its source says: the
    /// instance's `active = true` is instance-local, so the source index still
    /// reads the referenced `false` (spec 11.3.3).
    #[test]
    fn root_active_over_source() -> Result<()> {
        let (graph, mut cache, proto) = prototype_of_a("instancing_inactive_source.usda")?;

        assert_eq!(
            cache.resolve_field(&graph.read_view(), &proto, FieldKey::Active.as_str())?,
            Some(Value::Bool(false)),
            "the source keeps the referenced opinion"
        );
        assert!(cache.is_active(&graph.read_view(), &proto)?);
        assert!(cache.is_populated(&graph.read_view(), &proto.append_path("Child")?)?);
        Ok(())
    }

    /// Builds a sublayer chain authoring `opinions[i]` (strongest first) as
    /// `field` on `/World` of layer `i`.
    fn stacked_graph(field: &str, opinions: &[Value]) -> Result<(LayerGraph, Path)> {
        let world = sdf::path("/World")?;
        let mut layers = Vec::new();
        for (i, opinion) in opinions.iter().enumerate() {
            let text = if i + 1 < opinions.len() {
                format!(
                    "#usda 1.0\n(\n    subLayers = [@layer{}.usda@]\n)\nover \"World\" {{}}\n",
                    i + 1
                )
            } else {
                "#usda 1.0\ndef \"World\" {}\n".to_string()
            };
            let mut layer = parse_named_layer(&format!("layer{i}.usda"), &text);
            layer
                .edit(|l| {
                    l.data_mut().set_field(&world, field, opinion.clone());
                    Ok(())
                })
                .expect("authored");
            layers.push(layer);
        }
        Ok((LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::default()), world))
    }

    /// The field resolved across that stack.
    fn resolve_stacked(field: &str, opinions: &[Value]) -> Result<Option<Value>> {
        let (graph, world) = stacked_graph(field, opinions)?;
        Ok(fresh_cache().resolve_field(&graph.read_view(), &world, field)?)
    }

    /// A custom metadata field authored as a list op composes by folding its
    /// edits across layers (spec 12.2.6), resolving to a baked explicit list
    /// op.
    #[test]
    fn custom_list_op_folds() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "order",
                &[
                    Value::IntListOp(sdf::ListOp::prepended(vec![1])),
                    Value::IntListOp(sdf::ListOp::explicit(vec![2, 3])),
                ]
            )?,
            Some(Value::IntListOp(sdf::ListOp::explicit(vec![1, 2, 3])))
        );
        Ok(())
    }

    /// A path expression's `%_` composes the next-weaker opinion in, and the
    /// walk stops once no weaker reference remains.
    #[test]
    fn path_expr_composes_weaker() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/add// %_")),
                    Value::PathExpression(sdf::PathExpression::parse("/base//")),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/add// /base//")))
        );

        // Without a weaker reference the strongest opinion stands alone.
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/strong//")),
                    Value::PathExpression(sdf::PathExpression::parse("/base//")),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/strong//")))
        );
        Ok(())
    }

    /// A value block stops the `%_` chain; the surviving weaker reference
    /// resolves to the empty expression.
    #[test]
    fn path_expr_block_finalizes() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/add// %_")),
                    Value::ValueBlock,
                    Value::PathExpression(sdf::PathExpression::parse("/base//")),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/add//")))
        );
        Ok(())
    }

    /// An expression authored across an external reference arc translates
    /// into the root namespace, and an atom outside the arc's domain drops to
    /// nothing.
    #[test]
    fn path_expr_maps_across_reference() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Inst\" ( references = @ref.usda@</Class> ) {}\n",
        );
        let mut reference = parse_named_layer("ref.usda", "#usda 1.0\ndef \"Class\" {}\n");
        let class = sdf::path("/Class")?;
        reference
            .edit(|l| {
                l.data_mut().set_field(
                    &class,
                    "expr",
                    Value::PathExpression(sdf::PathExpression::parse("/Class/child// /Class/Sets// /Elsewhere//")),
                );
                Ok(())
            })
            .unwrap();

        let graph = LayerGraph::from_layers(vec![root, reference], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        assert_eq!(
            cache.resolve_field(&graph.read_view(), &sdf::path("/Inst")?, "expr")?,
            Some(Value::PathExpression(sdf::PathExpression::parse(
                "/Inst/child// /Inst/Sets//"
            )))
        );
        Ok(())
    }

    /// A weaker opinion authored as a plain string parses into the `%_`
    /// chain, matching the lenient reads collection queries accept.
    #[test]
    fn path_expr_weaker_string() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "expr",
                &[
                    Value::PathExpression(sdf::PathExpression::parse("/add// %_")),
                    Value::String("/base//".to_string()),
                ]
            )?,
            Some(Value::PathExpression(sdf::PathExpression::parse("/add// /base//")))
        );
        Ok(())
    }

    /// Array elements translate across a reference arc like the scalar form,
    /// and a surviving `%_` in an element resolves to the empty expression.
    #[test]
    fn path_expr_vec_maps() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Inst\" ( references = @ref.usda@</Class> ) {}\n",
        );
        let mut reference = parse_named_layer("ref.usda", "#usda 1.0\ndef \"Class\" {}\n");
        let class = sdf::path("/Class")?;
        reference
            .edit(|l| {
                l.data_mut().set_field(
                    &class,
                    "exprs",
                    Value::PathExpressionVec(
                        vec![
                            sdf::PathExpression::parse("/Class/child//"),
                            sdf::PathExpression::parse("/Class/Sets// %_"),
                        ]
                        .into(),
                    ),
                );
                Ok(())
            })
            .unwrap();

        let graph = LayerGraph::from_layers(vec![root, reference], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        assert_eq!(
            cache.resolve_field(&graph.read_view(), &sdf::path("/Inst")?, "exprs")?,
            Some(Value::PathExpressionVec(
                vec![
                    sdf::PathExpression::parse("/Inst/child//"),
                    sdf::PathExpression::parse("/Inst/Sets//"),
                ]
                .into()
            ))
        );
        Ok(())
    }

    /// A value block between list-op opinions stops the weaker edits while the
    /// stronger ones still compose.
    #[test]
    fn list_op_block_stops_weaker() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                "order",
                &[
                    Value::IntListOp(sdf::ListOp::prepended(vec![1])),
                    Value::ValueBlock,
                    Value::IntListOp(sdf::ListOp::explicit(vec![2])),
                ]
            )?,
            Some(Value::IntListOp(sdf::ListOp::explicit(vec![1])))
        );
        Ok(())
    }

    /// A field composed by dedicated machinery keeps its raw strongest opinion
    /// under generic resolution: the fold never reshapes `default`, whose
    /// value resolution is strongest-wins.
    #[test]
    fn default_field_never_folds() -> Result<()> {
        let strongest = Value::TokenListOp(sdf::ListOp::prepended(vec![Token::new("a")]));
        assert_eq!(
            resolve_stacked(
                FieldKey::Default.as_str(),
                &[
                    strongest.clone(),
                    Value::TokenListOp(sdf::ListOp::explicit(vec![Token::new("b")])),
                ]
            )?,
            Some(strongest)
        );
        Ok(())
    }

    /// `apiSchemas` is declared token-list-op by the core schema, so an
    /// ill-typed strongest opinion (a backend storing the field as a plain
    /// vec) is skipped and the conformant weaker edits still compose.
    #[test]
    fn api_schemas_skips_ill_typed() -> Result<()> {
        assert_eq!(
            resolve_stacked(
                FieldKey::ApiSchemas.as_str(),
                &[
                    Value::TokenVec(vec![Token::new("IllTypedAPI")].into()),
                    Value::TokenListOp(sdf::ListOp::prepended(vec![Token::new("GoodAPI")])),
                ]
            )?,
            Some(Value::TokenListOp(sdf::ListOp::explicit(vec![Token::new("GoodAPI")])))
        );
        Ok(())
    }
}
