//! Edit targets: where authored opinions land, and the mapping from a
//! scene path to the spec path a write targets.

use std::cell::OnceCell;
use std::thread;

use crate::usd::composition;
use crate::{Result, pcp, sdf, vt};

use super::{Stage, StageAuthoringError};

/// Identifies which layer in a [`Stage`] receives authored opinions, and how
/// stage-namespace paths map into that layer's namespace.
///
/// Subset of C++ `UsdEditTarget`. Like C++, it pairs a target layer with a
/// `PcpMapFunction` (`mapping`) that translates a scene (stage-namespace) path
/// into the spec (layer-namespace) path actually authored. For a plain local
/// target the mapping is the identity, so authoring writes to the target layer
/// using the composed path verbatim. A variant target (see
/// [`for_local_direct_variant`](Self::for_local_direct_variant)) carries a
/// mapping that inserts the `{set=sel}` segment so child opinions land inside
/// the variant. An arc target (see
/// [`Stage::edit_target_for_node`](Stage::edit_target_for_node)) carries the
/// referencing/inheriting arc's `map_to_root`, so authoring writes into the
/// arc's source layer.
#[derive(Debug, Clone, PartialEq)]
pub struct EditTarget {
    /// The layer this target writes to. Named by strings (not a
    /// [`pcp::LayerId`]) so the constructor needs no graph and the target
    /// stays valid across layer remove/re-add; it is resolved to the graph
    /// handle at author time.
    layer: TargetLayer,
    /// Maps the layer (spec) namespace to the stage (scene) namespace — the
    /// same orientation as [`pcp::Node`]'s `map_to_root`.
    /// Authoring queries it in reverse via
    /// [`map_to_spec_path`](Self::map_to_spec_path). Identity for a local
    /// target, so the default authoring path is unchanged.
    mapping: pcp::MapFunction,
    /// Identity of the stage's root layer stack this target was constructed
    /// against, or `None` for a stage-agnostic target
    /// ([`for_layer`](Self::for_layer) /
    /// [`for_local_direct_variant`](Self::for_local_direct_variant)). A `Some`
    /// target applied to a stage with a different identity is rejected by
    /// [`set_edit_target`](Stage::set_edit_target), so an arc target built
    /// against one stage's composition can't silently retarget another's.
    layer_stack: Option<pcp::LayerStackIdentifier>,
    /// The value identity of the layer stack this target authors into, captured
    /// from the target node when known
    /// ([`edit_target_for_node`](Stage::edit_target_for_node); boxed to keep
    /// the struct small), or `None` for a target whose stack the namespace
    /// editor infers from layer membership ([`for_layer`](Self::for_layer) /
    /// [`for_local_direct_variant`](Self::for_local_direct_variant)). An arc
    /// target records it so a relocate synthesized for it lands in the right
    /// stack even when the referenced asset is also a root sublayer — a case
    /// membership alone cannot disambiguate. Carried by value — not as a
    /// graph-local `LayerStackId` — because an `EditTarget` transfers between
    /// stages with equal composition inputs, whose graphs number their stacks
    /// independently; the captured (possibly contextual) stack then resolves by
    /// content wherever the target is installed.
    authoring_stack: Option<Box<pcp::StackIdentity>>,
}

/// Composition arc kind selecting which arc on a prim an arc-based
/// [`EditTarget`] writes into (C++ `UsdEditTarget::Reference` / `Inherit` /
/// `Specialize` / `Payload`). Built via
/// [`Stage::edit_target_for_node`](Stage::edit_target_for_node) or
/// [`Prim::edit_target_for_arc`](crate::usd::Prim::edit_target_for_arc).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EditTargetArc {
    /// A reference arc.
    Reference,
    /// A payload arc (the payload must be loaded to contribute a node).
    Payload,
    /// An inherit arc.
    Inherit,
    /// A specialize arc.
    Specialize,
}

impl EditTargetArc {
    /// Whether this selector matches a composed node's arc type.
    fn matches(self, arc: pcp::ArcType) -> bool {
        matches!(
            (self, arc),
            (EditTargetArc::Reference, pcp::ArcType::Reference)
                | (EditTargetArc::Payload, pcp::ArcType::Payload)
                | (EditTargetArc::Inherit, pcp::ArcType::Inherit)
                | (EditTargetArc::Specialize, pcp::ArcType::Specialize)
        )
    }
}

impl EditTarget {
    /// Edit target pointing at the layer with the given identifier, with an
    /// identity path mapping (scene path == spec path).
    pub fn for_layer(layer_identifier: impl Into<String>) -> Self {
        Self {
            layer: TargetLayer::named(layer_identifier.into()),
            mapping: pcp::MapFunction::identity(),
            layer_stack: None,
            authoring_stack: None,
        }
    }

    /// The target writing to `layer` through `mapping`, tagged with `stack`,
    /// the layer stack identity of the stage it belongs to.
    pub(super) fn bound(layer: &sdf::LayerHandle, mapping: pcp::MapFunction, stack: pcp::LayerStackIdentifier) -> Self {
        Self {
            layer: TargetLayer {
                identifier: layer.identifier().to_owned(),
                location: Some(layer.location().to_owned()),
            },
            mapping,
            layer_stack: Some(stack),
            authoring_stack: None,
        }
    }

    /// Edit target that routes authoring into a local variant. `var_sel_path`
    /// is the variant-selection prim path (e.g. `/Prim{set=sel}`) on the
    /// target layer; child prim and property opinions authored at the stripped
    /// scene path (`/Prim/child`) land at `/Prim{set=sel}child` in the layer.
    ///
    /// Mirrors C++ `UsdEditTarget::ForLocalDirectVariant`. Paths outside the
    /// variant prim map to themselves, so authoring elsewhere is unaffected.
    pub fn for_local_direct_variant(
        layer_identifier: impl Into<String>,
        var_sel_path: impl sdf::IntoPath,
    ) -> Result<Self, sdf::PathParseError> {
        let var_sel_path = sdf::try_into_path(var_sel_path)?;
        let stripped = var_sel_path.strip_variant_selections();
        Ok(Self {
            layer: TargetLayer::named(layer_identifier.into()),
            mapping: pcp::MapFunction::from_pair_identity(var_sel_path, stripped),
            layer_stack: None,
            authoring_stack: None,
        })
    }

    /// [`for_local_direct_variant`](Self::for_local_direct_variant) on the
    /// layer `local` writes to, which it names as `local` does.
    pub(in crate::usd) fn variant_of(local: &EditTarget, var_sel_path: sdf::Path) -> Result<Self, sdf::PathParseError> {
        Ok(Self {
            layer: local.layer.clone(),
            ..Self::for_local_direct_variant(String::new(), var_sel_path)?
        })
    }

    /// The identifier of the layer this target writes to.
    pub fn layer_identifier(&self) -> &str {
        &self.layer.identifier
    }

    /// The name the stage finds this target's layer by in its lookups by
    /// name ([`Stage::layer`], [`Stage::batch_edit`]): the layer's location
    /// where a stage built the target, which tells it apart from another
    /// layer sharing its identifier, else its identifier.
    /// A lookup by name tries identifiers before locations, as C++
    /// `SdfLayer::Find` does, so a location that is also another layer's
    /// identifier names that layer.
    pub fn layer_name(&self) -> &str {
        self.layer.location.as_deref().unwrap_or(&self.layer.identifier)
    }

    /// The layer this target writes to, as it names it.
    pub(in crate::usd) fn target_layer(&self) -> &TargetLayer {
        &self.layer
    }

    /// The namespace mapping this target translates through — layer (spec)
    /// namespace to stage (scene) namespace, with the arc's composed time
    /// offset (C++ `UsdEditTarget::GetMapFunction`).
    pub fn map_function(&self) -> &pcp::MapFunction {
        &self.mapping
    }

    /// Maps a scene (stage-namespace) path to the spec (layer-namespace) path
    /// authoring should write at. Returns `None` when `scene_path` falls
    /// outside the mapping's co-domain (C++ returns an empty `SdfPath`).
    ///
    /// Mirrors C++ `UsdEditTarget::MapToSpecPath`. First the path is mapped in
    /// the target-to-source direction. Then any relationship/connection target
    /// path embedded in a `[..]` bracket is re-mapped the same way, and the
    /// whole result is rejected (`None`) when that embedded target falls outside
    /// the co-domain — for a restricted arc mapping, a target naming a prim the
    /// arc does not reach cannot be authored. The re-mapped target is stripped of
    /// variant selections, which a target path never carries.
    pub fn map_to_spec_path(&self, scene_path: &sdf::Path) -> Option<sdf::Path> {
        let mapped = self.mapping.map_target_to_source(scene_path)?;
        match scene_path.embedded_target() {
            None => Some(mapped),
            Some(target) => {
                let mapped_target = self.map_to_spec_target_path(&target).ok()?;
                mapped.replace_embedded_target(&mapped_target)
            }
        }
    }

    /// Maps a target-valued path — a relationship target, attribute
    /// connection, inherit, or specialize — from scene namespace into this
    /// target's layer namespace. Target paths never carry variant selections,
    /// so the mapped result is stripped of them; under a variant target this
    /// maps a path to itself. A path outside the mapping's co-domain is
    /// [`OutsideEditTarget`](StageAuthoringError::OutsideEditTarget).
    pub(in crate::usd) fn map_to_spec_target_path(
        &self,
        scene_path: &sdf::Path,
    ) -> Result<sdf::Path, StageAuthoringError> {
        self.mapping
            .map_target_to_source(scene_path)
            .map(|mapped| mapped.strip_variant_selections())
            .ok_or_else(|| StageAuthoringError::OutsideEditTarget {
                path: scene_path.clone(),
            })
    }

    /// Maps a stage (scene) time to the source (layer) time a time sample
    /// authored through this target should be keyed at.
    ///
    /// An arc target captures the arc's composed time offset (e.g. a reference
    /// with `(offset = 10)`), which maps a source-layer time to the composed
    /// stage time. Authoring keys the sample in the source layer, so the stage
    /// time is run through the inverse offset. A local or variant target carries
    /// the identity offset, so this is a no-op there.
    pub fn map_to_spec_time(&self, stage_time: f64) -> f64 {
        self.spec_time_offset().apply(stage_time)
    }

    /// Maps a stage (scene) value authored on the object at `object_path` (a
    /// prim or one of its properties) to the one the write should put in the
    /// source layer, retiming every `timecode` it holds and mapping every path
    /// expression (C++ `_StageValueToFieldXf` and `_PathExprToField`).
    ///
    /// A `timecode` is a time coordinate in the same frame as the key a sample
    /// is authored at, so it runs through the same inverse offset and likewise
    /// reads back unchanged once composition re-applies the arc's offset, and
    /// so do a spline's knots. A
    /// `pathExpression`, wherever it sits — the value itself, an element, a
    /// dictionary entry, a time sample — is made absolute against the owning
    /// prim, then each pattern prefix and reference path is mapped
    /// target-to-source through this target's namespace mapping; an atom the
    /// mapping cannot reach becomes the empty expression, and a `%_` or
    /// `%:name` reference keeps its empty path. Any other value passes
    /// through. A local or variant target carries the identity offset and
    /// mapping, so through one only the anchoring applies.
    pub fn map_to_spec_value(&self, object_path: &sdf::Path, value: impl Into<vt::Value>) -> vt::Value {
        let value = value.into();
        // TODO(perf): an owned sample map is cloned to be retimed.
        self.to_spec(&OnceCell::new(), object_path, &value).unwrap_or(value)
    }

    /// `value` as [`map_to_spec_value`](Self::map_to_spec_value) maps it, or
    /// `None` where nothing in it changes: the one walk of C++
    /// `_StageValueToFieldXf`, whose sample-map arm moves the times and walks
    /// each sample through the same transform. `anchor` holds the owning
    /// prim's path once a path expression needs it.
    fn to_spec(&self, anchor: &OnceCell<sdf::Path>, object_path: &sdf::Path, value: &vt::Value) -> Option<vt::Value> {
        let offset = self.spec_time_offset();
        let map = |expr: sdf::PathExpression| {
            expr.make_absolute(anchor.get_or_init(|| object_path.prim_path()))
                .map_paths(|path| self.mapping.map_target_to_source(path))
        };
        value.try_transform(&mut |value| match value {
            vt::Value::TimeCode(_) | vt::Value::TimeCodeVec(_) | vt::Value::Spline(_) => offset.apply_to_value(value),
            vt::Value::TimeSamples(samples) if !offset.is_identity() => {
                let mut samples = samples.clone();
                offset.retime_samples(&mut samples, |sample| self.to_spec(anchor, object_path, sample));
                Some(vt::Value::TimeSamples(samples))
            }
            vt::Value::PathExpression(_) | vt::Value::PathExpressionVec(_) => value.map_path_expressions(map),
            _ => None,
        })
    }

    /// The offset that maps a stage time into the time frame of the layer this
    /// target authors into — the inverse of the arc's composed offset (C++
    /// `_StageValueToFieldXf::GetLayerOffset`).
    fn spec_time_offset(&self) -> sdf::LayerOffset {
        self.mapping.time_offset().inverse()
    }

    /// Whether this target names no layer, so it can author nothing (C++
    /// `UsdEditTarget::IsNull`). The default target of a stage with no layers.
    pub fn is_null(&self) -> bool {
        self.layer.identifier.is_empty()
    }

    /// Whether this target names a layer and carries a mapping that maps
    /// something (C++ `UsdEditTarget::IsValid`). Validity does not guarantee the
    /// layer is present in any particular stage — [`Stage::set_edit_target`]
    /// performs that check.
    pub fn is_valid(&self) -> bool {
        !self.is_null() && !self.mapping.is_null()
    }

    /// Composes this (stronger) target over a `weaker` one, returning a target
    /// on this target's layer whose mapping routes a scene path through the
    /// weaker context first, then this refinement (C++
    /// `UsdEditTarget::ComposeOver`). A null target composes to the other.
    ///
    /// This expresses a deeper edit relative to a broader one — e.g. a variant
    /// refinement (`/Source{set=sel}`) over a reference target
    /// (`/Source ↔ /World/MyPrim`) yields a target that authors a stage write at
    /// `/World/MyPrim/Child` into `/Source{set=sel}Child`.
    ///
    /// Both targets should belong to the same stage (or be stage-agnostic); the
    /// result carries that shared stage identity. Composing targets bound to
    /// different stages would mix unrelated namespaces, so it yields a null
    /// target instead — keeping the cross-stage guard intact rather than
    /// producing a target one stage would wrongly accept.
    pub fn compose_over(&self, weaker: &EditTarget) -> EditTarget {
        if self.is_null() {
            return weaker.clone();
        }
        if weaker.is_null() {
            return self.clone();
        }
        if matches!((&self.layer_stack, &weaker.layer_stack), (Some(a), Some(b)) if a != b) {
            return EditTarget {
                layer: TargetLayer::named(String::new()),
                mapping: pcp::MapFunction::null(),
                layer_stack: None,
                authoring_stack: None,
            };
        }
        EditTarget {
            layer: self.layer.clone(),
            mapping: weaker.mapping.compose(&self.mapping),
            layer_stack: self.layer_stack.clone().or_else(|| weaker.layer_stack.clone()),
            // A refinement (a variant) over an arc inherits the arc's authoring
            // stack: the deeper target's stack when it has one, else the weaker's.
            authoring_stack: self.authoring_stack.clone().or_else(|| weaker.authoring_stack.clone()),
        }
    }
}

/// RAII guard that scopes a [`Stage`] edit-target switch, restoring the
/// previous target when dropped. Created by
/// [`Stage::edit_context`](Stage::edit_context); mirrors C++ `UsdEditContext`.
///
/// ```no_run
/// # use openusd::usd::{Stage, EditTarget};
/// # fn f(stage: &Stage) -> openusd::Result<()> {
/// let root = stage.root_layer().identifier().to_string();
/// {
///     let _ctx = stage.edit_context(EditTarget::for_layer(root))?;
///     stage.define_prim("/World")?; // authored into the root layer
/// } // previous edit target restored here
/// # Ok(())
/// # }
/// ```
///
/// The guard is neither `Clone` nor `Copy`, mirroring C++'s deleted copy and
/// assignment. Note that [`Stage::set_default_prim`](Stage::set_default_prim)
/// always targets the root layer, so wrapping it in an `EditContext` has no
/// effect.
pub struct EditContext<'a> {
    stage: &'a Stage,
    saved: EditTarget,
}

impl Drop for EditContext<'_> {
    fn drop(&mut self) {
        // The saved target was valid when the guard was created, so restoring it
        // needs no validation. `replace_edit_target` notifies the change so a
        // listener tracking the edit target stays current (C++ `UsdEditContext`
        // notifies on both enter and restore).
        {
            let mut saved = self.stage.saved_edit_targets.borrow_mut();
            if let Some(at) = saved.iter().rposition(|layer| layer == &self.saved.layer) {
                saved.remove(at);
            }
        }
        self.stage.replace_edit_target(self.saved.clone());
    }
}

/// The layer an [`EditTarget`] writes to, as the target names it: what an
/// authoring call resolves to a graph layer.
#[derive(Debug, Clone, PartialEq)]
pub(in crate::usd) struct TargetLayer {
    /// The layer's canonical identifier.
    identifier: String,
    /// The location of the layer a stage built the target for
    /// ([`pcp::GraphState::location`]). The target resolves by it where it
    /// is set, and writes to that layer where two share the identifier.
    /// `None` for a target named by identifier ([`EditTarget::for_layer`]).
    location: Option<String>,
}

impl TargetLayer {
    /// The layer `identifier` names, with no location.
    fn named(identifier: String) -> Self {
        Self {
            identifier,
            location: None,
        }
    }

    /// The layer of `graph` this names: the one at its location where a
    /// stage built the target, else the one its identifier names.
    pub(in crate::usd) fn id_in(&self, graph: &pcp::GraphState) -> Option<pcp::LayerId> {
        match &self.location {
            Some(location) => graph.id_at(location),
            None => graph.id_of(&self.identifier),
        }
    }

    /// [`id_in`](Self::id_in), or [`StageAuthoringError::LayerNotFound`]
    /// when the layer has left the stage.
    pub(super) fn find(&self, graph: &pcp::GraphState) -> Result<pcp::LayerId, StageAuthoringError> {
        self.id_in(graph).ok_or_else(|| StageAuthoringError::LayerNotFound {
            layer: self.identifier.clone(),
        })
    }
}

impl Stage {
    /// Returns the current edit target — the layer that authoring methods
    /// write into.
    pub fn edit_target(&self) -> EditTarget {
        self.edit_target.borrow().clone()
    }

    /// Whether `target` is still the stage's edit target, borrowing it rather
    /// than cloning it to compare.
    pub(in crate::usd) fn holds_edit_target(&self, target: &EditTarget) -> bool {
        *self.edit_target.borrow() == *target
    }

    /// Maps a stage time to the spec time the current edit target writes a
    /// time sample at, borrowing the target rather than cloning it. See
    /// [`EditTarget::map_to_spec_time`].
    pub(in crate::usd) fn map_to_spec_time(&self, stage_time: f64) -> f64 {
        self.edit_target.borrow().map_to_spec_time(stage_time)
    }

    /// `value`, written as the metadata field `field` of the object at
    /// `object_path`, as the current edit target authors it: converted by
    /// [`coerce_metadata`](Self::coerce_metadata), then mapped by
    /// [`map_to_spec_value`](Self::map_to_spec_value).
    pub(in crate::usd) fn metadata_to_spec(
        &self,
        object_path: &sdf::Path,
        field: &str,
        value: vt::Value,
    ) -> Result<vt::Value, StageAuthoringError> {
        let value = self.coerce_metadata(field, value)?;
        Ok(self.map_to_spec_value(object_path, value))
    }

    /// `value` as the type the metadata field `field` holds: the type
    /// [`sdf::registered_field_type`] gives it, or the one a schema family on
    /// this stage's registry declares. A value of another type is converted
    /// where the conversion loses nothing, and is
    /// [`StageAuthoringError::ValueType`] otherwise; a field of no plain type
    /// takes `value` as it is.
    pub(in crate::usd) fn coerce_metadata(
        &self,
        field: &str,
        value: vt::Value,
    ) -> Result<vt::Value, StageAuthoringError> {
        let declared = match sdf::registered_field_type(field) {
            Some(sdf::FieldType::Value(type_name)) => Some(type_name),
            Some(_) => None,
            None => self
                .schema_registry()
                .metadata_field(field)
                .map(|declared| declared.type_name().clone()),
        };
        Ok(match declared.filter(|type_name| type_name.kind().is_some()) {
            Some(type_name) => type_name.coerce(value)?,
            None => value,
        })
    }

    /// The offset that maps a stage time into the time of the layer the
    /// current edit target authors into.
    pub(in crate::usd) fn spec_time_offset(&self) -> sdf::LayerOffset {
        self.edit_target.borrow().spec_time_offset()
    }

    /// Maps a stage value authored on the object at `object_path` to the one
    /// the current edit target authors, borrowing the target rather than
    /// cloning it. See [`EditTarget::map_to_spec_value`].
    pub(in crate::usd) fn map_to_spec_value(&self, object_path: &sdf::Path, value: impl Into<vt::Value>) -> vt::Value {
        self.edit_target.borrow().map_to_spec_value(object_path, value)
    }

    /// Maps a target-valued path into the layer namespace of the current edit
    /// target, under a borrow of the target. See
    /// `EditTarget::map_to_spec_target_path`.
    pub(in crate::usd) fn map_to_spec_target_path(
        &self,
        scene_path: &sdf::Path,
    ) -> Result<sdf::Path, StageAuthoringError> {
        self.edit_target.borrow().map_to_spec_target_path(scene_path)
    }

    /// The current edit target's layer and the spec path `scene_path` maps
    /// to on it, read under a short borrow of the target (which owns a heap
    /// `MapFunction`) so no layer borrow overlaps it. `OutsideEditTarget`
    /// when the mapping does not reach `scene_path`.
    pub(super) fn target_spec_path(
        &self,
        scene_path: &sdf::Path,
    ) -> Result<(TargetLayer, sdf::Path), StageAuthoringError> {
        let target = self.edit_target.borrow();
        let spec_path = target
            .map_to_spec_path(scene_path)
            .ok_or_else(|| StageAuthoringError::OutsideEditTarget {
                path: scene_path.clone(),
            })?;
        Ok((target.layer.clone(), spec_path))
    }

    /// Refuses an edit that instancing makes meaningless
    /// (C++ `_ValidateEditPrimAtPath`): an opinion authored at a prototype
    /// path or beneath an instance composes nowhere it can be seen. Only a
    /// target on a local layer that maps the prim to itself is checked; one
    /// that maps it elsewhere — a reference arc's layer, say — is trusted
    /// to have been set up to author the site it names, as C++ trusts it.
    /// `layer` is the target's layer.
    pub(super) fn validate_edit_prim(
        &self,
        scene_path: &sdf::Path,
        layer: &TargetLayer,
    ) -> Result<(), StageAuthoringError> {
        let maps_to_self = maps_prim_to_self(&self.edit_target.borrow().mapping, scene_path);
        self.validate_edit_prim_as(scene_path, layer, maps_to_self)
    }

    /// [`validate_edit_prim`](Self::validate_edit_prim) for a target that
    /// maps the prim to itself when `maps_to_self`.
    pub(super) fn validate_edit_prim_as(
        &self,
        scene_path: &sdf::Path,
        layer: &TargetLayer,
        maps_to_self: bool,
    ) -> Result<(), StageAuthoringError> {
        let prim = scene_path.prim_path();
        if !maps_to_self || !self.is_local_layer(layer) {
            return Ok(());
        }
        // The prototype namespace is reserved, so its spelling alone convicts
        // (C++ `Usd_InstanceCache::IsPathInPrototype`).
        if pcp::is_prototype_namespace(&prim) {
            return Err(StageAuthoringError::PrototypeEdit { path: prim });
        }
        // Anything beneath an instance is a proxy, whether or not a prim
        // composes there yet (C++ `_IsObjectDescendantOfInstance`).
        if self
            .with_cache(|g, cache| cache.enclosing_instance(g, &prim))?
            .is_some()
        {
            return Err(StageAuthoringError::InstanceProxyEdit { path: prim });
        }
        Ok(())
    }

    /// Refuses a property write on a prim the stage's population excludes: one
    /// outside the population mask or below an inactive prim, where C++ holds
    /// no `UsdPrim` to author through. A prim nothing composes yet passes at
    /// any depth, so an edit target can author inside a variant the stage has
    /// not selected.
    pub(in crate::usd) fn require_included(&self, scene_path: &sdf::Path) -> Result<(), StageAuthoringError> {
        let prim = scene_path.prim_path();
        if self.with_cache(|g, c| c.population_excludes(g, &prim))? {
            return Err(StageAuthoringError::PrimNotValid { path: prim });
        }
        Ok(())
    }

    /// Refuses a prim operation at `scene_path` that the current edit target
    /// could not author: one it does not map, or one instancing makes
    /// meaningless ([`validate_edit_prim`](Self::validate_edit_prim)). What a
    /// plan checks before deciding the operation; the transaction checks
    /// again.
    pub(in crate::usd) fn validate_target_prim(&self, scene_path: &sdf::Path) -> Result<(), StageAuthoringError> {
        let (layer, _) = self.target_spec_path(scene_path)?;
        self.validate_edit_prim(scene_path, &layer)
    }

    /// Whether `layer` is in the stage's root layer stack (C++
    /// `UsdStage::HasLocalLayer`).
    fn is_local_layer(&self, layer: &TargetLayer) -> bool {
        let layers = self.layers();
        layer.id_in(&layers).is_some_and(|id| layers.in_root_stack(id))
    }

    /// The layer `layer` names and its composed offset in the stage's root
    /// layer stack, the strongest where the stack holds it twice. `None`
    /// when the stack does not hold it.
    fn local_layer(&self, layer: &TargetLayer) -> Option<(sdf::LayerHandle, sdf::LayerOffset)> {
        let layers = self.layers();
        let id = layer.id_in(&layers)?;
        let &(_, offset) = layers.root_layer_stack().iter().find(|&&(member, _)| member == id)?;
        Some((layers.handle(id).clone(), offset))
    }

    /// Read the current edit target's layer at the spec path `scene_path`
    /// maps to, outside any transaction and under a short borrow of the layer
    /// graph: what a write consults before it opens its transaction.
    // TODO(perf): a planned write maps `scene_path` here and again in
    // `with_target_layer_at`; carrying the resolved site in the plan would
    // spare the second mapping.
    fn read_target_layer<T>(
        &self,
        scene_path: &sdf::Path,
        read: impl FnOnce(&sdf::Layer, &sdf::Path) -> T,
    ) -> Result<T, StageAuthoringError> {
        let (id, spec_path) = self.target_site(scene_path)?;
        Ok(read(self.layer_view()?.layer(id), &spec_path))
    }

    /// The current edit target's layer and the spec path `scene_path` maps to
    /// on it: the site an authoring plan records the opinions it queues at.
    pub(in crate::usd) fn target_site(
        &self,
        scene_path: &sdf::Path,
    ) -> Result<(pcp::LayerId, sdf::Path), StageAuthoringError> {
        self.settle()?;
        let (layer, spec_path) = self.target_spec_path(scene_path)?;
        Ok((layer.find(&self.layers())?, spec_path))
    }

    /// The kind of spec the current edit target's layer holds at the mapped
    /// `scene_path`, or `None` when it holds none: the first step of
    /// [`plan_property_spec`](crate::usd::authoring::plan_property_spec).
    pub(in crate::usd) fn local_spec_type(
        &self,
        scene_path: &sdf::Path,
    ) -> Result<Option<sdf::SpecType>, StageAuthoringError> {
        self.read_target_layer(scene_path, |layer, path| layer.data().spec_type(path))
    }

    /// The opinion the current edit target's layer holds for `key` at the
    /// mapped `scene_path`, or `None` when it holds none. Fallible so an
    /// undecodable local field surfaces instead of reading back as absent.
    pub(in crate::usd) fn local_field(
        &self,
        scene_path: &sdf::Path,
        key: &str,
    ) -> Result<Option<vt::Value>, StageAuthoringError> {
        let value = self.read_target_layer(scene_path, |layer, path| {
            layer
                .data()
                .try_field(path, key)
                .map(|value| value.map(|value| value.into_owned()))
        })?;
        Ok(value?)
    }

    /// An [`EditTarget`] tagged with this stage's identity, so it is rejected by
    /// another stage's [`set_edit_target`](Self::set_edit_target).
    fn bound_target(&self, layer: &sdf::LayerHandle, mapping: pcp::MapFunction) -> EditTarget {
        EditTarget::bound(layer, mapping, self.layer_stack_id().clone())
    }

    /// Edit target for the stage's root layer, with an identity mapping. The
    /// target installed by default when a stage is opened.
    pub fn edit_target_root(&self) -> EditTarget {
        self.bound_target(&self.root_layer, pcp::MapFunction::identity())
    }

    /// Edit target for the stage's strongest session layer, or `None` when the
    /// stage has no session layer.
    pub fn edit_target_session(&self) -> Option<EditTarget> {
        let session = self.session_layer.as_ref()?;
        Some(self.bound_target(session, pcp::MapFunction::identity()))
    }

    /// Edit target for `identifier`, a layer of the stage's root layer stack,
    /// carrying the layer's composed offset in that stack (C++
    /// `GetEditTargetForLocalLayer`). A time sample authored through it is
    /// keyed at the layer time that composes to the stage time it was authored
    /// at ([`EditTarget::map_to_spec_time`]). `None` when the layer is not in
    /// the root layer stack. A layer the stack holds twice takes its strongest
    /// offset.
    pub fn edit_target_for_local_layer(&self, identifier: &str) -> Option<EditTarget> {
        self.edit_target_for_local(&TargetLayer::named(identifier.to_owned()))
    }

    /// [`edit_target_for_local_layer`](Self::edit_target_for_local_layer)
    /// for the layer `layer` names.
    pub(in crate::usd) fn edit_target_for_local(&self, layer: &TargetLayer) -> Option<EditTarget> {
        let (layer, offset) = self.local_layer(layer)?;
        Some(self.bound_target(&layer, pcp::MapFunction::identity().with_time_offset(offset)))
    }

    /// Edit target that authors into the source layer of the strongest `arc`
    /// composition arc on `prim_path` (C++ `UsdEditTarget(UsdPrim, ...)`).
    ///
    /// Builds (or reuses) the prim's composition index, finds the strongest node
    /// of the requested arc kind that authors a spec, and captures that node's
    /// target layer and namespace mapping, so authoring a composed path lands at
    /// the corresponding spec path in the arc's source layer. Returns
    /// [`StageAuthoringError::NoArcNode`] when `prim_path` has no such arc (an
    /// unloaded payload contributes no node).
    ///
    /// When `prim_path` is an instance proxy, the target addresses the shared
    /// prototype: its mapping is expressed in the `/__Prototype_N` namespace
    /// (not the proxy's), so authoring goes through prototype-namespace paths and
    /// affects every instance. A proxy-namespace path does not reach the arc
    /// source — it falls outside the mapping's explicit domain — so author
    /// through the prototype path obtained from
    /// [`Prim::prototype`](crate::usd::Prim::prototype).
    ///
    /// The captured mapping carries the arc's composed time offset, so a time
    /// sample authored through the target is retimed into the source layer by
    /// [`EditTarget::map_to_spec_time`].
    pub fn edit_target_for_node(
        &self,
        prim_path: &sdf::Path,
        arc: EditTargetArc,
    ) -> Result<EditTarget, StageAuthoringError> {
        // Composes the prim (loading any reference/payload target on demand) so
        // the arc lookup reads the current, fully-resolved composition.
        let info = self.with_cache(|graph, cache| {
            let info = cache.edit_target_node_info(graph, prim_path, |a| arc.matches(a))?;
            Ok(info.map(|(id, mapping, stack)| (graph.handle(id).clone(), mapping, stack)))
        })?;
        let (layer, mapping, stack_info) = info.ok_or_else(|| StageAuthoringError::NoArcNode {
            path: prim_path.clone(),
            arc,
        })?;
        let mut target = self.bound_target(&layer, mapping);
        // Record the node's own layer stack so the namespace editor authors into
        // it exactly, rather than inferring it from layer membership.
        target.authoring_stack = Some(Box::new(stack_info));
        Ok(target)
    }

    /// Replace the current edit target. Subsequent authoring calls write to
    /// the new target's layer.
    ///
    /// Validates that `target.layer_identifier()` names a layer in this stage so
    /// a bad target surfaces here, not on some later unrelated authoring call.
    /// An arc target built against a different stage is rejected with
    /// [`StageAuthoringError::EditTargetWrongStage`].
    pub fn set_edit_target(&self, target: EditTarget) -> Result<(), StageAuthoringError> {
        self.settle()?;
        if target
            .layer_stack
            .as_ref()
            .is_some_and(|id| id != self.layer_stack_id())
        {
            return Err(StageAuthoringError::EditTargetWrongStage);
        }
        if target.target_layer().id_in(&self.layers()).is_none() {
            return Err(StageAuthoringError::LayerNotFound {
                layer: target.layer_identifier().to_string(),
            });
        }

        self.replace_edit_target(target);
        Ok(())
    }

    /// Store `target` as the edit target, notifying sinks via
    /// [`StageSink::edit_target_changed`](crate::usd::StageSink::edit_target_changed)
    /// when it differs from the current one. The shared core of
    /// [`set_edit_target`](Self::set_edit_target) and the [`EditContext`]
    /// restore; it performs no validation. The notification is skipped while
    /// the thread is unwinding — an [`EditContext`] may restore during a panic,
    /// where a listener panic would abort the process.
    fn replace_edit_target(&self, target: EditTarget) {
        let mut changed = false;
        self.edit_target.replace_with(|current| {
            changed = *current != target;
            target
        });
        if changed && !thread::panicking() && self.listeners.get().sinks > 0 {
            self.composition.announce(composition::StageNotice::EditTarget, self);
        }
    }

    /// Scope a temporary edit-target switch. Sets `target` as the current edit
    /// target and returns an [`EditContext`] guard that restores the previous
    /// target when dropped — including on early return via `?`. Mirrors C++
    /// `UsdEditContext`.
    ///
    /// Returns an error (leaving the current target unchanged) when `target`
    /// fails the same validation as [`set_edit_target`](Self::set_edit_target).
    pub fn edit_context(&self, target: EditTarget) -> Result<EditContext<'_>, StageAuthoringError> {
        let saved = self.edit_target.borrow().clone();
        // The saved target is kept from a reclaim before the switch notifies a
        // sink, which may unload. The guard is made first, so a failed switch
        // drops it: it unpins and restores the target the switch left alone.
        self.saved_edit_targets.borrow_mut().push(saved.layer.clone());
        let context = EditContext { stage: self, saved };
        self.set_edit_target(target)?;
        Ok(context)
    }

    /// The id of the layer the current edit target writes to, or
    /// [`StageAuthoringError::LayerNotFound`] when that layer is no longer in
    /// the stage. Resolves the edit target's layer to its graph id, the
    /// shared step of the stage-metadata and diff-replay authoring paths.
    pub(in crate::usd) fn edit_target_layer_id(&self) -> Result<pcp::LayerId, StageAuthoringError> {
        let layer = self.edit_target.borrow().layer.clone();
        layer.find(&self.composition.authoring_graph())
    }

    /// The layer stack the mapped edit `target_layer` writes into, pinned
    /// while the returned guard lives: a read can sweep a stack no cached
    /// index owns yet. It is the stack a relocate synthesized for that
    /// target must land in. An
    /// arc target carries its authoring stack's value identity from
    /// construction, so it resolves exactly (the referenced asset's stack even
    /// when that asset is also a root sublayer); a target without one (a local
    /// or variant target) is inferred from layer membership — the root stack
    /// when `target_layer` belongs to it, else the sublayer stack rooted at it.
    /// Per spec §10.3.2.6, relocates take effect in the stack where the
    /// bringing-in arc is authored, so this is where the editor seeds and
    /// authors the mapped relocate plan; resolve it to member layer ids with
    /// [`LayerGraph::distinct_members`](crate::pcp::LayerGraph::distinct_members).
    ///
    /// Fails with [`StageAuthoringError::EditTargetStackUnavailable`] when a
    /// layer in the captured identity's source chain cannot be loaded here —
    /// authoring into a substitute stack would seed the relocate plan from the
    /// wrong members and expression variables.
    pub(in crate::usd) fn mapped_target_stack(
        &self,
        target_layer: pcp::LayerId,
    ) -> Result<composition::StackPin<'_>, StageAuthoringError> {
        // Resolving the stack may load one of its layers.
        self.composition.ensure_writable()?;
        let authoring = self.edit_target.borrow().authoring_stack.clone();
        self.composition
            .resolve_authoring_stack(target_layer, authoring, self)
            .map_err(|layer| StageAuthoringError::EditTargetStackUnavailable { layer })
    }
}

/// Whether `mapping` maps the prim `scene_path` names or lies on to itself.
pub(super) fn maps_prim_to_self(mapping: &pcp::MapFunction, scene_path: &sdf::Path) -> bool {
    let prim = scene_path.prim_path();
    mapping.map_target_to_source(&prim).as_ref() == Some(&prim)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path as FsPath;

    use crate::usd::stage::tests::{composition_path, in_memory_stage, opinion_layer, write_cross_stage_fixture};
    use crate::{ar, usd};

    use super::*;

    /// The resolver's identity is the resolver component of the stack identity:
    /// two stages opened from the same root under resolvers with different
    /// search paths reject each other's edit targets; an identical config
    /// accepts.
    #[test]
    fn layer_stack_id_keys_on_resolver() -> Result<()> {
        let path = composition_path("active.usda");
        let open_with = |dir: &str| {
            Stage::builder()
                .resolver(ar::DefaultResolver::with_search_paths([dir]))
                .open(&path)
        };
        let stage_a = open_with("/assets/a")?;
        let stage_b = open_with("/assets/b")?;
        assert!(matches!(
            stage_b.set_edit_target(stage_a.edit_target_root()),
            Err(StageAuthoringError::EditTargetWrongStage)
        ));

        let stage_c = open_with("/assets/a")?;
        assert!(stage_c.set_edit_target(stage_a.edit_target_root()).is_ok());
        Ok(())
    }

    /// An arc edit target transfers between equal-input stages by stack value
    /// identity, not by graph-local handle: the two stages warm their
    /// composition in opposite orders, so the same contextual target stacks get
    /// different numeric ids per stage, and the installed target must still
    /// resolve the stack matching its captured source chain.
    #[test]
    fn cross_stage_arc_stack() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = write_cross_stage_fixture(dir.path())?;
        let m1 = sdf::Path::new("/M1")?;
        let m2 = sdf::Path::new("/M2")?;

        // Stage A composes /M1 first; stage B composes /M2 first, so the two
        // graphs mint the contextual `t.usda` stacks under opposite numbering.
        let stage_a = Stage::open(&path)?;
        let transferred = stage_a.edit_target_for_node(&m1, EditTargetArc::Reference)?;
        let stage_b = Stage::open(&path)?;
        let own_m2 = stage_b.edit_target_for_node(&m2, EditTargetArc::Reference)?;
        let own_m1 = stage_b.edit_target_for_node(&m1, EditTargetArc::Reference)?;
        let t_layer = stage_b
            .layers()
            .id_of(own_m1.layer_identifier())
            .expect("t.usda is loaded on stage B");

        // Stage B's own view of the two contextual stacks, as the reference.
        stage_b.set_edit_target(own_m1)?;
        let b_m1_stack = stage_b.mapped_target_stack(t_layer)?.id();
        stage_b.set_edit_target(own_m2)?;
        let b_m2_stack = stage_b.mapped_target_stack(t_layer)?.id();
        assert_ne!(b_m1_stack, b_m2_stack, "the two variable contexts are distinct stacks");

        stage_b.set_edit_target(transferred)?;
        assert_eq!(
            stage_b.mapped_target_stack(t_layer)?.id(),
            b_m1_stack,
            "the transferred /M1 target resolves B's own /M1 contextual stack"
        );
        Ok(())
    }

    /// Resolving a transferred arc target drives the load barrier: the
    /// installing stage never composed /M1, so mid1.usda (the captured source
    /// chain) and a.usda (the sublayer its context selects) are both unloaded.
    /// The resolution loads the chain, reopens the target under its context,
    /// and interns the complete contextual stack instead of substituting
    /// another stack.
    #[test]
    fn cross_stage_loads_chain() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = write_cross_stage_fixture(dir.path())?;

        let stage_a = Stage::open(&path)?;
        let transferred = stage_a.edit_target_for_node(&sdf::Path::new("/M1")?, EditTargetArc::Reference)?;
        let stage_b = Stage::open(&path)?;
        let _ = stage_b.edit_target_for_node(&sdf::Path::new("/M2")?, EditTargetArc::Reference)?;
        let t_layer = stage_b
            .layers()
            .id_of(transferred.layer_identifier())
            .expect("t.usda is loaded on stage B through /M2");
        assert!(
            stage_b.layers().find_by_leaf("mid1.usda").is_none(),
            "premise: the source-chain layer is not loaded"
        );

        stage_b.set_edit_target(transferred)?;
        let stack = stage_b.mapped_target_stack(t_layer)?.id();

        let layers = stage_b.layers();
        assert!(layers.find_by_leaf("mid1.usda").is_some(), "the chain layer loaded");
        let has_leaf = |leaf: &str| {
            layers
                .layer_stack(stack)
                .iter()
                .any(|&(id, _)| FsPath::new(layers.identifier(id)).ends_with(leaf))
        };
        assert!(
            has_leaf("a.usda") && !has_leaf("b.usda"),
            "the resolved stack composes under mid1's V=a context"
        );
        Ok(())
    }

    /// A transferred arc target whose source-chain layer cannot be opened fails
    /// the authoring-stack resolution with a typed error: authoring into a
    /// substitute stack would land opinions in the wrong members.
    #[test]
    fn cross_stage_chain_unloadable() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = write_cross_stage_fixture(dir.path())?;

        let stage_a = Stage::open(&path)?;
        let transferred = stage_a.edit_target_for_node(&sdf::Path::new("/M1")?, EditTargetArc::Reference)?;
        drop(stage_a);
        fs::remove_file(dir.path().join("mid1.usda"))?;

        let stage_b = Stage::open(&path)?;
        let _ = stage_b.edit_target_for_node(&sdf::Path::new("/M2")?, EditTargetArc::Reference)?;
        let t_layer = stage_b
            .layers()
            .id_of(transferred.layer_identifier())
            .expect("t.usda is loaded on stage B through /M2");

        stage_b.set_edit_target(transferred)?;
        assert!(
            matches!(
                stage_b.mapped_target_stack(t_layer),
                Err(StageAuthoringError::EditTargetStackUnavailable { layer }) if layer.ends_with("mid1.usda")
            ),
            "the unopenable chain layer fails the resolution"
        );
        Ok(())
    }

    /// Authoring a child prim under a variant edit target lands the spec at
    /// the `{set=sel}` path in the target layer.
    #[test]
    fn variant_target_routes_child() -> Result<()> {
        let stage = in_memory_stage()?;
        let root = stage.edit_target().layer_identifier().to_string();
        stage.define_prim("/Prim")?;
        stage.set_edit_target(EditTarget::for_local_direct_variant(
            root.clone(),
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        stage.define_prim("/Prim/child")?;

        let landed = {
            let layers = stage.layer_view()?;
            let root_id = layers.id_of(&root).unwrap();
            layers
                .layer(root_id)
                .data()
                .spec_type(&sdf::path("/Prim{set=sel}child")?)
        };
        assert_eq!(landed, Some(sdf::SpecType::Prim));
        Ok(())
    }

    /// A property authored under a variant edit target carries its `.attr`
    /// suffix into the `{set=sel}` namespace.
    #[test]
    fn variant_target_routes_property() -> Result<()> {
        let stage = in_memory_stage()?;
        let root = stage.edit_target().layer_identifier().to_string();
        stage.define_prim("/Prim")?;
        stage.set_edit_target(EditTarget::for_local_direct_variant(
            root.clone(),
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        stage.create_attribute("/Prim.size", "double")?;

        let landed = {
            let layers = stage.layer_view()?;
            let root_id = layers.id_of(&root).unwrap();
            layers
                .layer(root_id)
                .data()
                .spec_type(&sdf::path("/Prim{set=sel}.size")?)
        };
        assert_eq!(landed, Some(sdf::SpecType::Attribute));
        Ok(())
    }

    /// A local edit target keys a sample at the time its sublayer's offset
    /// composes to the stage time asked for, and a layer outside the root
    /// layer stack has none.
    #[test]
    fn local_layer_target_offset() -> Result<()> {
        let stage = Stage::builder().in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        let sub = opinion_layer("sub.usda", 1.0)?;
        let sub_id = sub.identifier().to_string();
        stage.insert_layer(&root_id, 0, sub, sdf::LayerOffset::new(10.0, 2.0))?;

        let target = stage.edit_target_for_local_layer(&sub_id).expect("sub is local");
        assert_eq!(target.layer_identifier(), sub_id);
        assert_eq!(target.map_to_spec_time(30.0), 10.0);
        stage.set_edit_target(target)?;
        stage.attribute("/A.x")?.set_at(2.0, usd::TimeCode::new(30.0))?;
        let samples = stage
            .layer(&sub_id)?
            .expect("sub is loaded")
            .attribute("/A.x")?
            .expect("spec")
            .time_samples()?;
        assert_eq!(samples, Some(vec![(10.0, vt::Value::Double(2.0))]));
        assert_eq!(
            stage.attribute("/A.x")?.get_at::<f64>(usd::TimeCode::new(30.0))?,
            Some(2.0)
        );

        let root_target = stage.edit_target_for_local_layer(&root_id).expect("root is local");
        assert_eq!(root_target.map_to_spec_time(30.0), 30.0);
        assert!(stage.edit_target_for_local_layer("elsewhere.usda").is_none());
        Ok(())
    }
}
