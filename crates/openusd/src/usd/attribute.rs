//! Stage-composed attribute handle — a value-type wrapper around
//! `(stage, path)` that mirrors C++ `UsdAttribute`.
//!
//! Like [`Prim`], the handle is freely [`Clone`], holds no borrow on the
//! composition cache, and re-acquires state from the [`Stage`] per call. Its
//! setters borrow the handle, as C++ `UsdAttribute`'s are `const`.

use std::cell::RefCell;

use super::stage::Pin;
use super::{
    ListPosition, Object, Prim, PrimTypeInfo, ResolveInfo, ResolveInfoSource, SpecSite, Stage, StageAuthoringError,
    StageEdit, TimeCode, TypeConflict, authoring, list_edit,
};
use crate::Result;
use crate::gf;
use crate::pcp;
use crate::pcp::AttributeValueSource;
use crate::sdf;
use crate::tf;
use crate::ts;
use crate::vt;

/// An attribute to author, and everything it is authored with.
///
/// Creating an attribute, declaring it and giving it values are one edit of
/// the target layer: nothing reaches the stage until [`build`](Self::build),
/// which is where the values are validated against the declaration that
/// wins.
///
/// [`custom`](Self::custom) and [`variability`](Self::variability) are C++
/// `UsdPrim::CreateAttribute`'s arguments of those names: the declaration to
/// stamp where the attribute is new to the stage. One a schema declares, or
/// one a stronger layer already authored, keeps the declaration it has.
///
/// A builder from [`Prim`] or [`Stage`] commits on its own; one from a
/// [`PrimEdit`](super::PrimEdit) or a [`StageEdit`], or
/// handed to one with [`in_edit`](Self::in_edit), joins that transaction
/// instead.
#[derive(Debug)]
pub struct AttributeBuilder<'a> {
    /// The stage and the property path to author at, or what naming them hit.
    /// The failure is carried so the setters need not answer for it.
    site: Result<(Stage, sdf::Path), StageAuthoringError>,
    type_name: sdf::ValueTypeName,
    variability: sdf::Variability,
    custom: bool,
    /// The value opinions to author in the same edit.
    value: Option<BuilderValue>,
    /// Whether the edit target's own value opinions are removed first.
    clear: bool,
    /// The metadata fields to author in the same edit, in the order given.
    metadata: Vec<(&'static str, vt::Value)>,
    /// The transaction to join, where the builder came from one.
    batch: Option<&'a StageEdit>,
}

/// The value opinions an [`AttributeBuilder`] authors with its attribute.
#[derive(Debug)]
enum BuilderValue {
    /// Values, each with when it is for, one at most for each time.
    Set(Vec<(vt::Value, Option<super::TimeCode>)>),
    /// A block of every weaker value opinion.
    Block,
}

impl<'a> AttributeBuilder<'a> {
    /// An attribute of `type_name` at `site`, declared as C++ declares one a
    /// caller says nothing more about.
    pub(super) fn new(site: Result<(Stage, sdf::Path), StageAuthoringError>, type_name: sdf::ValueTypeName) -> Self {
        AttributeBuilder {
            site,
            type_name,
            variability: sdf::Variability::Varying,
            custom: true,
            value: None,
            clear: false,
            metadata: Vec::new(),
            batch: None,
        }
    }

    /// The same attribute, queued into `edit`'s transaction when it is built.
    ///
    /// A builder taken from a prim or the stage joins a transaction this
    /// way, as does one a schema view hands out with its declaration filled
    /// in. `edit` has to be an edit of the stage the builder authors on, and
    /// building into another stage's is
    /// [`StageAuthoringError::EditOfAnotherStage`].
    pub fn in_edit<'e>(self, edit: &'e StageEdit) -> AttributeBuilder<'e>
    where
        'a: 'e,
    {
        AttributeBuilder {
            batch: Some(edit),
            ..self
        }
    }

    /// Whether the attribute is the caller's own rather than a schema's
    /// (C++ `custom`). A schema's property is not.
    pub fn custom(mut self, custom: bool) -> Self {
        self.custom = custom;
        self
    }

    /// Whether the attribute may vary over time (C++ `SdfVariability`).
    pub fn variability(mut self, variability: sdf::Variability) -> Self {
        self.variability = variability;
        self
    }

    /// The default value to author with it.
    ///
    /// Recorded rather than written: the value is checked against the
    /// declaration at [`build`](Self::build), which is the only place that
    /// knows which declaration won.
    pub fn set(self, value: impl Into<vt::Value>) -> Self {
        self.set_at(value, None)
    }

    /// A value to author at `time`, or the default where `time` is `None`.
    ///
    /// The builder authors every value it is given, one for each time. A
    /// second value at a time replaces the first, and a value replaces a
    /// [`block`](Self::block).
    pub fn set_at(mut self, value: impl Into<vt::Value>, time: impl Into<Option<super::TimeCode>>) -> Self {
        let (value, time) = (value.into(), time.into());
        match &mut self.value {
            Some(BuilderValue::Set(values)) => match values.iter_mut().find(|(_, at)| *at == time) {
                Some(slot) => slot.0 = value,
                None => values.push((value, time)),
            },
            _ => self.value = Some(BuilderValue::Set(vec![(value, time)])),
        }
        self
    }

    /// Removes the edit target's own value opinions, its `default` and its
    /// `timeSamples`, in the same edit and ahead of the values given through
    /// [`set_at`](Self::set_at), as [`Attribute::clear`] followed by a write
    /// of each would. The attribute is declared all the same.
    pub fn clear(mut self) -> Self {
        self.clear = true;
        self
    }

    /// Blocks every weaker value opinion in the same edit, as
    /// [`Attribute::block`] does: the edit target's own samples are erased and
    /// its `default` becomes a value block. Replaces the values given through
    /// [`set_at`](Self::set_at), which authoring a [`vt::Value::ValueBlock`]
    /// does not match, since that leaves the target's samples standing.
    pub fn block(mut self) -> Self {
        self.value = Some(BuilderValue::Block);
        self
    }

    /// A metadata field to author in the same edit: [`Attribute::set_metadata`]
    /// as part of the creating edit, on the same terms. A field with a
    /// dedicated setter is refused at [`build`](Self::build).
    pub fn metadata(mut self, key: &'static str, value: impl Into<vt::Value>) -> Self {
        match authoring::check_reserved(sdf::SpecType::Attribute, key) {
            Ok(()) => self.metadata.push((key, value.into())),
            // The first failure is the one `build` reports.
            Err(err) if self.site.is_ok() => self.site = Err(err),
            Err(_) => {}
        }
        self
    }

    /// The value type the attribute will have once built: the composed
    /// declaration a value write is validated against.
    ///
    /// A schema that declares the attribute answers first, then the strongest
    /// authored spec across the composed layers, and only for an attribute
    /// nothing declares the type this builder was given. The edit target's own
    /// spec takes no part: a weaker target holding `float[]` under a stronger
    /// `float` reports `float`.
    ///
    /// `None` for a builder already holding a failure, such as a property path
    /// that does not parse: it has no declaration to report, and
    /// [`build`](Self::build) returns the failure.
    ///
    // TODO(perf): `build` resolves the same spec plan again. Keeping the plan
    // this computed on the builder would let a caller that checks the type
    // before building pay for it once.
    pub fn declared_type(&self) -> Result<Option<sdf::ValueTypeName>, StageAuthoringError> {
        let Ok((stage, path)) = &self.site else {
            return Ok(None);
        };
        let schema = authoring::property_schema(stage, self.batch, path.prim_path())?;
        let ensure =
            authoring::plan_property_spec(stage, path, sdf::SpecType::Attribute, Some(self.declaration()), &schema)?;
        Attribute::new(stage, path.clone())
            .composed_type(&ensure, &schema)
            .map(Some)
    }

    /// What the attribute is declared as where it is new to the stage.
    fn declaration(&self) -> authoring::PropertyDeclaration {
        authoring::PropertyDeclaration::Attribute {
            type_name: self.type_name.clone(),
            variability: self.variability,
            custom: self.custom,
        }
    }

    /// Authors the attribute and hands back the handle that reads and edits
    /// it, as one edit of the target layer.
    ///
    /// A builder that came from a [`PrimEdit`](super::PrimEdit) or a
    /// [`StageEdit`] is queued into that transaction instead,
    /// and the handle reads nothing until the transaction commits.
    pub fn build(mut self) -> Result<Attribute, StageAuthoringError> {
        let batch = self.batch.take();
        if let Some(batch) = batch {
            batch.holds_target()?;
        }
        let planned = self.plan(batch)?;
        let (stage, path) = match batch {
            Some(batch) => batch.queue(planned)?,
            None => planned.commit()?,
        };
        Ok(Attribute::new(&stage, path))
    }

    /// Resolves everything the write depends on against composed state, so all
    /// the transaction has left to do is stamp the spec and write. The owning
    /// prim's schema is the one `batch` plans against, where the builder joins
    /// one.
    fn plan(self, batch: Option<&StageEdit>) -> Result<authoring::PlannedProperty, StageAuthoringError> {
        let declaration = self.declaration();
        let (stage, path) = self.site?;
        let schema = authoring::property_schema(&stage, batch, path.prim_path())?;
        let metadata = self
            .metadata
            .into_iter()
            .map(|(key, value)| Ok((key, stage.metadata_to_spec(&path, key, value)?)))
            .collect::<Result<_, StageAuthoringError>>()?;

        // A value write stamps the spec itself, so declaring and setting is
        // the one edit rather than two.
        let attribute = Attribute::new(&stage, path);
        let value = match (self.value, self.clear) {
            (None, false) => authoring::AttributeWrite::Declare(authoring::plan_property_spec(
                &stage,
                &attribute.path,
                sdf::SpecType::Attribute,
                Some(declaration),
                &schema,
            )?),
            (None, true) => {
                let plan = attribute.plan_authoring(Vec::new(), true, Some(declaration), &schema)?;
                authoring::AttributeWrite::Set(Box::new(plan))
            }
            (Some(BuilderValue::Set(values)), clear) => {
                let plan = attribute.plan_authoring(values, clear, Some(declaration), &schema)?;
                authoring::AttributeWrite::Set(Box::new(plan))
            }
            (Some(BuilderValue::Block), _) => {
                let plan = attribute.plan_authoring(Vec::new(), false, Some(declaration), &schema)?;
                authoring::AttributeWrite::Block(Box::new(plan))
            }
        };
        let Attribute { path, .. } = attribute;
        Ok(authoring::PlannedProperty::new(
            stage,
            path,
            authoring::PropertyWrite::Attribute { value, metadata },
            schema.id().clone(),
        ))
    }
}

/// Stage-composed attribute handle. Mirrors C++ `UsdAttribute`.
///
/// Authored through [`Stage::create_attribute`] / [`Prim::create_attribute`],
/// or through an [`AttributeBuilder`] where it is declared as something other
/// than the defaults; the setters below edit an attribute that already exists.
///
/// Two handles are equal when they name the same path on the same stage
/// instance, as C++ `UsdAttribute`s compare.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Attribute {
    stage: Stage,
    path: sdf::Path,
}

impl Attribute {
    pub(crate) fn new(stage: &Stage, path: sdf::Path) -> Self {
        Self {
            stage: stage.clone(),
            path,
        }
    }

    /// Composed namespace path of the attribute (e.g. `/World/Mesh.points`).
    pub fn path(&self) -> &sdf::Path {
        &self.path
    }

    /// The attribute's name within its prim, namespaces included (e.g.
    /// `inputs:diffuseColor`), or `""` when the handle addresses no property. Mirrors
    /// C++ `UsdObject::GetName`.
    pub fn name(&self) -> &str {
        self.path.split_property().map_or("", |(_, name)| name)
    }

    /// The stage this handle is anchored to.
    pub fn stage(&self) -> &Stage {
        &self.stage
    }

    /// Handle to the owning prim.
    pub fn prim(&self) -> Prim {
        Prim::new(&self.stage, self.path.prim_path())
    }

    /// Set the attribute's `variability` field. Always authors an explicit
    /// opinion so weaker layers don't bubble up through composition; use
    /// the Sdf-tier `Spec::remove` directly if you instead want to clear the
    /// local opinion entirely.
    pub fn set_variability(&self, v: sdf::Variability) -> Result<(), StageAuthoringError> {
        authoring::author::<Self>(&self.stage, &self.path, |spec| {
            spec.set(sdf::FieldKey::Variability.as_str(), vt::Value::Variability(v));
            Ok(())
        })
    }

    /// Set the attribute's `custom` flag. Always authors an explicit
    /// opinion (see [`Attribute::set_variability`] for the rationale).
    pub fn set_custom(&self, custom: bool) -> Result<(), StageAuthoringError> {
        authoring::author::<Self>(&self.stage, &self.path, |spec| {
            spec.set(sdf::FieldKey::Custom.as_str(), vt::Value::Bool(custom));
            Ok(())
        })
    }

    /// Set the attribute's default value. The convenience spelling of
    /// `set_at(value, None)`; mirrors C++ `UsdAttribute::Set(value)`.
    pub fn set(&self, value: impl Into<vt::Value>) -> Result<(), StageAuthoringError> {
        self.set_at(value, None)
    }

    /// Set the attribute's value at `time`. Mirrors C++
    /// `UsdAttribute::Set(value, time)`.
    ///
    /// The value is validated against the composed declaration — exactly, no
    /// coercion, a block always passing — and the edit-target layer's own
    /// declaration must agree with the composed one (§6.5.1 of the core spec:
    /// a `color3f` value may land in a local `float3`, not in a local
    /// `point3f` or `double`), so a layer never holds a value of a kind it
    /// does not declare. The value is then written as validated, never
    /// recast against the local declaration. A spec the target lacks is
    /// stamped first, in a transaction of its own, from the declaration
    /// composition finds — the schema's, else the strongest authored spec's
    /// (C++ `UsdStage::_CreatePropertySpecForEditing`) — so an observer hears
    /// the attribute appear, then its value change.
    ///
    /// `time` is `None` to author the default value, or `Some(tc)` (a
    /// [`usd::TimeCode`](super::TimeCode), which a bare `TimeCode` coerces
    /// into) to author a time sample. A numeric time is in stage (composed)
    /// time: when the current edit target is an arc with a non-identity layer
    /// offset, the sample is keyed at the inverse-mapped source-layer time (C++
    /// `UsdEditTarget::MapToSpecTime`), so it reads back at `time` once
    /// composition re-applies the offset.
    ///
    /// A `timecode` value is a time coordinate in that same frame, so it is
    /// inverse-mapped alongside the key it is authored at, and a relative
    /// `pathExpression` is anchored against the owning prim and mapped into
    /// the target's namespace (C++ `_StageValueToFieldXf`); both read back
    /// unchanged.
    pub fn set_at(
        &self,
        value: impl Into<vt::Value>,
        time: impl Into<Option<super::TimeCode>>,
    ) -> Result<(), StageAuthoringError> {
        let schema = self.stage.prim_type_info_composed(self.path.prim_path())?;
        let plan = self.plan_authoring(vec![(value.into(), time.into())], false, None, &schema)?;
        plan.author(&self.stage, &self.path, |plan, layer, spec_path| {
            plan.write(layer.data_mut(), &spec_path)
        })
    }

    /// Set the attribute's spline at the edit target (C++
    /// `UsdAttribute::SetSpline`), which the attribute then reads at every
    /// numeric time its target authors no sample for.
    ///
    /// The spline must be one the composed declaration takes
    /// ([`sdf::ValueTypeName::validate_spline`]): of the attribute's own
    /// floating-point type, or time-valued and of doubles for a `timecode`
    /// attribute. It is in stage time, and is retimed into the target's as a
    /// sample's time is ([`set_at`](Self::set_at)). The spec is prepared like
    /// a value write.
    pub fn set_spline(&self, mut spline: ts::Spline) -> Result<(), StageAuthoringError> {
        let schema = self.stage.prim_type_info_composed(self.path.prim_path())?;
        let ensure = authoring::plan_property_spec(&self.stage, &self.path, sdf::SpecType::Attribute, None, &schema)?;
        let declared = self.composed_type(&ensure, &schema)?;
        declared.validate_spline(&spline)?;
        let plan = AttributeAuthoringPlan {
            effective: Some(declared),
            ensure,
            values: Vec::new(),
            clear: false,
        };
        // A spline the target's offset cannot retime is refused, where a
        // value mapped in passing would be left in stage time.
        let offset = self.stage.spec_time_offset();
        if !offset.is_identity() {
            spline.retime(offset.offset, offset.scale)?;
        }
        let spline = vt::Value::Spline(spline);
        plan.author(&self.stage, &self.path, |plan, layer, spec_path| {
            plan.set_spline(layer.data_mut(), &spec_path, spline)
        })
    }

    /// Block opinions from weaker layers: every local value opinion is
    /// removed and `default` becomes a value block, so nothing weaker resolves
    /// through (C++ `UsdAttribute::Block`, which is `Clear` followed by a
    /// block). The spec is prepared like a write — stamped when the target
    /// lacks it, its local declaration read fallibly — and the `timeSamples`
    /// field is erased whole, without decoding samples the block discards.
    pub fn block(&self) -> Result<(), StageAuthoringError> {
        let schema = self.stage.prim_type_info_composed(self.path.prim_path())?;
        let plan = self.plan_authoring(Vec::new(), false, None, &schema)?;
        plan.author(&self.stage, &self.path, |plan, layer, spec_path| {
            plan.block(layer.data_mut(), &spec_path)
        })
    }

    /// Remove every local value opinion — `default`, the whole `timeSamples`
    /// field and the spline — from the edit target (C++
    /// `UsdAttribute::Clear`), so weaker layers' opinions resolve again. A
    /// target holding no spec is left alone, and the sample field is erased
    /// without decoding it.
    pub fn clear(&self) -> Result<(), StageAuthoringError> {
        authoring::edit_existing::<Self>(&self.stage, &self.path, |spec| {
            spec.clear_default();
            spec.erase(sdf::FieldKey::TimeSamples.as_str());
            spec.clear_spline();
            Ok(())
        })
    }

    /// Remove the local `default` opinion (C++ `UsdAttribute::ClearDefault`);
    /// a target holding no spec is left alone.
    pub fn clear_default(&self) -> Result<(), StageAuthoringError> {
        authoring::edit_existing::<Self>(&self.stage, &self.path, |spec| {
            spec.clear_default();
            Ok(())
        })
    }

    /// Remove the local opinion at `time` (C++ `UsdAttribute::ClearAtTime`):
    /// the `default` for `None`, otherwise the one sample keyed at the
    /// inverse-mapped time, through the fallible sample-map update, so a
    /// malformed map is an error. A missing sample, a
    /// whole-field block and a target holding no spec are left alone.
    pub fn clear_at(&self, time: impl Into<Option<super::TimeCode>>) -> Result<(), StageAuthoringError> {
        let Some(time) = time.into() else {
            return self.clear_default();
        };
        let spec_time = self.stage.map_to_spec_time(time.value());
        authoring::edit_existing::<Self>(&self.stage, &self.path, |spec| {
            spec.erase_time_sample(spec_time)?;
            Ok(())
        })
    }

    /// Redeclare the attribute's value type on the edit target (C++
    /// `UsdAttribute::SetTypeName`). It authors at the edit target like every
    /// setter: a schema- or weaker-defined attribute with no local spec gets
    /// one stamped from its declaration first, and a handle nothing defines
    /// is an error. The local spec's values must fit the new type, on the
    /// terms [`sdf::AttributeSpecMut::set_type_name`] states.
    pub fn set_type_name(&self, type_name: impl Into<sdf::ValueTypeName>) -> Result<(), StageAuthoringError> {
        let type_name = type_name.into();
        authoring::author::<Self>(&self.stage, &self.path, |spec| Ok(spec.set_type_name(type_name)?))
    }

    /// The composed `colorSpace` metadata, falling back to what the
    /// attribute's schema declares (C++ `UsdAttribute::GetColorSpace`). A
    /// value that is not a token reads as unauthored.
    ///
    /// This is the attribute's own opinion. The color space that applies to
    /// the attribute also inherits from its prim and the prim's ancestors;
    /// [`ColorSpaceAPI::compute_attribute_name`](super::ColorSpaceAPI::compute_attribute_name)
    /// resolves it.
    pub fn color_space(&self) -> Result<Option<tf::Token>> {
        super::object::field(self, sdf::FieldKey::ColorSpace, vt::Value::try_as_token)
    }

    /// Whether the attribute has a `colorSpace`, authored or declared by its
    /// schema (C++ `UsdAttribute::HasColorSpace`).
    pub fn has_color_space(&self) -> Result<bool> {
        self.has_metadata(sdf::FieldKey::ColorSpace.as_str())
    }

    /// Author the `colorSpace` metadata on the edit target (C++
    /// `UsdAttribute::SetColorSpace`).
    pub fn set_color_space(&self, color_space: impl Into<tf::Token>) -> Result<(), StageAuthoringError> {
        let color_space = color_space.into();
        authoring::author::<Self>(&self.stage, &self.path, |spec| {
            spec.set_color_space(color_space);
            Ok(())
        })
    }

    /// Drop the edit target's `colorSpace` opinion (C++
    /// `UsdAttribute::ClearColorSpace`).
    pub fn clear_color_space(&self) -> Result<(), StageAuthoringError> {
        self.clear_metadata(sdf::FieldKey::ColorSpace.as_str())
    }

    /// Author a generic metadata field on the attribute spec. Mirrors C++
    /// `UsdAttribute::SetMetadata(name, value)`.
    ///
    /// Used for fields the schema layers on top of the core attribute
    /// metadata (e.g. UsdSkel's `weight` on `inbetweens:NAME`, UsdGeom's
    /// `elementSize` / `interpolation` on primvars). The dedicated setters
    /// above (`set_variability`, `set_custom`, `set_color_space`) cover the
    /// common cases — reach for this one when the schema requires a custom
    /// field key not represented by [`sdf::FieldKey`].
    ///
    /// `key` is `&'static str` so the change-tracking layer can record it
    /// without copying; pass a `pub const FOO: &str = "..."` token rather than
    /// a runtime-built string.
    ///
    /// `value` is in stage time, so any `timecode` it holds is mapped into the
    /// edit target's own time frame, and any path expression into its
    /// namespace (C++ `_StageValueToFieldXf`).
    ///
    /// A value of another type than the field holds is converted to it where
    /// nothing is lost (an `int` 1 to a `bool`, a string to a `token`), and is
    /// [`StageAuthoringError::ValueType`] otherwise.
    ///
    /// A field with a dedicated setter — `default`, `timeSamples`,
    /// `typeName`, `connectionPaths`, `variability`, `custom` — is refused as
    /// [`ReservedField`](StageAuthoringError::ReservedField): those setters
    /// validate what they write, and this call must not bypass them.
    pub fn set_metadata(&self, key: &'static str, value: impl Into<vt::Value>) -> Result<(), StageAuthoringError> {
        authoring::check_reserved(sdf::SpecType::Attribute, key)?;
        let value = self.stage.metadata_to_spec(&self.path, key, value.into())?;
        authoring::author::<Self>(&self.stage, &self.path, |spec| {
            spec.set(key, value);
            Ok(())
        })
    }

    /// Remove a metadata field's opinion from the attribute's spec on the
    /// edit-target layer. Mirrors C++ `UsdObject::ClearMetadata`.
    ///
    /// Only the local opinion goes away; one on a weaker layer still composes.
    /// Erasing reaches only an attribute spec the layer already holds, so a
    /// property it says nothing about stays absent from it.
    pub fn clear_metadata(&self, key: &'static str) -> Result<(), StageAuthoringError> {
        authoring::check_reserved(sdf::SpecType::Attribute, key)?;
        authoring::edit_existing::<Self>(&self.stage, &self.path, |spec| {
            spec.erase(key);
            Ok(())
        })
    }

    /// Read-modify-write a metadata field on the attribute's spec at the edit
    /// target. `f` receives the field's current opinion on that layer (`None`
    /// when it is unauthored locally) and returns the value to author, or
    /// `None` to remove the local opinion.
    ///
    /// The attribute-level sibling of [`Prim::update_metadata`]: reading the
    /// local opinion rather than the composed value keeps opinions on weaker
    /// layers from being flattened into the edit target, which matters for the
    /// dictionary-valued fields value resolution merges key-by-key across
    /// layers (spec 12.2.5), such as UsdShade's `sdrMetadata`.
    ///
    /// The read is fallible so an undecodable local field surfaces instead of
    /// reading back as absent and being overwritten.
    ///
    /// Both sides of `f` are in the target layer's own time frame, since it
    /// reads and writes that one layer: a `timecode` arrives as the layer holds
    /// it and is authored back the same way.
    ///
    /// `key` is `&'static str` for the same change-tracking reason as
    /// [`set_metadata`](Self::set_metadata).
    pub fn update_metadata<F>(&self, key: &'static str, f: F) -> Result<(), StageAuthoringError>
    where
        F: FnOnce(Option<vt::Value>) -> Option<vt::Value>,
    {
        authoring::update_metadata::<Self>(&self.stage, &self.path, key, f)
    }

    /// Author the attribute's `connectionPaths` — the `.connect` targets
    /// that wire this attribute to other properties. Mirrors C++
    /// `UsdAttribute::SetConnections` / `UsdShadeInput::ConnectToSource`.
    ///
    /// Each path is a full property path including its namespace, e.g.
    /// `</Mat/Tex.outputs:rgb>` or `</Mat.inputs:diffuseColor>`. Replaces
    /// any previously authored connections (the list op is written
    /// `explicit`), each mapped into the edit target's layer namespace, one
    /// the mapping does not reach being
    /// [`OutsideEditTarget`](StageAuthoringError::OutsideEditTarget). This is
    /// the primitive every UsdShade input/output connection is built on.
    /// Setting the connections it holds still reports it changed, as in C++.
    pub fn set_connections(&self, targets: impl IntoIterator<Item: sdf::IntoPath>) -> Result<(), StageAuthoringError> {
        let targets = authoring::targets_for_authoring(&self.stage, &self.path, targets)?;
        authoring::author::<Self>(&self.stage, &self.path, |spec| {
            Ok(spec.edit_connections().clear_and_set(targets)?)
        })
    }

    /// Author an explicit empty connection list on the edit target, which
    /// hides the connections weaker layers author (C++ `SetConnections({})`).
    pub fn block_connections(&self) -> Result<(), StageAuthoringError> {
        authoring::author::<Self>(&self.stage, &self.path, |spec| Ok(spec.edit_connections().block()?))
    }

    /// Wire this attribute to a single `source` property, replacing any
    /// existing connections: [`set_connections`](Attribute::set_connections)
    /// over one source. It authors no source that is not defined, which C++
    /// `UsdShadeInput` / `UsdShadeOutput::ConnectToSource` does. The
    /// connection is authored on this (the consuming) property's spec.
    pub fn connect_to(&self, source: &Attribute) -> Result<(), StageAuthoringError> {
        self.set_connections([source.path().clone()])
    }

    /// Put `target` at the back of the edit target's prepended list, where
    /// C++ `UsdAttribute::AddConnection` puts one unless told otherwise; see
    /// [`add_connection_at`](Self::add_connection_at).
    pub fn add_connection(&self, target: impl sdf::IntoPath) -> Result<(), StageAuthoringError> {
        self.add_connection_at(target, ListPosition::default())
    }

    /// Put `target` at `position` in the edit target's `connectionPaths`
    /// (C++ `UsdAttribute::AddConnection`); see [`ListPosition`]. The target
    /// is mapped as [`set_connections`](Self::set_connections) maps one.
    pub fn add_connection_at(
        &self,
        target: impl sdf::IntoPath,
        position: ListPosition,
    ) -> Result<(), StageAuthoringError> {
        let target = authoring::target_for_authoring(&self.stage, &self.path, target)?;
        authoring::author::<Self>(&self.stage, &self.path, move |spec| {
            Ok(spec
                .edit_connections()
                .edit(|op| list_edit::insert(op, target, position))?)
        })
    }

    /// Remove a single connection target, mapped as
    /// [`set_connections`](Self::set_connections) maps one (C++
    /// `UsdAttribute::RemoveConnection`): dropped from the lists the edit
    /// target contributes it through and, unless its op is explicit,
    /// recorded as deleted so a weaker layer's copy goes too. Returns
    /// whether an opinion changed.
    pub fn remove_connection(&self, target: impl sdf::IntoPath) -> Result<bool, StageAuthoringError> {
        let target = authoring::target_for_authoring(&self.stage, &self.path, target)?;
        // A delete list-op still needs a property spec to carry it, stamped
        // as any other write stamps it.
        let mut removed = false;
        authoring::author::<Self>(&self.stage, &self.path, |spec| {
            removed = spec.edit_connections().remove(&target)?;
            Ok(())
        })?;
        Ok(removed)
    }

    /// Clear all authored `connectionPaths` on the edit target (C++
    /// `UsdAttribute::ClearConnections`). A target holding no spec is left
    /// alone, and the layer records a change only when an opinion went away.
    pub fn clear_connections(&self) -> Result<(), StageAuthoringError> {
        authoring::edit_existing::<Self>(&self.stage, &self.path, |spec| {
            spec.edit_connections().clear();
            Ok(())
        })
    }

    /// `true` when any connection opinion is authored — including an
    /// explicit-empty list op (`.connect = []`), the canonical way to
    /// block weaker-layer connections. Mirrors C++
    /// `UsdAttribute::HasAuthoredConnections`.
    pub fn has_authored_connections(&self) -> Result<bool> {
        Ok(self
            .stage
            .field::<vt::Value>(&self.path, sdf::FieldKey::ConnectionPaths)?
            .is_some())
    }

    /// Composed `connectionPaths`, with list-op edits folded across every
    /// contributing layer (prepend / append / add / delete). Returns an empty
    /// vec when no connection is authored, the path is not a property, or the
    /// stage does not hold the owning prim. Mirrors C++
    /// `UsdAttribute::GetConnections`.
    pub fn connections(&self) -> Result<Vec<sdf::Path>> {
        Ok(self.connections_composed()?)
    }

    /// [`connections`](Self::connections) at the composition tier, for the
    /// authoring paths that dedup against the composed list.
    fn connections_composed(&self) -> Result<Vec<sdf::Path>, pcp::QueryError> {
        self.stage
            .masked_opinions(&self.path, |g, cache| cache.connection_paths(g, &self.path))
    }

    /// Composes this attribute's connection paths together with the paths its
    /// list-op deletes, returned as `(connections, deleted)` (C++
    /// `PcpBuildFilteredTargetIndex` and its `deletedPaths` out-param). Both are
    /// empty when the stage does not hold the owning prim.
    pub fn compute_connections(&self) -> Result<(Vec<sdf::Path>, Vec<sdf::Path>)> {
        Ok(self.stage.masked_opinions(&self.path, |g, cache| {
            cache.compute_attribute_connection_paths(g, &self.path)
        })?)
    }

    /// Composed `variability` for this attribute (spec 12.2.3: the weakest
    /// spec's). Mirrors C++ `UsdAttribute::GetVariability`. A spec that
    /// stores no variability is `varying`, and one that stores a block is
    /// passed over. `None` where no spec of the attribute exists and no
    /// schema declares it.
    ///
    /// A schema that declares this attribute wins outright: variability is part
    /// of the declaration, so an authored opinion cannot make a `uniform`
    /// attribute animate.
    pub fn variability(&self) -> Result<Option<sdf::Variability>> {
        if let Some(declared) = self.declared_variability()? {
            return Ok(Some(declared));
        }
        let typed =
            self.stage
                .required_field(&self.path, sdf::FieldKey::Variability, pcp::RequiredRule::WeakestTyped)?;
        Ok(super::decode_value::<_, pcp::QueryError>(typed)?)
    }

    /// The variability this attribute's schema declares, if a schema declares
    /// the attribute at all.
    ///
    /// A schema that omits the field declares the default, so this is a
    /// property of the declaration existing — not of the field being authored.
    fn declared_variability(&self) -> Result<Option<sdf::Variability>, pcp::QueryError> {
        let Some((info, name)) = authoring::declaring_schema(&self.stage, &self.path)? else {
            return Ok(None);
        };
        Ok(info
            .prim_definition()
            .property(&name)
            .map(|property| property.variability()))
    }

    /// `true` when an attribute is composed at this path — an authored spec,
    /// or a declaration from the owning prim's schema. Mirrors C++
    /// `UsdAttribute::IsDefined`.
    ///
    /// The composed spec answers first and a schema declaration answers for a
    /// path no layer authors, so a relationship composed where a schema
    /// declares an attribute is not one.
    pub fn is_defined(&self) -> Result<bool> {
        let spec_type = match self.stage.spec_type(&self.path)? {
            Some(spec_type) => Some(spec_type),
            None => self.declared_spec_type()?,
        };
        Ok(spec_type == Some(sdf::SpecType::Attribute))
    }

    /// Composed value type (the `typeName` field) as a registered type name
    /// (C++ `UsdAttribute::GetTypeName`): `None` when nothing declares one, or
    /// the declared spelling is not in the type table. The spelling itself is
    /// metadata, `metadata::<tf::Token>(sdf::FieldKey::TypeName)`.
    ///
    /// A schema that declares this attribute wins outright, as it does for
    /// [`variability`](Self::variability): the value type is part of the
    /// declaration, so an authored `typeName` cannot redeclare a schema
    /// attribute as a different type. Composition answers only for an
    /// attribute no schema declares.
    pub fn type_name(&self) -> Result<Option<sdf::ValueTypeName>> {
        Ok(self
            .declared_type_token()?
            .and_then(|token| sdf::ValueTypeName::find(token.as_str())))
    }

    /// The semantic role of the composed value type (C++
    /// `UsdAttribute::GetRoleName`): `Some(Role::Color)` for a `color3f`,
    /// `None` for a foundational type or an attribute with no registered type.
    pub fn role(&self) -> Result<Option<sdf::Role>> {
        Ok(self.type_name()?.and_then(|type_name| type_name.role()))
    }

    /// The `typeName` token as declared — by the schema first, else by the
    /// strongest composed opinion — whatever its spelling. The read behind
    /// [`type_name`](Self::type_name), [`role`](Self::role) and the value
    /// checks; it never feeds spec creation.
    fn declared_type_token(&self) -> Result<Option<tf::Token>, pcp::QueryError> {
        let schema = self.stage.prim_type_info_composed(self.path.prim_path())?;
        self.declared_type_in(&schema)
    }

    /// [`declared_type_token`](Self::declared_type_token) with the schema
    /// declaration read from `schema`, the owning prim's.
    fn declared_type_in(&self, schema: &PrimTypeInfo) -> Result<Option<tf::Token>, pcp::QueryError> {
        if let Some(declared) = authoring::schema_field_in(schema, &self.path, sdf::FieldKey::TypeName.as_str()) {
            return Ok(declared.try_as_token());
        }
        Ok(self
            .stage
            .field::<vt::Value>(&self.path, sdf::FieldKey::TypeName)?
            .and_then(vt::Value::try_as_token))
    }

    /// The composed value type an attribute authored under `ensure` has: the
    /// declaration the plan stamps, which composition already chose, or the
    /// composed declaration where the edit target holds the spec and the plan
    /// stamps nothing.
    fn composed_type(
        &self,
        ensure: &authoring::EnsurePlan,
        schema: &PrimTypeInfo,
    ) -> Result<sdf::ValueTypeName, StageAuthoringError> {
        match ensure.attribute_type() {
            Some(declared) => Ok(declared.clone()),
            None => Ok(sdf::ValueTypeName::from(
                self.declared_type_in(schema)?.ok_or(sdf::ValueTypeError::Empty)?,
            )),
        }
    }

    /// The read phase of a value write (see [`AttributeAuthoringPlan`]): each
    /// of `values` validated against the composed declaration, the spec plan,
    /// and each value and its time mapped for the edit target, with the
    /// target's own values cleared first where `clear` is set. Runs outside
    /// any transaction, so every composition query happens here.
    ///
    /// The spec plan resolves first because a plan that stamps a spec has
    /// already found the declaration to stamp it from, which is the composed
    /// declaration the value is checked against; only a target that holds the
    /// spec already leaves the plan with nothing to say about the type, and
    /// that one case reads it.
    fn plan_authoring(
        &self,
        values: Vec<(vt::Value, Option<super::TimeCode>)>,
        clear: bool,
        fallback: Option<authoring::PropertyDeclaration>,
        schema: &PrimTypeInfo,
    ) -> Result<AttributeAuthoringPlan, StageAuthoringError> {
        let ensure =
            authoring::plan_property_spec(&self.stage, &self.path, sdf::SpecType::Attribute, fallback, schema)?;
        let effective = if values.iter().all(|(value, _)| value.is_value_block()) {
            None
        } else {
            let declared = self.composed_type(&ensure, schema)?;
            for (value, _) in &values {
                declared.validate(value)?;
            }
            Some(declared)
        };
        let values = values
            .into_iter()
            .map(|(value, time)| {
                let spec_time = time.map(|time| self.stage.map_to_spec_time(time.value()));
                (self.stage.map_to_spec_value(&self.path, value), spec_time)
            })
            .collect();
        Ok(AttributeAuthoringPlan {
            effective,
            ensure,
            values,
            clear,
        })
    }

    /// Composed default value decoded to `T`. The convenience spelling of
    /// `get_at(None)`; mirrors C++ `UsdAttribute::Get`.
    ///
    /// `T` is any [`vt::FromValue`]: a scalar (`get::<f32>()`), an array
    /// (`get::<Vec<f32>>()`), a token enum, or [`vt::Value`] itself
    /// (`get::<vt::Value>()`) for the raw value.
    pub fn get<T>(&self) -> Result<Option<T>>
    where
        T: vt::FromValue,
        T::Error: Into<crate::Error>,
    {
        self.get_at(None)
    }

    /// Composed value at `time` decoded to `T`. Mirrors C++
    /// `UsdAttribute::Get(value, time)`.
    ///
    /// `time` is `None` to read the default value, or `Some(tc)` (a
    /// [`usd::TimeCode`](super::TimeCode), which a bare `TimeCode` coerces
    /// into) to resolve a time sample under the stage's [`InterpolationType`].
    ///
    /// When no layer authors a value, the attribute's schema supplies its
    /// fallback; [`resolve_info`](Self::resolve_info) reports which answered.
    ///
    /// The read is typed as C++'s is, and never casts. At the default time an
    /// opinion of a kind `T` does not accept is passed over for a weaker one,
    /// and then for the fallback. At a numeric time the strongest source
    /// answers whatever its kind. Either way, a winning value of a kind `T`
    /// does not accept reads as `None`, and failing to convert a value of a
    /// kind it accepts is an error.
    ///
    /// [`InterpolationType`]: super::InterpolationType
    pub fn get_at<T>(&self, time: impl Into<Option<super::TimeCode>>) -> Result<Option<T>>
    where
        T: vt::FromValue,
        T::Error: Into<crate::Error>,
    {
        super::decode_value(self.value_at::<T>(time)?)
    }

    /// The composed value at `time` that a read of `T` decodes, undecoded:
    /// the opinion [`get_at`](Self::get_at) selects for `T`, and `None` where
    /// that read finds no value of a kind `T` accepts.
    ///
    /// For a caller that transforms the value before decoding it, such as an
    /// array that is reindexed, and has to transform the same opinion a typed
    /// read would return.
    pub fn value_at<T: vt::FromValue>(&self, time: impl Into<Option<super::TimeCode>>) -> Result<Option<vt::Value>> {
        let time = time.into().map(|time| time.value());
        let read = pcp::ValueRead {
            accepts: Some(T::accepts_kind),
            ..pcp::ValueRead::default()
        };
        let value = self.stage.resolve_at(&self.path, time, read)?;
        Ok(self
            .finish_composition(value)?
            .filter(|value| T::accepts_kind(vt::ValueKind::from(value))))
    }

    /// The composed value at `time`, undecoded, with its `asset` paths as
    /// `assets` says: what a flattened layer keeps (C++
    /// `Usd_FlattenAccess::ResolveValueForFlatten`).
    pub(crate) fn value_with(&self, time: Option<f64>, assets: pcp::AssetMode) -> Result<Option<vt::Value>> {
        let read = pcp::ValueRead {
            assets,
            ..pcp::ValueRead::default()
        };
        let value = self.stage.resolve_at(&self.path, time, read)?;
        self.finish_composition(value)
    }

    /// Closes what the authored sources composed against the schema tier,
    /// which owns the weakest opinion an attribute has.
    ///
    /// The authored sources are as far as composition reaches in `pcp`, so a
    /// value that outlived them — a path expression still holding a `%_`, a
    /// dictionary — comes back with its composition open, and a property none
    /// of them answered comes back with none at all. The fallback is the last
    /// opinion to fold into either (C++
    /// `UsdStage::_ResolveInfoResolver::ProcessFallback`), and a reference no
    /// opinion answers then resolves to the empty expression rather than
    /// leaving a `%_` in a resolved value — including one the fallback itself
    /// holds.
    ///
    /// A value withheld at the queried time, such as a blocked sample, is no
    /// value at all: C++ `UsdAttribute::Get` fails there rather than reading
    /// the fallback.
    pub(super) fn finish_composition(&self, value: pcp::TimedValue) -> Result<Option<vt::Value>> {
        let mut composing = match value {
            pcp::TimedValue::Value(value) => pcp::Composing::resumed(value),
            pcp::TimedValue::NoValue => return Ok(None),
            pcp::TimedValue::Fallback => pcp::Composing::new(),
        };
        if (composing.is_empty() || composing.is_open())
            && let Some(fallback) = self.fallback_value()?
        {
            composing.fold_rooted(fallback);
        }
        Ok(composing.close())
    }

    /// The value this attribute's schema declares when nothing is authored
    /// (C++ `UsdPrimDefinition::GetAttributeFallbackValue`).
    ///
    /// Resolved against the stage's
    /// [`SchemaRegistry`](super::SchemaRegistry), from the owning
    /// prim's composed `typeName` and `apiSchemas`. `None` when no schema
    /// declares this attribute, or declares it without a fallback.
    ///
    /// An `asset` fallback is anchored against the schematics that declared
    /// it, at wherever that layer resolved from, and a path expression at the
    /// owning prim.
    pub fn fallback_value(&self) -> Result<Option<vt::Value>> {
        let Some((info, name)) = authoring::schema_definition(&self.stage, &self.path)? else {
            return Ok(None);
        };
        let Some(property) = info.prim_definition().property(&name) else {
            return Ok(None);
        };
        let Some(value) = property.attribute_fallback() else {
            return Ok(None);
        };
        let value = value.anchor_path_expressions(&self.path);
        // Asset anchoring passes any other value through untouched, so this
        // gates only to keep the ordinary read off the composition borrow it
        // takes.
        if !value.is_asset_valued() {
            return Ok(Some(value));
        }
        Ok(Some(self.stage.resolve_schema_asset(property.fallback_source(), value)))
    }

    /// Whether the declaring schema supplies a value to fall back on.
    ///
    /// Reads the filtered fallback, not the raw field: a composed schema
    /// property can retract an inherited fallback by authoring a value block,
    /// which leaves the field present but supplies nothing.
    fn has_schema_fallback(&self) -> Result<bool, pcp::QueryError> {
        let Some((info, name)) = authoring::schema_definition(&self.stage, &self.path)? else {
            return Ok(false);
        };
        Ok(info.prim_definition().attribute_fallback(&name).is_some())
    }

    /// The spec type the owning prim's schema declares for this property, or
    /// `None` when no schema declares it.
    pub(super) fn declared_spec_type(&self) -> Result<Option<sdf::SpecType>, pcp::QueryError> {
        let Some((info, name)) = authoring::schema_definition(&self.stage, &self.path)? else {
            return Ok(None);
        };
        Ok(info
            .prim_definition()
            .property(&name)
            .map(|property| property.spec_type()))
    }

    /// `true` when a layer authors a value for this attribute, as a `default`,
    /// time samples or value clips (C++ `UsdAttribute::HasAuthoredValue`). A
    /// block is not a value, and neither is the schema fallback.
    pub fn has_authored_value(&self) -> Result<bool> {
        Ok(self.resolve_info()?.has_authored_value())
    }

    /// `true` when the attribute resolves a value from any source, the schema
    /// fallback included (C++ `UsdAttribute::HasValue`). A blocked `default`
    /// over an attribute with no fallback leaves it with none. A sample map or
    /// value clip set that blocks the value counts, as C++ names it the source:
    /// it withholds only numeric reads, and the default-time read goes past it.
    pub fn has_value(&self) -> Result<bool> {
        let info = self.resolve_info()?;
        Ok(info.source() != ResolveInfoSource::None || info.blocked_by().is_some_and(ResolveInfoSource::varies))
    }

    /// Where the value [`get`](Self::get) returns comes from, without producing
    /// it (C++ `UsdAttribute::GetResolveInfo`).
    ///
    /// Reports the *proximal* source: the one that answers without naming a
    /// time. That is not necessarily what [`get`](Self::get) returns, which
    /// resolves at the default time — use
    /// [`resolve_info_at`](Self::resolve_info_at) to ask about a specific time.
    pub fn resolve_info(&self) -> Result<ResolveInfo> {
        self.build_resolve_info(pcp::ResolveMode::Proximal)
    }

    /// Whether a spline is the attribute's strongest value source (C++
    /// `UsdAttribute::HasSpline`): no stronger site authors time samples, and
    /// no stronger clip set sources the attribute.
    pub fn has_spline(&self) -> Result<bool> {
        Ok(self.resolve_info()?.source() == ResolveInfoSource::Spline)
    }

    /// The spline the attribute reads from, in stage time, where a spline is
    /// its strongest value source (C++ `UsdAttribute::GetSpline`).
    pub fn spline(&self) -> Result<Option<ts::Spline>> {
        let info = self.resolve_info()?;
        let Some(site) = info.spec_site().filter(|_| info.source() == ResolveInfoSource::Spline) else {
            return Ok(None);
        };
        // TODO(perf): the resolve walk read this spline to name it the
        // source, and a crate layer decodes it again here. The walk's
        // resolution could carry the spline it found.
        let layer = site.layer.try_borrow()?;
        let Some(field) = layer.data().try_field(&site.path, sdf::FieldKey::Spline.as_str())? else {
            return Ok(None);
        };
        let Some(mut spline) = field.into_owned().try_as_spline() else {
            return Ok(None);
        };
        // Authored in its layer's time and read in the stage's. An offset
        // that cannot retime the spline is an error here, where a field read
        // would hand the spline back as its layer holds it.
        if !site.offset.is_identity() {
            spline.retime(site.offset.offset, site.offset.scale)?;
        }
        Ok(Some(spline))
    }

    /// Where the value at `time` comes from, without producing it.
    ///
    /// `time` is `None` for the default time — matching
    /// [`get_at`](Self::get_at) — or `Some(tc)` for a numeric one.
    pub fn resolve_info_at(&self, time: impl Into<Option<TimeCode>>) -> Result<ResolveInfo> {
        self.build_resolve_info(pcp::ResolveMode::at(time.into().map(|time| time.value())))
    }

    /// The site that would shadow a default authored for this attribute at
    /// the stage's current edit target, or `None` where that default would be
    /// the one a read at the default time returns. The convenience spelling
    /// of [`shadowing_opinion_at(None)`](Self::shadowing_opinion_at).
    pub fn shadowing_opinion(&self) -> Result<Option<SpecSite>> {
        self.shadowing_opinion_at(None)
    }

    /// The site that would shadow a value authored for this attribute at the
    /// stage's current edit target, or `None` where that value would be the
    /// one a read at `time` returns. A `time` of `None` is the default time.
    ///
    /// A site shadows when it is stronger than the edit target's and holds a
    /// value opinion the read looks at. A read at the default time looks at
    /// defaults and value blocks alone. A read at a numeric time also looks
    /// at time samples and at value clips, and a clip set counts where its
    /// manifest declares the attribute, since it then answers with a value
    /// or a block at every numeric time.
    ///
    /// The value in question at a numeric time is a sample, so a stronger
    /// blocked `timeSamples` field shadows it there: the block withholds
    /// every weaker sample. At the default time that block shadows nothing,
    /// since it leaves a default to answer. A stronger spec that only
    /// declares the attribute never shadows. Where several sites shadow, the
    /// strongest is the one returned.
    ///
    /// The answer describes the current composition and edit target. Where
    /// authoring the value would create prim specs, it accounts for those
    /// specs. An edit target the attribute would not compose from once the
    /// value is authored there is
    /// [`OutsideEditTarget`](super::StageAuthoringError::OutsideEditTarget),
    /// since the value would not be read at all. Value-clip layers and
    /// manifests are read as they stand, even when one is the edit target's. A
    /// layer that only those specs would bring in is opened to answer.
    pub fn shadowing_opinion_at(&self, time: impl Into<Option<TimeCode>>) -> Result<Option<SpecSite>> {
        let time = time.into().map(|time| time.value());
        self.stage.shadowing_opinion(&self.path, time)
    }

    /// Adds the schema tier `pcp` knows nothing about to the authored source it
    /// resolved: a blocked or absent authored value falls through to the
    /// prim definition's fallback (spec §12.3.6).
    fn build_resolve_info(&self, mode: pcp::ResolveMode) -> Result<ResolveInfo> {
        let resolved = self.stage.resolve_info(&self.path, mode)?;
        let source = match resolved.source {
            pcp::ResolveSourceKind::None if !resolved.withheld && self.has_schema_fallback()? => {
                ResolveInfoSource::Fallback
            }
            kind => source_of(kind),
        };
        // A schema fallback and an absent value come from no composition node
        // and no spec, even when a block at one is what sent resolution there.
        let (node, spec, weaker) = match source {
            ResolveInfoSource::Fallback | ResolveInfoSource::None => (None, None, Vec::new()),
            _ => (resolved.node, resolved.spec, resolved.weaker),
        };
        // A contributor answered the same walk the reported source did, from
        // whichever tier it was found in, so each link is that much of a
        // resolve info and chains no further.
        let mut weaker: Vec<_> = weaker
            .into_iter()
            .map(|site| ResolveInfo {
                source: source_of(site.kind),
                node: Some(site.node),
                spec: site.spec,
                weaker: Vec::new(),
                composes_over_varying: false,
                has_authored_opinion: true,
                blocked_by: None,
            })
            .collect();
        // A composition the layer opinions left open ends at the schema tier,
        // so the fallback that closed it is the chain's last link — authored by
        // no layer, and so naming no node and no spec.
        if resolved.open && self.has_schema_fallback()? {
            weaker.push(ResolveInfo {
                source: ResolveInfoSource::Fallback,
                node: None,
                spec: None,
                weaker: Vec::new(),
                composes_over_varying: false,
                has_authored_opinion: false,
                blocked_by: None,
            });
        }
        Ok(ResolveInfo {
            source,
            node,
            spec,
            weaker,
            composes_over_varying: resolved.varies,
            has_authored_opinion: resolved.authored,
            blocked_by: resolved.blocked_by.map(source_of),
        })
    }

    /// Retrieves the composed default [`vt::Value`] and casts it to `T` via the
    /// registered coercions ([`vt::Value::cast`]).
    ///
    /// Unlike [`get`](Attribute::get) — a strict fetch that requires the exact
    /// held variant (`get::<String>()` reads a `Value::String` but not a
    /// `Value::Token`) — `cast` *converts* the value to `T` (numeric scalars
    /// range-checked, `token` ↔ `string`, vector/quaternion precision) and
    /// returns an error if no conversion to `T` applies. `None` when no layer
    /// authored an opinion.
    pub fn cast<T: vt::FromValueCast>(&self) -> Result<Option<T>> {
        match self.get::<vt::Value>()? {
            Some(value) => Ok(Some(value.cast::<T>()?)),
            None => Ok(None),
        }
    }

    /// Composed value of a generic metadata field on the attribute decoded to
    /// `T`, falling back to what the attribute's schema declares; a declared
    /// dictionary composes under an authored one. Mirrors C++
    /// `UsdObject::GetMetadata(name, &value)`.
    ///
    /// The read counterpart of [`Attribute::set_metadata`]; used for the
    /// schema-layered fields it authors (UsdGeom's `interpolation` /
    /// `elementSize` on primvars, UsdSkel's inbetween `weight`, …). Decode to
    /// the field's type (`metadata::<i32>("elementSize")`) or to
    /// [`vt::Value`] for the raw value.
    pub fn metadata<T>(&self, key: &str) -> Result<Option<T>>
    where
        T: TryFrom<vt::Value>,
        T::Error: Into<crate::Error>,
    {
        // `typeName`, `variability` and `custom` each resolve by their own rule
        // (C++ `_GetSpecialPropMetadataImpl`).
        if key == sdf::FieldKey::Custom.as_str() {
            return Ok(authoring::custom(&self.stage, &self.path)?.and_then(|custom| T::try_from(custom).ok()));
        }
        if let Some(special) = self.special_metadata(key)? {
            return Ok(T::try_from(special).ok());
        }
        authoring::metadata(&self.stage, &self.path, key)
    }

    /// The value of a field whose resolution is not plain composition, or
    /// `None` when `key` is an ordinary metadata field.
    fn special_metadata(&self, key: &str) -> Result<Option<vt::Value>> {
        if key == sdf::FieldKey::TypeName.as_str() {
            return Ok(self.declared_type_token()?.map(vt::Value::Token));
        }
        if key == sdf::FieldKey::Variability.as_str() {
            // The weakest spec's value as it stores it, a block included (C++
            // `_GetAttrVariabilityImpl`), unless a schema declares it.
            if let Some(declared) = self.declared_variability()? {
                return Ok(Some(vt::Value::Variability(declared)));
            }
            let rule = pcp::RequiredRule::of(sdf::FieldKey::Variability, sdf::SpecType::Attribute);
            return Ok(self
                .stage
                .required_field(&self.path, sdf::FieldKey::Variability, rule)?);
        }
        Ok(None)
    }

    /// The `timeSamples` map [`get_at`](Self::get_at) resolves the value from,
    /// retimed to stage time, or `None` when the source that answers is not a
    /// `timeSamples` opinion.
    ///
    /// A winning value-clip set answers with a schedule rather than a map, so it
    /// reports `None` here; its times reach
    /// [`time_sample_times`](Self::time_sample_times).
    pub fn time_samples(&self) -> Result<Option<sdf::TimeSampleMap>> {
        self.stage.time_samples(&self.path)
    }

    /// Builds an [`AttributeQuery`] for this attribute — a cached value source
    /// for repeated time-code reads. Mirrors C++ `UsdAttributeQuery(attr)`.
    /// Prefer this over calling [`get_at`](Attribute::get_at) in a loop when
    /// sampling one attribute at many time codes, since the query resolves the
    /// value source once.
    pub fn query(&self) -> AttributeQuery {
        AttributeQuery::new(self)
    }

    /// The authored sample times in ascending order, or empty when none are
    /// authored. Mirrors C++ `UsdAttribute::GetTimeSamples`.
    ///
    /// The times belong to whichever source [`get_at`](Self::get_at) resolves
    /// the value from, retimed to stage time. A source that answers with a
    /// constant contributes none, so a `default` that hides a weaker layer's
    /// samples leaves this empty.
    pub fn time_sample_times(&self) -> Result<Vec<f64>> {
        Ok(self.stage.time_sample_times(&self.path)?.unwrap_or_default())
    }

    /// The authored sample times within `interval`, in ascending order.
    /// Mirrors C++ `UsdAttribute::GetTimeSamplesInInterval`.
    ///
    /// Each end of the interval is closed or open as the [`gf::Interval`]
    /// says, and a range converts into one: for samples authored at
    /// `{0, 5, 10}`, `time_samples_in(2.0..=8.0)` returns `[5.0]`,
    /// `time_samples_in(0.0..=5.0)` returns `[0.0, 5.0]`, and
    /// `time_samples_in(0.0..5.0)` returns `[0.0]`.
    ///
    /// TODO(perf): the interval is applied after every sample time has been
    /// resolved. C++ `_SamplesInIntervalResolver` clips each contributing
    /// source to the interval, mapped through that source's layer offset,
    /// before gathering, and stops the walk once a source holds the sample
    /// bracketing the interval's start; carrying the interval into
    /// `IndexCache::time_sample_times` would do the same here.
    pub fn time_samples_in(&self, interval: impl Into<gf::Interval>) -> Result<Vec<f64>> {
        let interval = interval.into();
        let mut times = self.time_sample_times()?;
        times.retain(|t| interval.contains(*t));
        Ok(times)
    }

    /// The authored sample times of every attribute in `attributes`, as one
    /// ascending list without repeats. Mirrors C++
    /// `UsdAttribute::GetUnionedTimeSamples`.
    ///
    /// These are the times a consumer sampling several attributes together
    /// steps through — the components of a joint transform, the ops of a
    /// transform stack. The attributes may belong to different stages.
    pub fn unioned_time_samples<'a>(attributes: impl IntoIterator<Item = &'a Attribute>) -> Result<Vec<f64>> {
        Self::unioned_time_samples_in(attributes, f64::NEG_INFINITY..=f64::INFINITY)
    }

    /// The authored sample times of every attribute in `attributes` within
    /// `interval`, as one ascending list without repeats. Mirrors C++
    /// `UsdAttribute::GetUnionedTimeSamplesInInterval`.
    pub fn unioned_time_samples_in<'a>(
        attributes: impl IntoIterator<Item = &'a Attribute>,
        interval: impl Into<gf::Interval>,
    ) -> Result<Vec<f64>> {
        let interval = interval.into();
        let mut times = Vec::new();
        for attribute in attributes {
            times.extend(attribute.time_samples_in(interval)?);
        }
        sdf::normalize_sample_times(&mut times);
        Ok(times)
    }

    /// The number of authored time samples, zero when none. Mirrors C++
    /// `UsdAttribute::GetNumTimeSamples`.
    pub fn num_time_samples(&self) -> Result<usize> {
        self.stage.num_time_samples(&self.path)
    }

    /// The pair of authored sample times bracketing `time`, or `None` when no
    /// samples are authored. Mirrors C++
    /// `UsdAttribute::GetBracketingTimeSamples`: the pair collapses to one
    /// repeated time at or beyond an end sample, or when `time` lands exactly
    /// on a sample; otherwise `lower < time < upper`. The two-sample primitive
    /// behind motion-blur and shutter sampling.
    pub fn bracketing_time_samples(&self, time: impl Into<super::TimeCode>) -> Result<Option<(f64, f64)>> {
        let time = time.into();
        let times = self.time_sample_times()?;
        Ok(sdf::bracketing_time_samples(&times, time.value()))
    }

    /// `true` when the value may change over time, the fast check behind
    /// motion-blur and animation queries. Mirrors C++
    /// `UsdAttribute::ValueMightBeTimeVarying`: `true` when more than one sample
    /// is composed, and conservatively when a participating value-clip set has
    /// more than one active clip (spec 12.3.4) — those clips can each serve a
    /// different value even where the reported sample count collapses to one.
    pub fn might_be_time_varying(&self) -> Result<bool> {
        self.stage.value_might_be_time_varying(&self.path)
    }

    /// Every spec that authors an opinion for this attribute, strongest first,
    /// each with the cumulative layer offset that reaches it. Mirrors C++
    /// `UsdProperty::GetPropertyStack` at the default time.
    ///
    /// Meant for debugging and introspection: the makeup of a stack can itself
    /// vary with time, so a repeated value read should use
    /// [`Stage::attribute_query`](super::Stage::attribute_query) rather than a
    /// retained stack.
    pub fn property_stack(&self) -> Result<Vec<SpecSite>> {
        self.stage.property_stack(&self.path, None)
    }

    /// [`property_stack`](Self::property_stack) at a numeric time, which also
    /// lists the value-clip layer each participating clip set supplies the
    /// property from there.
    ///
    /// That clip layer is the one the value would come from: the active clip
    /// when it authors samples for the property, and the set's manifest
    /// otherwise — including where `interpolateMissingClipValues` fills the gap
    /// from surrounding clips, matching C++. Each participating set contributes
    /// one site, since a stack collects every contributor rather than stopping
    /// at the one that answers, except where the layer is a manifest the stage
    /// synthesized for a set that authors none.
    ///
    /// Only offered for a numeric time: clips contribute no `default`, so the
    /// default-time stack is [`property_stack`](Self::property_stack).
    pub fn property_stack_at(&self, time: TimeCode) -> Result<Vec<SpecSite>> {
        self.stage.property_stack(&self.path, Some(time.value()))
    }
}

/// The read phase of a value write ([`Attribute::set_at`],
/// [`Attribute::block`], [`AttributeBuilder::build`]), resolved before the
/// transaction: the composed declaration the values were validated against
/// (`None` where it writes no value other than a block, which every
/// declaration takes), the spec plan, each value and its time already mapped
/// for the edit target, and whether the target's own values are cleared
/// first. The transaction closure receives only this, which is what keeps a
/// composition query out of it.
#[derive(Debug)]
pub(super) struct AttributeAuthoringPlan {
    effective: Option<sdf::ValueTypeName>,
    ensure: authoring::EnsurePlan,
    values: Vec<(vt::Value, Option<f64>)>,
    clear: bool,
}

impl AttributeAuthoringPlan {
    /// Authors the plan at `path` on the edit target: `write` sets the value
    /// on the spec path it is handed. A spec the target lacks is stamped
    /// first in a transaction of its own (C++
    /// `UsdStage::_CreatePropertySpecForEditing`, which commits the new spec
    /// before the value is set), so an observer hears the attribute appear,
    /// then its value change. The two transactions are one undo step
    /// ([`Stage::grouped`]), and both author on the target as the call
    /// began ([`Stage::pin_target`]).
    fn author<F>(self, stage: &Stage, path: &sdf::Path, write: F) -> Result<(), StageAuthoringError>
    where
        F: FnOnce(Self, &mut sdf::LayerEdit<'_>, sdf::Path) -> Result<(), StageAuthoringError>,
    {
        if self.ensure == authoring::EnsurePlan::Existing {
            return stage
                .with_target_layer_at(path, |layer, spec_path| write(self, layer, spec_path))
                .map(|_| ());
        }
        let pin = stage.pin_target(path)?;
        stage.grouped(|group| {
            let stamped = self.stamp(stage, &pin, group)?;
            let written = stage.with_pinned_layer(&pin, group, |layer, spec_path| write(self, layer, spec_path));
            // A write that fails takes the stamp back with it.
            if written.is_err() {
                stage.unstamp(&pin, group, |layer| stamped.take_back(layer));
            }
            written.map(|_| ())
        })
    }

    /// Stamps the spec the plan declares on `pin`, ahead of the value write
    /// ([`author`](Self::author)), and returns what it created
    /// ([`Stamped`]). The write's own transaction applies the plan again and
    /// finds the spec in place. It checks the stage again first, and can be
    /// refused once the stamp has landed ([`Stage::unstamp`] then takes the
    /// stamp back).
    fn stamp(&self, stage: &Stage, pin: &Pin, group: u64) -> Result<Stamped, StageAuthoringError> {
        let mut stamped = None;
        stage.with_pinned_layer(pin, group, |layer, spec_path| {
            let missing = missing_prims(layer.data(), &spec_path);
            authoring::apply_plan(layer.data_mut(), &spec_path, sdf::SpecType::Attribute, &self.ensure)?;
            let data = layer.data();
            let prims = missing
                .into_iter()
                .map(|prim| {
                    let fields = own_fields(data, &prim);
                    (prim, fields)
                })
                .collect();
            stamped = Some(Stamped {
                property: spec_path,
                prims,
            });
            Ok(())
        })?;
        Ok(stamped.expect("a stamp that committed ran its closure"))
    }

    /// The write phase, inside the transaction: apply the spec plan, read the
    /// edit-target spec's own declaration fallibly (a missing `typeName` is
    /// rejected, never repaired), and unless the value is a block require it
    /// to agree with the composed declaration (§6.5.1 of the core spec).
    /// Returns the spec ready for the raw write.
    fn prepare<'a>(
        &self,
        data: &'a mut dyn sdf::AbstractData,
        path: &sdf::Path,
    ) -> Result<sdf::AttributeSpecMut<'a>, StageAuthoringError> {
        authoring::apply_plan(data, path, sdf::SpecType::Attribute, &self.ensure)?;
        let spec = sdf::AttributeSpecMut::get(data, path.clone())
            .ok_or_else(|| authoring::missing_spec(path, sdf::SpecType::Attribute))?;
        let local = spec.declared_type()?.ok_or(sdf::ValueTypeError::Empty)?;
        if let Some(effective) = &self.effective
            && !effective.agrees_with(&local)
        {
            return Err(StageAuthoringError::LocalTypeConflict(Box::new(TypeConflict {
                path: path.clone(),
                effective: effective.as_token(),
                local: local.as_token(),
            })));
        }
        Ok(spec)
    }

    /// The write itself, once [`prepare`](Self::prepare) has the spec: the
    /// target's own values cleared where the plan says so, then each default
    /// opinion, and each sample at the time the plan mapped in one write of
    /// the sample map.
    pub(super) fn write(self, data: &mut dyn sdf::AbstractData, path: &sdf::Path) -> Result<(), StageAuthoringError> {
        let mut spec = self.prepare(data, path)?;
        if self.clear {
            spec.clear_default();
            spec.erase(sdf::FieldKey::TimeSamples.as_str());
            spec.clear_spline();
        }
        let mut samples = Vec::new();
        for (value, time) in self.values {
            match time {
                None => spec.set_default_raw(value),
                Some(time) => samples.push((time, value)),
            }
        }
        if !samples.is_empty() {
            spec.insert_time_samples_raw(samples)?;
        }
        Ok(())
    }

    /// The block, once [`prepare`](Self::prepare) has the spec: the
    /// `timeSamples` field erased whole, without decoding the samples it
    /// discards, the spline erased, and `default` made a value block.
    pub(super) fn block(self, data: &mut dyn sdf::AbstractData, path: &sdf::Path) -> Result<(), StageAuthoringError> {
        let mut spec = self.prepare(data, path)?;
        spec.erase(sdf::FieldKey::TimeSamples.as_str());
        spec.clear_spline();
        spec.set_default_raw(vt::Value::ValueBlock);
        Ok(())
    }

    /// The spline, already checked and mapped for the edit target, set once
    /// [`prepare`](Self::prepare) has the spec.
    fn set_spline(
        self,
        data: &mut dyn sdf::AbstractData,
        path: &sdf::Path,
        spline: vt::Value,
    ) -> Result<(), StageAuthoringError> {
        let mut spec = self.prepare(data, path)?;
        spec.set(sdf::FieldKey::Spline.as_str(), spline);
        Ok(())
    }
}

/// Cached value query for one attribute. Mirrors C++ `UsdAttributeQuery`.
///
/// [`Attribute::get_at`] re-resolves the attribute's value source — the opinion
/// walk down the composition graph — on every call. When the same attribute is
/// sampled at many time codes (motion blur, baking, a playback scrub), an
/// `AttributeQuery` resolves that source once and replays it, so each
/// [`get_at`](AttributeQuery::get_at) reads the samples around its time from
/// the layer that source names and interpolates them, with no fresh
/// composition.
///
/// The cached source is stamped with the composed prim it was resolved from: a
/// timed [`get_at`](AttributeQuery::get_at) reuses it until an edit moves that
/// prim, at which point the next query rebuilds it — so the handle stays correct
/// across authoring without the caller re-creating it, and an edit elsewhere on
/// the stage leaves it standing.
///
/// The fast path covers attributes resolved from `default` opinions or
/// `timeSamples`. An attribute resolved through value clips (spec 12.3.4) is
/// time-dependent at the source level, so the query transparently falls back to
/// the full resolution path for it; results stay correct, without the speedup.
pub struct AttributeQuery {
    attr: Attribute,
    cached: RefCell<Option<CachedSource>>,
}

impl Clone for AttributeQuery {
    /// Clones the attribute handle but not the resolved-source memo: the clone
    /// resolves its source lazily on first use, like a fresh query.
    fn clone(&self) -> Self {
        Self::new(&self.attr)
    }
}

/// A resolved value source paired with the stamp it stays replayable under: the
/// composed prim it came from and that prim's composition revision, plus the
/// population epoch when the answer was reached through an instance-proxy
/// redirection. Stale as soon as either stops matching the stage.
struct CachedSource {
    prim: sdf::Path,
    revision: pcp::PrimRevision,
    redirect_epoch: Option<u64>,
    source: AttributeValueSource,
}

impl CachedSource {
    /// Whether the memo still describes what `stage` would resolve now: the prim
    /// it resolved from carries the same revision, and — for an answer reached
    /// by redirection — the epoch that redirection was memoized under still
    /// stands.
    ///
    /// Reads a settled stage, so the caller settles before borrowing the memo
    /// this is called on.
    fn is_current(&self, stage: &Stage) -> bool {
        let (revision, population) = stage.value_stamp(&self.prim);
        revision == Some(self.revision) && self.redirect_epoch.is_none_or(|epoch| epoch == population)
    }
}

/// What a stamp ([`AttributeAuthoringPlan::stamp`]) created on its layer:
/// the property spec, and the prim specs on its chain the layer lacked,
/// innermost first, each with the fields it held once stamped.
struct Stamped {
    property: sdf::Path,
    prims: Vec<(sdf::Path, Vec<String>)>,
}

impl Stamped {
    /// Removes what the stamp created from `layer`: the property spec, then
    /// each prim spec it created, innermost first, while one holds nothing
    /// a later edit gave it, no child and no field it lacked once stamped.
    /// Returns whether it took the stamp back whole.
    fn take_back(&self, layer: &mut sdf::LayerEdit<'_>) -> Result<bool, StageAuthoringError> {
        layer.remove_spec(&self.property)?;
        for (prim, fields) in &self.prims {
            let data = layer.data();
            let children = [sdf::ChildrenKey::PrimChildren, sdf::ChildrenKey::PropertyChildren];
            let parent = children.iter().any(|key| has_children(data, prim, key.as_str()));
            if parent || own_fields(data, prim) != *fields {
                return Ok(false);
            }
            layer.remove_spec(prim)?;
        }
        Ok(true)
    }
}

/// The prim specs on the chain of the property `path` that `data` lacks,
/// innermost first: the ones stamping the property creates
/// (`sdf::AttributeSpec::new` making sure of the whole chain).
fn missing_prims(data: &dyn sdf::AbstractData, path: &sdf::Path) -> Vec<sdf::Path> {
    let mut missing = Vec::new();
    let mut parent = path.parent();
    while let Some(prim) = parent.filter(|prim| !prim.is_abs_root() && !data.has_spec(prim)) {
        parent = prim.parent();
        missing.push(prim);
    }
    missing
}

/// The fields of the spec at `path` other than its child lists, sorted.
fn own_fields(data: &dyn sdf::AbstractData, path: &sdf::Path) -> Vec<String> {
    let children = [sdf::ChildrenKey::PrimChildren, sdf::ChildrenKey::PropertyChildren];
    let mut fields: Vec<String> = data
        .list_fields(path)
        .unwrap_or_default()
        .into_iter()
        .filter(|field| children.iter().all(|key| field != key.as_str()))
        .collect();
    fields.sort();
    fields
}

/// Whether the spec at `path` lists any child under the child-list field
/// `key`.
fn has_children(data: &dyn sdf::AbstractData, path: &sdf::Path, key: &str) -> bool {
    match data.try_field(path, key) {
        Ok(Some(value)) => !matches!(&*value, crate::vt::Value::TokenVec(names) if names.is_empty()),
        _ => false,
    }
}

#[cfg(test)]
impl AttributeQuery {
    /// Whether a memoized source is present and still valid — what a test asks
    /// to tell "the answer was replayed" from "the answer was recomposed", which
    /// the returned value alone cannot distinguish.
    pub(crate) fn memo_is_current(&self) -> bool {
        let stage = self.attr.stage();
        stage.process_pending();
        self.cached
            .borrow()
            .as_ref()
            .is_some_and(|cached| cached.is_current(stage))
    }
}

impl AttributeQuery {
    /// Builds a query for `attr`. The value source resolves lazily on the first
    /// timed [`get_at`](Self::get_at). Mirrors C++ `UsdAttributeQuery`'s
    /// attribute constructor.
    pub fn new(attr: &Attribute) -> Self {
        Self {
            attr: attr.clone(),
            cached: RefCell::new(None),
        }
    }

    /// The attribute this query is anchored to.
    pub fn attribute(&self) -> &Attribute {
        &self.attr
    }

    /// Composed default value decoded to `T`. The convenience spelling of
    /// `get_at(None)`; mirrors C++ `UsdAttributeQuery::Get()`.
    pub fn get<T>(&self) -> Result<Option<T>>
    where
        T: vt::FromValue,
        T::Error: Into<crate::Error>,
    {
        self.get_at(None)
    }

    /// Composed value at `time` decoded to `T`. Mirrors C++
    /// `UsdAttributeQuery::Get(value, time)`.
    ///
    /// `time` is `None` to read the default value, or `Some(tc)` (a
    /// [`TimeCode`], which a bare `TimeCode` coerces into) to resolve a time
    /// sample under the stage's [`InterpolationType`](super::InterpolationType).
    /// A timed read reuses the cached value source; the default read delegates
    /// to the attribute, since a `default` opinion is resolved from a separate
    /// field. Both are typed as [`Attribute::get_at`] is.
    ///
    /// A timed read of sampled values reads them from their layer, so from
    /// inside a [`LayerHandle::edit`](sdf::LayerHandle::edit) closure on one of
    /// the stage's layers it fails with [`sdf::LayerError::Busy`], as
    /// [`Attribute::get_at`] does.
    pub fn get_at<T>(&self, time: impl Into<Option<TimeCode>>) -> Result<Option<T>>
    where
        T: vt::FromValue,
        T::Error: Into<crate::Error>,
    {
        match time.into() {
            // The untimed read goes through the attribute, which resolves the
            // `default` field and the schema fallback behind it.
            None => self.attr.get_at::<T>(None),
            Some(time) => super::decode_accepted(self.attr.finish_composition(self.value_at(time.value())?)?),
        }
    }

    /// `true` when more than one time sample is authored — the cached-source
    /// counterpart of [`Attribute::might_be_time_varying`]. Mirrors C++
    /// `UsdAttributeQuery::ValueMightBeTimeVarying`.
    pub fn might_be_time_varying(&self) -> Result<bool> {
        self.attr.might_be_time_varying()
    }

    /// The authored sample times in ascending order, or empty when none are
    /// authored. Mirrors C++ `UsdAttributeQuery::GetTimeSamples`.
    // TODO(perf): this and the query's other time reads walk the attribute's
    // sources from the strongest on every call. C++ `UsdAttributeQuery` starts
    // that walk at the node its cached resolve info names. The cached
    // `pcp::AttributeValueSource` holds no times for two sources: a composing
    // `default`, which it collapses into a static value, and the per-time
    // sources (value clips, composing `timeSamples`). Answering from the
    // cache needs both to keep their times, or a memo of the times under the
    // same prim-revision stamp.
    pub fn time_sample_times(&self) -> Result<Vec<f64>> {
        self.attr.time_sample_times()
    }

    /// The authored sample times within `interval`, in ascending order. Mirrors
    /// C++ `UsdAttributeQuery::GetTimeSamplesInInterval`.
    ///
    /// Each end of the interval is closed or open as the [`gf::Interval`]
    /// says; [`Attribute::time_samples_in`] has examples.
    pub fn time_samples_in(&self, interval: impl Into<gf::Interval>) -> Result<Vec<f64>> {
        self.attr.time_samples_in(interval)
    }

    /// The authored sample times of every query in `queries`, as one ascending
    /// list without repeats. Mirrors C++
    /// `UsdAttributeQuery::GetUnionedTimeSamples`.
    pub fn unioned_time_samples<'a>(queries: impl IntoIterator<Item = &'a AttributeQuery>) -> Result<Vec<f64>> {
        Attribute::unioned_time_samples(queries.into_iter().map(AttributeQuery::attribute))
    }

    /// The authored sample times of every query in `queries` within
    /// `interval`, as one ascending list without repeats. Mirrors C++
    /// `UsdAttributeQuery::GetUnionedTimeSamplesInInterval`.
    pub fn unioned_time_samples_in<'a>(
        queries: impl IntoIterator<Item = &'a AttributeQuery>,
        interval: impl Into<gf::Interval>,
    ) -> Result<Vec<f64>> {
        Attribute::unioned_time_samples_in(queries.into_iter().map(AttributeQuery::attribute), interval)
    }

    /// The number of authored time samples, zero when none. Mirrors C++
    /// `UsdAttributeQuery::GetNumTimeSamples`.
    pub fn num_time_samples(&self) -> Result<usize> {
        self.attr.num_time_samples()
    }

    /// The pair of authored sample times bracketing `time`, or `None` when no
    /// samples are authored. Mirrors C++
    /// `UsdAttributeQuery::GetBracketingTimeSamples`; the pair collapses as
    /// [`Attribute::bracketing_time_samples`] describes.
    pub fn bracketing_time_samples(&self, time: impl Into<TimeCode>) -> Result<Option<(f64, f64)>> {
        self.attr.bracketing_time_samples(time)
    }

    /// Resolves the value at stage `time` through the cached source, rebuilding
    /// it when the stamp it was resolved under no longer holds.
    fn value_at(&self, time: f64) -> Result<pcp::TimedValue> {
        let stage = self.attr.stage();
        // A second pass evaluates the source the first one memoized, once the
        // stage has settled whatever resolving it queued.
        for _ in 0..2 {
            // Settle before the memo is borrowed, not while: draining commits
            // queued edits and fires the stage sinks, and a sink that reads this
            // very query would find the memo already borrowed.
            stage.settle()?;

            // Reuse a cached source whose stamp still stands. A sampled source
            // names the layer its samples are read from, and the stamp is what
            // vouches for that layer.
            if let Some(cached) = self.cached.borrow().as_ref()
                && cached.is_current(stage)
            {
                return self.evaluate(&cached.source, time);
            }

            // Miss: resolve the source once. An empty source is as final as any
            // other — a query on a `/__Prototype_N` path completes stage
            // population before it is answered
            // (`Stage::resolve_prototype_path`), so nothing composes into that
            // namespace afterwards without an edit.
            let resolved = stage.resolve_value_source(self.attr.path())?;
            // The stamp travels with the source out of the resolving borrow, so
            // an edit a sink authored while the pending queue drained cannot
            // slip between the answer and the token guarding it. Without a
            // stamp — no index is cached at the answering prim, so nothing can
            // say when the answer expires — the source is used once and not
            // memoized; a sampled one whose layer has gone by then reads no
            // value.
            let Some(revision) = resolved.revision else {
                return self.evaluate(&resolved.source, time);
            };
            self.cached.replace(Some(CachedSource {
                prim: resolved.prim,
                revision,
                redirect_epoch: resolved.redirect_epoch,
                source: resolved.source,
            }));
        }
        // The stamp moved under both passes, so the value is resolved for this
        // one time and the memo is left for the next read to judge.
        self.evaluate(&AttributeValueSource::PerTime, time)
    }

    /// Evaluates an already-resolved value source at stage `time`.
    fn evaluate(&self, source: &AttributeValueSource, time: f64) -> Result<pcp::TimedValue> {
        let stage = self.attr.stage();
        match source {
            AttributeValueSource::Static(value) => Ok(match value {
                Some(value) => pcp::TimedValue::Value(value.clone()),
                None => pcp::TimedValue::Fallback,
            }),
            AttributeValueSource::TimeSamples {
                layer,
                path,
                offset,
                site,
            } => {
                let interp = stage.interpolation();
                // The layers are read as the stamp check left them: the view
                // loads nothing, so no opinion can change between that check
                // and this read.
                let view = stage.layer_view()?;
                let sampled = AttributeValueSource::sample_at(&view, *layer, path, *offset, time, &interp)?;
                drop(view);
                // The map answers even where its sample is blocked, so a missing
                // value is withheld, not unauthored.
                let Some(value) = sampled else {
                    return Ok(pcp::TimedValue::NoValue);
                };
                // Only the interpolated result is anchored and evaluated, not
                // the map it came from: resolving every sample here would
                // report a malformed expression authored at a time this read
                // never selected. A non-asset value is returned as read.
                if !value.is_asset_valued() {
                    return Ok(pcp::TimedValue::Value(value));
                }
                // `with_cache` takes an `FnMut`, so the closure cannot consume
                // `value`.
                let resolved = stage.with_cache(|g, c| {
                    Ok(c.resolve_asset_values(g, value.clone(), Some(site), pcp::AssetMode::Resolve))
                })?;
                Ok(pcp::TimedValue::Value(resolved))
            }
            // A spline answers at every time, so one with no value at this
            // time withholds it.
            AttributeValueSource::Spline { spline, offset } => Ok(match pcp::spline_value_at(spline, *offset, time) {
                Some(value) => pcp::TimedValue::Value(value),
                None => pcp::TimedValue::NoValue,
            }),
            AttributeValueSource::PerTime => stage.resolve_at(self.attr.path(), Some(time), pcp::ValueRead::default()),
        }
    }
}

/// The public source for a tier the shared walk resolves from, and `None`
/// where it found none.
///
/// The schema fallback is not one of them: it is the tier `usd` adds under the
/// layers, and only [`Attribute::build_resolve_info`] knows when it answered.
fn source_of(kind: pcp::ResolveSourceKind) -> ResolveInfoSource {
    match kind {
        pcp::ResolveSourceKind::Default => ResolveInfoSource::Default,
        pcp::ResolveSourceKind::TimeSamples => ResolveInfoSource::TimeSamples,
        pcp::ResolveSourceKind::Spline => ResolveInfoSource::Spline,
        pcp::ResolveSourceKind::ValueClips => ResolveInfoSource::ValueClips,
        pcp::ResolveSourceKind::None => ResolveInfoSource::None,
    }
}

#[cfg(test)]
mod tests {
    use crate::Result;
    use crate::sdf::path::tests::strings;
    use crate::usd::SchemaRegistry;
    use crate::usd::stage::tests::{authored, reference_scene, scene, stage};
    use crate::usd::{self, Object, Property};

    /// A downstream value type with its own conversion error, standing in for
    /// an application extending the generic accessors.
    #[derive(Debug, PartialEq)]
    struct Meters(f64);

    #[derive(Debug, thiserror::Error)]
    #[error("not a length")]
    struct NotALength;

    impl TryFrom<vt::Value> for Meters {
        type Error = NotALength;

        fn try_from(value: vt::Value) -> std::result::Result<Self, Self::Error> {
            match value {
                vt::Value::Double(v) if v >= 0.0 => Ok(Meters(v)),
                _ => Err(NotALength),
            }
        }
    }

    impl vt::FromValue for Meters {
        fn accepts_kind(kind: vt::ValueKind) -> bool {
            kind == vt::ValueKind::Double
        }
    }

    impl From<NotALength> for crate::Error {
        fn from(error: NotALength) -> Self {
            crate::Error::convert(error)
        }
    }

    #[test]
    fn custom_value_type_reads() -> Result<()> {
        let stage = Stage::builder().in_memory("anon.usda")?;
        stage.define_prim("/P")?;
        stage.create_attribute("/P.depth", "double")?.set(2.5_f64)?;

        assert_eq!(stage.attribute("/P.depth")?.get::<Meters>()?, Some(Meters(2.5)));

        // A kind the type does not accept is no value, as a typed C++ read
        // fails there, without asking the converter.
        stage.create_attribute("/P.name", "string")?.set("x".to_string())?;
        assert_eq!(stage.attribute("/P.name")?.get::<Meters>()?, None);

        // An accepted kind the converter rejects is its error.
        stage.create_attribute("/P.depth", "double")?.set(-1.0_f64)?;
        let error = stage.attribute("/P.depth")?.get::<Meters>().expect_err("negative");
        assert!(matches!(error, crate::Error::Convert(_)), "got: {error}");
        Ok(())
    }
    use std::borrow::Cow;
    use std::cell::{Cell, RefCell};
    use std::fs;
    use std::path::Path as FsPath;
    use std::rc::Rc;

    use crate::usd::authoring;
    use crate::usd::{
        Attribute, AttributeQuery, CommittedChange, EditTarget, EditTargetArc, ExpansionRule, ListPosition,
        ResolveInfoSource, Stage, StageAuthoringError, TimeCode, TypeConflict,
    };
    use crate::{gf, sdf, tf, vt};

    /// An attribute's name is its property name, namespaces included, and
    /// two handles to one attribute are equal.
    #[test]
    fn attribute_name() -> Result<()> {
        let stage = stage()?;
        let attr = stage.create_attribute("/A.inputs:diffuseColor", "color3f")?;
        assert_eq!(attr.name(), "inputs:diffuseColor");
        assert_eq!(attr, stage.attribute("/A.inputs:diffuseColor")?);
        Ok(())
    }

    /// Several attributes' sample times read as one list, each time once, in
    /// order, with an attribute holding no samples adding nothing.
    #[test]
    fn unioned_time_samples() -> Result<()> {
        let stage = stage()?;
        let a = stage.create_attribute("/P.a", "double")?;
        a.set_at(1.0_f64, TimeCode::new(0.0))?;
        a.set_at(2.0_f64, TimeCode::new(10.0))?;
        let b = stage.create_attribute("/P.b", "double")?;
        b.set_at(3.0_f64, TimeCode::new(5.0))?;
        b.set_at(4.0_f64, TimeCode::new(10.0))?;
        let unsampled = stage.create_attribute("/P.c", "double")?;
        unsampled.set(5.0_f64)?;

        let attributes = [b, unsampled, a];
        assert_eq!(Attribute::unioned_time_samples(&attributes)?, vec![0.0, 5.0, 10.0]);
        assert_eq!(
            Attribute::unioned_time_samples_in(&attributes, 4.0..=10.0)?,
            vec![5.0, 10.0]
        );
        // An open end leaves out a sample sitting exactly on it, and an empty
        // interval holds no sample at all.
        assert_eq!(
            Attribute::unioned_time_samples_in(&attributes, 0.0..10.0)?,
            vec![0.0, 5.0]
        );
        assert!(Attribute::unioned_time_samples_in(&attributes, 5.0..5.0)?.is_empty());
        assert!(Attribute::unioned_time_samples_in(&attributes, 10.0..=0.0)?.is_empty());
        assert!(Attribute::unioned_time_samples(&[])?.is_empty());

        // The queries over the same attributes read the same union.
        let queries: Vec<_> = attributes.iter().map(Attribute::query).collect();
        assert_eq!(
            AttributeQuery::unioned_time_samples_in(&queries, 0.0..10.0)?,
            vec![0.0, 5.0]
        );
        assert_eq!(AttributeQuery::unioned_time_samples(&queries)?, vec![0.0, 5.0, 10.0]);
        Ok(())
    }

    /// A stage whose prims resolve against the shared test schema family, on
    /// which `DistantLight.inputs:intensity` falls back to 50000.
    fn schema_stage() -> Result<Stage> {
        Stage::builder()
            .schema_registry(SchemaRegistry::test_registry())
            .in_memory("anon.usda")
    }

    #[test]
    fn defined_by_schema_or_spec() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // A schema declaration defines an attribute no layer authors.
        assert!(stage.attribute("/Sun.inputs:intensity")?.is_defined()?);
        // A name no schema declares and no layer authors is nothing.
        assert!(!stage.attribute("/Sun.inputs:nope")?.is_defined()?);
        // A declared relationship is not an attribute.
        assert!(!stage.attribute("/Sun.collection:lightLink:includes")?.is_defined()?);

        stage.prim("/Sun")?.create_attribute("authored", "double")?;
        assert!(stage.attribute("/Sun.authored")?.is_defined()?);
        stage.prim("/Sun")?.create_relationship("authoredRel")?;
        assert!(!stage.attribute("/Sun.authoredRel")?.is_defined()?);
        Ok(())
    }

    #[test]
    fn unauthored_reads_fallback() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Nothing authored the attribute at all — not even a spec — so the
        // value comes entirely from the schema.
        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.get::<f32>()?, Some(50000.0));
        assert_eq!(intensity.resolve_info()?.source(), ResolveInfoSource::Fallback);
        Ok(())
    }

    /// A `Fallback` source and a usable fallback value are the same question:
    /// the source is read from the filtered fallback, so a schema property whose
    /// `default` is a value block reports `None`, not `Fallback`.
    #[test]
    fn fallback_source_tracks_value() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        for name in ["inputs:intensity", "mine"] {
            let attr = match name {
                "mine" => stage.create_attribute("/Sun.mine", "double")?,
                _ => stage.attribute(format!("/Sun.{name}"))?,
            };
            let is_fallback = attr.resolve_info()?.source() == ResolveInfoSource::Fallback;
            assert_eq!(is_fallback, attr.fallback_value()?.is_some(), "{name}");
        }
        Ok(())
    }

    /// A schema fallback comes from no composition node and no spec, even when
    /// a block at one is what sent resolution there.
    #[test]
    fn fallback_names_no_node() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage.create_attribute("/Sun.inputs:intensity", "float")?.block()?;

        let info = stage.attribute("/Sun.inputs:intensity")?.resolve_info()?;
        assert_eq!(info.source(), ResolveInfoSource::Fallback);
        assert!(info.value_is_blocked());
        assert!(info.node().is_none());
        assert!(info.spec_site().is_none());
        Ok(())
    }

    #[test]
    fn authored_beats_fallback() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage.create_attribute("/Sun.inputs:intensity", "float")?.set(3.0_f32)?;

        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.get::<f32>()?, Some(3.0));
        assert_eq!(intensity.resolve_info()?.source(), ResolveInfoSource::Default);
        Ok(())
    }

    #[test]
    fn fallback_matches_across_time() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // The untimed and timed reads funnel through the same fallback step, so
        // they agree by construction — through the query handle too.
        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.get::<f32>()?, Some(50000.0));
        assert_eq!(intensity.get_at::<f32>(TimeCode::new(0.0))?, Some(50000.0));

        let query = AttributeQuery::new(&intensity);
        assert_eq!(query.get::<f32>()?, Some(50000.0));
        assert_eq!(query.get_at::<f32>(TimeCode::new(0.0))?, Some(50000.0));
        Ok(())
    }

    #[test]
    fn blocked_falls_back_to_schema() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage
            .create_attribute("/Sun.inputs:intensity", "float")?
            .set(vt::Value::ValueBlock)?;

        // Blocking removes the authored opinion; resolution then reaches the
        // schema, per spec 12.3.6.
        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.get::<f32>()?, Some(50000.0));
        assert_eq!(intensity.resolve_info()?.source(), ResolveInfoSource::Fallback);
        Ok(())
    }

    /// A blocked sample withholds the value at its time, and the schema
    /// fallback does not answer it: C++ `UsdAttribute::Get` fails there. The
    /// samples do not answer the default time, which reads the fallback. A
    /// blocked `default` falls back (`blocked_falls_back_to_schema`).
    #[test]
    fn blocked_sample_no_fallback() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let attr = stage.create_attribute("/Sun.inputs:intensity", "float")?;
        attr.set_at(2.0_f32, TimeCode::new(1.0))?;
        attr.set_at(vt::Value::ValueBlock, TimeCode::new(2.0))?;
        attr.set_at(4.0_f32, TimeCode::new(3.0))?;

        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        let query = AttributeQuery::new(&intensity);
        for (time, expected) in [(1.0, Some(2.0)), (2.0, None), (3.0, Some(4.0))] {
            let time = TimeCode::new(time);
            assert_eq!(intensity.get_at::<f32>(time)?, expected, "{time:?}");
            assert_eq!(query.get_at::<f32>(time)?, expected, "query at {time:?}");
        }
        assert_eq!(intensity.get::<f32>()?, Some(50000.0));
        Ok(())
    }

    #[test]
    fn applied_schema_supplies_fallback() -> Result<()> {
        let stage = schema_stage()?;
        stage
            .define_prim("/Group")?
            .add_applied_schema("CollectionAPI:render")?;

        // A typeless prim still gets what its applied schemas declare, with the
        // multiple-apply template instantiated under the applied instance name.
        let rule = stage.attribute("/Group.collection:render:expansionRule")?;
        assert_eq!(rule.get::<tf::Token>()?, Some(tf::Token::new("expandPrims")));
        assert_eq!(
            stage
                .attribute("/Group.collection:other:expansionRule")?
                .get::<tf::Token>()?,
            None
        );
        Ok(())
    }

    /// The core `usd` family is compiled into the crate, so a stage that
    /// registers nothing of its own still resolves what `CollectionAPI`
    /// declares.
    #[test]
    fn core_family_supplies_fallback() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/Group")?.apply_api("CollectionAPI:render")?;

        let rule = stage.attribute("/Group.collection:render:expansionRule")?;
        assert_eq!(rule.get::<tf::Token>()?, Some(tf::Token::new("expandPrims")));
        Ok(())
    }

    /// A schema's `colorSpace` on a declared attribute is the attribute's
    /// color space until a layer authors one, and clearing the authored one
    /// falls back to it again.
    #[test]
    fn color_space_falls_back() -> Result<()> {
        const MANIFEST: &str = r#"#usda 1.0

def "Typed"
{
    uniform token schemaKind = "abstractBase"
}

def "Swatch"
{
    uniform token schemaKind = "concreteTyped"
    uniform token[] bases = ["Typed"]
}
"#;
        const SCHEMATICS: &str = r#"#usda 1.0

class "Typed"
{
}

class Swatch "Swatch"
{
    color3f tint = (1, 1, 1) (
        colorSpace = "srgb_rec709_scene"
    )
    color3f plain = (1, 1, 1)
}
"#;
        let stage = Stage::builder()
            .schema_registry(SchemaRegistry::test_family(MANIFEST, SCHEMATICS))
            .in_memory("anon.usda")?;
        stage.define_prim("/S")?.set_type_name("Swatch")?;

        let tint = stage.attribute("/S.tint")?;
        assert!(tint.has_color_space()?);
        assert!(!tint.has_authored_metadata(sdf::FieldKey::ColorSpace.as_str())?);
        assert_eq!(tint.color_space()?, Some(tf::Token::new("srgb_rec709_scene")));
        let plain = stage.attribute("/S.plain")?;
        assert!(!plain.has_color_space()?);
        assert_eq!(plain.color_space()?, None);

        tint.set_color_space("lin_ap1_scene")?;
        assert_eq!(tint.color_space()?, Some(tf::Token::new("lin_ap1_scene")));
        tint.clear_color_space()?;
        assert_eq!(tint.color_space()?, Some(tf::Token::new("srgb_rec709_scene")));
        Ok(())
    }

    /// A stage whose one schema declares a path-expression attribute with a
    /// fallback — the weakest opinion a composing value can draw on, which the
    /// core families declare for no property.
    fn expression_stage() -> Result<Stage> {
        const MANIFEST: &str = r#"#usda 1.0

def "Typed"
{
    uniform token schemaKind = "abstractBase"
}

def "Marker"
{
    uniform token schemaKind = "concreteTyped"
    uniform token[] bases = ["Typed"]
}
"#;
        const SCHEMATICS: &str = r#"#usda 1.0

class "Typed"
{
}

class Marker "Marker"
{
    uniform pathExpression mask = "/Fallback//"
    uniform pathExpression open = "/Fallback// %_"
}
"#;
        Stage::builder()
            .schema_registry(SchemaRegistry::test_family(MANIFEST, SCHEMATICS))
            .in_memory("anon.usda")
    }

    /// A `%_` that outlives the layer opinions draws on the schema fallback,
    /// which then ends the chain of sources that composed the value.
    #[test]
    fn fallback_closes_expression() -> Result<()> {
        let stage = expression_stage()?;
        stage.define_prim("/M")?.set_type_name("Marker")?;
        let mask = stage.attribute("/M.mask")?;
        mask.set(sdf::PathExpression::parse("/a// %_"))?;

        assert_eq!(
            mask.get::<sdf::PathExpression>()?,
            Some(sdf::PathExpression::parse("/a// /Fallback//"))
        );
        let info = mask.resolve_info_at(None)?;
        assert_eq!(info.source(), ResolveInfoSource::Default);
        let links = info.weaker_sources();
        assert_eq!(links.len(), 1);
        assert_eq!(links[0].source(), ResolveInfoSource::Fallback);
        // Authored in no layer, so the link names neither node nor spec.
        assert!(links[0].node().is_none());
        assert!(links[0].spec_site().is_none());
        Ok(())
    }

    /// A fallback is a composed value like any other, so a weaker reference it
    /// holds resolves to the empty expression rather than reaching a reader.
    #[test]
    fn fallback_closes_itself() -> Result<()> {
        let stage = expression_stage()?;
        stage.define_prim("/M")?.set_type_name("Marker")?;

        // Nothing is authored, so the fallback is the whole answer — and there
        // is no weaker opinion left for its `%_` to draw on.
        let open = stage.attribute("/M.open")?;
        assert_eq!(
            open.get::<sdf::PathExpression>()?,
            Some(sdf::PathExpression::parse("/Fallback//"))
        );
        assert_eq!(open.resolve_info()?.source(), ResolveInfoSource::Fallback);
        Ok(())
    }

    /// An expression the layers finished themselves never reaches the schema:
    /// the fallback is an opinion weaker than every layer, not an override.
    #[test]
    fn closed_expression_keeps_layers() -> Result<()> {
        let stage = expression_stage()?;
        stage.define_prim("/M")?.set_type_name("Marker")?;
        let mask = stage.attribute("/M.mask")?;
        mask.set(sdf::PathExpression::parse("/a//"))?;

        assert_eq!(
            mask.get::<sdf::PathExpression>()?,
            Some(sdf::PathExpression::parse("/a//"))
        );
        assert!(mask.resolve_info_at(None)?.weaker_sources().is_empty());
        Ok(())
    }

    #[test]
    fn schema_property_reports_its_type() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Nothing is authored, so the type and variability come from the
        // schema's declaration alongside the fallback value.
        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.type_name()?, Some(sdf::ValueTypeName::from("float")));
        assert_eq!(intensity.variability()?, Some(sdf::Variability::Varying));

        let rule = stage.attribute("/Sun.collection:lightLink:expansionRule")?;
        assert_eq!(rule.type_name()?, Some(sdf::ValueTypeName::from("token")));
        assert_eq!(rule.variability()?, Some(sdf::Variability::Uniform));
        Ok(())
    }

    #[test]
    fn schema_property_metadata_reads_back() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Declaration metadata is readable for a property with no authored
        // spec, as the type its field holds.
        let rule = stage.attribute("/Sun.collection:lightLink:expansionRule")?;
        let allowed = rule.metadata::<vt::Value>("allowedTokens")?;
        assert_eq!(
            allowed,
            Some(vt::Value::TokenVec(
                vec![
                    "explicitOnly".into(),
                    "expandPrims".into(),
                    "expandPrimsAndProperties".into(),
                ]
                .into()
            ))
        );
        Ok(())
    }

    #[test]
    fn declared_varying_beats_authored_uniform() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // The schematics declare `inputs:angle` varying by omitting the field
        // entirely, so the declaration still has to win.
        let angle = stage.attribute("/Sun.inputs:angle")?;
        assert_eq!(angle.variability()?, Some(sdf::Variability::Varying));

        angle.set_variability(sdf::Variability::Uniform)?;
        assert_eq!(
            stage.attribute("/Sun.inputs:angle")?.variability()?,
            Some(sdf::Variability::Varying)
        );
        Ok(())
    }

    #[test]
    fn schema_property_is_writable() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Nothing authors `inputs:angle`, so there is no spec to edit — the
        // declaration supplies the type and variability to create one with.
        let angle = stage.attribute("/Sun.inputs:angle")?;
        assert_eq!(angle.get::<f32>()?, Some(0.53));
        angle.set(1.5_f32)?;

        let angle = stage.attribute("/Sun.inputs:angle")?;
        assert_eq!(angle.get::<f32>()?, Some(1.5));
        assert_eq!(angle.type_name()?, Some(sdf::ValueTypeName::from("float")));
        // A schema property is not custom, however it was created.
        assert!(!angle.is_custom()?);
        Ok(())
    }

    #[test]
    fn round_trip_over_enumerated_attributes() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Every handle `attributes()` hands back can be written, not just the
        // authored ones.
        for attr in stage.prim("/Sun")?.attributes()? {
            if let Some(vt::Value::Float(value)) = attr.get::<vt::Value>()? {
                attr.set(value * 2.0)?;
            }
        }
        assert_eq!(stage.attribute("/Sun.inputs:angle")?.get::<f32>()?, Some(1.06));
        assert_eq!(stage.attribute("/Sun.inputs:intensity")?.get::<f32>()?, Some(100000.0));
        Ok(())
    }

    #[test]
    fn every_setter_stamps_the_schema_spec() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Each of these reaches the edit target through a different path; none
        // may fail just because only the schema declares the attribute.
        stage
            .attribute("/Sun.inputs:angle")?
            .set_metadata("displayGroup", vt::Value::String("Basic".into()))?;
        assert_eq!(
            stage
                .attribute("/Sun.inputs:angle")?
                .metadata::<String>("displayGroup")?,
            Some("Basic".to_owned())
        );

        stage.attribute("/Sun.inputs:intensity")?.clear_connections()?;
        stage
            .attribute("/Sun.collection:lightLink:expansionRule")?
            .set_color_space("srgb")?;
        Ok(())
    }

    #[test]
    fn schema_property_is_not_custom() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage
            .create_attribute("/Sun.inputs:intensity", "float")?
            .set_custom(true)?;

        // A schema declares the property, so an authored `custom` is ignored.
        assert!(!stage.attribute("/Sun.inputs:intensity")?.is_custom()?);
        // A property no schema declares still reports what layers author.
        assert!(stage.create_attribute("/Sun.mine", "double")?.is_custom()?);
        Ok(())
    }

    #[test]
    fn time_samples_count_as_authored() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let attr = stage.create_attribute("/Sun.inputs:intensity", "float")?;
        attr.set_at(100.0_f32, TimeCode::new(0.0))?;
        attr.set_at(200.0_f32, TimeCode::new(10.0))?;

        // The only authored opinion is time samples, and it is what `get_at`
        // resolves, so the source is that rather than the schema fallback.
        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.resolve_info()?.source(), ResolveInfoSource::TimeSamples);
        assert!(intensity.resolve_info()?.has_authored_value());
        assert_eq!(intensity.get_at::<f32>(TimeCode::new(5.0))?, Some(150.0));
        Ok(())
    }

    #[test]
    fn declared_type_beats_authored() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage.create_attribute("/Sun.inputs:angle", "double")?;

        // The value type is part of the declaration, so a layer cannot
        // redeclare a schema attribute as a different type.
        assert_eq!(
            stage.attribute("/Sun.inputs:angle")?.type_name()?,
            Some(sdf::ValueTypeName::FLOAT)
        );
        // A property no schema declares still reports what layers author.
        assert_eq!(
            stage.create_attribute("/Sun.mine", "double")?.type_name()?,
            Some(sdf::ValueTypeName::DOUBLE)
        );
        Ok(())
    }

    #[test]
    fn generic_metadata_matches_its_accessor() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage.create_attribute("/Sun.collection:lightLink:expansionRule", "double")?;

        // Reading these generically on a declared attribute gives what the
        // accessor that owns the rule gives, not the raw composed opinion.
        let rule = stage.attribute("/Sun.collection:lightLink:expansionRule")?;
        assert_eq!(
            rule.metadata::<sdf::Variability>(sdf::FieldKey::Variability.as_str())?,
            rule.variability()?
        );
        assert_eq!(
            rule.metadata::<tf::Token>(sdf::FieldKey::TypeName.as_str())?,
            rule.type_name()?.map(|type_name| type_name.as_token())
        );
        assert_eq!(
            rule.metadata::<bool>(sdf::FieldKey::Custom.as_str())?,
            Some(rule.is_custom()?)
        );
        assert_eq!(rule.variability()?, Some(sdf::Variability::Uniform));
        Ok(())
    }

    #[test]
    fn schema_metadata_type_mismatch_is_not_an_error() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // Asking for a type the declaration does not hold reads as
        // undeclared.
        let rule = stage.attribute("/Sun.collection:lightLink:expansionRule")?;
        assert_eq!(rule.metadata::<f64>("allowedTokens")?, None);
        let tokens = rule.metadata::<Vec<tf::Token>>("allowedTokens")?.expect("declared");
        assert_eq!(tokens.len(), 3);
        Ok(())
    }

    #[test]
    fn authored_variability_cannot_override_schema() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage
            .create_attribute("/Sun.collection:lightLink:expansionRule", "token")?
            .set_variability(sdf::Variability::Varying)?;

        // The schema declares it uniform, and that is part of the declaration.
        assert_eq!(
            stage
                .attribute("/Sun.collection:lightLink:expansionRule")?
                .variability()?,
            Some(sdf::Variability::Uniform)
        );
        Ok(())
    }

    #[test]
    fn unknown_schema_has_no_fallback() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        let unknown = stage.attribute("/Sun.notASchemaProperty")?;
        assert_eq!(unknown.get::<vt::Value>()?, None);
        assert_eq!(unknown.resolve_info()?.source(), ResolveInfoSource::None);
        Ok(())
    }

    #[test]
    fn masked_prim_has_no_fallback() -> Result<()> {
        let stage = Stage::builder()
            .schema_registry(SchemaRegistry::test_registry())
            .mask(crate::usd::StagePopulationMask::new(["/Keep"])?)
            .in_memory("anon.usda")?;
        stage.define_prim("/Keep")?.set_type_name("DistantLight")?;
        // Outside the mask nothing composes to take a setter, so the type is
        // authored with the definition.
        stage.define_typed_prim("/Drop", "DistantLight")?;

        assert_eq!(stage.attribute("/Keep.inputs:intensity")?.get::<f32>()?, Some(50000.0));
        // An excluded prim resolves no type, so it resolves no fallback either.
        assert_eq!(stage.attribute("/Drop.inputs:intensity")?.get::<f32>()?, None);
        Ok(())
    }

    #[test]
    fn unregistered_type_has_no_fallback() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        // The default process registry carries the core `usd` family alone,
        // which declares no `DistantLight`.
        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(intensity.get::<vt::Value>()?, None);
        assert_eq!(intensity.resolve_info()?.source(), ResolveInfoSource::None);
        Ok(())
    }

    #[test]
    fn attribute_builder_value() -> Result<()> {
        let stage = stage()?;
        let radius = stage
            .define_typed_prim("/Sphere", "Sphere")?
            .attribute_builder("radius", "double")
            .variability(sdf::Variability::Uniform)
            .set(vt::Value::Double(1.5))
            .build()?;
        assert_eq!(radius.get()?, Some(vt::Value::Double(1.5)));
        assert_eq!(
            stage.field::<vt::Value>(radius.path(), sdf::FieldKey::Custom)?,
            Some(vt::Value::Bool(true)),
        );
        assert_eq!(radius.path().as_str(), "/Sphere.radius");
        assert_eq!(radius.prim().path().as_str(), "/Sphere");
        Ok(())
    }

    /// `Attribute::variability`/`is_custom` read the composed core fields
    /// (C++ `UsdAttribute::GetVariability` / `UsdProperty::IsCustom`).
    #[test]
    fn attribute_variability_custom() -> Result<()> {
        let stage = stage()?;
        let prim = stage.define_typed_prim("/A", "Xform")?;
        let uniform = prim
            .attribute_builder("u", "double")
            .variability(sdf::Variability::Uniform)
            .build()?;
        assert_eq!(uniform.variability()?, Some(sdf::Variability::Uniform));
        assert!(uniform.is_custom()?);

        // A schema-style attribute authored with `custom = false` resolves false.
        let schema_attr = prim.attribute_builder("v", "double").custom(false).build()?;
        assert!(!schema_attr.is_custom()?);
        Ok(())
    }

    #[test]
    fn attribute_time_samples() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;
        // Linear interpolation default → halfway = 2.0.
        let time = TimeCode::new(5.0);
        assert_eq!(attr.get_at(time)?, Some(vt::Value::Double(2.0)));
        assert_eq!(attr.get_at(Some(time))?, Some(vt::Value::Double(2.0)));
        assert_eq!(attr.get_at::<vt::Value>(None)?, None);
        let samples = attr.time_samples()?.expect("samples");
        assert_eq!(samples.len(), 2);
        Ok(())
    }

    /// The time-sample introspection accessors over `timeSamples = {0, 10}`.
    #[test]
    fn time_sample_queries() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;

        assert_eq!(attr.num_time_samples()?, 2);
        assert_eq!(attr.time_sample_times()?, vec![0.0, 10.0]);
        assert_eq!(attr.time_samples_in(1.0..=10.0)?, vec![10.0]);
        assert!(attr.might_be_time_varying()?);

        // Before / after the ends clamp to a single repeated endpoint; a time
        // between the two samples brackets them; an exact hit collapses.
        assert_eq!(attr.bracketing_time_samples(-5.0)?, Some((0.0, 0.0)));
        assert_eq!(attr.bracketing_time_samples(5.0)?, Some((0.0, 10.0)));
        assert_eq!(attr.bracketing_time_samples(10.0)?, Some((10.0, 10.0)));
        assert_eq!(attr.bracketing_time_samples(100.0)?, Some((10.0, 10.0)));

        // An attribute with no time samples reports empty / none.
        let plain = stage.define_prim("/B")?.create_attribute("y", "double")?;
        assert_eq!(plain.num_time_samples()?, 0);
        assert!(plain.time_sample_times()?.is_empty());
        assert!(!plain.might_be_time_varying()?);
        assert_eq!(plain.bracketing_time_samples(0.0)?, None);
        Ok(())
    }

    /// The times-only / count-only accessors match the keys and length of the
    /// full `time_samples()` map (identity offset).
    #[test]
    fn time_sample_times_parity() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(2.0), TimeCode::new(5.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;

        let map = attr.time_samples()?.expect("samples");
        let keys: Vec<f64> = map.iter().map(|(t, _)| *t).collect();
        assert_eq!(attr.time_sample_times()?, keys);
        assert_eq!(attr.num_time_samples()?, map.len());
        Ok(())
    }

    /// A `ValueBlock` authored on the `timeSamples` field resolves to no
    /// samples on the times-only path, matching `time_samples()`.
    #[test]
    fn time_sample_times_blocked() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;
        root_edit(&stage, |e| {
            e.attribute_mut(attr.path())?
                .expect("the attribute spec is on the root layer")
                .set(sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock);
            Ok(())
        })?;
        assert!(attr.time_samples()?.is_none());
        assert!(attr.time_sample_times()?.is_empty());
        assert_eq!(attr.num_time_samples()?, 0);
        assert!(!attr.might_be_time_varying()?);
        Ok(())
    }

    #[test]
    fn attribute_block() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set(vt::Value::Double(1.0))?;
        attr.block()?;
        // ValueBlock resolves to None through the default and time-sample paths.
        assert_eq!(attr.get::<vt::Value>()?, None);
        assert_eq!(attr.get_at::<vt::Value>(TimeCode::new(0.0))?, None);
        Ok(())
    }

    /// `block()` must also replace every authored time-sample value with
    /// `ValueBlock` — otherwise the default block is silently bypassed for
    /// time-code queries that fall onto an authored sample.
    #[test]
    fn attribute_block_clears_time_samples() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;
        attr.block()?;
        assert_eq!(attr.get_at::<vt::Value>(TimeCode::new(0.0))?, None);
        assert_eq!(attr.get_at::<vt::Value>(TimeCode::new(5.0))?, None);
        assert_eq!(attr.get_at::<vt::Value>(TimeCode::new(10.0))?, None);
        Ok(())
    }

    #[test]
    fn attribute_connections() -> Result<()> {
        let stage = stage()?;
        let mat = stage.define_typed_prim("/Mat", "Material")?;
        mat.create_attribute("inputs:diffuseColor", "color3f")?;
        let tex_out = stage
            .define_typed_prim("/Mat/Tex", "Shader")?
            .create_attribute("outputs:rgb", "color3f")?;

        let input = stage
            .define_typed_prim("/Mat/Surface", "Shader")?
            .create_attribute("inputs:diffuseColor", "color3f")?;
        input.set_connections([tex_out.path().clone()])?;

        let conns = input.connections()?;
        assert_eq!(conns, vec![tex_out.path().clone()]);
        assert!(input.has_authored_connections()?);

        // Re-authoring replaces, doesn't append.
        let iface = sdf::Path::new("/Mat.inputs:diffuseColor")?;
        input.set_connections([iface.clone()])?;
        assert_eq!(input.connections()?, vec![iface.clone()]);

        // On an explicit op, add_connection joins the explicit list at its
        // back; one held already stays where it is.
        input.add_connection(tex_out.path().clone())?;
        assert_eq!(input.connections()?, vec![iface.clone(), tex_out.path().clone()]);
        input.add_connection(tex_out.path().clone())?;
        assert_eq!(input.connections()?.len(), 2);

        // remove_connection.
        assert!(input.remove_connection(&iface)?);
        assert_eq!(input.connections()?, vec![tex_out.path().clone()]);
        assert!(!input.remove_connection(&iface)?);

        // clear_connections.
        input.clear_connections()?;
        assert!(!input.has_authored_connections()?);
        assert!(input.connections()?.is_empty());
        Ok(())
    }

    #[test]
    fn authored_connections_explicit_empty() -> Result<()> {
        // `block_connections` authors an explicit-empty list op, the
        // canonical way to block weaker-layer connection opinions.
        // `has_authored_connections` must see this as authored even though
        // the flattened list is empty.
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/Surface", "Shader")?
            .create_attribute("inputs:diffuseColor", "color3f")?;
        attr.block_connections()?;
        assert!(attr.has_authored_connections()?);
        assert!(attr.connections()?.is_empty());
        Ok(())
    }

    #[test]
    fn add_connection_prepends() -> Result<()> {
        // First-time `add_connection` on a no-prior-opinion attribute must
        // author a non-explicit (prepended) list op, so weaker-layer
        // connection opinions still compose. Authoring `explicit` here
        // would silently block weaker layers.
        let stage = stage()?;
        let target = sdf::Path::new("/Tex.outputs:rgb")?;
        let attr = stage
            .define_typed_prim("/Surface", "Shader")?
            .create_attribute("inputs:diffuseColor", "color3f")?;
        attr.add_connection(target.clone())?;

        let op = stage
            .root_layer()
            .attribute(attr.path().clone())?
            .expect("authored on the root layer")
            .connection_path_list()?
            .unwrap();
        assert!(
            !op.is_explicit(),
            "first add_connection must not flip the op to explicit"
        );
        assert!(op.explicit_items().is_empty());
        assert_eq!(op.prepended_items(), [target]);
        assert!(op.appended_items().is_empty());
        Ok(())
    }

    #[test]
    fn add_connection_appended() -> Result<()> {
        let stage = stage()?;
        let target = sdf::Path::new("/Tex.outputs:rgb")?;
        let attr = stage
            .define_typed_prim("/Surface", "Shader")?
            .create_attribute("inputs:diffuseColor", "color3f")?;
        attr.add_connection_at(target.clone(), ListPosition::BackOfAppend)?;

        let op = stage
            .root_layer()
            .attribute(attr.path().clone())?
            .expect("authored on the root layer")
            .connection_path_list()?
            .unwrap();
        assert!(!op.is_explicit());
        assert_eq!(op.appended_items(), [target]);
        assert!(op.prepended_items().is_empty());
        Ok(())
    }

    #[test]
    fn add_connection_prepend_on_explicit() -> Result<()> {
        // An explicit op takes the addition into its explicit list, at the
        // front the position names.
        let stage = stage()?;
        let a = sdf::Path::new("/A.outputs:out")?;
        let b = sdf::Path::new("/B.outputs:out")?;
        let attr = stage
            .define_typed_prim("/Surface", "Shader")?
            .create_attribute("inputs:diffuseColor", "color3f")?;
        attr.set_connections([a.clone()])?;
        attr.add_connection_at(b.clone(), ListPosition::FrontOfPrepend)?;

        let op = stage
            .root_layer()
            .attribute(attr.path().clone())?
            .expect("authored on the root layer")
            .connection_path_list()?
            .unwrap();
        assert!(op.is_explicit());
        assert_eq!(op.explicit_items(), [b, a]);
        Ok(())
    }

    /// A query reproduces `get_at` at every time code over a time-sampled
    /// attribute: before, between, exact, and after the authored samples.
    #[test]
    fn query_matches_get_at() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;
        let q = attr.query();
        for t in [-5.0, 0.0, 5.0, 10.0, 100.0] {
            assert_eq!(q.get_at::<vt::Value>(TimeCode::new(t))?, attr.get_at(TimeCode::new(t))?);
        }
        assert_eq!(q.get_at::<f64>(TimeCode::new(5.0))?, Some(2.0));
        Ok(())
    }

    /// An attribute with only a default resolves to that default at every time
    /// code, and `get()` returns it.
    #[test]
    fn query_static_default() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set(vt::Value::Double(7.0))?;
        let q = attr.query();
        assert_eq!(q.get::<f64>()?, Some(7.0));
        assert_eq!(q.get_at::<f64>(TimeCode::new(0.0))?, Some(7.0));
        assert_eq!(q.get_at::<f64>(TimeCode::new(50.0))?, Some(7.0));
        Ok(())
    }

    /// The cached source rebuilds after an edit: re-authoring a sample value is
    /// reflected on the next query, since the edit restales the prim the source
    /// was resolved from.
    #[test]
    fn query_rebuilds_after_edit() -> Result<()> {
        let stage = stage()?;
        let attr = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;
        let q = attr.query();
        assert_eq!(q.get_at::<f64>(TimeCode::new(5.0))?, Some(2.0));

        // Re-author the t=10 sample; the next query must reflect it.
        attr.set_at(vt::Value::Double(5.0), TimeCode::new(10.0))?;
        assert_eq!(q.get_at::<f64>(TimeCode::new(5.0))?, Some(3.0));
        Ok(())
    }

    /// An edit retires only the queries whose prims it moved: a warmed query on
    /// an unrelated prim keeps replaying its source, which is the whole point of
    /// stamping per prim rather than per stage.
    #[test]
    fn query_survives_unrelated_edit() -> Result<()> {
        let stage = stage()?;
        let edited = stage
            .define_typed_prim("/A", "Xform")?
            .create_attribute("x", "double")?;
        edited.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        let bystander = stage
            .define_typed_prim("/B", "Xform")?
            .create_attribute("y", "double")?;
        bystander.set_at(vt::Value::Double(2.0), TimeCode::new(0.0))?;

        let edited_query = edited.query();
        let bystander_query = bystander.query();
        assert_eq!(edited_query.get_at::<f64>(TimeCode::new(0.0))?, Some(1.0));
        assert_eq!(bystander_query.get_at::<f64>(TimeCode::new(0.0))?, Some(2.0));

        edited.set_at(vt::Value::Double(9.0), TimeCode::new(0.0))?;

        assert!(
            !edited_query.memo_is_current(),
            "the edited prim's cached source must be retired"
        );
        assert!(
            bystander_query.memo_is_current(),
            "an edit to /A says nothing about /B, whose source must survive"
        );
        assert_eq!(edited_query.get_at::<f64>(TimeCode::new(0.0))?, Some(9.0));
        assert_eq!(bystander_query.get_at::<f64>(TimeCode::new(0.0))?, Some(2.0));
        Ok(())
    }

    /// A query on an attribute with no spec resolves to nothing and memoizes
    /// nothing — there is no composed source to stamp it against — so the value
    /// authored afterwards is picked up.
    #[test]
    fn query_authored_after_miss() -> Result<()> {
        let stage = stage()?;
        let prim = stage.define_typed_prim("/A", "Xform")?;
        let q = stage.attribute("/A.x")?.query();
        assert_eq!(q.get_at::<f64>(TimeCode::new(0.0))?, None);

        prim.create_attribute("x", "double")?.set(vt::Value::Double(4.0))?;
        assert_eq!(q.get_at::<f64>(TimeCode::new(0.0))?, Some(4.0));
        Ok(())
    }

    /// A query on an instance proxy replays a source resolved from the
    /// prototype, so an edit to the shared source reaches it even though no
    /// index is cached at the proxy's own path (spec 11.3.3).
    #[test]
    fn query_proxy_tracks_source() -> Result<()> {
        let stage = stage()?;
        let source = stage
            .define_typed_prim("/Source/Child", "Xform")?
            .create_attribute("x", "double")?;
        source.set(vt::Value::Double(1.0))?;
        let prim = stage.define_prim("/Inst")?;
        prim.set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Source")?,
                ..Default::default()
            }])),
        )?;
        prim.set_instanceable(true)?;

        assert!(
            stage.prim("/Inst/Child")?.is_instance_proxy()?,
            "the query must resolve through a prototype for this to test the redirect"
        );
        let q = stage.attribute("/Inst/Child.x")?.query();
        assert_eq!(q.get_at::<f64>(TimeCode::new(0.0))?, Some(1.0));

        source.set(vt::Value::Double(2.0))?;
        assert_eq!(q.get_at::<f64>(TimeCode::new(0.0))?, Some(2.0));
        Ok(())
    }

    /// A query over samples brought in through a non-identity arc offset
    /// interpolates identically to `get_at`, proving the layer-time mapping.
    #[test]
    fn query_retimed_offset() -> Result<()> {
        let stage = stage()?;
        let attr = stage.define_prim("/Source")?.create_attribute("x", "double")?;
        attr.set_at(vt::Value::Double(1.0), TimeCode::new(0.0))?;
        attr.set_at(vt::Value::Double(3.0), TimeCode::new(10.0))?;
        stage.define_prim("/Prim")?.set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Source")?,
                layer_offset: sdf::LayerOffset::new(10.0, 1.0),
                ..Default::default()
            }])),
        )?;

        let attr = stage.attribute("/Prim.x")?;
        let q = attr.query();
        // Sample at source 0/10 reads back at stage 10/20 through the offset.
        for t in [10.0, 15.0, 20.0] {
            assert_eq!(q.get_at::<vt::Value>(TimeCode::new(t))?, attr.get_at(TimeCode::new(t))?);
        }
        assert_eq!(q.get_at::<f64>(TimeCode::new(10.0))?, Some(1.0));
        assert_eq!(q.get_at::<f64>(TimeCode::new(20.0))?, Some(3.0));
        Ok(())
    }

    /// A query's interval, count and bracketing reads answer in stage time
    /// through an arc offset, as the attribute's do.
    #[test]
    fn query_samples_in() -> Result<()> {
        let stage = stage()?;
        let attr = stage.define_prim("/Source")?.create_attribute("x", "double")?;
        attr.set_at(0.0_f64, TimeCode::new(0.0))?;
        attr.set_at(5.0_f64, TimeCode::new(5.0))?;
        attr.set_at(10.0_f64, TimeCode::new(10.0))?;
        stage.define_prim("/Prim")?.set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Source")?,
                layer_offset: sdf::LayerOffset::new(10.0, 1.0),
                ..Default::default()
            }])),
        )?;

        let attr = stage.attribute("/Prim.x")?;
        let q = attr.query();
        assert_eq!(q.time_samples_in(12.0..=18.0)?, vec![15.0]);
        assert_eq!(q.time_samples_in(10.0..=15.0)?, vec![10.0, 15.0]);
        assert_eq!(q.time_samples_in(10.0..15.0)?, vec![10.0]);
        assert_eq!(q.time_samples_in(12.0..=18.0)?, attr.time_samples_in(12.0..=18.0)?);
        assert_eq!(q.num_time_samples()?, 3);

        // Before, on, between and after the samples.
        assert_eq!(q.bracketing_time_samples(0.0)?, Some((10.0, 10.0)));
        assert_eq!(q.bracketing_time_samples(15.0)?, Some((15.0, 15.0)));
        assert_eq!(q.bracketing_time_samples(17.0)?, Some((15.0, 20.0)));
        assert_eq!(q.bracketing_time_samples(30.0)?, Some((20.0, 20.0)));

        let attr = stage.create_attribute("/Prim.y", "double")?;
        attr.set(1.0_f64)?;
        let unsampled = attr.query();
        assert_eq!(unsampled.num_time_samples()?, 0);
        assert_eq!(unsampled.bracketing_time_samples(0.0)?, None);
        Ok(())
    }

    /// Clearing metadata off an attribute the edit target does not author leaves
    /// the layer alone: no spec is stamped from the schema declaration just to
    /// hold the absence.
    #[test]
    fn clear_metadata_keeps_layer() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert!(intensity.is_defined()?, "the schema declares it");
        intensity.clear_metadata("documentation")?;

        let root = stage.root_layer().export_to_string()?;
        assert!(!root.contains("inputs:intensity"));
        Ok(())
    }

    /// An attribute handle at a non-property path addresses no attribute, so
    /// clearing through it must not reach the prim's own metadata.
    #[test]
    fn clear_metadata_wrong_spec() -> Result<()> {
        let stage = stage()?;
        stage
            .define_prim("/P")?
            .set_metadata("documentation", vt::Value::String("keep".into()))?;

        let _ = stage.attribute("/P")?.clear_metadata("documentation");

        assert_eq!(
            stage.prim("/P")?.metadata::<String>("documentation")?.as_deref(),
            Some("keep"),
            "the prim's own metadata is not an attribute's to clear"
        );
        Ok(())
    }

    /// A property neither authored nor declared has no opinion to clear, so
    /// clearing one reports success without authoring anything.
    #[test]
    fn clear_metadata_absent_spec() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/P")?;

        stage.attribute("/P.nope")?.clear_metadata("documentation")?;

        assert!(!stage.root_layer().export_to_string()?.contains("nope"));
        Ok(())
    }

    // Value-type validation and stage-tier authoring.

    /// A session layer, a root layer with one sublayer, each holding `def "A"`
    /// with the given property declaration (empty for none). The edit target
    /// is the root. The directory keeps the files alive for the stage.
    /// A builder's declaration is the fallback C++ `_CreateSpec` takes only
    /// when nothing declares the property — a weaker layer that declares it
    /// wins, however the builder was configured.
    #[test]
    fn weaker_declaration_beats_builder() -> Result<()> {
        let (_dir, stage) = stack("", "", "uniform double x = 1.0")?;
        stage
            .attribute_builder("/A.x", "double")
            .custom(true)
            .variability(sdf::Variability::Varying)
            .build()?;

        let x = stage.attribute("/A.x")?;
        assert_eq!(x.variability()?, Some(sdf::Variability::Uniform));
        assert!(!x.is_custom()?);
        Ok(())
    }

    fn stack(session: &str, root: &str, sub: &str) -> Result<(tempfile::TempDir, Stage)> {
        let dir = tempfile::tempdir()?;
        let prim = |decl: &str| format!("#usda 1.0\ndef \"A\" {{\n    {decl}\n}}\n");
        fs::write(dir.path().join("session.usda"), prim(session))?;
        fs::write(dir.path().join("sub.usda"), prim(sub))?;
        fs::write(
            dir.path().join("root.usda"),
            format!("#usda 1.0\n(\n    subLayers = [@sub.usda@]\n)\ndef \"A\" {{\n    {root}\n}}\n"),
        )?;
        let stage = Stage::builder()
            .session_layer(dir.path().join("session.usda").to_str().expect("utf-8 path"))
            .open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        Ok((dir, stage))
    }

    /// Edit the root layer directly, below the stage-tier setters.
    fn root_edit(
        stage: &Stage,
        f: impl FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    ) -> Result<()> {
        stage.root_layer().edit(f)?;
        Ok(())
    }

    /// The stage's layer `layer_id`, which the test holds live.
    fn live_layer(stage: &Stage, layer_id: &str) -> sdf::LayerHandle {
        stage.layer(layer_id).unwrap().expect("layer is live")
    }

    /// The raw `field` of the spec at `path` on `layer`.
    fn layer_field(layer: &sdf::LayerHandle, path: &str, field: &str) -> Option<vt::Value> {
        layer
            .borrow()
            .data()
            .try_field(&sdf::path(path).expect("valid path"), field)
            .expect("readable")
            .map(Cow::into_owned)
    }

    /// The raw `field` of the spec at `path` on the root layer.
    fn root_field(stage: &Stage, path: &str, field: &str) -> Option<vt::Value> {
        layer_field(&stage.root_layer(), path, field)
    }

    fn root_has_spec(stage: &Stage, path: &str) -> bool {
        stage
            .root_layer()
            .borrow()
            .data()
            .has_spec(&sdf::path(path).expect("valid path"))
    }

    fn type_conflict(error: StageAuthoringError) -> TypeConflict {
        match error {
            StageAuthoringError::LocalTypeConflict(conflict) => *conflict,
            other => panic!("expected a local type conflict, got {other:?}"),
        }
    }

    /// A schema fallback is a value, and a name nothing declares has none.
    #[test]
    fn has_value_counts_fallback() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        assert!(intensity.has_value()?);
        assert!(!intensity.has_authored_value()?);
        assert!(!stage.attribute("/Sun.inputs:nope")?.has_value()?);
        Ok(())
    }

    /// A block leaves an attribute without a fallback valueless, and one with
    /// a fallback reading it.
    #[test]
    fn blocked_has_no_value() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let mine = stage.create_attribute("/Sun.mine", "double")?;
        mine.set(1.0_f64)?;
        assert!(mine.has_value()?);
        mine.block()?;
        assert!(!mine.has_value()?);

        let intensity = stage.attribute("/Sun.inputs:intensity")?;
        intensity.block()?;
        assert!(intensity.has_value()?);
        assert!(!intensity.has_authored_value()?);
        Ok(())
    }

    /// Only a layer's opinion is authored metadata: what the schema declares
    /// for the field reads back, and is not authored.
    #[test]
    fn authored_metadata_only() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        let rule = stage.attribute("/Sun.collection:lightLink:expansionRule")?;
        assert!(rule.metadata::<vt::Value>("allowedTokens")?.is_some());
        assert!(!rule.has_authored_metadata("allowedTokens")?);

        let mine = stage.create_attribute("/Sun.mine", "double")?;
        assert!(!mine.has_authored_metadata("elementSize")?);
        mine.set_metadata("elementSize", vt::Value::Int(2))?;
        assert!(mine.has_authored_metadata("elementSize")?);
        Ok(())
    }

    /// A schema-declared property answers `custom`, and an attribute its
    /// `typeName` and `variability`, from the declaration, as C++ resolves
    /// them there before any layer. A relationship's `variability` is
    /// ordinary metadata, and the declaration is no opinion of it.
    #[test]
    fn authored_declaration_fields() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;

        let rule = stage.attribute("/Sun.collection:lightLink:expansionRule")?;
        for key in ["typeName", "variability", "custom"] {
            assert!(rule.has_authored_metadata(key)?, "{key}");
        }
        assert!(rule.has_authored_metadata_key("typeName", "")?);
        let includes = stage.relationship("/Sun.collection:lightLink:includes")?;
        assert!(includes.has_authored_metadata("custom")?);
        assert!(!includes.has_authored_metadata("variability")?);
        // A handle of the other kind names nothing the stage defines.
        let mistaken = stage.attribute("/Sun.collection:lightLink:includes")?;
        assert!(!mistaken.has_authored_metadata("variability")?);
        assert!(!mistaken.has_authored_metadata("custom")?);
        Ok(())
    }

    /// Every property spec states `custom` and `variability`, so a spec that
    /// stores neither still authors both (C++ `SdfLayer::HasField` answers a
    /// required field's fallback).
    #[test]
    fn authored_required_fields() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/P")?;
        root_edit(&stage, |edit| {
            let data = edit.data_mut();
            sdf::AttributeSpec::new(
                data,
                "/P.x",
                sdf::ValueTypeName::DOUBLE,
                sdf::Variability::Varying,
                false,
            )?;
            sdf::RelationshipSpec::new(data, "/P.r", sdf::Variability::Varying, false)?;
            Ok(())
        })?;

        for key in ["custom", "variability"] {
            assert!(stage.attribute("/P.x")?.has_authored_metadata(key)?, "{key}");
            assert!(stage.relationship("/P.r")?.has_authored_metadata(key)?, "{key}");
            assert!(!stage.attribute("/P.y")?.has_authored_metadata(key)?, "{key}");
        }
        Ok(())
    }

    /// A property a schema declares, of either kind, is not custom, an
    /// authored `custom = true` on it included: `is_custom`, the `custom`
    /// metadata and the flattened spec all say so (C++ `_IsCustom` and
    /// `_GetPropCustomImpl`, which answer from `_GetSchemaProperty`).
    #[test]
    fn declared_never_custom() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let attr = "/Sun.inputs:intensity";
        let rel = "/Sun.collection:lightLink:includes";
        root_edit(&stage, |edit| {
            let data = edit.data_mut();
            sdf::AttributeSpec::new(data, attr, sdf::ValueTypeName::FLOAT, sdf::Variability::Varying, true)?;
            sdf::RelationshipSpec::new(data, rel, sdf::Variability::Varying, true)?;
            Ok(())
        })?;
        let custom = sdf::FieldKey::Custom.as_str();
        let attribute = stage.attribute(attr)?;
        let relationship = stage.relationship(rel)?;
        assert!(!attribute.is_custom()?);
        assert!(!relationship.is_custom()?);
        assert_eq!(attribute.metadata::<bool>(custom)?, Some(false));
        assert_eq!(relationship.metadata::<bool>(custom)?, Some(false));

        let flattened = stage.flatten()?;
        for path in [attr, rel] {
            let stored = flattened.data().try_field(&sdf::path(path)?, custom)?;
            assert_ne!(stored.as_deref(), Some(&vt::Value::Bool(true)), "{path}");
        }
        Ok(())
    }

    /// A stage that counts the commits it makes.
    fn counted(stage: &Stage) -> (Rc<Cell<usize>>, impl Sized) {
        let commits = Rc::new(Cell::new(0));
        let token = {
            let commits = commits.clone();
            stage
                .add_sink(move |_stage: &Stage, _change: &CommittedChange<'_>| commits.set(commits.get() + 1))
                .expect("a stage no read holds takes a sink")
        };
        (commits, token)
    }

    /// The builder's metadata lands with the declaration and the value, as
    /// the one edit.
    #[test]
    fn builder_stamps_metadata() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let (commits, _token) = counted(&stage);
        let attr = stage
            .attribute_builder("/A.x", "float[]")
            .metadata("interpolation", vt::Value::Token(tf::Token::from("vertex")))
            .metadata("elementSize", vt::Value::Int(2))
            .set(vt::Value::FloatVec(vec![1.0, 2.0].into()))
            .build()?;

        assert_eq!(commits.get(), 1);
        assert_eq!(
            attr.metadata::<tf::Token>("interpolation")?,
            Some(tf::Token::from("vertex"))
        );
        assert_eq!(attr.metadata::<i32>("elementSize")?, Some(2));
        assert_eq!(attr.get::<Vec<f32>>()?, Some(vec![1.0, 2.0]));
        Ok(())
    }

    /// A field with a dedicated setter is refused, and nothing is authored.
    #[test]
    fn builder_metadata_reserved() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let error = stage
            .attribute_builder("/A.x", "double")
            .metadata("custom", vt::Value::Bool(true))
            .set(1.0_f64)
            .build()
            .expect_err("`custom` has its own setter");

        assert!(matches!(error, StageAuthoringError::ReservedField { field: "custom" }));
        assert!(!root_has_spec(&stage, "/A.x"));
        Ok(())
    }

    /// A builder's block erases the target's own samples, as
    /// `Attribute::block` does.
    #[test]
    fn builder_block_erases_samples() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage
            .create_attribute("/A.x", "double")?
            .set_at(1.0_f64, TimeCode::new(1.0))?;

        let attr = stage.attribute_builder("/A.x", "double").block().build()?;
        assert_eq!(root_field(&stage, "/A.x", "timeSamples"), None);
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::ValueBlock));
        assert!(!attr.has_authored_value()?);
        Ok(())
    }

    /// A builder authors each of its values, the later of two at one time
    /// winning, in one edit.
    #[test]
    fn builder_several_samples() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let (commits, _token) = counted(&stage);
        let attr = stage
            .attribute_builder("/A.x", "double")
            .set(0.0_f64)
            .set_at(1.0_f64, TimeCode::new(1.0))
            .set_at(2.0_f64, TimeCode::new(2.0))
            .set_at(3.0_f64, TimeCode::new(1.0))
            .build()?;

        assert_eq!(commits.get(), 1);
        assert_eq!(attr.get::<f64>()?, Some(0.0));
        assert_eq!(attr.time_samples_in(..)?, [1.0, 2.0]);
        assert_eq!(attr.get_at::<f64>(TimeCode::new(1.0))?, Some(3.0));
        Ok(())
    }

    /// A clearing builder drops the target's own default and samples before
    /// it writes its values.
    #[test]
    fn builder_clear_replaces() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", "double")?;
        attr.set(9.0_f64)?;
        attr.set_at(1.0_f64, TimeCode::new(1.0))?;
        attr.set_at(2.0_f64, TimeCode::new(2.0))?;

        let attr = stage
            .attribute_builder("/A.x", "double")
            .clear()
            .set_at(5.0_f64, TimeCode::new(5.0))
            .build()?;
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        assert_eq!(attr.time_samples_in(..)?, [5.0]);

        // Clearing alone leaves the declared spec with no value.
        let attr = stage.attribute_builder("/A.x", "double").clear().build()?;
        assert!(root_has_spec(&stage, "/A.x"));
        assert!(!attr.has_authored_value()?);
        Ok(())
    }

    /// A value block given as the value is a `default` and nothing more: the
    /// target's samples stand, and still answer.
    #[test]
    fn value_block_keeps_samples() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage
            .create_attribute("/A.x", "double")?
            .set_at(1.0_f64, TimeCode::new(1.0))?;

        let attr = stage
            .attribute_builder("/A.x", "double")
            .set(vt::Value::ValueBlock)
            .build()?;
        assert!(root_field(&stage, "/A.x", "timeSamples").is_some());
        assert!(attr.has_authored_value()?);
        Ok(())
    }

    /// Two attributes and their metadata commit as one edit of the layer.
    #[test]
    fn batch_metadata_one_edit() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let (commits, _token) = counted(&stage);
        stage.edit(|edit| {
            let prim = edit.prim("/A")?;
            prim.attribute_builder("x", "float[]")
                .metadata("elementSize", vt::Value::Int(3))
                .build()?;
            prim.attribute_builder("x:indices", "int[]").block().build()?;
            Ok::<_, StageAuthoringError>(())
        })?;

        assert_eq!(commits.get(), 1);
        assert_eq!(stage.attribute("/A.x")?.metadata::<i32>("elementSize")?, Some(3));
        assert!(stage.attribute("/A.x:indices")?.resolve_info()?.value_is_blocked());
        Ok(())
    }

    /// A schema's declaration is the type, whatever the builder asks for.
    #[test]
    fn declared_type_schema_wins() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let builder = stage.attribute_builder("/Sun.inputs:intensity", "double[]");
        assert_eq!(builder.declared_type()?, Some(sdf::ValueTypeName::FLOAT));
        Ok(())
    }

    /// With no schema, the strongest authored spec declares the type.
    #[test]
    fn declared_type_strongest_spec() -> Result<()> {
        let (_dir, stage) = stack("", "", "float x")?;
        let builder = stage.attribute_builder("/A.x", "double[]");
        assert_eq!(builder.declared_type()?, Some(sdf::ValueTypeName::FLOAT));
        Ok(())
    }

    /// Only an attribute nothing declares takes the builder's own type.
    #[test]
    fn declared_type_requested_fallback() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let builder = stage.attribute_builder("/A.x", "double[]");
        assert_eq!(builder.declared_type()?, Some(sdf::ValueTypeName::DOUBLE_ARRAY));
        assert!(!root_has_spec(&stage, "/A.x"), "asking authors nothing");
        Ok(())
    }

    /// A builder that cannot name its property has no declaration, and its
    /// first failure is the one the build reports.
    #[test]
    fn declared_type_failed_site() -> Result<()> {
        let stage = stage()?;
        let builder = stage
            .attribute_builder("not a path", "double")
            .metadata("custom", vt::Value::Bool(true));
        assert_eq!(builder.declared_type()?, None);
        assert!(matches!(builder.build(), Err(StageAuthoringError::Parse(_))));
        Ok(())
    }

    /// The edit target's own spec does not pick the type: a stronger layer's
    /// declaration is the composed one.
    #[test]
    fn declared_type_ignores_local() -> Result<()> {
        let (_dir, stage) = stack("float x", "float[] x", "")?;
        let builder = stage.attribute_builder("/A.x", "float[]");
        assert_eq!(builder.declared_type()?, Some(sdf::ValueTypeName::FLOAT));
        Ok(())
    }

    /// A stage whose root layer declares `/Sun.inputs:intensity` as a
    /// `double`, where the schema declares a `float`.
    fn mistyped_intensity() -> Result<Stage> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        root_edit(&stage, |e| {
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Sun.inputs:intensity",
                "double",
                sdf::Variability::Varying,
                false,
            )?;
            Ok(())
        })?;
        Ok(stage)
    }

    /// The schema's declaration is the type over the edit target's own spec
    /// too.
    #[test]
    fn declared_type_schema_over_local() -> Result<()> {
        let stage = mistyped_intensity()?;
        let builder = stage.attribute_builder("/Sun.inputs:intensity", "double");
        assert_eq!(builder.declared_type()?, Some(sdf::ValueTypeName::FLOAT));
        Ok(())
    }

    /// The type a build reports is the composed one, and a value write still
    /// requires the edit target's own declaration to agree with it.
    #[test]
    fn local_conflict_still_rejected() -> Result<()> {
        let stage = mistyped_intensity()?;
        let error = stage
            .attribute_builder("/Sun.inputs:intensity", "double")
            .set(1.0_f32)
            .build()
            .expect_err("the root declares a double");
        let conflict = type_conflict(error);
        assert_eq!(conflict.effective, tf::Token::from("float"));
        assert_eq!(conflict.local, tf::Token::from("double"));
        Ok(())
    }

    #[test]
    fn set_mismatch_rejected() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        let error = attr.set(tf::Token::from("x")).expect_err("a token is no float");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Mismatch { .. })
        ));
        // Exact: the stage tier never coerces.
        let error = attr.set(4_i32).expect_err("an int is no float");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Mismatch { .. })
        ));
        assert_eq!(attr.get::<vt::Value>()?, None);
        Ok(())
    }

    #[test]
    fn unknown_block_allowed() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", "double3d[]")?;
        attr.set(vt::Value::ValueBlock)?;
        assert!(attr.resolve_info()?.value_is_blocked());
        let error = attr.set(1.0_f64).expect_err("no value fits an unknown type");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Unregistered { .. })
        ));
        Ok(())
    }

    #[test]
    fn set_opaque_rejected() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::OPAQUE)?;
        for value in [vt::Value::Opaque, vt::Value::Float(1.0)] {
            let error = attr.set(value).expect_err("opaque holds no value");
            assert!(matches!(
                error,
                StageAuthoringError::ValueType(sdf::ValueTypeError::Opaque)
            ));
        }
        attr.set(vt::Value::ValueBlock)?;
        Ok(())
    }

    #[test]
    fn role_of_color_attr() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let color = stage.create_attribute("/A.c", sdf::ValueTypeName::COLOR3F)?;
        assert_eq!(color.role()?, Some(sdf::Role::Color));
        let plain = stage.create_attribute("/A.f", sdf::ValueTypeName::FLOAT3)?;
        assert_eq!(plain.role()?, None);
        Ok(())
    }

    #[test]
    fn unknown_type_reads_none() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", "double3d[]")?;
        assert_eq!(attr.type_name()?, None);
        assert_eq!(attr.role()?, None);
        assert_eq!(
            attr.metadata::<tf::Token>(sdf::FieldKey::TypeName.as_str())?,
            Some(tf::Token::from("double3d[]"))
        );
        Ok(())
    }

    #[test]
    fn raw_spelling_via_metadata() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", "Color")?;
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::COLOR3D));
        assert_eq!(
            attr.metadata::<tf::Token>(sdf::FieldKey::TypeName.as_str())?,
            Some(tf::Token::from("Color")),
            "the spelling is kept as authored"
        );
        Ok(())
    }

    #[test]
    fn local_type_conflict() -> Result<()> {
        let (_dir, stage) = stack("float x", "double x", "")?;
        let error = stage
            .attribute("/A.x")?
            .set(2.0_f32)
            .expect_err("double does not agree with float");
        let conflict = type_conflict(error);
        assert_eq!(conflict.effective, tf::Token::from("float"));
        assert_eq!(conflict.local, tf::Token::from("double"));
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        Ok(())
    }

    #[test]
    fn local_agrees_writes_raw() -> Result<()> {
        let (_dir, stage) = stack("color3f x", "float3 x", "")?;
        stage.attribute("/A.x")?.set(gf::Vec3f::from([1.0, 0.5, 0.0]))?;
        assert_eq!(
            root_field(&stage, "/A.x", "default"),
            Some(vt::Value::Vec3f(gf::Vec3f::from([1.0, 0.5, 0.0])))
        );
        assert_eq!(
            root_field(&stage, "/A.x", "typeName"),
            Some(vt::Value::Token(tf::Token::from("float3"))),
            "the local declaration is untouched"
        );
        Ok(())
    }

    #[test]
    fn local_roles_conflict() -> Result<()> {
        let (_dir, stage) = stack("color3f x", "point3f x", "")?;
        let error = stage
            .attribute("/A.x")?
            .set(gf::Vec3f::from([1.0, 0.5, 0.0]))
            .expect_err("two roles never agree");
        let conflict = type_conflict(error);
        assert_eq!(conflict.local, tf::Token::from("point3f"));
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        Ok(())
    }

    #[test]
    fn local_type_missing() -> Result<()> {
        let (_dir, stage) = stack("float x", "double x", "")?;
        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?.expect("root spec").erase("typeName");
            Ok(())
        })?;
        let error = stage
            .attribute("/A.x")?
            .set(1.0_f32)
            .expect_err("a spec without a type is not repaired");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Empty)
        ));
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        Ok(())
    }

    #[test]
    fn local_type_not_token() -> Result<()> {
        let (_dir, stage) = stack("float x", "double x", "")?;
        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?
                .expect("root spec")
                .set("typeName", vt::Value::Int(3));
            Ok(())
        })?;
        let error = stage
            .attribute("/A.x")?
            .set(1.0_f32)
            .expect_err("a malformed declaration is reported");
        assert!(matches!(
            error,
            StageAuthoringError::Layer(sdf::AuthoringError::Spec(sdf::SpecError::FieldType {
                field: "typeName",
                ..
            }))
        ));
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        Ok(())
    }

    #[test]
    fn local_type_unregistered() -> Result<()> {
        let (_dir, stage) = stack("float x", "custom double3d[] x", "")?;
        let error = stage
            .attribute("/A.x")?
            .set(1.0_f32)
            .expect_err("an unknown local type agrees with nothing");
        assert_eq!(type_conflict(error).local, tf::Token::from("double3d[]"));
        stage.attribute("/A.x")?.set(vt::Value::ValueBlock)?;
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::ValueBlock));
        Ok(())
    }

    #[test]
    fn block_over_conflict() -> Result<()> {
        let (_dir, stage) = stack("float x", "double x", "")?;
        stage.attribute("/A.x")?.set(vt::Value::ValueBlock)?;
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::ValueBlock));
        Ok(())
    }

    #[test]
    fn new_spec_effective_type() -> Result<()> {
        let (_dir, stage) = stack("float x", "", "")?;
        assert!(!root_has_spec(&stage, "/A.x"));
        stage.attribute("/A.x")?.set(1.0_f32)?;
        assert_eq!(
            root_field(&stage, "/A.x", "typeName"),
            Some(vt::Value::Token(tf::Token::from("float")))
        );
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::Float(1.0)));
        Ok(())
    }

    #[test]
    fn block_missing_type() -> Result<()> {
        let (_dir, stage) = stack("float x", "double x", "")?;
        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?.expect("root spec").erase("typeName");
            Ok(())
        })?;
        let error = stage
            .attribute("/A.x")?
            .block()
            .expect_err("a block still needs a declaration");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Empty)
        ));
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        Ok(())
    }

    #[test]
    fn block_type_not_token() -> Result<()> {
        let (_dir, stage) = stack("float x", "double x", "")?;
        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?
                .expect("root spec")
                .set("typeName", vt::Value::Int(3));
            Ok(())
        })?;
        let error = stage
            .attribute("/A.x")?
            .block()
            .expect_err("a malformed declaration is reported");
        assert!(matches!(
            error,
            StageAuthoringError::Layer(sdf::AuthoringError::Spec(sdf::SpecError::FieldType { .. }))
        ));
        Ok(())
    }

    #[test]
    fn block_unknown_type() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage.create_attribute("/A.x", "double3d[]")?.block()?;
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::ValueBlock));
        Ok(())
    }

    #[test]
    fn block_bad_samples() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?
                .expect("root spec")
                .set("timeSamples", vt::Value::String("junk".into()));
            Ok(())
        })?;
        attr.block()?;
        assert_eq!(
            root_field(&stage, "/A.x", "timeSamples"),
            None,
            "the field is erased whole"
        );
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::ValueBlock));
        Ok(())
    }

    #[test]
    fn block_erases_samples() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        attr.set_at(1.0_f32, TimeCode::new(0.0))?;
        attr.set_at(3.0_f32, TimeCode::new(10.0))?;
        attr.block()?;
        assert_eq!(root_field(&stage, "/A.x", "timeSamples"), None);
        assert_eq!(root_field(&stage, "/A.x", "default"), Some(vt::Value::ValueBlock));
        assert_eq!(attr.num_time_samples()?, 0);
        assert_eq!(attr.get_at::<f32>(TimeCode::new(0.0))?, None);
        Ok(())
    }

    #[test]
    fn clear_default() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        attr.set(1.0_f32)?;
        attr.set_at(2.0_f32, TimeCode::new(5.0))?;
        attr.clear_default()?;
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        assert_eq!(attr.get_at::<f32>(TimeCode::new(5.0))?, Some(2.0), "samples survive");
        Ok(())
    }

    #[test]
    fn clear_at() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        attr.set(1.0_f32)?;
        attr.set_at(2.0_f32, TimeCode::new(0.0))?;
        attr.set_at(3.0_f32, TimeCode::new(10.0))?;
        attr.clear_at(TimeCode::new(0.0))?;
        assert_eq!(attr.time_samples()?, Some(vec![(10.0, vt::Value::Float(3.0))]));
        attr.clear_at(None)?;
        assert_eq!(root_field(&stage, "/A.x", "default"), None);

        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?
                .expect("root spec")
                .set("timeSamples", vt::Value::String("junk".into()));
            Ok(())
        })?;
        let error = attr
            .clear_at(TimeCode::new(10.0))
            .expect_err("a malformed map is reported");
        assert!(matches!(
            error,
            StageAuthoringError::Layer(sdf::AuthoringError::Spec(sdf::SpecError::FieldType { .. }))
        ));
        Ok(())
    }

    #[test]
    fn clear_all() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        attr.set(1.0_f32)?;
        attr.set_at(2.0_f32, TimeCode::new(0.0))?;
        attr.clear()?;
        assert_eq!(root_field(&stage, "/A.x", "default"), None);
        assert_eq!(root_field(&stage, "/A.x", "timeSamples"), None);
        assert!(root_has_spec(&stage, "/A.x"), "the spec itself stays");
        assert_eq!(attr.resolve_info()?.source(), ResolveInfoSource::None);
        Ok(())
    }

    #[test]
    fn set_type_name() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::DOUBLE)?;
        attr.set(1.0_f64)?;
        let error = attr
            .set_type_name(sdf::ValueTypeName::FLOAT)
            .expect_err("the stored double does not fit float");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Mismatch { .. })
        ));
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::DOUBLE));

        attr.clear_default()?;
        attr.set_type_name(sdf::ValueTypeName::FLOAT)?;
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::FLOAT));

        attr.set(vt::Value::ValueBlock)?;
        attr.set_type_name("double3d[]")?;
        assert_eq!(attr.type_name()?, None, "blocks fit even an unknown type");
        attr.set_type_name(sdf::ValueTypeName::FLOAT)?;
        attr.set(1.0_f32)?;
        let error = attr
            .set_type_name("double3d[]")
            .expect_err("a value never fits an unknown type");
        assert!(matches!(error, StageAuthoringError::ValueType(_)));
        Ok(())
    }

    #[test]
    fn set_type_name_opaque() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        attr.set(1.0_f32)?;
        let error = attr
            .set_type_name(sdf::ValueTypeName::OPAQUE)
            .expect_err("a value never fits opaque");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Opaque)
        ));
        attr.set(vt::Value::ValueBlock)?;
        attr.set_type_name(sdf::ValueTypeName::OPAQUE)?;
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::OPAQUE));
        Ok(())
    }

    #[test]
    fn create_attribute_repeat() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage
            .create_attribute("/A.x", sdf::ValueTypeName::DOUBLE)?
            .set(1.0_f64)?;
        let again = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        assert_eq!(again.type_name()?, Some(sdf::ValueTypeName::DOUBLE));
        assert_eq!(again.get::<f64>()?, Some(1.0));
        Ok(())
    }

    #[test]
    fn create_attribute_schema_type() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let attr = stage.create_attribute("/Sun.inputs:intensity", sdf::ValueTypeName::DOUBLE)?;
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::FLOAT));
        assert_eq!(
            root_field(&stage, "/Sun.inputs:intensity", "typeName"),
            Some(vt::Value::Token(tf::Token::from("float"))),
            "the schema's declaration is stamped"
        );
        assert!(!attr.is_custom()?);
        Ok(())
    }

    #[test]
    fn create_attribute_strongest_type() -> Result<()> {
        let (_dir, stage) = stack("", "", "double x")?;
        assert!(!root_has_spec(&stage, "/A.x"));
        stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        assert_eq!(
            root_field(&stage, "/A.x", "typeName"),
            Some(vt::Value::Token(tf::Token::from("double"))),
            "the sublayer's declaration is copied"
        );
        assert_eq!(root_field(&stage, "/A.x", "custom"), None, "absent means not custom");
        assert!(!stage.attribute("/A.x")?.is_custom()?);
        Ok(())
    }

    #[test]
    fn create_attribute_new() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::FLOAT));
        assert!(attr.is_custom()?);
        assert_eq!(root_field(&stage, "/A.x", "custom"), Some(vt::Value::Bool(true)));
        assert_eq!(root_field(&stage, "/A.x", "variability"), None, "absent means varying");
        Ok(())
    }

    #[test]
    fn create_attribute_wrong_kind() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage.create_relationship("/A.r")?;
        let error = stage
            .create_attribute("/A.r", sdf::ValueTypeName::FLOAT)
            .expect_err("a relationship is at the path");
        assert!(matches!(
            error,
            StageAuthoringError::SpecKindMismatch {
                expected: sdf::SpecType::Attribute,
                found: sdf::SpecType::Relationship,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    fn create_relationship_repeat() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage.create_relationship("/A.r")?.add_target("/A")?;
        let again = stage.create_relationship("/A.r")?;
        assert_eq!(again.targets()?, vec![sdf::path("/A")?]);
        Ok(())
    }

    #[test]
    fn create_relationship_schema() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let rel = stage.create_relationship("/Sun.collection:lightLink:includes")?;
        assert!(
            stage
                .root_layer()
                .relationship("/Sun.collection:lightLink:includes")?
                .is_some(),
            "the schema declaration is stamped"
        );
        assert!(!rel.is_custom()?);
        Ok(())
    }

    #[test]
    fn create_relationship_strongest() -> Result<()> {
        let (_dir, stage) = stack("", "", "rel r")?;
        stage.create_relationship("/A.r")?;
        assert!(stage.root_layer().relationship("/A.r")?.is_some());
        assert_eq!(root_field(&stage, "/A.r", "custom"), None, "absent means not custom");
        assert!(!stage.relationship("/A.r")?.is_custom()?);
        Ok(())
    }

    #[test]
    fn create_relationship_wrong_kind() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        let error = stage
            .create_relationship("/A.x")
            .expect_err("an attribute is at the path");
        assert!(matches!(
            error,
            StageAuthoringError::SpecKindMismatch {
                expected: sdf::SpecType::Relationship,
                found: sdf::SpecType::Attribute,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    fn attribute_schema_conflict() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let error = stage
            .create_attribute("/Sun.collection:lightLink:includes", sdf::ValueTypeName::FLOAT)
            .expect_err("the schema declares a relationship");
        assert!(matches!(error, StageAuthoringError::SpecKindMismatch { .. }));
        assert!(!root_has_spec(&stage, "/Sun.collection:lightLink:includes"));
        Ok(())
    }

    #[test]
    fn relationship_schema_conflict() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let error = stage
            .create_relationship("/Sun.inputs:intensity")
            .expect_err("the schema declares an attribute");
        assert!(matches!(error, StageAuthoringError::SpecKindMismatch { .. }));
        Ok(())
    }

    #[test]
    fn attribute_stack_conflict() -> Result<()> {
        let (_dir, stage) = stack("rel x", "", "float x")?;
        let error = stage
            .create_attribute("/A.x", sdf::ValueTypeName::FLOAT)
            .expect_err("the strongest spec is a relationship");
        assert!(matches!(error, StageAuthoringError::SpecKindMismatch { .. }));
        assert!(!root_has_spec(&stage, "/A.x"));
        Ok(())
    }

    #[test]
    fn relationship_stack_conflict() -> Result<()> {
        let (_dir, stage) = stack("float x", "", "rel x")?;
        let error = stage
            .create_relationship("/A.x")
            .expect_err("the strongest spec is an attribute");
        assert!(matches!(error, StageAuthoringError::SpecKindMismatch { .. }));
        assert!(!root_has_spec(&stage, "/A.x"));
        Ok(())
    }

    #[test]
    fn set_type_name_creates_spec() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        assert!(!root_has_spec(&stage, "/Sun.inputs:intensity"));
        stage
            .attribute("/Sun.inputs:intensity")?
            .set_type_name(sdf::ValueTypeName::DOUBLE)?;
        assert_eq!(
            root_field(&stage, "/Sun.inputs:intensity", "typeName"),
            Some(vt::Value::Token(tf::Token::from("double")))
        );
        assert_eq!(
            root_field(&stage, "/Sun.inputs:intensity", "custom"),
            None,
            "the rest of the declaration is stamped: absent means not custom"
        );
        assert!(!stage.attribute("/Sun.inputs:intensity")?.is_custom()?);
        Ok(())
    }

    #[test]
    fn set_type_name_undefined() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let error = stage
            .attribute("/A.nope")?
            .set_type_name(sdf::ValueTypeName::FLOAT)
            .expect_err("nothing defines the attribute");
        assert!(matches!(
            error,
            StageAuthoringError::Layer(sdf::AuthoringError::InvalidPath { .. })
        ));
        Ok(())
    }

    #[test]
    fn ensure_local_wins() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let path = "/Sun.collection:lightLink:includes";
        root_edit(&stage, |e| {
            sdf::AttributeSpec::new(e.data_mut(), path, "float", sdf::Variability::Varying, true)?;
            Ok(())
        })?;
        // The local attribute spec is used even though the schema declares a
        // relationship of that name.
        stage.attribute(path)?.set(1.0_f32)?;
        assert_eq!(root_field(&stage, path, "default"), Some(vt::Value::Float(1.0)));
        Ok(())
    }

    #[test]
    fn ensure_one_transaction() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let path = "/Sun.inputs:intensity";
        let (commits, _token) = counted(&stage);

        // The mutation fails after the spec plan says to stamp one: nothing is
        // committed, so no spec and no notice survive.
        let error = authoring::author::<Attribute>(&stage, &sdf::path(path)?, |_spec| {
            Err(StageAuthoringError::ReservedField { field: "probe" })
        })
        .expect_err("the closure's error");
        assert!(matches!(error, StageAuthoringError::ReservedField { field: "probe" }));
        assert!(!root_has_spec(&stage, path));
        assert_eq!(commits.get(), 0);

        // A succeeding retype stamps and retypes the spec in one commit.
        stage.attribute(path)?.set_type_name(sdf::ValueTypeName::DOUBLE)?;
        assert!(root_has_spec(&stage, path));
        assert_eq!(commits.get(), 1);
        Ok(())
    }

    #[test]
    fn strongest_declaration_malformed() -> Result<()> {
        for (bad, kind) in [(None, "missing"), (Some(vt::Value::Int(3)), "not a token")] {
            let (_dir, stage) = stack("", "float x", "double x")?;
            root_edit(&stage, |e| {
                let mut spec = e.attribute_mut("/A.x")?.expect("root spec");
                match bad.clone() {
                    None => spec.erase("typeName"),
                    Some(value) => spec.set("typeName", value),
                }
                Ok(())
            })?;
            // Author on the session layer, where no spec exists: the strongest
            // authored spec (the root's) is malformed, and the weaker sublayer's
            // sound declaration is never consulted.
            let session_id = stage.session_layer().expect("session layer").identifier().to_string();
            stage.set_edit_target(EditTarget::for_layer(session_id.clone()))?;
            let error = stage
                .create_attribute("/A.x", sdf::ValueTypeName::FLOAT)
                .expect_err("the strongest declaration is malformed");
            match bad {
                None => assert!(
                    matches!(error, StageAuthoringError::ValueType(sdf::ValueTypeError::Empty)),
                    "{kind}: {error:?}"
                ),
                Some(_) => assert!(
                    matches!(
                        error,
                        StageAuthoringError::Layer(sdf::AuthoringError::Spec(sdf::SpecError::FieldType { .. }))
                    ),
                    "{kind}: {error:?}"
                ),
            }
            assert!(
                !stage
                    .layer(&session_id)?
                    .expect("session layer")
                    .try_borrow()?
                    .data()
                    .has_spec(&sdf::path("/A.x")?),
                "{kind}: no spec is stamped"
            );
        }
        Ok(())
    }

    #[test]
    fn create_ignores_empty() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        let attr = stage.create_attribute("/Sun.inputs:intensity", "")?;
        assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::FLOAT));
        Ok(())
    }

    #[test]
    fn create_rejects_empty() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let error = stage
            .create_attribute("/A.x", "")
            .expect_err("a new attribute needs a type");
        assert!(matches!(
            error,
            StageAuthoringError::ValueType(sdf::ValueTypeError::Empty)
        ));
        assert!(!root_has_spec(&stage, "/A.x"));
        Ok(())
    }

    /// An attribute whose `timeSamples` field is a whole-field block.
    fn field_blocked() -> Result<(Stage, Attribute)> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?
                .expect("root spec")
                .set("timeSamples", vt::Value::ValueBlock);
            Ok(())
        })?;
        Ok((stage, attr))
    }

    #[test]
    fn retype_over_field_block() -> Result<()> {
        let (stage, attr) = field_blocked()?;
        attr.set_type_name(sdf::ValueTypeName::DOUBLE)?;
        assert_eq!(root_field(&stage, "/A.x", "timeSamples"), Some(vt::Value::ValueBlock));
        Ok(())
    }

    #[test]
    fn set_over_field_block() -> Result<()> {
        let (stage, attr) = field_blocked()?;
        attr.set_at(1.0_f32, TimeCode::new(1.0))?;
        assert_eq!(
            root_field(&stage, "/A.x", "timeSamples"),
            Some(vt::Value::TimeSamples(vec![(1.0, vt::Value::Float(1.0))]))
        );
        Ok(())
    }

    #[test]
    fn clear_at_field_block() -> Result<()> {
        let (stage, attr) = field_blocked()?;
        attr.clear_at(TimeCode::new(1.0))?;
        assert_eq!(root_field(&stage, "/A.x", "timeSamples"), Some(vt::Value::ValueBlock));
        Ok(())
    }

    #[test]
    fn update_metadata_uses_plan() -> Result<()> {
        let (_dir, stage) = stack("", "", "custom double x")?;
        stage
            .attribute("/A.x")?
            .update_metadata("documentation", |_| Some(vt::Value::String("doc".into())))?;
        assert_eq!(
            root_field(&stage, "/A.x", "typeName"),
            Some(vt::Value::Token(tf::Token::from("double")))
        );
        assert_eq!(root_field(&stage, "/A.x", "custom"), Some(vt::Value::Bool(true)));
        Ok(())
    }

    #[test]
    fn remove_connection_uses_plan() -> Result<()> {
        let (_dir, stage) = stack("", "", "custom double x.connect = </A.y>")?;
        assert!(stage.attribute("/A.x")?.remove_connection("/A.y")?);
        assert_eq!(
            root_field(&stage, "/A.x", "typeName"),
            Some(vt::Value::Token(tf::Token::from("double"))),
            "the sublayer's declaration carries the delete opinion"
        );
        assert_eq!(root_field(&stage, "/A.x", "custom"), Some(vt::Value::Bool(true)));
        assert_eq!(stage.attribute("/A.x")?.connections()?, vec![]);

        let (_dir, stage) = stack("", "rel x", "custom double x.connect = </A.y>")?;
        let error = stage
            .attribute("/A.x")?
            .remove_connection("/A.y")
            .expect_err("a relationship is at the path");
        assert!(matches!(error, StageAuthoringError::SpecKindMismatch { .. }));
        Ok(())
    }

    #[test]
    fn value_type_error_normalized() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        let error = attr.set(tf::Token::from("x")).expect_err("mismatch");
        assert!(matches!(error, StageAuthoringError::ValueType(_)), "{error:?}");

        root_edit(&stage, |e| {
            e.attribute_mut("/A.x")?.expect("root spec").erase("typeName");
            Ok(())
        })?;
        let error = attr.set(vt::Value::ValueBlock).expect_err("missing local type");
        assert!(matches!(error, StageAuthoringError::ValueType(_)), "{error:?}");
        Ok(())
    }

    #[test]
    fn clear_connections_no_spec() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage.attribute("/Sun.inputs:intensity")?.clear_connections()?;
        assert!(!root_has_spec(&stage, "/Sun.inputs:intensity"));
        Ok(())
    }

    #[test]
    fn clear_targets() -> Result<()> {
        let (_dir, stage) = stack("", "rel r = [</B>]", "rel r = [</C>]")?;
        let rel = stage.relationship("/A.r")?;
        assert_eq!(
            rel.targets()?,
            vec![sdf::path("/B")?],
            "the explicit root list blocks the sublayer"
        );
        rel.clear_targets()?;
        assert_eq!(
            rel.targets()?,
            vec![sdf::path("/C")?],
            "the sublayer's targets compose again"
        );
        assert!(root_has_spec(&stage, "/A.r"));
        rel.block_targets()?;
        assert_eq!(rel.targets()?, vec![], "an explicit empty list blocks again");
        Ok(())
    }

    #[test]
    fn clear_targets_no_spec() -> Result<()> {
        let stage = schema_stage()?;
        stage.define_prim("/Sun")?.set_type_name("DistantLight")?;
        stage
            .relationship("/Sun.collection:lightLink:includes")?
            .clear_targets()?;
        assert!(!root_has_spec(&stage, "/Sun.collection:lightLink:includes"));
        Ok(())
    }

    #[test]
    fn clear_existing_wrong_kind() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        stage.create_relationship("/A.r")?;
        let error = stage
            .attribute("/A.r")?
            .clear()
            .expect_err("a relationship is at the path");
        assert!(matches!(error, StageAuthoringError::SpecKindMismatch { .. }));
        Ok(())
    }

    #[test]
    fn reserved_field_rejected() -> Result<()> {
        let stage = stage()?;
        stage.define_prim("/A")?;
        let attr = stage.create_attribute("/A.x", sdf::ValueTypeName::FLOAT)?;
        for key in [
            "default",
            "timeSamples",
            "typeName",
            "connectionPaths",
            "variability",
            "custom",
        ] {
            let reserved = |error: StageAuthoringError| {
                assert!(
                    matches!(error, StageAuthoringError::ReservedField { field } if field == key),
                    "{key}: {error:?}"
                );
            };
            reserved(attr.set_metadata(key, 1.0_f32).expect_err(key));
            reserved(attr.update_metadata(key, |_| None).expect_err(key));
            reserved(attr.clear_metadata(key).expect_err(key));
        }
        let rel = stage.create_relationship("/A.r")?;
        for key in ["targetPaths", "variability", "custom"] {
            let error = rel.set_metadata(key, true).expect_err(key);
            assert!(
                matches!(error, StageAuthoringError::ReservedField { field } if field == key),
                "{key}: {error:?}"
            );
        }
        // An ordinary field still goes through.
        attr.set_metadata("documentation", vt::Value::String("doc".into()))?;
        Ok(())
    }

    // Path-expression normalization for the edit target.

    /// The reference fixture with the edit target on the referenced layer,
    /// where `/World/MyPrim` maps to `/Source`.
    fn referenced_target() -> Result<(Stage, String)> {
        let stage = Stage::open(concat!(env!("CARGO_MANIFEST_DIR"), "/fixtures/ref_external.usda"))?;
        let target = stage.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
        let layer_id = target.layer_identifier().to_string();
        stage.set_edit_target(target)?;
        Ok((stage, layer_id))
    }

    fn expr_field(stage: &Stage, layer_id: &str, path: &str, field: &str) -> String {
        layer_field(&live_layer(stage, layer_id), path, field)
            .expect("field authored")
            .try_as_path_expression()
            .expect("a path expression")
            .to_string()
    }

    #[test]
    fn path_expr_arc_target() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage
            .create_attribute("/World/MyPrim.expr", sdf::ValueTypeName::PATH_EXPRESSION)?
            .set(vt::Value::PathExpression(sdf::PathExpression::parse("Child")))?;
        assert_eq!(
            expr_field(&stage, &layer_id, "/Source.expr", "default"),
            "/Source/Child"
        );
        // The absolute form is anchored in stage namespace, then mapped.
        stage
            .attribute("/World/MyPrim.expr")?
            .set(vt::Value::PathExpression(sdf::PathExpression::parse(
                "/World/MyPrim/Child//",
            )))?;
        assert_eq!(
            expr_field(&stage, &layer_id, "/Source.expr", "default"),
            "/Source/Child//"
        );
        Ok(())
    }

    #[test]
    fn path_expr_variant_target() -> Result<()> {
        let stage = stage()?;
        let root = stage.edit_target().layer_identifier().to_string();
        stage.define_prim("/Prim")?;
        stage.set_edit_target(EditTarget::for_local_direct_variant(
            root.clone(),
            sdf::path("/Prim{set=sel}")?,
        )?)?;
        let attr = stage.create_attribute("/Prim.expr", sdf::ValueTypeName::PATH_EXPRESSION)?;
        // Select the variant so the attribute composes. The anchor is the
        // stage-namespace prim; the mapping then moves the pattern into the
        // variant's namespace, where the spec itself lives.
        root_edit(&stage, |e| {
            let mut prim = e.prim_mut("/Prim")?.expect("the prim spec");
            prim.set(
                sdf::FieldKey::VariantSetNames.as_str(),
                vt::Value::StringListOp(sdf::StringListOp::prepended(["set".to_owned()])),
            );
            prim.set_variant_selection("set", "sel")?;
            Ok(())
        })?;
        attr.set(vt::Value::PathExpression(sdf::PathExpression::parse("Child")))?;
        assert_eq!(
            expr_field(&stage, &root, "/Prim{set=sel}.expr", "default"),
            "/Prim{set=sel}Child"
        );
        Ok(())
    }

    #[test]
    fn path_expr_vec() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage
            .create_attribute("/World/MyPrim.exprs", sdf::ValueTypeName::PATH_EXPRESSION_ARRAY)?
            .set(vt::Value::PathExpressionVec(
                vec![
                    sdf::PathExpression::parse("Child"),
                    sdf::PathExpression::parse("/World/MyPrim"),
                ]
                .into(),
            ))?;
        let exprs = layer_field(&live_layer(&stage, &layer_id), "/Source.exprs", "default")
            .expect("authored")
            .try_as_path_expression_vec()
            .expect("an expression array");
        let spelled: Vec<String> = exprs.iter().map(ToString::to_string).collect();
        assert_eq!(spelled, ["/Source/Child", "/Source"]);
        Ok(())
    }

    #[test]
    fn path_expr_metadata() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage.prim("/World/MyPrim")?.set_metadata(
            "customExpr",
            vt::Value::PathExpression(sdf::PathExpression::parse("Child")),
        )?;
        assert_eq!(expr_field(&stage, &layer_id, "/Source", "customExpr"), "/Source/Child");

        stage.create_relationship("/World/MyPrim.rel")?.set_metadata(
            "customExpr",
            vt::Value::PathExpression(sdf::PathExpression::parse("Child")),
        )?;
        assert_eq!(
            expr_field(&stage, &layer_id, "/Source.rel", "customExpr"),
            "/Source/Child"
        );

        stage
            .create_attribute("/World/MyPrim.x", sdf::ValueTypeName::FLOAT)?
            .set_metadata(
                "customExpr",
                vt::Value::PathExpression(sdf::PathExpression::parse("Child")),
            )?;
        assert_eq!(
            expr_field(&stage, &layer_id, "/Source.x", "customExpr"),
            "/Source/Child"
        );
        Ok(())
    }

    /// A path expression authors straight through `set`, and is anchored to
    /// the edit target like any other path-expression opinion.
    #[test]
    fn set_path_expression() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage
            .create_attribute("/World/MyPrim.expr", sdf::ValueTypeName::PATH_EXPRESSION)?
            .set(sdf::PathExpression::parse("Child"))?;
        assert_eq!(
            expr_field(&stage, &layer_id, "/Source.expr", "default"),
            "/Source/Child"
        );
        Ok(())
    }

    #[test]
    fn path_expr_nested_dict() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage.prim("/World/MyPrim")?.set_metadata(
            "customData",
            vt::Value::Dictionary(vt::Dictionary::from([(
                "expr".to_string(),
                vt::Value::PathExpression(sdf::PathExpression::parse("Child")),
            )])),
        )?;
        let dict = layer_field(&live_layer(&stage, &layer_id), "/Source", "customData").expect("authored");
        let entries = dict.try_as_dictionary().expect("a dictionary");
        let expr = entries["expr"]
            .clone()
            .try_as_path_expression()
            .expect("a path expression");
        assert_eq!(expr.to_string(), "/Source/Child");
        Ok(())
    }

    #[test]
    fn path_expr_time_samples() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage
            .create_attribute("/World/MyPrim.expr", sdf::ValueTypeName::PATH_EXPRESSION)?
            .set_at(
                vt::Value::PathExpression(sdf::PathExpression::parse("Child")),
                TimeCode::new(1.0),
            )?;
        let samples = layer_field(&live_layer(&stage, &layer_id), "/Source.expr", "timeSamples").expect("authored");
        let samples = samples.try_as_time_samples().expect("a sample map");
        let expr = samples[0]
            .1
            .clone()
            .try_as_path_expression()
            .expect("a path expression");
        assert_eq!(expr.to_string(), "/Source/Child");
        Ok(())
    }

    #[test]
    fn path_expr_named_ref() -> Result<()> {
        let (stage, layer_id) = referenced_target()?;
        stage
            .create_attribute("/World/MyPrim.expr", sdf::ValueTypeName::PATH_EXPRESSION)?
            .set(vt::Value::PathExpression(sdf::PathExpression::parse("%:lights Child")))?;
        assert_eq!(
            expr_field(&stage, &layer_id, "/Source.expr", "default"),
            "%:lights /Source/Child",
            "a named reference keeps its empty path"
        );
        Ok(())
    }

    /// A [`scene`] whose root only sublayers `layers`, strongest first.
    fn layered(layers: &[(&str, &str)]) -> Result<(tempfile::TempDir, Stage)> {
        let subs: Vec<String> = layers.iter().map(|(name, _)| format!("@{name}@")).collect();
        let root = format!("(\n    subLayers = [{}]\n)", subs.join(", "));
        let mut files = vec![("root.usda", root.as_str())];
        files.extend_from_slice(layers);
        scene(&files)
    }

    const SUN_FLOAT: &str = "def DistantLight \"Sun\"\n{\n    float inputs:intensity = 3\n}";
    const SUN_DOUBLE: &str = "over \"Sun\"\n{\n    double inputs:intensity = 2\n}";

    /// At the default time a typed read passes over a stronger opinion of a
    /// kind it does not accept and takes the weaker one it does, as C++
    /// `UsdAttribute::Get<float>` does (confirmed in OpenUSD 26.08). The raw
    /// read still takes the strongest opinion.
    #[test]
    fn typed_skips_mismatch() -> Result<()> {
        let (_dir, stage) = layered(&[("strong.usda", SUN_DOUBLE), ("weak.usda", SUN_FLOAT)])?;
        let attr = stage.attribute("/Sun.inputs:intensity")?;

        assert_eq!(attr.get::<f32>()?, Some(3.0));
        assert_eq!(attr.get::<f64>()?, Some(2.0));
        assert_eq!(attr.get::<vt::Value>()?, Some(vt::Value::Double(2.0)));
        assert_eq!(AttributeQuery::new(&attr).get::<f32>()?, Some(3.0));
        Ok(())
    }

    /// With no opinion of an accepted kind the fallback answers, and a fallback
    /// of another kind reads as no value. A block reached after a skipped
    /// opinion ends the walk at the fallback (confirmed in OpenUSD 26.08).
    #[test]
    fn typed_falls_back() -> Result<()> {
        let sun = "def DistantLight \"Sun\"\n{\n}";
        let (_dir, stage) = layered(&[("strong.usda", SUN_DOUBLE), ("weak.usda", sun)])?;
        let attr = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(attr.get::<f32>()?, Some(50000.0));
        assert_eq!(attr.get::<i32>()?, None);

        let blocked = "over \"Sun\"\n{\n    float inputs:intensity = None\n}";
        let (_dir, stage) = layered(&[
            ("strong.usda", SUN_DOUBLE),
            ("blocked.usda", blocked),
            ("weak.usda", SUN_FLOAT),
        ])?;
        let attr = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(attr.get::<f32>()?, Some(50000.0));
        Ok(())
    }

    /// At a numeric time the strongest source answers whatever its kind, and a
    /// kind the type does not accept reads as no value with no retry, as C++'s
    /// typed store fails after an untyped pick. That differs from the default
    /// time on purpose. The fallback, where nothing is authored, is typed too.
    #[test]
    fn typed_numeric_no_retry() -> Result<()> {
        let at = TimeCode::new(1.0);
        let samples = |ty: &str, value: &str| {
            format!("over \"Sun\"\n{{\n    {ty} inputs:intensity.timeSamples = {{ 1: {value} }}\n}}")
        };
        let (_dir, stage) = layered(&[
            ("strong.usda", &samples("double", "2")),
            (
                "weak.usda",
                "def DistantLight \"Sun\"\n{\n    float inputs:intensity.timeSamples = { 1: 3 }\n}",
            ),
        ])?;
        let attr = stage.attribute("/Sun.inputs:intensity")?;
        let query = AttributeQuery::new(&attr);
        assert_eq!(attr.get_at::<f32>(at)?, None);
        assert_eq!(attr.get_at::<f64>(at)?, Some(2.0));
        assert_eq!(query.get_at::<f32>(at)?, None);
        assert_eq!(query.get_at::<f64>(at)?, Some(2.0));

        let (_dir, stage) = layered(&[("strong.usda", SUN_DOUBLE), ("weak.usda", SUN_FLOAT)])?;
        let attr = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(attr.get_at::<f32>(at)?, None, "the double default answers the time");
        assert_eq!(attr.get::<f32>()?, Some(3.0), "the default time skips it");
        assert_eq!(AttributeQuery::new(&attr).get_at::<f32>(at)?, None);

        let (_dir, stage) = layered(&[("weak.usda", "def DistantLight \"Sun\"\n{\n}")])?;
        let attr = stage.attribute("/Sun.inputs:intensity")?;
        assert_eq!(attr.get_at::<f32>(at)?, Some(50000.0));
        assert_eq!(attr.get_at::<i32>(at)?, None);
        assert_eq!(AttributeQuery::new(&attr).get_at::<i32>(at)?, None);
        Ok(())
    }

    /// A token enum given a token it does not spell accepts the kind, so the
    /// failed conversion is an error, as C++ `Get<TfToken>` would succeed.
    #[test]
    fn unknown_token_errors() -> Result<()> {
        let stage = stage()?;
        stage
            .create_attribute("/P.rule", "token")?
            .set(tf::Token::from("bogus"))?;
        assert!(stage.attribute("/P.rule")?.get::<ExpansionRule>().is_err());
        Ok(())
    }

    /// Once a path expression is composing, a weaker `string` or `token` is its
    /// input, which the composer turns into an expression. The typed read
    /// keeps it rather than passing it over for its kind.
    #[test]
    fn open_expr_over_string() -> Result<()> {
        for weak in ["string e = \"/Target\"", "token e = \"/Target\""] {
            let (_dir, stage) = layered(&[
                ("strong.usda", "def \"P\"\n{\n    pathExpression e = \"/A %_\"\n}"),
                ("weak.usda", &format!("def \"P\"\n{{\n    {weak}\n}}")),
            ])?;
            let attr = stage.attribute("/P.e")?;
            let untyped = attr.get::<vt::Value>()?.expect("the expression composes");
            let typed = attr.get::<sdf::PathExpression>()?.expect("the expression composes");
            assert_eq!(vt::Value::PathExpression(typed.clone()), untyped, "{weak}");
            assert!(typed.to_string().contains("/Target"), "{weak}: {typed}");
        }
        Ok(())
    }

    /// The value a typed read returns is finalized at the site of the opinion
    /// that won, never a skipped one: a relative `asset` resolves against the
    /// referenced layer that authored it, with or without a stronger opinion
    /// of another kind passed over.
    #[test]
    fn typed_asset_anchor() -> Result<()> {
        for strong in ["", "double tex = 1"] {
            let root = format!("def \"M\" (\n    references = @./sub/ref.usda@</Src>\n)\n{{\n    {strong}\n}}");
            let (_dir, stage) = scene(&[
                ("root.usda", &root),
                ("sub/ref.usda", "def \"Src\"\n{\n    asset tex = @./tex.png@\n}"),
                ("sub/tex.png", ""),
            ])?;
            let asset = stage
                .attribute("/M.tex")?
                .get::<sdf::AssetPath>()?
                .expect("tex resolves");
            let resolved = asset.resolved_path().expect("tex.png exists");
            assert!(FsPath::new(resolved).ends_with("sub/tex.png"), "{strong:?}: {resolved}");
        }
        Ok(())
    }

    /// An asset expression in the winning opinion is evaluated with the
    /// stage's expression variables, with or without a stronger opinion of
    /// another kind passed over.
    #[test]
    fn typed_asset_expr() -> Result<()> {
        for strong in ["", "double tex = 1"] {
            let root = format!(
                "(\n    expressionVariables = {{\n        string DIR = \"textures\"\n    }}\n    subLayers = [@weak.usda@]\n)\ndef \"M\"\n{{\n    {strong}\n}}"
            );
            let (_dir, stage) = scene(&[
                ("root.usda", &root),
                ("weak.usda", "def \"M\"\n{\n    asset tex = @`\"${DIR}/tex.png\"`@\n}"),
            ])?;
            let asset = stage
                .attribute("/M.tex")?
                .get::<sdf::AssetPath>()?
                .expect("tex resolves");
            assert_eq!(asset.evaluated_path(), Some("textures/tex.png"), "{strong:?}");
        }
        Ok(())
    }

    /// A `timecode` reads through the layer offset of the sublayer that
    /// authored it, with or without a stronger opinion of another kind passed
    /// over.
    #[test]
    fn typed_timecode_offset() -> Result<()> {
        for strong in ["", "double t = 1"] {
            let root = format!(
                "(\n    subLayers = [@weak.usda@ (offset = 10; scale = 2)]\n)\ndef \"P\"\n{{\n    {strong}\n}}"
            );
            let (_dir, stage) = scene(&[
                ("root.usda", &root),
                ("weak.usda", "def \"P\"\n{\n    timecode t = 5\n}"),
            ])?;
            assert_eq!(
                stage.attribute("/P.t")?.get::<sdf::TimeCode>()?,
                Some(sdf::TimeCode(20.0)),
                "{strong:?}"
            );
        }
        Ok(())
    }

    /// A downstream value type that records every value its conversion sees.
    #[derive(Debug)]
    struct Recorded;

    thread_local! {
        static SEEN: RefCell<Vec<vt::Value>> = const { RefCell::new(Vec::new()) };
    }

    impl TryFrom<vt::Value> for Recorded {
        type Error = NotALength;

        fn try_from(value: vt::Value) -> std::result::Result<Self, Self::Error> {
            SEEN.with(|seen| seen.borrow_mut().push(value));
            Ok(Recorded)
        }
    }

    impl vt::FromValue for Recorded {
        fn accepts_kind(kind: vt::ValueKind) -> bool {
            kind == vt::ValueKind::AssetPath
        }
    }

    /// Choosing the opinion asks only the kind, so the converter runs once, on
    /// the finalized value that won, and never on the skipped one or a stand-in.
    #[test]
    fn converter_sees_finalized() -> Result<()> {
        let (_dir, stage) = scene(&[
            (
                "root.usda",
                "(
    subLayers = [@weak.usda@]
)
def \"M\"
{
    double tex = 1
}",
            ),
            (
                "weak.usda",
                "def \"M\"
{
    asset tex = @./tex.png@
}",
            ),
            ("tex.png", ""),
        ])?;
        let attr = stage.attribute("/M.tex")?;

        SEEN.with(|seen| seen.borrow_mut().clear());
        attr.get::<Recorded>()?.expect("the type accepts the asset's kind");
        let seen = SEEN.with(|seen| seen.take());
        let finalized = attr.get::<vt::Value>()?;
        assert_eq!(seen.len(), 1, "one conversion: {seen:?}");
        let asset = seen[0].clone().try_as_asset_path().expect("the winning asset");
        assert!(asset.resolved_path().is_some(), "resolved before conversion: {asset:?}");
        assert_ne!(
            finalized,
            Some(seen[0].clone()),
            "the raw read keeps the stronger double"
        );
        Ok(())
    }

    /// The file name of the layer `identifier` names.
    fn file_name(identifier: &str) -> &str {
        FsPath::new(identifier)
            .file_name()
            .and_then(|name| name.to_str())
            .expect("a layer on disk")
    }

    /// Aim the stage's edit target at the layer whose file is `name`.
    fn target_layer(stage: &Stage, name: &str) -> Result<()> {
        let identifier = stage
            .layer_identifiers()
            .into_iter()
            .find(|id| file_name(id) == name)
            .expect("the layer is on the stage");
        Ok(stage.set_edit_target(EditTarget::for_layer(identifier))?)
    }

    /// The layer file and spec path of the site that shadows `/P.x`, if one
    /// does.
    fn shadow(stage: &Stage) -> Result<Option<String>> {
        let site = stage.attribute("/P.x")?.shadowing_opinion()?;
        Ok(site.map(|site| format!("{}{}", file_name(site.layer.identifier()), site.path)))
    }

    const P_DECLARED: &str = "def \"P\"\n{\n    custom double x\n}";
    const P_VALUE: &str = "over \"P\"\n{\n    custom double x = 1\n}";

    /// A default in a stronger sublayer shadows a write to a weaker one, and
    /// a default in a weaker sublayer shadows nothing.
    #[test]
    fn shadowed_by_stronger_layer() -> Result<()> {
        let (_dir, stage) = layered(&[("strong.usda", P_VALUE), ("weak.usda", P_DECLARED)])?;
        target_layer(&stage, "weak.usda")?;
        assert_eq!(shadow(&stage)?.as_deref(), Some("strong.usda/P.x"));

        let (_dir, stage) = layered(&[("strong.usda", P_DECLARED), ("weak.usda", P_VALUE)])?;
        target_layer(&stage, "strong.usda")?;
        assert_eq!(shadow(&stage)?, None);
        Ok(())
    }

    /// With no value anywhere, or only a stronger declaration, a write at the
    /// edit target is the one that answers.
    #[test]
    fn declaration_shadows_nothing() -> Result<()> {
        let (_dir, stage) = layered(&[("strong.usda", "over \"P\"\n{\n}"), ("weak.usda", P_DECLARED)])?;
        target_layer(&stage, "weak.usda")?;
        assert_eq!(shadow(&stage)?, None);

        let declared = "over \"P\"\n{\n    custom double x\n}";
        let (_dir, stage) = layered(&[("strong.usda", declared), ("weak.usda", P_DECLARED)])?;
        target_layer(&stage, "weak.usda")?;
        assert_eq!(shadow(&stage)?, None);
        Ok(())
    }

    /// A target on a reference that holds no spec for the prim yet is still a
    /// site of it, beneath the prim's own opinions.
    #[test]
    fn shadow_at_specless_arc_site() -> Result<()> {
        let referenced = ("ref.usda", "def \"R\"\n{\n}");
        let child = |decl: &str| {
            format!(
                "def \"P\" (\n    references = @ref.usda@</R>\n)\n{{\n    def \"Child\"\n    {{\n        {decl}\n    }}\n}}"
            )
        };
        for (decl, expected) in [
            ("custom double x", None),
            ("custom double x = 1", Some("root.usda/P/Child.x")),
        ] {
            let (_dir, stage) = scene(&[("root.usda", child(decl).as_str()), referenced])?;
            stage.set_edit_target(stage.edit_target_for_node(&sdf::Path::new("/P")?, EditTargetArc::Reference)?)?;
            let site = stage.attribute("/P/Child.x")?.shadowing_opinion()?;
            let named = site.map(|site| format!("{}{}", file_name(site.layer.identifier()), site.path));
            assert_eq!(named.as_deref(), expected, "declared as {decl:?}");
        }
        Ok(())
    }

    /// A grandchild of a prim with a reference composes through it too,
    /// though the reference holds no spec for the grandchild's parent either.
    #[test]
    fn shadow_below_specless_arc_site() -> Result<()> {
        let referenced = (
            "ref.usda",
            "def \"R\"
{
}",
        );
        let grand = |decl: &str| {
            format!(
                "def \"P\" (
    references = @ref.usda@</R>
)
{{
    def \"Child\"
    {{
        def \"Grand\"
        {{
            {decl}
        }}
    }}
}}"
            )
        };
        for (decl, expected) in [
            ("custom double x", None),
            ("custom double x = 1", Some("root.usda/P/Child/Grand.x")),
        ] {
            let (_dir, stage) = scene(&[("root.usda", grand(decl).as_str()), referenced])?;
            stage.set_edit_target(stage.edit_target_for_node(&sdf::Path::new("/P")?, EditTargetArc::Reference)?)?;
            let site = stage.attribute("/P/Child/Grand.x")?.shadowing_opinion()?;
            let named = site.map(|site| format!("{}{}", file_name(site.layer.identifier()), site.path));
            assert_eq!(named.as_deref(), expected, "declared as {decl:?}");
        }
        Ok(())
    }

    /// The same holds inside a prototype: an instance proxy's grandchild
    /// composes from the prototype, whose index erased the reference node
    /// for want of a spec, and a stronger inherit can shadow it.
    #[test]
    fn shadow_below_specless_prototype_site() -> Result<()> {
        let referenced = (
            "ref.usda",
            "def \"R\"
{
}",
        );
        let root = |decl: &str| {
            format!(
                "class \"Cls\"
{{
    def \"Child\"
    {{
        def \"Grand\"
        {{
            {decl}
        }}
    }}
}}
def \"P\" (
    instanceable = true
    inherits = </Cls>
    references = @ref.usda@</R>
)
{{
}}"
            )
        };
        for (decl, expected) in [
            ("custom double x", None),
            ("custom double x = 1", Some("root.usda/Cls/Child/Grand.x")),
        ] {
            let (_dir, stage) = scene(&[("root.usda", root(decl).as_str()), referenced])?;
            stage.set_edit_target(stage.edit_target_for_node(&sdf::Path::new("/P")?, EditTargetArc::Reference)?)?;
            let site = stage.attribute("/P/Child/Grand.x")?.shadowing_opinion()?;
            let named = site.map(|site| format!("{}{}", file_name(site.layer.identifier()), site.path));
            assert_eq!(named.as_deref(), expected, "declared as {decl:?}");
        }
        Ok(())
    }

    /// A blocked `timeSamples` field leaves a default to answer and
    /// withholds a sample authored beneath it.
    #[test]
    fn samples_block_shadows_samples() -> Result<()> {
        let declared = "over \"P\"\n{\n    custom double x\n}";
        let (_dir, stage) = layered(&[("strong.usda", declared), ("weak.usda", P_DECLARED)])?;
        let path = sdf::Path::new("/P.x")?;
        let strong = stage
            .layer_identifiers()
            .into_iter()
            .find(|id| file_name(id) == "strong.usda")
            .expect("the layer is on the stage");
        stage.layer(&strong)?.expect("the layer is live").edit(|edit| {
            edit.attribute_mut(&path)?
                .expect("the attribute spec is on the layer")
                .set(sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock);
            Ok(())
        })?;
        target_layer(&stage, "weak.usda")?;

        assert_eq!(shadow(&stage)?, None);
        let site = stage.attribute("/P.x")?.shadowing_opinion_at(TimeCode::new(1.0))?;
        assert_eq!(
            site.map(|site| file_name(site.layer.identifier()).to_string())
                .as_deref(),
            Some("strong.usda")
        );

        // The block is what a sample written beneath it meets.
        stage.attribute("/P.x")?.set_at(5.0_f64, TimeCode::new(1.0))?;
        assert_eq!(stage.attribute("/P.x")?.get_at::<f64>(TimeCode::new(1.0))?, None);
        Ok(())
    }

    /// A stronger clip set shadows a sample of an attribute its manifest
    /// declares, at a numeric time. It shadows neither a default nor an
    /// attribute the manifest leaves out.
    #[test]
    fn clips_shadow_samples() -> Result<()> {
        let clipped = "over \"P\" (\n    clips = {\n        dictionary default = {\n            \
                       asset[] assetPaths = [@./clip.usda@]\n            string primPath = \"/P\"\n            \
                       double2[] active = [(0, 0)]\n        }\n    }\n)\n{\n}";
        let (_dir, stage) = scene(&[
            ("root.usda", "(\n    subLayers = [@strong.usda@, @weak.usda@]\n)"),
            ("strong.usda", clipped),
            ("weak.usda", "def \"P\"\n{\n    custom double x\n    custom double y\n}"),
            (
                "clip.usda",
                "def \"P\"\n{\n    double x.timeSamples = { 0: 1, 10: 2 }\n}",
            ),
        ])?;
        target_layer(&stage, "weak.usda")?;
        let time = TimeCode::new(5.0);

        let x = stage.attribute("/P.x")?;
        assert_eq!(x.shadowing_opinion()?, None);
        let site = x.shadowing_opinion_at(time)?.expect("the clips answer for x");
        assert_eq!(file_name(site.layer.identifier()), "strong.usda");
        assert_eq!(stage.attribute("/P.y")?.shadowing_opinion_at(time)?, None);

        // The clips are what a sample written beneath them meets.
        x.set_at(9.0_f64, time)?;
        assert_eq!(stage.attribute("/P.x")?.get_at::<f64>(time)?, Some(1.5));
        Ok(())
    }

    /// A prim outside the stage's population has nothing to be shadowed by.
    #[test]
    fn shadow_outside_population() -> Result<()> {
        let (_dir, stage) = layered(&[("strong.usda", P_VALUE), ("weak.usda", P_DECLARED)])?;
        target_layer(&stage, "weak.usda")?;
        assert_eq!(stage.attribute("/Missing.x")?.shadowing_opinion()?, None);
        Ok(())
    }

    /// A stronger block shadows a read at any time. Stronger time samples
    /// shadow a read at a numeric time and leave the default-time read alone.
    #[test]
    fn block_and_samples_shadow() -> Result<()> {
        let blocked = "over \"P\"\n{\n    custom double x = None\n}";
        let (_dir, stage) = layered(&[("strong.usda", blocked), ("weak.usda", P_DECLARED)])?;
        target_layer(&stage, "weak.usda")?;
        assert_eq!(shadow(&stage)?.as_deref(), Some("strong.usda/P.x"));
        assert!(
            stage
                .attribute("/P.x")?
                .shadowing_opinion_at(TimeCode::new(1.0))?
                .is_some()
        );

        let sampled = "over \"P\"\n{\n    custom double x.timeSamples = { 1: 2 }\n}";
        let (_dir, stage) = layered(&[("strong.usda", sampled), ("weak.usda", P_DECLARED)])?;
        target_layer(&stage, "weak.usda")?;
        assert_eq!(shadow(&stage)?, None);
        let site = stage.attribute("/P.x")?.shadowing_opinion_at(TimeCode::new(5.0))?;
        assert_eq!(
            site.map(|site| file_name(site.layer.identifier()).to_string())
                .as_deref(),
            Some("strong.usda")
        );
        Ok(())
    }

    /// The session layer is stronger than the root stack, so a root default
    /// shadows nothing written there.
    #[test]
    fn session_target_unshadowed() -> Result<()> {
        let (_dir, stage) = stack("", "custom double x = 1", "")?;
        stage.set_edit_target(stage.edit_target_session().expect("a session layer"))?;
        assert_eq!(stage.attribute("/A.x")?.shadowing_opinion()?, None);

        stage.set_edit_target(stage.edit_target_root())?;
        assert_eq!(stage.attribute("/A.x")?.shadowing_opinion()?, None);
        Ok(())
    }

    /// A target that writes into a referenced layer is weaker than the prim
    /// that references it.
    #[test]
    fn shadowed_through_reference() -> Result<()> {
        let referenced = ("ref.usda", "def \"R\"\n{\n    custom double x = 2\n}");
        let over = "def \"P\" (\n    references = @ref.usda@</R>\n)\n{\n    custom double x = 1\n}";
        let (_dir, stage) = scene(&[("root.usda", over), referenced])?;
        stage.set_edit_target(stage.edit_target_for_node(&sdf::Path::new("/P")?, EditTargetArc::Reference)?)?;
        assert_eq!(shadow(&stage)?.as_deref(), Some("root.usda/P.x"));

        let bare = "def \"P\" (\n    references = @ref.usda@</R>\n)\n{\n}";
        let (_dir, stage) = scene(&[("root.usda", bare), referenced])?;
        stage.set_edit_target(stage.edit_target_for_node(&sdf::Path::new("/P")?, EditTargetArc::Reference)?)?;
        assert_eq!(shadow(&stage)?, None);
        Ok(())
    }

    /// A target that writes into a variant is weaker than the prim's own
    /// opinion on the same layer.
    #[test]
    fn shadowed_through_variant() -> Result<()> {
        let prim = |own: &str| {
            format!(
                "def \"P\" (\n    variants = {{\n        string v = \"a\"\n    }}\n    prepend variantSets = \"v\"\n)\n\
                 {{\n    {own}\n    variantSet \"v\" = {{\n        \"a\" {{\n            custom double x = 2\n        }}\n    }}\n}}"
            )
        };
        for (own, expected) in [("custom double x = 1", Some("root.usda/P.x")), ("", None)] {
            let (_dir, stage) = scene(&[("root.usda", prim(own).as_str())])?;
            let root = stage.root_layer().identifier().to_string();
            stage.set_edit_target(EditTarget::for_local_direct_variant(root, "/P{v=a}")?)?;
            assert_eq!(shadow(&stage)?.as_deref(), expected, "own opinion: {own:?}");
        }
        Ok(())
    }

    /// The root layer is a site of every prim, one it holds no spec for
    /// included, so an override of a referenced child is never shadowed by
    /// the reference.
    #[test]
    fn local_override_unshadowed() -> Result<()> {
        let referenced = (
            "ref.usda",
            "def \"R\"\n{\n    def \"Child\"\n    {\n        custom double x = 2\n    }\n}",
        );
        let root = "def \"P\" (\n    references = @ref.usda@</R>\n)\n{\n}";
        let (_dir, stage) = scene(&[("root.usda", root), referenced])?;
        assert_eq!(stage.attribute("/P/Child.x")?.shadowing_opinion()?, None);
        Ok(())
    }

    /// A layer the prim does not compose from at the mapped path is no place
    /// to ask about.
    #[test]
    fn shadow_outside_composition() -> Result<()> {
        let referenced = ("ref.usda", "def \"R\"\n{\n    custom double x = 2\n}");
        let root = "def \"P\" (\n    references = @ref.usda@</R>\n)\n{\n}";
        let (_dir, stage) = scene(&[("root.usda", root), referenced])?;
        stage.attribute("/P.x")?.get::<f64>()?;
        target_layer(&stage, "ref.usda")?;

        let error = stage
            .attribute("/P.x")?
            .shadowing_opinion()
            .expect_err("ref.usda holds no /P");
        assert!(
            matches!(
                error,
                crate::Error::Authoring(StageAuthoringError::OutsideEditTarget { .. })
            ),
            "{error:?}"
        );
        Ok(())
    }

    #[test]
    fn doc_and_display_group() -> Result<()> {
        let stage = schema_stage()?;
        let attr = stage.define_prim("/P")?.create_attribute("radius", "float")?;
        assert_eq!(attr.doc()?, None);
        assert_eq!(attr.display_group()?, None);

        attr.set_doc("The radius.")?;
        attr.set_display_group("Shape:Size")?;
        assert_eq!(attr.doc()?.as_deref(), Some("The radius."));
        assert_eq!(attr.display_group()?.as_deref(), Some("Shape:Size"));

        attr.clear_doc()?;
        attr.clear_display_group()?;
        assert_eq!(attr.doc()?, None);
        assert_eq!(attr.display_group()?, None);
        Ok(())
    }

    /// A declaration's doc and display group read through a registry that
    /// carries them, under any authored opinion.
    #[test]
    fn declared_doc_and_display_group() -> Result<()> {
        const MANIFEST: &str = r#"#usda 1.0
def "Thing"
{
    uniform token schemaKind = "concreteTyped"
}
"#;
        const SCHEMATICS: &str = r#"#usda 1.0
class Thing "Thing" (
    documentation = "a thing"
)
{
    float radius = 1 (
        documentation = "the radius"
        displayGroup = "Shape"
    )
}
"#;
        let stage = Stage::builder()
            .schema_registry(SchemaRegistry::test_family(MANIFEST, SCHEMATICS))
            .in_memory("anon.usda")?;
        let prim = stage.define_typed_prim("/T", "Thing")?;
        assert_eq!(prim.doc()?.as_deref(), Some("a thing"));
        let radius = prim.attribute("radius");
        assert_eq!(radius.doc()?.as_deref(), Some("the radius"));
        assert_eq!(radius.display_group()?.as_deref(), Some("Shape"));

        radius.set_doc("mine")?;
        assert_eq!(radius.doc()?.as_deref(), Some("mine"));
        radius.clear_doc()?;
        assert_eq!(radius.doc()?.as_deref(), Some("the radius"));
        Ok(())
    }
    /// A connection authored through a reference arc's edit target lands in
    /// the referenced namespace, and one the mapping does not reach is
    /// refused.
    #[test]
    fn connections_through_reference() -> Result<()> {
        let (_dir, stage, child, target) = reference_scene("", "    float a\n    float b\n    float c\n")?;
        let attr = child.attribute("a");
        attr.set_connections(["/Child.b"])?;
        attr.add_connection("/Child.c")?;
        assert!(attr.remove_connection("/Child.c")?);
        let layer = stage.layer(target.layer_identifier())?.expect("the referenced layer");
        let op: sdf::PathListOp = authored(&layer, "/R.a", sdf::FieldKey::ConnectionPaths).expect("authored");
        assert_eq!(strings(op.explicit_items()), ["/R.b"]);
        let refused = attr.add_connection("/Elsewhere.x");
        assert!(
            matches!(refused, Err(StageAuthoringError::OutsideEditTarget { .. })),
            "{refused:?}"
        );
        Ok(())
    }

    /// A relative path expression a schema falls back on names paths beneath
    /// the prim that reads it.
    #[test]
    fn fallback_expression_anchored() -> Result<()> {
        static SITE: &usd::SchemaFamily<'_> = &usd::SchemaFamily::new(
            "site",
            &[usd::SchemaDecl::new("Widget", usd::SchemaKind::ConcreteTyped)
                .bases(&["Typed"])
                .properties(&[usd::PropertyDecl::attribute("rule", "pathExpression")
                    .fields(&[usd::Field::new("default", || {
                        sdf::PathExpression::parse("Child").into()
                    })])])],
        );
        let registry = usd::SchemaRegistry::builder().register(SITE).build()?;
        let stage = usd::Stage::builder().schema_registry(registry).in_memory("root.usda")?;
        stage.define_typed_prim("/M", "Widget")?;
        let rule = stage.attribute("/M.rule")?.get::<sdf::PathExpression>()?;
        assert_eq!(rule.expect("the fallback").to_string(), "/M/Child");
        Ok(())
    }
}
