//! The `light` and `material` data of lights, as UsdImaging's light API
//! adapter gives them.
//!
//! `light` names `filters` (the forwarded `light:filters` targets),
//! `isLight` and `materialSyncMode`, and answers any other parameter by name
//! as `UsdImagingPrimAdapter::LookupLightParamAttribute` does: Hydra's light
//! tokens read their `inputs:` attribute (`intensity` reads
//! `inputs:intensity`), any other name the attribute of that name
//! (`poleAxis`). The dome light adapters overlay `portals`, and
//! `DomeLight_1`'s `domeOffset` too ([`DOME`], [`DOME_1`]).
//!
//! `material` is the light's network: the light prim is its one node, by
//! its absolute path, feeding the terminal `light` (`stage/material.rs`).
//!
//! A light filter (a `LightFilter`, or a prim of a type derived from it) is
//! UsdImaging's light filter adapter: type `lightFilter`, and `material`,
//! its network with the filter prim as the one node feeding the terminal
//! `lightFilter`, identified by `lightFilter:shaderId`. It has no `light`
//! of its own (the light linking filter gives it one), and its collections
//! come from the collection adapter. It represents its descendants, as a
//! material does.

use std::collections::BTreeSet;
use std::rc::Rc;

use openusd::{gf, tf, usd, vt};
use openusd_schemas::lux::tokens as lux;

use crate::hd::data_source::retained::value;
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::light as t;
use crate::hd::tokens::{material, prim_type};
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::{Adapter, PopulationMode};
use crate::usd_imaging::attribute::{AttributeValue, forwarded_targets};
use crate::usd_imaging::material::networks;

/// Hydra's light parameter tokens, each read from the `inputs:` attribute of
/// its name by `LookupLightParamAttribute`.
const PARAMETERS: &[&str] = &[
    "angle",
    "color",
    "colorTemperature",
    "diffuse",
    "enableColorTemperature",
    "exposure",
    "height",
    "intensity",
    "length",
    "normalize",
    "radius",
    "specular",
    "texture:file",
    "texture:format",
    "width",
    "shaping:focus",
    "shaping:focusTint",
    "shaping:cone:angle",
    "shaping:cone:softness",
    "shaping:ies:file",
    "shaping:ies:angleScale",
    "shaping:ies:normalize",
    "shadow:enable",
    "shadow:color",
    "shadow:distance",
    "shadow:falloff",
    "shadow:falloffGamma",
];

/// The adapter of `LightAPI` (`UsdImagingLightAPIAdapter`), which every
/// UsdLux light applies: `light` and `material`, and the type `light`,
/// weaker than the prim type's own.
pub struct LightAdapter;

impl Adapter for LightAdapter {
    /// `light`, for a prim that applies the schema (single-apply, so never
    /// an instance of it) (`GetImagingSubprimType`).
    fn prim_type(&self, ctx: &PrimContext) -> tf::Token {
        if ctx.instance.is_some() {
            return tf::Token::default();
        }
        tf::Token::from(prim_type::LIGHT)
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(material::MATERIAL), tf::Token::from(t::LIGHT)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        match name.as_str() {
            t::LIGHT => Some(DataSource::Container(Rc::new(LightData(ctx.clone())))),
            material::MATERIAL => Some(networks(ctx, Some(material::LIGHT))),
            _ => None,
        }
    }

    /// As `UsdImagingLightAPIAdapter::InvalidateImagingSubprim`: `inputs:*`
    /// dirties `material` and `light`, `light:*` dirties `light`.
    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        let light = Locator::new([t::LIGHT]);
        if name.starts_with("inputs:") {
            return [Locator::new([material::MATERIAL]), light].into_iter().collect();
        }
        if name.starts_with("light:") {
            return light.into();
        }
        LocatorSet::new()
    }
}

/// A light's `light` data (`_LightDataSource`).
struct LightData(PrimContext);

impl Container for LightData {
    fn names(&self) -> Vec<tf::Token> {
        [t::FILTERS, t::IS_LIGHT, t::MATERIAL_SYNC_MODE]
            .map(tf::Token::from)
            .to_vec()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let prim = self.0.prim()?;
        match name.as_str() {
            t::FILTERS => Some(forwarded_targets(&prim.relationship(lux::LIGHT_FILTERS))),
            t::IS_LIGHT => Some(value(vt::Value::Bool(true))),
            t::MATERIAL_SYNC_MODE => {
                let attribute = prim.attribute(lux::LIGHT_MATERIAL_SYNC_MODE);
                attribute.is_defined().unwrap_or(false).then(|| {
                    AttributeValue::data_source(attribute, &self.0, Locator::new([t::LIGHT, t::MATERIAL_SYNC_MODE]))
                })
            }
            _ => lookup_light_param_attribute(&prim, name.as_str()).map(|attribute| {
                AttributeValue::data_source(attribute, &self.0, Locator::new([t::LIGHT, name.as_str()]))
            }),
        }
    }
}

/// The adapter of a dome light type (`UsdImagingDomeLightAdapter`,
/// `UsdImagingDomeLight_1Adapter`): type `domeLight`, and `light/portals`
/// (with `light/domeOffset` for `DomeLight_1`) over the light API's data.
pub struct DomeAdapter {
    /// Whether the type is `DomeLight_1`, which aligns with its `poleAxis`.
    offset: bool,
}

/// The adapter of `DomeLight` prims.
pub const DOME: DomeAdapter = DomeAdapter { offset: false };

/// The adapter of `DomeLight_1` prims.
pub const DOME_1: DomeAdapter = DomeAdapter { offset: true };

impl Adapter for DomeAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(prim_type::DOME_LIGHT)
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::LIGHT)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != t::LIGHT {
            return None;
        }
        Some(DataSource::Container(Rc::new(DomeData {
            prim: ctx.prim()?,
            offset: self.offset,
        })))
    }

    /// `portals` (and `DomeLight_1`'s `poleAxis`) dirty `light`.
    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if name == lux::PORTALS || (self.offset && name == lux::POLE_AXIS) {
            return Locator::new([t::LIGHT]).into();
        }
        LocatorSet::new()
    }
}

/// A dome light's own `light` members, each read when asked for
/// (`_PortalsDataSource`, `_LazyDomeOffsetDataSource`).
struct DomeData {
    prim: usd::Prim,
    /// Whether `domeOffset` is a member (`DomeLight_1`).
    offset: bool,
}

impl Container for DomeData {
    fn names(&self) -> Vec<tf::Token> {
        let mut names = Vec::new();
        if self.offset {
            names.push(tf::Token::from(t::DOME_OFFSET));
        }
        names.push(tf::Token::from(t::PORTALS));
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        match name.as_str() {
            t::PORTALS => Some(forwarded_targets(&self.prim.relationship(lux::PORTALS))),
            t::DOME_OFFSET if self.offset => Some(value(vt::Value::Matrix4d(dome_offset(&self.prim)))),
            _ => None,
        }
    }
}

/// The adapter of light filters (`UsdImagingLightFilterAdapter`).
pub struct LightFilterAdapter;

impl Adapter for LightFilterAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(prim_type::LIGHT_FILTER)
    }

    /// A light filter's shaders are its `material`, not prims.
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentsSelfAndDescendants
    }

    /// Any change to a descendant dirties the whole `material`
    /// (`UsdImagingLightFilterAdapter::InvalidateImagingSubprimFromDescendent`).
    fn invalidate_from_descendant(
        &self,
        _ancestor: &usd::Prim,
        _descendant: &usd::Prim,
        _properties: &BTreeSet<String>,
        _resync: bool,
    ) -> LocatorSet {
        Locator::new([material::MATERIAL]).into()
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(material::MATERIAL)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        (name == material::MATERIAL).then(|| networks(ctx, Some(material::LIGHT_FILTER)))
    }

    /// As `UsdImagingLightFilterAdapter::InvalidateImagingSubprim`: an
    /// `inputs:*` edit dirties the whole `material` (its node is named by
    /// the filter's path, so no single parameter is named).
    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if name.starts_with("inputs:") {
            return Locator::new([material::MATERIAL]).into();
        }
        LocatorSet::new()
    }
}

/// `UsdImagingPrimAdapter::LookupLightParamAttribute`: the attribute a light
/// parameter reads, if the prim has it.
fn lookup_light_param_attribute(prim: &usd::Prim, name: &str) -> Option<usd::Attribute> {
    let attribute = if PARAMETERS.contains(&name) {
        prim.attribute(format!("inputs:{name}"))
    } else {
        prim.attribute(name)
    };
    attribute.is_defined().unwrap_or(false).then_some(attribute)
}

/// `_GetDomeOffset`: the rotation aligning a `DomeLight_1` with its
/// `poleAxis`, a quarter turn about X for `Z` (or for `scene` on a `Z`-up
/// stage), else identity.
fn dome_offset(prim: &usd::Prim) -> gf::Mat4d {
    let pole = prim
        .attribute(lux::POLE_AXIS)
        .get::<vt::Value>()
        .ok()
        .flatten()
        .and_then(vt::Value::try_as_token);
    let z_up = match pole.as_ref().map(tf::Token::as_str) {
        Some("Z") => true,
        Some("scene") => matches!(
            prim.stage().stage_metadata("upAxis"),
            Ok(Some(vt::Value::Token(axis))) if axis == "Z"
        ),
        _ => false,
    };
    if !z_up {
        return gf::Mat4d::IDENTITY;
    }
    gf::Mat4d::from(gf::Rotation::new(gf::vec3d(1.0, 0.0, 0.0), 90.0))
}
