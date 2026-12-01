//! The `camera` data of `Camera` prims, as UsdImaging's camera data source:
//! apertures and focal length scaled from tenths of a scene unit to scene
//! units (`GfCamera::APERTURE_UNIT`, `FOCAL_LENGTH_UNIT`), `shutter:*` and
//! `exposure:*` renamed, clipping planes as doubles, and
//! `linearExposureScale` computed as `UsdGeomCamera` does. As UsdImaging's,
//! `camera` lists the USD attribute names and answers both those and the
//! Hydra names.

use std::rc::Rc;

use openusd::{gf, tf, vt};
use openusd_schemas::geom;

use crate::hd::data_source::{Container, DataSource, Sampled, SampledHandle, merged_sample_times};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::camera as t;
use crate::hd::tokens::prim_type;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::{AttributeValue, MappedAttributeValue};
use crate::usd_imaging::{Globals, PrimContext};

/// The Hydra members named apart from the USD attribute they read; any
/// other member reads the attribute of its own name.
const RENAMED: &[(&str, &str)] = &[
    ("shutterOpen", "shutter:open"),
    ("shutterClose", "shutter:close"),
    ("exposureTime", "exposure:time"),
    ("exposureIso", "exposure:iso"),
    ("exposureFStop", "exposure:fStop"),
    ("exposureResponsivity", "exposure:responsivity"),
];

/// `UsdGeomCamera::GetSchemaAttributeNames(false)`: the names `camera`
/// lists, USD's own (`shutter:open`, not `shutterOpen`), as UsdImaging's
/// camera data source does.
const USD_NAMES: &[&str] = &[
    "projection",
    "horizontalAperture",
    "verticalAperture",
    "horizontalApertureOffset",
    "verticalApertureOffset",
    "focalLength",
    "clippingRange",
    "clippingPlanes",
    "fStop",
    "focusDistance",
    "stereoRole",
    "shutter:open",
    "shutter:close",
    "exposure",
    "exposure:iso",
    "exposure:time",
    "exposure:fStop",
    "exposure:responsivity",
];

/// The attributes `linearExposureScale` reads.
const EXPOSURE: &[&str] = &[
    "exposure",
    "exposure:time",
    "exposure:iso",
    "exposure:fStop",
    "exposure:responsivity",
];

/// The adapter of `Camera` prims.
pub struct CameraAdapter;

impl Adapter for CameraAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(prim_type::CAMERA)
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::CAMERA)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        (name == t::CAMERA).then(|| DataSource::Container(Rc::new(CameraData(ctx.clone()))))
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        let mut locators = LocatorSet::new();
        if !USD_NAMES.contains(&name) {
            return locators;
        }
        let member = RENAMED
            .iter()
            .find(|(_, usd)| *usd == name)
            .map_or(name, |(member, _)| member);
        locators.insert(Locator::new([t::CAMERA, member]));
        // `camera` lists the USD name, and answers it too.
        locators.insert(Locator::new([t::CAMERA, name]));
        if EXPOSURE.contains(&name) {
            locators.insert(Locator::new([t::CAMERA, t::LINEAR_EXPOSURE_SCALE]));
        }
        locators
    }
}

struct CameraData(PrimContext);

impl Container for CameraData {
    /// USD's attribute names, as UsdImaging lists them (its quirk: `get`
    /// answers the Hydra names, `shutterOpen` and `linearExposureScale`
    /// among them, and any attribute of the prim by its USD name).
    fn names(&self) -> Vec<tf::Token> {
        USD_NAMES.iter().map(|n| tf::Token::from(*n)).collect()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let prim = self.0.prim()?;
        let locator = Locator::new([t::CAMERA, name.as_str()]);
        if name == t::LINEAR_EXPOSURE_SCALE {
            // The inputs' own data sources, flagged at `linearExposureScale`,
            // tell whether it varies and give its sample times.
            let inputs = EXPOSURE
                .iter()
                .filter_map(|a| {
                    AttributeValue::data_source(prim.attribute(*a), &self.0, locator.clone())
                        .as_sampled()
                        .cloned()
                })
                .collect();
            return Some(DataSource::Sampled(Rc::new(LinearExposureScale {
                camera: geom::Camera::from_prim_unchecked(prim),
                inputs,
                globals: self.0.globals.clone(),
            })));
        }
        // The Hydra names that differ from USD's map to the attribute; any
        // other name is an attribute of the prim.
        let usd = RENAMED
            .iter()
            .find(|(m, _)| *m == name.as_str())
            .map_or(name.as_str(), |(_, usd)| usd);
        let attribute = prim.attribute(usd);
        if !attribute.is_defined().unwrap_or(false) {
            return None;
        }
        let source = match name.as_str() {
            "horizontalAperture" | "verticalAperture" | "horizontalApertureOffset" | "verticalApertureOffset" => {
                MappedAttributeValue::data_source(attribute, &self.0, locator, |v| scaled(v, gf::Camera::APERTURE_UNIT))
            }
            "focalLength" => MappedAttributeValue::data_source(attribute, &self.0, locator, |v| {
                scaled(v, gf::Camera::FOCAL_LENGTH_UNIT)
            }),
            "clippingPlanes" => MappedAttributeValue::data_source(attribute, &self.0, locator, planes_as_doubles),
            _ => AttributeValue::data_source(attribute, &self.0, locator),
        };
        Some(source)
    }
}

/// `UsdGeomCamera::ComputeLinearExposureScale`
/// (`_CameraLinearExposureScaleDataSource`).
struct LinearExposureScale {
    camera: geom::Camera,
    /// `exposure`, `exposure:time`, `exposure:iso`, `exposure:fStop` and
    /// `exposure:responsivity`.
    inputs: Vec<SampledHandle>,
    globals: Rc<Globals>,
}

impl Sampled for LinearExposureScale {
    fn value(&self, offset: f32) -> Option<vt::Value> {
        let scale = self.camera.linear_exposure_scale(self.globals.time_at(offset)).ok()?;
        Some(vt::Value::Float(scale))
    }

    /// The inputs' sample times merged
    /// (`HdGetMergedContributingSampleTimesForInterval`).
    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        merged_sample_times(&self.inputs, start, end)
    }
}

/// `value` times `unit`, narrowed to `float` as C++ narrows
/// `GfCamera::APERTURE_UNIT` and `FOCAL_LENGTH_UNIT`.
#[allow(clippy::cast_possible_truncation)] // The C++ units are `float`-narrowed too.
fn scaled(value: vt::Value, unit: f64) -> Option<vt::Value> {
    match value {
        vt::Value::Float(f) => Some(vt::Value::Float(f * unit as f32)),
        _ => None,
    }
}

fn planes_as_doubles(value: vt::Value) -> Option<vt::Value> {
    match value {
        vt::Value::Vec4fVec(v) => Some(vt::Value::Vec4dVec(
            v.iter()
                .map(|p| gf::Vec4d {
                    x: f64::from(p.x),
                    y: f64::from(p.y),
                    z: f64::from(p.z),
                    w: f64::from(p.w),
                })
                .collect(),
        )),
        other => Some(other),
    }
}
