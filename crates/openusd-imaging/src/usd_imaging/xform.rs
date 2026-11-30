//! The `xform` data of transformable prims: the local matrix at the index's
//! time and whether the stack resets, as UsdImaging's xform data source; and
//! UsdImaging's `geomXformVectors` (`UsdImagingGeomXformVectorsSchema`).

use std::rc::Rc;

use openusd::{tf, vt};
use openusd_schemas::geom::{self, RotationOrder, XformCommonAPI, XformQuery, Xformable};

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{DataSource, Sampled};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::xform as t;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::offsets;
use crate::usd_imaging::tokens::geom_xform_vectors as v;
use crate::usd_imaging::{Globals, PrimContext, is_a};

/// Contributes `xform` to every transformable prim whose ops have an effect.
pub struct XformAdapter;

impl Adapter for XformAdapter {
    /// `xform` on every `Xformable` (given only when its ops have an
    /// effect), and `geomXformVectors` where `xformOpOrder` is authored.
    fn names(&self, ctx: &PrimContext) -> Vec<tf::Token> {
        let xformable = ctx.prim().is_some_and(|p| is_a(&p, geom::tokens::XFORMABLE));
        if !xformable {
            return Vec::new();
        }
        let mut names = vec![tf::Token::new(t::XFORM)];
        if has_authored_xform(ctx) {
            names.push(tf::Token::new(v::GEOM_XFORM_VECTORS));
        }
        names
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        // Never flagged time-varying nor invalidated, as UsdImaging's.
        if name == v::GEOM_XFORM_VECTORS {
            return xform_vectors(ctx);
        }
        if name != t::XFORM {
            return None;
        }
        let query = query(ctx)?;
        let varying = query.transform_might_be_time_varying().unwrap_or(false);
        if varying {
            ctx.globals.flag_time_varying(&ctx.path, Locator::new([t::XFORM]));
        }
        let resets = query.resets_xform_stack();
        let matrix = DataSource::Sampled(Rc::new(LocalMatrix {
            query,
            varying,
            globals: ctx.globals.clone(),
        }));
        Some(container([(t::MATRIX, matrix), (t::RESET_XFORM_STACK, value(resets))]))
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if Xformable::affects_transform(name) {
            LocatorSet::from(Locator::new([t::XFORM]))
        } else {
            LocatorSet::new()
        }
    }
}

/// The local transform, read at the index's time plus an offset.
struct LocalMatrix {
    query: XformQuery,
    /// Whether the transform may vary over time.
    varying: bool,
    globals: Rc<Globals>,
}

impl Sampled for LocalMatrix {
    fn value(&self, offset: f32) -> Option<vt::Value> {
        self.query
            .local_transform(self.globals.time_at(offset))
            .ok()
            .map(vt::Value::Matrix4d)
    }

    /// The samples within the shutter, with its edges where no sample falls
    /// on them; `None` unless the transform may vary
    /// (`UsdImagingDataSourceXformMatrix::GetContributingSampleTimesForInterval`).
    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        if !self.varying {
            return None;
        }
        let now = self.globals.time().value();
        let (min, max) = (now + f64::from(start), now + f64::from(end));
        let mut times = self.query.time_samples_in(min..=max).ok()?;
        if times.first().is_none_or(|&t| t > min) {
            times.insert(0, min);
        }
        if times.last().is_some_and(|&t| t < max) {
            times.push(max);
        }
        Some(offsets(&times, now))
    }
}

/// The prim's transform query, where its ops have an effect.
fn query(ctx: &PrimContext) -> Option<XformQuery> {
    let query = XformQuery::for_prim(&ctx.prim()?).ok()?;
    query.transform_might_have_effect().then_some(query)
}

/// Whether the prim authors its `Xformable` schema attribute
/// (`xformOpOrder`), a value or not: a spec of it in some layer
/// (UsdImaging's `_HasAuthoredXform`, which asks `UsdProperty::IsAuthored`).
fn has_authored_xform(ctx: &PrimContext) -> bool {
    ctx.prim().is_some_and(|p| {
        p.attribute(geom::tokens::XFORM_OP_ORDER)
            .property_stack()
            .is_ok_and(|stack| !stack.is_empty())
    })
}

/// `geomXformVectors`: the transform read as `XformCommonAPI`'s vectors, by
/// accumulation, at the index's time, unsampled.
fn xform_vectors(ctx: &PrimContext) -> Option<DataSource> {
    if !has_authored_xform(ctx) {
        return None;
    }
    let vectors = XformCommonAPI::from_prim_unchecked(ctx.prim()?)
        .xform_vectors_by_accumulation(ctx.globals.time())
        .ok()?;
    Some(container([
        (v::TRANSLATION, value(vt::Value::Vec3d(vectors.translation))),
        (v::ROTATION, value(vt::Value::Vec3f(vectors.rotation))),
        (v::SCALE, value(vt::Value::Vec3f(vectors.scale))),
        (v::PIVOT, value(vt::Value::Vec3f(vectors.pivot))),
        (
            v::ROTATION_ORDER,
            value(vt::Value::Token(tf::Token::new(rotation_order(vectors.rotation_order)))),
        ),
    ]))
}

/// `TfEnum::GetName` of `UsdGeomXformCommonAPI::RotationOrder`.
fn rotation_order(order: RotationOrder) -> &'static str {
    match order {
        RotationOrder::XYZ => "RotationOrderXYZ",
        RotationOrder::XZY => "RotationOrderXZY",
        RotationOrder::YXZ => "RotationOrderYXZ",
        RotationOrder::YZX => "RotationOrderYZX",
        RotationOrder::ZXY => "RotationOrderZXY",
        RotationOrder::ZYX => "RotationOrderZYX",
    }
}
