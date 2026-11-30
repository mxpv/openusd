//! `primOrigin`: the USD prim a Hydra prim comes from, as
//! `UsdImagingDataSourcePrimOrigin` builds `HdPrimOriginSchema`.

use openusd::vt::Value;
use openusd::{sdf, tf};

use crate::hd::data_source::DataSource;
use crate::hd::data_source::retained::{container, value};
use crate::hd::tokens::prim_origin as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;

/// Contributes `primOrigin/scenePath`.
pub struct PrimOriginAdapter;

impl Adapter for PrimOriginAdapter {
    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::new(t::PRIM_ORIGIN)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != t::PRIM_ORIGIN {
            return None;
        }
        Some(container([(t::SCENE_PATH, value(Value::Path(scene_path(ctx))))]))
    }
}

/// The prim's path, relative to its prototype root when it lies inside a
/// USD prototype (`/__Prototype_1/MyXform/MySphere` gives
/// `MyXform/MySphere`, the root itself `.`), as UsdImaging's
/// `_ComputePrototypeRelativePath` does with `SdfPath::MakeRelativePath`.
fn scene_path(ctx: &PrimContext) -> sdf::Path {
    let path = ctx.path.clone();
    let Some(root) = path.root_prim() else {
        return path;
    };
    let is_prototype = ctx
        .stage
        .prim(&root)
        .ok()
        .and_then(|p| p.is_prototype().ok())
        .unwrap_or(false);
    if !is_prototype {
        return path;
    }
    path.make_relative(&root)
}
