//! UsdImaging's model data: `model` (`UsdImagingModelSchema`, a model's
//! asset info) and `geomModel` (`UsdImagingGeomModelSchema`, `GeomModelAPI`'s
//! draw mode attributes).

use std::rc::Rc;

use openusd::sdf;
use openusd::tf;
use openusd::usd::{self, Object as _};
use openusd::vt;

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, DataSource, Overlay};
use crate::hd::locator::{Locator, LocatorSet};
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::table::{self, Member, TableContainer};
use crate::usd_imaging::tokens::{geom_model, model as t};

/// Contributes `model` to every prim, as `UsdImagingDataSourcePrim` does:
/// named on a model, answered for any prim with asset info.
pub struct ModelAdapter;

/// `model`: the model's path and its asset info
/// (`UsdImagingDataSourcePrim_ModelAPI`).
struct Model {
    path: sdf::Path,
    /// The prim's composed asset info, read once.
    info: vt::Dictionary,
}

impl Container for Model {
    fn names(&self) -> Vec<tf::Token> {
        [t::MODEL_PATH, t::ASSET_IDENTIFIER, t::ASSET_NAME, t::ASSET_VERSION]
            .map(tf::Token::from)
            .to_vec()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        match name.as_str() {
            t::MODEL_PATH => Some(value(vt::Value::Path(self.path.clone()))),
            t::ASSET_IDENTIFIER => match self.info.get_at("identifier")? {
                v @ vt::Value::AssetPath(_) => Some(value(v.clone())),
                _ => None,
            },
            t::ASSET_NAME | t::ASSET_VERSION => {
                let key = if name == t::ASSET_NAME { "name" } else { "version" };
                match self.info.get_at(key)? {
                    v @ vt::Value::String(_) => Some(value(v.clone())),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

impl Adapter for ModelAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<tf::Token> {
        let Some(prim) = ctx.prim().filter(|_| !ctx.path.is_abs_root()) else {
            return Vec::new();
        };
        match prim.is_model() {
            Ok(true) => vec![tf::Token::from(t::MODEL)],
            _ => Vec::new(),
        }
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if ctx.path.is_abs_root() {
            return None;
        }
        match name.as_str() {
            // Read for any prim with asset info, authored or from its
            // schema, model or not, as UsdImaging does for texture
            // resolution (`UsdObject::HasAssetInfo`).
            t::MODEL => {
                let info = ctx.prim()?.asset_info().ok()??;
                Some(DataSource::Container(Rc::new(Model {
                    path: ctx.path.clone(),
                    info,
                })))
            }
            _ => None,
        }
    }
}

/// `GeomModelAPI`'s `model:*` attributes, by their names less `model:`, in
/// the sorted order of `UsdImagingDataSourceMapped`.
const GEOM_MODEL: &[Member] = &[
    Member::Attr(geom_model::APPLY_DRAW_MODE, "model:applyDrawMode"),
    Member::Attr(geom_model::CARD_GEOMETRY, "model:cardGeometry"),
    Member::Attr(geom_model::CARD_TEXTURE_X_NEG, "model:cardTextureXNeg"),
    Member::Attr(geom_model::CARD_TEXTURE_X_POS, "model:cardTextureXPos"),
    Member::Attr(geom_model::CARD_TEXTURE_Y_NEG, "model:cardTextureYNeg"),
    Member::Attr(geom_model::CARD_TEXTURE_Y_POS, "model:cardTextureYPos"),
    Member::Attr(geom_model::CARD_TEXTURE_Z_NEG, "model:cardTextureZNeg"),
    Member::Attr(geom_model::CARD_TEXTURE_Z_POS, "model:cardTextureZPos"),
    Member::Attr(geom_model::CARD_VISIBILITY, "model:cardVisibility"),
    Member::Attr(geom_model::DRAW_MODE, "model:drawMode"),
    Member::Attr(geom_model::DRAW_MODE_COLOR, "model:drawModeColor"),
];

/// Contributes `geomModel` to prims applying `GeomModelAPI`, as
/// `UsdImagingGeomModelAPIAdapter`: a component overlays
/// `applyDrawMode = true`.
pub struct GeomModelAdapter;

impl Adapter for GeomModelAdapter {
    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(geom_model::GEOM_MODEL)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != geom_model::GEOM_MODEL {
            return None;
        }
        let mapped = TableContainer::data_source(ctx, Locator::new([geom_model::GEOM_MODEL]), GEOM_MODEL);
        let component = ctx
            .prim()
            .and_then(|p| {
                usd::ModelAPI::from_prim_unchecked(p)
                    .is_kind("component", Default::default())
                    .ok()
            })
            .unwrap_or(false);
        if !component {
            return Some(mapped);
        }
        let apply = container([(geom_model::APPLY_DRAW_MODE, value(true))]);
        let (Some(apply), Some(mapped)) = (apply.as_container(), mapped.as_container()) else {
            return None;
        };
        Some(DataSource::Container(Overlay::handle([apply.clone(), mapped.clone()])))
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        table::invalidate(&Locator::new([geom_model::GEOM_MODEL]), GEOM_MODEL, name)
    }
}
