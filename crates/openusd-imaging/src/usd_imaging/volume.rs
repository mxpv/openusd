//! UsdVol: a `Volume`'s `volumeFieldBinding` and each field asset's
//! `volumeField`, as UsdImaging's volume and field asset data sources.
//!
//! A binding is named by its `field:` relationship's base name and holds its
//! single forwarded prim target (`UsdVolVolume::GetFieldPaths`); a field
//! asset lists its schema's attributes and answers any attribute by name. A
//! field binding or field attribute edit dirties the whole container, as
//! UsdImaging does.

use std::rc::Rc;

use openusd::tf;
use openusd::vt;
use openusd_schemas::vol;

use crate::hd::data_source::retained::value;
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::prim_type;
use crate::hd::tokens::volume as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::AttributeValue;
use crate::usd_imaging::tokens::usd_vol;

const FIELD_PREFIX: &str = "field:";

/// The adapter of `Volume` prims.
pub struct VolumeAdapter;

impl Adapter for VolumeAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(prim_type::VOLUME)
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::VOLUME_FIELD_BINDING)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        (name == t::VOLUME_FIELD_BINDING).then(|| DataSource::Container(Rc::new(FieldBindings(ctx.clone()))))
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if name.starts_with(FIELD_PREFIX) {
            LocatorSet::from(Locator::new([t::VOLUME_FIELD_BINDING]))
        } else {
            LocatorSet::new()
        }
    }
}

/// `UsdImagingDataSourceVolumeFieldBindings`.
struct FieldBindings(PrimContext);

impl Container for FieldBindings {
    /// The base names of the `field:` relationships with a single prim
    /// target, sorted (`UsdVolVolume::GetFieldPaths`' map).
    fn names(&self) -> Vec<tf::Token> {
        let Some(prim) = self.0.prim() else {
            return Vec::new();
        };
        vol::Volume::from_prim_unchecked(prim)
            .field_paths()
            .unwrap_or_default()
            .into_keys()
            .map(|name| tf::Token::from(name.as_str()))
            .collect()
    }

    /// The single prim target of the relationship `field:<name>`
    /// (`UsdVolVolume::GetFieldPath`, which also takes the namespaced name).
    /// A binding named by the base name of a nested `field:a:b` is not found
    /// again (UsdImaging's quirk, reproduced).
    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let volume = vol::Volume::from_prim_unchecked(self.0.prim()?);
        let path = volume.field_path(name.as_str()).ok().flatten()?;
        Some(value(vt::Value::Path(path)))
    }
}

/// A field asset's attributes (`UsdVolVolumeFieldAsset`'s own, then its
/// subclass's).
const BASE: &[&str] = &[
    t::FILE_PATH,
    t::FIELD_NAME,
    t::FIELD_INDEX,
    t::FIELD_DATA_TYPE,
    t::VECTOR_DATA_ROLE_HINT,
];

/// A field asset prim's adapter.
pub struct FieldAssetAdapter {
    prim_type: &'static str,
    /// The subclass's own attributes beside `fieldDataType`, which it
    /// redeclares (and UsdImaging lists twice; listed once here).
    own: &'static [&'static str],
}

/// The adapter of `OpenVDBAsset` prims.
pub const OPENVDB_ASSET: FieldAssetAdapter = FieldAssetAdapter {
    prim_type: usd_vol::OPENVDB_ASSET,
    own: &["fieldClass"],
};

/// The adapter of `Field3DAsset` prims.
pub const FIELD3D_ASSET: FieldAssetAdapter = FieldAssetAdapter {
    prim_type: usd_vol::FIELD3D_ASSET,
    own: &["fieldPurpose"],
};

impl FieldAssetAdapter {
    fn attribute_names(&self) -> impl Iterator<Item = &'static str> {
        BASE.iter().chain(self.own).copied()
    }
}

impl Adapter for FieldAssetAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(self.prim_type)
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::VOLUME_FIELD)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        (name == t::VOLUME_FIELD).then(|| {
            DataSource::Container(Rc::new(FieldAsset {
                ctx: ctx.clone(),
                names: self.attribute_names().map(tf::Token::from).collect(),
            }))
        })
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if self.attribute_names().any(|n| n == name) {
            LocatorSet::from(Locator::new([t::VOLUME_FIELD]))
        } else {
            LocatorSet::new()
        }
    }
}

/// `UsdImagingDataSourceFieldAsset`.
struct FieldAsset {
    ctx: PrimContext,
    names: Vec<tf::Token>,
}

impl Container for FieldAsset {
    fn names(&self) -> Vec<tf::Token> {
        self.names.clone()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let attribute = self.ctx.prim()?.attribute(name.clone());
        attribute
            .is_defined()
            .unwrap_or(false)
            .then(|| AttributeValue::data_source(attribute, &self.ctx, Locator::new([t::VOLUME_FIELD, name.as_str()])))
    }
}
