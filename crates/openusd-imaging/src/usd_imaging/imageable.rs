//! Visibility, purpose and extent, as UsdImaging's prim data source exposes
//! them: `visibility` named on every Imageable, given when authored, `false`
//! only when invisible at the index's time (unsampled); purpose, on an
//! Imageable whose purpose is authored or not `default`, as an inheritable
//! opinion when authored, else a fallback; `extent` named on every Boundable,
//! given when authored; and `extentsHint`, named on any prim that authors
//! it.

use openusd::tf::Token;
use openusd::vt::Value;
use openusd::{gf, usd};

use std::rc::Rc;

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::imageable as t;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::MappedAttributeValue;
use crate::usd_imaging::tokens::{extents_hint, usd_geom};
use crate::usd_imaging::{PrimContext, is_a};

/// Contributes `visibility`, `purpose` and `extent`.
pub struct ImageableAdapter;

fn authored(prim: &usd::Prim, name: &str) -> bool {
    prim.attribute(name).has_authored_value().unwrap_or(false)
}

/// The purpose a prim exposes: `(purpose, authored)`, `default` read as
/// `geometry`, or `None` for an unauthored `default`.
fn purpose(prim: &usd::Prim) -> Option<(Token, bool)> {
    let attribute = prim.attribute(t::PURPOSE);
    let token = match attribute.get::<Value>().ok().flatten()? {
        Value::Token(token) => token,
        _ => return None,
    };
    let authored = attribute.has_authored_value().unwrap_or(false);
    if !authored && token == usd_geom::DEFAULT {
        return None;
    }
    let token = if token == usd_geom::DEFAULT {
        Token::from(t::GEOMETRY)
    } else {
        token
    };
    Some((token, authored))
}

/// `visibility`: `false` when the attribute reads `invisible` at the
/// index's time, else nothing (inherited), as `UsdImagingDataSourceVisibility`
/// (which does not vary across the shutter).
struct Visibility {
    attribute: usd::Attribute,
    ctx: PrimContext,
}

impl Container for Visibility {
    fn names(&self) -> Vec<Token> {
        vec![Token::from(t::VISIBILITY)]
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        if name != t::VISIBILITY {
            return None;
        }
        let read = self.attribute.get_at::<Value>(self.ctx.globals.time()).ok().flatten();
        matches!(read, Some(Value::Token(t)) if t == usd_geom::INVISIBLE).then(|| value(false))
    }
}

/// `purpose`: `purpose` and `inheritable` when authored, else `fallback`
/// (`UsdImagingDataSourcePurpose`, which names all three).
struct Purpose {
    token: Token,
    authored: bool,
}

impl Container for Purpose {
    fn names(&self) -> Vec<Token> {
        [t::PURPOSE, t::INHERITABLE, t::FALLBACK].map(Token::from).to_vec()
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        match name.as_str() {
            t::PURPOSE if self.authored => Some(value(Value::Token(self.token.clone()))),
            t::INHERITABLE if self.authored => Some(value(true)),
            t::FALLBACK if !self.authored => Some(value(Value::Token(self.token.clone()))),
            _ => None,
        }
    }
}

/// One corner of an extent, as a double vector; a missing corner reads
/// (0, 0, 0), as `UsdImagingDataSourceExtentCoordinate` answers.
pub(crate) fn extent_corner(value: Value, corner: usize) -> Option<Value> {
    let zero = gf::Vec3d { x: 0.0, y: 0.0, z: 0.0 };
    match value {
        Value::Vec3fVec(v) => Some(Value::Vec3d(v.get(corner).map_or(zero, |c| gf::Vec3d {
            x: f64::from(c.x),
            y: f64::from(c.y),
            z: f64::from(c.z),
        }))),
        Value::Vec3dVec(v) => Some(Value::Vec3d(v.get(corner).copied().unwrap_or(zero))),
        _ => None,
    }
}

/// `extentsHint`, as `UsdImagingDataSourceExtentsHint` reads it: an extent
/// per purpose ([`extents_hint::PURPOSES`]), one for each pair of corners the
/// attribute holds at the index's time.
struct ExtentsHint {
    attribute: usd::Attribute,
    ctx: PrimContext,
}

impl ExtentsHint {
    /// How many purposes the attribute's corners give an extent: none for a
    /// value that is no `float3[]`, which `UsdImagingDataSourceExtentsHint`
    /// casts away.
    fn count(&self) -> usize {
        let corners = match self.attribute.get_at::<Value>(self.ctx.globals.time()) {
            Ok(Some(Value::Vec3fVec(v))) => v.len(),
            _ => 0,
        };
        (corners / 2).min(extents_hint::PURPOSES.len())
    }
}

impl Container for ExtentsHint {
    fn names(&self) -> Vec<Token> {
        extents_hint::PURPOSES[..self.count()]
            .iter()
            .map(|p| Token::from(*p))
            .collect()
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        let i = extents_hint::PURPOSES[..self.count()]
            .iter()
            .position(|p| *p == name.as_str())?;
        let corner = |corner: usize| {
            MappedAttributeValue::unflagged(self.attribute.clone(), &self.ctx, move |v| extent_corner(v, corner))
        };
        Some(container([(t::MIN, corner(2 * i)), (t::MAX, corner(2 * i + 1))]))
    }
}

impl Adapter for ImageableAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<Token> {
        let Some(prim) = ctx.prim() else {
            return Vec::new();
        };
        let mut names = Vec::new();
        if is_a(&prim, "Imageable") {
            names.push(Token::from(t::VISIBILITY));
            if purpose(&prim).is_some() {
                names.push(Token::from(t::PURPOSE));
            }
        }
        if is_a(&prim, "Boundable") {
            names.push(Token::from(t::EXTENT));
        }
        // On any prim, for compatibility with `UsdImagingDelegate`.
        if authored(&prim, extents_hint::EXTENTS_HINT) {
            names.push(Token::from(extents_hint::EXTENTS_HINT));
        }
        names
    }

    fn get(&self, ctx: &PrimContext, name: &Token) -> Option<DataSource> {
        let prim = ctx.prim()?;
        match name.as_str() {
            t::VISIBILITY if is_a(&prim, "Imageable") && authored(&prim, t::VISIBILITY) => {
                let attribute = prim.attribute(t::VISIBILITY);
                if attribute.might_be_time_varying().unwrap_or(false) {
                    ctx.globals.flag_time_varying(&ctx.path, Locator::new([t::VISIBILITY]));
                }
                Some(DataSource::Container(Rc::new(Visibility {
                    attribute,
                    ctx: ctx.clone(),
                })))
            }
            t::PURPOSE if is_a(&prim, "Imageable") => {
                let (token, authored) = purpose(&prim)?;
                Some(DataSource::Container(Rc::new(Purpose { token, authored })))
            }
            t::EXTENT if is_a(&prim, "Boundable") && authored(&prim, t::EXTENT) => {
                let attribute = prim.attribute(t::EXTENT);
                let locator = Locator::new([t::EXTENT]);
                let min =
                    MappedAttributeValue::data_source(attribute.clone(), ctx, locator.clone(), |v| extent_corner(v, 0));
                let max = MappedAttributeValue::data_source(attribute, ctx, locator, |v| extent_corner(v, 1));
                Some(container([(t::MIN, min), (t::MAX, max)]))
            }
            extents_hint::EXTENTS_HINT if authored(&prim, extents_hint::EXTENTS_HINT) => {
                let attribute = prim.attribute(extents_hint::EXTENTS_HINT);
                if attribute.might_be_time_varying().unwrap_or(false) {
                    ctx.globals
                        .flag_time_varying(&ctx.path, Locator::new([extents_hint::EXTENTS_HINT]));
                }
                Some(DataSource::Container(Rc::new(ExtentsHint {
                    attribute,
                    ctx: ctx.clone(),
                })))
            }
            _ => None,
        }
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        match name {
            t::VISIBILITY | t::PURPOSE | t::EXTENT | extents_hint::EXTENTS_HINT => {
                LocatorSet::from(Locator::new([name]))
            }
            _ => LocatorSet::new(),
        }
    }
}
