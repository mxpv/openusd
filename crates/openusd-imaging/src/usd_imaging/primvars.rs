//! The `primvars` data of a prim, as UsdImaging's primvars data sources
//! (`dataSourcePrimvars.cpp`, `dataSourceGprim.cpp`).
//!
//! - Every authored `primvars:*` but `points`, `velocities` and
//!   `accelerations` is named, and gives data only when its value is
//!   authored. A `primvars:*` relationship is answered (its forwarded
//!   targets, constant), though not named.
//! - A gprim names `primvars` whether or not it has any, and a point-based
//!   or curve prim overlays, under those, the plain attributes Hydra reads
//!   as primvars, as its type's adapter lists them ([`Custom`]): `points`,
//!   `velocities`, `accelerations`, the motion attributes and `normals`,
//!   `widths`, a NURBS curve's or patch's `pointWeights`. They are always
//!   named, and given when authored.
//! - Each primvar names `interpolation` and `role` (a custom primvar always
//!   gives a role, empty when the attribute has none), `colorSpace` for a
//!   colour, its value (`primvarValue`, or `indexedPrimvarValue` and
//!   `indices`) and `elementSize` when it is not 1.
//!
//! A point instancer's instance data are primvars too
//! (`hydra:instanceTranslations`, ...).
// TODO: the instance data belong to the point instancer adapter
// (`dataSourcePointInstancer.cpp`), which arrives with the instancing
// adapters.

use std::cell::OnceCell;
use std::rc::Rc;

use openusd::sdf::Role;

use openusd::tf::Token;
use openusd::usd;
use openusd::vt::Value;
use openusd_schemas::geom::{Primvar, PrimvarsAPI};

use crate::hd::data_source::retained::value;
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::primvars as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::AttributeValue;
use crate::usd_imaging::tokens::usd_geom;

const PRIMVARS_PREFIX: &str = "primvars:";

/// The `primvars:*` names UsdImaging never reads as primvars
/// (`_RejectPrimvar`): their plain attributes are.
const REJECTED: &[&str] = &[t::POINTS, t::VELOCITIES, t::ACCELERATIONS];

/// The primvars read from a prim's own attributes, beside its `primvars:*`,
/// that the adapter of its type adds.
#[derive(Clone, Copy)]
pub enum Custom {
    /// None: a prim that is no gprim.
    None,
    /// A gprim's (`UsdImagingDataSourceGprim`), whose `primvars` is named
    /// whether or not it has any: `(primvar, attribute)`, as its type's
    /// `_GetCustomPrimvarMappings` gives them.
    Gprim(&'static [(&'static str, &'static str)]),
    /// A point instancer's instance data (`hydra:instanceTranslations`,
    /// ...), its own primvars read per instance.
    Instancer,
}

impl Custom {
    /// A gprim with no custom primvars (the implicit shapes).
    pub const GPRIM: Custom = Custom::Gprim(&[]);
    /// `UsdGeomPointBased`'s, as a mesh has them.
    pub const MESH: Custom = Custom::Gprim(POINT_BASED);
    /// A basis curve's: the point-based ones and `widths`.
    pub const CURVES: Custom = Custom::Gprim(&[
        POINT_BASED[0],
        POINT_BASED[1],
        POINT_BASED[2],
        POINT_BASED[3],
        POINT_BASED[4],
        POINT_BASED[5],
        (t::WIDTHS, "widths"),
    ]);
    /// A NURBS curve's: a curve's and `pointWeights`.
    pub const NURBS_CURVES: Custom = Custom::Gprim(&[
        POINT_BASED[0],
        POINT_BASED[1],
        POINT_BASED[2],
        POINT_BASED[3],
        POINT_BASED[4],
        POINT_BASED[5],
        (t::WIDTHS, "widths"),
        (usd_geom::POINT_WEIGHTS, "pointWeights"),
    ]);
    /// A NURBS patch's: the point-based ones and `pointWeights`.
    pub const NURBS_PATCH: Custom = Custom::Gprim(&[
        POINT_BASED[0],
        POINT_BASED[1],
        POINT_BASED[2],
        POINT_BASED[3],
        POINT_BASED[4],
        POINT_BASED[5],
        (usd_geom::POINT_WEIGHTS, "pointWeights"),
    ]);
    /// A points prim's: the point-based ones and `widths`.
    pub const POINTS: Custom = Custom::Gprim(&[
        POINT_BASED[0],
        POINT_BASED[1],
        POINT_BASED[2],
        POINT_BASED[3],
        POINT_BASED[4],
        POINT_BASED[5],
        (t::WIDTHS, "widths"),
    ]);
}

/// `UsdGeomPointBased`'s custom primvars: `(primvar, attribute)`, in the
/// order of `dataSourceGprim.cpp`'s `_GetCustomPrimvarMappings`.
const POINT_BASED: &[(&str, &str); 6] = &[
    (t::POINTS, "points"),
    (t::VELOCITIES, "velocities"),
    (t::ACCELERATIONS, "accelerations"),
    (t::NONLINEAR_SAMPLE_COUNT, "motion:nonlinearSampleCount"),
    (t::BLUR_SCALE, "motion:blurScale"),
    (t::NORMALS, "normals"),
];

/// A point instancer's instance data, read as primvars: `(primvar,
/// attribute)`, both rotation attributes listed (either dirties
/// `hydra:instanceRotations`); [`instancer_custom`] picks one.
const INSTANCER_CUSTOM: &[(&str, &str)] = &[
    (INSTANCE_TRANSLATIONS, "positions"),
    (INSTANCE_ROTATIONS, "orientationsf"),
    (INSTANCE_ROTATIONS, "orientations"),
    (INSTANCE_SCALES, "scales"),
    (t::VELOCITIES, "velocities"),
    (t::ACCELERATIONS, "accelerations"),
    ("angularVelocities", "angularVelocities"),
];

const INSTANCE: &str = "instance";
use crate::hd::tokens::instancing::{INSTANCE_ROTATIONS, INSTANCE_SCALES, INSTANCE_TRANSLATIONS};

/// `UsdColorSpaceAPI::ComputeColorSpaceName` for `attribute`: its own
/// `colorSpace`, authored or declared, else the nearest prim, from its own
/// up, applying `ColorSpaceAPI` with a non-empty `colorSpace:name` (a name
/// neither `GfColorSpace` nor a `ColorSpaceDefinitionAPI` knows ends the
/// search with none); `None` where that is empty.
pub(crate) fn compute_color_space_name(attribute: &usd::Attribute) -> Option<Token> {
    usd::ColorSpaceAPI::compute_attribute_name(attribute, None)
        .ok()
        .flatten()
}

impl Custom {
    /// The gprim mappings, empty for any other prim.
    fn gprim(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Custom::Gprim(mappings) => mappings,
            Custom::None | Custom::Instancer => &[],
        }
    }

    /// Whether `primvars` is named though the prim authors none: a gprim's,
    /// and a point instancer's, whose instance data are always named.
    fn always_named(self) -> bool {
        !matches!(self, Custom::None)
    }
}

/// The point instancer data read as primvars, by name, as
/// `_GetCustomPrimvarMappings` gives them: every mapping, named whether or
/// not its attribute has a value (`UsdImagingDataSourceCustomPrimvars`
/// answers one only when authored), rotations read from `orientationsf`
/// when it has a non-empty value at the earliest time
/// (`UsdGeomPointInstancer::UsesOrientationsf`), else `orientations`.
fn instancer_custom(prim: &usd::Prim) -> Vec<(Token, usd::Attribute)> {
    let uses_orientationsf = prim
        .attribute("orientationsf")
        .get_at::<Value>(usd::TimeCode::EARLIEST)
        .ok()
        .flatten()
        .is_some_and(|v| v.array_len().is_some_and(|n| n > 0));
    let rotations = if uses_orientationsf {
        "orientationsf"
    } else {
        "orientations"
    };
    INSTANCER_CUSTOM
        .iter()
        .filter(|(name, attribute)| *name != INSTANCE_ROTATIONS || *attribute == rotations)
        .map(|(name, attribute)| (Token::from(*name), prim.attribute(*attribute)))
        .collect()
}

/// The authored primvars UsdImaging names (`GetAuthoredPrimvars`, less the
/// rejected names).
fn authored(prim: &usd::Prim) -> Vec<Primvar> {
    PrimvarsAPI::from_prim_unchecked(prim.clone())
        .authored_primvars()
        .unwrap_or_default()
        .into_iter()
        .filter(|p| !REJECTED.contains(&p.primvar_name()))
        .collect()
}

/// Whether `prim` authors any `primvars:*`.
fn authors_primvars(prim: &usd::Prim) -> bool {
    !PrimvarsAPI::from_prim_unchecked(prim.clone())
        .authored_primvars()
        .unwrap_or_default()
        .is_empty()
}

/// Contributes `primvars`, with the custom primvars of the prim's type.
pub struct PrimvarsAdapter(pub Custom);

impl Adapter for PrimvarsAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<Token> {
        let Some(prim) = ctx.prim() else {
            return Vec::new();
        };
        if self.0.always_named() || authors_primvars(&prim) {
            vec![Token::from(t::PRIMVARS)]
        } else {
            Vec::new()
        }
    }

    fn get(&self, ctx: &PrimContext, name: &Token) -> Option<DataSource> {
        if name != t::PRIMVARS {
            return None;
        }
        let prim = ctx.prim()?;
        // UsdImaging answers nothing without authored primvars, unless the
        // prim has custom primvars to overlay. The custom ones are asked
        // first: they are known from the type, where listing the authored
        // primvars composes every property of the prim.
        let any = !self.0.gprim().is_empty() || matches!(self.0, Custom::Instancer) || authors_primvars(&prim);
        any.then(|| {
            DataSource::Container(Rc::new(Primvars {
                ctx: ctx.clone(),
                custom: self.0,
            }))
        })
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        let mut locators = LocatorSet::new();
        // `UsdImagingDataSourcePrim::Invalidate` appends the rest of the
        // name verbatim: `primvars:st:indices` dirties `primvars/st:indices`,
        // which no primvar is named (UsdImaging's quirk, reproduced).
        if let Some(rest) = name.strip_prefix(PRIMVARS_PREFIX) {
            locators.insert(Locator::new([t::PRIMVARS, rest]));
        }
        for (primvar, attribute) in self.0.gprim() {
            if *attribute == name {
                locators.insert(Locator::new([t::PRIMVARS, *primvar]));
            }
        }
        if matches!(self.0, Custom::Instancer) {
            for (primvar, attribute) in INSTANCER_CUSTOM {
                if *attribute == name {
                    locators.insert(Locator::new([t::PRIMVARS, *primvar]));
                }
            }
        }
        locators
    }

    /// A `primvars:*` property added or removed dirties the whole
    /// `primvars` (UsdImaging's `Resync` invalidation).
    fn invalidate_resynced(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        if name.starts_with(PRIMVARS_PREFIX) {
            let mut locators = self.invalidate(ctx, name);
            locators.insert(Locator::new([t::PRIMVARS]));
            locators
        } else {
            self.invalidate(ctx, name)
        }
    }
}

/// Where one primvar's data comes from.
enum Source {
    /// A `primvars:<name>` attribute with an authored value.
    Primvar(Primvar),
    /// A `primvars:<name>` relationship.
    Relationship(usd::Relationship),
    /// A gprim's plain attribute read as a primvar.
    Custom(usd::Attribute),
    /// A point instancer's instance data.
    Instance(usd::Attribute),
}

/// A prim's primvars, by name.
struct Primvars {
    ctx: PrimContext,
    custom: Custom,
}

impl Primvars {
    /// `attribute.has_authored_value()`, asked at the index's time first: a
    /// value authored there is authored, and that question reads only the
    /// clip active at the time, where the untimed one decodes the samples of
    /// every clip its set schedules. The untimed question answers the rest
    /// (a value authored at other times only), so the answer is the same.
    fn authored(&self, attribute: &usd::Attribute) -> bool {
        attribute
            .resolve_info_at(self.ctx.globals.time())
            .is_ok_and(|info| info.has_authored_value())
            || attribute.has_authored_value().unwrap_or(false)
    }

    /// The point instancer data read as primvars, none for any other prim.
    fn instance_data(&self, prim: &usd::Prim) -> Vec<(Token, usd::Attribute)> {
        match self.custom {
            Custom::Instancer => instancer_custom(prim),
            Custom::None | Custom::Gprim(_) => Vec::new(),
        }
    }

    fn source(&self, prim: &usd::Prim, name: &str) -> Option<Source> {
        if !REJECTED.contains(&name) {
            let full = format!("{PRIMVARS_PREFIX}{name}");
            let attribute = prim.attribute(full.as_str());
            if attribute.is_defined().unwrap_or(false) {
                if self.authored(&attribute) {
                    return Primvar::from_attribute(attribute).map(Source::Primvar);
                }
            } else {
                let relationship = prim.relationship(full.as_str());
                if relationship.is_defined().unwrap_or(false) {
                    return Some(Source::Relationship(relationship));
                }
            }
        }
        // The custom primvars are weaker than `primvars:*`.
        if let Some((_, attribute)) = self.custom.gprim().iter().find(|(p, _)| *p == name) {
            let attribute = prim.attribute(*attribute);
            return self.authored(&attribute).then_some(Source::Custom(attribute));
        }
        self.instance_data(prim)
            .into_iter()
            .find(|(n, _)| n == name)
            .filter(|(_, a)| self.authored(a))
            .map(|(_, a)| Source::Instance(a))
    }
}

impl Container for Primvars {
    fn names(&self) -> Vec<Token> {
        let Some(prim) = self.ctx.prim() else {
            return Vec::new();
        };
        let mut names: Vec<Token> = authored(&prim).iter().map(|p| Token::from(p.primvar_name())).collect();
        let custom = self
            .custom
            .gprim()
            .iter()
            .map(|(n, _)| Token::from(*n))
            .chain(self.instance_data(&prim).into_iter().map(|(n, _)| n));
        for name in custom {
            if !names.contains(&name) {
                names.push(name);
            }
        }
        names
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        let prim = self.ctx.prim()?;
        let source = self.source(&prim, name.as_str())?;
        Some(DataSource::Container(Rc::new(PrimvarEntry {
            ctx: self.ctx.clone(),
            instancer: matches!(self.custom, Custom::Instancer),
            name: name.clone(),
            source,
            indexed: OnceCell::new(),
        })))
    }
}

/// One primvar.
struct PrimvarEntry {
    ctx: PrimContext,
    /// Whether the prim is a point instancer, whose own primvars are read
    /// per instance.
    instancer: bool,
    name: Token,
    source: Source,
    /// Whether the indices attribute has a value, asked once: on a
    /// value-clipped attribute the question resolves the clip set, and
    /// every member the entry answers depends on it.
    indexed: OnceCell<bool>,
}

impl PrimvarEntry {
    fn attribute(&self) -> Option<&usd::Attribute> {
        match &self.source {
            Source::Primvar(p) => Some(p.attribute()),
            Source::Custom(a) | Source::Instance(a) => Some(a),
            Source::Relationship(_) => None,
        }
    }

    /// Indexed when its indices attribute has a value (custom primvars never
    /// are).
    fn indexed(&self) -> bool {
        *self
            .indexed
            .get_or_init(|| matches!(&self.source, Source::Primvar(p) if p.indices_attr().has_value().unwrap_or(false)))
    }

    fn locator(&self, member: &str) -> Locator {
        Locator::new([t::PRIMVARS, self.name.as_str(), member])
    }

    fn interpolation(&self) -> Token {
        let metadata = |a: &usd::Attribute| {
            a.metadata::<Value>("interpolation")
                .ok()
                .flatten()
                .and_then(|v| match v {
                    Value::Token(t) => Some(t),
                    _ => None,
                })
        };
        let primvar = match &self.source {
            Source::Primvar(p) => p.interpolation_token().unwrap_or_else(|_| Token::from(t::CONSTANT)),
            Source::Relationship(_) => Token::from(t::CONSTANT),
            _ => Token::default(),
        };
        // A point instancer's own primvars are instance-rate unless constant
        // or uniform, which read as constant (`dataSourcePointInstancer.cpp`,
        // `_PrimvarDataSource`).
        match &self.source {
            Source::Primvar(_) | Source::Relationship(_) if self.instancer => {
                if primvar == t::CONSTANT || primvar == "uniform" {
                    Token::from(t::CONSTANT)
                } else {
                    Token::from(INSTANCE)
                }
            }
            Source::Primvar(_) | Source::Relationship(_) => primvar,
            Source::Custom(a) => metadata(a).unwrap_or_else(|| Token::from(t::VERTEX)),
            Source::Instance(_) => Token::from(INSTANCE),
        }
    }

    /// `UsdImagingUsdToHdRole`: point, normal, vector, colour and texture
    /// coordinate only.
    fn hd_role(&self) -> Option<Token> {
        let role = self.attribute()?.role().ok().flatten()?;
        let token = match role {
            Role::Point => "point",
            Role::Normal => "normal",
            Role::Vector => "vector",
            Role::Color => "color",
            Role::TextureCoordinate => "textureCoordinate",
            _ => return None,
        };
        Some(Token::from(token))
    }

    /// The role data: none without a role for a `primvars:*` attribute, the
    /// empty token for a custom primvar (UsdImaging builds it regardless).
    fn role(&self) -> Option<Token> {
        match &self.source {
            Source::Primvar(_) | Source::Relationship(_) => self.hd_role(),
            // `UsdImagingDataSourceCustomPrimvars` always builds a role,
            // empty when the attribute has none.
            Source::Custom(_) | Source::Instance(_) => Some(self.hd_role().unwrap_or_default()),
        }
    }

    /// `UsdColorSpaceAPI::ComputeColorSpaceName` for a colour primvar
    /// ([`compute_color_space_name`]).
    fn color_space(&self) -> Option<Token> {
        if self.hd_role()?.as_str() != "color" {
            return None;
        }
        compute_color_space_name(self.attribute()?)
    }

    fn element_size(&self) -> Option<i32> {
        match &self.source {
            Source::Primvar(p) => p.element_size().ok().filter(|&n| n != 1),
            _ => None,
        }
    }
}

impl Container for PrimvarEntry {
    fn names(&self) -> Vec<Token> {
        let mut names = vec![Token::from(t::INTERPOLATION)];
        // A relationship's primvar is only its value and interpolation, as
        // `UsdImagingDataSourcePrimvars::Get` builds it.
        if !matches!(self.source, Source::Relationship(_)) {
            names.push(Token::from(t::ROLE));
        }
        if self.color_space().is_some() {
            names.push(Token::from(t::COLOR_SPACE));
        }
        if self.indexed() {
            names.push(Token::from(t::INDEXED_PRIMVAR_VALUE));
            names.push(Token::from(t::INDICES));
        } else {
            names.push(Token::from(t::PRIMVAR_VALUE));
        }
        if self.element_size().is_some() {
            names.push(Token::from(t::ELEMENT_SIZE));
        }
        names
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        let indexed = self.indexed();
        match name.as_str() {
            t::PRIMVAR_VALUE if !indexed => match &self.source {
                Source::Relationship(r) => Some(value(Value::PathVec(r.forwarded_targets().unwrap_or_default()))),
                _ => Some(AttributeValue::data_source(
                    self.attribute()?.clone(),
                    &self.ctx,
                    self.locator(t::PRIMVAR_VALUE),
                )),
            },
            t::INDEXED_PRIMVAR_VALUE if indexed => Some(AttributeValue::data_source(
                self.attribute()?.clone(),
                &self.ctx,
                self.locator(t::INDEXED_PRIMVAR_VALUE),
            )),
            t::INDICES if indexed => match &self.source {
                Source::Primvar(p) => Some(AttributeValue::data_source(
                    p.indices_attr(),
                    &self.ctx,
                    self.locator(t::INDICES),
                )),
                _ => None,
            },
            t::INTERPOLATION => Some(value(Value::Token(self.interpolation()))),
            t::ROLE => self.role().map(|r| value(Value::Token(r))),
            t::ELEMENT_SIZE => self.element_size().map(value),
            t::COLOR_SPACE => self.color_space().map(|c| value(Value::Token(c))),
            _ => None,
        }
    }
}
