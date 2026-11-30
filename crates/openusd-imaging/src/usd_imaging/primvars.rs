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
//! A particle field's custom primvars are its own
//! ([`Custom::ParticleField`], [`crate::usd_imaging::particle_field`]): a
//! constant degree and five vertex primvars, each read from its float or
//! its `half` attribute.
//!
//! A point instancer's instance data are primvars too
//! (`hydra:instanceTranslations`, ...), as
//! `UsdImagingDataSourcePointInstancerPrim`'s custom primvar mappings give
//! them ([`Custom::Instancer`]); its topology is
//! [`crate::usd_imaging::point_instancer`]'s.

use std::cell::OnceCell;
use std::rc::Rc;

use openusd::{sdf, tf, usd, vt};
use openusd_schemas::geom::{self, PointInstancer, Primvar, PrimvarsAPI};

use crate::hd::data_source::retained::value;
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::instancing::{INSTANCE_ROTATIONS, INSTANCE_SCALES, INSTANCE_TRANSLATIONS};
use crate::hd::tokens::primvars as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::AttributeValue;
use crate::usd_imaging::particle_field;

/// Contributes `primvars`, with the custom primvars of the prim's type.
pub struct PrimvarsAdapter(pub Custom);

impl Adapter for PrimvarsAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<tf::Token> {
        let Some(prim) = ctx.prim() else {
            return Vec::new();
        };
        if self.0.always_named() || authors_primvars(&prim) {
            vec![tf::Token::new(t::PRIMVARS)]
        } else {
            Vec::new()
        }
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != t::PRIMVARS {
            return None;
        }
        let prim = ctx.prim()?;
        // UsdImaging answers nothing without authored primvars, unless the
        // prim has custom primvars to overlay. The custom ones are asked
        // first: they are known from the type, where listing the authored
        // primvars composes every property of the prim.
        let any = self.0.gprim().next().is_some()
            || matches!(self.0, Custom::Instancer | Custom::ParticleField)
            || authors_primvars(&prim);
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
        let mut locators = self.invalidate(ctx, name);
        if name.starts_with(PRIMVARS_PREFIX) {
            locators.insert(Locator::new([t::PRIMVARS]));
        }
        locators
    }
}

/// The primvars read from a prim's own attributes, beside its `primvars:*`,
/// that the adapter of its type adds.
#[derive(Clone, Copy)]
pub enum Custom {
    /// None: a prim that is no gprim.
    None,
    /// A gprim's (`UsdImagingDataSourceGprim`), whose `primvars` is named
    /// whether or not it has any: `(primvar, attribute)` groups, in the
    /// order its type's data sources overlay them (`_GetCustomPrimvarMappings`).
    Gprim(&'static [&'static [(&'static str, &'static str)]]),
    /// A point instancer's instance data (`hydra:instanceTranslations`,
    /// ...), its own primvars read per instance.
    Instancer,
    /// A particle field's (`UsdImagingDataSourceParticleFieldPrim`), a
    /// gprim's whose custom primvars each read one of two attributes.
    ParticleField,
}

impl Custom {
    /// A gprim with no custom primvars (the implicit shapes).
    pub const GPRIM: Custom = Custom::Gprim(&[]);
    /// `UsdGeomPointBased`'s, as a mesh has them.
    pub const MESH: Custom = Custom::Gprim(&[POINT_BASED]);
    /// A basis curve's: the point-based ones and `widths`.
    pub const CURVES: Custom = Custom::Gprim(&[POINT_BASED, WIDTHS]);
    /// A NURBS curve's: a curve's and `pointWeights`.
    pub const NURBS_CURVES: Custom = Custom::Gprim(&[POINT_BASED, WIDTHS, POINT_WEIGHTS]);
    /// A NURBS patch's: the point-based ones and `pointWeights`.
    pub const NURBS_PATCH: Custom = Custom::Gprim(&[POINT_BASED, POINT_WEIGHTS]);
    /// A points prim's: the point-based ones and `widths`.
    pub const POINTS: Custom = Custom::Gprim(&[POINT_BASED, WIDTHS]);

    /// The gprim mappings, none for any other prim.
    fn gprim(self) -> impl Iterator<Item = &'static (&'static str, &'static str)> {
        let groups: &[&[(&str, &str)]] = match self {
            Custom::Gprim(groups) => groups,
            Custom::None | Custom::Instancer | Custom::ParticleField => &[],
        };
        groups.iter().flat_map(|group| group.iter())
    }

    /// Whether `primvars` is named though the prim authors none: a gprim's,
    /// and a point instancer's, whose instance data are always named.
    fn always_named(self) -> bool {
        !matches!(self, Custom::None)
    }
}

const PRIMVARS_PREFIX: &str = "primvars:";

/// The `primvars:*` names UsdImaging never reads as primvars
/// (`_RejectPrimvar`): their plain attributes are.
const REJECTED: &[&str] = &[t::POINTS, t::VELOCITIES, t::ACCELERATIONS];

/// `UsdGeomPointBased`'s custom primvars: `(primvar, attribute)`, in the
/// order of `dataSourceGprim.cpp`'s `_GetCustomPrimvarMappings`.
const POINT_BASED: &[(&str, &str)] = &[
    (t::POINTS, geom::tokens::POINTS),
    (t::VELOCITIES, geom::tokens::VELOCITIES),
    (t::ACCELERATIONS, geom::tokens::ACCELERATIONS),
    (t::NONLINEAR_SAMPLE_COUNT, "motion:nonlinearSampleCount"),
    (t::BLUR_SCALE, "motion:blurScale"),
    (t::NORMALS, geom::tokens::NORMALS),
];

/// A curve's and a points prim's `widths` (`dataSourcePoints.cpp`).
const WIDTHS: &[(&str, &str)] = &[(t::WIDTHS, geom::tokens::WIDTHS)];

/// A NURBS curve's or patch's `pointWeights` (`dataSourceNurbsCurves.cpp`).
const POINT_WEIGHTS: &[(&str, &str)] = &[(geom::tokens::POINT_WEIGHTS, geom::tokens::POINT_WEIGHTS)];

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

/// The interpolation of a point instancer's per-instance data.
const INSTANCE: &str = "instance";

/// A prim's primvars, by name.
struct Primvars {
    ctx: PrimContext,
    custom: Custom,
}

impl Container for Primvars {
    fn names(&self) -> Vec<tf::Token> {
        let Some(prim) = self.ctx.prim() else {
            return Vec::new();
        };
        let mut names: Vec<tf::Token> = authored(&prim)
            .iter()
            .map(|p| tf::Token::from(p.primvar_name()))
            .collect();
        let custom = self
            .custom
            .gprim()
            .map(|(n, _)| tf::Token::new(n))
            .chain(self.instance_data(&prim).into_iter().map(|(n, _)| n))
            .chain(
                matches!(self.custom, Custom::ParticleField)
                    .then(particle_field::custom_names)
                    .into_iter()
                    .flatten()
                    .map(tf::Token::new),
            );
        for name in custom {
            if !names.contains(&name) {
                names.push(name);
            }
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let prim = self.ctx.prim()?;
        let source = self.source(&prim, name.as_str())?;
        Some(DataSource::Container(Rc::new(PrimvarEntry {
            ctx: self.ctx.clone(),
            instancer: matches!(self.custom, Custom::Instancer),
            name: name.clone(),
            source,
            indexed: OnceCell::new(),
            color_space: OnceCell::new(),
        })))
    }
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
    fn instance_data(&self, prim: &usd::Prim) -> Vec<(tf::Token, usd::Attribute)> {
        match self.custom {
            Custom::Instancer => instancer_custom(prim),
            Custom::None | Custom::Gprim(_) | Custom::ParticleField => Vec::new(),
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
        if let Some((_, attribute)) = self.custom.gprim().find(|(p, _)| *p == name) {
            let attribute = prim.attribute(*attribute);
            return self.authored(&attribute).then_some(Source::Custom(attribute));
        }
        if matches!(self.custom, Custom::ParticleField) {
            return particle_field::custom(prim, name)
                .filter(|(a, _)| self.authored(a))
                .map(|(a, interpolation)| Source::Mapped(a, interpolation));
        }
        self.instance_data(prim)
            .into_iter()
            .find(|(n, _)| n == name)
            .filter(|(_, a)| self.authored(a))
            .map(|(_, a)| Source::Instance(a))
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
    /// A particle field's attribute read as a primvar, at the interpolation
    /// its mapping names.
    Mapped(usd::Attribute, &'static str),
    /// A point instancer's instance data.
    Instance(usd::Attribute),
}

/// One primvar.
struct PrimvarEntry {
    ctx: PrimContext,
    /// Whether the prim is a point instancer, whose own primvars are read
    /// per instance.
    instancer: bool,
    name: tf::Token,
    source: Source,
    /// Whether the indices attribute has a value, asked once: on a
    /// value-clipped attribute the question resolves the clip set, and
    /// every member the entry answers depends on it.
    indexed: OnceCell<bool>,
    /// The colour space, computed once, as `UsdImagingDataSourcePrimvar`
    /// holds it ([`color_space`](Self::color_space)).
    color_space: OnceCell<Option<tf::Token>>,
}

impl Container for PrimvarEntry {
    fn names(&self) -> Vec<tf::Token> {
        let mut names = vec![tf::Token::new(t::INTERPOLATION)];
        // A relationship's primvar is only its value and interpolation, as
        // `UsdImagingDataSourcePrimvars::Get` builds it.
        if !matches!(self.source, Source::Relationship(_)) {
            names.push(tf::Token::new(t::ROLE));
        }
        if self.color_space().is_some() {
            names.push(tf::Token::new(t::COLOR_SPACE));
        }
        if self.indexed() {
            names.push(tf::Token::new(t::INDEXED_PRIMVAR_VALUE));
            names.push(tf::Token::new(t::INDICES));
        } else {
            names.push(tf::Token::new(t::PRIMVAR_VALUE));
        }
        if self.element_size().is_some() {
            names.push(tf::Token::new(t::ELEMENT_SIZE));
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let indexed = self.indexed();
        match name.as_str() {
            t::PRIMVAR_VALUE if !indexed => match &self.source {
                Source::Relationship(r) => Some(value(vt::Value::PathVec(r.forwarded_targets().unwrap_or_default()))),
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
            t::INTERPOLATION => Some(value(vt::Value::Token(self.interpolation()))),
            t::ROLE => self.role().map(|r| value(vt::Value::Token(r))),
            t::ELEMENT_SIZE => self.element_size().map(value),
            t::COLOR_SPACE => self.color_space().map(|c| value(vt::Value::Token(c))),
            _ => None,
        }
    }
}

impl PrimvarEntry {
    fn attribute(&self) -> Option<&usd::Attribute> {
        match &self.source {
            Source::Primvar(p) => Some(p.attribute()),
            Source::Custom(a) | Source::Instance(a) | Source::Mapped(a, _) => Some(a),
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

    fn interpolation(&self) -> tf::Token {
        let primvar = || match &self.source {
            Source::Primvar(p) => p.interpolation_token().unwrap_or_else(|_| tf::Token::new(t::CONSTANT)),
            _ => tf::Token::new(t::CONSTANT),
        };
        // A point instancer's own primvars are instance-rate unless constant
        // or uniform, which read as constant (`dataSourcePointInstancer.cpp`,
        // `_PrimvarDataSource`).
        match &self.source {
            Source::Primvar(_) | Source::Relationship(_) if self.instancer => {
                let primvar = primvar();
                if primvar == t::CONSTANT || primvar == geom::tokens::UNIFORM {
                    tf::Token::new(t::CONSTANT)
                } else {
                    tf::Token::new(INSTANCE)
                }
            }
            Source::Primvar(_) | Source::Relationship(_) => primvar(),
            Source::Custom(a) => a
                .metadata::<tf::Token>("interpolation")
                .ok()
                .flatten()
                .unwrap_or_else(|| tf::Token::new(t::VERTEX)),
            Source::Instance(_) => tf::Token::new(INSTANCE),
            Source::Mapped(_, interpolation) => tf::Token::new(interpolation),
        }
    }

    /// `UsdImagingUsdToHdRole`: point, normal, vector, colour and texture
    /// coordinate only.
    fn hd_role(&self) -> Option<tf::Token> {
        let role = self.attribute()?.role().ok().flatten()?;
        let token = match role {
            sdf::Role::Point => "point",
            sdf::Role::Normal => "normal",
            sdf::Role::Vector => "vector",
            sdf::Role::Color => "color",
            sdf::Role::TextureCoordinate => "textureCoordinate",
            _ => return None,
        };
        Some(tf::Token::new(token))
    }

    /// The role data: none without a role for a `primvars:*` attribute, the
    /// empty token for a custom primvar (UsdImaging builds it regardless).
    fn role(&self) -> Option<tf::Token> {
        match &self.source {
            Source::Primvar(_) | Source::Relationship(_) => self.hd_role(),
            // `UsdImagingDataSourceCustomPrimvars` always builds a role,
            // empty when the attribute has none.
            Source::Custom(_) | Source::Instance(_) | Source::Mapped(..) => Some(self.hd_role().unwrap_or_default()),
        }
    }

    /// For a colour primvar, `UsdColorSpaceAPI::ComputeColorSpaceName` of its
    /// attribute: its own `colorSpace`, authored or declared, else the
    /// nearest prim, from its own up, applying `ColorSpaceAPI` with a
    /// non-empty `colorSpace:name` (a name neither `GfColorSpace` nor a
    /// `ColorSpaceDefinitionAPI` knows ends the search with none); `None`
    /// where that is empty.
    fn color_space(&self) -> Option<tf::Token> {
        self.color_space
            .get_or_init(|| {
                if self.hd_role()?.as_str() != "color" {
                    return None;
                }
                usd::ColorSpaceAPI::compute_attribute_name(self.attribute()?, None)
                    .ok()
                    .flatten()
            })
            .clone()
    }

    fn element_size(&self) -> Option<i32> {
        match &self.source {
            Source::Primvar(p) => p.element_size().ok().filter(|&n| n != 1),
            _ => None,
        }
    }
}

/// The point instancer data read as primvars, by name, as
/// `_GetCustomPrimvarMappings` gives them: every mapping, named whether or
/// not its attribute has a value (`UsdImagingDataSourceCustomPrimvars`
/// answers one only when authored), rotations read from the attribute
/// `UsdGeomPointInstancer::UsesOrientationsf` picks.
fn instancer_custom(prim: &usd::Prim) -> Vec<(tf::Token, usd::Attribute)> {
    let rotations = PointInstancer::from_prim_unchecked(prim.clone())
        .uses_orientationsf()
        .map_or(geom::tokens::ORIENTATIONS, |(f, _)| {
            if f {
                geom::tokens::ORIENTATIONSF
            } else {
                geom::tokens::ORIENTATIONS
            }
        });
    INSTANCER_CUSTOM
        .iter()
        .filter(|(name, attribute)| *name != INSTANCE_ROTATIONS || *attribute == rotations)
        .map(|(name, attribute)| (tf::Token::new(name), prim.attribute(*attribute)))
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
