//! UsdRender prims as UsdImaging's render prim data sources
//! (`dataSourceRenderPrims.cpp`): settings, products and vars expose
//! `__usdRenderSettings`, `__usdRenderProduct` and `__usdRenderVar`, each
//! naming its schema's attributes (inherited ones included), the
//! relationships UsdImaging reads, and `namespacedSettings`; a pass exposes
//! `renderPass`. The render settings flattening filter combines them into
//! `HdRenderSettingsSchema`.

use std::rc::Rc;

use openusd::tf;
use openusd::usd;
use openusd::vt;

use crate::hd::data_source::retained::value;
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::prim_type;
use crate::hd::tokens::render as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::attribute::{AttributeValue, forwarded_targets};
use crate::usd_imaging::tokens::render as u;

/// A UsdRender prim's adapter.
pub struct RenderAdapter {
    kind: Kind,
}

/// Which UsdRender prim an adapter reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `RenderSettings`: `__usdRenderSettings`.
    Settings,
    /// `RenderProduct`: `__usdRenderProduct`.
    Product,
    /// `RenderVar`: `__usdRenderVar`.
    Var,
    /// `RenderPass`: `renderPass`.
    Pass,
}

/// `UsdRenderSettingsBase::GetSchemaAttributeNames()`, which settings and
/// products inherit.
const BASE: &[&str] = &[
    "resolution",
    "pixelAspectRatio",
    "aspectRatioConformPolicy",
    "dataWindowNDC",
    "instantaneousShutter",
    "disableMotionBlur",
    "disableDepthOfField",
];

/// `UsdRenderSettings`' own attributes.
const SETTINGS_ATTRIBUTES: &[&str] = &["includedPurposes", "materialBindingPurposes", "renderingColorSpace"];

/// `UsdRenderProduct`'s own attributes.
const PRODUCT_ATTRIBUTES: &[&str] = &["productType", "productName"];

/// `UsdRenderVar`'s attributes.
const VAR_ATTRIBUTES: &[&str] = &["dataType", "sourceName", "sourceType"];

/// The RenderMan relationships UsdImaging lists among the namespaced
/// settings (its own `XXX`: they belong in a RenderMan adapter).
const RI_RELATIONSHIPS: &[&str] = &[
    "ri:integrator",
    "ri:sampleFilters",
    "ri:displayFilters",
    "ri:energyFilters",
];

/// The adapter of `RenderSettings` prims.
pub const SETTINGS: RenderAdapter = RenderAdapter { kind: Kind::Settings };
/// The adapter of `RenderProduct` prims.
pub const PRODUCT: RenderAdapter = RenderAdapter { kind: Kind::Product };
/// The adapter of `RenderVar` prims.
pub const VAR: RenderAdapter = RenderAdapter { kind: Kind::Var };
/// The adapter of `RenderPass` prims.
pub const PASS: RenderAdapter = RenderAdapter { kind: Kind::Pass };

impl Kind {
    fn prim_type(self) -> &'static str {
        match self {
            Kind::Settings => prim_type::RENDER_SETTINGS,
            Kind::Product => prim_type::RENDER_PRODUCT,
            Kind::Var => prim_type::RENDER_VAR,
            Kind::Pass => prim_type::RENDER_PASS,
        }
    }

    fn schema(self) -> &'static str {
        match self {
            Kind::Settings => u::USD_RENDER_SETTINGS,
            Kind::Product => u::USD_RENDER_PRODUCT,
            Kind::Var => u::USD_RENDER_VAR,
            Kind::Pass => t::RENDER_PASS,
        }
    }

    /// The names the schema container lists, in UsdImaging's order
    /// (`GetPropertyNames`).
    fn names(self) -> Vec<&'static str> {
        let mut names: Vec<&'static str> = Vec::new();
        match self {
            Kind::Settings => {
                names.extend(BASE);
                names.extend(SETTINGS_ATTRIBUTES);
                names.extend([t::NAMESPACED_SETTINGS, t::CAMERA, u::PRODUCTS]);
            }
            Kind::Product => {
                names.extend(BASE);
                names.extend(PRODUCT_ATTRIBUTES);
                names.extend([t::NAMESPACED_SETTINGS, t::CAMERA, u::ORDERED_VARS]);
            }
            Kind::Var => {
                names.extend(VAR_ATTRIBUTES);
                names.push(t::NAMESPACED_SETTINGS);
            }
            // UsdImaging leaves out the pass attributes meant for batch
            // processing.
            Kind::Pass => names.extend([t::PASS_TYPE, t::RENDER_SOURCE]),
        }
        names
    }
}

impl Adapter for RenderAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(self.kind.prim_type())
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(self.kind.schema())]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        (name == self.kind.schema()).then(|| {
            DataSource::Container(Rc::new(RenderData {
                ctx: ctx.clone(),
                kind: self.kind,
            }))
        })
    }

    /// A listed property dirties its member; any other property dirties
    /// `namespacedSettings` (a pass: nothing), as UsdImaging's render prims'
    /// `Invalidate`, and the member of its own name too, since `get`
    /// answers any attribute by name.
    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        let base = Locator::new([self.kind.schema()]);
        if self.kind.names().contains(&name) && name != t::NAMESPACED_SETTINGS {
            LocatorSet::from(base.append(name))
        } else if self.kind == Kind::Pass {
            LocatorSet::new()
        } else {
            [base.append(t::NAMESPACED_SETTINGS), base.append(name)]
                .into_iter()
                .collect()
        }
    }
}

/// A render prim's schema container, its listed names in UsdImaging's
/// order.
struct RenderData {
    ctx: PrimContext,
    kind: Kind,
}

impl Container for RenderData {
    fn names(&self) -> Vec<tf::Token> {
        self.kind.names().into_iter().map(tf::Token::from).collect()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let prim = self.ctx.prim()?;
        let schema = self.kind.schema();
        let name = name.as_str();
        if name == t::NAMESPACED_SETTINGS && self.kind != Kind::Pass {
            return Some(DataSource::Container(Rc::new(NamespacedSettings {
                ctx: self.ctx.clone(),
                locator: Locator::new([schema, t::NAMESPACED_SETTINGS]),
            })));
        }
        match (self.kind, name) {
            (Kind::Settings | Kind::Product, t::CAMERA) | (Kind::Pass, t::RENDER_SOURCE) => {
                return first_target(&prim, name);
            }
            (Kind::Settings, u::PRODUCTS) | (Kind::Product, u::ORDERED_VARS) => {
                return Some(forwarded_targets(&prim.relationship(name)));
            }
            (Kind::Pass, t::PASS_TYPE) => {
                return prim.attribute(name).get::<vt::Value>().ok().flatten().map(value);
            }
            (Kind::Pass, _) => return None,
            _ => {}
        }
        // Any attribute of the prim answers by name, listed or not.
        let attribute = prim.attribute(name);
        if !attribute.is_defined().unwrap_or(false) {
            return None;
        }
        // A product answers a settings-base attribute only when it authors
        // it, so the flattening takes the settings' opinion otherwise.
        if self.kind == Kind::Product && BASE.contains(&name) && !attribute.has_authored_value().unwrap_or(false) {
            return None;
        }
        Some(AttributeValue::data_source(
            attribute,
            &self.ctx,
            Locator::new([schema, name]),
        ))
    }
}

/// Whether an attribute is a namespaced setting: its name, without an
/// `outputs:` prefix, holds a namespace delimiter (UsdImaging's
/// `_IsNamespacedAttribute`).
fn is_namespaced(name: &str) -> bool {
    let base = match name.strip_prefix("outputs:") {
        Some(rest) if !rest.is_empty() => rest,
        _ => name,
    };
    base.contains(':')
}

/// A render prim's `namespacedSettings`: every authored namespaced attribute
/// by full name, and the RenderMan relationships with authored targets.
struct NamespacedSettings {
    ctx: PrimContext,
    locator: Locator,
}

impl Container for NamespacedSettings {
    fn names(&self) -> Vec<tf::Token> {
        let Some(prim) = self.ctx.prim() else {
            return Vec::new();
        };
        // `GetAuthoredAttributes`: relationships are left out.
        let mut names: Vec<tf::Token> = prim
            .authored_attributes()
            .unwrap_or_default()
            .iter()
            .map(|attribute| attribute.name())
            .filter(|name| is_namespaced(name))
            .map(tf::Token::from)
            .collect();
        // A relationship authoring an empty target list is listed too.
        for relationship in RI_RELATIONSHIPS {
            if prim.relationship(*relationship).has_authored_targets().unwrap_or(false) {
                names.push(tf::Token::from(*relationship));
            }
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let prim = self.ctx.prim()?;
        if RI_RELATIONSHIPS.contains(&name.as_str()) {
            // `UsdImagingDataSourceRelationship`: the forwarded targets of a
            // relationship the prim has.
            let relationship = prim.relationship(name.clone());
            if !relationship.is_defined().unwrap_or(false) {
                return None;
            }
            let targets = relationship.forwarded_targets().ok()?;
            return Some(value(vt::Value::PathVec(targets)));
        }
        let attribute = prim.attribute(name.clone());
        if !attribute.is_defined().unwrap_or(false) {
            return None;
        }
        Some(AttributeValue::data_source(
            attribute,
            &self.ctx,
            self.locator.append(name.clone()),
        ))
    }
}

/// The first forwarded target of a relationship, as a single path.
fn first_target(prim: &usd::Prim, name: &str) -> Option<DataSource> {
    let target = prim.relationship(name).forwarded_targets().ok()?.into_iter().next()?;
    Some(value(vt::Value::Path(target)))
}
