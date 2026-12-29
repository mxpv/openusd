//! `__usdPrimInfo`, as `UsdImagingDataSourceUsdPrimInfo`: the USD prim's
//! specifier, type name, load state, applied API schemas, kind, variant
//! selections, and whether Hydra places it as a native instance
//! (`niPrototypePath`) or uses it as a prototype root (`isNiPrototype`).
//! The first six are always named, answering nothing when absent (no API
//! schema, kind or variant selection), as UsdImaging names them.

use std::rc::Rc;

use openusd::{sdf, tf, usd, vt};

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, DataSource};
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::tokens::usd_prim_info as t;

/// Contributes `__usdPrimInfo` to every prim.
pub struct PrimInfoAdapter;

impl Adapter for PrimInfoAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<tf::Token> {
        if ctx.prim().is_some() {
            vec![tf::Token::new(t::USD_PRIM_INFO)]
        } else {
            Vec::new()
        }
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != t::USD_PRIM_INFO {
            return None;
        }
        let prim = ctx.prim()?;
        Some(DataSource::Container(Rc::new(PrimInfo {
            prim,
            expanded: ctx.globals.expanded(&ctx.path),
        })))
    }
}

/// The fields, in `UsdImagingDataSourceUsdPrimInfo::GetNames`' order.
const FIELDS: &[&str] = &[
    t::SPECIFIER,
    t::TYPE_NAME,
    t::IS_LOADED,
    t::API_SCHEMAS,
    t::KIND,
    t::VARIANT_SELECTIONS,
    t::NI_PROTOTYPE_PATH,
    t::IS_NI_PROTOTYPE,
];

/// One prim's `__usdPrimInfo`.
struct PrimInfo {
    prim: usd::Prim,
    expanded: bool,
}

impl Container for PrimInfo {
    fn names(&self) -> Vec<tf::Token> {
        FIELDS
            .iter()
            .filter(|name| match **name {
                t::NI_PROTOTYPE_PATH => self.native_instance(),
                t::IS_NI_PROTOTYPE => self.is_ni_prototype(),
                _ => true,
            })
            .map(|name| tf::Token::new(name))
            .collect()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        self.field(name.as_str())
    }
}

impl PrimInfo {
    /// Only instances placed by the native instancing filter name a prototype.
    fn native_instance(&self) -> bool {
        !self.expanded && self.prim.is_instance().unwrap_or(false)
    }

    /// Whether the prim is a prototype's root.
    fn is_ni_prototype(&self) -> bool {
        self.prim.is_prototype().unwrap_or(false) && self.prim.path().is_root_prim()
    }

    fn field(&self, name: &str) -> Option<DataSource> {
        let prim = &self.prim;
        match name {
            t::SPECIFIER => {
                let token = match prim.specifier().ok()?? {
                    sdf::Specifier::Def => t::DEF,
                    sdf::Specifier::Over => t::OVER,
                    sdf::Specifier::Class => t::CLASS,
                };
                Some(value(vt::Value::Token(tf::Token::new(token))))
            }
            t::TYPE_NAME => {
                let type_name = prim.type_name().ok().flatten().unwrap_or_default();
                Some(value(vt::Value::Token(type_name)))
            }
            t::IS_LOADED => Some(value(prim.is_loaded().unwrap_or(false))),
            // Composed, the typed schema's built-in API schemas included, as
            // `UsdPrim::GetAppliedSchemas`: the prim definition's, so a name
            // no registered schema has is left out (openusd's `api_schemas`
            // keeps it); absent when there are none.
            t::API_SCHEMAS => {
                let schemas = prim
                    .prim_definition()
                    .map(|d| d.applied_api_schemas().to_vec())
                    .unwrap_or_default();
                (!schemas.is_empty()).then(|| value(vt::Value::TokenVec(schemas.into())))
            }
            t::KIND => prim.kind().ok().flatten().map(|kind| value(vt::Value::Token(kind))),
            t::VARIANT_SELECTIONS => {
                let selections = prim.variant_sets().selections().unwrap_or_default();
                (!selections.is_empty()).then(|| {
                    container(selections.into_iter().map(|(set, selection)| {
                        (
                            tf::Token::from(set.as_str()),
                            value(vt::Value::Token(tf::Token::from(selection.as_str()))),
                        )
                    }))
                })
            }
            t::NI_PROTOTYPE_PATH => {
                if !self.native_instance() {
                    return None;
                }
                let prototype = prim.prototype().ok()??;
                Some(value(vt::Value::Path(prototype)))
            }
            t::IS_NI_PROTOTYPE => self.is_ni_prototype().then(|| value(true)),
            _ => None,
        }
    }
}
