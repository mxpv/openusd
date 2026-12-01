//! `coordSysBinding`: the coordinate systems a prim applying `CoordSysAPI`
//! instances binds, as UsdImaging's `UsdImagingCoordSysAPIAdapter`.
//!
//! Each applied instance `CoordSysAPI:<name>` whose `coordSys:<name>:binding`
//! relationship targets something (C++ `GetLocalBinding`: the first
//! forwarded target) gives `coordSysBinding/<name>`, the targeted path. An
//! instance that targets nothing gives nothing, and a prim none of whose
//! instances binds has no `coordSysBinding` (UsdImaging's per-instance
//! containers are overlaid, and each of those is null). The flattening filter
//! overlays the prim's bindings on its ancestors'.
//!
//! Only the applied form is read, as UsdImaging 2.0 reads it: a bare
//! `coordSys:<name>` relationship on a prim that applies no instance (UsdShade's
//! deprecated non-applied form) gives nothing.
//!
//! A change to any property whose name starts with `coordSys` (C++
//! `UsdShadeCoordSysAPI::CanContainPropertyName`, a plain prefix test) on a
//! prim applying an instance dirties the whole `coordSysBinding`. As in
//! UsdImaging, only the binding prim's own properties are tested: a binding
//! that forwards through a relationship on another prim is not dirtied when
//! that relationship changes (UsdImaging tracks no such dependency; its
//! stage globals track asset paths only), and is read anew when next asked.

use openusd::{sdf, tf, vt};
use openusd_schemas::shade::{CoordSysAPI, tokens as shade};

use crate::hd::data_source::DataSource;
use crate::hd::data_source::retained::{container, value};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::coord_sys as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;

/// The adapter of prims applying `CoordSysAPI` instances, one per applied
/// instance.
pub struct CoordSysAdapter;

impl Adapter for CoordSysAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<tf::Token> {
        match binding(ctx) {
            Some(_) => vec![tf::Token::from(t::COORD_SYS_BINDING)],
            None => Vec::new(),
        }
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != t::COORD_SYS_BINDING {
            return None;
        }
        binding(ctx).map(|(name, path)| container([(name, value(vt::Value::Path(path)))]))
    }

    fn invalidate(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        if ctx.instance.is_some() && name.starts_with(shade::COORD_SYS) {
            return LocatorSet::from(Locator::new([t::COORD_SYS_BINDING]));
        }
        LocatorSet::new()
    }
}

/// The served instance's binding (C++ `GetLocalBinding`): its name and the
/// path it targets, `None` where it targets nothing.
fn binding(ctx: &PrimContext) -> Option<(tf::Token, sdf::Path)> {
    let instance = ctx.instance.clone()?;
    let api = CoordSysAPI::from_prim_unchecked(ctx.prim()?, instance.clone());
    let binding = api.local_binding().ok().flatten()?;
    Some((instance, binding.coord_sys_path().clone()))
}
