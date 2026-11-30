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

use openusd::tf::Token;
use openusd::vt::Value;
use openusd_schemas::shade::CoordSysAPI;

use crate::hd::data_source::DataSource;
use crate::hd::data_source::retained::{container, value};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::coord_sys as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::tokens::coord_sys as u;

/// The adapter of prims applying `CoordSysAPI` instances.
pub struct CoordSysAdapter;

/// Each applied instance's name and the path its binding targets, in
/// applied order, skipping an instance that targets nothing: only the
/// instance the adapter serves (`appliedInstanceName`) when it has one.
fn bindings(ctx: &PrimContext) -> Vec<(Token, DataSource)> {
    let Some(prim) = ctx.prim() else {
        return Vec::new();
    };
    CoordSysAPI::all(&prim)
        .unwrap_or_default()
        .iter()
        .filter(|instance| ctx.instance.as_ref().is_none_or(|served| served == instance.name()))
        .filter_map(|instance| {
            let binding = instance.local_binding().ok().flatten()?;
            Some((
                instance.name().clone(),
                value(Value::Path(binding.coord_sys_path().clone())),
            ))
        })
        .collect()
}

impl Adapter for CoordSysAdapter {
    fn names(&self, ctx: &PrimContext) -> Vec<Token> {
        if bindings(ctx).is_empty() {
            return Vec::new();
        }
        vec![Token::from(t::COORD_SYS_BINDING)]
    }

    fn get(&self, ctx: &PrimContext, name: &Token) -> Option<DataSource> {
        if name != t::COORD_SYS_BINDING {
            return None;
        }
        let bindings = bindings(ctx);
        (!bindings.is_empty()).then(|| container(bindings))
    }

    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if name.starts_with(u::COORD_SYS_PROPERTY_PREFIX) {
            return LocatorSet::from(Locator::new([t::COORD_SYS_BINDING]));
        }
        LocatorSet::new()
    }
}
