//! UsdImaging's flattened data source providers
//! (`UsdImagingFlattenedDataSourceProviders`): Hydra's, under UsdImaging's
//! own for material bindings, the geometry model, the model and the up
//! axis.

use std::rc::Rc;

use openusd::tf;

use crate::hd::data_source::retained::RetainedVector;
use crate::hd::data_source::{Container, ContainerHandle, DataSource};
use crate::hd::flattening::{
    FlattenedDataSourceContext, FlattenedDataSourceProvider, FlattenedDataSourceProviderHandle,
    FlattenedOverlayDataSourceProvider,
};
use crate::hd::locator::{Locator, LocatorSet};
use crate::usd_imaging::tokens::{geom_model, material_bindings, model, usd_geom, usd_up_axis};

/// UsdImaging's providers, then Hydra's
/// (`UsdImagingFlattenedDataSourceProviders`).
pub fn flattened_data_source_providers() -> Vec<(tf::Token, FlattenedDataSourceProviderHandle)> {
    let mut providers: Vec<(tf::Token, FlattenedDataSourceProviderHandle)> = vec![
        (
            tf::Token::from(material_bindings::USD_MATERIAL_BINDINGS),
            Rc::new(FlattenedMaterialBindingsDataSourceProvider),
        ),
        (
            tf::Token::from(geom_model::GEOM_MODEL),
            Rc::new(FlattenedGeomModelDataSourceProvider),
        ),
        (
            tf::Token::from(model::MODEL),
            Rc::new(FlattenedOverlayDataSourceProvider),
        ),
        (
            tf::Token::from(usd_up_axis::USD_UP_AXIS),
            Rc::new(FlattenedOverlayDataSourceProvider),
        ),
    ];
    providers.extend(crate::hd::flattening::flattened_data_source_providers());
    providers
}

/// `usdMaterialBindings`: per purpose, the ancestors' bindings then the
/// prim's (`UsdImagingFlattenedMaterialBindingsDataSourceProvider`).
pub struct FlattenedMaterialBindingsDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedMaterialBindingsDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        match (ctx.input(), ctx.parent()) {
            (Some(prim), Some(parent)) => Some(Rc::new(FlattenedBindings { prim, parent })),
            (prim, parent) => prim.or(parent),
        }
    }

    /// Each purpose a change reaches is recomputed whole.
    fn dirty_for_descendants(&self, locators: &mut LocatorSet) {
        if locators.iter().all(|l| l.elements().len() == 1) {
            return;
        }
        *locators = locators
            .iter()
            .filter_map(|l| l.elements().first().map(|e| Locator::new([e.clone()])))
            .collect();
    }
}

/// A prim's binding opinions after its ancestors' (C++
/// `_MaterialBindingsDataSource`).
struct FlattenedBindings {
    prim: ContainerHandle,
    parent: ContainerHandle,
}

impl Container for FlattenedBindings {
    /// The purposes either names.
    fn names(&self) -> Vec<tf::Token> {
        let mut purposes = self.prim.names();
        for name in self.parent.names() {
            if !purposes.contains(&name) {
                purposes.push(name);
            }
        }
        purposes
    }

    fn get(&self, purpose: &tf::Token) -> Option<DataSource> {
        let vector = |c: &ContainerHandle| c.get(purpose).and_then(|d| d.as_vector().cloned());
        let (prim, parent) = (vector(&self.prim), vector(&self.parent));
        let empty = |v: &Option<crate::hd::data_source::VectorHandle>| v.as_ref().is_none_or(|v| v.is_empty());
        if empty(&parent) {
            return prim.map(DataSource::Vector);
        }
        if empty(&prim) {
            return parent.map(DataSource::Vector);
        }
        let elements = [parent, prim]
            .into_iter()
            .flatten()
            .flat_map(|v| (0..v.len()).filter_map(move |i| v.get(i)))
            .collect::<Vec<_>>();
        Some(RetainedVector::new(elements).into_data_source())
    }
}

/// `geomModel`: the parent's when the prim has none, else the prim's with
/// `drawMode` and `cardVisibility` from the parent where the prim has none or
/// `inherited` (`UsdImagingFlattenedGeomModelDataSourceProvider`).
pub struct FlattenedGeomModelDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedGeomModelDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        match (ctx.input(), ctx.parent()) {
            (Some(prim), Some(parent)) => Some(Rc::new(FlattenedGeomModel { prim, parent })),
            (prim, parent) => prim.or(parent),
        }
    }

    /// Descendants inherit `drawMode` and `cardVisibility` alone.
    fn dirty_for_descendants(&self, locators: &mut LocatorSet) {
        let inherited = [geom_model::DRAW_MODE, geom_model::CARD_VISIBILITY].map(|m| Locator::new([m]));
        *locators = inherited.into_iter().filter(|l| locators.intersects(l)).collect();
    }
}

/// A prim's own `geomModel` with the draw mode and card visibility it
/// inherits (C++ `_ModelDataSource`).
struct FlattenedGeomModel {
    prim: ContainerHandle,
    parent: ContainerHandle,
}

impl FlattenedGeomModel {
    /// The prim's own token at `name` unless empty or `inherited`, else the
    /// parent's.
    fn inherited(&self, name: &tf::Token) -> Option<DataSource> {
        if let Some(own) = self.prim.get(name) {
            let token = own
                .value()
                .and_then(openusd::vt::Value::try_as_token)
                .unwrap_or_default();
            if !token.as_str().is_empty() && token != usd_geom::INHERITED {
                return Some(own);
            }
        }
        self.parent.get(name)
    }
}

impl Container for FlattenedGeomModel {
    fn names(&self) -> Vec<tf::Token> {
        let mut names = self.prim.names();
        let parent = self.parent.names();
        for member in [geom_model::DRAW_MODE, geom_model::CARD_VISIBILITY] {
            if !names.iter().any(|n| n == member) && parent.iter().any(|n| n == member) {
                names.push(tf::Token::from(member));
            }
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name == geom_model::DRAW_MODE || name == geom_model::CARD_VISIBILITY {
            return self.inherited(name);
        }
        self.prim.get(name)
    }
}
