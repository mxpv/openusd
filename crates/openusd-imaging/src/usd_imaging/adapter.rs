//! Prim adapters: what a USD prim type (or applied API schema) contributes
//! to a stage scene index prim, as UsdImaging's prim adapters.
//!
//! An adapter names the Hydra prim type, builds the data sources it
//! contributes to the prim's container, and maps a changed property to the
//! locators it dirties. Family adapters register here as they land.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use openusd::tf::Token;
use openusd::usd;

use crate::hd::data_source::DataSource;
use crate::hd::locator::LocatorSet;
use crate::hd::tokens::prim_type;
use crate::usd_imaging::PrimContext;

/// What one USD prim type or API schema contributes to a prim.
pub trait Adapter {
    /// The Hydra prim type for a prim of this USD type. Ignored for API
    /// schema adapters.
    fn prim_type(&self, _ctx: &PrimContext) -> Token {
        Token::default()
    }

    /// The names of the data sources this adapter contributes.
    fn names(&self, _ctx: &PrimContext) -> Vec<Token> {
        Vec::new()
    }

    /// The data source named `name`, if this adapter contributes it.
    fn get(&self, _ctx: &PrimContext, _name: &Token) -> Option<DataSource> {
        None
    }

    /// The locators a change to the property `name` dirties (UsdImaging's
    /// `Update` invalidation: a value or metadata change).
    fn invalidate(&self, _ctx: &PrimContext, _name: &str) -> LocatorSet {
        LocatorSet::new()
    }

    /// The locators the property `name` coming or going dirties (UsdImaging's
    /// `Resync` invalidation); [`invalidate`](Self::invalidate)'s unless the
    /// adapter tells them apart.
    fn invalidate_resynced(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        self.invalidate(ctx, name)
    }

    /// Whether a prim of this type stands for its descendants, which are
    /// then no prims of the index (`RepresentsSelfAndDescendents`).
    fn represents_self_and_descendants(&self) -> bool {
        false
    }

    /// What a change to `properties` of `descendant` dirties on `ancestor`,
    /// a prim of this type that represents it
    /// (`InvalidateImagingSubprimFromDescendent`).
    fn invalidate_from_descendant(
        &self,
        _ancestor: &usd::Prim,
        _descendant: &usd::Prim,
        _properties: &BTreeSet<String>,
    ) -> LocatorSet {
        LocatorSet::new()
    }
}

/// An adapter that only names a Hydra prim type.
struct Typed(Token);

impl Adapter for Typed {
    fn prim_type(&self, _: &PrimContext) -> Token {
        self.0.clone()
    }
}

/// The adapters of a stage scene index.
#[derive(Clone)]
pub struct AdapterRegistry {
    /// By USD prim type name (`Mesh`, `DomeLight_1`, ...).
    by_type: HashMap<String, Rc<dyn Adapter>>,
    /// By applied API schema name (`MaterialBindingAPI`, `CollectionAPI`).
    by_api: Vec<(String, Rc<dyn Adapter>)>,
    /// Applied to every prim (transform, visibility, ...).
    base: Vec<Rc<dyn Adapter>>,
    /// The USD types whose adapter also serves the types derived from them
    /// that have no adapter of their own (`includeDerivedPrimTypes`), in
    /// registration order.
    derived: Vec<String>,
}

impl AdapterRegistry {
    /// No adapters at all.
    pub fn empty() -> Self {
        Self {
            by_type: HashMap::new(),
            by_api: Vec::new(),
            base: Vec::new(),
            derived: Vec::new(),
        }
    }

    /// UsdImaging's adapters for the families read so far: the data every
    /// prim carries (transform, primvars, visibility, purpose, extent, prim
    /// info and origin, the root's scene globals) and the geometry types.
    pub fn standard() -> Self {
        let mut registry = Self::empty();
        registry.add_base(Rc::new(crate::usd_imaging::globals::SceneGlobalsAdapter));
        registry.add_base(Rc::new(crate::usd_imaging::xform::XformAdapter));
        registry.add_base(Rc::new(crate::usd_imaging::primvars::PrimvarsAdapter));
        registry.add_base(Rc::new(crate::usd_imaging::imageable::ImageableAdapter));
        registry.add_base(Rc::new(crate::usd_imaging::prim_info::PrimInfoAdapter));
        registry.add_base(Rc::new(crate::usd_imaging::prim_origin::PrimOriginAdapter));
        for (usd, hydra) in USD_TO_HYDRA_TYPES {
            registry.set_type(usd, Rc::new(Typed(Token::from(*hydra))));
        }
        registry.set_type("Mesh", Rc::new(crate::usd_imaging::mesh::MeshAdapter));
        registry.set_type(
            "GeomSubset",
            Rc::new(crate::usd_imaging::geom_subset::GeomSubsetAdapter),
        );
        registry.set_type("BasisCurves", Rc::new(crate::usd_imaging::curves::BASIS_CURVES));
        registry.set_type("NurbsCurves", Rc::new(crate::usd_imaging::curves::NURBS_CURVES));
        registry.set_type("NurbsPatch", Rc::new(crate::usd_imaging::nurbs_patch::NURBS_PATCH));
        {
            use crate::usd_imaging::implicit::*;
            for (usd, adapter) in [
                ("Sphere", SPHERE),
                ("Cube", CUBE),
                ("Cone", CONE),
                ("Cylinder", CYLINDER),
                ("Cylinder_1", CYLINDER_1),
                ("Capsule", CAPSULE),
                ("Capsule_1", CAPSULE_1),
                ("Plane", PLANE),
            ] {
                registry.set_type(usd, Rc::new(adapter));
            }
        }
        registry
    }

    /// Sets the adapter for prims of USD type `usd_type`.
    pub fn set_type(&mut self, usd_type: &str, adapter: Rc<dyn Adapter>) {
        self.by_type.insert(usd_type.to_owned(), adapter);
    }

    /// Sets the adapter for prims of USD type `usd_type` and of every type
    /// derived from it that has no adapter of its own (UsdImaging's
    /// `includeDerivedPrimTypes`).
    pub fn set_type_and_derived(&mut self, usd_type: &str, adapter: Rc<dyn Adapter>) {
        self.set_type(usd_type, adapter);
        if !self.derived.iter().any(|t| t == usd_type) {
            self.derived.push(usd_type.to_owned());
        }
    }

    /// The first type registered with its derived types for which `is_a`
    /// holds.
    pub fn derived_base(&self, is_a: impl Fn(&str) -> bool) -> Option<&str> {
        self.derived.iter().map(String::as_str).find(|base| is_a(base))
    }

    /// Adds an adapter for prims that apply `api` (an instance of a
    /// multiple-apply schema matches its base name).
    pub fn add_api(&mut self, api: &str, adapter: Rc<dyn Adapter>) {
        self.by_api.push((api.to_owned(), adapter));
    }

    /// Adds an adapter applied to every prim.
    pub fn add_base(&mut self, adapter: Rc<dyn Adapter>) {
        self.base.push(adapter);
    }

    /// The adapter of a USD type, if any.
    pub fn for_type(&self, usd_type: &str) -> Option<&Rc<dyn Adapter>> {
        self.by_type.get(usd_type)
    }

    /// The adapters that apply to a prim of `usd_type` with `apis` applied:
    /// the base adapters, then the type's, then each matching API schema's.
    pub fn for_prim(&self, usd_type: &str, apis: &[Token]) -> Vec<Rc<dyn Adapter>> {
        let mut adapters = self.base.clone();
        if let Some(a) = self.by_type.get(usd_type) {
            adapters.push(a.clone());
        }
        for (api, adapter) in &self.by_api {
            let applied = apis
                .iter()
                .any(|a| a.as_str() == api || a.as_str().split_once(':').is_some_and(|(base, _)| base == api));
            if applied {
                adapters.push(adapter.clone());
            }
        }
        adapters
    }
}

/// USD prim types and the Hydra prim types they become.
const USD_TO_HYDRA_TYPES: &[(&str, &str)] = &[
    ("Mesh", prim_type::MESH),
    ("BasisCurves", prim_type::BASIS_CURVES),
    ("NurbsCurves", prim_type::NURBS_CURVES),
    ("NurbsPatch", prim_type::NURBS_PATCH),
    ("Points", prim_type::POINTS),
    ("Sphere", prim_type::SPHERE),
    ("Cube", prim_type::CUBE),
    ("Cone", prim_type::CONE),
    ("Cylinder", prim_type::CYLINDER),
    ("Cylinder_1", prim_type::CYLINDER),
    ("Capsule", prim_type::CAPSULE),
    ("Capsule_1", prim_type::CAPSULE),
    ("Plane", prim_type::PLANE),
    ("GeomSubset", prim_type::GEOM_SUBSET),
];
