//! Prim adapters: what a USD prim type (or applied API schema) contributes
//! to a stage scene index prim, as UsdImaging's prim adapters.
//!
//! An adapter names the Hydra prim type, builds the data sources it
//! contributes to the prim's container, and maps a changed property to the
//! locators it dirties. A prim is served by its
//! [`entries`](AdapterRegistry::entries), strongest first, as
//! `UsdImaging_AdapterManager` orders them. Family adapters register here as
//! they land.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use openusd::tf::Token;
use openusd::usd::{self, SchemaRegistry};

use crate::hd::data_source::{DataSource, Overlay};
use crate::hd::locator::LocatorSet;
use crate::hd::tokens::prim_type;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::primvars::Custom;

/// How a prim type's adapter stands in the index's population
/// (`UsdImagingPrimAdapter::PopulationMode`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PopulationMode {
    /// The prim is a prim of the index, and so are its descendants.
    #[default]
    RepresentsSelf,
    /// The prim stands for its descendants, which are no prims of the
    /// index: a change to one invalidates the prim
    /// ([`Adapter::invalidate_from_descendant`]).
    RepresentsSelfAndDescendants,
    /// The prim is stood for by its nearest ancestor that represents its
    /// descendants; with no such ancestor it is a prim of the index.
    RepresentedByAncestor,
}

/// What one USD prim type or API schema contributes to a prim.
pub trait Adapter {
    /// The Hydra prim type for the prim, or the empty token for no opinion:
    /// the first opinion among a prim's entries wins.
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

    /// The adapters this one is made of ([`Composite`]), which a prim's
    /// entries list in its place, as C++ lists every adapter of a prim
    /// side by side; `None` for an adapter of its own.
    fn members(&self) -> Option<&[Rc<dyn Adapter>]> {
        None
    }

    /// How a prim of this type stands in the population; asked of a prim
    /// type's adapter only (`GetPopulationMode`).
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentsSelf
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

/// Adapters read as one, stronger first, as a C++ prim adapter's data source
/// builds on its base classes' (`UsdImagingDataSourceMeshPrim` over
/// `UsdImagingDataSourceGprim` over `UsdImagingDataSourcePrim`): their data
/// overlaid, the first type opinion winning, their invalidations united.
/// Its population mode is the first one among them that is not
/// [`PopulationMode::RepresentsSelf`].
pub struct Composite(pub Vec<Rc<dyn Adapter>>);

impl Adapter for Composite {
    fn prim_type(&self, ctx: &PrimContext) -> Token {
        self.0
            .iter()
            .map(|a| a.prim_type(ctx))
            .find(|t| !t.as_str().is_empty())
            .unwrap_or_default()
    }

    fn names(&self, ctx: &PrimContext) -> Vec<Token> {
        Overlay::union(self.0.iter().map(|a| a.names(ctx)))
    }

    fn get(&self, ctx: &PrimContext, name: &Token) -> Option<DataSource> {
        Overlay::resolve(self.0.iter().filter_map(|a| a.get(ctx, name)))
    }

    fn invalidate(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        let mut locators = LocatorSet::new();
        for adapter in &self.0 {
            locators.insert_set(&adapter.invalidate(ctx, name));
        }
        locators
    }

    fn invalidate_resynced(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        let mut locators = LocatorSet::new();
        for adapter in &self.0 {
            locators.insert_set(&adapter.invalidate_resynced(ctx, name));
        }
        locators
    }

    fn members(&self) -> Option<&[Rc<dyn Adapter>]> {
        Some(&self.0)
    }

    fn population_mode(&self) -> PopulationMode {
        self.0
            .iter()
            .map(|a| a.population_mode())
            .find(|m| *m != PopulationMode::RepresentsSelf)
            .unwrap_or_default()
    }

    fn invalidate_from_descendant(
        &self,
        ancestor: &usd::Prim,
        descendant: &usd::Prim,
        properties: &BTreeSet<String>,
    ) -> LocatorSet {
        let mut locators = LocatorSet::new();
        for adapter in &self.0 {
            locators.insert_set(&adapter.invalidate_from_descendant(ancestor, descendant, properties));
        }
        locators
    }
}

/// An adapter that only names a Hydra prim type.
struct Typed(&'static str);

impl Adapter for Typed {
    fn prim_type(&self, _: &PrimContext) -> Token {
        Token::from(self.0)
    }
}

/// The `LightAPI` adapter's type opinion: `light`, for a prim that applies
/// the schema (single-apply, so never an instance of it), weaker than the
/// prim type's own (`UsdImagingLightAPIAdapter::GetImagingSubprimType`).
// TODO: the light data (`UsdImagingLightAPIAdapter::GetImagingSubprimData`)
// arrives with the lux adapters.
struct LightApi;

impl Adapter for LightApi {
    fn prim_type(&self, ctx: &PrimContext) -> Token {
        if ctx.instance.is_some() {
            return Token::default();
        }
        Token::from(prim_type::LIGHT)
    }
}

/// The adapter of a prim another prim represents, contributing nothing
/// (`UsdImagingRepresentedByAncestorPrimAdapter`: shaders and node graphs).
struct RepresentedByAncestor;

impl Adapter for RepresentedByAncestor {
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentedByAncestor
    }
}

/// An adapter contributing nothing, for the prim types whose UsdImaging
/// adapters give no `UsdImagingDataSourcePrim` data.
// TODO: the render prims' own data and types (`renderSettings`,
// `renderProduct`, `renderVar`, `renderPass`) arrive with the render
// adapters.
struct Opaque;

impl Adapter for Opaque {}

/// One adapter serving a prim, with the instance name of the multiple-apply
/// API schema it serves (C++ `UsdImaging_AdapterManager::AdapterEntry`).
#[derive(Clone)]
pub struct Entry {
    pub adapter: Rc<dyn Adapter>,
    /// The applied instance name, `None` but for an instance of a
    /// multiple-apply API schema (`appliedInstanceName`).
    pub instance: Option<Token>,
}

/// The adapters of a stage scene index.
#[derive(Clone)]
pub struct AdapterRegistry {
    /// By USD prim type name (`Mesh`, `DomeLight_1`, ...).
    by_type: HashMap<Token, Rc<dyn Adapter>>,
    /// By applied API schema name (`MaterialBindingAPI`, `CollectionAPI`).
    by_api: HashMap<Token, Rc<dyn Adapter>>,
    /// Applied to every prim, stronger than any other (C++'s keyless API
    /// schema adapters).
    keyless: Vec<Rc<dyn Adapter>>,
    /// The USD types whose adapter also serves the types derived from them
    /// that have no adapter of their own (`includeDerivedPrimTypes`), in
    /// registration order.
    derived: Vec<Token>,
    /// The adapter of a prim whose type has none: the prim data
    /// (`_BasePrimAdapterAPISchemaAdapter`).
    fallback: Rc<dyn Adapter>,
}

impl AdapterRegistry {
    /// No adapters at all: a prim's only data is the fallback's.
    pub fn empty() -> Self {
        Self {
            by_type: HashMap::new(),
            by_api: HashMap::new(),
            keyless: Vec::new(),
            derived: Vec::new(),
            fallback: prim(),
        }
    }

    /// UsdImaging's adapters for the families read so far: the geometry
    /// types over the data every prim carries (transform, primvars,
    /// visibility, purpose, extent, prim info and origin).
    pub fn standard() -> Self {
        use crate::usd_imaging::{curves, geom_subset, implicit, mesh, nurbs_patch};
        let mut registry = Self::empty();
        let gprim = |custom: Custom, adapter: Rc<dyn Adapter>| -> Rc<dyn Adapter> {
            let mut adapters = prim_data(custom);
            adapters.push(adapter);
            Rc::new(Composite(adapters))
        };
        registry.set_type("Mesh", gprim(Custom::MESH, Rc::new(mesh::MeshAdapter)));
        registry.set_type("BasisCurves", gprim(Custom::CURVES, Rc::new(curves::BASIS_CURVES)));
        registry.set_type(
            "NurbsCurves",
            gprim(Custom::NURBS_CURVES, Rc::new(curves::NURBS_CURVES)),
        );
        registry.set_type(
            "NurbsPatch",
            gprim(Custom::NURBS_PATCH, Rc::new(nurbs_patch::NURBS_PATCH)),
        );
        registry.set_type("Points", gprim(Custom::POINTS, Rc::new(Typed(prim_type::POINTS))));
        for (usd, adapter) in [
            ("Sphere", implicit::SPHERE),
            ("Cube", implicit::CUBE),
            ("Cone", implicit::CONE),
            ("Cylinder", implicit::CYLINDER),
            ("Cylinder_1", implicit::CYLINDER_1),
            ("Capsule", implicit::CAPSULE),
            ("Capsule_1", implicit::CAPSULE_1),
            ("Plane", implicit::PLANE),
        ] {
            registry.set_type(usd, gprim(Custom::GPRIM, Rc::new(adapter)));
        }
        let mut subset = prim_data(Custom::None);
        subset.push(Rc::new(geom_subset::GeomSubsetAdapter));
        registry.set_type("GeomSubset", Rc::new(Composite(subset)));
        registry.set_type("PointInstancer", Rc::new(Composite(prim_data(Custom::Instancer))));
        for usd in ["Shader", "NodeGraph"] {
            registry.set_type(usd, Rc::new(RepresentedByAncestor));
        }
        for usd in ["RenderSettings", "RenderProduct", "RenderVar", "RenderPass"] {
            registry.set_type(usd, Rc::new(Opaque));
        }
        registry.add_api("LightAPI", Rc::new(LightApi));
        registry
    }

    /// Sets the adapter for prims of USD type `usd_type`.
    pub fn set_type(&mut self, usd_type: &str, adapter: Rc<dyn Adapter>) {
        self.by_type.insert(Token::from(usd_type), adapter);
    }

    /// Sets the adapter for prims of USD type `usd_type` and of every type
    /// derived from it that has no adapter of its own (UsdImaging's
    /// `includeDerivedPrimTypes`).
    pub fn set_type_and_derived(&mut self, usd_type: &str, adapter: Rc<dyn Adapter>) {
        self.set_type(usd_type, adapter);
        if !self.derived.iter().any(|t| t == usd_type) {
            self.derived.push(Token::from(usd_type));
        }
    }

    /// Sets the adapter for prims that apply `api`, each instance of a
    /// multiple-apply schema served on its own.
    pub fn add_api(&mut self, api: &str, adapter: Rc<dyn Adapter>) {
        self.by_api.insert(Token::from(api), adapter);
    }

    /// Adds an adapter applied to every prim but the absolute root, stronger
    /// than the others (C++'s keyless API schema adapters).
    pub fn add_keyless(&mut self, adapter: Rc<dyn Adapter>) {
        self.keyless.push(adapter);
    }

    /// The adapter serving prims of `prim`'s type: its schema type's (as
    /// `fallbackPrimTypes` maps it), else that of the first type registered
    /// with its derived types that it derives from, else none.
    pub fn type_adapter(&self, prim: &usd::Prim) -> Option<&Rc<dyn Adapter>> {
        let info = prim.prim_type_info().ok()?;
        let schema_type = info.schema_type_name();
        if let Some(adapter) = self.by_type.get(schema_type) {
            return Some(adapter);
        }
        if schema_type.as_str().is_empty() {
            return None;
        }
        self.derived
            .iter()
            .find(|base| prim.is_a(base.as_str()).unwrap_or(false))
            .and_then(|base| self.by_type.get(base))
    }

    /// The adapters serving `prim`, strongest first, as
    /// `UsdImaging_AdapterManager::_ComputeAdapters` orders them: the keyless
    /// ones, its type's ([`type_adapter`](Self::type_adapter)) or the
    /// fallback, then each applied API schema's in the composed order of the
    /// prim definition, auto-applied schemas included. A [`Composite`] is
    /// listed as its members. Depends on the prim's type information alone.
    pub fn entries(&self, prim: &usd::Prim) -> Vec<Entry> {
        let mut entries = Vec::new();
        for adapter in &self.keyless {
            push_flat(&mut entries, adapter, None);
        }
        push_flat(&mut entries, self.type_adapter(prim).unwrap_or(&self.fallback), None);
        if let Ok(info) = prim.prim_type_info() {
            for schema in info.prim_definition().applied_api_schemas() {
                let (api, instance) = SchemaRegistry::type_name_and_instance(schema);
                if let Some(adapter) = self.by_api.get(&api) {
                    push_flat(&mut entries, adapter, instance);
                }
            }
        }
        entries
    }
}

/// Appends `adapter` to `entries`, a [`Composite`] as its members.
fn push_flat(entries: &mut Vec<Entry>, adapter: &Rc<dyn Adapter>, instance: Option<Token>) {
    match adapter.members() {
        Some(members) => {
            for member in members {
                push_flat(entries, member, instance.clone());
            }
        }
        None => entries.push(Entry {
            adapter: adapter.clone(),
            instance,
        }),
    }
}

/// The data every prim carries (`UsdImagingDataSourcePrim`): transform,
/// primvars, visibility, purpose and extent, prim info and origin. The
/// adapter of a prim whose type has none.
pub fn prim() -> Rc<dyn Adapter> {
    Rc::new(Composite(prim_data(Custom::None)))
}

/// The adapters of [`prim`]'s data, with the primvars read from attributes
/// (`points`, ...) that `custom` adds (`UsdImagingDataSourceGprim`'s custom
/// primvars, or a point instancer's instance data). A type's adapter
/// composes them with its own in one [`Composite`].
fn prim_data(custom: Custom) -> Vec<Rc<dyn Adapter>> {
    use crate::usd_imaging::{imageable, prim_info, prim_origin, primvars, xform};
    vec![
        Rc::new(xform::XformAdapter),
        Rc::new(primvars::PrimvarsAdapter(custom)),
        Rc::new(imageable::ImageableAdapter),
        Rc::new(prim_info::PrimInfoAdapter),
        Rc::new(prim_origin::PrimOriginAdapter),
    ]
}
