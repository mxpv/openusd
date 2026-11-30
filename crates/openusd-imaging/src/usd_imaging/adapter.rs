//! Prim adapters: what a USD prim type (or applied API schema) contributes
//! to a stage scene index prim, as UsdImaging's prim adapters.
//!
//! An adapter names the Hydra prim type, builds the data sources it
//! contributes to the prim's container, and maps a changed property to the
//! locators it dirties. A prim is served by its
//! [`adapters`](AdapterRegistry::adapters), strongest first, as
//! `UsdImaging_AdapterManager` orders them. Family adapters register here as
//! they land.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use openusd::{tf, usd};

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
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::default()
    }

    /// The names of the data sources this adapter contributes.
    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        Vec::new()
    }

    /// The data source named `name`, if this adapter contributes it.
    fn get(&self, _ctx: &PrimContext, _name: &tf::Token) -> Option<DataSource> {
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

    /// How a prim of this type stands in the population; asked of a prim
    /// type's adapter only (`GetPopulationMode`).
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentsSelf
    }

    /// What a change to `properties` of `descendant` dirties on `ancestor`,
    /// a prim of this type that represents it: the properties came or went
    /// where `resync`, changed otherwise
    /// (`InvalidateImagingSubprimFromDescendent` and its invalidation type).
    fn invalidate_from_descendant(
        &self,
        _ancestor: &usd::Prim,
        _descendant: &usd::Prim,
        _properties: &BTreeSet<String>,
        _resync: bool,
    ) -> LocatorSet {
        LocatorSet::new()
    }
}

/// Adapters read as one, stronger first, as a C++ prim adapter's data source
/// builds on its base classes' (`UsdImagingDataSourceMeshPrim` over
/// `UsdImagingDataSourceGprim` over `UsdImagingDataSourcePrim`): one entry
/// of a prim, its members' data overlaid, the first type opinion winning,
/// their invalidations united. Its population mode is the first one among
/// them that is not [`PopulationMode::RepresentsSelf`].
pub struct Composite(pub Vec<Rc<dyn Adapter>>);

impl Adapter for Composite {
    fn prim_type(&self, ctx: &PrimContext) -> tf::Token {
        first_type(self.0.iter().map(|a| a.prim_type(ctx)))
    }

    fn names(&self, ctx: &PrimContext) -> Vec<tf::Token> {
        Overlay::union(self.0.iter().map(|a| a.names(ctx)))
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        Overlay::resolve(self.0.iter().filter_map(|a| a.get(ctx, name)))
    }

    fn invalidate(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        unite(self.0.iter().map(|a| a.invalidate(ctx, name)))
    }

    fn invalidate_resynced(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        unite(self.0.iter().map(|a| a.invalidate_resynced(ctx, name)))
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
        resync: bool,
    ) -> LocatorSet {
        unite(
            self.0
                .iter()
                .map(|a| a.invalidate_from_descendant(ancestor, descendant, properties, resync)),
        )
    }
}

/// An adapter that only names a Hydra prim type.
struct Typed(&'static str);

impl Adapter for Typed {
    fn prim_type(&self, _: &PrimContext) -> tf::Token {
        tf::Token::new(self.0)
    }
}

/// The `LightAPI` adapter's type opinion: `light`, for a prim that applies
/// the schema (single-apply, so never an instance of it), weaker than the
/// prim type's own (`UsdImagingLightAPIAdapter::GetImagingSubprimType`). Its
/// data is [`crate::usd_imaging::light::LightAdapter`]'s.
struct LightApi;

impl Adapter for LightApi {
    fn prim_type(&self, ctx: &PrimContext) -> tf::Token {
        if ctx.instance.is_some() {
            return tf::Token::default();
        }
        tf::Token::new(prim_type::LIGHT)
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

/// One adapter serving a prim, with the instance name of the multiple-apply
/// API schema it serves (C++ `UsdImaging_AdapterManager::AdapterEntry`).
#[derive(Clone)]
pub struct Entry {
    pub adapter: Rc<dyn Adapter>,
    /// The applied instance name, `None` but for an instance of a
    /// multiple-apply API schema (`appliedInstanceName`).
    pub instance: Option<tf::Token>,
}

/// The adapters serving one prim type (C++
/// `UsdImaging_AdapterManager::AdaptersEntry`).
pub struct Adapters {
    /// The prim type's own adapter, `None` where the type has none (the
    /// fallback serves it among the entries).
    pub primary: Option<Rc<dyn Adapter>>,
    /// Every adapter serving the prim, strongest first.
    pub entries: Vec<Entry>,
}

impl Adapters {
    /// How a prim of the type stands in the population, by its type's
    /// adapter; a type with none represents itself.
    pub fn population_mode(&self) -> PopulationMode {
        self.primary.as_ref().map(|a| a.population_mode()).unwrap_or_default()
    }
}

/// The adapters of a stage scene index.
#[derive(Clone)]
pub struct AdapterRegistry {
    /// By USD prim type name (`Mesh`, `DomeLight_1`, ...).
    by_type: HashMap<tf::Token, Rc<dyn Adapter>>,
    /// By applied API schema name (`MaterialBindingAPI`, `CollectionAPI`).
    by_api: HashMap<tf::Token, Rc<dyn Adapter>>,
    /// Applied to every prim, stronger than any other (C++'s keyless API
    /// schema adapters).
    keyless: Vec<Rc<dyn Adapter>>,
    /// The USD types whose adapter also serves the types derived from them
    /// that have no adapter of their own (`includeDerivedPrimTypes`).
    derived: Vec<tf::Token>,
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

    /// UsdImaging's adapters: each type's over the data every prim carries
    /// (transform, primvars, visibility, purpose, extent, model, prim info
    /// and origin), as its C++ data source builds on
    /// `UsdImagingDataSourcePrim`, and the API schemas'.
    pub fn standard() -> Self {
        use crate::usd_imaging::{
            camera, collection, coord_sys, curves, geom_subset, implicit, light, material, material_binding, mesh,
            model, nurbs_patch, particle_field, point_instancer, render, volume,
        };
        let mut registry = Self::empty();
        // A type's own data over the data every prim carries.
        let with_prim_data = |custom: Custom, adapter: Rc<dyn Adapter>| -> Rc<dyn Adapter> {
            let mut adapters = prim_data(custom);
            adapters.push(adapter);
            Rc::new(Composite(adapters))
        };
        registry.set_type("Mesh", with_prim_data(Custom::MESH, Rc::new(mesh::MESH)));
        registry.set_type(
            "BasisCurves",
            with_prim_data(Custom::CURVES, Rc::new(curves::BASIS_CURVES)),
        );
        registry.set_type(
            "NurbsCurves",
            with_prim_data(Custom::NURBS_CURVES, Rc::new(curves::NURBS_CURVES)),
        );
        registry.set_type(
            "NurbsPatch",
            with_prim_data(Custom::NURBS_PATCH, Rc::new(nurbs_patch::NURBS_PATCH)),
        );
        registry.set_type(
            "Points",
            with_prim_data(Custom::POINTS, Rc::new(Typed(prim_type::POINTS))),
        );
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
            registry.set_type(usd, with_prim_data(Custom::GPRIM, Rc::new(adapter)));
        }
        registry.set_type(
            "GeomSubset",
            with_prim_data(Custom::None, Rc::new(geom_subset::GeomSubsetAdapter)),
        );
        registry.set_type(
            "PointInstancer",
            with_prim_data(Custom::Instancer, Rc::new(point_instancer::PointInstancerAdapter)),
        );
        registry.set_type_and_derived(
            particle_field::PARTICLE_FIELD,
            with_prim_data(Custom::ParticleField, Rc::new(particle_field::ParticleFieldAdapter)),
        );
        registry.set_type("Volume", with_prim_data(Custom::GPRIM, Rc::new(volume::VolumeAdapter)));
        registry.set_type("Camera", with_prim_data(Custom::None, Rc::new(camera::CameraAdapter)));
        registry.set_type(
            "Material",
            with_prim_data(Custom::None, Rc::new(material::MaterialAdapter)),
        );
        for (usd, hydra) in [
            ("SphereLight", prim_type::SPHERE_LIGHT),
            ("RectLight", prim_type::RECT_LIGHT),
            ("DiskLight", prim_type::DISK_LIGHT),
            ("CylinderLight", prim_type::CYLINDER_LIGHT),
            ("DistantLight", prim_type::DISTANT_LIGHT),
            ("DomeLight", prim_type::DOME_LIGHT),
            ("DomeLight_1", prim_type::DOME_LIGHT),
        ] {
            registry.set_type(usd, with_prim_data(Custom::None, Rc::new(Typed(hydra))));
        }
        registry.set_type_and_derived(
            "LightFilter",
            with_prim_data(Custom::None, Rc::new(light::LightFilterAdapter)),
        );
        registry.set_type(
            "PluginLightFilter",
            with_prim_data(Custom::None, Rc::new(light::LightFilterAdapter)),
        );
        for usd in ["Shader", "NodeGraph"] {
            registry.set_type(usd, Rc::new(RepresentedByAncestor));
        }
        registry.set_type(
            "OpenVDBAsset",
            with_prim_data(Custom::None, Rc::new(volume::OPENVDB_ASSET)),
        );
        registry.set_type(
            "Field3DAsset",
            with_prim_data(Custom::None, Rc::new(volume::FIELD3D_ASSET)),
        );
        // The render prims' data alone, without the prim data.
        registry.set_type("RenderSettings", Rc::new(render::SETTINGS));
        registry.set_type("RenderProduct", Rc::new(render::PRODUCT));
        registry.set_type("RenderVar", Rc::new(render::VAR));
        registry.set_type("RenderPass", Rc::new(render::PASS));
        registry.add_api(
            "LightAPI",
            Rc::new(Composite(vec![Rc::new(LightApi), Rc::new(light::LightAdapter)])),
        );
        registry.add_api("MaterialBindingAPI", Rc::new(material_binding::MaterialBindingAdapter));
        registry.add_api("GeomModelAPI", Rc::new(model::GeomModelAdapter));
        registry.add_api("CollectionAPI", Rc::new(collection::CollectionsAdapter));
        registry.add_api("CoordSysAPI", Rc::new(coord_sys::CoordSysAdapter));
        registry
    }

    /// Sets the adapter for prims of USD type `usd_type`.
    pub fn set_type(&mut self, usd_type: &str, adapter: Rc<dyn Adapter>) {
        self.by_type.insert(tf::Token::from(usd_type), adapter);
    }

    /// Sets the adapter for prims of USD type `usd_type` and of every type
    /// derived from it that has no adapter of its own, nor a nearer base
    /// type with one (UsdImaging's `includeDerivedPrimTypes`).
    pub fn set_type_and_derived(&mut self, usd_type: &str, adapter: Rc<dyn Adapter>) {
        self.set_type(usd_type, adapter);
        if !self.derived.iter().any(|t| t == usd_type) {
            self.derived.push(tf::Token::from(usd_type));
        }
    }

    /// Sets the adapter for prims that apply `api`, each instance of a
    /// multiple-apply schema served on its own.
    pub fn add_api(&mut self, api: &str, adapter: Rc<dyn Adapter>) {
        self.by_api.insert(tf::Token::from(api), adapter);
    }

    /// Adds an adapter applied to every prim but the absolute root, stronger
    /// than the others (C++'s keyless API schema adapters).
    pub fn add_keyless(&mut self, adapter: Rc<dyn Adapter>) {
        self.keyless.push(adapter);
    }

    /// The adapter of `prim`'s type: its schema type's (as
    /// `fallbackPrimTypes` maps it), else that of the nearest base type
    /// that has one, where that one serves its derived types (C++
    /// `UsdImagingAdapterRegistry` hands such an adapter down to the types
    /// below it that have none), else none.
    pub fn type_adapter(&self, prim: &usd::Prim) -> Option<Rc<dyn Adapter>> {
        let info = prim.prim_type_info().ok()?;
        let schema_type = info.schema_type_name();
        if let Some(adapter) = self.by_type.get(schema_type) {
            return Some(adapter.clone());
        }
        if self.derived.is_empty() || schema_type.as_str().is_empty() {
            return None;
        }
        let registry = prim.stage().schema_registry();
        let base = registry
            .ancestors(schema_type)
            .into_iter()
            .find(|base| *base != schema_type && self.by_type.contains_key(*base))?;
        self.derived.contains(base).then(|| self.by_type[base].clone())
    }

    /// The adapters serving `prim`, strongest first, as
    /// `UsdImaging_AdapterManager::_ComputeAdapters` orders them: the keyless
    /// ones, its type's ([`type_adapter`](Self::type_adapter)) or the
    /// fallback, then each applied API schema's in the composed order of the
    /// prim definition, auto-applied schemas included. Depends on the prim's
    /// type information alone.
    pub fn adapters(&self, prim: &usd::Prim) -> Adapters {
        let entry = |adapter: &Rc<dyn Adapter>, instance| Entry {
            adapter: adapter.clone(),
            instance,
        };
        let primary = self.type_adapter(prim);
        let mut entries: Vec<Entry> = self.keyless.iter().map(|a| entry(a, None)).collect();
        entries.push(entry(primary.as_ref().unwrap_or(&self.fallback), None));
        if let Ok(info) = prim.prim_type_info() {
            for schema in info.prim_definition().applied_api_schemas() {
                let (api, instance) = usd::SchemaRegistry::type_name_and_instance(schema);
                if let Some(adapter) = self.by_api.get(&api) {
                    entries.push(entry(adapter, instance));
                }
            }
        }
        Adapters { primary, entries }
    }
}

/// The data every prim carries (`UsdImagingDataSourcePrim`): transform,
/// primvars, visibility, purpose and extent, model, prim info and origin. The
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
        Rc::new(crate::usd_imaging::model::ModelAdapter),
    ]
}

/// The first type opinion among `types`, the empty token for none
/// (`_GetImagingSubprimType`: the strongest non-empty opinion wins).
pub(crate) fn first_type(types: impl IntoIterator<Item = tf::Token>) -> tf::Token {
    types.into_iter().find(|t| !t.as_str().is_empty()).unwrap_or_default()
}

/// The union of `sets`.
fn unite(sets: impl Iterator<Item = LocatorSet>) -> LocatorSet {
    let mut locators = LocatorSet::new();
    for set in sets {
        locators.insert_set(&set);
    }
    locators
}
