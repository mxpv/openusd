//! `LightLinkingSceneIndex`: light linking resolved into categories, a port
//! of `HdsiLightLinkingSceneIndex` and its cache.
//!
//! The index reads the linking collections of lights (`lightLink`,
//! `shadowLink`) and light filters (`filterLink`, `shadowLink`) from
//! `collections/<name>/membershipExpression`, and judges them over its
//! input scene index with Hydra's collection predicates
//! ([`CollectionExpressionEvaluator`]). Collections with equal expressions
//! share a category id `group_<n>`, `n` counting the distinct non-trivial
//! expressions in the order they are first met; a trivial expression
//! (everything, or everything but properties) is not tracked and has the
//! empty id. Then:
//!
//! - a light or light filter's `light` names `lightLink`, `shadowLink` and
//!   `lightFilterLink` (from `filterLink`), each the id of that collection
//!   when the prim has it in `collections`, the empty id when it is trivial;
//! - a prim of a Hydra geometry (rprim) type that no instancer instances has
//!   `categories`: the ids of the collections that include it, absent when
//!   none does;
//! - a native instancer has `instanceCategories`, one entry per instance
//!   location judged at that location, and `__dependencies` making it
//!   depend on each instance's `categories`; a point instancer has
//!   `categories`, judged at its own path, for all its instances.
//!
//! When a linking collection comes, goes or changes, the prims its old and
//! new expressions match are dirtied at `categories` (an instancer's
//! `instanceCategories` follows through dependency forwarding), and the
//! light at `light/<collection name>` when the collection's id changed. A
//! light added with trivial collections dirties nothing. As Hydra's, a
//! light added again with a linking collection now trivial, or added or
//! dirtied with one now gone, keeps that collection's id until it is
//! removed or stops being a light.
//!
//! It is a filter a consumer adds over its terminal scene index (hdPrman and
//! arnold-usd add it at phase 4, `AtStart`), not part of UsdImaging's chain.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::mem;
use std::rc::{Rc, Weak};

use openusd::sdf::path_expr::SetOp;
use openusd::{sdf, tf, vt};

use crate::hd::collection::{CollectionExpressionEvaluator, MatchKind};
use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, ContainerHandle, DataSource, Overlay, Vector, locate};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle, paths_under, prim_view,
    renamed_as_removed_and_added,
};
use crate::hd::schema::{DependencySchema, member_container};
use crate::hd::tokens::light::{FILTER_LINK, LIGHT_FILTER_LINK, LIGHT_LINK, SHADOW_LINK};
use crate::hd::tokens::{collections, dependencies, instancing, light, prim_type};

/// The linking collections a light or light filter may author
/// (`_GetAllLinkingCollectionNames`).
const ALL_COLLECTIONS: [&str; 3] = [LIGHT_LINK, SHADOW_LINK, FILTER_LINK];
/// The members of `light` holding the collections' ids
/// (`_GetLightLinkingSchemaTokens`).
const LIGHT_MEMBERS: [&str; 3] = [LIGHT_LINK, SHADOW_LINK, LIGHT_FILTER_LINK];

/// The prim types the index treats as lights, light filters and geometry
/// (`HdsiLightLinkingSceneIndexTokens`' input arguments).
#[derive(Clone, Debug)]
pub struct LightLinkingPrimTypes {
    /// The types whose `lightLink` and `shadowLink` are read
    /// (`lightPrimTypes`).
    pub lights: Vec<tf::Token>,
    /// The types whose `filterLink` and `shadowLink` are read
    /// (`lightFilterPrimTypes`).
    pub light_filters: Vec<tf::Token>,
    /// The types that get `categories` (`geometryPrimTypes`).
    pub geometry: Vec<tf::Token>,
}

impl Default for LightLinkingPrimTypes {
    /// Hydra's: `HdLightTypeTokens`, `HdLightFilterTypeTokens` and
    /// `HdRprimTypeTokens`.
    fn default() -> Self {
        let tokens = |names: &[&str]| names.iter().map(|n| tf::Token::from(*n)).collect();
        Self {
            lights: tokens(&[
                prim_type::CYLINDER_LIGHT,
                prim_type::DISK_LIGHT,
                prim_type::DISTANT_LIGHT,
                prim_type::DOME_LIGHT,
                prim_type::LIGHT,
                prim_type::MESH_LIGHT,
                prim_type::PLUGIN_LIGHT,
                prim_type::RECT_LIGHT,
                prim_type::SIMPLE_LIGHT,
                prim_type::SPHERE_LIGHT,
            ]),
            light_filters: tokens(&[prim_type::LIGHT_FILTER]),
            geometry: tokens(&[
                prim_type::CAPSULE,
                prim_type::CONE,
                prim_type::CUBE,
                prim_type::CYLINDER,
                prim_type::GEOM_SUBSET,
                prim_type::MESH,
                prim_type::TET_MESH,
                prim_type::NURBS_PATCH,
                prim_type::BASIS_CURVES,
                prim_type::NURBS_CURVES,
                prim_type::PARTICLE_FIELD,
                prim_type::PLANE,
                prim_type::POINTS,
                prim_type::SPHERE,
                prim_type::VOLUME,
                prim_type::MODEL,
            ]),
        }
    }
}

/// A scene index resolving light linking into categories.
pub struct LightLinkingSceneIndex {
    input: SceneIndexHandle,
    cache: Rc<RefCell<Cache>>,
    types: LightLinkingPrimTypes,
    /// The lights and light filters seen added (`_lightAndFilterPrimPaths`).
    lights_and_filters: RefCell<BTreeSet<sdf::Path>>,
    was_populated: Cell<bool>,
    observers: Observers,
}

impl crate::hd::scene_index_plugin::RendererFilter {
    /// Light linking ([`LightLinkingSceneIndex`]) at phase 4, `AtStart`, as
    /// hdPrman and arnold-usd register it.
    pub fn light_linking() -> Self {
        Self::new(4, crate::hd::scene_index_plugin::InsertionOrder::AtStart, |input| {
            let index: SceneIndexHandle = LightLinkingSceneIndex::new(input);
            index
        })
    }
}

impl LightLinkingSceneIndex {
    /// A light linking index over `input`, with Hydra's prim types.
    pub fn new(input: SceneIndexHandle) -> Rc<Self> {
        Self::with_prim_types(input, LightLinkingPrimTypes::default())
    }

    /// A light linking index over `input` treating `types` as lights,
    /// light filters and geometry.
    ///
    /// Hydra's index learns its lights from added notices only. This index
    /// may be built over an input already populated, so the lights
    /// and filters it holds are read now, as a first population (which
    /// dirties nothing).
    pub fn with_prim_types(input: SceneIndexHandle, types: LightLinkingPrimTypes) -> Rc<Self> {
        let index = Rc::new(Self {
            input: input.clone(),
            cache: Rc::new(RefCell::new(Cache::new(input.clone()))),
            types,
            lights_and_filters: RefCell::new(BTreeSet::new()),
            was_populated: Cell::new(false),
            observers: Observers::default(),
        });
        input.add_observer(Rc::downgrade(&(index.clone() as Rc<dyn Observer>)));
        index.populate();
        index
    }

    fn populate(&self) {
        // Parents first, as population notices come.
        let mut paths = prim_view(self.input.as_ref(), &sdf::Path::abs_root())
            .skip(1)
            .peekable();
        if paths.peek().is_none() {
            return;
        }
        self.was_populated.set(true);
        for path in paths {
            let ty = self.input.prim(&path).ty;
            self.track(&path, &ty);
        }
        self.cache.borrow_mut().invalidate(true);
    }

    fn is_light(&self, ty: &tf::Token) -> bool {
        self.types.lights.contains(ty)
    }

    fn is_light_filter(&self, ty: &tf::Token) -> bool {
        self.types.light_filters.contains(ty)
    }

    fn is_geometry(&self, ty: &tf::Token) -> bool {
        self.types.geometry.contains(ty)
    }

    /// Tracks a prim added with type `ty`: a light's or light filter's
    /// collections are processed, and a tracked prim that is no longer one
    /// forgets its collections.
    fn track(&self, path: &sdf::Path, ty: &tf::Token) {
        if self.is_light(ty) {
            self.lights_and_filters.borrow_mut().insert(path.clone());
            self.process_added(path, &[LIGHT_LINK, SHADOW_LINK]);
        } else if self.is_light_filter(ty) {
            self.lights_and_filters.borrow_mut().insert(path.clone());
            self.process_added(path, &[FILTER_LINK, SHADOW_LINK]);
        } else if self.lights_and_filters.borrow_mut().remove(path) {
            let mut cache = self.cache.borrow_mut();
            for name in ALL_COLLECTIONS {
                cache.remove_collection(path, name);
            }
        }
    }

    /// `_ProcessAddedLightOrFilter`: trivial expressions are skipped.
    fn process_added(&self, path: &sdf::Path, names: &[&str]) {
        let Some(data) = self.input.prim(path).data else {
            return;
        };
        for name in names {
            let Some(expression) = membership_expression(&data, name) else {
                continue;
            };
            if is_trivial(&expression) {
                continue;
            }
            self.cache.borrow_mut().process_collection(path, name, expression);
        }
    }

    /// The queued invalidation, unless no one observes the index (whose
    /// notices would go nowhere).
    fn invalidate(&self, populating: bool) -> Vec<Dirtied> {
        let populating = populating || self.observers.is_empty();
        self.cache.borrow_mut().invalidate(populating)
    }
}

impl SceneIndex for LightLinkingSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        let mut prim = self.input.prim(path);
        let Some(input) = prim.data.take() else {
            return prim;
        };
        let (path, cache) = (path.clone(), self.cache.clone());
        prim.data = Some(if self.is_geometry(&prim.ty) && !is_instanced(&input) {
            Rc::new(GprimData { input, path, cache })
        } else if prim.ty == prim_type::INSTANCER {
            Rc::new(InstancerData { input, path, cache })
        } else if self.is_light(&prim.ty) || self.is_light_filter(&prim.ty) {
            Rc::new(LightPrimData { input, path, cache })
        } else {
            input
        });
        prim
    }

    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        self.input.children(path)
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.observers.remove(observer);
    }
}

impl Observer for LightLinkingSceneIndex {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        let populating = !self.was_populated.get();
        self.was_populated.set(true);
        for entry in entries {
            self.track(&entry.path, &entry.ty);
        }
        let dirtied = self.invalidate(populating);
        self.observers.send_added(self, entries);
        self.observers.send_dirtied(self, &dirtied);
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        for entry in entries {
            let removed = paths_under(
                self.lights_and_filters.borrow().range(entry.path.clone()..),
                &entry.path,
            );
            let mut cache = self.cache.borrow_mut();
            for path in removed {
                for name in ALL_COLLECTIONS {
                    cache.remove_collection(&path, name);
                }
                self.lights_and_filters.borrow_mut().remove(&path);
            }
        }
        let dirtied = self.invalidate(false);
        self.observers.send_removed(self, entries);
        self.observers.send_dirtied(self, &dirtied);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        let locators: Vec<(Locator, &str)> = ALL_COLLECTIONS
            .iter()
            .map(|name| (Locator::new([collections::COLLECTIONS, name]), *name))
            .collect();
        for entry in entries {
            if !self.lights_and_filters.borrow().contains(&entry.path)
                || !locators.iter().any(|(l, _)| entry.locators.intersects(l))
            {
                continue;
            }
            let Some(data) = self.input.prim(&entry.path).data else {
                continue;
            };
            if member_container(&data, collections::COLLECTIONS).is_none() {
                continue;
            }
            for (locator, name) in &locators {
                if !has_collection(&data, name) || !entry.locators.intersects(locator) {
                    continue;
                }
                // Processed even when trivial: it may not have been before.
                if let Some(expression) = membership_expression(&data, name) {
                    self.cache
                        .borrow_mut()
                        .process_collection(&entry.path, name, expression);
                }
            }
        }
        let more = self.invalidate(false);
        self.observers.send_dirtied(self, entries);
        self.observers.send_dirtied(self, &more);
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

/// A linking collection: the prim holding it and its name.
type CollectionId = (sdf::Path, tf::Token);

/// One distinct non-trivial expression, its category id and evaluator.
struct ExpressionEntry {
    expression: sdf::PathExpression,
    category: tf::Token,
    eval: CollectionExpressionEvaluator,
}

/// What dropping a collection dirties (`_InvalidationType`).
enum Invalidation {
    /// The prims its expression matched.
    Targets,
    /// Those prims and the light's id for the collection.
    TargetsAndCollection,
}

/// The light linking cache (`HdsiLightLinkingSceneIndex_Impl::_Cache`).
struct Cache {
    input: SceneIndexHandle,
    // TODO(perf): `expressions` and `collection_categories` are scanned
    // linearly; maps keyed by expression and by collection id would serve
    // scenes with many links.
    /// By expression, in the order the ids were handed out.
    expressions: Vec<ExpressionEntry>,
    /// Each tracked collection's category id.
    collection_categories: Vec<(CollectionId, tf::Token)>,
    /// Queued invalidation: an expression whose targets are dirtied, and the
    /// collection whose light is dirtied.
    dirty: Vec<(sdf::PathExpression, Option<CollectionId>)>,
    next_group: usize,
}

impl Cache {
    fn new(input: SceneIndexHandle) -> Self {
        Self {
            input,
            expressions: Vec::new(),
            collection_categories: Vec::new(),
            dirty: Vec::new(),
            next_group: 0,
        }
    }

    fn expression_of(&self, category: &tf::Token) -> Option<&ExpressionEntry> {
        self.expressions.iter().find(|e| e.category == *category)
    }

    /// `ProcessCollection`.
    fn process_collection(&mut self, path: &sdf::Path, name: &str, expression: sdf::PathExpression) {
        let id: CollectionId = (path.clone(), tf::Token::from(name));
        if let Some(category) = self.category(path, name) {
            let Some(old) = self.expression_of(&category).map(|e| e.expression.clone()) else {
                return;
            };
            if old == expression {
                return;
            }
            self.dirty.push((old, Some(id.clone())));
            self.remove(&id, Invalidation::TargetsAndCollection);
        }
        if is_trivial(&expression) {
            return;
        }
        let category = if let Some(entry) = self.expressions.iter().find(|e| e.expression == expression) {
            entry.category.clone()
        } else {
            let category = tf::Token::from(format!("group_{}", self.next_group));
            self.next_group += 1;
            self.expressions.push(ExpressionEntry {
                eval: CollectionExpressionEvaluator::new(&expression),
                expression: expression.clone(),
                category: category.clone(),
            });
            category
        };
        self.collection_categories.push((id.clone(), category));
        self.dirty.push((expression, Some(id)));
    }

    /// `RemoveCollection`.
    fn remove_collection(&mut self, path: &sdf::Path, name: &str) {
        self.remove(&(path.clone(), tf::Token::from(name)), Invalidation::Targets);
    }

    /// `_RemoveCollection`.
    fn remove(&mut self, id: &CollectionId, invalidation: Invalidation) {
        let Some(at) = self.collection_categories.iter().position(|(c, _)| c == id) else {
            return;
        };
        let (_, category) = self.collection_categories.remove(at);
        let sharing = self.collection_categories.iter().any(|(_, c)| *c == category);
        let Some(at) = self.expressions.iter().position(|e| e.category == category) else {
            return;
        };
        let expression = self.expressions[at].expression.clone();
        if !sharing {
            self.expressions.remove(at);
        }
        let collection = match invalidation {
            Invalidation::Targets => None,
            Invalidation::TargetsAndCollection => Some(id.clone()),
        };
        self.dirty.push((expression, collection));
    }

    /// `ComputeCategoriesForPrimPath`: the ids whose expressions match
    /// `path`.
    fn categories(&self, path: &sdf::Path) -> Vec<tf::Token> {
        // TODO(perf): every expression is judged on each read of a prim's
        // `categories`, uncached. The expressions are independent.
        self.expressions
            .iter()
            .filter(|e| e.eval.matches(self.input.as_ref(), path))
            .map(|e| e.category.clone())
            .collect()
    }

    /// `GetCategoryIdForLightLinkingCollection`.
    fn category(&self, path: &sdf::Path, name: &str) -> Option<tf::Token> {
        self.collection_categories
            .iter()
            .find(|((p, n), _)| p == path && n == name)
            .map(|(_, category)| category.clone())
    }

    /// `InvalidatePrimsAndClearDirtyState`: the queued expressions' matches
    /// dirtied at `categories` (evaluated once, as their union), and the
    /// queued collections' lights at `light/<collection name>`. Nothing
    /// while populating.
    fn invalidate(&mut self, populating: bool) -> Vec<Dirtied> {
        let dirty = mem::take(&mut self.dirty);
        let mut out = Vec::new();
        if dirty.is_empty() || populating {
            return out;
        }
        let mut expressions: Vec<sdf::PathExpression> = Vec::new();
        let mut collections: Vec<CollectionId> = Vec::new();
        for (expression, collection) in dirty {
            if !expressions.contains(&expression) {
                expressions.push(expression);
            }
            if let Some(collection) = collection
                && !collections.contains(&collection)
            {
                collections.push(collection);
            }
        }
        let combined = expressions.into_iter().fold(sdf::PathExpression::default(), |all, e| {
            sdf::PathExpression::make_op(SetOp::Union, all, e)
        });
        let eval = CollectionExpressionEvaluator::new(&combined);
        let categories = LocatorSet::from(Locator::new([collections::CATEGORIES]));
        for path in eval.populate_matches(self.input.as_ref(), &sdf::Path::abs_root(), MatchKind::All) {
            out.push(Dirtied {
                path,
                locators: categories.clone(),
            });
        }
        // As Hydra, the collection's own name: a light filter's `filterLink`
        // dirties `light/filterLink`, though its id is at `lightFilterLink`.
        for (path, name) in collections {
            out.push(Dirtied {
                path,
                locators: LocatorSet::from(Locator::new([light::LIGHT, name.as_str()])),
            });
        }
        out
    }
}

/// A vector whose elements may be missing (Hydra's vector of possibly null
/// data sources).
struct SparseVector(Vec<Option<DataSource>>);

impl Vector for SparseVector {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn get(&self, index: usize) -> Option<DataSource> {
        self.0.get(index).cloned().flatten()
    }
}

/// A geometry prim's data with `categories` (`_GprimDataSource`).
struct GprimData {
    input: ContainerHandle,
    path: sdf::Path,
    cache: Rc<RefCell<Cache>>,
}

impl Container for GprimData {
    fn names(&self) -> Vec<tf::Token> {
        with_name(self.input.names(), collections::CATEGORIES)
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name == collections::CATEGORIES
            && let Some(categories) = categories(&self.cache.borrow(), &self.path)
        {
            return Some(categories);
        }
        self.input.get(name)
    }
}

/// An instancer's data with `instanceCategories`, `categories` and
/// `__dependencies` (`_InstancerPrimDataSource`).
struct InstancerData {
    input: ContainerHandle,
    path: sdf::Path,
    cache: Rc<RefCell<Cache>>,
}

impl InstancerData {
    /// `_BuildInstanceCategoriesDataSource`: per instance location.
    fn instance_categories(&self) -> Option<DataSource> {
        let locations = instance_locations(&self.input)?;
        let cache = self.cache.borrow();
        let values: Vec<Option<DataSource>> = locations.iter().map(|p| categories(&cache, p)).collect();
        Some(container([(
            collections::CATEGORIES_VALUES,
            DataSource::Vector(Rc::new(SparseVector(values))),
        )]))
    }

    /// `_BuildDependenciesDataSource`: the instancer's `instanceCategories`
    /// on each instance's `categories`.
    fn dependencies(&self) -> Option<ContainerHandle> {
        let locations = instance_locations(&self.input)?;
        let categories = Locator::new([collections::CATEGORIES]);
        let instance_categories = Locator::new([collections::INSTANCE_CATEGORIES]);
        let entries: Vec<(String, DataSource)> = locations
            .iter()
            .enumerate()
            .map(|(i, location)| {
                (
                    format!("dep_{i}"),
                    DependencySchema::build(Some(location), &categories, &instance_categories),
                )
            })
            .collect();
        container(entries).as_container().cloned()
    }
}

impl Container for InstancerData {
    fn names(&self) -> Vec<tf::Token> {
        let mut names = self.input.names();
        for name in [
            collections::INSTANCE_CATEGORIES,
            collections::CATEGORIES,
            dependencies::DEPENDENCIES,
        ] {
            names = with_name(names, name);
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name == collections::INSTANCE_CATEGORIES
            && let Some(instance_categories) = self.instance_categories()
        {
            return Some(instance_categories);
        }
        if name == collections::CATEGORIES
            && instance_locations(&self.input).is_none()
            && let Some(categories) = categories(&self.cache.borrow(), &self.path)
        {
            return Some(categories);
        }
        let input = self.input.get(name);
        if name == dependencies::DEPENDENCIES {
            let declared = self.dependencies();
            let inherited = input.as_ref().and_then(|d| d.as_container().cloned());
            return match (declared, inherited) {
                (Some(declared), Some(inherited)) => {
                    Some(DataSource::Container(Overlay::handle([declared, inherited])))
                }
                (Some(only), None) | (None, Some(only)) => Some(DataSource::Container(only)),
                (None, None) => None,
            };
        }
        input
    }
}

/// A light's or light filter's data with its link ids in `light`
/// (`_LightPrimDataSource`).
struct LightPrimData {
    input: ContainerHandle,
    path: sdf::Path,
    cache: Rc<RefCell<Cache>>,
}

impl Container for LightPrimData {
    fn names(&self) -> Vec<tf::Token> {
        with_name(self.input.names(), light::LIGHT)
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name != light::LIGHT {
            return self.input.get(name);
        }
        let light = member_container(&self.input, light::LIGHT);
        Some(DataSource::Container(Rc::new(LightData {
            prim: self.input.clone(),
            light,
            path: self.path.clone(),
            cache: self.cache.clone(),
        })))
    }
}

/// `light` with `lightLink`, `shadowLink` and `lightFilterLink`
/// (`_LightDataSource`).
struct LightData {
    prim: ContainerHandle,
    light: Option<ContainerHandle>,
    path: sdf::Path,
    cache: Rc<RefCell<Cache>>,
}

impl Container for LightData {
    fn names(&self) -> Vec<tf::Token> {
        let mut names = self.light.as_ref().map(|l| l.names()).unwrap_or_default();
        for name in LIGHT_MEMBERS {
            names = with_name(names, name);
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if LIGHT_MEMBERS.contains(&name.as_str()) {
            let collection = if name == LIGHT_FILTER_LINK {
                FILTER_LINK
            } else {
                name.as_str()
            };
            // Only where the prim transports the collection; otherwise the
            // light's own data, if any, answers.
            if has_collection(&self.prim, collection) {
                let id = self.cache.borrow().category(&self.path, collection).unwrap_or_default();
                return Some(value(vt::Value::Token(id)));
            }
        }
        self.light.as_ref()?.get(name)
    }
}

/// Whether an expression includes every prim (`_Cache::IsTrivial`): rule
/// based collections with `includeRoot` give everything but properties.
fn is_trivial(expression: &sdf::PathExpression) -> bool {
    // TODO(perf): `~//*.*` is parsed on every call; it could be built once.
    *expression == sdf::PathExpression::everything()
        || *expression == sdf::PathExpression::make_complement(sdf::PathExpression::parse("//*.*"))
}

/// A collection's `membershipExpression` in a prim's `collections`.
fn membership_expression(data: &ContainerHandle, name: &str) -> Option<sdf::PathExpression> {
    let locator = Locator::new([collections::COLLECTIONS, name, collections::MEMBERSHIP_EXPRESSION]);
    locate(data, &locator)?.value()?.try_as_path_expression()
}

/// Whether a prim's `collections` holds the collection `name`.
fn has_collection(data: &ContainerHandle, name: &str) -> bool {
    locate(data, &Locator::new([collections::COLLECTIONS, name])).is_some_and(|d| d.as_container().is_some())
}

/// `_BuildCategoriesDataSource`: the categories including `path`, `None`
/// when none does.
fn categories(cache: &Cache, path: &sdf::Path) -> Option<DataSource> {
    let categories = cache.categories(path);
    (!categories.is_empty()).then(|| container(categories.into_iter().map(|c| (c, value(true)))))
}

/// An instancer's instance locations, `None` without any (a point
/// instancer's).
fn instance_locations(data: &ContainerHandle) -> Option<Vec<sdf::Path>> {
    let locator = Locator::new([instancing::INSTANCER_TOPOLOGY, instancing::INSTANCE_LOCATIONS]);
    let paths = locate(data, &locator)?.value()?.try_as_path_vec()?;
    (!paths.is_empty()).then_some(paths)
}

/// `names` with `name` appended unless present (`_AddIfAbsent`).
fn with_name(mut names: Vec<tf::Token>, name: &'static str) -> Vec<tf::Token> {
    if !names.iter().any(|n| n == name) {
        names.push(tf::Token::new(name));
    }
    names
}

/// Whether a prim's `instancedBy/paths` names an instancer.
fn is_instanced(data: &ContainerHandle) -> bool {
    let locator = Locator::new([instancing::INSTANCED_BY, instancing::PATHS]);
    locate(data, &locator)
        .and_then(|d| d.value()?.try_as_path_vec())
        .is_some_and(|paths| !paths.is_empty())
}

#[cfg(test)]
mod tests {
    use std::slice;

    use super::*;
    use crate::hd::RetainedSceneIndex;
    use crate::hd::data_source::retained::RetainedContainer;
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    /// A collection with `expression` as its membership expression.
    fn collection(expression: sdf::PathExpression) -> DataSource {
        container([(
            collections::MEMBERSHIP_EXPRESSION,
            value(vt::Value::PathExpression(expression)),
        )])
    }

    /// A relationship-mode collection including `includes` (`includeRoot`
    /// off, `expandPrims`).
    fn includes(includes: &str) -> DataSource {
        // A relationship include expands to the prims under each target,
        // properties excluded, as UsdImaging's collection adapter converts
        // the membership query's rule map.
        collection(sdf::PathExpression::parse(&format!("({includes}) - //*.*")))
    }

    /// A collection including the root: everything but properties.
    fn everything() -> DataSource {
        collection(sdf::PathExpression::make_complement(sdf::PathExpression::parse(
            "//*.*",
        )))
    }

    /// A light of type `ty` with an intensity, `lightLink` and `shadowLink`
    /// as the stage index gives every light.
    fn light_prim(ty: &str, light_link: DataSource, shadow_link: DataSource) -> Prim {
        Prim::new(
            ty,
            RetainedContainer::new([
                (light::LIGHT, container([("intensity", value(1.0f32))])),
                (
                    collections::COLLECTIONS,
                    container([(LIGHT_LINK, light_link), (SHADOW_LINK, shadow_link)]),
                ),
            ])
            .into_handle(),
        )
    }

    fn mesh() -> Prim {
        Prim::new(prim_type::MESH, RetainedContainer::default().into_handle())
    }

    fn xform() -> Prim {
        Prim::new("", RetainedContainer::default().into_handle())
    }

    /// The scene: `/world` with lights `key` (linked to `a`), `fill`
    /// (default linking), `rim` (shadow linked to `b`), `twin` (as `key`)
    /// and meshes `a`, `b`. Added in reverse so the index lists them in
    /// order (children are listed newest first).
    fn scene() -> Rc<RetainedSceneIndex> {
        let input = RetainedSceneIndex::new();
        input.add_prims([
            (p("/world"), xform()),
            (p("/world/b"), mesh()),
            (p("/world/a"), mesh()),
            (
                p("/world/twin"),
                light_prim(prim_type::SPHERE_LIGHT, includes("/world/a//"), everything()),
            ),
            (
                p("/world/rim"),
                light_prim(prim_type::DISTANT_LIGHT, everything(), includes("/world/b//")),
            ),
            (
                p("/world/fill"),
                light_prim(prim_type::SPHERE_LIGHT, everything(), everything()),
            ),
        ]);
        input.add_prims([(
            p("/world/key"),
            light_prim(prim_type::SPHERE_LIGHT, includes("/world/a//"), everything()),
        )]);
        input
    }

    fn link(index: &dyn SceneIndex, light: &str, which: &str) -> tf::Token {
        let data = index.prim(&p(light)).data.unwrap();
        locate(&data, &Locator::new(["light", which]))
            .and_then(|d| d.value())
            .and_then(vt::Value::try_as_token)
            .expect("a link id")
    }

    /// A prim's categories, empty when it has none.
    fn categories(index: &dyn SceneIndex, prim: &str) -> Vec<tf::Token> {
        let data = index.prim(&p(prim)).data.unwrap();
        locate(&data, &Locator::parse("categories"))
            .map(|c| c.as_container().unwrap().names())
            .unwrap_or_default()
    }

    /// A container whose data can be swapped, for an edit notified as
    /// dirtied.
    struct Swappable(RefCell<ContainerHandle>);

    impl Container for Swappable {
        fn names(&self) -> Vec<tf::Token> {
            self.0.borrow().names()
        }

        fn get(&self, name: &tf::Token) -> Option<DataSource> {
            self.0.borrow().get(name)
        }
    }

    #[test]
    fn light_linked_to_prim() {
        let index = LightLinkingSceneIndex::new(scene());
        let key = link(index.as_ref(), "/world/key", "lightLink");
        assert_eq!(key, "group_0");
        assert!(categories(index.as_ref(), "/world/a").contains(&key));
        assert!(!categories(index.as_ref(), "/world/b").contains(&key));
        let rim = link(index.as_ref(), "/world/rim", "shadowLink");
        assert_eq!(rim, "group_1");
        assert_eq!(categories(index.as_ref(), "/world/b"), slice::from_ref(&rim));
        assert!(!categories(index.as_ref(), "/world/a").contains(&rim));
    }

    #[test]
    fn unincluded_prim_no_categories() {
        let index = LightLinkingSceneIndex::new(scene());
        let data = index.prim(&p("/world/b")).data.unwrap();
        assert!(data.names().iter().any(|n| n == "categories"));
        let data = index.prim(&p("/world")).data.unwrap();
        assert!(locate(&data, &Locator::parse("categories")).is_none());
    }

    #[test]
    fn default_linking() {
        let index = LightLinkingSceneIndex::new(scene());
        assert_eq!(link(index.as_ref(), "/world/fill", "lightLink"), tf::Token::default());
        assert_eq!(link(index.as_ref(), "/world/fill", "shadowLink"), tf::Token::default());
        // A light has no filter link collection: `lightFilterLink` is named,
        // and answers nothing.
        let data = index.prim(&p("/world/fill")).data.unwrap();
        assert!(locate(&data, &Locator::parse("light/lightFilterLink")).is_none());
        // The fill light lights everything without adding a category.
        assert!(
            categories(index.as_ref(), "/world/a")
                .iter()
                .all(|c| !c.as_str().is_empty())
        );
        // Light parameters still read through.
        assert!(locate(&data, &Locator::parse("light/intensity")).is_some());
    }

    #[test]
    fn equal_expressions_share_id() {
        let index = LightLinkingSceneIndex::new(scene());
        assert_eq!(
            link(index.as_ref(), "/world/key", "lightLink"),
            link(index.as_ref(), "/world/twin", "lightLink")
        );
        assert_eq!(categories(index.as_ref(), "/world/a"), [tf::Token::from("group_0")]);
    }

    #[test]
    fn collection_edit_relinks() {
        let input = scene();
        let key_data = |expression: &str| {
            light_prim(prim_type::SPHERE_LIGHT, includes(expression), everything())
                .data
                .unwrap()
        };
        let key = Rc::new(Swappable(RefCell::new(key_data("/world/a//"))));
        input.add_prims([(p("/world/key"), Prim::new(prim_type::SPHERE_LIGHT, key.clone()))]);
        let index = LightLinkingSceneIndex::new(input.clone());
        assert_eq!(link(index.as_ref(), "/world/key", "lightLink"), "group_0");
        let recorder = RecordingObserver::on(index.as_ref());
        key.0.replace(key_data("/world/b//"));
        input.dirty_prims([(
            p("/world/key"),
            LocatorSet::from(Locator::parse("collections/lightLink/membershipExpression")),
        )]);
        let notices = recorder.take();
        let dirtied_at = |path: &str, locator: &str| {
            notices.iter().any(|n| {
                matches!(n, Notice::Dirtied(d) if d.path == p(path) && d.locators.contains(&Locator::parse(locator)))
            })
        };
        // The old and new targets, and the light whose id changed.
        assert!(dirtied_at("/world/a", "categories"), "{notices:?}");
        assert!(dirtied_at("/world/b", "categories"), "{notices:?}");
        assert!(dirtied_at("/world/key", "light/lightLink"), "{notices:?}");
        assert!(!dirtied_at("/world/twin", "light"), "{notices:?}");
        // Its expression is now the rim's shadow link's: they share its id.
        let key = link(index.as_ref(), "/world/key", "lightLink");
        assert_eq!(key, link(index.as_ref(), "/world/rim", "shadowLink"));
        assert!(categories(index.as_ref(), "/world/b").contains(&key));
        assert!(!categories(index.as_ref(), "/world/a").contains(&key));
        // The twin keeps the id it shared.
        assert_eq!(link(index.as_ref(), "/world/twin", "lightLink"), "group_0");
    }

    /// A light re-added as a non-light, with no removal before it (as a filter
    /// or a merge may notify a resync): receivers stop carrying its category.
    #[test]
    fn unlit_light_drops_category() {
        let light = Prim::new(
            "sphereLight",
            RetainedContainer::new([
                ("light", container([("intensity", value(1.0f32))])),
                (
                    "collections",
                    container([(
                        "lightLink",
                        container([(
                            "membershipExpression",
                            value(vt::Value::PathExpression(sdf::PathExpression::parse("/world/a"))),
                        )]),
                    )]),
                ),
            ])
            .into_handle(),
        );
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/world/key"), light), (p("/world/a"), mesh())]);
        let index = LightLinkingSceneIndex::new(input.clone());
        let key = link(index.as_ref(), "/world/key", "lightLink");
        assert!(categories(index.as_ref(), "/world/a").contains(&key));

        let recorder = RecordingObserver::on(index.as_ref());
        input.add_prims([(p("/world/key"), mesh())]);
        let notices = recorder.take();
        assert!(
            notices.contains(&Notice::Dirtied(Dirtied {
                path: p("/world/a"),
                locators: LocatorSet::from(Locator::parse("categories")),
            })),
            "{notices:?}"
        );
        assert!(categories(index.as_ref(), "/world/a").is_empty());
    }

    const NI_INSTANCER: &str = "/UsdNiPropagatedPrototypes/NoBindings/__Prototype_1/UsdNiInstancer";

    /// Native instances `/world/i0..2` of one prototype, a point instancer
    /// `/world/scatter` with its prototype's instanced copy, and a light
    /// `/key` linked to `/world/i1` and `/world/scatter`.
    fn instanced() -> Rc<LightLinkingSceneIndex> {
        let instances = || vec![p("/world/i0"), p("/world/i1"), p("/world/i2")];
        let instance = || {
            Prim::new(
                "",
                RetainedContainer::new([(
                    "instance",
                    container([("instancer", value(vt::Value::Path(p(NI_INSTANCER))))]),
                )])
                .into_handle(),
            )
        };
        let native = Prim::new(
            prim_type::INSTANCER,
            RetainedContainer::new([(
                instancing::INSTANCER_TOPOLOGY,
                container([
                    (instancing::INSTANCE_LOCATIONS, value(vt::Value::PathVec(instances()))),
                    (instancing::INSTANCE_INDICES, value(vec![0i32, 1, 2])),
                ]),
            )])
            .into_handle(),
        );
        let scatter = Prim::new(
            prim_type::INSTANCER,
            RetainedContainer::new([(
                instancing::INSTANCER_TOPOLOGY,
                container([(
                    instancing::PROTOTYPES,
                    value(vt::Value::PathVec(vec![p("/world/scatter/proto/ForInstancer01234567")])),
                )]),
            )])
            .into_handle(),
        );
        let copy = Prim::new(
            prim_type::MESH,
            RetainedContainer::new([(
                instancing::INSTANCED_BY,
                container([(instancing::PATHS, value(vt::Value::PathVec(vec![p("/world/scatter")])))]),
            )])
            .into_handle(),
        );
        let input = RetainedSceneIndex::new();
        input.add_prims([
            (p("/world/i0"), instance()),
            (p("/world/i1"), instance()),
            (p("/world/i2"), instance()),
            (p("/world/scatter"), scatter),
            (p("/world/scatter/proto"), xform()),
            (p("/world/scatter/proto/ForInstancer01234567"), copy),
            (
                p("/key"),
                light_prim(
                    prim_type::SPHERE_LIGHT,
                    includes("/world/i1// /world/scatter//"),
                    everything(),
                ),
            ),
            (p(NI_INSTANCER), native),
        ]);
        LightLinkingSceneIndex::new(input)
    }

    #[test]
    fn instanced_geometry_uncategorized() {
        let index = instanced();
        let key = link(index.as_ref(), "/key", "lightLink");
        // The point instancer's prototype copy is instanced: no categories.
        let copies = index.children(&p("/world/scatter/proto"));
        let copy = copies.iter().find(|c| c.as_str().contains("ForInstancer")).unwrap();
        let data = index.prim(copy).data.unwrap();
        assert!(!data.names().iter().any(|n| n == "categories"));
        // The point instancer's categories hold for all its instances.
        assert_eq!(categories(index.as_ref(), "/world/scatter"), [key]);
    }

    #[test]
    fn native_instance_categories() {
        let index = instanced();
        let key = link(index.as_ref(), "/key", "lightLink");
        let instancer = locate(
            &index.prim(&p("/world/i0")).data.unwrap(),
            &Locator::parse("instance/instancer"),
        )
        .and_then(|d| d.value())
        .and_then(vt::Value::try_as_path)
        .expect("an instancer path");
        let data = index.prim(&instancer).data.unwrap();
        let values = locate(&data, &Locator::parse("instanceCategories/categoriesValues")).unwrap();
        let values = values.as_vector().unwrap();
        let per_instance: Vec<Option<Vec<tf::Token>>> = (0..values.len())
            .map(|i| values.get(i).map(|c| c.as_container().unwrap().names()))
            .collect();
        assert_eq!(per_instance, [None, Some(vec![key]), None]);
        // Its instanceCategories depend on each instance's categories.
        let dependencies = locate(&data, &Locator::parse("__dependencies"))
            .unwrap()
            .as_container()
            .unwrap()
            .clone();
        let names: Vec<String> = dependencies.names().iter().map(ToString::to_string).collect();
        assert_eq!(names, ["dep_0", "dep_1", "dep_2"]);
        let dep = locate(&dependencies, &Locator::parse("dep_1")).unwrap();
        let dep = dep.as_container().unwrap();
        assert_eq!(
            dep.get(&"dependedOnPrimPath".into()).and_then(|d| d.value()),
            Some(vt::Value::Path(p("/world/i1")))
        );
        assert_eq!(
            dep.get(&"affectedDataSourceLocator".into()).and_then(|d| d.value()),
            Some(vt::Value::TokenVec(vec!["instanceCategories".into()]))
        );
    }

    #[test]
    fn light_filter_links() {
        let key = Prim::new(
            prim_type::SPHERE_LIGHT,
            RetainedContainer::new([
                (
                    light::LIGHT,
                    container([("filters", value(vt::Value::PathVec(vec![p("/world/blocker")])))]),
                ),
                (
                    collections::COLLECTIONS,
                    container([(LIGHT_LINK, everything()), (SHADOW_LINK, everything())]),
                ),
            ])
            .into_handle(),
        );
        let blocker = Prim::new(
            prim_type::LIGHT_FILTER,
            RetainedContainer::new([(
                collections::COLLECTIONS,
                container([(FILTER_LINK, includes("/world/a//"))]),
            )])
            .into_handle(),
        );
        let input = RetainedSceneIndex::new();
        input.add_prims([
            (p("/world/b"), mesh()),
            (p("/world/a"), mesh()),
            (p("/world/blocker"), blocker),
            (p("/world/key"), key),
        ]);
        let index = LightLinkingSceneIndex::new(input);
        assert_eq!(index.prim(&p("/world/blocker")).ty, "lightFilter");
        let filter = link(index.as_ref(), "/world/blocker", "lightFilterLink");
        assert_eq!(filter, "group_0");
        assert_eq!(categories(index.as_ref(), "/world/a"), [filter]);
        assert!(categories(index.as_ref(), "/world/b").is_empty());
        let data = index.prim(&p("/world/blocker")).data.unwrap();
        let names: Vec<String> = locate(&data, &Locator::parse("light"))
            .unwrap()
            .as_container()
            .unwrap()
            .names()
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(names, ["lightLink", "shadowLink", "lightFilterLink"]);
    }

    #[test]
    fn trivial_light_dirties_nothing() {
        let input = scene();
        let index = LightLinkingSceneIndex::new(input.clone());
        let recorder = RecordingObserver::on(index.as_ref());
        input.add_prims([(
            p("/world/extra"),
            light_prim(prim_type::SPHERE_LIGHT, everything(), everything()),
        )]);
        let notices = recorder.take();
        assert!(notices.iter().all(|n| !matches!(n, Notice::Dirtied(_))), "{notices:?}");
    }
}
