//! `StageSceneIndex`: one openusd stage read as a scene index, in
//! `UsdImagingStageSceneIndex`'s shape.
//!
//! The index is built empty and handed a stage with
//! [`set_stage`](StageSceneIndex::set_stage). It reads whatever load set and
//! population mask the stage was opened with, and never loads or unloads
//! anything itself. Prims are those UsdImaging's traversal reaches (active,
//! loaded, not abstract, including `over` prims). A native instance with
//! `hydra:expandInstances` enabled exposes its descendants as instance
//! proxies, including those of nested instances.

pub mod adapter;
pub mod attribute;
pub mod camera;
pub mod chain;
pub mod collection;
pub mod coord_sys;
pub mod curves;
pub mod draw_mode;
pub mod extent_resolving;
pub mod flattened_data_source_providers;
pub mod geom_subset;
pub mod globals;
pub mod imageable;
pub mod implicit;
pub mod instance_proxy_path_translation;
pub mod light;
pub mod material;
pub mod material_binding;
pub mod material_bindings_resolving;
pub mod mesh;
pub mod model;
pub mod native_instancing;
pub mod nurbs_patch;
pub mod particle_field;
pub mod pending;
pub mod point_instancer;
pub mod point_instancing;
pub mod prim_info;
pub mod prim_origin;
pub mod primvars;
pub mod render;
pub mod render_settings_flattening;
pub mod rerooting;
pub mod schema;
pub mod table;
pub mod tokens;
pub mod unloaded_draw_mode;
pub mod volume;
pub mod xform;

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::rc::{Rc, Weak};

use openusd::{sdf, tf, usd};
use openusd_schemas::hydra;

use crate::hd::data_source::{Container, ContainerHandle, DataSource, Overlay};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{Added, Dirtied, Observer, Observers, Prim, Removed, SceneIndex};

use adapter::{AdapterRegistry, Adapters, PopulationMode, first_type};
use pending::{Pending, Recorder};

/// One openusd stage read as a scene index.
pub struct StageSceneIndex {
    current: RefCell<Option<Current>>,
    globals: Rc<Globals>,
    registry: AdapterRegistry,
    /// The adapters serving each prim type, as
    /// `UsdImaging_AdapterManager::LookupAdapters` keeps them per
    /// `UsdPrimTypeInfo`.
    adapters: RefCell<HashMap<usd::PrimTypeId, Rc<Adapters>>>,
    cache: RefCell<sdf::PathTable<Prim>>,
    /// Each prim's children, as `children` answers them until a resync.
    children: RefCell<sdf::PathTable<Vec<sdf::Path>>>,
    /// Every prim announced to observers and not since removed.
    populated: RefCell<sdf::PathTable<()>>,
    /// Whether unloaded prims are prims of the index (UsdImaging's
    /// `includeUnloadedPrims`).
    include_unloaded: Cell<bool>,
    observers: Observers,
}

/// The stage an index reads, with what records its changes.
struct Current {
    stage: usd::Stage,
    /// The subscription of the sink recording the stage's changes into
    /// `pending`, `None` while the stage refuses it (`Stage::add_sink` fails
    /// inside an edit of its layers). It ends as this drops, as C++ revokes
    /// the index's notice registration with it.
    sink: Option<usd::Subscription>,
    pending: Rc<RefCell<Pending>>,
}

impl StageSceneIndex {
    /// An empty index with the standard adapters ([`AdapterRegistry::standard`]).
    pub fn new() -> Rc<Self> {
        Self::with_adapters(AdapterRegistry::standard())
    }

    /// An empty index with the given adapters.
    pub fn with_adapters(registry: AdapterRegistry) -> Rc<Self> {
        Rc::new(Self {
            current: RefCell::new(None),
            globals: Rc::new(Globals::default()),
            registry,
            adapters: RefCell::default(),
            cache: RefCell::default(),
            children: RefCell::default(),
            populated: RefCell::default(),
            include_unloaded: Cell::new(false),
            observers: Observers::default(),
        })
    }

    /// Makes unloaded prims (a payload's root, without what the payload
    /// brings) prims of the index, as UsdImaging's `includeUnloadedPrims`
    /// option does. A change while a stage is held reads every prim again,
    /// and resyncs them all at the next
    /// [`apply_pending_updates`](Self::apply_pending_updates).
    pub fn set_include_unloaded_prims(&self, include: bool) {
        if self.include_unloaded.replace(include) != include
            && let Some(current) = self.current.borrow().as_ref()
        {
            self.cache.borrow_mut().clear();
            self.children.borrow_mut().clear();
            current.pending.borrow_mut().resynced.insert(sdf::Path::abs_root());
        }
    }

    /// The stage being read, if any.
    pub fn stage(&self) -> Option<usd::Stage> {
        self.current.borrow().as_ref().map(|c| c.stage.clone())
    }

    /// Replaces the stage: every prim held is removed (one removal of the
    /// absolute root) and the time is reset to `TimeCode::EARLIEST` (as
    /// `_StageGlobals::Clear`), then every prim of `stage` the default
    /// traversal reaches is added. Edits made to `stage` from now on are queued until
    /// [`apply_pending_updates`](Self::apply_pending_updates). Inside an edit of
    /// the stage's layers, where the stage refuses the index's sink (and is not
    /// read), the next `apply_pending_updates` installs it and adds every prim
    /// again. The stage already held does nothing.
    ///
    /// The adapters find a prim's types through the stage's schema registry,
    /// so `stage` is opened with the schema families its prims use
    /// (`openusd_schemas::schema_registry`): a prim whose type the registry
    /// does not know has only the data every prim carries.
    pub fn set_stage(&self, stage: usd::Stage) {
        if self.current.borrow().as_ref().is_some_and(|c| c.stage == stage) {
            return;
        }
        // Dropped with no borrow of the index held: the previous stage's
        // sink ends at once, even inside an edit of its layers.
        let previous = self.current.borrow_mut().take();
        let had_stage = previous.is_some();
        drop(previous);
        self.adapters.borrow_mut().clear();
        self.cache.borrow_mut().clear();
        self.children.borrow_mut().clear();
        self.populated.borrow_mut().clear();
        self.globals.forget_under(&sdf::Path::abs_root());
        if had_stage {
            self.observers.send_removed(
                self,
                &[Removed {
                    path: sdf::Path::abs_root(),
                }],
            );
            // `_StageGlobals::Clear`.
            self.globals.time.set(usd::TimeCode::EARLIEST);
        }
        let pending = Rc::new(RefCell::new(Pending::default()));
        // A busy stage refuses the sink: `apply_pending_updates` installs it
        // again, then repopulates every prim.
        let sink = stage.add_sink(Recorder(Rc::downgrade(&pending))).ok();
        self.current.replace(Some(Current { stage, sink, pending }));
        let added = self.populate(&sdf::Path::abs_root());
        self.observers.send_added(self, &added);
    }

    /// Turns every stage edit since the last call into notices: resynced
    /// prims added (again, or for the first time), each prim that was held
    /// and is not re-added removed,
    /// and changed properties as their prims dirtied for the locators the
    /// adapters map them to. Property changes under a resynced prim are
    /// folded into its resync.
    pub fn apply_pending_updates(&self) {
        self.install_sink();
        // What reads found since the stage last drained, delivered to the
        // sink now, as C++ `UsdStage` notifies at once. A stage busy with an
        // edit refuses it, and the reads updates need: everything waits for a
        // later call.
        if let Some(stage) = self.stage()
            && stage.flush().is_err()
        {
            return;
        }
        let Some(mut pending) = self.current.borrow().as_ref().map(|c| c.pending.take()) else {
            return;
        };
        pending.admit_read(|path| self.holds_prototype(path));
        let roots = pending.settle();
        // A prim's own field may reorder its children (`primOrder`): the
        // children held for it are read again, without a notice, as they
        // were on every call before they were held.
        if !pending.info_changed.is_empty() {
            let mut children = self.children.borrow_mut();
            for path in &pending.info_changed {
                children.remove(path);
            }
        }
        let mut removed = Vec::new();
        let mut added = Vec::new();
        // A shader or node graph resynced under a material or light filter
        // is not repopulated but invalidates its representing ancestor
        // (below), as `UsdImagingStageSceneIndex::_ApplyPendingResyncs` does
        // for a `RepresentedByAncestor` prim. Any other prim under one is
        // repopulated, its subtree added though population never reached it.
        let represented: Vec<Option<(usd::Prim, usd::Prim)>> =
            roots.iter().map(|root| self.representing_ancestor(root)).collect();
        for (root, represented_by) in roots.iter().zip(&represented) {
            self.forget_under(root);
            self.globals.forget_under(root);
            if represented_by.is_some() {
                continue;
            }
            let before = self.unpopulate(root);
            let now = self.populate(root);
            // As `UsdImagingStageSceneIndex::_ApplyPendingResyncs`: a prim
            // added again is resynced by its `Added` alone; each populated
            // prim that is not re-added is removed by an entry of its own.
            let again: BTreeSet<&sdf::Path> = now.iter().map(|a| &a.path).collect();
            removed.extend(
                before
                    .into_iter()
                    .filter(|p| !again.contains(p))
                    .map(|path| Removed { path }),
            );
            added.extend(now);
        }
        // As `UsdImagingStageSceneIndex::ApplyPendingUpdates`: the
        // properties whose spec came or went (the `Resync` pass), then those
        // whose value changed (the `Update` pass), each pass one entry per
        // prim it invalidates, so a prim both passes invalidate is dirtied
        // twice. A shader or node graph resynced under a material or light
        // filter is a property resync of it with the empty name (UsdImaging's
        // `RepresentedByAncestor` prims), replacing its other resynced
        // properties; the property changes under a repopulated prim are
        // dropped; a prim gone from the stage has no adapter, and is removed
        // only if it was added.
        let mut resynced_properties = pending.resynced_properties;
        let mut updated_properties = pending.updated_properties;
        // A property whose spec came or went is no longer the data source
        // that was recorded for it (`RemoveAssetPathDependentsUnder`); an
        // asset-valued attribute whose paths may resolve elsewhere is
        // updated, as `InvalidateAssetPathDependentsUnder` queues it.
        for (prim, names) in &resynced_properties {
            for name in names {
                if let Ok(path) = prim.append_property(name) {
                    self.globals.forget_under(&path);
                }
            }
        }
        for root in &pending.asset_paths {
            for path in self.globals.asset_dependents_under(root) {
                if let Some((prim, name)) = path.split_property() {
                    updated_properties.entry(prim).or_default().insert(name.to_owned());
                }
            }
        }
        let mut repopulated = sdf::PathTable::new();
        for (root, represented) in roots.iter().zip(&represented) {
            if represented.is_some() {
                resynced_properties.insert(root.clone(), [String::new()].into());
            } else {
                repopulated.insert(root.clone(), ());
            }
        }
        if !repopulated.is_empty() {
            resynced_properties.retain(|p, _| !repopulated.contains_ancestor(p));
            updated_properties.retain(|p, _| !repopulated.contains_ancestor(p));
        }
        // A prim the stage exposes is dirtied though population never
        // reached it (a material's descendant that is not a shader), as C++
        // invalidates any prim through its adapters.
        let stage = self.stage();
        let mut dirtied: Vec<Dirtied> = Vec::new();
        for (properties, resync) in [(resynced_properties, true), (updated_properties, false)] {
            for (prim, names) in properties {
                // A shader or node graph is represented by its material or
                // light filter, which invalidates for it.
                let (path, locators) = if let Some((ancestor, descendant)) = self.representing_ancestor(&prim) {
                    let locators = self.invalidate_from_descendant(&ancestor, &descendant, &names, resync);
                    (ancestor.path().clone(), locators)
                } else if self.populated.borrow().contains_key(&prim)
                    || stage.as_ref().and_then(|s| self.exposes(s, &prim)) == Some(true)
                {
                    let locators = self.invalidate(&prim, &names, resync);
                    (prim, locators)
                } else {
                    continue;
                };
                if !locators.is_empty() {
                    dirtied.push(Dirtied { path, locators });
                }
            }
        }
        // A resync under a prim the stage newly exposes is added again with
        // the prim's subtree: each path is announced once.
        let mut announced = BTreeSet::new();
        added.retain(|a| announced.insert(a.path.clone()));
        self.observers.send_removed(self, &removed);
        self.observers.send_added(self, &added);
        self.observers.send_dirtied(self, &dirtied);
    }

    /// The index's current time: time code 0 for a new index (a
    /// default-constructed `UsdTimeCode`, as `UsdImagingStageSceneIndex`'s),
    /// `TimeCode::EARLIEST` once a held stage was replaced, else the last
    /// time set.
    pub fn time(&self) -> usd::TimeCode {
        self.globals.time()
    }

    /// Sets the index's time. A different time dirties every data source
    /// built so far whose value may vary over time; the same time notifies
    /// nothing.
    pub fn set_time(&self, time: usd::TimeCode) {
        if self.globals.time() == time {
            return;
        }
        self.globals.time.set(time);
        let dirtied: Vec<Dirtied> = self
            .globals
            .time_varying
            .borrow()
            .subtree(&sdf::Path::abs_root())
            .map(|(path, locators)| Dirtied {
                path: path.clone(),
                locators: locators.clone(),
            })
            .collect();
        self.observers.send_dirtied(self, &dirtied);
    }

    /// UsdImaging's traversal predicate: active, not abstract, and loaded
    /// unless unloaded prims are included. A prim need not be defined, so
    /// `over` prims and their descendants are exposed (prototypes a point
    /// instancer targets often live under one); the point instancing
    /// filter makes what lies under an `over` unrenderable.
    fn predicate(&self) -> usd::PrimPredicate {
        use usd::PrimStatus;
        if self.include_unloaded.get() {
            usd::PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::ABSTRACT)
        } else {
            usd::PrimPredicate::new(PrimStatus::ACTIVE | PrimStatus::LOADED, PrimStatus::ABSTRACT)
        }
    }

    /// Installs the sink a busy stage refused at [`set_stage`](Self::set_stage),
    /// and since the edits made without it are unknown, queues a resync of
    /// the absolute root. Left for a later call while the stage is busy.
    /// Installing delivers to the stage's other sinks, which may replace the
    /// index's stage: the subscription is kept only while the stage and
    /// queue it records for are still current.
    fn install_sink(&self) {
        let Some((stage, pending)) = self
            .current
            .borrow()
            .as_ref()
            .filter(|c| c.sink.is_none())
            .map(|c| (c.stage.clone(), c.pending.clone()))
        else {
            return;
        };
        // No borrow is held: installing delivers what is pending to the
        // other sinks first, which may read this index.
        let Ok(sink) = stage.add_sink(Recorder(Rc::downgrade(&pending))) else {
            return;
        };
        let mut current = self.current.borrow_mut();
        let Some(current) = current
            .as_mut()
            .filter(|c| c.stage == stage && Rc::ptr_eq(&c.pending, &pending) && c.sink.is_none())
        else {
            return;
        };
        pending.borrow_mut().resynced.insert(sdf::Path::abs_root());
        current.sink = Some(sink);
    }

    /// Forgets the prims and children held at and under `root`, and the
    /// children of its parent and of the absolute root (whose children
    /// include the prototypes, which any resync may add or retire).
    fn forget_under(&self, root: &sdf::Path) {
        self.cache.borrow_mut().remove_subtree(root);
        let mut children = self.children.borrow_mut();
        children.remove_subtree(root);
        if let Some(parent) = root.parent() {
            children.remove(&parent);
        }
        children.remove(&sdf::Path::abs_root());
    }

    /// The prims the default traversal reaches at and under `root`,
    /// recorded as populated. Populating from the absolute root adds the
    /// absolute root first, typeless, as `_PopulateSubtree` does for the
    /// pseudo-root ("we have to make sure the prim at the absolute root path
    /// is added"), so filters built before the stage was set read its data
    /// again.
    fn populate(&self, root: &sdf::Path) -> Vec<Added> {
        let Some(stage) = self.stage() else {
            return Vec::new();
        };
        let mut paths = Vec::new();
        let mut expand = sdf::PathSet::default();
        if root.is_abs_root() {
            paths.push(sdf::Path::abs_root());
            // A traversal error leaves the prims found so far: the index
            // shows what the stage could compose.
            // TODO(rayon): openusd composes sibling prims on a thread pool
            // during `traverse`; the population around it could build the
            // added entries in parallel too, as UsdImaging's does.
            let _ = stage.traverse(self.predicate(), |path| paths.push(path.clone()));
            // Then the prototypes, which the traversal composes by visiting
            // their instances: each prototype's subtree may hold nested
            // instances, registering more prototypes, until none is new.
            let mut done: BTreeSet<sdf::Path> = BTreeSet::new();
            loop {
                let fresh: Vec<sdf::Path> = stage
                    .prototypes()
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|p| !done.contains(p))
                    .collect();
                if fresh.is_empty() {
                    break;
                }
                for prototype in fresh {
                    if let Ok(prim) = stage.prim(&prototype)
                        && let Ok(range) = prim.filtered_subtree(self.predicate())
                    {
                        paths.extend(range.filter_map(Result::ok).map(|p| p.path().clone()));
                    }
                    done.insert(prototype);
                }
            }
            // The complete walk registered every instance, including
            // instances in other prototypes. Only those prims can expand.
            for prototype in done {
                if let Ok(prim) = stage.prim(&prototype)
                    && let Ok(instances) = prim.instances()
                {
                    for path in instances {
                        if let Ok(instance) = stage.prim(&path)
                            && hydra::PrimAPI::should_expand_instances(&instance).unwrap_or(false)
                        {
                            expand.insert(path);
                        }
                    }
                }
            }
        } else if self.prim(root).is_defined()
            && let Ok(start) = stage.prim(root)
        {
            let expanded = self.globals.expanded(root);
            if let Ok(range) = start.filtered_subtree(self.predicate().with_instance_proxies(expanded)) {
                for prim in range.filter_map(Result::ok) {
                    if !expanded
                        && prim.is_instance().unwrap_or(false)
                        && hydra::PrimAPI::should_expand_instances(&prim).unwrap_or(false)
                    {
                        expand.insert(prim.path().clone());
                    }
                    paths.push(prim.path().clone());
                }
            }
        }
        let added: Vec<Added> = self
            .population_paths(&stage, paths, &expand)
            .into_iter()
            .map(|path| {
                let ty = self.read_prim(&stage, &path, true).unwrap_or_default().ty;
                Added { path, ty }
            })
            .collect();
        {
            let mut populated = self.populated.borrow_mut();
            for entry in &added {
                populated.insert(entry.path.clone(), ());
            }
        }
        added
    }

    /// The prims populated at and under `root`, parents first, no longer
    /// recorded as populated.
    fn unpopulate(&self, root: &sdf::Path) -> Vec<sdf::Path> {
        let mut populated = self.populated.borrow_mut();
        let paths = populated.subtree(root).map(|(path, ())| path.clone()).collect();
        populated.remove_subtree(root);
        paths
    }

    /// The population in namespace order. The stage walk stops at each
    /// native instance. Only an expanded instance needs a proxy walk.
    fn population_paths(&self, stage: &usd::Stage, paths: Vec<sdf::Path>, expand: &sdf::PathSet) -> Vec<sdf::Path> {
        let mut representing: Option<sdf::Path> = None;
        let mut kept = Vec::with_capacity(paths.len());
        let proxies = self.predicate().with_instance_proxies(true);
        for path in paths {
            if representing.as_ref().is_some_and(|m| path.has_prefix(m)) {
                continue;
            }
            let prim = stage.prim(&path);
            kept.push(path);
            let Ok(prim) = prim else {
                continue;
            };
            if self.represents_descendants(&prim) {
                representing = Some(prim.path().clone());
            } else if expand.contains(prim.path())
                && let Ok(mut descendants) = prim.filtered_descendants(proxies)
            {
                self.globals.expansions.borrow_mut().insert(prim.path().clone(), ());
                while let Some(Ok(proxy)) = descendants.next() {
                    if self.represents_descendants(&proxy) {
                        descendants.prune_children();
                    }
                    kept.push(proxy.path().clone());
                }
            }
        }
        kept
    }

    /// Whether `path` is a USD prototype the index has populated.
    fn holds_prototype(&self, path: &sdf::Path) -> bool {
        self.populated.borrow().contains_key(path)
            && self
                .stage()
                .and_then(|stage| stage.prim(path).ok()?.is_prototype().ok())
                .unwrap_or(false)
    }

    /// The adapters serving `prim` ([`AdapterRegistry::adapters`]), held per
    /// prim type.
    fn adapters(&self, prim: &usd::Prim) -> Rc<Adapters> {
        let Ok(info) = prim.prim_type_info() else {
            return Rc::new(self.registry.adapters(prim));
        };
        if let Some(adapters) = self.adapters.borrow().get(info.id()) {
            return adapters.clone();
        }
        let adapters = Rc::new(self.registry.adapters(prim));
        self.adapters.borrow_mut().insert(info.id().clone(), adapters.clone());
        adapters
    }

    /// How `prim` stands in the population, by its type's adapter.
    fn population_mode(&self, prim: &usd::Prim) -> PopulationMode {
        self.adapters(prim).population_mode()
    }

    /// Whether `prim`'s adapter represents its descendants
    /// (`RepresentsSelfAndDescendents`).
    fn represents_descendants(&self, prim: &usd::Prim) -> bool {
        self.population_mode(prim) == PopulationMode::RepresentsSelfAndDescendants
    }

    /// The nearest strict ancestor of `path` that represents its
    /// descendants, so that `path` is no prim of the index
    /// (`_FindResponsibleAncestor`).
    fn representing(&self, stage: &usd::Stage, path: &sdf::Path) -> Option<usd::Prim> {
        path.strict_ancestors_below_root()
            .filter_map(|a| stage.prim(&a).ok())
            .find(|p| self.represents_descendants(p))
    }

    /// For a prim its type's adapter has represented by an ancestor
    /// ([`PopulationMode::RepresentedByAncestor`]: a shader, a node graph),
    /// the nearest ancestor whose adapter represents its descendants (a
    /// material, a light filter), which represents it, and the prim.
    fn representing_ancestor(&self, path: &sdf::Path) -> Option<(usd::Prim, usd::Prim)> {
        let stage = self.stage()?;
        let prim = stage.prim(path).ok()?;
        if !prim.is_valid().unwrap_or(false) || self.population_mode(&prim) != PopulationMode::RepresentedByAncestor {
            return None;
        }
        Some((self.representing(&stage, path)?, prim))
    }

    /// The locators the properties `names` on `path` dirty, from the prim's
    /// adapters: come or gone where `resync` (UsdImaging's `Resync`
    /// invalidation), changed otherwise (`Update`).
    fn invalidate(&self, path: &sdf::Path, names: &BTreeSet<String>, resync: bool) -> LocatorSet {
        let mut locators = LocatorSet::new();
        let Some(stage) = self.stage() else {
            return locators;
        };
        let Ok(prim) = stage.prim(path) else {
            return locators;
        };
        let container = PrimContainer::new(self.context(&stage, path), self.adapters(&prim));
        for (adapter, ctx) in container.served() {
            for name in names {
                let set = if resync {
                    adapter.invalidate_resynced(&ctx, name)
                } else {
                    adapter.invalidate(&ctx, name)
                };
                locators.insert_set(&set);
            }
        }
        locators
    }

    /// What a change to `properties` of `descendant` dirties on `ancestor`,
    /// which represents it (`InvalidateImagingSubprimFromDescendent`): come
    /// or gone where `resync`, changed otherwise.
    fn invalidate_from_descendant(
        &self,
        ancestor: &usd::Prim,
        descendant: &usd::Prim,
        properties: &BTreeSet<String>,
        resync: bool,
    ) -> LocatorSet {
        self.adapters(ancestor)
            .primary
            .as_ref()
            .map(|a| a.invalidate_from_descendant(ancestor, descendant, properties, resync))
            .unwrap_or_default()
    }

    /// The context the adapters of the prim at `path` read it through.
    fn context(&self, stage: &usd::Stage, path: &sdf::Path) -> PrimContext {
        PrimContext {
            stage: stage.clone(),
            path: path.clone(),
            globals: self.globals.clone(),
            instance: None,
        }
    }

    /// Whether the stage exposes `path` as a prim of this index.
    /// `None` where the stage could not be read.
    fn exposes(&self, stage: &usd::Stage, path: &sdf::Path) -> Option<bool> {
        if !stage.prim_matches(path, self.predicate()).ok()? {
            return Some(false);
        }
        // A material's descendants answer, as
        // `UsdImagingStageSceneIndex::GetPrim` does, though neither
        // population nor `children` reaches them (the material represents
        // them, `RepresentsSelfAndDescendents`).
        Some(self.globals.expanded(path) || !stage.prim(path).ok()?.is_instance_proxy().ok()?)
    }

    /// The prim at `path`, held once read; `None` where the stage could not
    /// be read. `exposed` skips asking whether the stage exposes it, for a
    /// path the traversal has just reached.
    fn read_prim(&self, stage: &usd::Stage, path: &sdf::Path, exposed: bool) -> Option<Prim> {
        if let Some(prim) = self.cache.borrow().get(path) {
            return Some(prim.clone());
        }
        let prim = if exposed || path.is_abs_root() || self.exposes(stage, path)? {
            self.compute(stage, path)?
        } else {
            Prim::default()
        };
        self.cache.borrow_mut().insert(path.clone(), prim.clone());
        Some(prim)
    }

    /// The absolute root's prim, typeless, with the stage's data
    /// (`UsdImagingDataSourceStage`); any other prim's type, the first
    /// opinion among its adapters (`_GetImagingSubprimType`), and its
    /// container. `None` where the stage could not be read.
    fn compute(&self, stage: &usd::Stage, path: &sdf::Path) -> Option<Prim> {
        if path.is_abs_root() {
            return Some(Prim::new(tf::Token::default(), Rc::new(globals::Root(stage.clone()))));
        }
        let usd_prim = stage.prim(path).ok()?;
        let container = PrimContainer::new(self.context(stage, path), self.adapters(&usd_prim));
        let ty = first_type(container.served().map(|(adapter, ctx)| adapter.prim_type(&ctx)));
        Some(Prim::new(ty, Rc::new(container)))
    }

    /// The children of `path`, `None` where the stage could not be read.
    fn compute_children(&self, stage: &usd::Stage, path: &sdf::Path) -> Option<Vec<sdf::Path>> {
        if !path.is_abs_root() && !self.read_prim(stage, path, false)?.is_defined() {
            return Some(Vec::new());
        }
        let prim = stage.prim(path).ok()?;
        // A material's or light filter's descendants are not prims of the
        // index.
        if self.represents_descendants(&prim) {
            return Some(Vec::new());
        }
        let mut children: Vec<sdf::Path> = prim
            .filtered_children(self.predicate().with_instance_proxies(self.globals.expanded(path)))
            .ok()?
            .iter()
            .map(|c| c.path().clone())
            .collect();
        if path.is_abs_root() {
            // Prototypes are prims of this index too, as in UsdImaging; the
            // native-instancing filter re-roots them.
            children.extend(stage.prototypes().ok()?);
        }
        Some(children)
    }
}

impl SceneIndex for StageSceneIndex {
    /// A read the stage refused (busy with an edit) answers nothing and is
    /// asked again next time.
    fn prim(&self, path: &sdf::Path) -> Prim {
        self.stage()
            .and_then(|stage| self.read_prim(&stage, path, false))
            .unwrap_or_default()
    }

    /// Held until a resync at or above `path` or of one of its children,
    /// as the prims are held, since listing a prim's children composes them.
    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        if let Some(children) = self.children.borrow().get(path) {
            return children.clone();
        }
        let Some(stage) = self.stage() else {
            return Vec::new();
        };
        let Some(children) = self.compute_children(&stage, path) else {
            return Vec::new();
        };
        self.children.borrow_mut().insert(path.clone(), children.clone());
        children
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.observers.remove(observer);
    }
}

/// State every data source of one stage scene index shares: the current
/// time, and the data that may vary over time
/// (`UsdImagingStageSceneIndex::_StageGlobals`).
pub struct Globals {
    time: Cell<usd::TimeCode>,
    /// Outermost native instances expanded by `HydraPrimAPI`.
    expansions: RefCell<sdf::PathTable<()>>,
    /// Per prim, the locators of data sources built so far whose value may
    /// vary over time (Hydra's `FlagAsTimeVarying`).
    time_varying: RefCell<sdf::PathTable<LocatorSet>>,
    /// The asset-valued attributes whose data sources were built, which a
    /// change to how asset paths resolve beneath them dirties
    /// (`FlagAsAssetPathDependent`).
    asset_dependents: RefCell<sdf::PathTable<()>>,
}

impl Default for Globals {
    /// Time code 0, a default-constructed `UsdTimeCode`'s, as
    /// `_StageGlobals` starts.
    fn default() -> Self {
        Self {
            time: Cell::new(usd::TimeCode::new(0.0)),
            expansions: RefCell::default(),
            time_varying: RefCell::default(),
            asset_dependents: RefCell::default(),
        }
    }
}

impl Globals {
    /// Whether the prim belongs to an expanded instance, including its root.
    fn expanded(&self, path: &sdf::Path) -> bool {
        let expansions = self.expansions.borrow();
        !expansions.is_empty() && expansions.contains_ancestor(path)
    }

    /// The index's current time.
    pub fn time(&self) -> usd::TimeCode {
        self.time.get()
    }

    /// The index's time moved by the shutter offset `offset`.
    pub fn time_at(&self, offset: f32) -> usd::TimeCode {
        usd::TimeCode::new(self.time().value() + f64::from(offset))
    }

    /// Records that the data at `locator` on `path` may vary over time.
    pub fn flag_time_varying(&self, path: &sdf::Path, locator: Locator) {
        self.time_varying
            .borrow_mut()
            .get_or_insert_default(path)
            .insert(locator);
    }

    /// Records that the data built for the asset-valued attribute at `path`
    /// depends on how its asset paths resolve.
    pub fn flag_asset_dependent(&self, path: &sdf::Path) {
        self.asset_dependents.borrow_mut().insert(path.clone(), ());
    }

    /// The asset-valued attributes recorded at or under `root`.
    fn asset_dependents_under(&self, root: &sdf::Path) -> Vec<sdf::Path> {
        self.asset_dependents
            .borrow()
            .subtree(root)
            .map(|(path, ())| path.clone())
            .collect()
    }

    fn forget_under(&self, root: &sdf::Path) {
        self.expansions.borrow_mut().remove_subtree(root);
        self.time_varying.borrow_mut().remove_subtree(root);
        self.asset_dependents.borrow_mut().remove_subtree(root);
    }
}

/// What an adapter knows about the prim it builds data for.
#[derive(Clone)]
pub struct PrimContext {
    pub stage: usd::Stage,
    pub path: sdf::Path,
    pub globals: Rc<Globals>,
    /// The instance of the multiple-apply API schema the adapter serves,
    /// `None` for any other adapter (UsdImaging's `appliedInstanceName`).
    pub instance: Option<tf::Token>,
}

impl PrimContext {
    /// The USD prim.
    pub fn prim(&self) -> Option<usd::Prim> {
        self.stage.prim(&self.path).ok()
    }

    /// Records that the data at `locator` may vary over time when
    /// `attribute`'s value may.
    pub fn flag_if_varying(&self, attribute: &usd::Attribute, locator: Locator) {
        if attribute.might_be_time_varying().unwrap_or(false) {
            self.globals.flag_time_varying(&self.path, locator);
        }
    }
}

/// A prim's container: what its adapters contribute, overlaid strongest
/// first (`_GetImagingSubprimData`), each adapter reading the prim's
/// context with the instance name of the API schema it serves.
struct PrimContainer {
    ctx: PrimContext,
    adapters: Rc<Adapters>,
}

impl PrimContainer {
    fn new(ctx: PrimContext, adapters: Rc<Adapters>) -> Self {
        Self { ctx, adapters }
    }

    /// Each adapter with the context it reads the prim through.
    fn served(&self) -> impl Iterator<Item = (&Rc<dyn adapter::Adapter>, Cow<'_, PrimContext>)> {
        self.adapters.entries.iter().map(|entry| {
            let ctx = match &entry.instance {
                None => Cow::Borrowed(&self.ctx),
                Some(instance) => Cow::Owned(PrimContext {
                    instance: Some(instance.clone()),
                    ..self.ctx.clone()
                }),
            };
            (&entry.adapter, ctx)
        })
    }
}

impl Container for PrimContainer {
    fn names(&self) -> Vec<tf::Token> {
        Overlay::union(self.served().map(|(adapter, ctx)| adapter.names(&ctx)))
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        Overlay::resolve(self.served().filter_map(|(adapter, ctx)| adapter.get(&ctx, name)))
            .filter(|d| !matches!(d, DataSource::Block))
    }
}

/// Whether `prim`'s schema type is `schema` or derives from it (C++
/// `UsdPrim::IsA`); `false` when the prim cannot be read.
pub(crate) fn is_a(prim: &usd::Prim, schema: &'static str) -> bool {
    prim.is_a(schema).unwrap_or(false)
}

/// A test of whether a path lies at or under one of `roots`, built once for
/// a batch of notices. A few roots are compared with each path; more are
/// looked up by each path's ancestors, so that dropping what a batch
/// covers from a cache costs the cache's size times a path's depth.
pub(crate) fn under_any(roots: &[sdf::Path]) -> impl Fn(&sdf::Path) -> bool + '_ {
    const FEW: usize = 8;
    let set: Option<sdf::PathSet> = (roots.len() > FEW).then(|| roots.iter().cloned().collect());
    move |path| match &set {
        Some(set) => path.ancestors().any(|a| set.contains(&a)),
        None => roots.iter().any(|root| path.has_prefix(root)),
    }
}

/// The container `container` holds at `name`, a name read at run time (the
/// schema helpers take static names).
pub(crate) fn child_container(container: &ContainerHandle, name: &str) -> Option<ContainerHandle> {
    container.get(&tf::Token::from(name))?.as_container().cloned()
}
