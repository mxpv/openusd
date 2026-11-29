//! Flattening: each prim's data with what it inherits resolved down the
//! hierarchy, as `HdFlatteningSceneIndex`.
//!
//! The index flattens the data sources its providers name
//! ([`FlattenedDataSourceProvider`]); every other name reads through. Each
//! prim's flattened data source is computed when first read and cached until
//! a notice invalidates it. [`flattened_data_source_providers`] are Hydra's:
//!
//! - `xform`: the world transform, local × parent unless the stack resets.
//! - `visibility`: the prim's own, else its parent's, else visible.
//! - `purpose`: the prim's own, else its parent's when inheritable, else its
//!   fallback.
//! - `primvars`: the prim's own, plus its ancestors' constant primvars it
//!   does not define.
//! - `coordSysBinding`: the prim's own bindings overlaid on its parent's.
//!
//! When a prim's data is dirtied, its descendants are dirtied for what the
//! providers say they inherit, but only the descendants whose flattened data
//! was read since it was last dirtied: the walk down from the dirtied prim
//! skips the subtree of a prim that had cached none of it.

use std::any::Any;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use openusd::{gf, sdf, tf, vt};

use crate::hd::data_source::retained::{RetainedContainer, value};
use crate::hd::data_source::{
    Container, ContainerHandle, DataSource, Invalidatable, Overlay, Sampled, SampledHandle, merged_sample_times,
};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
use crate::hd::schema::{PrimvarSchema, PurposeSchema, VisibilitySchema, XformSchema};
use crate::hd::tokens::{coord_sys, imageable, primvars, sentinel, xform};

/// A scene index whose prims carry their inherited data resolved.
pub struct FlatteningSceneIndex {
    input: SceneIndexHandle,
    me: Weak<FlatteningSceneIndex>,
    names: Vec<tf::Token>,
    /// The locator of each name, parallel to `names`.
    locators: Vec<Locator>,
    /// The locators of every name, as one set.
    all: LocatorSet,
    /// The container sentinel's locator.
    container: Locator,
    providers: Vec<FlattenedDataSourceProviderHandle>,
    /// The prims read through this index (C++ `_prims`). An entry without a
    /// data source is a prim added again since it was read, kept as C++
    /// keeps its table entry.
    prims: RefCell<sdf::PathTable<Option<Rc<PrimLevel>>>>,
    /// The prims read since the last notice (C++ `_recentPrims`), moved
    /// into `prims` when the next one arrives. Until then they are not in
    /// the hierarchy, and an ancestor without data read before them is not
    /// wrapped.
    recent: RefCell<BTreeMap<sdf::Path, Rc<PrimLevel>>>,
    observers: Observers,
}

impl FlatteningSceneIndex {
    /// A flattening index over `input`, flattening each name with its
    /// provider, in the order given.
    pub fn new(
        input: SceneIndexHandle,
        providers: impl IntoIterator<Item = (tf::Token, FlattenedDataSourceProviderHandle)>,
    ) -> Rc<Self> {
        let (names, providers): (Vec<tf::Token>, _) = providers.into_iter().unzip();
        let locators: Vec<Locator> = names.iter().map(|n| Locator::new([n.clone()])).collect();
        let index = Rc::new_cyclic(|me| Self {
            input: input.clone(),
            me: me.clone(),
            names,
            all: locators.iter().cloned().collect(),
            locators,
            container: Locator::new([sentinel::CONTAINER]),
            providers,
            prims: RefCell::default(),
            recent: RefCell::default(),
            observers: Observers::default(),
        });
        let observer: Weak<dyn Observer> = index.me.clone();
        input.add_observer(observer);
        index
    }

    /// The names flattened, in the order of their providers.
    pub fn flattened_names(&self) -> &[tf::Token] {
        &self.names
    }

    /// `_ConsolidateRecentPrims`: the prims read since the last notice join
    /// the prim table.
    fn consolidate_recent_prims(&self) {
        let recent = self.recent.take();
        let mut prims = self.prims.borrow_mut();
        for (path, level) in recent {
            prims.insert(path, Some(level));
        }
    }

    /// `_DirtyHierarchy`: each cached prim at or under `path` drops what
    /// `relative` invalidates, and each one besides `path` that dropped
    /// something is dirtied at `locators`; the subtree of a prim that
    /// dropped nothing is skipped, as nothing below it read through it.
    ///
    /// The subtree's prims are copied out of the table, and the table
    /// released, before any is dirtied, so that an invalidated container may
    /// read the index. A root that drops nothing ends the walk before any
    /// copy.
    fn dirty_hierarchy(
        &self,
        path: &sdf::Path,
        relative: &[LocatorSet],
        locators: &LocatorSet,
        out: &mut Vec<Dirtied>,
    ) {
        let root = self.prims.borrow().get(path).cloned().flatten();
        if root.is_some_and(|level| !level.prim_dirtied(relative)) {
            return;
        }
        // TODO(perf): C++ walks the table in place and jumps past a skipped
        // subtree (`GetNextSubtree`); this copies the subtree and steps over
        // a skipped one entry by entry.
        let levels: Vec<(sdf::Path, Rc<PrimLevel>)> = self
            .prims
            .borrow()
            .subtree(path)
            .filter(|(p, _)| *p != path)
            .filter_map(|(p, level)| Some((p.clone(), level.clone()?)))
            .collect();
        // The walk is depth-first: one skipped root covers every prim until
        // the first one outside it.
        let mut skipped: Option<sdf::Path> = None;
        for (prim, level) in levels {
            if skipped.as_ref().is_some_and(|s| prim.has_prefix(s)) {
                continue;
            }
            if level.prim_dirtied(relative) {
                out.push(Dirtied {
                    path: prim,
                    locators: locators.clone(),
                });
            } else {
                skipped = Some(prim);
            }
        }
    }

    /// `_PrimDirtied`: the relative locators each flattened name loses, and
    /// what descendants are dirtied at.
    fn prim_dirtied(&self, entry: &Dirtied, out: &mut Vec<Dirtied>) {
        let mut relative = vec![LocatorSet::new(); self.names.len()];
        let mut dirty = LocatorSet::new();
        let root = Locator::default();
        for (i, locator) in self.locators.iter().enumerate() {
            if !entry.locators.intersects(locator) {
                continue;
            }
            if entry.locators.contains(locator) {
                relative[i] = LocatorSet::universal();
                dirty.insert(locator.clone());
                continue;
            }
            for dirtied in entry.locators.iter().filter(|l| l.has_prefix(locator)) {
                relative[i].insert(dirtied.replace_prefix(locator, &root));
            }
            self.providers[i].dirty_for_descendants(&mut relative[i]);
            if relative[i].is_universal() {
                dirty.insert(locator.clone());
                continue;
            }
            dirty.insert_set(&relative[i].replace_prefix(&root, locator));
        }
        if !dirty.is_empty() {
            self.dirty_hierarchy(&entry.path, &relative, &dirty, out);
        }
        if entry.locators.contains(&self.container)
            && let Some(Some(level)) = self.prims.borrow().get(&entry.path)
        {
            level.prim_container_dirtied();
        }
    }
}

impl SceneIndex for FlatteningSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        if let Some(Some(level)) = self.prims.borrow().get(path) {
            return Prim {
                ty: level.ty.clone(),
                data: Some(level.clone()),
            };
        }
        if let Some(level) = self.recent.borrow().get(path) {
            return Prim {
                ty: level.ty.clone(),
                data: Some(level.clone()),
            };
        }
        let input = self.input.prim(path);
        // A prim without data is wrapped only when the table holds it or a
        // prim below it, so that dirtying walks down through it.
        if input.data.is_none() && !self.prims.borrow().contains_subtree(path) {
            return input;
        }
        let level = Rc::new(PrimLevel {
            index: self.me.clone(),
            path: path.clone(),
            ty: input.ty.clone(),
            prim_source: RefCell::new(Cached::Held(input.data)),
            computed: RefCell::new(vec![Cached::Empty; self.names.len()]),
        });
        self.recent.borrow_mut().insert(path.clone(), level.clone());
        Prim {
            ty: input.ty,
            data: Some(level),
        }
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

impl Observer for FlatteningSceneIndex {
    /// A prim added again dirties the descendants that read its flattened
    /// data, for every flattened name, after the added entries; its own data
    /// is read anew.
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        self.consolidate_recent_prims();
        // TODO(rayon): C++ walks each entry's subtree in parallel
        // (`WorkParallelForN`); the prim table would need to be shared.
        let relative = vec![LocatorSet::universal(); self.names.len()];
        let mut dirtied = Vec::new();
        for entry in entries {
            self.dirty_hierarchy(&entry.path, &relative, &self.all, &mut dirtied);
        }
        {
            let mut prims = self.prims.borrow_mut();
            for entry in entries {
                if let Some(level) = prims.get_mut(&entry.path) {
                    *level = None;
                }
            }
        }
        self.observers.send_added(self, entries);
        if !dirtied.is_empty() {
            self.observers.send_dirtied(self, &dirtied);
        }
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        self.consolidate_recent_prims();
        {
            let mut prims = self.prims.borrow_mut();
            for entry in entries {
                if entry.path.is_abs_root() {
                    prims.clear();
                    continue;
                }
                prims.remove_subtree(&entry.path);
            }
        }
        self.observers.send_removed(self, entries);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        self.consolidate_recent_prims();
        // TODO(rayon): C++ handles the entries in parallel, as for additions.
        let mut out = entries.to_vec();
        for entry in entries {
            self.prim_dirtied(entry, &mut out);
        }
        self.observers.send_dirtied(self, &out);
    }

    /// As removals of the old paths and additions of the new ones, as
    /// `HdSingleInputFilteringSceneIndexBase` passes renames on.
    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

/// What a [`FlattenedDataSourceProvider`] reads to flatten one data source
/// of one prim (`HdFlattenedDataSourceProvider::Context`).
pub struct FlattenedDataSourceContext<'a> {
    index: &'a FlatteningSceneIndex,
    path: &'a sdf::Path,
    name: &'a tf::Token,
    prim: &'a Prim,
}

impl FlattenedDataSourceContext<'_> {
    /// The prim being flattened.
    pub fn prim_path(&self) -> &sdf::Path {
        self.path
    }

    /// The name of the data source being flattened.
    pub fn name(&self) -> &tf::Token {
        self.name
    }

    /// The prim's type in the input scene index (C++ `GetInputPrimType`).
    pub fn prim_type(&self) -> &tf::Token {
        &self.prim.ty
    }

    /// The prim's own data source at the name, from the input scene index
    /// (C++ `GetInputDataSource`).
    pub fn input(&self) -> Option<ContainerHandle> {
        self.prim.data.as_ref()?.get(self.name)?.as_container().cloned()
    }

    /// The parent's flattened data source at the name, `None` for the
    /// absolute root (C++ `GetFlattenedDataSourceFromParentPrim`).
    pub fn parent(&self) -> Option<ContainerHandle> {
        if self.path.is_abs_root() {
            return None;
        }
        let parent = self.index.prim(&self.path.parent()?).data?;
        parent.get(self.name)?.as_container().cloned()
    }
}

/// Flattens one data source (`HdFlattenedDataSourceProvider`).
pub trait FlattenedDataSourceProvider {
    /// The flattened data source, `None` when there is none (C++
    /// `GetFlattenedDataSource`).
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle>;

    /// What descendants inherit of a change at `locators`, which are
    /// relative to the data source and neither empty nor universal: the
    /// provider keeps, drops or widens them, the universal set standing for
    /// the whole data source (`ComputeDirtyLocatorsForDescendants`).
    fn dirty_for_descendants(&self, locators: &mut LocatorSet);
}

/// A provider handle.
pub type FlattenedDataSourceProviderHandle = Rc<dyn FlattenedDataSourceProvider>;

/// Hydra's providers, by the name each flattens
/// (`HdFlattenedDataSourceProviders`).
pub fn flattened_data_source_providers() -> Vec<(tf::Token, FlattenedDataSourceProviderHandle)> {
    vec![
        (
            tf::Token::from(coord_sys::COORD_SYS_BINDING),
            Rc::new(FlattenedOverlayDataSourceProvider),
        ),
        (
            tf::Token::from(primvars::PRIMVARS),
            Rc::new(FlattenedPrimvarsDataSourceProvider),
        ),
        (
            tf::Token::from(imageable::PURPOSE),
            Rc::new(FlattenedPurposeDataSourceProvider),
        ),
        (
            tf::Token::from(imageable::VISIBILITY),
            Rc::new(FlattenedVisibilityDataSourceProvider),
        ),
        (tf::Token::from(xform::XFORM), Rc::new(FlattenedXformDataSourceProvider)),
    ]
}

/// A container cached once computed, which may be that there is none (C++
/// `_ContainerDataSourceCache`).
#[derive(Clone, Default)]
enum Cached {
    #[default]
    Empty,
    Held(Option<ContainerHandle>),
}

impl Cached {
    /// The container cached, `None` when nothing is (C++ `Get`).
    fn get(&self) -> Option<&Option<ContainerHandle>> {
        match self {
            Cached::Empty => None,
            Cached::Held(container) => Some(container),
        }
    }
}

/// A prim's data with its flattened data sources
/// (`_PrimLevelWrappingDataSource`).
struct PrimLevel {
    index: Weak<FlatteningSceneIndex>,
    path: sdf::Path,
    ty: tf::Token,
    /// The input prim's data, empty once it must be read again.
    prim_source: RefCell<Cached>,
    /// Each flattened data source, parallel to the index's names.
    computed: RefCell<Vec<Cached>>,
}

impl PrimLevel {
    /// The input prim's data, read again once dropped (C++
    /// `_GetPrimSource`).
    fn prim_source(&self) -> Option<ContainerHandle> {
        if let Some(source) = self.prim_source.borrow().get() {
            return source.clone();
        }
        let source = self.index.upgrade()?.input.prim(&self.path).data;
        self.prim_source.replace(Cached::Held(source.clone()));
        source
    }

    /// Drops or invalidates what `relative` names of each flattened data
    /// source computed: whether anything was. An invalidated container is
    /// called with no cache borrowed, so that it may read the index.
    fn prim_dirtied(&self, relative: &[LocatorSet]) -> bool {
        let mut any = false;
        for (slot, relative) in relative.iter().enumerate() {
            if relative.is_empty() {
                continue;
            }
            let Some(source) = self.computed.borrow()[slot].get().cloned() else {
                continue;
            };
            if !relative.is_universal()
                && let Some(invalidatable) = source.as_ref().and_then(|s| s.as_invalidatable())
            {
                any |= invalidatable.invalidate(relative);
                continue;
            }
            self.computed.borrow_mut()[slot] = Cached::Empty;
            any = true;
        }
        any
    }

    /// Drops the input prim's data, so that it is read again
    /// (`PrimContainerDirtied`).
    fn prim_container_dirtied(&self) {
        self.prim_source.replace(Cached::Empty);
    }
}

impl Container for PrimLevel {
    /// The prim's names, then every flattened name it lacks.
    fn names(&self) -> Vec<tf::Token> {
        let Some(index) = self.index.upgrade() else {
            return Vec::new();
        };
        let mut names = self.prim_source().map(|s| s.names()).unwrap_or_default();
        for name in &index.names {
            if !names.contains(name) {
                names.push(name.clone());
            }
        }
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let index = self.index.upgrade()?;
        let Some(slot) = index.names.iter().position(|n| n == name) else {
            return self.prim_source()?.get(name);
        };
        if let Some(source) = self.computed.borrow()[slot].get() {
            return source.clone().map(DataSource::Container);
        }
        let input = Prim {
            ty: self.ty.clone(),
            data: self.prim_source(),
        };
        let ctx = FlattenedDataSourceContext {
            index: &index,
            path: &self.path,
            name,
            prim: &input,
        };
        let source = index.providers[slot].flatten(&ctx);
        // The provider may have read this prim's slot meanwhile; the first
        // result cached stands, as C++ `Cache` keeps it.
        let mut computed = self.computed.borrow_mut();
        if let Some(cached) = computed[slot].get() {
            return cached.clone().map(DataSource::Container);
        }
        computed[slot] = Cached::Held(source.clone());
        source.map(DataSource::Container)
    }
}

/// The prim's own data source overlaid on its parent's flattened one
/// (`HdFlattenedOverlayDataSourceProvider`).
pub struct FlattenedOverlayDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedOverlayDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        let containers: Vec<ContainerHandle> = ctx.input().into_iter().chain(ctx.parent()).collect();
        (!containers.is_empty()).then(|| Overlay::handle(containers))
    }

    fn dirty_for_descendants(&self, _: &mut LocatorSet) {}
}

/// `xform`: the world transform (`HdFlattenedXformDataSourceProvider`).
pub struct FlattenedXformDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedXformDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        let identity = || xform_container(value(gf::Mat4d::IDENTITY));
        let input = ctx.input().map(XformSchema);
        let local = input.as_ref().and_then(XformSchema::matrix);
        if input.as_ref().and_then(XformSchema::reset_xform_stack) == Some(true) {
            return match local {
                Some(_) => input.map(|i| i.0),
                None => Some(identity()),
            };
        }
        let parent = ctx.parent().map(XformSchema);
        let parent_matrix = parent.as_ref().and_then(XformSchema::matrix);
        Some(match (local, parent_matrix) {
            (None, None) => identity(),
            (None, Some(_)) => parent?.0,
            (Some(local), None) => xform_container(DataSource::Sampled(local)),
            (Some(local), Some(parent)) => {
                xform_container(DataSource::Sampled(Rc::new(MatrixCombiner::new(parent, local))))
            }
        })
    }

    fn dirty_for_descendants(&self, locators: &mut LocatorSet) {
        *locators = LocatorSet::universal();
    }
}

/// The local matrix times the parent's world matrix (C++
/// `_MatrixCombinerDataSource`), the product at offset 0 computed once.
struct MatrixCombiner {
    parent: SampledHandle,
    local: SampledHandle,
    at_zero: gf::Mat4d,
}

impl MatrixCombiner {
    fn new(parent: SampledHandle, local: SampledHandle) -> Self {
        let at_zero = combined(&parent, &local, 0.0);
        Self { parent, local, at_zero }
    }
}

impl Sampled for MatrixCombiner {
    fn value(&self, offset: f32) -> Option<vt::Value> {
        let matrix = if offset == 0.0 {
            self.at_zero
        } else {
            combined(&self.parent, &self.local, offset)
        };
        Some(vt::Value::Matrix4d(matrix))
    }

    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        merged_sample_times([&self.parent, &self.local], start, end)
    }
}

/// `visibility`: the prim's own, else its parent's, else visible
/// (`HdFlattenedVisibilityDataSourceProvider`).
pub struct FlattenedVisibilityDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedVisibilityDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        // A visibility read through the schema, as C++
        // `HdVisibilitySchema::GetVisibility` casts it: a block does not
        // count.
        let has_visibility =
            |c: &Option<ContainerHandle>| c.clone().is_some_and(|c| VisibilitySchema(c).visibility().is_some());
        let input = ctx.input();
        if has_visibility(&input) {
            return input;
        }
        let parent = ctx.parent();
        if has_visibility(&parent) {
            return parent;
        }
        Some(RetainedContainer::new([(imageable::VISIBILITY, value(true))]).into_handle())
    }

    fn dirty_for_descendants(&self, locators: &mut LocatorSet) {
        *locators = LocatorSet::universal();
    }
}

/// `purpose`: the prim's own, else its parent's when inheritable, else its
/// fallback alone (`HdFlattenedPurposeDataSourceProvider`).
pub struct FlattenedPurposeDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedPurposeDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        // Members read through the schema, as `HdPurposeSchema`'s getters
        // cast them: a block does not count.
        let input = ctx.input().map(PurposeSchema);
        if input.as_ref().and_then(PurposeSchema::purpose).is_some() {
            return input.map(|i| i.0);
        }
        if let Some(parent) = ctx.parent().map(PurposeSchema)
            && parent.inheritable() == Some(true)
        {
            return Some(parent.0);
        }
        if let Some(fallback) = input.as_ref().and_then(PurposeSchema::fallback) {
            return Some(RetainedContainer::new([(imageable::PURPOSE, value(fallback))]).into_handle());
        }
        input.map(|i| i.0)
    }

    fn dirty_for_descendants(&self, locators: &mut LocatorSet) {
        *locators = LocatorSet::universal();
    }
}

/// `primvars`: the prim's own, plus its ancestors' constant primvars
/// (`HdFlattenedPrimvarsDataSourceProvider`).
pub struct FlattenedPrimvarsDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedPrimvarsDataSourceProvider {
    fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        // Always a data source of its own, even with no primvar of the
        // prim's: only constant primvars inherit, which it filters. A parent
        // flattened by another provider passes nothing on.
        let parent = ctx.parent().and_then(|parent| {
            let parent: Rc<dyn Any> = parent;
            parent.downcast::<FlattenedPrimvars>().ok()
        });
        Some(Rc::new(FlattenedPrimvars {
            local: ctx.input(),
            parent,
            cache: RefCell::default(),
            constant_names: RefCell::default(),
        }))
    }

    fn dirty_for_descendants(&self, locators: &mut LocatorSet) {
        // A changed interpolation changes which primvars are inherited.
        if locators.iter().any(intersects_interpolation) {
            *locators = LocatorSet::universal();
        }
    }
}

/// A prim's primvars and its ancestors' constant ones, each cached when first
/// read (C++ `_PrimvarsDataSource`).
struct FlattenedPrimvars {
    local: Option<ContainerHandle>,
    parent: Option<Rc<FlattenedPrimvars>>,
    /// Each primvar read: `None` for one that is absent.
    cache: RefCell<BTreeMap<tf::Token, Option<ContainerHandle>>>,
    /// The names of the constant primvars this prim and its ancestors
    /// define, once read (C++ `_constantPrimvarNames`).
    constant_names: RefCell<Option<Rc<BTreeSet<tf::Token>>>>,
}

impl FlattenedPrimvars {
    fn uncached(&self, name: &tf::Token) -> Option<ContainerHandle> {
        if let Some(own) = self.local.as_ref().and_then(|l| l.get(name)?.as_container().cloned()) {
            return Some(own);
        }
        let inherited = self.parent.as_ref()?.get(name)?.as_container().cloned()?;
        is_constant(&inherited).then_some(inherited)
    }

    /// The parent's constant names and this prim's own constant primvars.
    /// A primvar this prim overrides as non-constant keeps its inherited
    /// name, as C++ `_GetConstantPrimvarNamesUncached` keeps it.
    fn constant_names(&self) -> Rc<BTreeSet<tf::Token>> {
        if let Some(names) = self.constant_names.borrow().as_ref() {
            return names.clone();
        }
        let mut names = self
            .parent
            .as_ref()
            .map(|p| (*p.constant_names()).clone())
            .unwrap_or_default();
        if let Some(local) = &self.local {
            for name in local.names() {
                if local
                    .get(&name)
                    .and_then(|d| d.as_container().cloned())
                    .is_some_and(|c| is_constant(&c))
                {
                    names.insert(name);
                }
            }
        }
        let names = Rc::new(names);
        self.constant_names.replace(Some(names.clone()));
        names
    }
}

impl Container for FlattenedPrimvars {
    /// The prim's primvars, then the constant names of its ancestors it
    /// lacks, in name order. As in C++ `_PrimvarsDataSource::GetNames`, a
    /// name stays listed where a nearer ancestor overrides it as
    /// non-constant, though it reads as none there.
    fn names(&self) -> Vec<tf::Token> {
        let mut names = self.local.as_ref().map(|l| l.names()).unwrap_or_default();
        let Some(parent) = &self.parent else {
            return names;
        };
        // TODO(perf): each inherited name scans the local names; a set
        // would answer it for long primvar lists.
        let inherited: Vec<tf::Token> = parent
            .constant_names()
            .iter()
            .filter(|n| !names.contains(n))
            .cloned()
            .collect();
        names.extend(inherited);
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if let Some(cached) = self.cache.borrow().get(name) {
            return cached.clone().map(DataSource::Container);
        }
        let primvar = self.uncached(name);
        self.cache.borrow_mut().insert(name.clone(), primvar.clone());
        primvar.map(DataSource::Container)
    }

    fn as_invalidatable(&self) -> Option<&dyn Invalidatable> {
        Some(self)
    }
}

impl Invalidatable for FlattenedPrimvars {
    fn invalidate(&self, dirty: &LocatorSet) -> bool {
        let mut cache = self.cache.borrow_mut();
        let mut any = false;
        for locator in dirty.iter() {
            if intersects_interpolation(locator) {
                cache.clear();
                self.constant_names.take();
                return true;
            }
            any |= cache.remove(&locator.elements()[0]).is_some();
        }
        any
    }
}

/// An `xform` container holding `matrix`, its stack reset.
fn xform_container(matrix: DataSource) -> ContainerHandle {
    RetainedContainer::new([(xform::MATRIX, matrix), (xform::RESET_XFORM_STACK, value(true))]).into_handle()
}

/// `local` times `parent` at `offset`, a matrix that cannot be read taken as
/// the identity.
fn combined(parent: &SampledHandle, local: &SampledHandle, offset: f32) -> gf::Mat4d {
    let matrix = |s: &SampledHandle| s.value(offset)?.try_as_matrix_4d();
    matrix(local).unwrap_or(gf::Mat4d::IDENTITY) * matrix(parent).unwrap_or(gf::Mat4d::IDENTITY)
}

/// Whether a locator relative to `primvars` may change an interpolation.
fn intersects_interpolation(locator: &Locator) -> bool {
    locator.elements().len() < 2 || locator.elements()[1] == primvars::INTERPOLATION
}

/// Whether `primvar` has constant interpolation.
fn is_constant(primvar: &ContainerHandle) -> bool {
    PrimvarSchema(primvar.clone())
        .interpolation()
        .is_some_and(|i| i == primvars::CONSTANT)
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::hd::data_source::locate;
    use crate::hd::data_source::retained::{RetainedContainer, block, container, value};
    use crate::hd::scene_index::RetainedSceneIndex;
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    fn prim(entries: Vec<(&str, DataSource)>) -> Prim {
        Prim::new("", RetainedContainer::new(entries).into_handle())
    }

    fn xform(translation: [f64; 3], reset: Option<bool>) -> (&'static str, DataSource) {
        let mut entries = vec![(xform::MATRIX, value(gf::Mat4d::translation(translation)))];
        if let Some(reset) = reset {
            entries.push((xform::RESET_XFORM_STACK, value(reset)));
        }
        (xform::XFORM, container(entries))
    }

    fn primvar(name: &'static str, interpolation: &'static str, v: i32) -> (&'static str, DataSource) {
        (
            name,
            container([
                (primvars::PRIMVAR_VALUE, value(v)),
                (primvars::INTERPOLATION, value(tf::Token::from(interpolation))),
            ]),
        )
    }

    fn flatten(scene: &Rc<RetainedSceneIndex>) -> Rc<FlatteningSceneIndex> {
        FlatteningSceneIndex::new(scene.clone(), flattened_data_source_providers())
    }

    fn read(index: &dyn SceneIndex, path: &str, locator: &str) -> Option<vt::Value> {
        locate(&index.prim(&p(path)).data?, &Locator::parse(locator))?.value()
    }

    fn translation(index: &dyn SceneIndex, path: &str) -> Option<gf::Vec3d> {
        Some(
            read(index, path, "xform/matrix")?
                .try_as_matrix_4d()?
                .extract_translation(),
        )
    }

    fn dirtied(notices: Vec<Notice>) -> Vec<(String, String)> {
        notices
            .into_iter()
            .filter_map(|n| match n {
                Notice::Dirtied(d) => {
                    let locators: Vec<String> = d.locators.iter().map(ToString::to_string).collect();
                    Some((d.path.to_string(), locators.join(" ")))
                }
                _ => None,
            })
            .collect()
    }

    #[test]
    fn world_xform() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (p("/a"), prim(vec![xform([1.0, 0.0, 0.0], None)])),
            (p("/a/b"), prim(vec![xform([0.0, 2.0, 0.0], None)])),
            (p("/a/b/c"), prim(vec![])),
            (p("/a/r"), prim(vec![xform([0.0, 0.0, 3.0], Some(true))])),
        ]);
        let index = flatten(&scene);
        assert_eq!(translation(index.as_ref(), "/a/b"), Some(gf::vec3d(1.0, 2.0, 0.0)));
        assert_eq!(translation(index.as_ref(), "/a/b/c"), Some(gf::vec3d(1.0, 2.0, 0.0)));
        assert_eq!(translation(index.as_ref(), "/a/r"), Some(gf::vec3d(0.0, 0.0, 3.0)));
        assert_eq!(
            read(index.as_ref(), "/a/b", "xform/resetXformStack"),
            Some(vt::Value::Bool(true))
        );
    }

    #[test]
    fn identity_xform() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([(p("/a"), prim(vec![]))]);
        let index = flatten(&scene);
        assert_eq!(
            read(index.as_ref(), "/a", "xform/matrix"),
            Some(vt::Value::Matrix4d(gf::Mat4d::IDENTITY))
        );
    }

    #[test]
    fn inherited_visibility() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![(
                    imageable::VISIBILITY,
                    container([(imageable::VISIBILITY, value(false))]),
                )]),
            ),
            (p("/a/b"), prim(vec![])),
            (
                p("/a/c"),
                prim(vec![(
                    imageable::VISIBILITY,
                    container([(imageable::VISIBILITY, value(true))]),
                )]),
            ),
            (p("/d"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        assert_eq!(
            read(index.as_ref(), "/a/b", "visibility/visibility"),
            Some(vt::Value::Bool(false))
        );
        assert_eq!(
            read(index.as_ref(), "/a/c", "visibility/visibility"),
            Some(vt::Value::Bool(true))
        );
        assert_eq!(
            read(index.as_ref(), "/d", "visibility/visibility"),
            Some(vt::Value::Bool(true))
        );
    }

    #[test]
    fn blocked_visibility_inherits() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![(
                    imageable::VISIBILITY,
                    container([(imageable::VISIBILITY, value(false))]),
                )]),
            ),
            (
                p("/a/b"),
                prim(vec![(
                    imageable::VISIBILITY,
                    container([(imageable::VISIBILITY, block())]),
                )]),
            ),
        ]);
        let index = flatten(&scene);
        assert_eq!(
            read(index.as_ref(), "/a/b", "visibility/visibility"),
            Some(vt::Value::Bool(false))
        );
    }

    #[test]
    fn purpose_inheritance() {
        let purpose = |entries: Vec<(&'static str, DataSource)>| (imageable::PURPOSE, container(entries));
        let render = || value(tf::Token::from("render"));
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![purpose(vec![
                    (imageable::PURPOSE, render()),
                    (imageable::INHERITABLE, value(true)),
                ])]),
            ),
            (p("/a/b"), prim(vec![])),
            (p("/c"), prim(vec![purpose(vec![(imageable::PURPOSE, render())])])),
            (
                p("/c/d"),
                prim(vec![purpose(vec![(
                    imageable::FALLBACK,
                    value(tf::Token::from("proxy")),
                )])]),
            ),
        ]);
        let index = flatten(&scene);
        assert_eq!(read(index.as_ref(), "/a/b", "purpose/purpose"), Some(render_value()));
        assert_eq!(
            read(index.as_ref(), "/c/d", "purpose/purpose"),
            Some(vt::Value::Token(tf::Token::from("proxy")))
        );
    }

    fn render_value() -> vt::Value {
        vt::Value::Token(tf::Token::from("render"))
    }

    #[test]
    fn constant_primvars_inherit() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![(
                    primvars::PRIMVARS,
                    container([
                        primvar("z", primvars::CONSTANT, 1),
                        primvar("y", primvars::VERTEX, 2),
                        primvar("x", primvars::CONSTANT, 3),
                    ]),
                )]),
            ),
            (
                p("/a/b"),
                prim(vec![(
                    primvars::PRIMVARS,
                    container([primvar("x", primvars::VERTEX, 4)]),
                )]),
            ),
        ]);
        let index = flatten(&scene);
        let names = locate(&index.prim(&p("/a/b")).data.unwrap(), &Locator::parse("primvars"))
            .and_then(|d| d.as_container().map(|c| c.names()))
            .unwrap();
        assert_eq!(names, ["x", "z"].map(tf::Token::from));
        assert_eq!(
            read(index.as_ref(), "/a/b", "primvars/x/primvarValue"),
            Some(vt::Value::Int(4))
        );
        assert_eq!(
            read(index.as_ref(), "/a/b", "primvars/z/primvarValue"),
            Some(vt::Value::Int(1))
        );
        assert_eq!(read(index.as_ref(), "/a/b", "primvars/y/primvarValue"), None);
    }

    #[test]
    fn coord_sys_overlay() {
        let binding = |path: &str| value(vt::Value::Path(p(path)));
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![(
                    coord_sys::COORD_SYS_BINDING,
                    container([("one", binding("/x")), ("two", binding("/y"))]),
                )]),
            ),
            (
                p("/a/b"),
                prim(vec![(
                    coord_sys::COORD_SYS_BINDING,
                    container([("one", binding("/z"))]),
                )]),
            ),
        ]);
        let index = flatten(&scene);
        assert_eq!(
            read(index.as_ref(), "/a/b", "coordSysBinding/one"),
            Some(vt::Value::Path(p("/z")))
        );
        assert_eq!(
            read(index.as_ref(), "/a/b", "coordSysBinding/two"),
            Some(vt::Value::Path(p("/y")))
        );
    }

    #[test]
    fn flattened_names_listed() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([(p("/a"), prim(vec![("custom", value(1))]))]);
        let index = flatten(&scene);
        let names = index.prim(&p("/a")).data.unwrap().names();
        assert_eq!(
            names,
            [
                "custom",
                "coordSysBinding",
                "primvars",
                "purpose",
                "visibility",
                "xform"
            ]
            .map(tf::Token::from)
        );
        assert_eq!(read(index.as_ref(), "/a", "custom"), Some(vt::Value::Int(1)));
    }

    #[test]
    fn dirty_reaches_readers() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (p("/a"), prim(vec![xform([1.0, 0.0, 0.0], None)])),
            (p("/a/b"), prim(vec![])),
            (p("/a/c"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        translation(index.as_ref(), "/a/b");
        let recorder = RecordingObserver::on(index.as_ref());
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("xform/matrix")))]);
        assert_eq!(
            dirtied(recorder.take()),
            [
                ("/a".to_owned(), "xform/matrix".to_owned()),
                ("/a/b".to_owned(), "xform".to_owned())
            ]
        );
        assert_eq!(translation(index.as_ref(), "/a/b"), Some(gf::vec3d(1.0, 0.0, 0.0)));
    }

    #[test]
    fn primvar_dirty_per_name() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![(
                    primvars::PRIMVARS,
                    container([primvar("x", primvars::CONSTANT, 1), primvar("y", primvars::CONSTANT, 2)]),
                )]),
            ),
            (p("/a/b"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        read(index.as_ref(), "/a", "primvars/y/primvarValue");
        read(index.as_ref(), "/a/b", "primvars/x/primvarValue");
        let recorder = RecordingObserver::on(index.as_ref());
        // `/a/b` read `x` alone: a change to `y` leaves it.
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("primvars/y/primvarValue")))]);
        assert_eq!(
            dirtied(recorder.take()),
            [("/a".to_owned(), "primvars/y/primvarValue".to_owned())]
        );
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("primvars/x/primvarValue")))]);
        assert_eq!(
            dirtied(recorder.take()),
            [
                ("/a".to_owned(), "primvars/x/primvarValue".to_owned()),
                ("/a/b".to_owned(), "primvars/x/primvarValue".to_owned())
            ]
        );
        // An interpolation may change which primvars inherit: all of them.
        read(index.as_ref(), "/a/b", "primvars/x/primvarValue");
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("primvars/y/interpolation")))]);
        assert_eq!(
            dirtied(recorder.take()),
            [
                ("/a".to_owned(), "primvars/y/interpolation".to_owned()),
                ("/a/b".to_owned(), "primvars".to_owned())
            ]
        );
    }

    #[test]
    fn unread_subtree_skipped() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (p("/a"), prim(vec![xform([1.0, 0.0, 0.0], None)])),
            (p("/a/b"), prim(vec![])),
            (p("/a/b/c"), prim(vec![xform([0.0, 2.0, 0.0], Some(true))])),
        ]);
        let index = flatten(&scene);
        // `/a/b` is in the table but cached nothing. `/a/b/c` cached its
        // xform without reading its parent's, as it resets the stack, so
        // nothing below `/a/b` read through it.
        translation(index.as_ref(), "/a");
        index.prim(&p("/a/b"));
        translation(index.as_ref(), "/a/b/c");
        let recorder = RecordingObserver::on(index.as_ref());
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("xform/matrix")))]);
        assert_eq!(dirtied(recorder.take()), [("/a".to_owned(), "xform/matrix".to_owned())]);
    }

    /// Variant descendants sort after a sibling sharing the name prefix
    /// (`/a{v=x}b` after `/ab`); the prim table finds them by ancestry.
    #[test]
    fn variant_descendants_walked() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (p("/a"), prim(vec![xform([1.0, 0.0, 0.0], None)])),
            (p("/ab"), prim(vec![])),
            (p("/a{v=x}b"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        translation(index.as_ref(), "/ab");
        assert_eq!(translation(index.as_ref(), "/a{v=x}b"), Some(gf::vec3d(1.0, 0.0, 0.0)));
        let recorder = RecordingObserver::on(index.as_ref());
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("xform/matrix")))]);
        let mut paths: Vec<String> = dirtied(recorder.take()).into_iter().map(|(path, _)| path).collect();
        paths.sort();
        assert_eq!(paths, ["/a", "/a{v=x}", "/a{v=x}b"]);
        scene.remove_prims([p("/a")]);
        assert!(!index.prims.borrow().contains_subtree(&p("/a{v=x}b")));
        assert!(index.prims.borrow().contains_key(&p("/ab")));
    }

    #[test]
    fn overridden_constant_listed() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (
                p("/a"),
                prim(vec![(
                    primvars::PRIMVARS,
                    container([primvar("x", primvars::CONSTANT, 1)]),
                )]),
            ),
            (
                p("/a/b"),
                prim(vec![(
                    primvars::PRIMVARS,
                    container([primvar("x", primvars::VERTEX, 2)]),
                )]),
            ),
            (p("/a/b/c"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        // As C++: `/a/b`'s vertex `x` does not inherit, but `/a`'s constant
        // name is still listed below it.
        let names = locate(&index.prim(&p("/a/b/c")).data.unwrap(), &Locator::parse("primvars"))
            .and_then(|d| d.as_container().map(|c| c.names()))
            .unwrap();
        assert_eq!(names, [tf::Token::from("x")]);
        assert_eq!(read(index.as_ref(), "/a/b/c", "primvars/x/primvarValue"), None);
    }

    /// A retained scene whose ancestors of held prims have no data, as a
    /// rerooting index answers them.
    struct Sparse(Rc<RetainedSceneIndex>);

    impl SceneIndex for Sparse {
        fn prim(&self, path: &sdf::Path) -> Prim {
            if path.as_str() == "/a" {
                return Prim::default();
            }
            self.0.prim(path)
        }

        fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
            self.0.children(path)
        }

        fn add_observer(&self, observer: Weak<dyn Observer>) {
            self.0.add_observer(observer);
        }

        fn remove_observer(&self, observer: &Weak<dyn Observer>) {
            self.0.remove_observer(observer);
        }
    }

    #[test]
    fn ancestor_bare_until_notice() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([(p("/a/b"), prim(vec![]))]);
        let index = FlatteningSceneIndex::new(Rc::new(Sparse(scene.clone())), flattened_data_source_providers());
        // As C++: a read prim joins the hierarchy at the next notice, so its
        // ancestor without data is not wrapped before then.
        index.prim(&p("/a/b"));
        assert!(index.prim(&p("/a")).data.is_none());
        scene.dirty_prims([(p("/a/b"), LocatorSet::from(Locator::parse("visibility")))]);
        assert_eq!(
            read(index.as_ref(), "/a", "visibility/visibility"),
            Some(vt::Value::Bool(true))
        );
    }

    #[test]
    fn readded_dirties_readers() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([
            (p("/a"), prim(vec![xform([1.0, 0.0, 0.0], None)])),
            (p("/a/b"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        translation(index.as_ref(), "/a/b");
        let recorder = RecordingObserver::on(index.as_ref());
        scene.add_prims([(p("/a"), prim(vec![xform([5.0, 0.0, 0.0], None)]))]);
        let notices = recorder.take();
        assert!(matches!(&notices[0], Notice::Added(a) if a.path == p("/a")));
        assert_eq!(
            dirtied(notices),
            [(
                "/a/b".to_owned(),
                "coordSysBinding primvars purpose visibility xform".to_owned()
            )]
        );
        assert_eq!(translation(index.as_ref(), "/a/b"), Some(gf::vec3d(5.0, 0.0, 0.0)));
    }

    /// A provider counting its calls, to see what the index caches.
    struct Counting(Cell<usize>);

    impl FlattenedDataSourceProvider for Counting {
        fn flatten(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
            self.0.set(self.0.get() + 1);
            ctx.input()
        }

        fn dirty_for_descendants(&self, _: &mut LocatorSet) {}
    }

    #[test]
    fn provider_result_cached() {
        let counting = Rc::new(Counting(Cell::new(0)));
        let scene = RetainedSceneIndex::new();
        scene.add_prims([(p("/a"), prim(vec![("custom", container([("v", value(1))]))]))]);
        let provider: FlattenedDataSourceProviderHandle = counting.clone();
        let index = FlatteningSceneIndex::new(scene.clone(), [(tf::Token::from("custom"), provider)]);
        read(index.as_ref(), "/a", "custom/v");
        read(index.as_ref(), "/a", "custom/v");
        assert_eq!(counting.0.get(), 1);
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("custom")))]);
        assert_eq!(read(index.as_ref(), "/a", "custom/v"), Some(vt::Value::Int(1)));
        assert_eq!(counting.0.get(), 2);
    }

    #[test]
    fn rename_as_remove_add() {
        let scene = RetainedSceneIndex::new();
        scene.add_prims([(p("/a"), prim(vec![]))]);
        let index = flatten(&scene);
        let recorder = RecordingObserver::on(index.as_ref());
        index.renamed(
            scene.as_ref(),
            &[Renamed {
                old: p("/a"),
                new: p("/a"),
            }],
        );
        assert!(recorder.take().is_empty());
        index.renamed(
            scene.as_ref(),
            &[Renamed {
                old: p("/a"),
                new: p("/b"),
            }],
        );
        let notices = recorder.take();
        assert!(matches!(&notices[0], Notice::Removed(r) if r.path == p("/a")));
        assert!(
            notices
                .iter()
                .any(|n| matches!(n, Notice::Added(a) if a.path == p("/b")))
        );
    }
}
