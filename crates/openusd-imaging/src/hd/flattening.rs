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

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use openusd::{gf, sdf, tf, vt};

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{
    Container, ContainerHandle, DataSource, Invalidatable, Overlay, Sampled, SampledHandle, merged_sample_times,
};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
use crate::hd::schema::{member, member_sampled, member_value};
use crate::hd::tokens::{coord_sys, imageable, primvars, xform};

/// The locator that asks a filter to read a prim's container again,
/// whatever it holds (`HdDataSourceLocatorSentinelTokens->container`).
pub const CONTAINER_SENTINEL: &str = "__containerDataSource";

/// What a [`FlattenedDataSourceProvider`] reads to flatten one data source
/// of one prim (`HdFlattenedDataSourceProvider::Context`).
pub struct FlattenedDataSourceContext<'a> {
    index: &'a FlatteningSceneIndex,
    path: &'a sdf::Path,
    name: &'a tf::Token,
    input: &'a Prim,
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

    /// The prim's type in the input scene index.
    pub fn input_prim_type(&self) -> &tf::Token {
        &self.input.ty
    }

    /// The prim's own data source at the name, from the input scene index.
    pub fn input_data_source(&self) -> Option<ContainerHandle> {
        self.input.data.as_ref()?.get(self.name)?.as_container().cloned()
    }

    /// The parent's flattened data source at the name, `None` for the
    /// absolute root.
    pub fn flattened_data_source_from_parent_prim(&self) -> Option<ContainerHandle> {
        if self.path.is_abs_root() {
            return None;
        }
        let parent = self.index.prim(&self.path.parent()?).data?;
        parent.get(self.name)?.as_container().cloned()
    }
}

/// Flattens one data source (`HdFlattenedDataSourceProvider`).
pub trait FlattenedDataSourceProvider {
    /// The flattened data source, `None` when there is none.
    fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle>;

    /// What descendants inherit of a change at `locators`, which are
    /// relative to the data source and neither empty nor universal: the
    /// provider keeps, drops or widens them, the universal set standing for
    /// the whole data source (`ComputeDirtyLocatorsForDescendants`).
    fn compute_dirty_locators_for_descendants(&self, locators: &mut LocatorSet);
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

/// A scene index whose prims carry their inherited data resolved.
pub struct FlatteningSceneIndex {
    input: SceneIndexHandle,
    me: Weak<FlatteningSceneIndex>,
    names: Vec<tf::Token>,
    providers: Vec<FlattenedDataSourceProviderHandle>,
    /// The prims read through this index (C++ `_prims`). An entry without a
    /// data source is a prim added again since it was read, kept as C++
    /// keeps its table entry.
    prims: RefCell<BTreeMap<sdf::Path, Option<Rc<PrimLevel>>>>,
    /// The prims read since the last notice (C++ `_recentPrims`), moved
    /// into `prims` when the next one arrives: until then they are not in
    /// the hierarchy, so an ancestor without data read before them is not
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
        let (names, providers) = providers.into_iter().unzip();
        let index = Rc::new_cyclic(|me| Self {
            input: input.clone(),
            me: me.clone(),
            names,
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
    pub fn flattened_data_source_names(&self) -> &[tf::Token] {
        &self.names
    }

    /// `_ConsolidateRecentPrims`: the prims read since the last notice join
    /// the prim table.
    fn consolidate_recent_prims(&self) {
        let recent = std::mem::take(&mut *self.recent.borrow_mut());
        let mut prims = self.prims.borrow_mut();
        for (path, level) in recent {
            prims.insert(path, Some(level));
        }
    }

    /// Whether `path`, or a prim below it, has an entry in the prim table.
    fn in_table(&self, path: &sdf::Path) -> bool {
        let prims = self.prims.borrow();
        prims
            .range(path.clone()..)
            .take_while(|(p, _)| p.as_str().starts_with(path.as_str()))
            .any(|(p, _)| p.has_prefix(path))
    }

    /// `_DirtyHierarchy`: each cached prim at or under `path` drops what
    /// `relative` invalidates, and each one besides `path` that dropped
    /// something is dirtied at `locators`; the subtree of a prim that
    /// dropped nothing is skipped, as nothing below it read through it.
    fn dirty_hierarchy(
        &self,
        path: &sdf::Path,
        relative: &[LocatorSet],
        locators: &LocatorSet,
        out: &mut Vec<Dirtied>,
    ) {
        let prims = self.prims.borrow();
        let mut skipped: Vec<&sdf::Path> = Vec::new();
        for (prim, level) in prims.range(path.clone()..) {
            if !prim.as_str().starts_with(path.as_str()) {
                break;
            }
            if !prim.has_prefix(path) || skipped.iter().any(|s| prim.has_prefix(s)) {
                continue;
            }
            let Some(level) = level else {
                continue;
            };
            if level.prim_dirtied(relative) {
                if prim != path {
                    out.push(Dirtied {
                        path: prim.clone(),
                        locators: locators.clone(),
                    });
                }
            } else {
                skipped.push(prim);
            }
        }
    }

    /// `_PrimDirtied`: the relative locators each flattened name loses, and
    /// what descendants are dirtied at.
    fn prim_dirtied(&self, entry: &Dirtied, out: &mut Vec<Dirtied>) {
        let mut relative = vec![LocatorSet::new(); self.names.len()];
        let mut dirty = LocatorSet::new();
        for (i, name) in self.names.iter().enumerate() {
            let locator = Locator::new([name.clone()]);
            if !entry.locators.intersects(&locator) {
                continue;
            }
            if entry.locators.contains(&locator) {
                relative[i] = LocatorSet::universal();
                dirty.insert(locator);
                continue;
            }
            for dirtied in entry.locators.iter().filter(|l| l.has_prefix(&locator)) {
                relative[i].insert(Locator::new(dirtied.elements()[1..].iter().cloned()));
            }
            self.providers[i].compute_dirty_locators_for_descendants(&mut relative[i]);
            if relative[i].is_universal() {
                dirty.insert(locator);
                continue;
            }
            for l in relative[i].iter() {
                let mut absolute = locator.clone();
                for element in l.elements() {
                    absolute = absolute.append(element.clone());
                }
                dirty.insert(absolute);
            }
        }
        if !dirty.is_empty() {
            self.dirty_hierarchy(&entry.path, &relative, &dirty, out);
        }
        if entry.locators.contains(&Locator::new([CONTAINER_SENTINEL]))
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
        if input.data.is_none() && !self.in_table(path) {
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
        let locators: LocatorSet = self.names.iter().map(|n| Locator::new([n.clone()])).collect();
        let mut dirtied = Vec::new();
        for entry in entries {
            self.dirty_hierarchy(&entry.path, &relative, &locators, &mut dirtied);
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
                prims.retain(|p, _| !p.has_prefix(&entry.path));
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

/// A container cached once computed, which may be that there is none (C++
/// `_ContainerDataSourceCache`).
#[derive(Clone, Default)]
enum Cached {
    #[default]
    Empty,
    Held(Option<ContainerHandle>),
}

impl Cached {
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
    fn prim_source(&self) -> Option<ContainerHandle> {
        if let Some(source) = self.prim_source.borrow().get() {
            return source.clone();
        }
        let source = self.index.upgrade()?.input.prim(&self.path).data;
        *self.prim_source.borrow_mut() = Cached::Held(source.clone());
        source
    }

    /// Drops or invalidates what `relative` names of each flattened data
    /// source computed: whether anything was.
    fn prim_dirtied(&self, relative: &[LocatorSet]) -> bool {
        let mut computed = self.computed.borrow_mut();
        let mut any = false;
        for (slot, relative) in computed.iter_mut().zip(relative) {
            if relative.is_empty() {
                continue;
            }
            let Some(source) = slot.get() else {
                continue;
            };
            if !relative.is_universal()
                && let Some(invalidatable) = source.as_ref().and_then(|s| s.as_invalidatable())
            {
                any |= invalidatable.invalidate(relative);
                continue;
            }
            *slot = Cached::Empty;
            any = true;
        }
        any
    }

    fn prim_container_dirtied(&self) {
        *self.prim_source.borrow_mut() = Cached::Empty;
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
            input: &input,
        };
        let source = index.providers[slot].flattened_data_source(&ctx);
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
    fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        let containers: Vec<ContainerHandle> = ctx
            .input_data_source()
            .into_iter()
            .chain(ctx.flattened_data_source_from_parent_prim())
            .collect();
        match containers.len() {
            0 => None,
            1 => containers.into_iter().next(),
            _ => Some(Overlay::handle(containers)),
        }
    }

    fn compute_dirty_locators_for_descendants(&self, _: &mut LocatorSet) {}
}

/// `xform`: the world transform (`HdFlattenedXformDataSourceProvider`).
pub struct FlattenedXformDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedXformDataSourceProvider {
    fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        let identity = || xform_container(value(gf::Mat4d::IDENTITY));
        let input = ctx.input_data_source();
        let reset = input
            .as_ref()
            .and_then(|i| member_value(i, xform::RESET_XFORM_STACK))
            .and_then(vt::Value::try_as_bool);
        let local = input.as_ref().and_then(|i| member_sampled(i, xform::MATRIX));
        if reset == Some(true) {
            return match local {
                Some(_) => input,
                None => Some(identity()),
            };
        }
        let parent = ctx.flattened_data_source_from_parent_prim();
        let parent_matrix = parent.as_ref().and_then(|p| member_sampled(p, xform::MATRIX));
        Some(match (local, parent_matrix) {
            (None, None) => identity(),
            (None, Some(_)) => parent?,
            (Some(local), None) => xform_container(DataSource::Sampled(local)),
            (Some(local), Some(parent)) => {
                xform_container(DataSource::Sampled(Rc::new(MatrixCombiner { parent, local })))
            }
        })
    }

    fn compute_dirty_locators_for_descendants(&self, locators: &mut LocatorSet) {
        *locators = LocatorSet::universal();
    }
}

/// An `xform` container holding `matrix`, its stack reset.
fn xform_container(matrix: DataSource) -> ContainerHandle {
    match container([(xform::MATRIX, matrix), (xform::RESET_XFORM_STACK, value(true))]) {
        DataSource::Container(c) => c,
        _ => unreachable!("a retained container"),
    }
}

/// The local matrix times the parent's world matrix (C++
/// `_MatrixCombinerDataSource`).
struct MatrixCombiner {
    parent: SampledHandle,
    local: SampledHandle,
}

impl Sampled for MatrixCombiner {
    fn value(&self, offset: f32) -> Option<vt::Value> {
        let matrix = |s: &SampledHandle| s.value(offset)?.try_as_matrix_4d();
        let local = matrix(&self.local).unwrap_or(gf::Mat4d::IDENTITY);
        let parent = matrix(&self.parent).unwrap_or(gf::Mat4d::IDENTITY);
        Some(vt::Value::Matrix4d(local * parent))
    }

    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        merged_sample_times([&self.parent, &self.local], start, end)
    }
}

/// `visibility`: the prim's own, else its parent's, else visible
/// (`HdFlattenedVisibilityDataSourceProvider`).
pub struct FlattenedVisibilityDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedVisibilityDataSourceProvider {
    fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        let has_visibility =
            |c: &Option<ContainerHandle>| c.as_ref().is_some_and(|c| member(c, imageable::VISIBILITY).is_some());
        let input = ctx.input_data_source();
        if has_visibility(&input) {
            return input;
        }
        let parent = ctx.flattened_data_source_from_parent_prim();
        if has_visibility(&parent) {
            return parent;
        }
        match container([(imageable::VISIBILITY, value(true))]) {
            DataSource::Container(c) => Some(c),
            _ => None,
        }
    }

    fn compute_dirty_locators_for_descendants(&self, locators: &mut LocatorSet) {
        *locators = LocatorSet::universal();
    }
}

/// `purpose`: the prim's own, else its parent's when inheritable, else its
/// fallback alone (`HdFlattenedPurposeDataSourceProvider`).
pub struct FlattenedPurposeDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedPurposeDataSourceProvider {
    fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        let input = ctx.input_data_source();
        if input.as_ref().is_some_and(|i| member(i, imageable::PURPOSE).is_some()) {
            return input;
        }
        if let Some(parent) = ctx.flattened_data_source_from_parent_prim()
            && member_value(&parent, imageable::INHERITABLE).and_then(vt::Value::try_as_bool) == Some(true)
        {
            return Some(parent);
        }
        if let Some(fallback) = input.as_ref().and_then(|i| member(i, imageable::FALLBACK)) {
            return match container([(imageable::PURPOSE, fallback)]) {
                DataSource::Container(c) => Some(c),
                _ => None,
            };
        }
        input
    }

    fn compute_dirty_locators_for_descendants(&self, locators: &mut LocatorSet) {
        *locators = LocatorSet::universal();
    }
}

/// `primvars`: the prim's own, plus its ancestors' constant primvars
/// (`HdFlattenedPrimvarsDataSourceProvider`).
pub struct FlattenedPrimvarsDataSourceProvider;

impl FlattenedDataSourceProvider for FlattenedPrimvarsDataSourceProvider {
    fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
        // Always a data source of its own, even with no primvar of the
        // prim's: only constant primvars inherit, which it filters.
        Some(Rc::new(FlattenedPrimvars {
            local: ctx.input_data_source(),
            parent: ctx.flattened_data_source_from_parent_prim(),
            cache: RefCell::default(),
        }))
    }

    fn compute_dirty_locators_for_descendants(&self, locators: &mut LocatorSet) {
        // A changed interpolation changes which primvars are inherited.
        if locators.iter().any(intersects_interpolation) {
            *locators = LocatorSet::universal();
        }
    }
}

/// Whether a locator relative to `primvars` may change an interpolation.
fn intersects_interpolation(locator: &Locator) -> bool {
    locator.elements().len() < 2 || locator.elements()[1] == primvars::INTERPOLATION
}

/// Whether `primvar` has constant interpolation.
fn is_constant(primvar: &ContainerHandle) -> bool {
    member_value(primvar, primvars::INTERPOLATION).and_then(vt::Value::try_as_token)
        == Some(tf::Token::from(primvars::CONSTANT))
}

/// A prim's primvars and its ancestors' constant ones, each cached when first
/// read (C++ `_PrimvarsDataSource`).
struct FlattenedPrimvars {
    local: Option<ContainerHandle>,
    parent: Option<ContainerHandle>,
    /// Each primvar read: `None` for one that is absent.
    cache: RefCell<BTreeMap<tf::Token, Option<ContainerHandle>>>,
}

impl FlattenedPrimvars {
    fn get_uncached(&self, name: &tf::Token) -> Option<ContainerHandle> {
        if let Some(own) = self.local.as_ref().and_then(|l| l.get(name)?.as_container().cloned()) {
            return Some(own);
        }
        let inherited = self.parent.as_ref()?.get(name)?.as_container().cloned()?;
        is_constant(&inherited).then_some(inherited)
    }
}

impl Container for FlattenedPrimvars {
    /// The prim's primvars, then its parent's constant ones it lacks, in
    /// name order.
    fn names(&self) -> Vec<tf::Token> {
        let mut names = self.local.as_ref().map(|l| l.names()).unwrap_or_default();
        let Some(parent) = &self.parent else {
            return names;
        };
        let mut constant: Vec<tf::Token> = parent
            .names()
            .into_iter()
            .filter(|n| {
                !names.contains(n)
                    && parent
                        .get(n)
                        .and_then(|d| d.as_container().cloned())
                        .is_some_and(|c| is_constant(&c))
            })
            .collect();
        constant.sort();
        names.extend(constant);
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if let Some(cached) = self.cache.borrow().get(name) {
            return cached.clone().map(DataSource::Container);
        }
        let primvar = self.get_uncached(name);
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
                return true;
            }
            any |= cache.remove(&locator.elements()[0]).is_some();
        }
        any
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hd::data_source::locate;
    use crate::hd::data_source::retained::{RetainedContainer, container, value};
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
            (p("/a"), prim(vec![])),
            (p("/a/b"), prim(vec![])),
            (p("/a/b/c"), prim(vec![])),
        ]);
        let index = flatten(&scene);
        // `/a/b` is in the table but read nothing; `/a/b/c` read its xform
        // through it, which it computed through `/a/b` without caching
        // `/a/b`'s own.
        index.prim(&p("/a/b"));
        translation(index.as_ref(), "/a");
        let recorder = RecordingObserver::on(index.as_ref());
        scene.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("visibility")))]);
        assert_eq!(dirtied(recorder.take()), [("/a".to_owned(), "visibility".to_owned())]);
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
    struct Counting(std::cell::Cell<usize>);

    impl FlattenedDataSourceProvider for Counting {
        fn flattened_data_source(&self, ctx: &FlattenedDataSourceContext<'_>) -> Option<ContainerHandle> {
            self.0.set(self.0.get() + 1);
            ctx.input_data_source()
        }

        fn compute_dirty_locators_for_descendants(&self, _: &mut LocatorSet) {}
    }

    #[test]
    fn provider_result_cached() {
        let counting = Rc::new(Counting(std::cell::Cell::new(0)));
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
