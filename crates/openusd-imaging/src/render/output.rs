//! The output scene index: what a renderer reports, observed like any input
//! index.
//!
//! - The absolute root holds `renderer`: `state` (the run state's kind),
//!   `samples`, `progress` (absent while unknown), `failure` (in the
//!   `failed` state), `stats` (an open container each renderer fills) and
//!   `capabilities` ([`Capabilities::to_container`]).
//! - Each rendered product has a prim of type `renderProductOutput` at the
//!   product's path, with `renderProductOutput/product` and, once the
//!   renderer wrote it, `renderProductOutput/written`.
//! - Each rendered var has a prim of type `renderBuffer` at the var's path,
//!   with `renderBuffer/format`, `dimensions`, `multiSampled`, `generation`
//!   and `converged`, named after `HdRenderBufferSchema`.
//!
//! It holds no pixels: a var's `renderBuffer/generation` is dirtied once per
//! [`poll`](OutputSceneIndex::poll) that finds a new snapshot, and the host
//! reads the frame through the control handle. Notices are sent only from
//! `poll` and [`set_targets`](OutputSceneIndex::set_targets), on the thread
//! that owns the index. A prim's data and its schema container read the
//! reported state when asked, so either one held across a notice answers
//! with what changed. The `renderer/stats` container is the stats as they
//! stood when it was got.
//!
//! Products and vars are keyed by their stage paths. A var two products
//! share is one prim, rendered once.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::rc::{Rc, Weak};

use crate::hd::data_source::retained::RetainedContainer;
use crate::hd::data_source::{Container, ContainerHandle, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{Observer, Prim, RetainedSceneIndex, SceneIndex};
use openusd::{gf, sdf, tf, vt};

use crate::render::capabilities::{Capabilities, value};
use crate::render::control::Shared;
use crate::render::targets::RenderTargets;
use crate::render::tokens::{render_buffer as b, render_product_output as o, renderer as r, stats};
use crate::render::types::{PixelFormat, RunState};

/// What a renderer reports, as a scene index.
pub struct OutputSceneIndex {
    retained: Rc<RetainedSceneIndex>,
    state: Rc<RefCell<OutputState>>,
}

struct OutputState {
    run: RunState,
    stats: BTreeMap<tf::Token, vt::Value>,
    capabilities: ContainerHandle,
    products: BTreeMap<sdf::Path, ProductOut>,
    vars: BTreeMap<sdf::Path, VarOut>,
}

struct ProductOut {
    written: Option<String>,
}

#[derive(Clone, PartialEq)]
struct VarOut {
    format: PixelFormat,
    dimensions: (u32, u32),
    multi_sampled: bool,
    generation: u64,
    converged: bool,
}

/// Which prim a live container answers for.
#[derive(Clone)]
enum Kind {
    Root,
    Product(sdf::Path),
    Var(sdf::Path),
}

impl Kind {
    /// The one container the prim's data holds, and the prim's type but for
    /// the root.
    fn container(&self) -> &'static str {
        match self {
            Kind::Root => r::RENDERER,
            Kind::Product(_) => o::RENDER_PRODUCT_OUTPUT,
            Kind::Var(_) => b::RENDER_BUFFER,
        }
    }
}

/// A prim's data, or with `nested` its one container, read from the output
/// state when asked, so a poll changes it in place.
struct Live {
    state: Rc<RefCell<OutputState>>,
    kind: Kind,
    nested: bool,
}

impl Live {
    /// The fields of the prim's container as the state holds them now,
    /// `None` for a product or var no longer rendered.
    fn fields(&self) -> Option<RetainedContainer> {
        let state = self.state.borrow();
        Some(match &self.kind {
            Kind::Root => {
                let run = &state.run;
                let mut renderer = RetainedContainer::new([
                    (r::STATE, value(run.token())),
                    (
                        r::SAMPLES,
                        value(i32::try_from(run.samples().unwrap_or_default()).unwrap_or(i32::MAX)),
                    ),
                    (
                        r::STATS,
                        RetainedContainer::new(state.stats.iter().map(|(k, v)| (k.clone(), value(v.clone()))))
                            .into_data_source(),
                    ),
                    (r::CAPABILITIES, DataSource::Container(state.capabilities.clone())),
                ]);
                if let Some(progress) = run.progress() {
                    renderer.set(r::PROGRESS, value(progress));
                }
                if let RunState::Failed { reason } = run {
                    renderer.set(r::FAILURE, value(reason.to_string()));
                }
                renderer
            }
            Kind::Product(path) => {
                let out = state.products.get(path)?;
                let mut product = RetainedContainer::new([(o::PRODUCT, value(vt::Value::Path(path.clone())))]);
                if let Some(written) = &out.written {
                    product.set(o::WRITTEN, value(vt::Value::AssetPath(written.as_str().into())));
                }
                product
            }
            Kind::Var(path) => {
                let var = state.vars.get(path)?;
                RetainedContainer::new([
                    (b::FORMAT, value(var.format.token())),
                    (
                        b::DIMENSIONS,
                        value(gf::Vec3i {
                            x: var.dimensions.0 as i32,
                            y: var.dimensions.1 as i32,
                            z: 1,
                        }),
                    ),
                    (b::MULTI_SAMPLED, value(var.multi_sampled)),
                    (b::GENERATION, value(var.generation as i64)),
                    (b::CONVERGED, value(var.converged)),
                ])
            }
        })
    }

    /// Whether the prim is still reported.
    fn exists(&self) -> bool {
        match &self.kind {
            Kind::Var(path) => self.state.borrow().vars.contains_key(path),
            Kind::Product(path) => self.state.borrow().products.contains_key(path),
            Kind::Root => true,
        }
    }
}

impl Container for Live {
    fn names(&self) -> Vec<tf::Token> {
        if self.nested {
            return self.fields().map(|f| f.names()).unwrap_or_default();
        }
        if self.exists() {
            vec![tf::Token::new(self.kind.container())]
        } else {
            Vec::new()
        }
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if self.nested {
            return self.fields()?.get(name);
        }
        (name.as_str() == self.kind.container() && self.exists()).then(|| {
            DataSource::Container(Rc::new(Live {
                state: self.state.clone(),
                kind: self.kind.clone(),
                nested: true,
            }))
        })
    }
}

impl OutputSceneIndex {
    /// An output index for a renderer with `capabilities`, idle, with no
    /// product.
    pub fn new(capabilities: &Capabilities) -> Rc<Self> {
        // The memory stats exist from the start, zero until reported, as
        // the control handle's do.
        let stats = [stats::HOST_BYTES, stats::DEVICE_BYTES]
            .into_iter()
            .map(|key| (tf::Token::new(key), vt::Value::Int64(0)))
            .collect();
        let state = Rc::new(RefCell::new(OutputState {
            run: RunState::Idle,
            stats,
            capabilities: capabilities.to_container().into_handle(),
            products: BTreeMap::new(),
            vars: BTreeMap::new(),
        }));
        let retained = RetainedSceneIndex::new();
        retained.add_prims([(sdf::Path::abs_root(), Self::prim(&state, Kind::Root))]);
        Rc::new(Self { retained, state })
    }

    /// The prim of `kind`, typed by its container, the root untyped.
    fn prim(state: &Rc<RefCell<OutputState>>, kind: Kind) -> Prim {
        let ty = match kind {
            Kind::Root => "",
            _ => kind.container(),
        };
        Prim::new(
            tf::Token::new(ty),
            Rc::new(Live {
                state: state.clone(),
                kind,
                nested: false,
            }),
        )
    }

    /// Makes the products and vars of `targets` the rendered ones: adds the
    /// new prims, removes those no longer rendered, and dirties a kept var's
    /// format and dimensions when they changed and a kept product's
    /// `written` when it held a file. A kept var keeps its generation; every
    /// var becomes unconverged. `multi_sampled` answers for each var.
    pub fn set_targets(&self, targets: &RenderTargets, multi_sampled: impl Fn(&tf::Token) -> bool) {
        let products: Vec<sdf::Path> = targets.products.iter().map(|p| p.path.clone()).collect();
        let mut vars = BTreeMap::new();
        for product in &targets.products {
            for var in &product.vars {
                vars.entry(var.path.clone()).or_insert_with(|| VarOut {
                    format: var.format,
                    dimensions: (product.data_window.width, product.data_window.height),
                    multi_sampled: multi_sampled(&var.name),
                    generation: 0,
                    converged: false,
                });
            }
        }

        let mut added = Vec::new();
        let mut removed = Vec::new();
        let mut dirtied = Vec::new();
        {
            let mut state = self.state.borrow_mut();
            let gone: Vec<sdf::Path> = state
                .products
                .keys()
                .filter(|p| !products.contains(p))
                .cloned()
                .collect();
            for path in gone {
                state.products.remove(&path);
                removed.push(path);
            }
            for path in products {
                if let Some(product) = state.products.get_mut(&path) {
                    if product.written.take().is_some() {
                        dirtied.push((path, LocatorSet::from(locator(o::RENDER_PRODUCT_OUTPUT, o::WRITTEN))));
                    }
                } else {
                    state.products.insert(path.clone(), ProductOut { written: None });
                    added.push((path.clone(), Self::prim(&self.state, Kind::Product(path))));
                }
            }

            let gone: Vec<sdf::Path> = state.vars.keys().filter(|v| !vars.contains_key(*v)).cloned().collect();
            for path in gone {
                state.vars.remove(&path);
                removed.push(path);
            }
            for (path, mut new) in vars {
                match state.vars.get(&path) {
                    Some(old) => {
                        new.generation = old.generation;
                        let mut locators = LocatorSet::new();
                        if old.format != new.format {
                            locators.insert(locator(b::RENDER_BUFFER, b::FORMAT));
                        }
                        if old.dimensions != new.dimensions {
                            locators.insert(locator(b::RENDER_BUFFER, b::DIMENSIONS));
                        }
                        if old.multi_sampled != new.multi_sampled {
                            locators.insert(locator(b::RENDER_BUFFER, b::MULTI_SAMPLED));
                        }
                        if old.converged {
                            locators.insert(locator(b::RENDER_BUFFER, b::CONVERGED));
                        }
                        if !locators.is_empty() {
                            dirtied.push((path.clone(), locators));
                        }
                    }
                    None => {
                        added.push((path.clone(), Self::prim(&self.state, Kind::Var(path.clone()))));
                    }
                }
                state.vars.insert(path, new);
            }

            // A removed prim takes its subtree with it: what is still
            // reported under one is added back.
            // TODO: remove the implicit ancestors no output is under any
            // more, so switching targets leaves no empty namespace.
            let gone: BTreeSet<&sdf::Path> = removed.iter().collect();
            let under_removed =
                |path: &sdf::Path| !gone.is_empty() && path.strict_ancestors().any(|a| gone.contains(&a));
            let mut adding: BTreeSet<sdf::Path> = added.iter().map(|(p, _)| p.clone()).collect();
            let products = state
                .products
                .keys()
                .map(|p| (p, Kind::Product as fn(sdf::Path) -> Kind));
            let vars = state.vars.keys().map(|v| (v, Kind::Var as fn(sdf::Path) -> Kind));
            for (path, kind) in products.chain(vars) {
                if under_removed(path) && adding.insert(path.clone()) {
                    added.push((path.clone(), Self::prim(&self.state, kind(path.clone()))));
                }
            }
            // An added prim answers whatever was dirtied at its path.
            dirtied.retain(|(path, _)| !adding.contains(path));
        }
        if !removed.is_empty() {
            self.retained.remove_prims(removed);
        }
        if !added.is_empty() {
            self.retained.add_prims(added);
        }
        if !dirtied.is_empty() {
            self.retained.dirty_prims(dirtied);
        }
    }

    /// Takes what changed in `shared` and sends it as one `dirtied` batch:
    /// each var with a new snapshot at `renderBuffer/generation` (once,
    /// however many snapshots), the root's `renderer/state` when the state's
    /// kind changed or a render began (with `samples`, `progress` and
    /// `failure` when they changed), a product written at
    /// `renderProductOutput/written`, and the stats. Converging marks every
    /// var converged; a new render clears it.
    pub fn poll(&self, shared: &Shared) {
        let changes = shared.take_changes();
        let mut dirtied: Vec<(sdf::Path, LocatorSet)> = Vec::new();
        {
            let mut state = self.state.borrow_mut();
            let mut root = LocatorSet::new();
            if let Some(new) = changes.state {
                let old = mem::replace(&mut state.run, new.clone());
                if !old.same_kind(&new) {
                    root.insert(locator(r::RENDERER, r::STATE));
                }
                if old.samples() != new.samples() {
                    root.insert(locator(r::RENDERER, r::SAMPLES));
                }
                if old.progress() != new.progress() {
                    root.insert(locator(r::RENDERER, r::PROGRESS));
                }
                if matches!(old, RunState::Failed { .. }) != matches!(new, RunState::Failed { .. })
                    || (matches!(new, RunState::Failed { .. }) && old != new)
                {
                    root.insert(locator(r::RENDERER, r::FAILURE));
                }
                let converged = matches!(new, RunState::Converged { .. });
                for (path, var) in state.vars.iter_mut() {
                    if var.converged != converged {
                        var.converged = converged;
                        dirtied.push((path.clone(), LocatorSet::from(locator(b::RENDER_BUFFER, b::CONVERGED))));
                    }
                }
            }
            if changes.begun {
                // A render that began and reached the state last reported
                // between two polls is still a new render.
                root.insert(locator(r::RENDERER, r::STATE));
                root.insert(locator(r::RENDERER, r::SAMPLES));
                root.insert(locator(r::RENDERER, r::PROGRESS));
            }
            if let Some(stats) = changes.stats {
                state.stats = stats;
                root.insert(locator(r::RENDERER, r::STATS));
            }
            if !root.is_empty() {
                dirtied.push((sdf::Path::abs_root(), root));
            }
            for (path, frame) in changes.frames {
                let Some(var) = state.vars.get_mut(&path) else {
                    continue;
                };
                let mut locators = LocatorSet::from(locator(b::RENDER_BUFFER, b::GENERATION));
                var.generation = frame.generation;
                // A kept var's frame from an earlier render does not say the
                // current render's size or format.
                let current = frame.render == changes.render;
                let dimensions = (frame.data_window.width, frame.data_window.height);
                if current && var.dimensions != dimensions {
                    var.dimensions = dimensions;
                    locators.insert(locator(b::RENDER_BUFFER, b::DIMENSIONS));
                }
                if current && var.format != frame.format {
                    var.format = frame.format;
                    locators.insert(locator(b::RENDER_BUFFER, b::FORMAT));
                }
                match dirtied.iter_mut().find(|(p, _)| *p == path) {
                    Some((_, set)) => set.insert_set(&locators),
                    None => dirtied.push((path, locators)),
                }
            }
            for (path, file) in changes.written {
                let Some(product) = state.products.get_mut(&path) else {
                    continue;
                };
                product.written = Some(file);
                // A product written twice since the last poll is dirtied once.
                if !dirtied.iter().any(|(p, _)| *p == path) {
                    dirtied.push((path, LocatorSet::from(locator(o::RENDER_PRODUCT_OUTPUT, o::WRITTEN))));
                }
            }
        }
        if !dirtied.is_empty() {
            self.retained.dirty_prims(dirtied);
        }
    }

    /// The run state the index last reported.
    pub fn reported_state(&self) -> RunState {
        self.state.borrow().run.clone()
    }
}

impl SceneIndex for OutputSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        self.retained.prim(path)
    }

    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        self.retained.children(path)
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.retained.add_observer(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.retained.remove_observer(observer);
    }
}

/// The locator of `field` in the prim container `container`.
fn locator(container: &str, field: &str) -> Locator {
    Locator::new([container, field])
}
