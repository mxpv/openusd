//! A renderer meeting every render control requirement, whose pixels tests
//! can predict (feature `testing`).
//!
//! [`TestRenderer`] imports nothing. At each render it hashes the terminal
//! index on the owning thread (every prim's path, type and values at the
//! index's time) into a scene digest, then samples on a thread of its own:
//! each sample fills every var with bytes derived from the digest, the
//! var's AOV name and the sample count, after a configurable delay so tests
//! can stop, pause and wait mid-render. The same scene, var and sample count
//! give the same pixels; an edit to anything the index holds changes them.
//!
//! After each update it names the update's class (`updateClass`):
//! `unchanged` when it flushed no notice, else the strongest cost of what it
//! flushed (`continue`, `restart`, `recreate`).
//!
//! It declares a `primId` AOV: an identifier var's frames show the
//! background's identifier ([`BACKGROUND`]) in the left band of the image,
//! then one band per mesh in path order, each named by the frame's
//! [`IdTable`]. It reports its held bytes as stats after
//! each update.
//!
//! It writes products in a small raw format (`RAWIMG01`, the display window,
//! then each var's name, format and pixels) at each product's name, so tests
//! can check a file without an image library.
//!
//! An edit is classified from its dirty locators: a namespaced render
//! setting costs `Continue` (or `Restart` without
//! [`TestConfig::continue_on_edit`]), one of the
//! [`TestConfig::create_only_settings`] costs `Recreate`, anything else
//! `Restart`.
//!
//! # The host loop
//!
//! ```
//! use std::cell::RefCell;
//! use std::rc::{Rc, Weak};
//! use std::time::Duration;
//!
//! use openusd::{sdf, tf, usd};
//! use openusd_imaging::hd::locator::Locator;
//! use openusd_imaging::hd::renderer::{Renderer, create_renderer};
//! use openusd_imaging::hd::scene_index::{
//!     Added, Dirtied, Observer, Removed, Renamed, SceneIndex, SceneIndexHandle,
//! };
//! use openusd_imaging::hd::scene_index_plugin::{InsertionOrder, RendererFilter};
//! use openusd_imaging::hd::schema::RendererCreateArgsSchema;
//! use openusd_imaging::render::testing::{TestConfig, TestPlugin};
//! use openusd_imaging::hdsi::SceneGlobalsSceneIndex;
//! use openusd_imaging::render::{Convergence, ControlledRenderer, RenderRequest, RunState};
//! use openusd_imaging::usd_imaging::{StageSceneIndex, chain};
//!
//! /// The dirtied entries an index sends.
//! #[derive(Default)]
//! struct Dirties(RefCell<Vec<Dirtied>>);
//!
//! impl Observer for Dirties {
//!     fn added(&self, _: &dyn SceneIndex, _: &[Added]) {}
//!     fn removed(&self, _: &dyn SceneIndex, _: &[Removed]) {}
//!     fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
//!         self.0.borrow_mut().extend(entries.iter().cloned());
//!     }
//!     fn renamed(&self, _: &dyn SceneIndex, _: &[Renamed]) {}
//! }
//!
//! // A stage, its index, and the host's scene globals naming a camera.
//! let stage = usd::Stage::builder()
//!     .schema_registry(openusd_schemas::schema_registry())
//!     .in_memory("scene.usda")
//!     .unwrap();
//! stage.define_typed_prim("/cam", "Camera").unwrap();
//! let stage_index = StageSceneIndex::new();
//! stage_index.set_stage(stage.clone());
//! let host = [RendererFilter::new(0, InsertionOrder::AtStart, |input| {
//!     let globals = SceneGlobalsSceneIndex::new(input);
//!     globals.set_primary_camera(sdf::path("/cam").unwrap());
//!     globals as SceneIndexHandle
//! })];
//!
//! let plugin = TestPlugin::new(TestConfig::default());
//! let created = create_renderer(&host, &plugin, &RendererCreateArgsSchema::empty()).unwrap();
//! created
//!     .merging
//!     .add_input_scene(chain::standard(stage_index.clone()), sdf::Path::abs_root());
//! let renderer = created.renderer;
//!
//! // An interactive host observes the output index and reads a frame when
//! // its var's generation is dirtied.
//! let output = renderer.output();
//! let recorder = Rc::new(Dirties::default());
//! let weak: Weak<dyn Observer> = Rc::downgrade(&(recorder.clone() as Rc<dyn Observer>));
//! output.add_observer(weak);
//! renderer.update();
//! renderer
//!     .render(&RenderRequest {
//!         until: Convergence::Samples(4),
//!         ..RenderRequest::default()
//!     })
//!     .unwrap();
//!
//! // A batch host waits for convergence on any thread...
//! let control = renderer.control();
//! let mut state = control.state();
//! while state.is_active() {
//!     state = control.wait(&state, Duration::from_secs(10));
//! }
//! assert_eq!(state, RunState::Converged { samples: 4 });
//!
//! // ...and the owning thread sends the output notices at its next tick.
//! renderer.update();
//! let var = sdf::path("/__render__/product/color").unwrap();
//! let generation = Locator::parse("renderBuffer/generation");
//! assert!(recorder.0.borrow().iter().any(|d| d.path == var && d.locators.contains(&generation)));
//! let frame = control.frame(&var).unwrap();
//! assert_eq!(frame.samples, 4);
//!
//! // The frame says what it shows: the view its render read.
//! let view = frame.view.as_ref().unwrap();
//! assert_eq!(view.camera, sdf::path("/cam").unwrap());
//! assert_eq!(view.resolution, (8, 4));
//!
//! // And how much memory the renderer holds, from any thread.
//! let stats = control.stats();
//! assert!(stats.contains_key(&tf::Token::new("hostBytes")));
//! ```

use std::any::Any;
use std::cell::RefCell;
use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::{Hash, Hasher};
use std::mem;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::hd::data_source::{ContainerHandle, DataSource, locate};
use crate::hd::dependency_forwarding::DependencyForwardingSceneIndex;
use crate::hd::locator::Locator;
use crate::hd::renderer::{Renderer, RendererPlugin, Unsupported};
use crate::hd::scene_index::{SceneIndex, SceneIndexHandle};
use crate::hd::scene_index_plugin::{InsertionOrder, RendererFilter};
use crate::hd::schema::RendererCreateArgsSchema;
use crate::hd::tokens::render as r;
use openusd::{sdf, tf, vt};

use crate::render::capabilities::{AovDescriptor, Capabilities, CommandDescriptor, SettingDescriptor, SettingType};
use crate::render::control::{Control, ControlHandle, Shared};
use crate::render::device::{DeviceImage, ReadbackError};
use crate::render::output::OutputSceneIndex;
use crate::render::renderer::{ControlledRenderer, InvalidationTracker, TrackedNotice};
use crate::render::targets::{RenderTargets, RenderView};
use crate::render::tokens::{aov, stats};
use crate::render::types::{
    Convergence, Frame, IdTable, Invalidation, PixelFormat, PixelRect, ProductWriter, RenderError, RenderRequest,
    RunState,
};

/// How a [`TestRenderer`] behaves.
#[derive(Debug, Clone)]
pub struct TestConfig {
    /// The time each sample takes.
    pub sample_delay: Duration,
    /// The samples after which [`Convergence::Converged`] is met.
    pub converge_at: u32,
    /// The image size without render settings.
    pub default_resolution: (u32, u32),
    pub pause: bool,
    pub stop: bool,
    pub continue_on_edit: bool,
    pub writes_products: bool,
    /// Settings whose change needs the renderer recreated.
    pub create_only_settings: Vec<tf::Token>,
    /// Fails the render when this sample is reached.
    pub fail_at_sample: Option<u32>,
    /// Publishes every frame as a device image of the test backend
    /// ([`HostImage`]) instead of host pixels.
    pub device_frames: bool,
}

impl Default for TestConfig {
    fn default() -> Self {
        Self {
            sample_delay: Duration::from_millis(1),
            converge_at: 8,
            default_resolution: (8, 4),
            pause: true,
            stop: true,
            continue_on_edit: true,
            writes_products: true,
            create_only_settings: vec![tf::Token::new("test:integrator")],
            fail_at_sample: None,
            device_frames: false,
        }
    }
}

/// The test renderer's plugin.
pub struct TestPlugin {
    /// How the renderers it creates behave.
    pub config: TestConfig,
}

impl TestPlugin {
    /// A plugin creating renderers that behave as `config` says.
    pub fn new(config: TestConfig) -> Self {
        Self { config }
    }
}

impl RendererPlugin for TestPlugin {
    type Renderer = TestRenderer;

    fn is_supported(&self, _: &RendererCreateArgsSchema) -> Result<(), Unsupported> {
        Ok(())
    }

    /// Dependency forwarding, last, as Storm and hdPrman add it: a stage
    /// edit reaches the renderer at the flattened locators that depend on
    /// it.
    fn renderer_filters(&self) -> Vec<RendererFilter> {
        vec![RendererFilter::new(1000, InsertionOrder::AtEnd, |input| {
            DependencyForwardingSceneIndex::new(input) as SceneIndexHandle
        })]
    }

    fn create_renderer(&self, terminal: SceneIndexHandle, _: &RendererCreateArgsSchema) -> Option<TestRenderer> {
        Some(TestRenderer::new(terminal, self.config.clone()))
    }
}

/// The test renderer.
pub struct TestRenderer {
    terminal: SceneIndexHandle,
    config: TestConfig,
    capabilities: Capabilities,
    tracker: InvalidationTracker,
    shared: Arc<Shared>,
    output: Rc<OutputSceneIndex>,
    worker: RefCell<Option<JoinHandle<()>>>,
    /// The vars of the render in flight, to tell whether a new render can
    /// keep its samples.
    layout: RefCell<Vec<JobVar>>,
    /// The create-only settings the last render was made with.
    created: Rc<RefCell<Option<Created>>>,
}

/// The values of the create-only settings on one render settings prim.
#[derive(Debug, PartialEq)]
struct Created {
    settings: sdf::Path,
    values: Vec<Option<vt::Value>>,
}

impl Created {
    /// The create-only `keys` of `settings` as `terminal` holds them now.
    fn read(terminal: &dyn SceneIndex, settings: sdf::Path, keys: &[tf::Token]) -> Self {
        let data = terminal.prim(&settings).data;
        let values = keys
            .iter()
            .map(|key| {
                let locator = Locator::new([r::RENDER_SETTINGS, r::NAMESPACED_SETTINGS, key.as_str()]);
                data.as_ref()
                    .and_then(|data| locate(data, &locator))
                    .and_then(|source| source.value())
            })
            .collect();
        Self { settings, values }
    }
}

impl TestRenderer {
    /// A renderer over `terminal`, idle, behaving as `config` says.
    pub fn new(terminal: SceneIndexHandle, config: TestConfig) -> Self {
        let capabilities = capabilities(&config);
        let continue_on_edit = config.continue_on_edit;
        let create_only = config.create_only_settings.clone();
        let created: Rc<RefCell<Option<Created>>> = Rc::default();
        let tracker = {
            let (terminal, created) = (terminal.clone(), created.clone());
            InvalidationTracker::new(terminal.clone(), None, None, move |notice| {
                classify(
                    notice,
                    continue_on_edit,
                    &create_only,
                    &*terminal,
                    created.borrow().as_ref(),
                )
            })
        };
        let shared = Shared::new(config.pause, config.stop);
        let output = OutputSceneIndex::new(&capabilities);
        Self {
            terminal,
            config,
            capabilities,
            tracker,
            shared,
            output,
            worker: RefCell::default(),
            layout: RefCell::default(),
            created,
        }
    }

    /// The scene digest the render in flight, or the next, is made from.
    pub fn digest(&self) -> u64 {
        scene_digest(&*self.terminal)
    }

    /// The bytes the renderer holds: itself and the layout of the render in
    /// flight, plus one per mesh it would identify. All on the host.
    pub fn held_bytes(&self) -> u64 {
        let layout = self.layout.borrow().capacity() * mem::size_of::<JobVar>();
        let meshes = mesh_ids(&*self.terminal).len();
        (mem::size_of::<Self>() + layout + meshes) as u64
    }

    /// Ends the sampling thread, if any.
    fn retire_worker(&self) {
        self.shared.retire();
        if let Some(worker) = self.worker.borrow_mut().take() {
            // A sampling thread that panicked has nothing left to retire.
            let _ = worker.join();
        }
    }
}

impl Renderer for TestRenderer {
    fn update(&self) {
        self.tracker.update();
        self.shared.set_held(self.held_bytes(), 0);
        // The update's class: `unchanged` when it flushed nothing, else the
        // strongest cost of what it flushed, by its name.
        let class = match self.tracker.last_update() {
            None | Some(Invalidation::None) => stats::UPDATE_UNCHANGED,
            Some(Invalidation::Continue) => "continue",
            Some(Invalidation::Restart) => "restart",
            Some(Invalidation::Recreate) => "recreate",
        };
        self.shared
            .set_stat(stats::UPDATE_CLASS, vt::Value::Token(tf::Token::new(class)));
        self.poll();
    }
}

impl ControlledRenderer for TestRenderer {
    fn capabilities(&self) -> &Capabilities {
        &self.capabilities
    }

    fn invalidation(&self) -> Invalidation {
        self.tracker.invalidation()
    }

    fn render(&self, request: &RenderRequest) -> Result<(), RenderError> {
        let invalidation = self.tracker.invalidation();
        if invalidation == Invalidation::Recreate {
            return Err(RenderError::RecreateRequired);
        }
        if request.writer == ProductWriter::Renderer && !self.capabilities.writes_products {
            return Err(RenderError::Unsupported("product writing"));
        }
        let default_aov = self
            .capabilities
            .default_aov()
            .ok_or_else(|| RenderError::Failed("no default AOV".to_string()))?;
        let targets = RenderTargets::resolve(&*self.terminal, request, default_aov, self.config.default_resolution)?;
        shared_vars_share_their_view(&targets)?;
        let created = targets
            .settings
            .clone()
            .map(|settings| Created::read(&*self.terminal, settings, &self.config.create_only_settings));
        self.created.replace(created);
        let ids = Arc::new(mesh_ids(&*self.terminal));
        let job = Job::new(&targets, request, self.digest(), ids, &self.config);

        let state = self.shared.state();
        let keep = state.is_active()
            && invalidation <= Invalidation::Continue
            && self.capabilities.continue_on_edit
            && *self.layout.borrow() == job.vars;
        let start = if keep { state.samples().unwrap_or_default() } else { 0 };

        self.retire_worker();
        let epoch = self.shared.begin(job.vars.iter().map(|v| v.path.clone()));
        // The render takes the invalidation before the output notices go
        // out, so an edit an observer makes while notified is kept for the
        // next render.
        self.tracker.reset();
        self.layout.replace(job.vars.clone());

        // The targets are announced before sampling starts, so an observer
        // notified of them can still pause the render before its first
        // sample.
        let aovs = &self.capabilities.aovs;
        self.output
            .set_targets(&targets, |name| aovs.iter().any(|a| a.name == *name && a.multi_sampled));
        let shared = self.shared.clone();
        let spawned = thread::Builder::new()
            .name("test-renderer".to_string())
            .spawn(move || sample(job, shared, epoch, start));
        match spawned {
            Ok(worker) => {
                self.worker.replace(Some(worker));
                Ok(())
            }
            Err(e) => {
                let reason = format!("cannot start the sampling thread: {e}");
                self.shared.set_state(
                    epoch,
                    RunState::Failed {
                        reason: reason.as_str().into(),
                    },
                );
                Err(RenderError::Failed(reason))
            }
        }
    }

    fn output(&self) -> SceneIndexHandle {
        self.output.clone()
    }

    fn control(&self) -> ControlHandle {
        self.shared.clone()
    }

    fn poll(&self) {
        self.output.poll(&self.shared);
    }

    fn invoke(&self, command: &tf::Token, _args: Option<ContainerHandle>) -> Result<(), RenderError> {
        match self.capabilities.command(command) {
            Some(_) => Ok(()),
            None => Err(RenderError::UnknownCommand(command.clone())),
        }
    }
}

impl Drop for TestRenderer {
    fn drop(&mut self) {
        // A handle the host still holds sees the render stopped.
        self.shared.close();
        self.retire_worker();
    }
}

/// A device image of the test backend (`test`), held in host memory: lets
/// render control's device frames be tested with no GPU. Counts its reads.
pub struct HostImage {
    backend: tf::Token,
    format: PixelFormat,
    size: (u32, u32),
    bytes: Arc<[u8]>,
    reads: AtomicUsize,
}

impl HostImage {
    /// The name of its backend.
    pub const BACKEND: &str = "test";

    /// An image of `size` holding `bytes` of `format`, rows top to bottom.
    pub fn new(format: PixelFormat, size: (u32, u32), bytes: Arc<[u8]>) -> Self {
        Self {
            backend: tf::Token::new(Self::BACKEND),
            format,
            size,
            bytes,
            reads: AtomicUsize::new(0),
        }
    }

    /// The reads it served: one per transfer.
    pub fn reads(&self) -> usize {
        self.reads.load(Ordering::SeqCst)
    }
}

impl DeviceImage for HostImage {
    fn backend(&self) -> &tf::Token {
        &self.backend
    }

    fn format(&self) -> PixelFormat {
        self.format
    }

    fn size(&self) -> (u32, u32) {
        self.size
    }

    fn read(&self, rect: PixelRect) -> Result<Vec<u8>, ReadbackError> {
        self.reads.fetch_add(1, Ordering::SeqCst);
        let pixel = self.format.bytes_per_pixel();
        let row = self.size.0 as usize * pixel;
        let mut out = Vec::with_capacity(rect.area() * pixel);
        for y in rect.y.max(0) as usize..rect.y.max(0) as usize + rect.height as usize {
            let start = y * row + rect.x.max(0) as usize * pixel;
            let line = self
                .bytes
                .get(start..start + rect.width as usize * pixel)
                .ok_or_else(|| ReadbackError::Device("rectangle outside the test image".into()))?;
            out.extend_from_slice(line);
        }
        Ok(out)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// The name of the one command the test renderer declares.
pub const FLUSH_TEXTURE_CACHE: &str = "flushTextureCache";

/// A var as the sampling thread renders it.
#[derive(Debug, Clone, PartialEq)]
struct JobVar {
    path: sdf::Path,
    /// The view of the var's product.
    view: Arc<RenderView>,
    name: tf::Token,
    format: PixelFormat,
    display_window: PixelRect,
    data_window: PixelRect,
}

/// A product as the sampling thread writes it.
#[derive(Debug, Clone)]
struct JobProduct {
    path: sdf::Path,
    name: Option<tf::Token>,
    display_window: PixelRect,
    vars: Vec<sdf::Path>,
}

/// Everything the sampling thread needs: plain values that cross threads.
#[derive(Debug, Clone)]
struct Job {
    vars: Vec<JobVar>,
    products: Vec<JobProduct>,
    until: Convergence,
    writer: ProductWriter,
    digest: u64,
    converge_at: u32,
    delay: Duration,
    fail_at: Option<u32>,
    /// The meshes' identifiers, in path order, and their table.
    ids: Arc<IdTable>,
    device_frames: bool,
}

impl Job {
    fn new(
        targets: &RenderTargets,
        request: &RenderRequest,
        digest: u64,
        ids: Arc<IdTable>,
        config: &TestConfig,
    ) -> Self {
        let mut vars: Vec<JobVar> = Vec::new();
        for product in &targets.products {
            for var in &product.vars {
                if !vars.iter().any(|v| v.path == var.path) {
                    vars.push(JobVar {
                        path: var.path.clone(),
                        view: product.view.clone(),
                        name: var.name.clone(),
                        format: var.format,
                        display_window: product.display_window,
                        data_window: product.data_window,
                    });
                }
            }
        }
        let products = targets
            .products
            .iter()
            .map(|p| JobProduct {
                path: p.path.clone(),
                name: p.name.clone(),
                display_window: p.display_window,
                vars: p.vars.iter().map(|v| v.path.clone()).collect(),
            })
            .collect();
        Self {
            vars,
            products,
            until: request.until,
            writer: request.writer,
            digest,
            converge_at: config.converge_at,
            delay: config.sample_delay,
            fail_at: config.fail_at_sample,
            ids,
            device_frames: config.device_frames,
        }
    }

    fn reached(&self, samples: u32, started: Instant) -> bool {
        match self.until {
            Convergence::Converged => samples >= self.converge_at,
            Convergence::Samples(n) => samples >= n,
            Convergence::Seconds(seconds) => started.elapsed().as_secs_f32() >= seconds,
            Convergence::Never => false,
        }
    }

    fn progress(&self, samples: u32, started: Instant) -> Option<f32> {
        let fraction = |done: f32, total: f32| (total > 0.0).then(|| (done / total).min(1.0));
        match self.until {
            Convergence::Converged => fraction(samples as f32, self.converge_at as f32),
            Convergence::Samples(n) => fraction(samples as f32, n as f32),
            Convergence::Seconds(seconds) => fraction(started.elapsed().as_secs_f32(), seconds),
            Convergence::Never => None,
        }
    }
}

/// The test renderer's settings and command.
fn capabilities(config: &TestConfig) -> Capabilities {
    Capabilities {
        pause: config.pause,
        stop: config.stop,
        progressive: true,
        continue_on_edit: config.continue_on_edit,
        writes_products: config.writes_products,
        material_contexts: vec![tf::Token::new("")],
        aovs: vec![
            AovDescriptor {
                name: tf::Token::new("color"),
                format: PixelFormat::F32x4,
                clear_value: vt::Value::Float(0.0),
                multi_sampled: false,
            },
            AovDescriptor {
                name: tf::Token::new(aov::PRIM_ID),
                format: PixelFormat::I32,
                clear_value: vt::Value::Int(BACKGROUND),
                multi_sampled: false,
            },
        ],
        settings: vec![
            SettingDescriptor::new(tf::Token::new("test:quality"), SettingType::Int, vt::Value::Int(64))
                .with_range(vt::Value::Int(1), vt::Value::Int(4096))
                .with_label("Quality")
                .with_help("Samples the test renderer would take, were it a real one.")
                .with_group("Sampling"),
            SettingDescriptor::new(
                tf::Token::new("test:integrator"),
                SettingType::Enum(vec![tf::Token::new("pt"), tf::Token::new("bdpt")]),
                vt::Value::Token(tf::Token::new("pt")),
            )
            .with_label("Integrator")
            .with_help("Read only when the renderer is made: a change needs it made again.")
            .with_group("Integrator"),
        ],
        commands: vec![CommandDescriptor {
            name: tf::Token::new(FLUSH_TEXTURE_CACHE),
            description: "Does nothing: the test renderer has no textures.".to_string(),
            arguments: Vec::new(),
        }],
    }
}

/// What an edit costs the test renderer. A dirtied namespaced setting needs
/// it recreated when it is create-only; the namespaced settings dirtied
/// whole (an edit on the stage) are read again and compared with those the
/// last render was made with.
fn classify(
    notice: &TrackedNotice,
    continue_on_edit: bool,
    create_only: &[tf::Token],
    terminal: &dyn SceneIndex,
    created: Option<&Created>,
) -> Invalidation {
    let TrackedNotice::Dirtied(dirtied) = notice else {
        return Invalidation::Restart;
    };
    let edited = if continue_on_edit {
        Invalidation::Continue
    } else {
        Invalidation::Restart
    };
    dirtied
        .locators
        .iter()
        .map(|locator| match locator.elements() {
            [settings, namespaced, key]
                if settings.as_str() == r::RENDER_SETTINGS && namespaced.as_str() == r::NAMESPACED_SETTINGS =>
            {
                if create_only.contains(key) {
                    Invalidation::Recreate
                } else {
                    edited
                }
            }
            [settings, namespaced]
                if settings.as_str() == r::RENDER_SETTINGS && namespaced.as_str() == r::NAMESPACED_SETTINGS =>
            {
                match created {
                    Some(created)
                        if created.settings == dirtied.path
                            && Created::read(terminal, dirtied.path.clone(), create_only) != *created =>
                    {
                        Invalidation::Recreate
                    }
                    _ => edited,
                }
            }
            _ => Invalidation::Restart,
        })
        .max()
        .unwrap_or(Invalidation::Restart)
}

/// Frames are one per var path: a var two products share is rendered once,
/// through one view and one data window. Products sharing a var through
/// different views (another camera or framing) or data windows cannot both
/// be shown its frame, so the render is refused.
fn shared_vars_share_their_view(targets: &RenderTargets) -> Result<(), RenderError> {
    for (i, a) in targets.products.iter().enumerate() {
        for b in &targets.products[i + 1..] {
            if let Some(var) = a.vars.iter().find(|v| b.vars.iter().any(|w| w.path == v.path))
                && (a.view != b.view || a.data_window != b.data_window)
            {
                return Err(RenderError::InvalidRequest(format!(
                    "{} is shared by {} and {}, which render it through different views or data windows",
                    var.path, a.path, b.path
                )));
            }
        }
    }
    Ok(())
}

/// The identifier of a pixel that shows no mesh.
pub const BACKGROUND: i32 = 0;

/// The meshes of `index` in path order, each identified by its rank from 1.
pub fn mesh_ids(index: &dyn SceneIndex) -> IdTable {
    let mut meshes = Vec::new();
    let mut stack = vec![sdf::Path::abs_root()];
    while let Some(path) = stack.pop() {
        if index.prim(&path).ty.as_str() == "mesh" {
            meshes.push(path.clone());
        }
        stack.extend(index.children(&path).into_iter().rev());
    }
    meshes.sort();
    IdTable::new(meshes.into_iter().zip(1..).map(|(path, id)| (id, path)))
}

/// An identifier var's pixels: the display window split into vertical
/// bands, the background's first (left), then one per mesh in path order.
/// The same scene gives the same identifiers at every sample.
pub fn identifiers(ids: &IdTable, display: PixelRect, data: PixelRect) -> Arc<[u8]> {
    let bands = ids.len() as i64 + 1;
    let width = i64::from(display.width.max(1));
    let mut bytes = Vec::with_capacity(data.area() * 4);
    for _ in 0..data.height {
        for column in 0..data.width {
            let x = i64::from(data.x) + i64::from(column);
            let band = (x * bands / width).clamp(0, bands - 1);
            let id = if band == 0 { BACKGROUND } else { band as i32 };
            bytes.extend(id.to_le_bytes());
        }
    }
    bytes.into()
}

/// The pixels of `var` at `samples` over a scene with `digest`.
pub fn pixels(digest: u64, aov: &str, samples: u32, bytes: usize) -> Arc<[u8]> {
    let mut hasher = DefaultHasher::new();
    (digest, aov, samples).hash(&mut hasher);
    let word = hasher.finish().to_le_bytes();
    word.iter().copied().cycle().take(bytes).collect()
}

/// The sampling thread.
fn sample(job: Job, shared: Arc<Shared>, epoch: u64, start: u32) {
    let started = Instant::now();
    let mut samples = start;
    loop {
        if !shared.wait_while_paused(epoch) {
            return;
        }
        // At least one sample of this render's scene, kept samples or not.
        if samples > start && job.reached(samples, started) {
            break;
        }
        thread::sleep(job.delay);
        samples += 1;
        if job.fail_at == Some(samples) {
            shared.set_state(
                epoch,
                RunState::Failed {
                    reason: format!("test failure at sample {samples}").into(),
                },
            );
            return;
        }
        for var in &job.vars {
            let identifier = aov::is_identifier(var.name.as_str());
            // The test renderer models no instances: every pixel's
            // `instanceId` is -1 (not instanced), with no table.
            let instance = var.name.as_str() == aov::INSTANCE_ID;
            let format = var.format;
            let bytes: Arc<[u8]> = if instance {
                (0..var.data_window.area())
                    .flat_map(|_| (-1i32).to_le_bytes())
                    .collect()
            } else if identifier {
                identifiers(&job.ids, var.display_window, var.data_window)
            } else {
                pixels(
                    job.digest,
                    var.name.as_str(),
                    samples,
                    // `RenderTargets::resolve` refuses a window too large
                    // to address.
                    var.data_window.bytes(var.format.bytes_per_pixel()).unwrap_or_default(),
                )
            };
            let frame = if job.device_frames {
                let size = (var.data_window.width, var.data_window.height);
                let image = Arc::new(HostImage::new(format, size, bytes));
                Frame::on_device(format, var.display_window, var.data_window, samples, image)
            } else {
                Frame::new(format, var.display_window, var.data_window, samples, bytes)
            };
            let frame = if identifier && !instance {
                frame.with_ids(job.ids.clone())
            } else {
                frame
            }
            .with_view(var.view.clone());
            shared.publish_frame(epoch, &var.path, frame);
        }
        let rendering = RunState::Rendering {
            samples,
            progress: job.progress(samples, started),
        };
        if shared.set_state(epoch, rendering) {
            shared.set_stat("samples", vt::Value::Int(i32::try_from(samples).unwrap_or(i32::MAX)));
        }
    }
    if job.writer == ProductWriter::Renderer {
        for product in &job.products {
            // A stopped or retired render writes nothing.
            if !shared.is_current(epoch) {
                return;
            }
            if let Err(reason) = write_product(&shared, product) {
                shared.set_state(epoch, RunState::Failed { reason: reason.into() });
                return;
            }
            if let Some(name) = &product.name {
                shared.record_written(epoch, &product.path, name.as_str());
            }
        }
    }
    shared.set_state(epoch, RunState::Converged { samples });
}

/// Writes `product` in the raw format at its name.
fn write_product(shared: &Shared, product: &JobProduct) -> Result<(), String> {
    let Some(name) = &product.name else {
        return Ok(());
    };
    let mut bytes = b"RAWIMG01".to_vec();
    bytes.extend(product.display_window.width.to_le_bytes());
    bytes.extend(product.display_window.height.to_le_bytes());
    bytes.extend((product.vars.len() as u32).to_le_bytes());
    for var in &product.vars {
        let frame = shared.frame(var);
        let var_name = var.name().unwrap_or_default();
        bytes.extend((var_name.len() as u32).to_le_bytes());
        bytes.extend(var_name.as_bytes());
        let format = frame.as_ref().map(|f| f.format.token()).unwrap_or_default();
        bytes.extend((format.as_str().len() as u32).to_le_bytes());
        bytes.extend(format.as_str().as_bytes());
        let pixels = match frame {
            Some(frame) => frame.read_pixels().map_err(|e| e.to_string())?.to_vec(),
            None => Vec::new(),
        };
        bytes.extend((pixels.len() as u64).to_le_bytes());
        bytes.extend(pixels);
    }
    fs::write(name.as_str(), bytes).map_err(|e| format!("cannot write {}: {e}", name.as_str()))
}

/// A hash of everything `index` holds: every prim's path, type and values at
/// the index's time.
pub fn scene_digest(index: &dyn SceneIndex) -> u64 {
    fn data(source: &DataSource, hasher: &mut DefaultHasher) {
        match source {
            DataSource::Container(container) => container_data(container, hasher),
            DataSource::Vector(vector) => {
                vector.len().hash(hasher);
                for i in 0..vector.len() {
                    if let Some(element) = vector.get(i) {
                        data(&element, hasher);
                    }
                }
            }
            DataSource::Sampled(sampled) => format!("{:?}", sampled.value(0.0)).hash(hasher),
            DataSource::Block => 0u8.hash(hasher),
        }
    }
    fn container_data(container: &ContainerHandle, hasher: &mut DefaultHasher) {
        for name in container.names() {
            name.as_str().hash(hasher);
            if let Some(child) = container.get(&name) {
                data(&child, hasher);
            }
        }
    }
    let mut hasher = DefaultHasher::new();
    let mut stack = vec![sdf::Path::abs_root()];
    while let Some(path) = stack.pop() {
        let prim = index.prim(&path);
        path.as_str().hash(&mut hasher);
        prim.ty.as_str().hash(&mut hasher);
        if let Some(container) = &prim.data {
            container_data(container, &mut hasher);
        }
        stack.extend(index.children(&path).into_iter().rev());
    }
    hasher.finish()
}
