//! Cost of populating a [`StageSceneIndex`] and of turning stage edits into
//! its notices, on a synthetic scene written to a temporary directory.
//!
//! The scene is 200 `Xform`s of 100 `Mesh`es each, every mesh with an
//! `extent` and a `displayColor` primvar, and 100 instanceable references to
//! one asset layer. Each run opens it on a fresh stage and index and times,
//! one phase at a time:
//!
//! - `populate`: [`StageSceneIndex::set_stage`];
//! - `read data`: every prim's data names, walking the index's children;
//! - four edits, each timed apart from the
//!   [`apply_pending_updates`](StageSceneIndex::apply_pending_updates) that
//!   follows it: a `documentation` edit on one prim (`field`), 1,000
//!   sibling prims defined in one [`Stage::edit`] (`define`),
//!   `documentation` set on 10,000 prims in one edit of the root layer
//!   (`metadata`), and a value edited directly in the referenced asset
//!   layer (`reference`).
//!
//! Each phase prints the median over the runs of its time, of the most heap
//! it held above what it began with (its peak) and of the heap it kept, each
//! median taken on its own, with the notices the index sent in the last
//! run.
//!
//! The heap is tracked by a wrapping global allocator, as `open_bench` in
//! `openusd` tracks it, which costs an atomic update per allocation.
//! `--no-heap` turns it off for a timing run, and the rows then leave the
//! heap figures out.
//!
//! # Usage
//! ```bash
//! cargo run --release -p openusd-imaging --example scene_index_bench -- [--runs <n>] [--no-heap]
//! ```
//!
//! `--runs` defaults to 3.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, io, process};

use openusd::usd::Stage;
use openusd::{gf, sdf, vt};
use openusd_imaging::hd::{self, SceneIndex as _};
use openusd_imaging::usd_imaging::StageSceneIndex;

/// The `Xform`s under `/W`.
const GROUPS: usize = 200;
/// The `Mesh`es under each group.
const MESHES: usize = 100;
/// The instanceable references to the asset layer.
const INSTANCES: usize = 100;
/// The prims the `metadata` edit sets `documentation` on.
const METADATA: usize = 10_000;
/// The siblings the `define` edit defines.
const SIBLINGS: usize = 1_000;

/// The phases, in the order they run.
const PHASES: [&str; 10] = [
    "populate",
    "read data",
    "field edit",
    "field apply",
    "define edit",
    "define apply",
    "metadata edit",
    "metadata apply",
    "reference edit",
    "reference apply",
];

fn main() -> openusd::Result<()> {
    let mut runs = 3;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--no-heap" => TRACKED.store(false, Ordering::Relaxed),
            "--runs" => {
                runs = args
                    .next()
                    .and_then(|n| n.parse().ok())
                    .filter(|n| *n > 0)
                    .ok_or_else(|| io::Error::other("--runs takes a positive count"))?;
            }
            _ => return Err(io::Error::other(format!("unknown argument {arg:?}")).into()),
        }
    }
    let dir = Scratch::new()?;
    let root = dir.write_scene()?;
    let mut samples: Vec<Vec<Measured>> = PHASES.iter().map(|_| Vec::new()).collect();
    let mut notices = Vec::new();
    for run in 0..runs {
        notices = run_once(&root, run, &mut samples)?;
    }
    println!("scene_index_bench: {runs} runs, medians");
    for ((phase, measured), heard) in PHASES.iter().zip(&mut samples).zip(&notices) {
        let time = median(measured.iter().map(|m| m.time.as_secs_f64() * 1e3).collect());
        let heap = if TRACKED.load(Ordering::Relaxed) {
            let peak = median(measured.iter().map(|m| m.peak as f64).collect());
            let kept = median(measured.iter().map(|m| m.live.1 as f64 - m.live.0 as f64).collect());
            format!("  peak {:>10}  kept {:>10}", mib(peak), mib(kept))
        } else {
            String::new()
        };
        println!("  {phase:<16} {time:>10.3} ms{heap}  {heard}");
    }
    Ok(())
}

/// Opens the scene at `root` on a fresh stage and index and measures each
/// phase into `samples`, returning what the index sent in each.
fn run_once(root: &Path, run: usize, samples: &mut [Vec<Measured>]) -> openusd::Result<Vec<String>> {
    let stage = Stage::builder()
        .schema_registry(openusd_schemas::schema_registry())
        .open(&root.to_string_lossy())?;
    // Reading the asset loads its layer, which every run reads from disk.
    assert_eq!(
        stage.attribute("/I0/Geo.primvars:displayColor")?.get::<vt::Value>()?,
        Some(vt::Value::Vec3fVec(vec![gf::vec3f(1.0, 0.0, 0.0)])),
        "each run reads the asset as written"
    );
    let asset = stage
        .layer_identifiers()
        .into_iter()
        .find(|id| Path::new(id).ends_with("asset.usda"))
        .expect("the asset layer is loaded");
    let index = StageSceneIndex::new();
    let counts = Rc::new(Counts::default());
    let observer: Rc<dyn hd::Observer> = counts.clone();
    index.add_observer(Rc::downgrade(&observer));
    let mut heard = Vec::new();
    let mut phase = |i: usize, work: &mut dyn FnMut() -> openusd::Result<String>| -> openusd::Result<()> {
        counts.take();
        let start = Phase::start();
        let detail = work()?;
        samples[i].push(start.end());
        heard.push(format!("{}{detail}", counts.take()));
        Ok(())
    };
    phase(0, &mut || {
        index.set_stage(stage.clone());
        Ok(String::new())
    })?;
    phase(1, &mut || {
        let (prims, names) = read_data(&index);
        Ok(format!("  prims {prims}  names {names}"))
    })?;
    let mut apply = || {
        index.apply_pending_updates();
        Ok(String::new())
    };
    phase(2, &mut || {
        stage
            .prim("/W/G0/M0")?
            .set_metadata("documentation", format!("run {run}"))?;
        Ok(String::new())
    })?;
    phase(3, &mut apply)?;
    phase(4, &mut || {
        stage.edit(|edit| -> openusd::Result<()> {
            edit.define_typed_prim("/Batch", "Xform")?;
            for i in 0..SIBLINGS {
                edit.define_typed_prim(format!("/Batch/C{i}").as_str(), "Xform")?;
            }
            Ok(())
        })?;
        Ok(String::new())
    })?;
    phase(5, &mut apply)?;
    let root_layer = stage.root_layer().identifier().to_owned();
    phase(6, &mut || {
        stage.edit_layer(&root_layer, |e| {
            for i in 0..METADATA {
                let path = format!("/W/G{}/M{}", i / MESHES, i % MESHES);
                if let Some(mut prim) = e.prim_mut(path.as_str())? {
                    prim.set("documentation", format!("run {run}"));
                }
            }
            Ok(())
        })?;
        Ok(String::new())
    })?;
    phase(7, &mut apply)?;
    phase(8, &mut || {
        stage.edit_layer(&asset, |e| {
            if let Some(mut color) = e.attribute_mut("/Asset/Geo.primvars:displayColor")? {
                color.set(
                    sdf::FieldKey::Default.as_str(),
                    vt::Value::Vec3fVec(vec![gf::vec3f(0.0, 1.0, 0.0)]),
                );
            }
            Ok(())
        })?;
        Ok(String::new())
    })?;
    phase(9, &mut apply)?;
    Ok(heard)
}

/// Reads the data names of every prim the index holds, walking its children
/// from `/`, and returns how many prims and names it read.
fn read_data(index: &StageSceneIndex) -> (usize, usize) {
    let (mut prims, mut names) = (0, 0);
    let mut stack = vec![sdf::Path::abs_root()];
    while let Some(path) = stack.pop() {
        if let Some(data) = index.prim(&path).data {
            prims += 1;
            names += data.names().len();
        }
        stack.extend(index.children(&path));
    }
    (prims, names)
}

/// The notices an index sent, counted by kind.
#[derive(Default)]
struct Counts {
    added: Cell<usize>,
    removed: Cell<usize>,
    dirtied: Cell<usize>,
    renamed: Cell<usize>,
}

impl Counts {
    /// The counts since the last call, which are reset, as one line.
    fn take(&self) -> String {
        format!(
            "added {:>6}  removed {:>3}  dirtied {:>6}  renamed {:>3}",
            self.added.take(),
            self.removed.take(),
            self.dirtied.take(),
            self.renamed.take()
        )
    }

    /// Adds `n` to `count`.
    fn bump(count: &Cell<usize>, n: usize) {
        count.set(count.get() + n);
    }
}

impl hd::Observer for Counts {
    fn added(&self, _: &dyn hd::SceneIndex, entries: &[hd::Added]) {
        Self::bump(&self.added, entries.len());
    }

    fn removed(&self, _: &dyn hd::SceneIndex, entries: &[hd::Removed]) {
        Self::bump(&self.removed, entries.len());
    }

    fn dirtied(&self, _: &dyn hd::SceneIndex, entries: &[hd::Dirtied]) {
        Self::bump(&self.dirtied, entries.len());
    }

    fn renamed(&self, _: &dyn hd::SceneIndex, entries: &[hd::Renamed]) {
        Self::bump(&self.renamed, entries.len());
    }
}

/// A directory of the benchmark's own under the temporary directory,
/// removed on drop.
struct Scratch(PathBuf);

impl Scratch {
    /// Creates the directory, emptying one a previous run of this process id
    /// left.
    fn new() -> io::Result<Self> {
        let dir = env::temp_dir().join(format!("scene_index_bench-{}", process::id()));
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    /// Writes the scene's root and asset layers, returning the root's path.
    fn write_scene(&self) -> io::Result<PathBuf> {
        fs::write(
            self.0.join("asset.usda"),
            format!("#usda 1.0\ndef Xform \"Asset\" {{\n{}}}\n", mesh("Geo", "    ")),
        )?;
        let mut root = String::from("#usda 1.0\ndef Xform \"W\" {\n");
        for g in 0..GROUPS {
            writeln!(root, "    def Xform \"G{g}\" {{").expect("a string takes text");
            for m in 0..MESHES {
                root.push_str(&mesh(&format!("M{m}"), "        "));
            }
            root.push_str("    }\n");
        }
        root.push_str("}\n");
        for i in 0..INSTANCES {
            writeln!(
                root,
                "def Xform \"I{i}\" (\n    instanceable = true\n    references = @./asset.usda@</Asset>\n) {{}}"
            )
            .expect("a string takes text");
        }
        let path = self.0.join("root.usda");
        fs::write(&path, root)?;
        Ok(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // Nothing reads the directory after the run; a file the OS still
        // holds open only leaves it behind.
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A one-triangle `Mesh` named `name` with an extent and a red
/// `displayColor`, each line indented by `indent`.
fn mesh(name: &str, indent: &str) -> String {
    let lines = [
        format!("def Mesh \"{name}\" {{"),
        "    float3[] extent = [(0, 0, 0), (1, 1, 0)]".to_string(),
        "    int[] faceVertexCounts = [3]".to_string(),
        "    int[] faceVertexIndices = [0, 1, 2]".to_string(),
        "    point3f[] points = [(0, 0, 0), (1, 0, 0), (0, 1, 0)]".to_string(),
        "    color3f[] primvars:displayColor = [(1, 0, 0)]".to_string(),
        "}".to_string(),
    ];
    lines.iter().map(|line| format!("{indent}{line}\n")).collect()
}

/// The median of `values`.
fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    let mid = values.len() / 2;
    match values.len() % 2 {
        0 => (values[mid - 1] + values[mid]) / 2.0,
        _ => values[mid],
    }
}

/// `bytes` as mebibytes with one decimal.
fn mib(bytes: f64) -> String {
    format!("{:.1} MiB", bytes / (1024.0 * 1024.0))
}

/// One measured phase: the instant it began and the heap it began with.
struct Phase {
    start: Instant,
    live: usize,
}

/// What a [`Phase`] took.
struct Measured {
    time: Duration,
    /// The most heap held above the phase's start.
    peak: usize,
    /// The heap at the start and at the end.
    live: (usize, usize),
}

impl Phase {
    /// Starts a phase and resets the phase peak to the current heap.
    fn start() -> Self {
        let live = LIVE.load(Ordering::Relaxed);
        PHASE_PEAK.store(live, Ordering::Relaxed);
        Phase {
            start: Instant::now(),
            live,
        }
    }

    /// Ends the phase.
    fn end(self) -> Measured {
        let time = self.start.elapsed();
        Measured {
            time,
            peak: PHASE_PEAK.load(Ordering::Relaxed).saturating_sub(self.live),
            live: (self.live, LIVE.load(Ordering::Relaxed)),
        }
    }
}

/// System allocator wrapper that tracks live heap bytes and the peak since
/// the current phase began.
struct Tracking;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PHASE_PEAK: AtomicUsize = AtomicUsize::new(0);
/// Whether allocations are counted. `--no-heap` clears it.
static TRACKED: AtomicBool = AtomicBool::new(true);

impl Tracking {
    /// Records `delta` more live bytes and bumps the phase peak. The peak is
    /// written only when passed, so an allocation below it costs one atomic
    /// update and a load.
    fn add(delta: usize) {
        if !TRACKED.load(Ordering::Relaxed) {
            return;
        }
        let live = LIVE.fetch_add(delta, Ordering::Relaxed) + delta;
        if live > PHASE_PEAK.load(Ordering::Relaxed) {
            PHASE_PEAK.fetch_max(live, Ordering::Relaxed);
        }
    }

    /// Records `delta` fewer live bytes.
    fn sub(delta: usize) {
        if TRACKED.load(Ordering::Relaxed) {
            LIVE.fetch_sub(delta, Ordering::Relaxed);
        }
    }
}

// A `GlobalAlloc` implementation cannot be written in safe Rust: the trait is
// unsafe to implement and its methods take raw pointers. The crate denies
// `unsafe_code` everywhere else, so the exemption stops at this impl.
#[allow(unsafe_code)]
// SAFETY: every method forwards to the system allocator with the same arguments,
// only updating the byte counters around the real call.
unsafe impl GlobalAlloc for Tracking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: `layout` is passed through untouched, so it upholds whatever
        // the caller already guaranteed for it.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            Tracking::add(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` is the caller's, allocated by this allocator — and so by
        // `System` — with the same `layout`.
        unsafe { System.dealloc(ptr, layout) };
        Tracking::sub(layout.size());
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: as for `dealloc`, plus `new_size` reaches `System` unchanged.
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            if new_size >= layout.size() {
                Tracking::add(new_size - layout.size());
            } else {
                Tracking::sub(layout.size() - new_size);
            }
        }
        new_ptr
    }
}

#[global_allocator]
static ALLOCATOR: Tracking = Tracking;
