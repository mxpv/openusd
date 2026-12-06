//! Render control end to end, through `chain::create_renderer` and the test
//! renderer: one test per scenario of the `render-control` spec.

use crate::common;

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fs;
use std::rc::Rc;
use std::thread;
use std::time::{Duration, Instant};

use common::control::{CAMERA_SCENE, SETTINGS_SCENE, Scene};
use common::p;
use openusd::sdf;
use openusd::tf::Token;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::renderer::Renderer;
use openusd_imaging::hd::renderer::create_renderer;
use openusd_imaging::hd::scene_index::SceneIndexHandle;
use openusd_imaging::hd::scene_index_plugin::{InsertionOrder, RendererFilter};
use openusd_imaging::hd::schema::RendererCreateArgsSchema;
use openusd_imaging::render::testing::{TestConfig, TestPlugin, TestRenderer};
use openusd_imaging::render::{
    ControlHandle, ControlledRenderer, Convergence, Frame, Invalidation, PixelRect, ProductWriter, RenderError,
    RenderRequest, RunState, SettingType, SettingsOverrideSceneIndex,
};

const TIMEOUT: Duration = Duration::from_secs(20);

struct Setup {
    scene: Scene,
    renderer: TestRenderer,
    overrides: Rc<SettingsOverrideSceneIndex>,
}

fn setup(text: &str, config: TestConfig) -> Setup {
    let scene = Scene::new(text);
    let slot: Rc<RefCell<Option<Rc<SettingsOverrideSceneIndex>>>> = Rc::default();
    let host = {
        let slot = slot.clone();
        vec![RendererFilter::new(0, InsertionOrder::AtEnd, move |input| {
            let index = SettingsOverrideSceneIndex::new(input);
            *slot.borrow_mut() = Some(index.clone());
            index as SceneIndexHandle
        })]
    };
    let created = create_renderer(&host, &TestPlugin::new(config), &RendererCreateArgsSchema::empty()).unwrap();
    created
        .merging
        .add_input_scene(scene.terminal.clone(), sdf::Path::abs_root());
    let overrides = slot.borrow().clone().unwrap();
    let renderer = created.renderer;
    renderer.update();
    Setup {
        scene,
        renderer,
        overrides,
    }
}

fn slow() -> TestConfig {
    TestConfig {
        sample_delay: Duration::from_millis(20),
        ..TestConfig::default()
    }
}

fn request(until: Convergence) -> RenderRequest {
    RenderRequest {
        until,
        ..RenderRequest::default()
    }
}

/// Waits until `done` holds for the state, failing past the timeout.
fn wait_for(control: &ControlHandle, done: impl Fn(&RunState) -> bool) -> RunState {
    let deadline = Instant::now() + TIMEOUT;
    loop {
        let state = control.state();
        if done(&state) {
            return state;
        }
        assert!(Instant::now() < deadline, "timed out in {state:?}");
        thread::sleep(Duration::from_millis(1));
    }
}

fn samples_at_least(n: u32) -> impl Fn(&RunState) -> bool {
    move |s| s.samples().is_some_and(|done| done >= n) && matches!(s, RunState::Rendering { .. })
}

/// Waits until `var` has a frame newer than `generation`.
fn next_frame(setup: &Setup, var: &sdf::Path, generation: u64) -> Frame {
    let control = setup.renderer.control();
    let deadline = Instant::now() + TIMEOUT;
    loop {
        if let Some(frame) = control.frame(var)
            && frame.generation > generation
        {
            return (*frame).clone();
        }
        assert!(Instant::now() < deadline, "no frame newer than {generation}");
        thread::sleep(Duration::from_millis(1));
    }
}

fn converged(setup: &Setup) -> RunState {
    let control = setup.renderer.control();
    wait_for(&control, |s| !s.is_active())
}

fn color() -> sdf::Path {
    p("/Render/color")
}

#[test]
fn capabilities_before_rendering() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    let caps = s.renderer.capabilities();
    assert!(caps.pause && caps.stop && caps.progressive && caps.continue_on_edit && caps.writes_products);
    let quality = caps.settings.iter().find(|d| d.key.as_str() == "test:quality").unwrap();
    assert_eq!(quality.ty, SettingType::Int);
    assert_eq!(quality.default, Value::Int(64));
    assert_eq!(s.renderer.control().state(), RunState::Idle);
}

/// The settings' display names, help and groups, as the output index gives
/// them to a settings panel.
#[test]
fn settings_described_in_output() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    let output = s.renderer.output();
    let root = output.prim(&sdf::Path::abs_root()).data.unwrap();
    let settings = locate(&root, &Locator::parse("renderer/capabilities/settings")).unwrap();
    let settings = settings.as_vector().unwrap();
    let quality = (0..settings.len())
        .filter_map(|i| settings.get(i)?.as_container().cloned())
        .find(|c| {
            locate(c, &Locator::parse("key")).and_then(|d| d.value()) == Some(Value::Token(Token::new("test:quality")))
        })
        .unwrap();
    let read = |name: &str| locate(&quality, &Locator::parse(name)).and_then(|d| d.value());
    assert_eq!(read("label"), Some(Value::String("Quality".into())));
    assert_eq!(read("group"), Some(Value::String("Sampling".into())));
    assert!(matches!(read("help"), Some(Value::String(help)) if !help.is_empty()));
}

#[test]
fn render_returns_at_once() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let state = s.renderer.control().state();
    assert!(
        matches!(state, RunState::Loading | RunState::Rendering { samples: 0..=1, .. }),
        "{state:?}"
    );
    s.renderer.control().stop();
}

#[test]
fn convergence_at_four_samples() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(4))).unwrap();
    assert_eq!(converged(&s), RunState::Converged { samples: 4 });
    let frame = s.renderer.control().frame(&color()).unwrap();
    assert_eq!(frame.samples, 4);
    thread::sleep(Duration::from_millis(20));
    assert_eq!(
        s.renderer.control().frame(&color()).unwrap().generation,
        frame.generation
    );
}

#[test]
fn edit_restarts_image() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(3));

    s.scene.stage.attribute("/geo.doubleSided").unwrap().set(true).unwrap();
    s.scene.apply();
    s.renderer.update();
    assert_eq!(s.renderer.invalidation(), Invalidation::Restart);

    s.renderer.render(&request(Convergence::Never)).unwrap();
    assert_eq!(s.renderer.invalidation(), Invalidation::None);
    // The render retired the old sampling thread: its last frame is final.
    let before = control.frame(&color()).unwrap();
    assert!(before.samples >= 3);
    let after = next_frame(&s, &color(), before.generation);
    assert!(
        after.samples < before.samples,
        "{} then {}",
        before.samples,
        after.samples
    );
    control.stop();
}

#[test]
fn live_setting_keeps_samples() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(3));

    s.overrides.set("test:quality", Value::Int(4));
    s.renderer.update();
    assert_eq!(s.renderer.invalidation(), Invalidation::Continue);

    s.renderer.render(&request(Convergence::Never)).unwrap();
    let before = control.frame(&color()).unwrap();
    let after = next_frame(&s, &color(), before.generation);
    assert!(
        after.samples > before.samples,
        "{} then {}",
        before.samples,
        after.samples
    );
    control.stop();
}

#[test]
fn live_setting_restarts() {
    let s = setup(
        SETTINGS_SCENE,
        TestConfig {
            continue_on_edit: false,
            ..slow()
        },
    );
    s.renderer.render(&request(Convergence::Never)).unwrap();
    wait_for(&s.renderer.control(), samples_at_least(1));
    s.overrides.set("test:quality", Value::Int(4));
    s.renderer.update();
    assert_eq!(s.renderer.invalidation(), Invalidation::Restart);
    s.renderer.control().stop();
}

/// A continued render draws a sample of its own even when the kept samples
/// already meet its target.
#[test]
fn continued_render_samples() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(3));
    control.pause();
    let kept = control.state().samples().unwrap();

    s.overrides.set("test:quality", Value::Int(4));
    s.renderer.update();
    assert_eq!(s.renderer.invalidation(), Invalidation::Continue);
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    let state = wait_for(&control, |s| matches!(s, RunState::Converged { .. }));
    assert!(state.samples() > Some(kept), "{kept} kept, then {state:?}");
}

#[test]
fn create_only_setting() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.overrides.set("test:integrator", Value::Token(Token::new("bdpt")));
    s.renderer.update();
    assert_eq!(s.renderer.invalidation(), Invalidation::Recreate);
    assert_eq!(
        s.renderer.render(&RenderRequest::default()).unwrap_err(),
        RenderError::RecreateRequired
    );
}

/// A create-only setting edited on the stage, not through the overrides,
/// still needs the renderer recreated.
#[test]
fn create_only_stage_edit() {
    let config = TestConfig {
        create_only_settings: vec![Token::new("test:seed")],
        ..TestConfig::default()
    };
    let s = setup(SETTINGS_SCENE, config);
    s.renderer.render(&RenderRequest::default()).unwrap();
    s.scene
        .stage
        .attribute("/Render/settings.test:seed")
        .unwrap()
        .set(2)
        .unwrap();
    s.scene.stage_index.apply_pending_updates();
    s.renderer.update();
    assert_eq!(s.renderer.invalidation(), Invalidation::Recreate);
}

#[test]
fn stop_from_another_thread() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(2));
    let remote = control.clone();
    thread::spawn(move || remote.stop()).join().unwrap();
    let state = control.state();
    assert!(matches!(state, RunState::Stopped { .. }), "{state:?}");
    let frame = control.frame(&color()).unwrap();
    thread::sleep(Duration::from_millis(60));
    assert_eq!(control.frame(&color()).unwrap().generation, frame.generation);
    assert_eq!(control.state(), state);
}

#[test]
fn pause_and_resume() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(2));
    assert!(control.pause());
    let paused = |state: RunState| match state {
        RunState::Paused { samples } => samples,
        state => panic!("not paused: {state:?}"),
    };
    let at_pause = paused(control.state());
    // The sample under way may still land, however long it takes, but no
    // other sample does.
    let until = Instant::now() + Duration::from_millis(200);
    while Instant::now() < until {
        let samples = paused(control.state());
        assert!(samples <= at_pause + 1, "{samples} samples, paused at {at_pause}");
        thread::sleep(Duration::from_millis(5));
    }
    let samples = paused(control.state());
    assert!(control.resume());
    wait_for(&control, samples_at_least(samples + 1));
    control.stop();
}

#[test]
fn pause_unsupported() {
    let s = setup(SETTINGS_SCENE, TestConfig { pause: false, ..slow() });
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(1));
    assert!(!control.pause());
    assert!(matches!(control.state(), RunState::Rendering { .. }));
    control.stop();
}

#[test]
fn failure_keeps_reason() {
    let s = setup(
        SETTINGS_SCENE,
        TestConfig {
            fail_at_sample: Some(2),
            ..TestConfig::default()
        },
    );
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let state = converged(&s);
    let RunState::Failed { reason } = state else {
        panic!("not failed: {state:?}");
    };
    assert!(reason.contains("sample 2"), "{reason}");
    assert_eq!(s.renderer.control().frame(&color()).unwrap().samples, 1);
}

#[test]
fn a_crop() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    let crop = PixelRect {
        x: 2,
        y: 1,
        width: 3,
        height: 2,
    };
    s.renderer
        .render(&RenderRequest {
            products: vec![p("/Render/beauty")],
            crop: Some(crop),
            until: Convergence::Samples(1),
            ..RenderRequest::default()
        })
        .unwrap();
    converged(&s);
    let frame = s.renderer.control().frame(&color()).unwrap();
    assert_eq!(frame.data_window, crop);
    assert_eq!(frame.display_window, PixelRect::of_size(8, 4));
    assert_eq!(frame.read_pixels().unwrap().len(), 3 * 2 * 12);
}

#[test]
fn a_product_subset() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer
        .render(&RenderRequest {
            products: vec![p("/Render/aovs")],
            until: Convergence::Samples(1),
            ..RenderRequest::default()
        })
        .unwrap();
    converged(&s);
    let output = s.renderer.output();
    assert!(output.prim(&p("/Render/normal")).is_defined());
    assert!(!output.prim(&p("/Render/color")).is_defined());
    assert!(s.renderer.control().frame(&color()).is_none());
}

#[test]
fn unknown_product_no_camera() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    let err = s
        .renderer
        .render(&RenderRequest {
            products: vec![p("/Render/nope")],
            ..RenderRequest::default()
        })
        .unwrap_err();
    assert_eq!(err, RenderError::UnknownProduct(p("/Render/nope")));

    let s = setup(CAMERA_SCENE, TestConfig::default());
    assert_eq!(
        s.renderer.render(&RenderRequest::default()).unwrap_err(),
        RenderError::NoCamera
    );
    assert_eq!(s.renderer.control().state(), RunState::Idle);
}

#[test]
fn the_renderer_writes_products() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer
        .render(&RenderRequest {
            until: Convergence::Samples(2),
            writer: ProductWriter::Renderer,
            ..RenderRequest::default()
        })
        .unwrap();
    assert_eq!(converged(&s), RunState::Converged { samples: 2 });
    let beauty = s.scene.dir.path().join("beauty.raw");
    let bytes = fs::read(&beauty).unwrap();
    assert!(bytes.starts_with(b"RAWIMG01"));
    assert!(s.scene.dir.path().join("aovs.raw").exists());

    s.renderer.update();
    let data = s.renderer.output().prim(&p("/Render/beauty")).data.unwrap();
    let written = locate(&data, &Locator::parse("renderProductOutput/written"))
        .unwrap()
        .value()
        .unwrap();
    let written = written
        .try_as_asset_path()
        .expect("renderProductOutput/written is an asset path");
    assert_eq!(written.asset_path(), s.scene.file("beauty.raw"));
}

#[test]
fn host_writes_by_default() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(1))).unwrap();
    converged(&s);
    assert!(!s.scene.dir.path().join("beauty.raw").exists());
}

#[test]
fn an_unsupported_writer() {
    let s = setup(
        SETTINGS_SCENE,
        TestConfig {
            writes_products: false,
            ..TestConfig::default()
        },
    );
    let err = s
        .renderer
        .render(&RenderRequest {
            writer: ProductWriter::Renderer,
            ..RenderRequest::default()
        })
        .unwrap_err();
    assert_eq!(err, RenderError::Unsupported("product writing"));
    assert!(err.to_string().contains("product writing"));
}

#[test]
fn commands() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    assert_eq!(s.renderer.invoke(&Token::new("flushTextureCache"), None), Ok(()));
    assert_eq!(
        s.renderer.invoke(&Token::new("explode"), None),
        Err(RenderError::UnknownCommand(Token::new("explode")))
    );
}

#[test]
fn predictable_pixels() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    converged(&s);
    let first = s.renderer.control().frame(&color()).unwrap();
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    converged(&s);
    let second = s.renderer.control().frame(&color()).unwrap();
    assert!(second.generation > first.generation);
    assert_eq!(second.samples, 2);
    assert_eq!(first.read_pixels().unwrap(), second.read_pixels().unwrap());
}

#[test]
fn pixels_follow_the_scene() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    converged(&s);
    let before = s.renderer.control().frame(&color()).unwrap();
    s.scene.stage.attribute("/geo.doubleSided").unwrap().set(true).unwrap();
    s.scene.apply();
    s.renderer.update();
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    converged(&s);
    let after = s.renderer.control().frame(&color()).unwrap();
    assert_ne!(before.read_pixels().unwrap(), after.read_pixels().unwrap());
}

#[test]
fn output_follows_render() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(3))).unwrap();
    converged(&s);
    let output = s.renderer.output();
    let read = |path: &str, locator: &str| {
        locate(&output.prim(&p(path)).data.unwrap(), &Locator::parse(locator)).and_then(|d| d.value())
    };
    // Nothing reported before the owning thread polls.
    assert_eq!(read("/", "renderer/state"), Some(Value::Token(Token::new("idle"))));
    s.renderer.poll();
    assert_eq!(read("/", "renderer/state"), Some(Value::Token(Token::new("converged"))));
    assert_eq!(read("/", "renderer/samples"), Some(Value::Int(3)));
    assert_eq!(read("/Render/color", "renderBuffer/converged"), Some(Value::Bool(true)));
    let generation = s.renderer.control().frame(&color()).unwrap().generation as i64;
    assert_eq!(
        read("/Render/color", "renderBuffer/generation"),
        Some(Value::Int64(generation))
    );
}

/// A frame shows the view its render started with, not a later edit.
#[test]
fn camera_edited_mid_render() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Never)).unwrap();
    let control = s.renderer.control();
    wait_for(&control, samples_at_least(1));
    let before = control.frame(&color()).unwrap();
    let view = before.view.clone().unwrap();
    assert_eq!(view.camera, p("/cam"));
    // Unauthored: the schema's fallback, 50 tenths of a unit, as the index gives it.
    assert_eq!(view.focal_length, Some(5.0));

    s.scene
        .stage
        .prim("/cam")
        .unwrap()
        .create_attribute("focalLength", "float")
        .unwrap()
        .set(35.0f32)
        .unwrap();
    s.scene.apply();
    s.renderer.update();
    let later = next_frame(&s, &color(), before.generation);
    assert_eq!(later.view.as_deref(), Some(&*view), "the render's view, not the edit");

    s.renderer.render(&request(Convergence::Never)).unwrap();
    let restarted = wait_for(&control, samples_at_least(1));
    assert!(restarted.is_active());
    let mut frame = control.frame(&color()).unwrap();
    let deadline = Instant::now() + TIMEOUT;
    while frame.render == before.render {
        assert!(Instant::now() < deadline, "a frame of the new render");
        thread::sleep(Duration::from_millis(1));
        frame = control.frame(&color()).unwrap();
    }
    let focal = frame.view.as_ref().and_then(|v| v.focal_length).unwrap();
    assert!((focal - 3.5).abs() < 1e-6, "the next render reads the edit: {focal}");
    control.stop();
}

/// Each frame gives the index's time and the settings' colour space.
#[test]
fn frame_time_colour_space() {
    let text = SETTINGS_SCENE.replace(
        "int test:quality = 64",
        "int test:quality = 64\n        uniform token renderingColorSpace = \"acescg\"",
    );
    let s = setup(&text, TestConfig::default());
    s.scene.globals.set_current_frame(12.0);
    s.scene.apply();
    s.renderer.update();
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    converged(&s);
    let frame = s.renderer.control().frame(&color()).unwrap();
    let view = frame.view.as_ref().unwrap();
    assert_eq!(view.time, Some(12.0));
    assert_eq!(view.rendering_color_space.as_ref().map(|t| t.as_str()), Some("acescg"));
}

/// A stage with one mesh and a product of `color` and `primId` vars.
const IDS_SCENE: &str = r#"#usda 1.0
(
    renderSettingsPrimPath = "/Render/settings"
)
def Camera "cam"
{
}
def Xform "World"
{
    def Mesh "A"
    {
    }
}
def Scope "Render"
{
    def RenderSettings "settings"
    {
        rel camera = </cam>
        int2 resolution = (8, 4)
        rel products = [</Render/beauty>]
    }
    def RenderProduct "beauty"
    {
        rel orderedVars = [</Render/color>, </Render/ids>]
    }
    def RenderVar "color"
    {
        uniform string sourceName = "color"
    }
    def RenderVar "ids"
    {
        uniform token dataType = "int"
        uniform string sourceName = "primId"
    }
}
"#;

fn id_at(frame: &Frame, x: u32, y: u32) -> i32 {
    let at = ((y * frame.data_window.width + x) * 4) as usize;
    let pixels = frame.read_pixels().unwrap();
    i32::from_le_bytes(pixels[at..at + 4].try_into().unwrap())
}

/// A host picks from the identifier frame alone: the centre pixel names the
/// mesh, a background pixel nothing.
#[test]
fn pick_from_frame() {
    let s = setup(IDS_SCENE, TestConfig::default());
    assert!(
        s.renderer
            .capabilities()
            .aovs
            .iter()
            .any(|a| a.name.as_str() == "primId" && a.format == openusd_imaging::render::PixelFormat::I32)
    );
    s.renderer.render(&request(Convergence::Samples(2))).unwrap();
    converged(&s);
    let frame = s.renderer.control().frame(&p("/Render/ids")).unwrap();
    assert_eq!(frame.format, openusd_imaging::render::PixelFormat::I32);
    let table = frame.ids.clone().unwrap();
    assert_eq!(table.path(id_at(&frame, 4, 2)), Some(&p("/World/A")));
    // The background.
    let background = id_at(&frame, 0, 0);
    assert_eq!(table.path(background), None);
}

/// Every identifier a frame holds names a prim the terminal index holds.
#[test]
fn identifiers_name_scene_prims() {
    let text = IDS_SCENE.replace(
        "def Mesh \"A\"\n    {\n    }",
        "def Mesh \"A\"\n    {\n    }\n    def Mesh \"B\"\n    {\n    }\n    def Mesh \"C\"\n    {\n    }",
    );
    let s = setup(&text, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(1))).unwrap();
    converged(&s);
    let frame = s.renderer.control().frame(&p("/Render/ids")).unwrap();
    let table = frame.ids.clone().unwrap();
    assert_eq!(table.len(), 3);
    let mut seen = BTreeSet::new();
    for y in 0..frame.data_window.height {
        for x in 0..frame.data_window.width {
            let id = id_at(&frame, x, y);
            if let Some(path) = table.path(id) {
                assert!(s.scene.terminal.prim(path).data.is_some(), "{path} is in the index");
                seen.insert(path.clone());
            } else {
                assert_eq!(id, openusd_imaging::render::testing::BACKGROUND);
            }
        }
    }
    assert_eq!(seen.len(), 3, "every mesh shows");
}

/// The memory the renderer holds, read from another thread and from the
/// output index after a poll.
#[test]
fn memory_from_another_thread() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    let control = s.renderer.control();
    let stats = thread::spawn(move || control.stats()).join().unwrap();
    let host = stats.get(&Token::new("hostBytes")).cloned().unwrap();
    assert!(matches!(host, Value::Int64(bytes) if bytes > 0), "{host:?}");
    assert_eq!(stats.get(&Token::new("deviceBytes")), Some(&Value::Int64(0)));

    s.renderer.poll();
    let output = s.renderer.output();
    let root = output.prim(&sdf::Path::abs_root()).data.unwrap();
    let read = |key: &str| locate(&root, &Locator::new(["renderer", "stats", key])).and_then(|d| d.value());
    assert_eq!(read("hostBytes"), Some(host));
    assert_eq!(read("deviceBytes"), Some(Value::Int64(0)));
}

/// Every var refines while the render runs, not only at convergence, and a
/// pass's frames share its sample count.
#[test]
fn every_var_refines() {
    let s = setup(SETTINGS_SCENE, slow());
    s.renderer.render(&request(Convergence::Samples(8))).unwrap();
    let control = s.renderer.control();
    let (mut color_samples, mut depth_samples) = (Vec::new(), Vec::new());
    let deadline = Instant::now() + TIMEOUT;
    while depth_samples.iter().all(|&n| n < 2) {
        assert!(Instant::now() < deadline, "depth refines");
        if let Some(frame) = control.frame(&color()) {
            color_samples.push(frame.samples);
        }
        if let Some(frame) = control.frame(&p("/Render/depth")) {
            depth_samples.push(frame.samples);
        }
        thread::sleep(Duration::from_millis(1));
    }
    assert!(
        matches!(control.state(), RunState::Rendering { .. }),
        "depth had frames before convergence"
    );
    control.stop();
    let color_now = control.frame(&color()).unwrap().samples;
    for n in &depth_samples {
        assert!(*n <= color_now, "depth at {n} samples, color at {color_now}");
    }
    let last_depth = control.frame(&p("/Render/depth")).unwrap().samples;
    assert!(
        (color_now as i64 - last_depth as i64).abs() <= 1,
        "one pass apart at most once stopped: color {color_now}, depth {last_depth}"
    );
}

/// An update names its class: a host reads `unchanged` and `full` alike from
/// every renderer, and any other token as the renderer's own.
#[test]
fn update_names_class() {
    let s = setup(SETTINGS_SCENE, TestConfig::default());
    let class = || {
        s.renderer
            .control()
            .stats()
            .get(&Token::new(openusd_imaging::render::tokens::stats::UPDATE_CLASS))
            .cloned()
    };
    s.renderer.update();
    assert_eq!(class(), Some(Value::Token(Token::new("unchanged"))));
    s.scene.stage.attribute("/geo.doubleSided").unwrap().set(true).unwrap();
    s.scene.apply();
    s.renderer.update();
    assert_eq!(class(), Some(Value::Token(Token::new("restart"))));
}

/// The test renderer models no instances: an `instanceId` var holds -1 (not
/// instanced) everywhere and carries no table, never the meshes' `primId`s.
#[test]
fn instance_ids_not_instanced() {
    let scene = IDS_SCENE.replace(
        "rel orderedVars = [</Render/color>, </Render/ids>]",
        "rel orderedVars = [</Render/color>, </Render/ids>, </Render/inst>]",
    )
    .replace(
        "    def RenderVar \"ids\"",
        "    def RenderVar \"inst\"\n    {\n        uniform token dataType = \"int\"\n        uniform string sourceName = \"instanceId\"\n    }\n    def RenderVar \"ids\"",
    );
    let s = setup(&scene, TestConfig::default());
    s.renderer.render(&request(Convergence::Samples(1))).unwrap();
    converged(&s);
    let frame = s.renderer.control().frame(&p("/Render/inst")).unwrap();
    assert_eq!(frame.format, openusd_imaging::render::PixelFormat::I32);
    assert!(frame.ids.is_none(), "no table: nothing is instanced");
    let pixels = frame.read_pixels().unwrap();
    assert!(
        pixels.as_chunks::<4>().0.iter().all(|b| i32::from_le_bytes(*b) == -1),
        "every pixel is not instanced"
    );
}

/// A var two products share is rendered once, through one view: products
/// sharing it through different cameras are refused, never shown with the
/// other product's view.
#[test]
fn shared_var_views_refused() {
    let scene = SETTINGS_SCENE.replace(
        "rel orderedVars = </Render/normal>",
        "rel orderedVars = [</Render/normal>, </Render/color>]",
    );
    let s = setup(&scene, TestConfig::default());
    match s.renderer.render(&request(Convergence::Samples(1))) {
        Err(RenderError::InvalidRequest(reason)) => {
            assert!(reason.contains("/Render/color"), "{reason}");
            assert!(
                reason.contains("/Render/beauty") && reason.contains("/Render/aovs"),
                "{reason}"
            );
        }
        other => panic!("refused, got {other:?}"),
    }
}
