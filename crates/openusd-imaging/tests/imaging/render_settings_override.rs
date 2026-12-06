//! Settings overrides as a filter, through `chain::create_renderer`.

use crate::common;

use std::cell::RefCell;
use std::rc::Rc;

use common::control::{SETTINGS_SCENE, Scene};
use common::p;
use common::{Notice, RecordingObserver};
use openusd::sdf;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::renderer::create_renderer;
use openusd_imaging::hd::renderer::{Renderer, RendererPlugin, Unsupported};
use openusd_imaging::hd::scene_index::{SceneIndex, SceneIndexHandle};
use openusd_imaging::hd::scene_index_plugin::{InsertionOrder, RendererFilter};
use openusd_imaging::hd::schema::RendererCreateArgsSchema;
use openusd_imaging::hdsi::SceneGlobalsSceneIndex;
use openusd_imaging::render::SettingsOverrideSceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

struct Inert;

impl Renderer for Inert {
    fn update(&self) {}
}

/// A plugin offering the override filter.
struct Plugin(Rc<RefCell<Option<Rc<SettingsOverrideSceneIndex>>>>);

impl RendererPlugin for Plugin {
    type Renderer = Inert;

    fn is_supported(&self, _: &RendererCreateArgsSchema) -> Result<(), Unsupported> {
        Ok(())
    }

    fn renderer_filters(&self) -> Vec<RendererFilter> {
        let slot = self.0.clone();
        vec![RendererFilter::new(0, InsertionOrder::AtEnd, move |input| {
            let index = SettingsOverrideSceneIndex::new(input);
            *slot.borrow_mut() = Some(index.clone());
            index as SceneIndexHandle
        })]
    }

    fn create_renderer(&self, _: SceneIndexHandle, _: &RendererCreateArgsSchema) -> Option<Inert> {
        Some(Inert)
    }
}

struct Setup {
    _scene: Scene,
    terminal: SceneIndexHandle,
    overrides: Rc<SettingsOverrideSceneIndex>,
    globals: Rc<SceneGlobalsSceneIndex>,
}

fn setup() -> Setup {
    let scene = Scene::new(SETTINGS_SCENE);
    let input: Rc<StageSceneIndex> = scene.stage_index.clone();
    let globals_slot: Rc<RefCell<Option<Rc<SceneGlobalsSceneIndex>>>> = Rc::default();
    let host = {
        let slot = globals_slot.clone();
        vec![RendererFilter::new(0, InsertionOrder::AtStart, move |input| {
            let index = SceneGlobalsSceneIndex::new(input);
            *slot.borrow_mut() = Some(index.clone());
            index as SceneIndexHandle
        })]
    };
    let slot: Rc<RefCell<Option<Rc<SettingsOverrideSceneIndex>>>> = Rc::default();
    let created = create_renderer(&host, &Plugin(slot.clone()), &RendererCreateArgsSchema::empty()).unwrap();
    created.merging.add_input_scene(
        openusd_imaging::usd_imaging::chain::standard(input),
        sdf::Path::abs_root(),
    );
    let overrides = slot.borrow().clone().unwrap();
    let globals = globals_slot.borrow().clone().unwrap();
    Setup {
        _scene: scene,
        terminal: created.terminal,
        overrides,
        globals,
    }
}

fn setting(terminal: &dyn SceneIndex, settings: &str, key: &str) -> Option<Value> {
    let data = terminal.prim(&p(settings)).data?;
    locate(&data, &Locator::new(["renderSettings", "namespacedSettings", key]))?.value()
}

fn dirt(notices: Vec<Notice>) -> Vec<(String, LocatorSet)> {
    notices
        .into_iter()
        .filter_map(|n| match n {
            Notice::Dirtied(d) => Some((d.path.as_str().to_string(), d.locators)),
            _ => None,
        })
        .collect()
}

fn key(name: &str) -> LocatorSet {
    LocatorSet::from(Locator::new(["renderSettings", "namespacedSettings", name]))
}

#[test]
fn override_over_authored() {
    let s = setup();
    assert_eq!(
        setting(&*s.terminal, "/Render/settings", "test:quality"),
        Some(Value::Int(64))
    );
    s.overrides.set("test:quality", Value::Int(4));
    assert_eq!(
        setting(&*s.terminal, "/Render/settings", "test:quality"),
        Some(Value::Int(4))
    );
    assert_eq!(
        setting(&*s.terminal, "/Render/settings", "test:seed"),
        Some(Value::Int(1))
    );
}

/// Data held from before an override, as a caching filter holds it, answers
/// with the override and again with the authored value once it is cleared.
#[test]
fn held_data_answers_override() {
    let s = setup();
    let held = s.overrides.prim(&p("/Render/settings")).data.unwrap();
    let read = || {
        locate(
            &held,
            &Locator::new(["renderSettings", "namespacedSettings", "test:quality"]),
        )?
        .value()
    };
    s.overrides.set("test:quality", Value::Int(4));
    assert_eq!(read(), Some(Value::Int(4)));
    s.overrides.clear("test:quality");
    assert_eq!(read(), Some(Value::Int(64)));
}

#[test]
fn change_dirties_its_key() {
    let s = setup();
    s.overrides.set("test:quality", Value::Int(4));
    let recorder = RecordingObserver::on(&*s.terminal);
    s.overrides.set("test:quality", Value::Int(8));
    assert_eq!(
        dirt(recorder.take()),
        vec![("/Render/settings".to_string(), key("test:quality"))]
    );
}

#[test]
fn clearing_restores_authored() {
    let s = setup();
    s.overrides.set("test:quality", Value::Int(4));
    let recorder = RecordingObserver::on(&*s.terminal);
    s.overrides.clear("test:quality");
    assert_eq!(
        setting(&*s.terminal, "/Render/settings", "test:quality"),
        Some(Value::Int(64))
    );
    assert_eq!(
        dirt(recorder.take()),
        vec![("/Render/settings".to_string(), key("test:quality"))]
    );
}

#[test]
fn same_value_silent() {
    let s = setup();
    s.overrides.set("test:quality", Value::Int(4));
    let recorder = RecordingObserver::on(&*s.terminal);
    s.overrides.set("test:quality", Value::Int(4));
    assert!(recorder.take().is_empty());
}

#[test]
fn moving_settings_dirties_both() {
    let s = setup();
    s.overrides.set("test:quality", Value::Int(4));
    let recorder = RecordingObserver::on(&*s.terminal);
    s.globals.set_active_render_settings(p("/Render/other"));
    let dirt = dirt(recorder.take());
    assert!(
        dirt.contains(&("/Render/settings".to_string(), key("test:quality"))),
        "{dirt:?}"
    );
    assert!(
        dirt.contains(&("/Render/other".to_string(), key("test:quality"))),
        "{dirt:?}"
    );
    // The old target reads its authored value again.
    assert_eq!(
        setting(&*s.terminal, "/Render/settings", "test:quality"),
        Some(Value::Int(64))
    );
}

#[test]
fn an_explicit_target() {
    let s = setup();
    s.overrides.target(Some(p("/Render/settings")));
    s.globals.set_active_render_settings(p("/Render/other"));
    s.overrides.set("test:quality", Value::Int(2));
    assert_eq!(
        setting(&*s.terminal, "/Render/settings", "test:quality"),
        Some(Value::Int(2))
    );
}
