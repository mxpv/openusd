#![allow(clippy::unwrap_used)]

mod common;

use std::cell::{OnceCell, RefCell};
use std::ptr;
use std::rc::Rc;

use common::{Notice, RecordingObserver, stage};
use openusd::sdf;
use openusd::{usd, vt};
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::dependency_forwarding::DependencyForwardingSceneIndex;
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::scene_index::{Dirtied, RetainedSceneIndex, SceneIndexHandle};
use openusd_imaging::hd::scene_index_plugin::{InsertionOrder, RendererFilter, renderer_filters};
use openusd_imaging::hdsi::{LightLinkingSceneIndex, SceneGlobalsSceneIndex};
use openusd_imaging::usd_imaging::{StageSceneIndex, chain};

type Built = Rc<RefCell<Vec<&'static str>>>;

/// A filter recording its build and passing its input through.
fn recording(built: &Built, name: &'static str, phase: i32, order: InsertionOrder) -> RendererFilter {
    let built = built.clone();
    RendererFilter::new(phase, order, move |input: SceneIndexHandle| {
        built.borrow_mut().push(name);
        input
    })
}

#[test]
fn phase_then_order() {
    let built = Built::default();
    let input: SceneIndexHandle = RetainedSceneIndex::new();
    renderer_filters(
        input,
        &[],
        &[
            recording(&built, "dependency forwarding", 1000, InsertionOrder::AtEnd),
            recording(&built, "light linking", 4, InsertionOrder::AtStart),
            recording(&built, "fix", 0, InsertionOrder::AtEnd),
            recording(&built, "late in phase 4", 4, InsertionOrder::AtEnd),
            recording(&built, "early in phase 4", 4, InsertionOrder::AtStart),
        ],
    );
    assert_eq!(
        *built.borrow(),
        [
            "fix",
            "light linking",
            "early in phase 4",
            "late in phase 4",
            "dependency forwarding"
        ]
    );
}

#[test]
fn host_first_in_phase() {
    // `_ComputeOrderedEntriesFromRegistration`: the filters for every
    // renderer come first within a phase, whatever their insertion order.
    let built = Built::default();
    let input: SceneIndexHandle = RetainedSceneIndex::new();
    renderer_filters(
        input,
        &[
            recording(&built, "host late in 4", 4, InsertionOrder::AtEnd),
            recording(&built, "host in 10", 10, InsertionOrder::AtStart),
        ],
        &[
            recording(&built, "renderer early in 4", 4, InsertionOrder::AtStart),
            recording(&built, "renderer in 0", 0, InsertionOrder::AtEnd),
        ],
    );
    assert_eq!(
        *built.borrow(),
        ["renderer in 0", "host late in 4", "renderer early in 4", "host in 10"]
    );
}

const AUTHORED: &str = r#"#usda 1.0
(
    startTimeCode = 1001
    endTimeCode = 1050
    timeCodesPerSecond = 24
)
def Xform "world"
{
}
"#;

#[test]
fn scene_globals_for_host() {
    let (_dir, usd) = stage(AUTHORED);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let held: Rc<OnceCell<Rc<SceneGlobalsSceneIndex>>> = Rc::default();
    let slot = held.clone();
    let below_light_linking: Rc<RefCell<Option<SceneIndexHandle>>> = Rc::default();
    let seen = below_light_linking.clone();
    let terminal = renderer_filters(
        chain::standard(stage_index.clone()),
        // The scene globals the host sets, at phase 0 as `UsdImagingGLEngine`
        // registers them for every renderer.
        &[RendererFilter::new(0, InsertionOrder::AtStart, move |input| {
            let index = SceneGlobalsSceneIndex::new(input);
            assert!(slot.set(index.clone()).is_ok(), "built once");
            index as SceneIndexHandle
        })],
        &[
            RendererFilter::new(4, InsertionOrder::AtStart, move |input: SceneIndexHandle| {
                seen.replace(Some(input.clone()));
                LightLinkingSceneIndex::new(input) as SceneIndexHandle
            }),
            RendererFilter::new(1000, InsertionOrder::AtEnd, |input| {
                DependencyForwardingSceneIndex::new(input) as SceneIndexHandle
            }),
        ],
    );
    let globals = held.get().unwrap();
    // Light linking's input is the scene globals index, at phase 0.
    let input = below_light_linking.borrow().clone().unwrap();
    assert!(ptr::addr_eq(Rc::as_ptr(&input), Rc::as_ptr(globals)));

    // The host drives it; the terminal reads and notifies it.
    let recorder = RecordingObserver::on(terminal.as_ref());
    let time = usd::TimeCode::new(1001.0);
    stage_index.set_time(time);
    globals.set_current_frame(time.value());
    assert!(recorder.take().contains(&Notice::Dirtied(Dirtied {
        path: sdf::Path::abs_root(),
        locators: LocatorSet::from(Locator::new(["sceneGlobals", "currentFrame"])),
    })));
    let root = terminal.prim(&sdf::Path::abs_root()).data.unwrap();
    assert_eq!(
        locate(&root, &Locator::parse("sceneGlobals/currentFrame")).and_then(|d| d.value()),
        Some(vt::Value::Double(1001.0))
    );
}
