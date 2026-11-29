#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd::usd::TimeCode;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::{DataSource, locate};
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::scene_index::{Dirtied, SceneIndex};
use openusd_imaging::usd_imaging::StageSceneIndex;
use std::rc::Rc;

const SCENE: &str = r#"#usda 1.0
def Xform "world"
{
    def Mesh "moving"
    {
        float primvars:anim.timeSamples = {
            1: 10,
            2: 20,
            3: 30,
        }
    }
    def Mesh "still"
    {
        float primvars:anim = 5
    }
}
"#;

fn value_source(index: &StageSceneIndex, prim: &str) -> DataSource {
    let data = index.prim(&p(prim)).data.unwrap();
    locate(&data, &Locator::parse("primvars/anim/primvarValue")).unwrap()
}

fn setup() -> (common::TempDir, Rc<StageSceneIndex>) {
    let (dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    index.set_time(TimeCode::new(1.0));
    (dir, index)
}

#[test]
fn animated_prim_dirtied() {
    let (_dir, index) = setup();
    // Data sources flag themselves time-varying when built, as in Hydra.
    let moving = value_source(&index, "/world/moving");
    let still = value_source(&index, "/world/still");
    assert_eq!(moving.value(), Some(Value::Float(10.0)));
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_time(TimeCode::new(3.0));
    assert_eq!(
        recorder.take(),
        [Notice::Dirtied(Dirtied {
            path: p("/world/moving"),
            locators: LocatorSet::from(Locator::new(["primvars", "anim", "primvarValue"])),
        })]
    );
    assert_eq!(moving.value(), Some(Value::Float(30.0)));
    assert_eq!(still.value(), Some(Value::Float(5.0)));
}

#[test]
fn same_time_silent() {
    let (_dir, index) = setup();
    let _ = value_source(&index, "/world/moving");
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_time(TimeCode::new(1.0));
    assert!(recorder.take().is_empty());
}

#[test]
fn sample_times_bracket() {
    let (_dir, index) = setup();
    index.set_time(TimeCode::new(2.0));
    let moving = value_source(&index, "/world/moving");
    let sampled = moving.as_sampled().unwrap();
    assert_eq!(sampled.sample_times(-0.25, 0.25), Some(vec![-1.0, 0.0, 1.0]));
    assert_eq!(sampled.value(-1.0), Some(Value::Float(10.0)));
    assert_eq!(
        sampled.value(0.5),
        Some(Value::Float(25.0)),
        "interpolated between samples"
    );
    let still = value_source(&index, "/world/still");
    assert_eq!(
        still.as_sampled().unwrap().sample_times(-0.25, 0.25),
        None,
        "a uniform value"
    );
}

#[test]
fn sample_times_edge() {
    // Past the last sample, the interval's end stands in for the bracketing
    // sample it has none of (`UsdImagingDataSourceAttribute`).
    let (_dir, index) = setup();
    index.set_time(TimeCode::new(3.0));
    let moving = value_source(&index, "/world/moving");
    let sampled = moving.as_sampled().unwrap();
    assert_eq!(sampled.sample_times(-0.25, 0.25), Some(vec![-1.0, 0.0, 0.25]));
}

#[test]
fn resync_keeps_flags() {
    let (_dir, index) = setup();
    let _ = value_source(&index, "/world/moving");
    index.stage().unwrap().remove_prim("/world/moving").unwrap();
    index.apply_pending_updates();
    let recorder = RecordingObserver::on(index.as_ref());
    // As `UsdImagingStageSceneIndex`, which forgets its time-varying flags
    // only for a new stage.
    index.set_time(TimeCode::new(3.0));
    assert_eq!(
        recorder.take(),
        [Notice::Dirtied(Dirtied {
            path: p("/world/moving"),
            locators: LocatorSet::from(Locator::new(["primvars", "anim", "primvarValue"])),
        })]
    );
}

#[test]
fn replace_resets_time() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    index.set_time(TimeCode::new(2.0));
    let (_other_dir, other) = stage(SCENE);
    index.set_stage(other);
    assert!(index.time().is_earliest());
}

const SAMPLED_TOPOLOGY: &str = r#"#usda 1.0
def PointInstancer "scatter"
{
    rel prototypes = [</scatter/a>, </scatter/b>]
    int[] protoIndices.timeSamples = {
        0: [0, 1],
        10: [1, 1],
    }
    point3f[] positions = [(0, 0, 0), (1, 0, 0)]
    def Mesh "a"
    {
    }
    def Mesh "b"
    {
    }
}
"#;

/// The instance indices per prototype of `/scatter`.
fn instance_indices(index: &StageSceneIndex) -> Vec<Value> {
    let data = index.prim(&common::p("/scatter")).data.unwrap();
    let indices = locate(&data, &Locator::parse("instancerTopology/instanceIndices")).unwrap();
    let indices = indices.as_vector().unwrap();
    (0..indices.len())
        .map(|i| indices.get(i).unwrap().value().unwrap())
        .collect()
}

#[test]
fn new_index_time_zero() {
    let (_dir, usd) = stage(SAMPLED_TOPOLOGY);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    assert_eq!(index.time(), TimeCode::new(0.0));
    assert_eq!(
        instance_indices(&index),
        [Value::IntVec(vec![0]), Value::IntVec(vec![1])],
        "the samples at frame 0, not the (absent) default"
    );
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_time(TimeCode::new(0.0));
    assert!(recorder.take().is_empty(), "already at time 0");
    index.set_time(TimeCode::new(10.0));
    assert!(!recorder.take().is_empty());
    assert_eq!(
        instance_indices(&index),
        [Value::IntVec(vec![]), Value::IntVec(vec![0, 1])]
    );
}
