#![allow(clippy::unwrap_used)]

mod common;

use common::{p, stage};
use openusd::usd;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

const SCENE: &str = r#"#usda 1.0
def Camera "persp"
{
    float focalLength = 50
    float horizontalAperture = 36
    float verticalAperture = 24
    float horizontalApertureOffset = 2
    float2 clippingRange = (0.1, 1000)
    float4[] clippingPlanes = [(0, 0, 1, 5)]
    float fStop = 2.8
    float focusDistance = 300
    double shutter:open = -0.25
    double shutter:close = 0.25
    float exposure = 1
    float exposure:time = 0.5
    float exposure:iso = 200
    float exposure:fStop = 2
    float exposure:responsivity = 1
}
def Camera "ortho"
{
    token projection = "orthographic"
    float horizontalAperture = 100
}
"#;

const PLAIN: &[(&str, &str)] = &[
    ("projection", "projection"),
    ("clippingRange", "clippingRange"),
    ("fStop", "fStop"),
    ("focusDistance", "focusDistance"),
    ("shutterOpen", "shutter:open"),
    ("shutterClose", "shutter:close"),
    ("exposure", "exposure"),
    ("exposureTime", "exposure:time"),
    ("exposureIso", "exposure:iso"),
    ("exposureFStop", "exposure:fStop"),
    ("exposureResponsivity", "exposure:responsivity"),
];

const SCALED: &[&str] = &[
    "focalLength",
    "horizontalAperture",
    "verticalAperture",
    "horizontalApertureOffset",
    "verticalApertureOffset",
];

fn read(index: &StageSceneIndex, path: &str, member: &str) -> Option<Value> {
    let data = index.prim(&p(path)).data.unwrap();
    locate(&data, &Locator::new(["camera", member])).and_then(|d| d.value())
}

#[test]
fn lens_and_shutter() {
    let (_dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    assert_eq!(index.prim(&p("/persp")).ty, "camera");
    assert_eq!(read(&index, "/persp", "focalLength"), Some(Value::Float(5.0)));
    assert!(matches!(read(&index, "/persp", "horizontalAperture"), Some(Value::Float(f)) if (f - 3.6).abs() < 1e-6));
    assert_eq!(read(&index, "/persp", "shutterOpen"), Some(Value::Double(-0.25)));
    assert_eq!(read(&index, "/persp", "shutterClose"), Some(Value::Double(0.25)));
    // (0.5 * 200 * 2^1 * 1) / (100 * 2 * 2) = 0.5
    assert_eq!(read(&index, "/persp", "linearExposureScale"), Some(Value::Float(0.5)));
    assert!(
        matches!(read(&index, "/persp", "clippingPlanes"), Some(Value::Vec4dVec(v)) if v.len() == 1 && v[0].w == 5.0)
    );
}

#[test]
fn cameras_match_openusd() {
    let (_dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage.clone());
    for path in ["/persp", "/ortho"] {
        for (member, usd) in PLAIN {
            let expected = stage
                .attribute(format!("{path}.{usd}").as_str())
                .unwrap()
                .get::<Value>()
                .unwrap();
            assert_eq!(read(&index, path, member), expected, "{path} {member}");
        }
        for member in SCALED {
            let Some(Value::Float(usd)) = stage
                .attribute(format!("{path}.{member}").as_str())
                .unwrap()
                .get::<Value>()
                .unwrap()
            else {
                panic!("{path}.{member}");
            };
            let Some(Value::Float(got)) = read(&index, path, member) else {
                panic!()
            };
            assert!((got - usd * 0.1).abs() < 1e-5, "{path} {member}: {got} vs {usd}");
        }
    }
    assert_eq!(
        read(&index, "/ortho", "projection"),
        Some(Value::Token("orthographic".into()))
    );
}

#[test]
fn exposure_sample_times() {
    let (_dir, stage) = stage(
        r#"#usda 1.0
def Camera "cam"
{
    float exposure.timeSamples = {
        1: 0,
        3: 2,
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    index.set_time(usd::TimeCode::new(2.0));
    let data = index.prim(&p("/cam")).data.unwrap();
    let source = locate(&data, &Locator::parse("camera/linearExposureScale")).unwrap();
    let sampled = source.as_sampled().unwrap();
    assert_eq!(sampled.sample_times(0.0, 0.5), Some(vec![-1.0, 1.0]));
    // 2^1 at the index's time, 2^2 one frame later.
    assert_eq!(sampled.value(0.0), Some(Value::Float(2.0)));
    assert_eq!(sampled.value(1.0), Some(Value::Float(4.0)));
}

#[test]
fn exposure_merged_samples() {
    let (_dir, stage) = stage(
        r#"#usda 1.0
def Camera "cam"
{
    float exposure.timeSamples = {
        1: 0,
        3: 2,
    }
    float exposure:time.timeSamples = {
        0: 1,
        4: 2,
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    index.set_time(usd::TimeCode::new(2.0));
    let data = index.prim(&p("/cam")).data.unwrap();
    let source = locate(&data, &Locator::parse("camera/linearExposureScale")).unwrap();
    // The inputs' samples (-2, -1, 1, 2) merged, then bracketed to the
    // shutter as one input's would be.
    assert_eq!(
        source.as_sampled().unwrap().sample_times(0.0, 0.5),
        Some(vec![-1.0, 1.0])
    );
}

#[test]
fn camera_container() {
    use common::{Notice, RecordingObserver};
    use openusd::tf::Token;

    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    let data = index.prim(&p("/persp")).data.unwrap();
    let camera = locate(&data, &Locator::parse("camera")).unwrap();
    let names = camera.as_container().unwrap().names();
    assert!(names.contains(&Token::from("shutter:open")), "USD names: {names:?}");
    assert!(names.contains(&Token::from("stereoRole")));
    assert!(!names.contains(&Token::from("shutterOpen")));
    let read = |l: &str| locate(&data, &Locator::parse(l)).and_then(|d| d.value());
    assert_eq!(read("camera/shutterOpen"), Some(Value::Double(-0.25)));
    assert_eq!(read("camera/shutter:open"), Some(Value::Double(-0.25)));
    assert_eq!(read("camera/stereoRole"), Some(Value::Token("mono".into())));

    let recorder = RecordingObserver::on(index.as_ref());
    usd.attribute("/persp.stereoRole")
        .unwrap()
        .set(Token::from("left"))
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices
            .iter()
            .any(|n| matches!(n, Notice::Dirtied(d) if d.locators.contains(&Locator::parse("camera/stereoRole")))),
        "{notices:?}"
    );
}
