#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd::gf;
use openusd::tf;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::ContainerHandle;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::hd::schema::{ExtentSchema, PurposeSchema, VisibilitySchema};
use openusd_imaging::usd_imaging::StageSceneIndex;
use std::rc::Rc;

const SCENE: &str = r#"#usda 1.0
def Xform "world"
{
    def Mesh "hidden"
    {
        token visibility = "invisible"
    }
    def Mesh "shown"
    {
        token visibility = "inherited"
    }
    def Mesh "plain"
    {
        float3[] extent = [(-1, -2, -3), (1, 2, 3)]
    }
    def Mesh "proxy"
    {
        uniform token purpose = "proxy"
    }
    def Mesh "default"
    {
        uniform token purpose = "default"
    }
}
"#;

fn setup() -> (common::TempDir, Rc<StageSceneIndex>) {
    let (dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    (dir, index)
}

fn data(index: &StageSceneIndex, path: &str) -> ContainerHandle {
    index.prim(&p(path)).data.unwrap()
}

#[test]
fn visibility() {
    let (_dir, index) = setup();
    assert_eq!(
        VisibilitySchema::get(&data(&index, "/world/hidden"))
            .unwrap()
            .visibility(),
        Some(false)
    );
    let shown = VisibilitySchema::get(&data(&index, "/world/shown")).unwrap();
    assert_eq!(shown.visibility(), None, "inherited is no opinion");
    assert!(
        VisibilitySchema::get(&data(&index, "/world/plain")).is_none(),
        "unauthored"
    );
}

#[test]
fn purpose() {
    let (_dir, index) = setup();
    let proxy = PurposeSchema::get(&data(&index, "/world/proxy")).unwrap();
    assert_eq!(proxy.purpose(), Some(tf::Token::from("proxy")));
    assert_eq!(proxy.inheritable(), Some(true));
    let default = PurposeSchema::get(&data(&index, "/world/default")).unwrap();
    assert_eq!(
        default.purpose(),
        Some(tf::Token::from("geometry")),
        "default maps to geometry"
    );
    assert!(
        PurposeSchema::get(&data(&index, "/world/plain")).is_none(),
        "an unauthored default"
    );
}

#[test]
fn extent() {
    let (_dir, index) = setup();
    let extent = ExtentSchema::get(&data(&index, "/world/plain")).unwrap();
    assert_eq!(
        extent.min(),
        Some(gf::Vec3d {
            x: -1.0,
            y: -2.0,
            z: -3.0
        })
    );
    assert_eq!(extent.max(), Some(gf::Vec3d { x: 1.0, y: 2.0, z: 3.0 }));
    assert!(ExtentSchema::get(&data(&index, "/world/hidden")).is_none());
}

#[test]
fn edits_dirty_their_schema() {
    let (_dir, index) = setup();
    let stage = index.stage().unwrap();
    let recorder = RecordingObserver::on(index.as_ref());
    stage
        .attribute("/world/shown.visibility")
        .unwrap()
        .set(tf::Token::from("invisible"))
        .unwrap();
    stage
        .attribute("/world/proxy.purpose")
        .unwrap()
        .set(tf::Token::from("render"))
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(notices.iter().any(|n| matches!(n, Notice::Dirtied(d) if d.path == p("/world/shown") && d.locators.contains(&Locator::parse("visibility")))), "{notices:?}");
    assert!(notices.iter().any(|n| matches!(n, Notice::Dirtied(d) if d.path == p("/world/proxy") && d.locators.contains(&Locator::parse("purpose")))), "{notices:?}");
    assert_eq!(
        VisibilitySchema::get(&data(&index, "/world/shown"))
            .unwrap()
            .visibility(),
        Some(false)
    );
}

#[test]
fn names_as_usd_imaging() {
    let (_dir, usd) = common::stage(
        r#"#usda 1.0
def Xform "group"
{
    def Mesh "geo"
    {
    }
}
def Shader "shader"
{
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let names = |path: &str| index.prim(&common::p(path)).data.unwrap().names();
    let group = names("/group");
    assert!(
        group.contains(&tf::Token::from("visibility")),
        "every Imageable: {group:?}"
    );
    assert!(!group.contains(&tf::Token::from("extent")), "not Boundable");
    assert!(!group.contains(&tf::Token::from("purpose")), "default purpose");
    let geo = names("/group/geo");
    assert!(geo.contains(&tf::Token::from("extent")), "every Boundable: {geo:?}");
    let data = index.prim(&common::p("/group/geo")).data.unwrap();
    assert!(locate(&data, &Locator::parse("extent")).is_none(), "unauthored");
    assert!(locate(&data, &Locator::parse("visibility")).is_none(), "unauthored");
    let shader = names("/shader");
    assert!(!shader.contains(&tf::Token::from("visibility")), "not Imageable");
}

#[test]
fn extents_hint_per_purpose() {
    // One extent per pair of corners, by purpose in
    // `GetOrderedPurposeTokens` order (`UsdImagingDataSourceExtentsHint`),
    // on a prim that is no Boundable.
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "model" (
    kind = "component"
)
{
    float3[] extentsHint = [(0, 0, 0), (1, 1, 1), (-1, -1, -1), (2, 2, 2)]
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let data = index.prim(&p("/model")).data.unwrap();
    assert!(data.names().contains(&tf::Token::from("extentsHint")));
    let hint = locate(&data, &Locator::parse("extentsHint")).unwrap();
    let names: Vec<String> = hint
        .as_container()
        .unwrap()
        .names()
        .iter()
        .map(ToString::to_string)
        .collect();
    assert_eq!(names, ["geometry", "render"]);
    let corner = |locator: &str| locate(&data, &Locator::parse(locator)).and_then(|d| d.value());
    let v = |x| Value::Vec3d(gf::Vec3d { x, y: x, z: x });
    assert_eq!(corner("extentsHint/geometry/max"), Some(v(1.0)));
    assert_eq!(corner("extentsHint/render/min"), Some(v(-1.0)));
}
