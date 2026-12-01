#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd::vt::Value;
use openusd_imaging::hd::collection::CollectionExpressionEvaluator;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

const SCENE: &str = r#"#usda 1.0
def Xform "world"
{
    def SphereLight "key" (
        prepend apiSchemas = ["CollectionAPI:lightLink", "CollectionAPI:shadowLink"]
    )
    {
        rel collection:lightLink:includes = </world/a>
        rel collection:lightLink:excludes = </world/a/b>
        bool collection:shadowLink:includeRoot = 1
    }
    def Xform "a"
    {
        def Xform "b"
        {
        }
        def Xform "c"
        {
        }
    }
}
"#;

#[test]
fn a_light_link_collection() {
    let (_dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let data = index.prim(&p("/world/key")).data.unwrap();
    let collections = locate(&data, &Locator::parse("collections")).unwrap();
    let mut names: Vec<String> = collections
        .as_container()
        .unwrap()
        .names()
        .iter()
        .map(ToString::to_string)
        .collect();
    names.sort();
    assert_eq!(names, ["lightLink", "shadowLink"]);
    let Some(Value::PathExpression(expression)) =
        locate(&data, &Locator::parse("collections/lightLink/membershipExpression")).and_then(|d| d.value())
    else {
        panic!("no expression");
    };
    // Judged over the scene index with Hydra's predicates, as light linking
    // judges it.
    let eval = CollectionExpressionEvaluator::new(&expression);
    assert!(eval.matches(index.as_ref(), &p("/world/a/c")));
    assert!(!eval.matches(index.as_ref(), &p("/world/a/b")));

    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .relationship("/world/key.collection:lightLink:excludes")
        .unwrap()
        .set_targets([p("/world/a/c")])
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices
            .iter()
            .any(|n| matches!(n, Notice::Dirtied(d) if d.locators.contains(&Locator::parse("collections/lightLink")))),
        "{notices:?}"
    );
}

#[test]
fn namespaced_instance_edit() {
    let (_dir, stage) = stage(
        r#"#usda 1.0
def Xform "world" (
    prepend apiSchemas = ["CollectionAPI:lighting:key"]
)
{
    rel collection:lighting:key:includes = </world/a>
    def Xform "a"
    {
    }
    def Xform "b"
    {
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let expression = Locator::new(["collections", "lighting:key", "membershipExpression"]);
    assert!(locate(&index.prim(&p("/world")).data.unwrap(), &expression).is_some());

    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .relationship("/world.collection:lighting:key:includes")
        .unwrap()
        .set_targets([p("/world/b")])
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    let entry = Locator::new(["collections", "lighting:key"]);
    assert!(
        notices
            .iter()
            .any(|n| matches!(n, Notice::Dirtied(d) if d.path == p("/world") && d.locators.contains(&entry))),
        "the whole instance name is matched: {notices:?}"
    );
}
