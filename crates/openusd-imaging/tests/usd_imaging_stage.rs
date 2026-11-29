#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{TempDir, open_masked, p, stage};
use openusd::sdf;
use openusd::tf::Token;
use openusd_imaging::hd::scene_index::{Added, Removed, SceneIndex};
use openusd_imaging::usd_imaging::StageSceneIndex;

const SCENE: &str = r#"#usda 1.0
def Xform "world"
{
    def Mesh "geo"
    {
    }
    def Points "pts"
    {
    }
}
"#;

fn added(path: &str, ty: &str) -> Notice {
    Notice::Added(Added {
        path: p(path),
        ty: Token::from(ty),
    })
}

#[test]
fn set_stage_adds() {
    let (_dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(stage);
    assert_eq!(
        recorder.take(),
        [
            added("/", ""),
            added("/world", ""),
            added("/world/geo", "mesh"),
            added("/world/pts", "points")
        ]
    );
    assert_eq!(index.prim(&p("/world/geo")).ty, "mesh");
    assert!(index.prim(&p("/world")).is_defined());
    assert!(!index.prim(&p("/world/nothing")).is_defined());
    assert_eq!(index.children(&p("/world")), [p("/world/geo"), p("/world/pts")]);
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/world")]);
    assert!(index.prim(&sdf::Path::abs_root()).is_defined());
}

#[test]
fn replace_removes_first() {
    let (_a, first) = stage(SCENE);
    let (_b, second) = stage("#usda 1.0\ndef Mesh \"other\"\n{\n}\n");
    let index = StageSceneIndex::new();
    index.set_stage(first);
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(second);
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed {
                path: sdf::Path::abs_root()
            }),
            added("/", ""),
            added("/other", "mesh")
        ]
    );
    assert!(!index.prim(&p("/world/geo")).is_defined());
}

#[test]
fn set_inside_edit() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    // Inside an edit of its layers the stage refuses the index's sink, and
    // reads nothing.
    usd.root_layer()
        .edit(|_| {
            index.set_stage(usd.clone());
            Ok(())
        })
        .unwrap();
    assert_eq!(recorder.take(), [added("/", "")]);
    usd.remove_prim("/world/pts").unwrap();
    index.apply_pending_updates();
    // The edits made without the sink are unknown: every prim is added again.
    assert_eq!(
        recorder.take(),
        [added("/", ""), added("/world", ""), added("/world/geo", "mesh")]
    );
    assert_eq!(index.children(&p("/world")), [p("/world/geo")]);
    usd.remove_prim("/world/geo").unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), [Notice::Removed(Removed { path: p("/world/geo") })]);
}

#[test]
fn replaced_inside_edit() {
    let (_a, first) = stage(SCENE);
    let (_b, second) = stage("#usda 1.0\ndef Mesh \"other\"\n{\n}\n");
    let index = StageSceneIndex::new();
    index.set_stage(first.clone());
    // Inside an edit of its layers the first stage keeps the index's sink.
    first
        .root_layer()
        .edit(|_| {
            index.set_stage(second.clone());
            Ok(())
        })
        .unwrap();
    let recorder = RecordingObserver::on(index.as_ref());
    first.remove_prim("/world/pts").unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), []);
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/other")]);
}

#[test]
fn masked_stage() {
    let dir = TempDir::new().unwrap();
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Mesh \"a\"\n    {\n        def Xform \"inner\"\n        {\n        }\n    }\n    def Mesh \"b\"\n    {\n    }\n}\n",
    );
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(open_masked(&root, &["/world/a"]));
    assert_eq!(
        recorder.take(),
        [
            added("/", ""),
            added("/world", ""),
            added("/world/a", "mesh"),
            added("/world/a/inner", "")
        ]
    );
    assert!(!index.prim(&p("/world/b")).is_defined());
}

#[test]
fn inactive_abstract_hidden() {
    let (_dir, stage) = stage(
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Mesh \"off\" (\n        active = false\n    )\n    {\n    }\n}\nclass Xform \"_class\"\n{\n}\nover \"undefined\"\n{\n    def Mesh \"pebble\"\n    {\n    }\n}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    assert!(!index.prim(&p("/world/off")).is_defined());
    assert!(!index.prim(&p("/_class")).is_defined());
    // Overs are exposed, as UsdImaging's traversal does not require a
    // defining specifier.
    assert!(index.prim(&p("/undefined")).is_defined());
    assert_eq!(index.prim(&p("/undefined/pebble")).ty, "mesh");
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/world"), p("/undefined")]);
}

#[test]
fn instance_contents_are_hidden() {
    let (_dir, stage) = stage(
        "#usda 1.0\ndef Xform \"asset\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\ndef Xform \"inst\" (\n    instanceable = true\n    references = </asset>\n)\n{\n}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    assert!(index.prim(&p("/inst")).is_defined());
    assert!(!index.prim(&p("/inst/geo")).is_defined());
    assert!(index.children(&p("/inst")).is_empty());
}

#[test]
fn unloaded_prims_included() {
    let dir = TempDir::new().unwrap();
    dir.write("element.usda", "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"elem\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let open_unloaded = || {
        common::stage_builder()
            .load(openusd::usd::InitialLoadSet::LoadNone)
            .open(root.to_str().unwrap())
            .unwrap()
    };
    let loaded_only = StageSceneIndex::new();
    loaded_only.set_stage(open_unloaded());
    assert!(!loaded_only.prim(&p("/world/elem")).is_defined());

    let with_unloaded = StageSceneIndex::new();
    with_unloaded.set_include_unloaded_prims(true);
    with_unloaded.set_stage(open_unloaded());
    assert!(with_unloaded.prim(&p("/world/elem")).is_defined());
    assert!(!with_unloaded.prim(&p("/world/elem/geo")).is_defined());
    assert!(with_unloaded.children(&p("/world/elem")).is_empty());
}

#[test]
fn load_leaves_siblings() {
    let dir = TempDir::new().unwrap();
    dir.write("element.usda", "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"a\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n    def Xform \"b\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let usd = common::stage_builder()
        .load(openusd::usd::InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())
        .unwrap();
    let index = StageSceneIndex::new();
    index.set_include_unloaded_prims(true);
    index.set_stage(usd.clone());
    let recorder = RecordingObserver::on(index.as_ref());
    usd.load("/world/a", openusd::usd::LoadPolicy::WithDescendants).unwrap();
    index.apply_pending_updates();
    // The loaded prim is resynced with its subtree, as USD names it alone.
    // `/world`, which openusd reports recomposed in place (its loaded state
    // flipped, with no payload of its own), is not notified, nor is
    // `/world/b`.
    assert_eq!(recorder.take(), [added("/world/a", ""), added("/world/a/geo", "mesh")]);
}

#[test]
fn load_adds_parent_once() {
    let dir = TempDir::new().unwrap();
    dir.write("element.usda", "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"a\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let usd = common::stage_builder()
        .load(openusd::usd::InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())
        .unwrap();
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(usd.clone());
    // Unloaded prims excluded: `/world`, which has no payload, is loaded and
    // added with the stage; its unloaded child is not.
    assert_eq!(recorder.take(), [added("/", ""), added("/world", "")]);
    usd.load("/world/a", openusd::usd::LoadPolicy::WithDescendants).unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), [added("/world/a", ""), added("/world/a/geo", "mesh")]);
    assert_eq!(index.children(&p("/world")), [p("/world/a")]);
}
