#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd::{sdf, tf, usd, vt};
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::scene_index::{Added, Dirtied, Removed, SceneIndex};
use openusd_imaging::usd_imaging::StageSceneIndex;
use std::rc::Rc;

const SCENE: &str = r#"#usda 1.0
def Xform "world"
{
    def Mesh "geo"
    {
        int primvars:myRenderer:rayMask = 6
        int primvars:myRenderer:other = 1
    }
    def Mesh "cam"
    {
        int primvars:myRenderer:rayMask = 2
    }
    def Mesh "off" (
        active = false
    )
    {
        int primvars:myRenderer:rayMask = 2
    }
}
"#;

fn setup() -> (common::TempDir, Rc<StageSceneIndex>, Rc<RecordingObserver>) {
    let (dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let recorder = RecordingObserver::on(index.as_ref());
    (dir, index, recorder)
}

fn set_int(index: &StageSceneIndex, attr: &str, value: i32) {
    index.stage().unwrap().attribute(attr).unwrap().set(value).unwrap();
}

/// The `primvars/<name>` locators of `names`.
fn attrs(names: &[&str]) -> LocatorSet {
    names.iter().map(|n| Locator::new(["primvars", n])).collect()
}

#[test]
fn nothing_until_applied() {
    let (_dir, index, recorder) = setup();
    set_int(&index, "/world/geo.primvars:myRenderer:rayMask", 7);
    assert!(recorder.take().is_empty());
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [Notice::Dirtied(Dirtied {
            path: p("/world/geo"),
            locators: attrs(&["myRenderer:rayMask"])
        })]
    );
    index.apply_pending_updates();
    assert!(recorder.take().is_empty(), "applying twice notifies once");
}

#[test]
fn define_and_remove() {
    let (_dir, index, recorder) = setup();
    let stage = index.stage().unwrap();
    stage.define_typed_prim("/world/new", "Sphere").unwrap();
    stage.remove_prim("/world/cam").unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.contains(&Notice::Removed(Removed { path: p("/world/cam") })),
        "{notices:?}"
    );
    assert!(
        notices.contains(&Notice::Added(Added {
            path: p("/world/new"),
            ty: tf::Token::from("sphere")
        })),
        "{notices:?}"
    );
    assert!(
        !notices
            .iter()
            .any(|n| matches!(n, Notice::Removed(r) if r.path == p("/world/new"))),
        "a new prim is added, not removed and re-added: {notices:?}"
    );
    assert!(!index.prim(&p("/world/cam")).is_defined());
    assert_eq!(index.prim(&p("/world/new")).ty, "sphere");
}

#[test]
fn retyped_resynced() {
    // USD notifies a `typeName` edit as a resync, and UsdImaging re-adds the
    // prim as its new type (checked against USD 26.08).
    let (_dir, index, recorder) = setup();
    index
        .stage()
        .unwrap()
        .define_typed_prim("/world/geo", "Sphere")
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [Notice::Added(Added {
            path: p("/world/geo"),
            ty: tf::Token::from("sphere")
        })]
    );
    assert_eq!(index.prim(&p("/world/geo")).ty, "sphere");
}

#[test]
fn typed_over_removed() {
    // Removing the `over` that alone types a prim a weaker layer defines
    // resyncs the prim, which is re-added untyped.
    let dir = common::TempDir::new().unwrap();
    dir.write("base.usda", "#usda 1.0\ndef \"mat\" {}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\n(\n    subLayers = [@./base.usda@]\n)\nover Mesh \"mat\" {}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(common::open(&root));
    let recorder = RecordingObserver::on(index.as_ref());
    assert_eq!(index.prim(&p("/mat")).ty, "mesh");
    let stage = index.stage().unwrap();
    let layer = stage.root_layer().identifier().to_owned();
    stage
        .edit_layer(&layer, |e| {
            e.remove_spec(&p("/mat"))?;
            Ok(())
        })
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [Notice::Added(Added {
            path: p("/mat"),
            ty: tf::Token::default()
        })]
    );
    assert_eq!(index.prim(&p("/mat")).ty, "");
}

#[test]
fn several_edits_one_application() {
    let (_dir, index, recorder) = setup();
    set_int(&index, "/world/geo.primvars:myRenderer:rayMask", 7);
    set_int(&index, "/world/geo.primvars:myRenderer:other", 2);
    set_int(&index, "/world/cam.primvars:myRenderer:rayMask", 3);
    index.apply_pending_updates();
    let mut notices = recorder.take();
    notices.sort_by_key(|n| format!("{n:?}"));
    assert_eq!(
        notices,
        [
            Notice::Dirtied(Dirtied {
                path: p("/world/cam"),
                locators: attrs(&["myRenderer:rayMask"])
            }),
            Notice::Dirtied(Dirtied {
                path: p("/world/geo"),
                locators: attrs(&["myRenderer:other", "myRenderer:rayMask"])
            }),
        ]
    );
}

#[test]
fn resync_then_update() {
    // `UsdImagingStageSceneIndex::ApplyPendingUpdates` invalidates the
    // properties whose spec came or went (the `Resync` pass), then those
    // whose value changed (the `Update` pass), one entry per prim per pass.
    let (_dir, index, recorder) = setup();
    set_int(&index, "/world/geo.primvars:myRenderer:rayMask", 7);
    index
        .stage()
        .unwrap()
        .prim("/world/geo")
        .unwrap()
        .create_attribute("primvars:myRenderer:fresh", "int")
        .unwrap()
        .set(1)
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            // A primvar coming changes the set of primvars: all of them.
            Notice::Dirtied(Dirtied {
                path: p("/world/geo"),
                locators: LocatorSet::from(Locator::new(["primvars"]))
            }),
            // Creating the attribute, then setting its value, is a resync
            // and then an update of it.
            Notice::Dirtied(Dirtied {
                path: p("/world/geo"),
                locators: attrs(&["myRenderer:fresh", "myRenderer:rayMask"])
            }),
        ],
        "the resync pass first"
    );
}

#[test]
fn unexposed_edits_silent() {
    let (_dir, index, recorder) = setup();
    set_int(&index, "/world/off.primvars:myRenderer:rayMask", 9);
    index.apply_pending_updates();
    assert!(recorder.take().is_empty());
}

#[test]
fn plugin_field_resyncs() {
    // A plugin field resyncs its prim (`_OnUsdObjectsChanged`): the stage's
    // `renderSettingsPrimPath`, declared by the render family, the whole
    // stage, which is added again.
    let (_dir, index, recorder) = setup();
    let stage = index.stage().unwrap();
    stage
        .set_stage_metadata("renderSettingsPrimPath", "/Render/settings")
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.contains(&Notice::Added(Added {
            path: p("/"),
            ty: tf::Token::default()
        })),
        "{notices:?}"
    );
}

#[test]
fn builtin_field_silent() {
    let (_dir, index, recorder) = setup();
    let stage = index.stage().unwrap();
    stage
        .prim("/world/geo")
        .unwrap()
        .set_metadata("documentation", "a mesh")
        .unwrap();
    index.apply_pending_updates();
    assert!(recorder.take().is_empty());
}

#[test]
fn busy_apply_waits() {
    // Applied inside an edit of the stage's layers, the queued updates wait
    // for a call the stage can answer.
    let (_dir, index, recorder) = setup();
    let stage = index.stage().unwrap();
    stage.define_prim("/world/added").unwrap();
    stage
        .root_layer()
        .edit(|_| {
            index.apply_pending_updates();
            Ok(())
        })
        .unwrap();
    assert!(recorder.take().is_empty(), "the stage was busy");
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.contains(&Notice::Added(Added {
            path: p("/world/added"),
            ty: tf::Token::default()
        })),
        "{notices:?}"
    );
    assert!(!notices.iter().any(|n| matches!(n, Notice::Removed(_))), "{notices:?}");
}

#[test]
fn activate_adds() {
    let (_dir, index, recorder) = setup();
    let stage = index.stage().unwrap();
    stage.prim("/world/off").unwrap().set_active(true).unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.contains(&Notice::Added(Added {
            path: p("/world/off"),
            ty: tf::Token::from("mesh")
        })),
        "{notices:?}"
    );
    assert!(index.prim(&p("/world/off")).is_defined());
}

#[test]
fn resync_readds() {
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "src"
{
    def Mesh "extra"
    {
    }
}
def Xform "world"
{
    def Xform "asset"
    {
        def Mesh "geo"
        {
        }
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let recorder = RecordingObserver::on(index.as_ref());
    let stage = index.stage().unwrap();
    stage
        .prim("/world/asset")
        .unwrap()
        .references()
        .add(sdf::Reference {
            prim_path: p("/src"),
            ..Default::default()
        })
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(!notices.iter().any(|n| matches!(n, Notice::Removed(_))), "{notices:?}");
    for (path, ty) in [
        ("/world/asset", ""),
        ("/world/asset/geo", "mesh"),
        ("/world/asset/extra", "mesh"),
    ] {
        assert!(
            notices.contains(&Notice::Added(Added {
                path: p(path),
                ty: tf::Token::from(ty)
            })),
            "{path}: {notices:?}"
        );
    }
}

#[test]
fn resync_removes_gone() {
    let (_dir, index, recorder) = setup();
    let stage = index.stage().unwrap();
    // Deactivating the parent resyncs it: each held prim under it goes.
    stage.prim("/world").unwrap().set_active(false).unwrap();
    index.apply_pending_updates();
    let mut removed: Vec<_> = recorder
        .take()
        .into_iter()
        .filter_map(|n| match n {
            Notice::Removed(r) => Some(r.path),
            _ => None,
        })
        .collect();
    removed.sort();
    assert_eq!(removed, [p("/world"), p("/world/cam"), p("/world/geo")]);
}

#[test]
fn children_follow_resyncs() {
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "asset"
{
    def Mesh "geo"
    {
    }
}
def Xform "world"
{
    def Mesh "a"
    {
    }
    def Xform "inst" (
        references = </asset>
    )
    {
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let stage = index.stage().unwrap();
    let root = sdf::Path::abs_root();
    // Listed once, so that what follows reads children held since.
    assert_eq!(index.children(&root), [p("/asset"), p("/world")]);
    assert_eq!(index.children(&p("/world")), [p("/world/a"), p("/world/inst")]);
    assert_eq!(index.children(&p("/world/inst")), [p("/world/inst/geo")]);

    // A sibling defined, then a prim removed: the parent lists them.
    stage.define_typed_prim("/world/b", "Mesh").unwrap();
    index.apply_pending_updates();
    assert_eq!(
        index.children(&p("/world")),
        [p("/world/a"), p("/world/inst"), p("/world/b")]
    );
    stage.remove_prim("/world/a").unwrap();
    index.apply_pending_updates();
    assert_eq!(index.children(&p("/world")), [p("/world/inst"), p("/world/b")]);

    // Made instanceable: the instance's contents go, and the absolute root
    // lists the new prototype.
    stage.prim("/world/inst").unwrap().set_instanceable(true).unwrap();
    index.apply_pending_updates();
    assert!(index.children(&p("/world/inst")).is_empty());
    let prototypes = stage.prototypes().unwrap();
    assert_eq!(prototypes.len(), 1);
    let mut expected = vec![p("/asset"), p("/world")];
    expected.extend(prototypes);
    assert_eq!(index.children(&root), expected);

    // Deactivated: the parent no longer lists it.
    stage.prim("/world/b").unwrap().set_active(false).unwrap();
    index.apply_pending_updates();
    assert_eq!(index.children(&p("/world")), [p("/world/inst")]);
}

/// A reorder of a prim's children (`primOrder`, or the order its layer lists
/// them in) changes what `children` lists, though it adds and removes no prim:
/// held children are forgotten on any change to the parent's own fields, as
/// they were re-read on every call before they were held.
#[test]
fn children_follow_reorders() {
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "world"
{
    def Mesh "a"
    {
    }
    def Mesh "b"
    {
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let stage = index.stage().unwrap();
    // Listed once, so that what follows reads children held since.
    assert_eq!(index.children(&p("/world")), [p("/world/a"), p("/world/b")]);
    stage
        .prim("/world")
        .unwrap()
        .set_metadata("primOrder", vt::Value::TokenVec(vec!["b".into(), "a".into()]))
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(index.children(&p("/world")), [p("/world/b"), p("/world/a")]);
}

/// A layer listing a prim's children in another order (what a replayed layer
/// diff authors) resyncs the prim (openusd reports it as C++ `UsdStage` does
/// for `didReorderChildren`), so the children held for it are listed again.
#[test]
fn children_follow_layer_reorders() {
    use usd::{ApplyMode, Diff, Edit};
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "world"
{
    def Mesh "a"
    {
    }
    def Mesh "b"
    {
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let stage = index.stage().unwrap();
    // Listed once, so that what follows reads children held since.
    assert_eq!(index.children(&p("/world")), [p("/world/a"), p("/world/b")]);
    let root = stage.root_layer().identifier().to_owned();
    let diff = Diff {
        layer: sdf::LayerKey::default(),
        edits: vec![Edit::SetField {
            path: p("/world"),
            spec_type: sdf::SpecType::Prim,
            field: "primChildren".into(),
            value: vt::Value::TokenVec(vec!["b".into(), "a".into()]),
        }],
        mapping: None,
    };
    stage.apply_diff(&diff, ApplyMode::ExactLayer(&root)).unwrap();
    index.apply_pending_updates();
    assert_eq!(index.children(&p("/world")), [p("/world/b"), p("/world/a")]);
}

/// An edit of what instances share dirties each instance, and not the
/// prototype root they share, which holds no property of its own (C++
/// `Usd_PrimData::GetPrimIndex` giving a prototype an empty index,
/// primData.cpp:83-87).
#[test]
fn instance_edit_dirties_instances() {
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Mesh "asset"
{
    int primvars:myRenderer:rayMask = 6
}
def Mesh "i1" (
    instanceable = true
    references = </asset>
)
{
}
def Mesh "i2" (
    instanceable = true
    references = </asset>
)
{
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let stage = index.stage().unwrap();
    let prototype = stage.prim("/i1").unwrap().prototype().unwrap().expect("an instance");
    assert!(index.children(&sdf::Path::abs_root()).contains(&prototype));
    let recorder = RecordingObserver::on(index.as_ref());
    set_int(&index, "/asset.primvars:myRenderer:rayMask", 7);
    index.apply_pending_updates();
    let mut dirtied: Vec<sdf::Path> = recorder
        .take()
        .into_iter()
        .map(|notice| match notice {
            Notice::Dirtied(dirtied) => {
                assert_eq!(dirtied.locators, attrs(&["myRenderer:rayMask"]));
                dirtied.path
            }
            _ => panic!("only dirtied"),
        })
        .collect();
    dirtied.sort();
    assert_eq!(dirtied, [p("/asset"), p("/i1"), p("/i2")]);
}

/// An interpolation change resyncs `/` alone, and the index repopulates
/// the prototypes beneath it with the rest of the stage.
#[test]
fn interpolation_repopulates_prototypes() {
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "asset"
{
    def Mesh "geo"
    {
    }
}
def Xform "i1" (
    instanceable = true
    references = </asset>
)
{
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let stage = index.stage().unwrap();
    let prototype = stage.prim("/i1").unwrap().prototype().unwrap().expect("an instance");
    let geo = prototype.append_path("geo").unwrap();
    assert!(index.prim(&geo).is_defined());
    let recorder = RecordingObserver::on(index.as_ref());
    stage.set_interpolation(usd::InterpolationType::Held);
    index.apply_pending_updates();
    let notices = recorder.take();
    for (path, ty) in [(prototype, ""), (geo, "mesh")] {
        let added = Notice::Added(Added {
            path: path.clone(),
            ty: tf::Token::from(ty),
        });
        assert!(notices.contains(&added), "{path}: {notices:?}");
    }
}
