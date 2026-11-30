#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd::gf;
use openusd::vt::Value;
use openusd_imaging::hd::FlatteningSceneIndex;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::scene_index::{Dirtied, SceneIndex};
use openusd_imaging::hd::schema::{CoordSysBindingSchema, CoordSysSchema, XformSchema};
use openusd_imaging::hdsi::CoordSysPrimSceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

const SCENE: &str = r#"#usda 1.0
def Xform "World" (
    prepend apiSchemas = ["CoordSysAPI:worldSpace", "CoordSysAPI:unbound"]
)
{
    rel coordSys:worldSpace:binding = </World/Space>

    def Xform "Space"
    {
        double3 xformOp:translate = (1, 2, 3)
        uniform token[] xformOpOrder = ["xformOp:translate"]
    }
    def Xform "Other"
    {
    }
    def Mesh "model" (
        prepend apiSchemas = ["CoordSysAPI:worldSpace", "CoordSysAPI:modelSpace"]
    )
    {
        rel coordSys:worldSpace:binding = </World/Other>
        rel coordSys:modelSpace:binding = </World/model>

        def Mesh "leaf"
        {
        }
    }
    def Mesh "legacy"
    {
        rel coordSys:legacySpace = </World/Space>
    }
}
"#;

fn bindings(index: &dyn SceneIndex, path: &str) -> Vec<(String, String)> {
    let Some(data) = index.prim(&p(path)).data else {
        return Vec::new();
    };
    let Some(schema) = CoordSysBindingSchema::get(&data) else {
        return Vec::new();
    };
    let mut out: Vec<(String, String)> = schema
        .bindings()
        .into_iter()
        .map(|(name, path)| (name.as_str().to_owned(), path.as_str().to_owned()))
        .collect();
    out.sort();
    out
}

fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
    expected
        .iter()
        .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
        .collect()
}

fn names(index: &dyn SceneIndex, path: &str) -> Vec<String> {
    index
        .prim(&p(path))
        .data
        .map(|d| d.names().iter().map(|n| n.as_str().to_owned()).collect())
        .unwrap_or_default()
}

#[test]
fn coord_sys_api_binds() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    // An instance targeting nothing binds nothing.
    assert_eq!(
        bindings(index.as_ref(), "/World"),
        pairs(&[("worldSpace", "/World/Space")])
    );
    assert_eq!(
        bindings(index.as_ref(), "/World/model"),
        pairs(&[("modelSpace", "/World/model"), ("worldSpace", "/World/Other")])
    );
    // No binding of its own, and the non-applied form is not read.
    for path in ["/World/Space", "/World/model/leaf", "/World/legacy"] {
        assert!(
            !names(index.as_ref(), path).iter().any(|n| n == "coordSysBinding"),
            "{path}"
        );
    }
}

#[test]
fn coord_sys_edit_dirties() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .relationship("/World.coordSys:worldSpace:binding")
        .unwrap()
        .set_targets([p("/World/Other")])
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    // The whole `coordSysBinding`, beside the generic relationship data.
    assert!(
        notices.iter().any(|n| matches!(n, Notice::Dirtied(d)
            if d.path == p("/World") && d.locators.contains(&Locator::parse("coordSysBinding")))),
        "{notices:?}"
    );
    assert_eq!(
        bindings(index.as_ref(), "/World"),
        pairs(&[("worldSpace", "/World/Other")])
    );
}

#[test]
fn flattened_bindings() {
    let (_dir, usd) = stage(SCENE);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let flat = FlatteningSceneIndex::new(
        stage_index,
        openusd_imaging::usd_imaging::flattened_data_source_providers::flattened_data_source_providers(),
    );
    assert_eq!(
        bindings(flat.as_ref(), "/World/Space"),
        pairs(&[("worldSpace", "/World/Space")])
    );
    let model = pairs(&[("modelSpace", "/World/model"), ("worldSpace", "/World/Other")]);
    assert_eq!(bindings(flat.as_ref(), "/World/model"), model);
    assert_eq!(bindings(flat.as_ref(), "/World/model/leaf"), model);
    // Every flattened name is named, bound or not.
    assert!(names(flat.as_ref(), "/").iter().any(|n| n == "coordSysBinding"));
    assert!(bindings(flat.as_ref(), "/").is_empty());
}

#[test]
fn flattened_binding_edit() {
    let (_dir, usd) = stage(SCENE);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let flat = FlatteningSceneIndex::new(
        stage_index.clone(),
        openusd_imaging::usd_imaging::flattened_data_source_providers::flattened_data_source_providers(),
    );
    bindings(flat.as_ref(), "/World/Space");
    let recorder = RecordingObserver::on(flat.as_ref());
    stage_index
        .stage()
        .unwrap()
        .relationship("/World.coordSys:worldSpace:binding")
        .unwrap()
        .set_targets([p("/World/Other")])
        .unwrap();
    stage_index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.contains(&Notice::Dirtied(Dirtied {
            path: p("/World/Space"),
            locators: LocatorSet::from(Locator::parse("coordSysBinding")),
        })),
        "{notices:?}"
    );
    assert_eq!(
        bindings(flat.as_ref(), "/World/Space"),
        pairs(&[("worldSpace", "/World/Other")])
    );
}

#[test]
fn coord_sys_prims_added() {
    let (_dir, usd) = stage(SCENE);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let flat = FlatteningSceneIndex::new(
        stage_index,
        openusd_imaging::usd_imaging::flattened_data_source_providers::flattened_data_source_providers(),
    );
    let index = CoordSysPrimSceneIndex::new(flat);

    let space = p("/World/Space/__coordSys_worldSpace");
    assert!(index.children(&p("/World/Space")).contains(&space));
    for path in [
        "/World/Other/__coordSys_worldSpace",
        "/World/model/__coordSys_modelSpace",
    ] {
        assert!(index.children(&p(path).parent().unwrap()).contains(&p(path)), "{path}");
    }

    let prim = index.prim(&space);
    assert_eq!(prim.ty, "coordSys");
    let data = prim.data.unwrap();
    assert_eq!(
        CoordSysSchema::get(&data).unwrap().name().unwrap().as_str(),
        "worldSpace"
    );
    let matrix = XformSchema::get(&data).unwrap().matrix_value().unwrap();
    assert_eq!(matrix, translation(1.0, 2.0, 3.0));
    assert_eq!(
        locate(
            &data,
            &Locator::parse("__dependencies/xformDependency/dependedOnPrimPath")
        )
        .and_then(|d| d.value()),
        Some(Value::Path(p("/World/Space")))
    );

    // Bindings name the coordSys prims.
    assert_eq!(
        bindings(index.as_ref(), "/World/model/leaf"),
        pairs(&[
            ("modelSpace", "/World/model/__coordSys_modelSpace"),
            ("worldSpace", "/World/Other/__coordSys_worldSpace"),
        ])
    );
    // A prim the filter does not add is not answered.
    assert!(index.prim(&p("/World/Space/__coordSys_modelSpace")).data.is_none());
}

fn translation(x: f64, y: f64, z: f64) -> gf::Mat4d {
    gf::Mat4d::translation(gf::Vec3d { x, y, z })
}
