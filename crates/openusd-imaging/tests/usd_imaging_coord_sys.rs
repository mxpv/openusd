#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::hd::schema::CoordSysBindingSchema;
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
