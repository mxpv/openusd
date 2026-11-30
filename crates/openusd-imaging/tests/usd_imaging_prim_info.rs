#![allow(clippy::unwrap_used)]

//! `__usdPrimInfo` as `UsdImagingUsdPrimInfoSchema` has it, and the generic
//! attribute data's time variance.

mod common;

use common::{p, stage};
use openusd::tf;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

const SCENE: &str = r#"#usda 1.0
def Xform "world" (
    kind = "group"
)
{
    def DomeLight_1 "dome" (
        prepend apiSchemas = ["ShapingAPI", "NoSuchRendererAPI"]
    )
    {
    }
    def Xform "moving"
    {
        double3 xformOp:translate.timeSamples = {
            1: (0, 0, 0),
            2: (1, 0, 0),
        }
        uniform token[] xformOpOrder = ["xformOp:translate"]
    }
    def Xform "still"
    {
        double3 xformOp:translate = (1, 0, 0)
        uniform token[] xformOpOrder = ["xformOp:translate"]
    }
}
over "loose"
{
}
"#;

fn read(index: &StageSceneIndex, path: &str, locator: &[&str]) -> Option<Value> {
    locate(&index.prim(&p(path)).data?, &Locator::new(locator.iter().copied())).and_then(|d| d.value())
}

fn info(index: &StageSceneIndex, path: &str, field: &str) -> Option<Value> {
    read(index, path, &["__usdPrimInfo", field])
}

fn token(s: &str) -> Option<Value> {
    Some(Value::Token(tf::Token::from(s)))
}

#[test]
fn prim_info_names() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    assert_eq!(info(&index, "/world", "specifier"), token("def"));
    assert_eq!(info(&index, "/world", "typeName"), token("Xform"));
    assert_eq!(info(&index, "/world", "kind"), token("group"));
    assert_eq!(info(&index, "/world", "isLoaded"), Some(Value::Bool(true)));
    assert_eq!(
        info(&index, "/world/dome", "typeName"),
        token("DomeLight_1"),
        "the versioned type, as authored"
    );
    let Some(Value::TokenVec(schemas)) = info(&index, "/world/dome", "apiSchemas") else {
        panic!()
    };
    assert!(schemas.contains(&tf::Token::from("ShapingAPI")), "{schemas:?}");
    assert!(
        !schemas.contains(&tf::Token::from("NoSuchRendererAPI")),
        "a schema the registry does not know is left out, as UsdPrim::GetAppliedSchemas: {schemas:?}"
    );
    assert_eq!(info(&index, "/world/still", "kind"), None, "kind only when authored");
    let names = |path: &str| {
        index
            .prim(&p(path))
            .data
            .unwrap()
            .get(&tf::Token::from("__usdPrimInfo"))
            .unwrap()
            .as_container()
            .unwrap()
            .names()
    };
    assert_eq!(
        names("/world/still"),
        [
            "specifier",
            "typeName",
            "isLoaded",
            "apiSchemas",
            "kind",
            "variantSelections"
        ]
        .map(tf::Token::from),
        "named when there are none, as UsdImagingDataSourceUsdPrimInfo::GetNames"
    );
    for field in ["apiSchemas", "kind", "variantSelections"] {
        assert_eq!(info(&index, "/world/still", field), None, "{field} answers nothing");
    }
    assert!(names("/world").contains(&tf::Token::from("kind")));
}

const VARIANTS: &str = r#"#usda 1.0
def Xform "asset" (
    variantSets = ["lod", "look"]
    variants = {
        string lod = "high"
    }
)
{
    variantSet "lod" = {
        "high" {
        }
        "low" {
        }
    }
}
def Xform "instance" (
    instanceable = true
    references = </asset>
)
{
}
"#;

#[test]
fn variant_selections() {
    let (_dir, usd) = stage(VARIANTS);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    assert_eq!(
        read(&index, "/asset", &["__usdPrimInfo", "variantSelections", "lod"]),
        token("high")
    );
    assert_eq!(
        read(&index, "/asset", &["__usdPrimInfo", "variantSelections", "look"]),
        None,
        "a set with no selection is not listed"
    );
}

#[test]
fn instance_names_prototype() {
    let (_dir, usd) = stage(VARIANTS);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let Some(Value::Path(prototype)) = info(&index, "/instance", "niPrototypePath") else {
        panic!()
    };
    assert!(prototype.as_str().starts_with("/__Prototype_"), "{prototype:?}");
    let names = index
        .prim(&p("/instance"))
        .data
        .unwrap()
        .get(&tf::Token::from("__usdPrimInfo"))
        .unwrap()
        .as_container()
        .unwrap()
        .names();
    let schema = [
        "specifier",
        "typeName",
        "isLoaded",
        "apiSchemas",
        "kind",
        "variantSelections",
        "niPrototypePath",
        "isNiPrototype",
    ];
    assert!(names.iter().all(|n| schema.contains(&n.as_str())), "{names:?}");
    assert_eq!(
        info(&index, prototype.as_str(), "isNiPrototype"),
        Some(Value::Bool(true))
    );
}

#[test]
fn kind_edit_resyncs() {
    use common::{Notice, RecordingObserver};

    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .prim("/world")
        .unwrap()
        .set_metadata("kind", tf::Token::from("assembly"))
        .unwrap();
    index.apply_pending_updates();
    // C++ `UsdStage` reports a `kind` edit among the resynced paths, so
    // UsdImaging repopulates the prim's subtree: one `Added` per prim.
    let added: Vec<String> = recorder
        .take()
        .into_iter()
        .map(|n| match n {
            Notice::Added(a) => a.path.to_string(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(added, ["/world", "/world/dome", "/world/moving", "/world/still"]);
    assert_eq!(info(&index, "/world", "kind"), token("assembly"));
}

#[test]
fn render_and_shaders_skipped() {
    // UsdImaging's render prim data sources skip `UsdImagingDataSourcePrim`'s
    // data, and the shader and node graph adapters give none.
    let (_dir, stage) = stage(
        r#"#usda 1.0
def Scope "Render"
{
    def RenderSettings "settings" {}
    def RenderProduct "product" {}
    def RenderVar "color" {}
}
def RenderPass "pass" {}
def Shader "stray" {}
def NodeGraph "graph" {}
def Material "mat" {}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let names = |path: &str| -> Vec<String> {
        let data = index.prim(&p(path)).data.unwrap();
        data.names().iter().map(ToString::to_string).collect()
    };
    for path in [
        "/Render/settings",
        "/Render/product",
        "/Render/color",
        "/pass",
        "/stray",
        "/graph",
    ] {
        let names = names(path);
        assert!(
            !names.iter().any(|n| n == "__usdPrimInfo" || n == "primOrigin"),
            "{path}: {names:?}"
        );
        let data = index.prim(&p(path)).data.unwrap();
        assert!(locate(&data, &Locator::parse("__usdPrimInfo")).is_none(), "{path}");
        assert!(locate(&data, &Locator::parse("primOrigin")).is_none(), "{path}");
    }
    for path in ["/Render", "/mat"] {
        let names = names(path);
        assert!(names.iter().any(|n| n == "__usdPrimInfo"), "{path}: {names:?}");
        assert!(names.iter().any(|n| n == "primOrigin"), "{path}: {names:?}");
    }
}
