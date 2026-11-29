#![allow(clippy::unwrap_used)]

//! Path values inside propagated prototypes name the propagated prototype
//! as Hydra's rerooting data source makes them: a material bound
//! inside a native instance's prototype, or inside a point instancer's
//! prototype, resolves to the material in the same propagated prototype.

mod common;

use common::{p, stage};
use openusd::sdf;
use openusd::vt::Value;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

const SCENE: &str = r#"#usda 1.0
def Xform "asset"
{
    def Scope "Looks"
    {
        def Material "red"
        {
        }
    }
    def Mesh "geo" (
        prepend apiSchemas = ["MaterialBindingAPI"]
    )
    {
        rel material:binding = </asset/Looks/red>
    }
}
def Xform "world"
{
    def "a" (
        instanceable = true
        prepend references = </asset>
    )
    {
    }
    def "b" (
        instanceable = true
        prepend references = </asset>
    )
    {
    }
    def PointInstancer "scatter"
    {
        rel prototypes = [</world/scatter/protos/round>]
        int[] protoIndices = [0, 0]
        point3f[] positions = [(0, 0, 0), (1, 0, 0)]
        def Scope "protos"
        {
            def Xform "round"
            {
                def Scope "Looks"
                {
                    def Material "blue"
                    {
                    }
                }
                def Mesh "geo" (
                    prepend apiSchemas = ["MaterialBindingAPI"]
                )
                {
                    rel material:binding = </world/scatter/protos/round/Looks/blue>
                }
            }
        }
    }
}
"#;

fn bound(index: &dyn SceneIndex, path: &sdf::Path) -> Option<sdf::Path> {
    match locate(&index.prim(path).data?, &Locator::new(["materialBindings", "", "path"]))?.value()? {
        Value::Path(path) => Some(path),
        _ => None,
    }
}

/// Every prim under `root`.
fn walk(index: &dyn SceneIndex, root: &sdf::Path) -> Vec<sdf::Path> {
    let mut out = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(path) = stack.pop() {
        out.push(path.clone());
        stack.extend(index.children(&path));
    }
    out
}

#[test]
fn native_prototype_binding() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let chain = openusd_imaging::usd_imaging::chain::standard(index);
    let all = walk(chain.as_ref(), &sdf::Path::abs_root());
    let geo = all
        .iter()
        .find(|p| p.as_str().contains("/UsdNiPrototype/") && p.name() == Some("geo"))
        .unwrap();
    let material = bound(chain.as_ref(), geo).unwrap();
    let prototype = geo.parent().unwrap();
    assert_eq!(material, prototype.append_path("Looks/red").unwrap());
    assert_eq!(
        chain.prim(&material).ty,
        "material",
        "the target is a prim of the index"
    );
    assert!(
        !material.root_prim_name().unwrap().starts_with("__Prototype_"),
        "not the USD prototype: {material}"
    );
}

#[test]
fn instancer_prototype_binding() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let chain = openusd_imaging::usd_imaging::chain::standard(index);
    let all = walk(chain.as_ref(), &p("/world/scatter"));
    let geo = all
        .iter()
        .find(|p| p.as_str().contains("ForInstancer") && p.name() == Some("geo"))
        .unwrap();
    let copy = geo.parent().unwrap();
    assert_eq!(
        bound(chain.as_ref(), geo),
        Some(copy.append_path("Looks/blue").unwrap())
    );
    // The origin still names the USD prim.
    assert_eq!(
        locate(&chain.prim(geo).data.unwrap(), &Locator::parse("primOrigin/scenePath")).and_then(|d| d.value()),
        Some(Value::Path(p("/world/scatter/protos/round/geo")))
    );
}
