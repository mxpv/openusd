#![allow(clippy::unwrap_used)]

mod common;

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use common::{Notice, RecordingObserver};
use common::{p, stage};
use openusd::gf;
use openusd::tf::Token;
use openusd::usd::TimeCode;
use openusd::vt::Value;
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::scene_index::{Dirtied, SceneIndex};
use openusd_imaging::hd::schema::PrimvarsSchema;
use openusd_imaging::usd_imaging::StageSceneIndex;
use openusd_schemas::geom::PrimvarsAPI;

const SCENE: &str = r#"#usda 1.0
def Xform "world" (
    prepend apiSchemas = ["ColorSpaceAPI"]
)
{
    uniform token colorSpace:name = "lin_ap1_scene"

    def Mesh "geo"
    {
        int[] faceVertexCounts = [4]
        int[] faceVertexIndices = [0, 1, 2, 3]
        point3f[] points = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]
        normal3f[] normals = [(0, 0, 1), (0, 0, 1), (0, 0, 1), (0, 0, 1)]
        normal3f[] primvars:normals = [(0, 0, -1)] (
            interpolation = "constant"
        )
        texCoord2f[] primvars:st = [(0, 0), (1, 0), (1, 1)] (
            interpolation = "faceVarying"
        )
        int[] primvars:st:indices = [0, 1, 2, 1]
        color3f[] primvars:displayColor = [(1, 0, 0)] (
            interpolation = "constant"
        )
        float[] primvars:pairs = [1, 2, 3, 4] (
            interpolation = "constant"
            elementSize = 2
        )
        int[] primvars:pairs:indices = [1, 0]
    }
    def Mesh "moving"
    {
        int[] faceVertexCounts = [3]
        int[] faceVertexIndices = [0, 1, 2]
        point3f[] points.timeSamples = {
            1: [(0, 0, 0), (1, 0, 0), (0, 1, 0)],
            2: [(0, 0, 1), (1, 0, 1), (0, 1, 1)],
        }
    }
    def BasisCurves "hair"
    {
        int[] curveVertexCounts = [4]
        point3f[] points = [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0)]
        float[] widths = [0.1, 0.1, 0.1, 0.1] (
            interpolation = "vertex"
        )
    }
}
"#;

fn setup() -> (common::TempDir, std::rc::Rc<StageSceneIndex>) {
    let (dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    index.set_time(TimeCode::new(1.0));
    (dir, index)
}

fn primvars(index: &StageSceneIndex, path: &str) -> PrimvarsSchema {
    PrimvarsSchema::get(&index.prim(&p(path)).data.unwrap()).unwrap()
}

#[test]
fn indexed_uvs() {
    let (_dir, index) = setup();
    let st = primvars(&index, "/world/geo").primvar("st").unwrap();
    assert!(st.indexed_primvar_value().is_some());
    assert_eq!(st.indices(), Some(vec![0, 1, 2, 1]));
    assert_eq!(st.interpolation(), Some(Token::from("faceVarying")));
    assert_eq!(st.role(), Some(Token::from("textureCoordinate")));
    let v = |x, y| gf::Vec2f { x, y };
    assert_eq!(
        st.primvar_value().and_then(|v| v.value(0.0)),
        Some(Value::Vec2fVec(vec![
            v(0.0, 0.0),
            v(1.0, 0.0),
            v(1.0, 1.0),
            v(1.0, 0.0)
        ]))
    );
}

#[test]
fn points() {
    let (_dir, index) = setup();
    let points = primvars(&index, "/world/geo").primvar("points").unwrap();
    assert_eq!(points.interpolation(), Some(Token::from("vertex")));
    assert_eq!(points.role(), Some(Token::from("point")));
    assert_eq!(points.element_size(), None, "only when it is not 1");
    assert!(matches!(points.primvar_value().unwrap().value(0.0), Some(Value::Vec3fVec(v)) if v.len() == 4));
}

#[test]
fn motion_primvars() {
    // `UsdGeomMotionAPI`'s attributes read as primvars on a point-based prim
    // (`dataSourceGprim.cpp`'s `_GetCustomPrimvarMappings`).
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Mesh "geo" (
    prepend apiSchemas = ["MotionAPI"]
)
{
    float motion:blurScale = 2
    int motion:nonlinearSampleCount = 5
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let schema = primvars(&index, "/geo");
    let value = |name: &str| schema.primvar(name).unwrap().primvar_value().unwrap().value(0.0);
    assert_eq!(value("blurScale"), Some(Value::Float(2.0)));
    assert_eq!(value("nonlinearSampleCount"), Some(Value::Int(5)));
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .attribute("/geo.motion:blurScale")
        .unwrap()
        .set(3.0_f32)
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [Notice::Dirtied(Dirtied {
            path: p("/geo"),
            locators: LocatorSet::from(Locator::parse("primvars/blurScale")),
        })]
    );
}

#[test]
fn udim_asset_resolved() {
    // A UDIM set resolves beside the layer authoring it; any other asset
    // path is left as value resolution gives it, a missing file unresolved
    // (`UsdImagingDataSourceAssetPathAttribute`).
    let dir = common::TempDir::new().unwrap();
    dir.write("tex/albedo.1001.png", "");
    let root = dir.write(
        "root.usda",
        r#"#usda 1.0
(
    expressionVariables = {
        string NAME = "albedo"
    }
)
def Mesh "geo"
{
    asset primvars:albedo = @./tex/albedo.<UDIM>.png@ (
        interpolation = "constant"
    )
    asset primvars:expression = @`"./tex/${NAME}.<UDIM>.png"`@ (
        interpolation = "constant"
    )
    asset primvars:missing = @./tex/missing.png@ (
        interpolation = "constant"
    )
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(common::open(&root));
    let schema = primvars(&index, "/geo");
    let asset = |name: &str| {
        schema
            .primvar(name)
            .unwrap()
            .primvar_value()
            .unwrap()
            .value(0.0)
            .expect("a value")
            .try_as_asset_path()
            .expect("an asset path")
    };
    let canonical = fs::canonicalize(dir.path()).unwrap();
    for name in ["albedo", "expression"] {
        let asset = asset(name);
        let resolved = asset.resolved_path().unwrap();
        assert!(resolved.ends_with("albedo.<UDIM>.png"), "{name}: {resolved}");
        let resolved = Path::new(resolved);
        assert!(
            resolved.starts_with(&canonical) || resolved.starts_with(dir.path()),
            "{name}: {resolved:?}"
        );
    }
    assert!(asset("missing").resolved_path().is_none_or(str::is_empty));
}

#[test]
fn udim_authoring_layer() {
    // An empty `timeSamples` authors no value: the set resolves beside the
    // layer whose default the value comes from (`_FindLayerHandle`).
    let dir = common::TempDir::new().unwrap();
    dir.write("sub/tex.1001.png", "");
    dir.write(
        "sub/layer.usda",
        "#usda 1.0\nover \"geo\"\n{\n    asset primvars:tex = @./tex.<UDIM>.png@\n}\n",
    );
    let root = dir.write(
        "root.usda",
        "#usda 1.0\n(\n    subLayers = [@./sub/layer.usda@]\n)\ndef Mesh \"geo\"\n{\n    asset primvars:tex (\n        interpolation = \"constant\"\n    )\n    asset primvars:tex.timeSamples = {\n    }\n}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(common::open(&root));
    let tex = primvars(&index, "/geo")
        .primvar("tex")
        .unwrap()
        .primvar_value()
        .unwrap()
        .value(0.0)
        .expect("a value")
        .try_as_asset_path()
        .expect("an asset path");
    let resolved = tex.resolved_path().expect("tile 1001 beside the sublayer");
    assert!(
        Path::new(resolved).ends_with(Path::new("sub").join("tex.<UDIM>.png")),
        "{resolved}"
    );
}

#[test]
fn asset_expression_dirties() {
    // An expression variable re-pointing an asset path dirties the
    // asset-valued data built over it (`InvalidateAssetPathDependentsUnder`).
    let (_dir, usd) = stage(
        r#"#usda 1.0
(
    expressionVariables = {
        string SHOT = "a"
    }
)
def Mesh "geo"
{
    asset primvars:tex = @`"./${SHOT}.png"`@ (
        interpolation = "constant"
    )
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let _ = primvars(&index, "/geo").primvar("tex").unwrap().primvar_value();
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .root_layer()
        .edit(|e| e.set_expression_variables(HashMap::from([("SHOT".to_string(), Value::String("b".to_string()))])))
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.iter().any(|n| matches!(n, Notice::Dirtied(d)
            if d.path == p("/geo") && d.locators.intersects(&Locator::parse("primvars/tex")))),
        "{notices:?}"
    );
}

#[test]
fn every_primvar_equals_openusd() {
    let (_dir, index) = setup();
    let stage = index.stage().unwrap();
    let prim = stage.prim("/world/geo").unwrap();
    let schema = primvars(&index, "/world/geo");
    for primvar in PrimvarsAPI::from_prim_unchecked(prim).primvars_with_values().unwrap() {
        let name = primvar.primvar_name();
        // Hydra flattens one element per index whatever the element size
        // (C++ `HdPrimvarSchema::GetPrimvarValue`), USD `elementSize` at a
        // time: the two agree on primvars of element size 1.
        if primvar.element_size().unwrap_or(1) != 1 {
            continue;
        }
        let expected: Option<Value> = primvar.flattened(TimeCode::new(1.0)).unwrap();
        assert_eq!(
            schema.primvar(name).unwrap().primvar_value().and_then(|v| v.value(0.0)),
            expected,
            "{name}"
        );
    }
    let mut names: Vec<String> = schema.names().iter().map(ToString::to_string).collect();
    names.sort();
    // A point-based prim names every custom primvar, authored or not.
    assert_eq!(
        names,
        [
            "accelerations",
            "blurScale",
            "displayColor",
            "nonlinearSampleCount",
            "normals",
            "pairs",
            "points",
            "st",
            "velocities"
        ]
    );
    assert!(schema.primvar("velocities").is_none(), "named, not authored");
}

#[test]
fn element_size_and_precedence() {
    let (_dir, index) = setup();
    let schema = primvars(&index, "/world/geo");
    let pairs = schema.primvar("pairs").unwrap();
    assert_eq!(pairs.element_size(), Some(2));
    // One element per index, whatever the element size, as Hydra
    // flattens it.
    assert_eq!(
        pairs.primvar_value().and_then(|v| v.value(0.0)),
        Some(Value::FloatVec(vec![2.0, 1.0]))
    );
    let normals = schema.primvar("normals").unwrap();
    assert_eq!(
        normals.interpolation(),
        Some(Token::from("constant")),
        "primvars:normals wins"
    );
}

#[test]
fn curves_widths_color_space() {
    let (_dir, index) = setup();
    let hair = primvars(&index, "/world/hair");
    assert_eq!(
        hair.primvar("widths").unwrap().interpolation(),
        Some(Token::from("vertex"))
    );
    let color = primvars(&index, "/world/geo").primvar("displayColor").unwrap();
    assert_eq!(color.role(), Some(Token::from("color")));
    assert_eq!(
        color.color_space(),
        Some(Token::from("lin_ap1_scene")),
        "from /world's ColorSpaceAPI"
    );
}

#[test]
fn primvar_edit_dirties() {
    let (_dir, index) = setup();
    let recorder = RecordingObserver::on(index.as_ref());
    let red = vec![gf::Vec3f { x: 0.0, y: 1.0, z: 0.0 }];
    index
        .stage()
        .unwrap()
        .attribute("/world/geo.primvars:displayColor")
        .unwrap()
        .set(red)
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    let Notice::Dirtied(d) = &notices[0] else {
        panic!("{notices:?}")
    };
    assert!(d.locators.contains(&Locator::parse("primvars/displayColor")));
    assert!(!d.locators.intersects(&Locator::parse("primvars/points")));
}

/// Interpolation is metadata on the primvar's attribute, not a property of
/// its own: its change arrives on `primvars:displayColor`.
#[test]
fn metadata_edit_dirties() {
    let (_dir, index) = setup();
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .attribute("/world/geo.primvars:displayColor")
        .unwrap()
        .set_metadata("interpolation", Token::from("uniform"))
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.iter().any(|n| matches!(n, Notice::Dirtied(d) if d.path == p("/world/geo") && d.locators.contains(&Locator::parse("primvars/displayColor/interpolation")))),
        "{notices:?}"
    );
}

#[test]
fn time_dirties_animated() {
    let (_dir, index) = setup();
    for path in ["/world/geo", "/world/moving"] {
        let _ = primvars(&index, path)
            .primvar("points")
            .unwrap()
            .primvar_value()
            .unwrap()
            .value(0.0);
    }
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_time(TimeCode::new(2.0));
    assert_eq!(
        recorder.take(),
        [Notice::Dirtied(Dirtied {
            path: p("/world/moving"),
            locators: LocatorSet::from(Locator::parse("primvars/points/primvarValue")),
        })]
    );
}

#[test]
fn roles_and_rejected_primvars() {
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Mesh "geo"
{
    point3f[] points = [(0, 0, 0)]
    point3f[] primvars:points = [(9, 9, 9)]
    float[] primvars:weight = [1] (
        interpolation = "constant"
    )
    int[] primvars:ids = [1] (
        interpolation = "constant"
    )
}
def BasisCurves "hair"
{
    float[] widths = [0.1]
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let geo = primvars(&index, "/geo");
    assert_eq!(
        geo.primvar("points").unwrap().primvar_value().unwrap().value(0.0),
        Some(Value::Vec3fVec(vec![gf::Vec3f::default()])),
        "primvars:points is never read"
    );
    let data = index.prim(&p("/geo")).data.unwrap();
    let weight = openusd_imaging::hd::data_source::locate(&data, &Locator::parse("primvars/weight"))
        .unwrap()
        .as_container()
        .unwrap()
        .clone();
    assert!(weight.names().contains(&Token::from("role")), "always named");
    assert!(weight.get(&Token::from("role")).is_none(), "no role");
    let hair = primvars(&index, "/hair");
    assert_eq!(
        hair.primvar("widths").unwrap().role(),
        Some(Token::default()),
        "a custom primvar gives an empty role"
    );
}

#[test]
fn added_primvar_dirties() {
    let (_dir, index) = setup();
    let recorder = RecordingObserver::on(index.as_ref());
    let stage = index.stage().unwrap();
    stage
        .create_attribute("/world/geo.primvars:extra", "float[]")
        .unwrap()
        .set(vec![1.0f32])
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    assert!(
        notices.iter().any(|n| matches!(n, Notice::Dirtied(d) if d.path == p("/world/geo") && d.locators.contains(&Locator::parse("primvars")))),
        "{notices:?}"
    );
}

#[test]
fn indices_edit_dirties() {
    let (_dir, index) = setup();
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .attribute("/world/geo.primvars:st:indices")
        .unwrap()
        .set(vec![0i32, 0, 0, 0])
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    // `primvars:st:indices` dirties `primvars/st:indices` (UsdImaging's
    // quirk, reproduced).
    assert!(
        notices
            .iter()
            .any(|n| matches!(n, Notice::Dirtied(d) if d.locators.contains(&Locator::parse("primvars/st:indices")))),
        "{notices:?}"
    );
}

#[test]
fn instancer_primvar_names() {
    // `_GetCustomPrimvarMappings`: every mapping is named; one is answered
    // only when its attribute is authored, an empty array included.
    let (_dir, stage) = stage(
        r#"#usda 1.0
def PointInstancer "pi"
{
    point3f[] positions = [(0, 0, 0)]
    float3[] scales = []
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let data = index.prim(&p("/pi")).data.unwrap();
    let primvars = openusd_imaging::hd::data_source::locate(&data, &Locator::parse("primvars")).unwrap();
    let primvars = primvars.as_container().unwrap();
    let mut names: Vec<String> = primvars.names().iter().map(ToString::to_string).collect();
    names.sort();
    assert_eq!(
        names,
        [
            "accelerations",
            "angularVelocities",
            "hydra:instanceRotations",
            "hydra:instanceScales",
            "hydra:instanceTranslations",
            "velocities",
        ]
    );
    let has = |name: &str| primvars.get(&Token::from(name)).is_some();
    assert!(has("hydra:instanceTranslations"));
    assert!(has("hydra:instanceScales"), "an authored empty array");
    assert!(!has("velocities"));
    assert!(!has("hydra:instanceRotations"));
    let role = |name: &str| {
        openusd_imaging::hd::data_source::locate(&data, &Locator::parse(&format!("primvars/{name}/role")))
            .and_then(|d| d.value())
    };
    assert_eq!(
        role("hydra:instanceTranslations"),
        Some(Value::Token(Token::from("point")))
    );
    assert_eq!(
        role("hydra:instanceScales"),
        Some(Value::Token(Token::default())),
        "a custom primvar's role is built empty"
    );
}

#[test]
fn instancer_primvar_rate() {
    // `dataSourcePointInstancer.cpp`'s `_PrimvarDataSource`: constant and
    // uniform read as constant, anything else as instance.
    let (_dir, stage) = stage(
        r#"#usda 1.0
def PointInstancer "pi"
{
    point3f[] positions = [(0, 0, 0)]
    int[] primvars:id = [7] (
        interpolation = "varying"
    )
    int[] primvars:group = [1] (
        interpolation = "uniform"
    )
    int primvars:tag = 3 (
        interpolation = "constant"
    )
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let data = index.prim(&p("/pi")).data.unwrap();
    let interpolation = |name: &str| {
        openusd_imaging::hd::data_source::locate(&data, &Locator::parse(&format!("primvars/{name}/interpolation")))
            .and_then(|d| d.value())
    };
    let token = |t: &str| Some(Value::Token(Token::from(t)));
    assert_eq!(interpolation("id"), token("instance"));
    assert_eq!(interpolation("group"), token("constant"));
    assert_eq!(interpolation("tag"), token("constant"));
}

#[test]
fn points_widths_primvar() {
    // `dataSourcePoints.cpp`: `widths` is a custom primvar of `Points`.
    let (_dir, stage) = stage(
        r#"#usda 1.0
def Points "dots"
{
    point3f[] points = [(0, 0, 0), (1, 0, 0)]
    float[] widths = [0.5, 0.25]
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    let data = index.prim(&p("/dots")).data.unwrap();
    assert_eq!(
        openusd_imaging::hd::data_source::locate(&data, &Locator::parse("primvars/widths/primvarValue"))
            .and_then(|d| d.value()),
        Some(Value::FloatVec(vec![0.5, 0.25]))
    );
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .attribute("/dots.widths")
        .unwrap()
        .set(vec![1.0f32, 1.0])
        .unwrap();
    index.apply_pending_updates();
    assert!(
        recorder
            .take()
            .iter()
            .any(|n| matches!(n, Notice::Dirtied(d) if d.locators.contains(&Locator::parse("primvars/widths")))),
        "a widths edit dirties the primvar"
    );
}

#[test]
fn defined_color_space() {
    // A name a `ColorSpaceDefinitionAPI` above defines is valid
    // (`UsdColorSpaceAPI::IsValidColorSpaceName`); one nothing defines
    // gives none.
    let (_dir, usd) = stage(
        r#"#usda 1.0
def Xform "world" (
    prepend apiSchemas = ["ColorSpaceDefinitionAPI:studio"]
)
{
    uniform token colorSpaceDefinition:studio:name = "studio"

    def Mesh "geo" (
        prepend apiSchemas = ["ColorSpaceAPI"]
    )
    {
        uniform token colorSpace:name = "studio"
        color3f[] primvars:displayColor = [(1, 0, 0)] (
            interpolation = "constant"
        )
    }
    def Mesh "odd" (
        prepend apiSchemas = ["ColorSpaceAPI"]
    )
    {
        uniform token colorSpace:name = "nowhere"
        color3f[] primvars:displayColor = [(1, 0, 0)] (
            interpolation = "constant"
        )
    }
}
"#,
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd);
    let color_space = |path: &str| primvars(&index, path).primvar("displayColor").unwrap().color_space();
    assert_eq!(color_space("/world/geo"), Some(Token::from("studio")));
    assert_eq!(color_space("/world/odd"), None);
}

/// A primvar sourced by value clips is named when a clip authors it, whether
/// the clip active at the index's time does (`early`) or only another one
/// (`late`), and not when no clip does (`never`): openusd's
/// `has_authored_value`, for each.
#[test]
fn clipped_primvar_names() {
    let dir = common::TempDir::new().unwrap();
    dir.write(
        "manifest.usda",
        r#"#usda 1.0
over "clip"
{
    float[] primvars:early
    float[] primvars:late
    float[] primvars:never
}
"#,
    );
    dir.write(
        "a.usda",
        r#"#usda 1.0
over "clip"
{
    float[] primvars:early.timeSamples = { 1: [1] }
}
"#,
    );
    dir.write(
        "b.usda",
        r#"#usda 1.0
over "clip"
{
    float[] primvars:late.timeSamples = { 10: [2] }
}
"#,
    );
    let root = dir.write(
        "root.usda",
        r#"#usda 1.0
def BasisCurves "hair" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./a.usda@, @./b.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/clip"
            double2[] active = [(1, 0), (10, 1)]
            double2[] times = [(1, 1), (10, 10)]
        }
    }
)
{
    int[] curveVertexCounts = [2]
    point3f[] points = [(0, 0, 0), (0, 1, 0)]
    float[] primvars:early
    float[] primvars:late
    float[] primvars:never
}
"#,
    );
    let stage = common::open(&root);
    let index = StageSceneIndex::new();
    index.set_stage(stage.clone());
    index.set_time(TimeCode::new(1.0));
    let schema = primvars(&index, "/hair");
    for (name, authored) in [("early", true), ("late", true), ("never", false)] {
        let attribute = stage.attribute(format!("/hair.primvars:{name}").as_str()).unwrap();
        assert_eq!(attribute.has_authored_value().unwrap(), authored, "{name} in openusd");
        assert_eq!(schema.primvar(name).is_some(), authored, "{name}");
    }
    assert_eq!(
        schema.primvar("early").unwrap().primvar_value().unwrap().value(0.0),
        Some(Value::FloatVec(vec![1.0]))
    );
}
