//! Shared fixtures for the render control tests.

use std::fs;
use std::path::Path;
use std::rc::Rc;

use super::{TempDir, stage_builder};
use openusd::usd::{InitialLoadSet, Stage};
use openusd_imaging::hd::scene_index::SceneIndexHandle;
use openusd_imaging::hdsi::SceneGlobalsSceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;
use openusd_imaging::usd_imaging::chain;

/// Two products over three vars, small images, product names in `{dir}`.
pub const SETTINGS_SCENE: &str = r#"#usda 1.0
(
    renderSettingsPrimPath = "/Render/settings"
)
def Camera "cam"
{
}
def Camera "cam2"
{
}
def Mesh "geo"
{
    uniform bool doubleSided = 0
}
def Scope "Render"
{
    def RenderSettings "settings"
    {
        rel camera = </cam>
        int2 resolution = (8, 4)
        int test:quality = 64
        int test:seed = 1
        rel products = [</Render/beauty>, </Render/aovs>]
    }
    def RenderProduct "beauty"
    {
        token productName = "{dir}/beauty.raw"
        rel orderedVars = [</Render/color>, </Render/depth>]
    }
    def RenderProduct "aovs"
    {
        rel camera = </cam2>
        int2 resolution = (4, 2)
        token productName = "{dir}/aovs.raw"
        rel orderedVars = </Render/normal>
    }
    def RenderVar "color"
    {
        token dataType = "color3f"
        string sourceName = "Ci"
    }
    def RenderVar "depth"
    {
        token dataType = "float"
        string sourceName = "z"
    }
    def RenderVar "normal"
    {
        token dataType = "normal3f"
        string sourceName = "N"
    }
}
"#;

/// Cameras and a mesh, no render settings.
pub const CAMERA_SCENE: &str = r#"#usda 1.0
def Camera "cam"
{
}
def Mesh "geo"
{
    uniform bool doubleSided = 0
}
"#;

/// A scene opened from `text` (`{dir}` replaced by its directory, with
/// forward slashes so a Windows path survives the string literal), its
/// stage index, and the standard chain under a scene globals filter.
pub struct Scene {
    pub dir: TempDir,
    pub stage: Stage,
    pub stage_index: Rc<StageSceneIndex>,
    pub globals: Rc<SceneGlobalsSceneIndex>,
    pub terminal: SceneIndexHandle,
}

impl Scene {
    pub fn new(text: &str) -> Self {
        let dir = TempDir::new().unwrap();
        let root = dir.path().join("root.usda");
        fs::write(&root, text.replace("{dir}", &slashed(dir.path()))).unwrap();
        let stage = stage_builder()
            .load(InitialLoadSet::LoadAll)
            .open(root.to_str().unwrap())
            .unwrap();
        let stage_index = StageSceneIndex::new();
        stage_index.set_stage(stage.clone());
        let globals = SceneGlobalsSceneIndex::new(chain::standard(stage_index.clone()));
        let terminal: SceneIndexHandle = globals.clone();
        Self {
            dir,
            stage,
            stage_index,
            globals,
            terminal,
        }
    }

    /// `name` in the scene's directory, as `{dir}` spells it.
    pub fn file(&self, name: &str) -> String {
        format!("{}/{name}", slashed(self.dir.path()))
    }

    /// The stage's edits, applied to the stage index.
    pub fn apply(&self) {
        self.stage_index.apply_pending_updates();
    }
}

/// `path` with forward slashes, which every platform's file APIs accept and a
/// USD string literal keeps as written.
fn slashed(path: &Path) -> String {
    path.to_str().unwrap().replace('\\', "/")
}
