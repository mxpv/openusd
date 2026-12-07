//! The typed views over render settings: the flattened settings, their
//! products and the stage's settings data (`__usdRenderSettings`).

use crate::common;

use common::{p, stage};
use openusd::gf;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::hd::schema::RenderSettingsSchema;
use openusd_imaging::usd_imaging::StageSceneIndex;
use openusd_imaging::usd_imaging::render_settings_flattening::RenderSettingsFlatteningSceneIndex;
use openusd_imaging::usd_imaging::schema::UsdRenderSettingsSchema;

/// The flattened data of `/Render/settings` in `scene`.
fn settings_data(scene: &str) -> (common::TempDir, openusd_imaging::hd::data_source::ContainerHandle) {
    let (dir, usd) = stage(scene);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let flat = RenderSettingsFlatteningSceneIndex::new(stage_index);
    let data = flat.prim(&p("/Render/settings")).data.unwrap();
    (dir, data)
}

#[test]
fn settings_with_products() {
    let (_dir, data) = settings_data(common::render::SCENE);
    let settings = RenderSettingsSchema::get(&data).unwrap();
    assert_eq!(settings.camera(), Some(p("/cam")));
    assert_eq!(settings.rendering_color_space().unwrap(), "acescg");
    assert!(settings.namespaced_settings().is_some());

    let products = settings.render_products();
    assert_eq!(products.len(), 2);
    let (beauty, aovs) = (&products[0], &products[1]);
    assert_eq!(beauty.path(), Some(p("/Render/beauty")));
    assert_eq!(beauty.name().unwrap(), "beauty.exr");
    // The settings' resolution and camera, inherited.
    assert_eq!(beauty.resolution(), Some(gf::vec2i(1920, 1080)));
    assert_eq!(beauty.camera_prim(), Some(p("/cam")));
    // The product's own opinions.
    assert_eq!(aovs.path(), Some(p("/Render/aovs")));
    assert_eq!(aovs.resolution(), Some(gf::vec2i(960, 540)));
    assert_eq!(aovs.camera_prim(), Some(p("/cam2")));
}

#[test]
fn settings_without_products() {
    let (_dir, data) = settings_data(
        r#"#usda 1.0
def Scope "Render"
{
    def RenderSettings "settings"
    {
        int2 resolution = (640, 480)
        uniform token aspectRatioConformPolicy = "cropAperture"
    }
}
"#,
    );
    let settings = RenderSettingsSchema::get(&data).unwrap();
    assert!(settings.render_products().is_empty());
    assert_eq!(settings.camera(), None);
}

#[test]
fn schema_fallbacks() {
    let (_dir, data) = settings_data(common::render::SCENE);
    let settings = RenderSettingsSchema::get(&data).unwrap();
    let beauty = &settings.render_products()[0];
    // Unauthored, but UsdRender's schema gives them a fallback.
    assert_eq!(beauty.pixel_aspect_ratio(), Some(1.0));
    assert_eq!(beauty.data_window_ndc(), Some(gf::Vec4f::from([0.0, 0.0, 1.0, 1.0])));
    // A relationship has no fallback.
    let (_dir, data) = settings_data(
        r#"#usda 1.0
def Scope "Render"
{
    def RenderSettings "settings"
    {
    }
}
"#,
    );
    assert_eq!(RenderSettingsSchema::get(&data).unwrap().camera(), None);
}

/// The stage index's data of `/Render/settings` in `scene`, unflattened.
fn stage_settings_data(scene: &str) -> (common::TempDir, openusd_imaging::hd::data_source::ContainerHandle) {
    let (dir, usd) = stage(scene);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let data = stage_index.prim(&p("/Render/settings")).data.unwrap();
    (dir, data)
}

#[test]
fn stage_settings_authored() {
    let (_dir, data) = stage_settings_data(common::render::SCENE);
    let settings = UsdRenderSettingsSchema::get(&data).unwrap();
    assert_eq!(settings.resolution(), Some(gf::vec2i(1920, 1080)));
    assert_eq!(settings.camera(), Some(p("/cam")));
    assert_eq!(settings.rendering_color_space().unwrap(), "acescg");
    assert_eq!(settings.products(), Some(vec![p("/Render/beauty"), p("/Render/aovs")]));
    assert!(settings.namespaced_settings().is_some());
}

#[test]
fn stage_settings_fallbacks() {
    let (_dir, data) = stage_settings_data(
        r#"#usda 1.0
def Scope "Render"
{
    def RenderSettings "settings"
    {
        int2 resolution = (640, 480)
    }
}
"#,
    );
    let settings = UsdRenderSettingsSchema::get(&data).unwrap();
    assert_eq!(settings.resolution(), Some(gf::vec2i(640, 480)));
    // UsdRender's fallbacks.
    assert_eq!(settings.pixel_aspect_ratio(), Some(1.0));
    assert_eq!(settings.aspect_ratio_conform_policy().unwrap(), "expandAperture");
    assert_eq!(settings.data_window_ndc(), Some(gf::Vec4f::from([0.0, 0.0, 1.0, 1.0])));
    assert_eq!(settings.disable_motion_blur(), Some(false));
    // No camera target, no products.
    assert_eq!(settings.camera(), None);
    assert_eq!(settings.products(), Some(Vec::new()));
}

#[test]
fn not_render_settings() {
    let (_dir, usd) = stage(common::render::SCENE);
    let stage_index = StageSceneIndex::new();
    stage_index.set_stage(usd);
    let data = stage_index.prim(&p("/Render/beauty")).data.unwrap();
    assert!(UsdRenderSettingsSchema::get(&data).is_none());
}
