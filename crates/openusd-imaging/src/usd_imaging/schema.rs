//! UsdImaging's typed views over the data its stage scene index exposes,
//! before any filter flattens it.

use openusd::{gf, sdf, tf, vt};

use crate::hd::data_source::ContainerHandle;
use crate::hd::schema::{member_container, member_value};
use crate::hd::tokens::render as t;
use crate::usd_imaging::tokens::render as u;

/// `UsdImagingUsdRenderSettingsSchema` (`__usdRenderSettings`): a render
/// settings prim's own data, as the stage scene index gives it. The settings'
/// image settings live here, and nowhere else when the settings have no
/// product: `HdRenderSettingsSchema` only gives them through its products.
pub struct UsdRenderSettingsSchema(ContainerHandle);

impl UsdRenderSettingsSchema {
    /// The `__usdRenderSettings` of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, u::USD_RENDER_SETTINGS).map(Self)
    }

    /// The container read.
    pub fn container(&self) -> &ContainerHandle {
        &self.0
    }

    /// The image's size in pixels.
    pub fn resolution(&self) -> Option<gf::Vec2i> {
        member_value(&self.0, t::RESOLUTION)?.try_as_vec_2i()
    }

    /// A pixel's width over its height.
    pub fn pixel_aspect_ratio(&self) -> Option<f32> {
        member_value(&self.0, t::PIXEL_ASPECT_RATIO)?.try_as_float()
    }

    /// How the camera's aperture is fit to the image's aspect ratio.
    pub fn aspect_ratio_conform_policy(&self) -> Option<tf::Token> {
        member_value(&self.0, t::ASPECT_RATIO_CONFORM_POLICY)?.try_as_token()
    }

    /// The rendered region, in normalized device coordinates.
    pub fn data_window_ndc(&self) -> Option<gf::Vec4f> {
        member_value(&self.0, t::DATA_WINDOW_NDC)?.try_as_vec_4f()
    }

    /// Whether motion blur is off.
    pub fn disable_motion_blur(&self) -> Option<bool> {
        member_value(&self.0, t::DISABLE_MOTION_BLUR)?.try_as_bool()
    }

    /// Whether depth of field is off.
    pub fn disable_depth_of_field(&self) -> Option<bool> {
        member_value(&self.0, t::DISABLE_DEPTH_OF_FIELD)?.try_as_bool()
    }

    /// The camera relationship's first target.
    pub fn camera(&self) -> Option<sdf::Path> {
        member_value(&self.0, t::CAMERA)?.try_as_path()
    }

    /// The purposes of the prims that render.
    pub fn included_purposes(&self) -> Option<vt::Array<tf::Token>> {
        member_value(&self.0, t::INCLUDED_PURPOSES)?.try_as_token_vec()
    }

    /// The material binding purposes to resolve, strongest first.
    pub fn material_binding_purposes(&self) -> Option<vt::Array<tf::Token>> {
        member_value(&self.0, t::MATERIAL_BINDING_PURPOSES)?.try_as_token_vec()
    }

    /// The color space rendering happens in.
    pub fn rendering_color_space(&self) -> Option<tf::Token> {
        member_value(&self.0, t::RENDERING_COLOR_SPACE)?.try_as_token()
    }

    /// The products relationship's targets, in its order. A stage's settings
    /// prim gives an empty array when the relationship has no target.
    pub fn products(&self) -> Option<Vec<sdf::Path>> {
        member_value(&self.0, u::PRODUCTS)?.try_as_path_vec()
    }

    /// Renderer settings by full name (`myRenderer:samplesPerPixel`).
    pub fn namespaced_settings(&self) -> Option<ContainerHandle> {
        member_container(&self.0, t::NAMESPACED_SETTINGS)
    }
}
