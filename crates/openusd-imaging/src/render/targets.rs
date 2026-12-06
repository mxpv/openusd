//! What a render renders, read from the terminal scene index.
//!
//! The active render settings prim (`sceneGlobals/activeRenderSettingsPrim`
//! at the absolute root) names the products, flattened with their vars into
//! its `renderSettings/renderProducts` by the render settings flattening.
//! A product renders through its own camera, else the settings', else the
//! primary camera (`sceneGlobals/primaryCameraPrim`). Without active
//! settings, a synthetic product renders the renderer's default AOV through
//! the primary camera. Every renderer resolves its targets this way.

use std::fmt;
use std::sync::Arc;

use crate::hd::data_source::{ContainerHandle, DataSource, locate};
use crate::hd::locator::Locator;
use crate::hd::scene_index::SceneIndex;
use crate::hd::schema::{RenderSettingsSchema, XformSchema, member, member_container, member_value};
use crate::hd::tokens::{render as r, scene_globals as g};
use openusd::{gf, sdf, tf, vt};

use crate::render::capabilities::AovDescriptor;
use crate::render::tokens::{aov, synthetic};
use crate::render::types::{PixelFormat, PixelRect, RenderError, RenderRequest};
use crate::usd_imaging::tokens::render::USD_RENDER_SETTINGS;

/// The view a render reads when it starts, as the terminal index gives it:
/// what its frames show. A field the index does not give is `None`.
///
/// Camera fields are `HdCameraSchema`'s (`camera/<name>`), in scene units
/// as the camera data gives them; the transform is the camera's
/// flattened `xform/matrix` (camera to world).
#[derive(Debug, Clone, PartialEq, Default)]
pub struct RenderView {
    /// The camera prim rendered through.
    pub camera: sdf::Path,
    pub transform: Option<gf::Mat4d>,
    /// `perspective` or `orthographic`.
    pub projection: Option<tf::Token>,
    pub horizontal_aperture: Option<f64>,
    pub vertical_aperture: Option<f64>,
    pub horizontal_aperture_offset: Option<f64>,
    pub vertical_aperture_offset: Option<f64>,
    pub focal_length: Option<f64>,
    /// Near and far.
    pub clipping_range: Option<(f64, f64)>,
    /// The product's image size, in pixels.
    pub resolution: (u32, u32),
    pub pixel_aspect_ratio: Option<f64>,
    pub aspect_ratio_conform_policy: Option<tf::Token>,
    /// The index's current frame (`sceneGlobals/currentFrame`).
    pub time: Option<f64>,
    /// The settings' `renderingColorSpace`.
    pub rendering_color_space: Option<tf::Token>,
}

impl RenderView {
    /// The view through `camera` at `resolution`, with the product's
    /// framing from `product` (its flattened entry, when there is one), the
    /// time from `root` and the colour space from `settings`.
    fn read(
        terminal: &dyn SceneIndex,
        camera: &sdf::Path,
        resolution: (u32, u32),
        product: Option<&ContainerHandle>,
        root: Option<&ContainerHandle>,
        settings: Option<&RenderSettingsSchema>,
    ) -> RenderView {
        let data = terminal.prim(camera).data;
        let field = |name: &str| {
            data.as_ref()
                .and_then(|d| locate(d, &Locator::new([CAMERA, name])))
                .and_then(|s| s.value())
        };
        let number = |name: &str| field(name).and_then(as_f64);
        let product_value = |name: &'static str| product.and_then(|e| member_value(e, name));
        RenderView {
            camera: camera.clone(),
            transform: data.as_ref().and_then(XformSchema::get).and_then(|x| x.matrix_value()),
            projection: field("projection").and_then(token),
            horizontal_aperture: number("horizontalAperture"),
            vertical_aperture: number("verticalAperture"),
            horizontal_aperture_offset: number("horizontalApertureOffset"),
            vertical_aperture_offset: number("verticalApertureOffset"),
            focal_length: number("focalLength"),
            clipping_range: field("clippingRange").and_then(|v| match v {
                vt::Value::Vec2f(r) => Some((f64::from(r.x), f64::from(r.y))),
                vt::Value::Vec2d(r) => Some((r.x, r.y)),
                _ => None,
            }),
            resolution,
            pixel_aspect_ratio: product_value(r::PIXEL_ASPECT_RATIO).and_then(as_f64),
            aspect_ratio_conform_policy: product_value(r::ASPECT_RATIO_CONFORM_POLICY).and_then(token),
            time: root
                .and_then(|d| locate(d, &Locator::new([g::SCENE_GLOBALS, g::CURRENT_FRAME])))
                .and_then(|s| s.value())
                .and_then(as_f64),
            rendering_color_space: settings.and_then(|s| s.rendering_color_space()),
        }
    }
}

/// One render var to render.
#[derive(Debug, Clone, PartialEq)]
pub struct VarTarget {
    /// The var's prim, where its output prim and frames are keyed.
    pub path: sdf::Path,
    /// The AOV it reads: its `sourceName`, else its prim's name.
    pub name: tf::Token,
    pub data_type: Option<tf::Token>,
    pub format: PixelFormat,
}

/// One product to render.
#[derive(Clone)]
pub struct ProductTarget {
    /// The product's prim, where its output prim is keyed.
    pub path: sdf::Path,
    /// The product's name (`beauty.exr`), where a renderer writing products
    /// writes it.
    pub name: Option<tf::Token>,
    pub camera: sdf::Path,
    /// The whole image.
    pub display_window: PixelRect,
    /// The pixels to render: the request's crop, else the product's data
    /// window (`dataWindowNDC`), else the whole image.
    pub data_window: PixelRect,
    pub vars: Vec<VarTarget>,
    /// The product's own renderer settings.
    pub namespaced_settings: Option<ContainerHandle>,
    /// The view the product renders, shared by its frames.
    pub view: Arc<RenderView>,
}

impl fmt::Debug for ProductTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProductTarget")
            .field("path", &self.path)
            .field("name", &self.name)
            .field("camera", &self.camera)
            .field("display_window", &self.display_window)
            .field("data_window", &self.data_window)
            .field("vars", &self.vars)
            .field("view", &self.view)
            .finish()
    }
}

/// Everything a render renders.
#[derive(Debug, Clone)]
pub struct RenderTargets {
    /// The active render settings prim, `None` for the synthetic product.
    pub settings: Option<sdf::Path>,
    pub products: Vec<ProductTarget>,
}

impl RenderTargets {
    /// The targets `terminal` and `request` select. `default_aov` and
    /// `default_resolution` make the synthetic product, rendered without
    /// active settings.
    ///
    /// Fails with [`RenderError::UnknownProduct`] for a requested product
    /// the active settings do not hold, [`RenderError::NoCamera`] when a
    /// product has no camera, and [`RenderError::InvalidRequest`] for a crop
    /// outside a product's image or a data window too large to render.
    pub fn resolve(
        terminal: &dyn SceneIndex,
        request: &RenderRequest,
        default_aov: &AovDescriptor,
        default_resolution: (u32, u32),
    ) -> Result<RenderTargets, RenderError> {
        let root = terminal.prim(&sdf::Path::abs_root()).data;
        let global = |field: &str| {
            root.as_ref()
                .and_then(|data| locate(data, &Locator::new([g::SCENE_GLOBALS, field])))
                .and_then(|source| source.value())
                .and_then(non_empty_path)
        };
        let primary_camera = global(g::PRIMARY_CAMERA_PRIM);
        let settings = global(g::ACTIVE_RENDER_SETTINGS_PRIM).and_then(|path| {
            let data = terminal.prim(&path).data?;
            RenderSettingsSchema::get(&data).map(|schema| (path, data, schema))
        });

        let mut products = match &settings {
            Some((_, data, schema)) => {
                let mut products: Vec<Candidate> = products_of(data)
                    .iter()
                    .filter_map(|entry| product(entry, schema.camera(), &primary_camera, default_resolution))
                    .collect();
                if products.is_empty() {
                    // Settings with no product: one product with the
                    // settings' image settings, as Hydra renders them.
                    let usd = member_container(data, USD_RENDER_SETTINGS);
                    let resolution = usd
                        .as_ref()
                        .and_then(|u| member_value(u, r::RESOLUTION))
                        .and_then(|v| match v {
                            vt::Value::Vec2i(r) => Some((r.x.max(0) as u32, r.y.max(0) as u32)),
                            _ => None,
                        })
                        .unwrap_or(default_resolution);
                    // The settings' own image settings frame it: its data
                    // window, pixel aspect ratio and conform policy, as a
                    // product's would.
                    let mut synthetic =
                        synthetic_product(default_aov, resolution, schema.camera().or(primary_camera.clone()))?;
                    if let Some(usd) = &usd {
                        synthetic.data_window = data_window(usd, synthetic.display_window);
                    }
                    synthetic.entry = usd;
                    products.push(synthetic);
                }
                products
            }
            None => vec![synthetic_product(
                default_aov,
                default_resolution,
                primary_camera.clone(),
            )?],
        };

        for requested in &request.products {
            if !products.iter().any(|p| p.path == *requested) {
                return Err(RenderError::UnknownProduct(requested.clone()));
            }
        }
        if !request.products.is_empty() {
            products.retain(|p| request.products.contains(&p.path));
        }

        let mut targets = Vec::with_capacity(products.len());
        for product in products {
            let Some(camera) = product.camera else {
                return Err(RenderError::NoCamera);
            };
            let data_window = match request.crop {
                Some(crop) if !product.display_window.contains(&crop) => {
                    return Err(RenderError::InvalidRequest(format!(
                        "the crop {crop:?} is outside {}'s image {:?}",
                        product.path, product.display_window
                    )));
                }
                Some(crop) => crop,
                None => product.data_window.ok_or_else(|| {
                    RenderError::InvalidRequest(format!("{}'s data window is out of range", product.path))
                })?,
            };
            if product
                .vars
                .iter()
                .any(|var| data_window.bytes(var.format.bytes_per_pixel()).is_none())
            {
                return Err(RenderError::InvalidRequest(format!(
                    "{}'s data window {data_window:?} is too large to render",
                    product.path
                )));
            }
            let view = RenderView::read(
                terminal,
                &camera,
                (product.display_window.width, product.display_window.height),
                product.entry.as_ref(),
                root.as_ref(),
                settings.as_ref().map(|(_, _, schema)| schema),
            );
            targets.push(ProductTarget {
                view: Arc::new(view),
                path: product.path,
                name: product.name,
                camera,
                display_window: product.display_window,
                data_window,
                vars: product.vars,
                namespaced_settings: product.namespaced_settings,
            });
        }
        Ok(RenderTargets {
            settings: settings.map(|(path, _, _)| path),
            products: targets,
        })
    }

    /// Every var, in product order, each once.
    pub fn vars(&self) -> Vec<&VarTarget> {
        let mut vars: Vec<&VarTarget> = Vec::new();
        for var in self.products.iter().flat_map(|p| &p.vars) {
            if !vars.iter().any(|v| v.path == var.path) {
                vars.push(var);
            }
        }
        vars
    }
}

/// A product before its camera is checked.
struct Candidate {
    path: sdf::Path,
    name: Option<tf::Token>,
    camera: Option<sdf::Path>,
    display_window: PixelRect,
    /// `None` for an authored window out of range.
    data_window: Option<PixelRect>,
    vars: Vec<VarTarget>,
    namespaced_settings: Option<ContainerHandle>,
    /// The product's flattened entry, for its framing.
    entry: Option<ContainerHandle>,
}

fn non_empty_path(value: vt::Value) -> Option<sdf::Path> {
    match value {
        vt::Value::Path(path) if !path.is_empty() => Some(path),
        _ => None,
    }
}

fn token(value: vt::Value) -> Option<tf::Token> {
    match value {
        vt::Value::Token(t) => Some(t),
        vt::Value::String(s) => Some(tf::Token::from(s)),
        _ => None,
    }
}

/// The containers of a vector member.
fn containers(container: &ContainerHandle, name: &'static str) -> Vec<ContainerHandle> {
    let Some(DataSource::Vector(vector)) = member(container, name) else {
        return Vec::new();
    };
    (0..vector.len())
        .filter_map(|i| vector.get(i)?.as_container().cloned())
        .collect()
}

/// The flattened products of a settings prim's data.
fn products_of(data: &ContainerHandle) -> Vec<ContainerHandle> {
    match locate(data, &Locator::new([r::RENDER_SETTINGS])) {
        Some(DataSource::Container(settings)) => containers(&settings, r::RENDER_PRODUCTS),
        _ => Vec::new(),
    }
}

/// The product a flattened entry describes, `None` for an entry with no
/// path to key it by.
fn product(
    entry: &ContainerHandle,
    settings_camera: Option<sdf::Path>,
    primary_camera: &Option<sdf::Path>,
    default_resolution: (u32, u32),
) -> Option<Candidate> {
    let path = member_value(entry, r::PATH).and_then(non_empty_path)?;
    let (width, height) = match member_value(entry, r::RESOLUTION) {
        Some(vt::Value::Vec2i(r)) => (r.x.max(0) as u32, r.y.max(0) as u32),
        _ => default_resolution,
    };
    let display_window = PixelRect::of_size(width, height);
    let data_window = data_window(entry, display_window);
    let vars = containers(entry, r::RENDER_VARS)
        .iter()
        .filter_map(|var| {
            let path = member_value(var, r::PATH).and_then(non_empty_path)?;
            let data_type = member_value(var, r::DATA_TYPE).and_then(token);
            let name = member_value(var, r::SOURCE_NAME)
                .and_then(token)
                .filter(|n| !n.as_str().is_empty())
                .unwrap_or_else(|| tf::Token::from(path.name().unwrap_or_default()));
            // Identifiers are 32-bit integers whatever the type authored, as
            // Hydra's `HdFormatInt32` id AOVs.
            let format = if aov::is_identifier(name.as_str()) {
                PixelFormat::I32
            } else {
                data_type
                    .as_ref()
                    .map_or(PixelFormat::F32x4, |t| PixelFormat::for_data_type(t.as_str()))
            };
            Some(VarTarget {
                path,
                name,
                data_type,
                format,
            })
        })
        .collect();
    Some(Candidate {
        name: member_value(entry, r::NAME).and_then(token),
        camera: member_value(entry, r::CAMERA_PRIM)
            .and_then(non_empty_path)
            .or(settings_camera)
            .or(primary_camera.clone()),
        path,
        display_window,
        data_window,
        vars,
        namespaced_settings: member_container(entry, r::NAMESPACED_SETTINGS),
        entry: Some(entry.clone()),
    })
}

/// The data window `container`'s `dataWindowNDC` gives in `display`, the
/// whole display without one. `None` for a window out of range.
fn data_window(container: &ContainerHandle, display: PixelRect) -> Option<PixelRect> {
    match member_value(container, r::DATA_WINDOW_NDC) {
        Some(vt::Value::Vec4f(ndc)) => ndc_window(display, [ndc.x, ndc.y, ndc.z, ndc.w]),
        _ => Some(display),
    }
}

/// The product rendering `aov` without render settings. Fails when the
/// AOV's name is no prim name, so its var has no path of its own.
fn synthetic_product(
    aov: &AovDescriptor,
    resolution: (u32, u32),
    camera: Option<sdf::Path>,
) -> Result<Candidate, RenderError> {
    let product = sdf::path(synthetic::PRODUCT).unwrap_or_else(|_| sdf::Path::abs_root());
    let var = product
        .append_child(aov.name.as_str())
        .map_err(|_| RenderError::Failed(format!("the default AOV {} is not a prim name", aov.name.as_str())))?;
    let window = PixelRect::of_size(resolution.0, resolution.1);
    Ok(Candidate {
        path: product,
        name: None,
        camera,
        display_window: window,
        data_window: Some(window),
        vars: vec![VarTarget {
            path: var,
            name: aov.name.clone(),
            data_type: None,
            format: aov.format,
        }],
        namespaced_settings: None,
        entry: None,
    })
}

/// The pixels an NDC window (`xmin, ymin, xmax, ymax`, y up) covers: those
/// whose centres lie inside it, each edge rounded to the nearest pixel as
/// hdPrman rounds it. A window past the unit square reaches past the
/// display window (overscan). `None` when an edge is not finite, or an
/// origin or extent is past what an `i32` holds (a render buffer's
/// dimensions are `i32`s).
fn ndc_window(display: PixelRect, [xmin, ymin, xmax, ymax]: [f32; 4]) -> Option<PixelRect> {
    let (w, h) = (display.width as f32, display.height as f32);
    let x0 = f64::from((xmin * w).round());
    let x1 = f64::from((xmax * w).round());
    let y0 = f64::from(h - (ymax * h).round());
    let y1 = f64::from(h - (ymin * h).round());
    if ![x0, x1, y0, y1].iter().all(|v| v.is_finite()) {
        return None;
    }
    let int = |v: f64| {
        (f64::from(i32::MIN)..=f64::from(i32::MAX))
            .contains(&v)
            .then_some(v as i32)
    };
    Some(PixelRect {
        x: int(x0)?,
        y: int(y0)?,
        width: int((x1 - x0).max(0.0))? as u32,
        height: int((y1 - y0).max(0.0))? as u32,
    })
}

/// `HdCameraSchema`'s container.
const CAMERA: &str = "camera";

fn as_f64(value: vt::Value) -> Option<f64> {
    match value {
        vt::Value::Float(f) => Some(f64::from(f)),
        vt::Value::Double(d) => Some(d),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_ndc_window() {
        let display = PixelRect::of_size(8, 4);
        assert_eq!(ndc_window(display, [0.0, 0.0, 1.0, 1.0]), Some(display));
    }

    #[test]
    fn pixel_centres_inside() {
        // Centres 0.5 to 3.5: only 1.5 and 2.5 lie in 0.8 to 3.2.
        let display = PixelRect::of_size(4, 4);
        let window = ndc_window(display, [0.2, 0.0, 0.8, 1.0]).unwrap();
        assert_eq!((window.x, window.width), (1, 2));
    }

    #[test]
    fn overscan_kept() {
        let display = PixelRect::of_size(8, 4);
        assert_eq!(
            ndc_window(display, [-0.25, -0.25, 1.25, 1.25]),
            Some(PixelRect {
                x: -2,
                y: -1,
                width: 12,
                height: 6
            })
        );
    }

    #[test]
    fn unrepresentable_window() {
        let display = PixelRect::of_size(8, 4);
        assert_eq!(ndc_window(display, [f32::NAN, 0.0, 1.0, 1.0]), None);
        assert_eq!(ndc_window(display, [-1e10, 0.0, 1.0, 1.0]), None);
        assert_eq!(ndc_window(display, [0.0, 0.0, f32::NAN, 1.0]), None);
        assert_eq!(ndc_window(PixelRect::of_size(1 << 30, 1), [0.0, 0.0, 2.0, 1.0]), None);
    }

    #[test]
    fn the_top_left_quarter() {
        let display = PixelRect::of_size(8, 4);
        assert_eq!(
            ndc_window(display, [0.0, 0.5, 0.5, 1.0]),
            Some(PixelRect {
                x: 0,
                y: 0,
                width: 4,
                height: 2
            })
        );
    }
}
