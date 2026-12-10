//! Typed views over prim containers, one per Hydra schema (`mesh`,
//! `primvars`, `xform`, ...).
//!
//! A view wraps the container a schema's token names and reads its members
//! by name, as Hydra's schema classes do. Every accessor answers `None` when
//! the member is absent.

use std::rc::Rc;

use openusd::{gf, sdf, tf, vt};

use crate::hd::data_source::retained::{RetainedContainer, container, value};
use crate::hd::data_source::{ContainerHandle, DataSource, Sampled, SampledHandle, merged_sample_times};
use crate::hd::locator::Locator;
use crate::hd::tokens;

/// `HdXformSchema`: a prim's local transform.
pub struct XformSchema(pub(crate) ContainerHandle);

impl XformSchema {
    /// The `xform` schema of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::xform::XFORM).map(Self)
    }

    /// The local matrix, sampled.
    pub fn matrix(&self) -> Option<SampledHandle> {
        member_sampled(&self.0, tokens::xform::MATRIX)
    }

    /// The local matrix at the index's time.
    pub fn matrix_value(&self) -> Option<gf::Mat4d> {
        self.matrix()?.value(0.0)?.try_as_matrix_4d()
    }

    /// Whether the prim ignores its parent's transform.
    pub fn reset_xform_stack(&self) -> Option<bool> {
        member_value(&self.0, tokens::xform::RESET_XFORM_STACK)?.try_as_bool()
    }
}

/// `HdMeshSchema`: a mesh's topology and how it subdivides.
pub struct MeshSchema(ContainerHandle);

impl MeshSchema {
    /// The `mesh` schema of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::mesh::MESH).map(Self)
    }

    /// The faces and their vertices.
    pub fn topology(&self) -> Option<MeshTopologySchema> {
        member_container(&self.0, tokens::mesh::TOPOLOGY).map(MeshTopologySchema)
    }

    /// The subdivision scheme (`catmullClark`, `none`, ...).
    pub fn subdivision_scheme(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::mesh::SUBDIVISION_SCHEME)?.try_as_token()
    }

    /// The creases, corners and rules subdivision follows.
    pub fn subdivision_tags(&self) -> Option<SubdivisionTagsSchema> {
        member_container(&self.0, tokens::mesh::SUBDIVISION_TAGS).map(SubdivisionTagsSchema)
    }

    /// Whether both sides of each face render.
    pub fn double_sided(&self) -> Option<bool> {
        member_value(&self.0, tokens::mesh::DOUBLE_SIDED)?.try_as_bool()
    }
}

/// `HdMeshTopologySchema`: a mesh's faces.
pub struct MeshTopologySchema(ContainerHandle);

impl MeshTopologySchema {
    /// The number of vertices of each face.
    pub fn face_vertex_counts(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::mesh::FACE_VERTEX_COUNTS)?.try_as_int_vec()
    }

    /// The point index of each face's vertices, face after face.
    pub fn face_vertex_indices(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::mesh::FACE_VERTEX_INDICES)?.try_as_int_vec()
    }

    /// The faces that are holes.
    pub fn hole_indices(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::mesh::HOLE_INDICES)?.try_as_int_vec()
    }

    /// The winding order (`rightHanded` or `leftHanded`).
    pub fn orientation(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::mesh::ORIENTATION)?.try_as_token()
    }
}

/// `HdSubdivisionTagsSchema`: what subdivision keeps sharp, and its rules.
pub struct SubdivisionTagsSchema(ContainerHandle);

impl SubdivisionTagsSchema {
    /// How boundary edges and corners interpolate.
    pub fn interpolate_boundary(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::mesh::INTERPOLATE_BOUNDARY)?.try_as_token()
    }

    /// How face-varying data interpolates.
    pub fn face_varying_linear_interpolation(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::mesh::FACE_VARYING_LINEAR_INTERPOLATION)?.try_as_token()
    }

    /// The rule for triangles under Catmull-Clark.
    pub fn triangle_subdivision_rule(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::mesh::TRIANGLE_SUBDIVISION_RULE)?.try_as_token()
    }

    /// The points that are sharp corners.
    pub fn corner_indices(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::mesh::CORNER_INDICES)?.try_as_int_vec()
    }

    /// The sharpness of each corner.
    pub fn corner_sharpnesses(&self) -> Option<vt::Array<f32>> {
        member_value(&self.0, tokens::mesh::CORNER_SHARPNESSES)?.try_as_float_vec()
    }

    /// The points of each crease, crease after crease.
    pub fn crease_indices(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::mesh::CREASE_INDICES)?.try_as_int_vec()
    }

    /// The number of points of each crease.
    pub fn crease_lengths(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::mesh::CREASE_LENGTHS)?.try_as_int_vec()
    }

    /// The sharpness of each crease, or of each of its edges.
    pub fn crease_sharpnesses(&self) -> Option<vt::Array<f32>> {
        member_value(&self.0, tokens::mesh::CREASE_SHARPNESSES)?.try_as_float_vec()
    }
}

/// `HdPrimvarsSchema`: a prim's primvars by name.
pub struct PrimvarsSchema(ContainerHandle);

impl PrimvarsSchema {
    /// The `primvars` schema of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::primvars::PRIMVARS).map(Self)
    }

    /// The names of the prim's primvars.
    pub fn names(&self) -> Vec<tf::Token> {
        self.0.names()
    }

    /// The primvar `name`.
    pub fn primvar(&self, name: &str) -> Option<PrimvarSchema> {
        let primvar = self.0.get(&tf::Token::from(name))?;
        primvar.as_container().cloned().map(PrimvarSchema)
    }
}

/// `HdPrimvarSchema`: one primvar.
pub struct PrimvarSchema(pub(crate) ContainerHandle);

impl PrimvarSchema {
    /// Whether the primvar holds its values and the indices into them
    /// (`IsIndexed`).
    pub fn is_indexed(&self) -> bool {
        member(&self.0, tokens::primvars::INDEXED_PRIMVAR_VALUE).is_some()
            && member(&self.0, tokens::primvars::INDICES).is_some()
    }

    /// The primvar's value with its indices applied (`GetPrimvarValue`,
    /// `GetFlattenedPrimvarValue`): `primvarValue` when present, else
    /// `indexedPrimvarValue` read through `indices`, one element per index.
    /// An index out of range reads the element type's value-initialized
    /// element ([`vt::Value::gather_or_init`]), and empty indices leave the
    /// values as they are. `None` when `indices` does not hold an int array.
    pub fn primvar_value(&self) -> Option<SampledHandle> {
        if let Some(value) = member_sampled(&self.0, tokens::primvars::PRIMVAR_VALUE) {
            return Some(value);
        }
        let values = member_sampled(&self.0, tokens::primvars::INDEXED_PRIMVAR_VALUE)?;
        let indices = member_sampled(&self.0, tokens::primvars::INDICES)?;
        // Hydra flattens only through int-array indices.
        // TODO(perf): Hydra tells the indices' type from the data source's
        // static type (`HdIntArrayDataSource::Cast`). A `Sampled` that
        // reports its value kind would answer this without reading, and
        // copying, the indices.
        if !indices.value(0.0).is_some_and(|i| i.is_int_vec()) {
            return None;
        }
        Some(Rc::new(Flattened { values, indices }))
    }

    /// The values before indices apply (`GetIndexedPrimvarValue`): those of
    /// `indexedPrimvarValue` for an indexed primvar, else `primvarValue`.
    pub fn indexed_primvar_value(&self) -> Option<SampledHandle> {
        let name = if self.is_indexed() {
            tokens::primvars::INDEXED_PRIMVAR_VALUE
        } else {
            tokens::primvars::PRIMVAR_VALUE
        };
        member_sampled(&self.0, name)
    }

    /// The position in the values of each element.
    pub fn indices(&self) -> Option<vt::Array<i32>> {
        member_value(&self.0, tokens::primvars::INDICES)?.try_as_int_vec()
    }

    /// How the values spread over the prim (`vertex`, `faceVarying`, ...).
    pub fn interpolation(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::primvars::INTERPOLATION)?.try_as_token()
    }

    /// What the values mean (`point`, `normal`, `color`, ...).
    pub fn role(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::primvars::ROLE)?.try_as_token()
    }

    /// The number of values each element has.
    pub fn element_size(&self) -> Option<i32> {
        member_value(&self.0, tokens::primvars::ELEMENT_SIZE)?.try_as_int()
    }

    /// The color space the values are in.
    pub fn color_space(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::primvars::COLOR_SPACE)?.try_as_token()
    }
}

/// An indexed primvar's values read through its indices, as C++ Hydra's
/// `_HdDataSourceFlattenedPrimvarValue` reads them.
struct Flattened {
    values: SampledHandle,
    indices: SampledHandle,
}

impl Sampled for Flattened {
    /// The values at each index. `None` when the indices are not an int
    /// array, as Hydra builds no flattened value over them.
    ///
    /// A value that is not an array, or not of a type Hydra's `VtVisitValue`
    /// dispatches on ([`vt::ValueKind::is_vt_value_type`]), is answered as
    /// it is.
    fn value(&self, offset: f32) -> Option<vt::Value> {
        let values = self.values.value(offset)?;
        let indices = self.indices.value(offset)?.try_as_int_vec()?;
        if indices.is_empty() || !vt::ValueKind::from(&values).is_vt_value_type() {
            return Some(values);
        }
        // A negative index is out of range, as one past the end is.
        let positions = indices.iter().map(|&i| usize::try_from(i).unwrap_or(usize::MAX));
        Some(values.gather_or_init(positions).unwrap_or(values))
    }

    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        merged_sample_times([&self.values, &self.indices], start, end)
    }
}

/// `HdVisibilitySchema`.
pub struct VisibilitySchema(pub(crate) ContainerHandle);

impl VisibilitySchema {
    /// The `visibility` schema of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::imageable::VISIBILITY).map(Self)
    }

    /// Whether the prim is visible. Absent, it inherits its parent's
    /// visibility, which a flattening scene index resolves.
    pub fn visibility(&self) -> Option<bool> {
        member_value(&self.0, tokens::imageable::VISIBILITY)?.try_as_bool()
    }
}

/// `HdPurposeSchema`.
pub struct PurposeSchema(pub(crate) ContainerHandle);

impl PurposeSchema {
    /// The `purpose` schema of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::imageable::PURPOSE).map(Self)
    }

    /// The purpose (`default`, `render`, `proxy`, `guide`).
    pub fn purpose(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::imageable::PURPOSE)?.try_as_token()
    }

    /// Whether descendants without a purpose of their own take this one.
    pub fn inheritable(&self) -> Option<bool> {
        member_value(&self.0, tokens::imageable::INHERITABLE)?.try_as_bool()
    }

    /// The purpose to use when nothing up the hierarchy gives one.
    pub fn fallback(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::imageable::FALLBACK)?.try_as_token()
    }
}

/// `HdExtentSchema`.
pub struct ExtentSchema(ContainerHandle);

impl ExtentSchema {
    /// The `extent` schema of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::imageable::EXTENT).map(Self)
    }

    /// The bounds' lower corner, in the prim's space.
    pub fn min(&self) -> Option<gf::Vec3d> {
        member_value(&self.0, tokens::imageable::MIN)?.try_as_vec_3d()
    }

    /// The bounds' upper corner, in the prim's space.
    pub fn max(&self) -> Option<gf::Vec3d> {
        member_value(&self.0, tokens::imageable::MAX)?.try_as_vec_3d()
    }
}

/// `HdDependencySchema`: one declared dependency. When the depended-on prim
/// is dirtied at a locator intersecting the depended-on locator, the
/// declaring prim is dirty at the affected locator.
pub struct DependencySchema(ContainerHandle);

impl DependencySchema {
    /// A dependency as a data source (`HdDependencySchema::Builder`). The
    /// depended-on prim is the declaring prim itself when `None` (Hydra's
    /// empty path).
    pub fn build(depended_on_prim_path: Option<&sdf::Path>, depended_on: &Locator, affected: &Locator) -> DataSource {
        let mut entries: Vec<(&str, DataSource)> = Vec::with_capacity(3);
        if let Some(path) = depended_on_prim_path {
            entries.push((
                tokens::dependencies::DEPENDED_ON_PRIM_PATH,
                value(vt::Value::Path(path.clone())),
            ));
        }
        entries.push((
            tokens::dependencies::DEPENDED_ON_DATA_SOURCE_LOCATOR,
            value(depended_on.to_value()),
        ));
        entries.push((
            tokens::dependencies::AFFECTED_DATA_SOURCE_LOCATOR,
            value(affected.to_value()),
        ));
        container(entries)
    }

    /// The depended-on prim, `None` for the declaring prim itself.
    pub fn depended_on_prim_path(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::dependencies::DEPENDED_ON_PRIM_PATH)?.try_as_path()
    }

    /// The depended-on locator. Where it is absent, Hydra's dependency
    /// forwarding reads the empty locator.
    pub fn depended_on_data_source_locator(&self) -> Option<Locator> {
        member_value(&self.0, tokens::dependencies::DEPENDED_ON_DATA_SOURCE_LOCATOR).and_then(Locator::from_value)
    }

    /// The affected locator on the declaring prim. Where it is absent,
    /// Hydra's dependency forwarding reads the empty locator.
    pub fn affected_data_source_locator(&self) -> Option<Locator> {
        member_value(&self.0, tokens::dependencies::AFFECTED_DATA_SOURCE_LOCATOR).and_then(Locator::from_value)
    }
}

/// `HdDependenciesSchema` (`__dependencies`): a prim's dependencies by name.
pub struct DependenciesSchema(ContainerHandle);

impl DependenciesSchema {
    /// The `__dependencies` of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::dependencies::DEPENDENCIES).map(Self)
    }

    /// Each named dependency that is a container, in name order of the
    /// container (`GetEntries`).
    pub fn entries(&self) -> Vec<(tf::Token, DependencySchema)> {
        self.0
            .names()
            .into_iter()
            .filter_map(|name| {
                let entry = self.0.get(&name)?.as_container()?.clone();
                Some((name, DependencySchema(entry)))
            })
            .collect()
    }
}

/// `HdCoordSysBindingSchema` (`coordSysBinding`): the coordinate systems a
/// prim binds, each name to the path of the prim it designates.
pub struct CoordSysBindingSchema(ContainerHandle);

impl CoordSysBindingSchema {
    /// The `coordSysBinding` of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::coord_sys::COORD_SYS_BINDING).map(Self)
    }

    /// The names bound, in the container's order.
    pub fn names(&self) -> Vec<tf::Token> {
        self.0.names()
    }

    /// The path the binding of `name` designates (`GetCoordSysBinding`).
    pub fn binding(&self, name: &str) -> Option<sdf::Path> {
        self.0.get(&tf::Token::from(name))?.value()?.try_as_path()
    }

    /// Every binding that names a path, in the container's order.
    pub fn bindings(&self) -> Vec<(tf::Token, sdf::Path)> {
        self.names()
            .into_iter()
            .filter_map(|name| {
                let path = self.0.get(&name)?.value()?.try_as_path()?;
                Some((name, path))
            })
            .collect()
    }
}

/// `HdCoordSysSchema` (`coordSys`): a `coordSys` prim's name.
pub struct CoordSysSchema(ContainerHandle);

impl CoordSysSchema {
    /// The `coordSys` of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::coord_sys::COORD_SYS).map(Self)
    }

    /// The coordinate system's name.
    pub fn name(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::coord_sys::NAME)?.try_as_token()
    }
}

/// `HdRenderSettingsSchema` (`renderSettings`): a render settings prim's
/// flattened settings: the camera, what renders, the renderer's settings
/// and the products.
pub struct RenderSettingsSchema(ContainerHandle);

impl RenderSettingsSchema {
    /// The `renderSettings` of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::render::RENDER_SETTINGS).map(Self)
    }

    /// Whether these are the settings the scene renders with.
    pub fn active(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::ACTIVE)?.try_as_bool()
    }

    /// The camera prim.
    pub fn camera(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::render::CAMERA)?.try_as_path()
    }

    /// Renderer settings by full name (`myRenderer:samplesPerPixel`).
    pub fn namespaced_settings(&self) -> Option<ContainerHandle> {
        member_container(&self.0, tokens::render::NAMESPACED_SETTINGS)
    }

    /// The purposes of the prims that render.
    pub fn included_purposes(&self) -> Option<vt::Array<tf::Token>> {
        member_value(&self.0, tokens::render::INCLUDED_PURPOSES)?.try_as_token_vec()
    }

    /// The material binding purposes to resolve, strongest first.
    pub fn material_binding_purposes(&self) -> Option<vt::Array<tf::Token>> {
        member_value(&self.0, tokens::render::MATERIAL_BINDING_PURPOSES)?.try_as_token_vec()
    }

    /// The color space rendering happens in.
    pub fn rendering_color_space(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::render::RENDERING_COLOR_SPACE)?.try_as_token()
    }

    /// The union of the products' shutter intervals, in frames.
    pub fn unioned_sampling_interval(&self) -> Option<gf::Vec2d> {
        member_value(&self.0, tokens::render::UNIONED_SAMPLING_INTERVAL)?.try_as_vec_2d()
    }

    /// Whether motion blur is off.
    pub fn disable_motion_blur(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_MOTION_BLUR)?.try_as_bool()
    }

    /// Whether depth of field is off.
    pub fn disable_depth_of_field(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_DEPTH_OF_FIELD)?.try_as_bool()
    }

    /// The products, in the settings' order.
    pub fn render_products(&self) -> Vec<RenderProductSchema> {
        let Some(DataSource::Vector(products)) = member(&self.0, tokens::render::RENDER_PRODUCTS) else {
            return Vec::new();
        };
        (0..products.len())
            .filter_map(|i| products.get(i)?.as_container().cloned())
            .map(RenderProductSchema)
            .collect()
    }
}

/// `HdRenderProductSchema`: one entry of `renderSettings/renderProducts`,
/// each field the product's own opinion or else the settings'. The image
/// settings (resolution, pixel aspect ratio, conform policy, data window)
/// live here, resolved over the settings'.
pub struct RenderProductSchema(ContainerHandle);

impl RenderProductSchema {
    /// The product prim.
    pub fn path(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::render::PATH)?.try_as_path()
    }

    /// The product type (`raster`, ...).
    pub fn product_type(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::render::TYPE)?.try_as_token()
    }

    /// The product name (`beauty.exr`).
    pub fn name(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::render::NAME)?.try_as_token()
    }

    /// The camera the product renders from.
    pub fn camera_prim(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::render::CAMERA_PRIM)?.try_as_path()
    }

    /// The image size in pixels.
    pub fn resolution(&self) -> Option<gf::Vec2i> {
        member_value(&self.0, tokens::render::RESOLUTION)?.try_as_vec_2i()
    }

    /// The width of a pixel over its height.
    pub fn pixel_aspect_ratio(&self) -> Option<f32> {
        member_value(&self.0, tokens::render::PIXEL_ASPECT_RATIO)?.try_as_float()
    }

    /// How the camera's aperture fits an image of another aspect ratio.
    pub fn aspect_ratio_conform_policy(&self) -> Option<tf::Token> {
        member_value(&self.0, tokens::render::ASPECT_RATIO_CONFORM_POLICY)?.try_as_token()
    }

    /// The camera aperture, conformed to the image's aspect ratio.
    pub fn aperture_size(&self) -> Option<gf::Vec2f> {
        member_value(&self.0, tokens::render::APERTURE_SIZE)?.try_as_vec_2f()
    }

    /// The region of the image to render, in normalized coordinates.
    pub fn data_window_ndc(&self) -> Option<gf::Vec4f> {
        member_value(&self.0, tokens::render::DATA_WINDOW_NDC)?.try_as_vec_4f()
    }

    /// Whether motion blur is off.
    pub fn disable_motion_blur(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_MOTION_BLUR)?.try_as_bool()
    }

    /// Whether depth of field is off.
    pub fn disable_depth_of_field(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_DEPTH_OF_FIELD)?.try_as_bool()
    }

    /// Renderer settings by full name, the product's own.
    pub fn namespaced_settings(&self) -> Option<ContainerHandle> {
        member_container(&self.0, tokens::render::NAMESPACED_SETTINGS)
    }
}

/// `HdRendererCreateArgsSchema`: the arguments a host creates a renderer
/// with, the container itself (not a member of a prim).
///
/// It reads `gpuEnabled`. A renderer that needs a device, which C++ passes
/// as an `Hgi*` under `drivers`, takes it from its plugin.
#[derive(Clone)]
pub struct RendererCreateArgsSchema(ContainerHandle);

impl RendererCreateArgsSchema {
    /// The schema over `args`.
    pub fn new(args: ContainerHandle) -> Self {
        Self(args)
    }

    /// Create args with no data.
    pub fn empty() -> Self {
        Self(RetainedContainer::default().into_handle())
    }

    /// Create args with `gpuEnabled` set to `gpu_enabled` (`BuildRetained`).
    pub fn build(gpu_enabled: bool) -> Self {
        Self(RetainedContainer::new([(tokens::renderer_create_args::GPU_ENABLED, value(gpu_enabled))]).into_handle())
    }

    /// The container read.
    pub fn container(&self) -> &ContainerHandle {
        &self.0
    }

    /// Whether the host offers the renderer a GPU: `true` when unsaid, as
    /// `HdRendererCreateArgs` defaults it.
    pub fn gpu_enabled(&self) -> bool {
        member_value(&self.0, tokens::renderer_create_args::GPU_ENABLED)
            .and_then(|value| value.try_as_bool())
            .unwrap_or(true)
    }
}

/// The data source named `name`, one of the [`tokens`], in `container`.
pub fn member(container: &ContainerHandle, name: &'static str) -> Option<DataSource> {
    container.get(&tf::Token::new(name))
}

/// The value of the sampled member `name` at offset 0.
pub fn member_value(container: &ContainerHandle, name: &'static str) -> Option<vt::Value> {
    member(container, name)?.value()
}

/// The sampled member `name`.
pub fn member_sampled(container: &ContainerHandle, name: &'static str) -> Option<SampledHandle> {
    member(container, name)?.as_sampled().cloned()
}

/// The container member `name`.
pub fn member_container(container: &ContainerHandle, name: &'static str) -> Option<ContainerHandle> {
    member(container, name)?.as_container().cloned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hd::data_source::retained::RetainedSampled;

    fn indexed(values: vt::Value, indices: Vec<i32>) -> PrimvarSchema {
        PrimvarSchema(
            RetainedContainer::new([
                (tokens::primvars::INDEXED_PRIMVAR_VALUE, value(values)),
                (tokens::primvars::INDICES, value(vt::Value::IntVec(indices.into()))),
            ])
            .into_handle(),
        )
    }

    fn flattened(primvar: &PrimvarSchema) -> Option<vt::Value> {
        primvar.primvar_value()?.value(0.0)
    }

    #[test]
    fn create_args_gpu() {
        assert!(RendererCreateArgsSchema::build(true).gpu_enabled());
        assert!(!RendererCreateArgsSchema::build(false).gpu_enabled());
        let args = RendererCreateArgsSchema::empty();
        assert!(args.gpu_enabled());
        assert!(args.container().names().is_empty());
    }

    #[test]
    fn dependency_round_trip() {
        let dependency = DependencySchema::build(None, &Locator::parse("primvars/points"), &Locator::parse("extent"));
        let prim = RetainedContainer::new([(tokens::dependencies::DEPENDENCIES, container([("points", dependency)]))])
            .into_handle();
        let entries = DependenciesSchema::get(&prim).map(|d| d.entries()).unwrap_or_default();
        assert_eq!(entries.len(), 1);
        let (name, entry) = &entries[0];
        assert_eq!(name, "points");
        assert_eq!(entry.depended_on_prim_path(), None);
        assert_eq!(
            entry.depended_on_data_source_locator(),
            Some(Locator::parse("primvars/points"))
        );
        assert_eq!(entry.affected_data_source_locator(), Some(Locator::parse("extent")));
    }

    #[test]
    fn indexed_one_per_index() {
        let mut primvar = indexed(vt::Value::FloatVec(vec![1.0, 2.0, 3.0, 4.0].into()), vec![1, 0, 1]);
        assert_eq!(
            flattened(&primvar),
            Some(vt::Value::FloatVec(vec![2.0, 1.0, 2.0].into()))
        );
        // elementSize does not stride the indices.
        primvar = PrimvarSchema(
            RetainedContainer::new([
                (
                    tokens::primvars::INDEXED_PRIMVAR_VALUE,
                    value(vt::Value::FloatVec(vec![1.0, 2.0, 3.0, 4.0].into())),
                ),
                (tokens::primvars::INDICES, value(vt::Value::IntVec(vec![1].into()))),
                (tokens::primvars::ELEMENT_SIZE, value(vt::Value::Int(2))),
            ])
            .into_handle(),
        );
        assert_eq!(flattened(&primvar), Some(vt::Value::FloatVec(vec![2.0].into())));
    }

    #[test]
    fn indexed_out_of_range() {
        let primvar = indexed(vt::Value::FloatVec(vec![1.0].into()), vec![0, 1, -1]);
        assert_eq!(
            flattened(&primvar),
            Some(vt::Value::FloatVec(vec![1.0, 0.0, 0.0].into()))
        );
        let zero = gf::Mat4d::from([[0.0; 4]; 4]);
        let primvar = indexed(vt::Value::Matrix4dVec(vec![gf::Mat4d::default()].into()), vec![2]);
        assert_eq!(flattened(&primvar), Some(vt::Value::Matrix4dVec(vec![zero].into())));
    }

    #[test]
    fn indexed_empty_indices() {
        let primvar = indexed(vt::Value::FloatVec(vec![1.0, 2.0].into()), Vec::new());
        assert_eq!(flattened(&primvar), Some(vt::Value::FloatVec(vec![1.0, 2.0].into())));
    }

    #[test]
    fn indexed_non_array() {
        let primvar = indexed(vt::Value::Float(3.0), vec![0, 0]);
        assert_eq!(flattened(&primvar), Some(vt::Value::Float(3.0)));
    }

    #[test]
    fn indexed_sdf_array_unchanged() {
        let times = vt::Value::TimeCodeVec(vec![1.0.into(), 2.0.into()].into());
        assert_eq!(flattened(&indexed(times.clone(), vec![1, 0])), Some(times));
        let assets = vt::Value::AssetPathVec(vec![sdf::AssetPath::new("a.png"), sdf::AssetPath::new("b.png")].into());
        assert_eq!(flattened(&indexed(assets.clone(), vec![1])), Some(assets));
    }

    #[test]
    fn indexed_bad_indices() {
        let primvar = PrimvarSchema(
            RetainedContainer::new([
                (
                    tokens::primvars::INDEXED_PRIMVAR_VALUE,
                    value(vt::Value::FloatVec(vec![1.0].into())),
                ),
                (tokens::primvars::INDICES, value(vt::Value::FloatVec(vec![0.0].into()))),
            ])
            .into_handle(),
        );
        assert!(primvar.primvar_value().is_none());
    }

    #[test]
    fn flattened_merges_times() {
        let values = RetainedSampled::samples([
            (0.0, vt::Value::FloatVec(vec![1.0, 2.0].into())),
            (1.0, vt::Value::FloatVec(vec![3.0, 4.0].into())),
        ]);
        let primvar = PrimvarSchema(
            RetainedContainer::new([
                (tokens::primvars::INDEXED_PRIMVAR_VALUE, values.into_data_source()),
                (tokens::primvars::INDICES, value(vt::Value::IntVec(vec![1].into()))),
            ])
            .into_handle(),
        );
        let flat = primvar.primvar_value().expect("indexed primvar flattens");
        assert_eq!(flat.sample_times(0.0, 1.0), Some(vec![0.0, 1.0]));
        assert_eq!(flat.value(1.0), Some(vt::Value::FloatVec(vec![4.0].into())));
    }

    #[test]
    fn indexed_value_fallback() {
        let plain = PrimvarSchema(
            RetainedContainer::new([(
                tokens::primvars::PRIMVAR_VALUE,
                value(vt::Value::IntVec(vec![7].into())),
            )])
            .into_handle(),
        );
        assert!(!plain.is_indexed());
        assert_eq!(
            plain.indexed_primvar_value().and_then(|v| v.value(0.0)),
            Some(vt::Value::IntVec(vec![7].into()))
        );
        let primvar = indexed(vt::Value::IntVec(vec![5, 6].into()), vec![1]);
        assert!(primvar.is_indexed());
        assert_eq!(
            primvar.indexed_primvar_value().and_then(|v| v.value(0.0)),
            Some(vt::Value::IntVec(vec![5, 6].into()))
        );
    }
}
