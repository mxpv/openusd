//! Typed views over prim containers, one per Hydra schema (`mesh`,
//! `primvars`, `xform`, ...).
//!
//! A view wraps the container a schema's token names and reads its members
//! by name, as Hydra's schema classes do. Every accessor answers `None` when
//! the member is absent.

use openusd::gf;
use openusd::sdf;
use openusd::tf::Token;
use openusd::vt::Value;

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{ContainerHandle, DataSource, SampledHandle};
use crate::hd::locator::Locator;
use crate::hd::tokens;

/// The data source named `name` in `container`.
pub fn member(container: &ContainerHandle, name: &str) -> Option<DataSource> {
    container.get(&Token::from(name))
}

/// The value of the sampled member `name` at offset 0.
pub fn member_value(container: &ContainerHandle, name: &str) -> Option<Value> {
    member(container, name)?.value()
}

/// The sampled member `name`.
pub fn member_sampled(container: &ContainerHandle, name: &str) -> Option<SampledHandle> {
    member(container, name)?.as_sampled().cloned()
}

/// The container member `name`.
pub fn member_container(container: &ContainerHandle, name: &str) -> Option<ContainerHandle> {
    member(container, name)?.as_container().cloned()
}

/// `HdXformSchema`: a prim's local transform.
pub struct XformSchema(ContainerHandle);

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
        match self.matrix()?.value(0.0)? {
            Value::Matrix4d(m) => Some(m),
            _ => None,
        }
    }

    /// Whether the prim ignores its parent's transform.
    pub fn reset_xform_stack(&self) -> Option<bool> {
        match member_value(&self.0, tokens::xform::RESET_XFORM_STACK)? {
            Value::Bool(b) => Some(b),
            _ => None,
        }
    }
}

/// The token a value holds.
pub fn as_token(value: Value) -> Option<Token> {
    match value {
        Value::Token(t) => Some(t),
        _ => None,
    }
}

/// The ints a value holds.
pub fn as_ints(value: Value) -> Option<Vec<i32>> {
    match value {
        Value::IntVec(v) => Some(v),
        _ => None,
    }
}

/// The floats a value holds.
pub fn as_floats(value: Value) -> Option<Vec<f32>> {
    match value {
        Value::FloatVec(v) => Some(v),
        _ => None,
    }
}

/// The bool a value holds.
pub fn as_bool(value: Value) -> Option<bool> {
    match value {
        Value::Bool(b) => Some(b),
        _ => None,
    }
}

/// `HdMeshSchema`.
pub struct MeshSchema(ContainerHandle);

impl MeshSchema {
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::mesh::MESH).map(Self)
    }

    pub fn topology(&self) -> Option<MeshTopologySchema> {
        member_container(&self.0, tokens::mesh::TOPOLOGY).map(MeshTopologySchema)
    }

    pub fn subdivision_scheme(&self) -> Option<Token> {
        member_value(&self.0, tokens::mesh::SUBDIVISION_SCHEME).and_then(as_token)
    }

    pub fn subdivision_tags(&self) -> Option<SubdivisionTagsSchema> {
        member_container(&self.0, tokens::mesh::SUBDIVISION_TAGS).map(SubdivisionTagsSchema)
    }

    pub fn double_sided(&self) -> Option<bool> {
        member_value(&self.0, tokens::mesh::DOUBLE_SIDED).and_then(as_bool)
    }
}

/// `HdMeshTopologySchema`.
pub struct MeshTopologySchema(ContainerHandle);

impl MeshTopologySchema {
    pub fn face_vertex_counts(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::mesh::FACE_VERTEX_COUNTS).and_then(as_ints)
    }

    pub fn face_vertex_indices(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::mesh::FACE_VERTEX_INDICES).and_then(as_ints)
    }

    pub fn hole_indices(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::mesh::HOLE_INDICES).and_then(as_ints)
    }

    pub fn orientation(&self) -> Option<Token> {
        member_value(&self.0, tokens::mesh::ORIENTATION).and_then(as_token)
    }
}

/// `HdSubdivisionTagsSchema`.
pub struct SubdivisionTagsSchema(ContainerHandle);

impl SubdivisionTagsSchema {
    pub fn interpolate_boundary(&self) -> Option<Token> {
        member_value(&self.0, tokens::mesh::INTERPOLATE_BOUNDARY).and_then(as_token)
    }

    pub fn face_varying_linear_interpolation(&self) -> Option<Token> {
        member_value(&self.0, tokens::mesh::FACE_VARYING_LINEAR_INTERPOLATION).and_then(as_token)
    }

    pub fn triangle_subdivision_rule(&self) -> Option<Token> {
        member_value(&self.0, tokens::mesh::TRIANGLE_SUBDIVISION_RULE).and_then(as_token)
    }

    pub fn corner_indices(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::mesh::CORNER_INDICES).and_then(as_ints)
    }

    pub fn corner_sharpnesses(&self) -> Option<Vec<f32>> {
        member_value(&self.0, tokens::mesh::CORNER_SHARPNESSES).and_then(as_floats)
    }

    pub fn crease_indices(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::mesh::CREASE_INDICES).and_then(as_ints)
    }

    pub fn crease_lengths(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::mesh::CREASE_LENGTHS).and_then(as_ints)
    }

    pub fn crease_sharpnesses(&self) -> Option<Vec<f32>> {
        member_value(&self.0, tokens::mesh::CREASE_SHARPNESSES).and_then(as_floats)
    }
}

/// `HdPrimvarsSchema`: a prim's primvars by name.
pub struct PrimvarsSchema(ContainerHandle);

impl PrimvarsSchema {
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::primvars::PRIMVARS).map(Self)
    }

    /// The names of the prim's primvars.
    pub fn names(&self) -> Vec<Token> {
        self.0.names()
    }

    /// The primvar `name`.
    pub fn primvar(&self, name: &str) -> Option<PrimvarSchema> {
        member_container(&self.0, name).map(PrimvarSchema)
    }
}

/// `HdPrimvarSchema`: one primvar.
pub struct PrimvarSchema(ContainerHandle);

impl PrimvarSchema {
    /// The value of an unindexed primvar.
    pub fn primvar_value(&self) -> Option<SampledHandle> {
        member_sampled(&self.0, tokens::primvars::PRIMVAR_VALUE)
    }

    /// The values of an indexed primvar, before its indices apply.
    pub fn indexed_primvar_value(&self) -> Option<SampledHandle> {
        member_sampled(&self.0, tokens::primvars::INDEXED_PRIMVAR_VALUE)
    }

    pub fn indices(&self) -> Option<Vec<i32>> {
        member_value(&self.0, tokens::primvars::INDICES).and_then(as_ints)
    }

    pub fn interpolation(&self) -> Option<Token> {
        member_value(&self.0, tokens::primvars::INTERPOLATION).and_then(as_token)
    }

    pub fn role(&self) -> Option<Token> {
        member_value(&self.0, tokens::primvars::ROLE).and_then(as_token)
    }

    pub fn element_size(&self) -> Option<i32> {
        match member_value(&self.0, tokens::primvars::ELEMENT_SIZE)? {
            Value::Int(i) => Some(i),
            _ => None,
        }
    }

    pub fn color_space(&self) -> Option<Value> {
        member_value(&self.0, tokens::primvars::COLOR_SPACE)
    }

    /// The value with its indices applied (Hydra's
    /// `GetFlattenedPrimvarValue`), at the index's time plus `offset`: the
    /// plain value of an unindexed primvar, else, for each index, the
    /// `elementSize` values it selects. `None` when an index is out of
    /// range.
    pub fn flattened_value(&self, offset: f32) -> Option<Value> {
        if let Some(value) = self.primvar_value() {
            return value.value(offset);
        }
        let values = self.indexed_primvar_value()?.value(offset)?;
        let indices = member_sampled(&self.0, tokens::primvars::INDICES)?
            .value(offset)
            .and_then(as_ints)?;
        let size = usize::try_from(self.element_size().unwrap_or(1)).ok()?.max(1);
        gather(values, &indices, size)
    }
}

/// `values` gathered through `indices`, `size` elements per index.
fn gather(values: Value, indices: &[i32], size: usize) -> Option<Value> {
    fn pick<T: Clone>(v: &[T], indices: &[i32], size: usize) -> Option<Vec<T>> {
        let mut out = Vec::with_capacity(indices.len() * size);
        for &i in indices {
            let start = usize::try_from(i).ok()? * size;
            out.extend_from_slice(v.get(start..start + size)?);
        }
        Some(out)
    }
    macro_rules! gather {
        ($($variant:ident),*) => {
            match values {
                $(Value::$variant(v) => pick(&v, indices, size).map(Value::$variant),)*
                other => Some(other),
            }
        };
    }
    gather!(
        BoolVec,
        UcharVec,
        IntVec,
        UintVec,
        Int64Vec,
        Uint64Vec,
        HalfVec,
        FloatVec,
        DoubleVec,
        StringVec,
        TokenVec,
        AssetPathVec,
        QuathVec,
        QuatfVec,
        QuatdVec,
        Vec2hVec,
        Vec2fVec,
        Vec2dVec,
        Vec2iVec,
        Vec3hVec,
        Vec3fVec,
        Vec3dVec,
        Vec3iVec,
        Vec4hVec,
        Vec4fVec,
        Vec4dVec,
        Vec4iVec,
        Matrix2dVec,
        Matrix3dVec,
        Matrix4dVec
    )
}

/// `HdVisibilitySchema`.
pub struct VisibilitySchema(ContainerHandle);

impl VisibilitySchema {
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::imageable::VISIBILITY).map(Self)
    }

    /// `false` when the prim authors `invisible`, `None` otherwise.
    pub fn visibility(&self) -> Option<bool> {
        member_value(&self.0, tokens::imageable::VISIBILITY).and_then(as_bool)
    }
}

/// `HdPurposeSchema`.
pub struct PurposeSchema(ContainerHandle);

impl PurposeSchema {
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::imageable::PURPOSE).map(Self)
    }

    pub fn purpose(&self) -> Option<Token> {
        member_value(&self.0, tokens::imageable::PURPOSE).and_then(as_token)
    }

    pub fn inheritable(&self) -> Option<bool> {
        member_value(&self.0, tokens::imageable::INHERITABLE).and_then(as_bool)
    }

    pub fn fallback(&self) -> Option<Token> {
        member_value(&self.0, tokens::imageable::FALLBACK).and_then(as_token)
    }
}

/// `HdExtentSchema`.
pub struct ExtentSchema(ContainerHandle);

impl ExtentSchema {
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::imageable::EXTENT).map(Self)
    }

    pub fn min(&self) -> Option<gf::Vec3d> {
        match member_value(&self.0, tokens::imageable::MIN)? {
            Value::Vec3d(v) => Some(v),
            _ => None,
        }
    }

    pub fn max(&self) -> Option<gf::Vec3d> {
        match member_value(&self.0, tokens::imageable::MAX)? {
            Value::Vec3d(v) => Some(v),
            _ => None,
        }
    }
}

/// A locator as a value: its elements, outermost first, as a
/// `Value::TokenVec`.
///
/// Hydra types a locator-valued field (`HdDependencySchema`'s) as
/// `HdTypedSampledDataSource<HdDataSourceLocator>`. openusd's `vt::Value`
/// has no locator variant, so a locator is carried as its elements.
pub fn locator_value(locator: &Locator) -> Value {
    Value::TokenVec(locator.elements().to_vec())
}

/// The locator a value holds (see [`locator_value`]).
pub fn as_locator(value: Value) -> Option<Locator> {
    match value {
        Value::TokenVec(elements) => Some(Locator::new(elements)),
        _ => None,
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
                value(Value::Path(path.clone())),
            ));
        }
        entries.push((
            tokens::dependencies::DEPENDED_ON_DATA_SOURCE_LOCATOR,
            value(locator_value(depended_on)),
        ));
        entries.push((
            tokens::dependencies::AFFECTED_DATA_SOURCE_LOCATOR,
            value(locator_value(affected)),
        ));
        container(entries)
    }

    /// The depended-on prim, `None` for the declaring prim itself.
    pub fn depended_on_prim_path(&self) -> Option<sdf::Path> {
        match member_value(&self.0, tokens::dependencies::DEPENDED_ON_PRIM_PATH)? {
            Value::Path(path) => Some(path),
            _ => None,
        }
    }

    /// The depended-on locator (the empty locator when absent, as Hydra
    /// reads it).
    pub fn depended_on_data_source_locator(&self) -> Option<Locator> {
        member_value(&self.0, tokens::dependencies::DEPENDED_ON_DATA_SOURCE_LOCATOR).and_then(as_locator)
    }

    /// The affected locator on the declaring prim.
    pub fn affected_data_source_locator(&self) -> Option<Locator> {
        member_value(&self.0, tokens::dependencies::AFFECTED_DATA_SOURCE_LOCATOR).and_then(as_locator)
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
    pub fn entries(&self) -> Vec<(Token, DependencySchema)> {
        self.0
            .names()
            .into_iter()
            .filter_map(|name| {
                let entry = member_container(&self.0, name.as_str())?;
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
    pub fn names(&self) -> Vec<Token> {
        self.0.names()
    }

    /// The path the binding of `name` designates (`GetCoordSysBinding`).
    pub fn coord_sys_binding(&self, name: &str) -> Option<sdf::Path> {
        member_value(&self.0, name).and_then(as_path)
    }

    /// Every binding that names a path, in the container's order.
    pub fn bindings(&self) -> Vec<(Token, sdf::Path)> {
        self.names()
            .into_iter()
            .filter_map(|name| {
                let path = self.coord_sys_binding(name.as_str())?;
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
    pub fn name(&self) -> Option<Token> {
        member_value(&self.0, tokens::coord_sys::NAME).and_then(as_token)
    }
}

/// The path a Hydra `SdfPath` field holds.
fn as_path(value: Value) -> Option<sdf::Path> {
    match value {
        Value::Path(path) => Some(path),
        _ => None,
    }
}

fn as_vec2i(value: Value) -> Option<gf::Vec2i> {
    match value {
        Value::Vec2i(v) => Some(v),
        _ => None,
    }
}

fn as_vec4f(value: Value) -> Option<gf::Vec4f> {
    match value {
        Value::Vec4f(v) => Some(v),
        _ => None,
    }
}

fn as_float(value: Value) -> Option<f32> {
    match value {
        Value::Float(v) => Some(v),
        _ => None,
    }
}

fn as_tokens(value: Value) -> Option<Vec<Token>> {
    match value {
        Value::TokenVec(v) => Some(v),
        _ => None,
    }
}

/// `HdRenderSettingsSchema` (`renderSettings`): a render settings prim's
/// flattened settings. Hydra keeps the camera here and the image settings
/// (resolution, pixel aspect ratio, conform policy, data window) on each
/// product ([`RenderProductSchema`]), resolved over the settings'.
pub struct RenderSettingsSchema(ContainerHandle);

impl RenderSettingsSchema {
    /// The `renderSettings` of a prim's container.
    pub fn get(prim: &ContainerHandle) -> Option<Self> {
        member_container(prim, tokens::render::RENDER_SETTINGS).map(Self)
    }

    pub fn camera(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::render::CAMERA).and_then(as_path)
    }

    /// Renderer settings by full name (`myRenderer:samplesPerPixel`).
    pub fn namespaced_settings(&self) -> Option<ContainerHandle> {
        member_container(&self.0, tokens::render::NAMESPACED_SETTINGS)
    }

    pub fn included_purposes(&self) -> Option<Vec<Token>> {
        member_value(&self.0, tokens::render::INCLUDED_PURPOSES).and_then(as_tokens)
    }

    pub fn material_binding_purposes(&self) -> Option<Vec<Token>> {
        member_value(&self.0, tokens::render::MATERIAL_BINDING_PURPOSES).and_then(as_tokens)
    }

    pub fn rendering_color_space(&self) -> Option<Token> {
        member_value(&self.0, tokens::render::RENDERING_COLOR_SPACE).and_then(as_token)
    }

    pub fn disable_motion_blur(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_MOTION_BLUR).and_then(as_bool)
    }

    pub fn disable_depth_of_field(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_DEPTH_OF_FIELD).and_then(as_bool)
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
/// each field the product's own opinion or else the settings'.
pub struct RenderProductSchema(ContainerHandle);

impl RenderProductSchema {
    /// The product prim.
    pub fn path(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::render::PATH).and_then(as_path)
    }

    /// The product type (`raster`, ...).
    pub fn product_type(&self) -> Option<Token> {
        member_value(&self.0, tokens::render::TYPE).and_then(as_token)
    }

    /// The product name (`beauty.exr`).
    pub fn name(&self) -> Option<Token> {
        member_value(&self.0, tokens::render::NAME).and_then(as_token)
    }

    pub fn camera_prim(&self) -> Option<sdf::Path> {
        member_value(&self.0, tokens::render::CAMERA_PRIM).and_then(as_path)
    }

    pub fn resolution(&self) -> Option<gf::Vec2i> {
        member_value(&self.0, tokens::render::RESOLUTION).and_then(as_vec2i)
    }

    pub fn pixel_aspect_ratio(&self) -> Option<f32> {
        member_value(&self.0, tokens::render::PIXEL_ASPECT_RATIO).and_then(as_float)
    }

    pub fn aspect_ratio_conform_policy(&self) -> Option<Token> {
        member_value(&self.0, tokens::render::ASPECT_RATIO_CONFORM_POLICY).and_then(as_token)
    }

    pub fn data_window_ndc(&self) -> Option<gf::Vec4f> {
        member_value(&self.0, tokens::render::DATA_WINDOW_NDC).and_then(as_vec4f)
    }

    pub fn disable_motion_blur(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_MOTION_BLUR).and_then(as_bool)
    }

    pub fn disable_depth_of_field(&self) -> Option<bool> {
        member_value(&self.0, tokens::render::DISABLE_DEPTH_OF_FIELD).and_then(as_bool)
    }

    pub fn namespaced_settings(&self) -> Option<ContainerHandle> {
        member_container(&self.0, tokens::render::NAMESPACED_SETTINGS)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hd::data_source::retained::RetainedContainer;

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
    fn indexed_primvar_flattens() {
        let primvar = RetainedContainer::new([
            (
                tokens::primvars::INDEXED_PRIMVAR_VALUE,
                value(Value::FloatVec(vec![1.0, 2.0, 3.0, 4.0])),
            ),
            (tokens::primvars::INDICES, value(Value::IntVec(vec![1, 0, 1]))),
            (tokens::primvars::ELEMENT_SIZE, value(Value::Int(2))),
        ])
        .into_handle();
        let primvar = PrimvarSchema(primvar);
        assert_eq!(
            primvar.flattened_value(0.0),
            Some(Value::FloatVec(vec![3.0, 4.0, 1.0, 2.0, 3.0, 4.0]))
        );
    }

    #[test]
    fn indexed_primvar_out_of_range() {
        let primvar = RetainedContainer::new([
            (
                tokens::primvars::INDEXED_PRIMVAR_VALUE,
                value(Value::FloatVec(vec![1.0])),
            ),
            (tokens::primvars::INDICES, value(Value::IntVec(vec![1]))),
        ])
        .into_handle();
        assert_eq!(PrimvarSchema(primvar).flattened_value(0.0), None);
    }
}
