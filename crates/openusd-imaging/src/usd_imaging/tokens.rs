//! The tokens UsdImaging names its own schemas, and the USD attribute
//! values it reads, by (`UsdImaging*SchemaTokens`, `UsdGeomTokens`), as
//! OpenUSD 26.08 names them.

/// `UsdImagingUsdPrimInfoSchemaTokens` (`__usdPrimInfo`).
pub mod usd_prim_info {
    pub const USD_PRIM_INFO: &str = "__usdPrimInfo";
    pub const SPECIFIER: &str = "specifier";
    pub const TYPE_NAME: &str = "typeName";
    pub const IS_LOADED: &str = "isLoaded";
    pub const API_SCHEMAS: &str = "apiSchemas";
    pub const KIND: &str = "kind";
    pub const VARIANT_SELECTIONS: &str = "variantSelections";
    pub const NI_PROTOTYPE_PATH: &str = "niPrototypePath";
    pub const IS_NI_PROTOTYPE: &str = "isNiPrototype";
    pub const PI_PROPAGATED_PROTOTYPES: &str = "piPropagatedPrototypes";
    pub const DEF: &str = "def";
    pub const OVER: &str = "over";
    pub const CLASS: &str = "class";
}

/// `UsdImagingUsdUpAxisSchemaTokens` (`__usdUpAxis`), at the absolute root.
pub mod usd_up_axis {
    pub const USD_UP_AXIS: &str = "__usdUpAxis";
    pub const UP_AXIS: &str = "upAxis";
}

/// `UsdImagingExtentsHintSchemaTokens` (`extentsHint`): a model's extent
/// per purpose, in `UsdGeomImageable::GetOrderedPurposeTokens` order, as
/// Hydra names the purposes (`default` as `geometry`).
pub mod extents_hint {
    pub const EXTENTS_HINT: &str = "extentsHint";
    pub const PURPOSES: [&str; 4] = ["geometry", "render", "proxy", "guide"];
}

/// `UsdImagingGeomXformVectorsSchemaTokens` (`geomXformVectors`).
pub mod geom_xform_vectors {
    pub const GEOM_XFORM_VECTORS: &str = "geomXformVectors";
    pub const TRANSLATION: &str = "translation";
    pub const ROTATION: &str = "rotation";
    pub const SCALE: &str = "scale";
    pub const PIVOT: &str = "pivot";
    pub const ROTATION_ORDER: &str = "rotationOrder";
}

/// The `UsdGeomTokens` values and names UsdImaging reads.
pub mod usd_geom {
    /// The `visibility` that hides a prim.
    pub const INVISIBLE: &str = "invisible";
    /// The `purpose` of geometry with no other, Hydra's `geometry`.
    pub const DEFAULT: &str = "default";
    /// A NURBS curve's or patch's weights, which UsdImaging reads as a
    /// primvar.
    pub const POINT_WEIGHTS: &str = "pointWeights";
}
