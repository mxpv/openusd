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

/// The `UsdGeomTokens` names UsdImaging reads that openusd-schemas does not
/// export.
pub mod usd_geom {
    /// A draw mode or card visibility its prim takes from its parent.
    pub const INHERITED: &str = "inherited";
}

/// `UsdVolImagingTokens`: the field asset prim types.
pub mod usd_vol {
    pub const OPENVDB_ASSET: &str = "openvdbAsset";
    pub const FIELD3D_ASSET: &str = "field3dAsset";
}

/// The prefix of the property names UsdShade's `CoordSysAPI` may own
/// (`UsdShadeTokens->coordSys`).
pub mod coord_sys {
    pub const COORD_SYS_PROPERTY_PREFIX: &str = "coordSys";
}

/// `UsdImagingGeomModelSchemaTokens` (`geomModel`): `GeomModelAPI`'s draw mode data.
pub mod geom_model {
    pub const APPLY_DRAW_MODE: &str = "applyDrawMode";
    pub const CARD_GEOMETRY: &str = "cardGeometry";
    pub const CARD_TEXTURE_X_NEG: &str = "cardTextureXNeg";
    pub const CARD_TEXTURE_X_POS: &str = "cardTextureXPos";
    pub const CARD_TEXTURE_Y_NEG: &str = "cardTextureYNeg";
    pub const CARD_TEXTURE_Y_POS: &str = "cardTextureYPos";
    pub const CARD_TEXTURE_Z_NEG: &str = "cardTextureZNeg";
    pub const CARD_TEXTURE_Z_POS: &str = "cardTextureZPos";
    pub const CARD_VISIBILITY: &str = "cardVisibility";
    pub const DRAW_MODE: &str = "drawMode";
    pub const DRAW_MODE_COLOR: &str = "drawModeColor";
    pub const GEOM_MODEL: &str = "geomModel";
}

/// The node type info UsdImaging fills in for a shader (`sdrMetadata`).
pub mod material {
    pub const SDR_METADATA: &str = "sdrMetadata";
}

/// `UsdImagingMaterialBindingsSchemaTokens` (`usdMaterialBindings`) and its
/// direct and collection bindings, with `UsdShadeTokens`' binding strengths.
pub mod material_bindings {
    pub const BINDING_STRENGTH: &str = "bindingStrength";
    pub const COLLECTION_MATERIAL_BINDINGS: &str = "collectionMaterialBindings";
    pub const COLLECTION_NAME: &str = "collectionName";
    pub const COLLECTION_PRIM_PATH: &str = "collectionPrimPath";
    pub const DIRECT_MATERIAL_BINDING: &str = "directMaterialBinding";
    pub const MATERIAL_PATH: &str = "materialPath";
    pub const STRONGER_THAN_DESCENDANTS: &str = "strongerThanDescendants";
    pub const USD_MATERIAL_BINDINGS: &str = "usdMaterialBindings";
    pub const WEAKER_THAN_DESCENDANTS: &str = "weakerThanDescendants";
}

/// `UsdImagingModelSchemaTokens` (`model`).
pub mod model {
    pub const ASSET_IDENTIFIER: &str = "assetIdentifier";
    pub const ASSET_NAME: &str = "assetName";
    pub const ASSET_VERSION: &str = "assetVersion";
    pub const MODEL: &str = "model";
    pub const MODEL_PATH: &str = "modelPath";
}

/// The `UsdVolTokens` attribute names a particle field's primvars read.
pub mod particle_field {
    pub const OPACITIES: &str = "opacities";
    pub const ORIENTATIONS: &str = "orientations";
    pub const POSITIONS: &str = "positions";
    pub const RADIANCE_SPHERICAL_HARMONICS_COEFFICIENTS: &str = "radiance:sphericalHarmonicsCoefficients";
    pub const RADIANCE_SPHERICAL_HARMONICS_DEGREE: &str = "radiance:sphericalHarmonicsDegree";
    pub const SCALES: &str = "scales";
}

/// `UsdImagingUsdRenderSettingsSchemaTokens`, `UsdImagingUsdRenderProductSchemaTokens`
/// and `UsdImagingUsdRenderVarSchemaTokens`: the render prims' stage data.
pub mod render {
    pub const ORDERED_VARS: &str = "orderedVars";
    pub const PRODUCTS: &str = "products";
    pub const USD_RENDER_PRODUCT: &str = "__usdRenderProduct";
    pub const USD_RENDER_SETTINGS: &str = "__usdRenderSettings";
    pub const USD_RENDER_VAR: &str = "__usdRenderVar";
    pub const PRODUCT_NAME: &str = "productName";
    pub const PRODUCT_TYPE: &str = "productType";
}

/// The prim names native instancing propagation gives its instancers and
/// prototypes (`UsdImaging_NiPrototypeSceneIndexTokens`,
/// `UsdImaging_NiPrototypePropagatingSceneIndex`).
pub mod instancing {
    pub const NI_INSTANCER: &str = "UsdNiInstancer";
    pub const NI_PROPAGATED_PROTOTYPES: &str = "UsdNiPropagatedPrototypes";
    pub const NI_PROTOTYPE: &str = "UsdNiPrototype";
}

/// The draw modes, card geometry and stand-in prim names of
/// `UsdImagingDrawModeSceneIndex` (`UsdGeomTokens`, `UsdImagingDrawModeStandin`).
pub mod draw_mode {
    pub const BOUNDS: &str = "bounds";
    pub const BOUNDS_CURVES: &str = "boundsCurves";
    pub const BOX: &str = "box";
    pub const CARDS: &str = "cards";
    pub const CARDS_MESH: &str = "cardsMesh";
    pub const CARDS_UV: &str = "cardsUv";
    pub const CARD_SURFACE: &str = "cardSurface";
    pub const CARD_TEXTURE: &str = "cardTexture";
    pub const CARD_UV_COORDS: &str = "cardUvCoords";
    pub const CROSS: &str = "cross";
    pub const DISPLAY_ROUGHNESS: &str = "displayRoughness";
    pub const FROM_TEXTURE: &str = "fromTexture";
    pub const ORIGIN: &str = "origin";
    pub const ORIGIN_CURVES: &str = "originCurves";
    pub const SIMPLE: &str = "simple";
}

/// The `UsdGeomTokens` primvar names a draw mode stand-in fills.
pub mod primvars {
    pub const DISPLAY_COLOR: &str = "displayColor";
    pub const DISPLAY_OPACITY: &str = "displayOpacity";
}
