//! The tokens Hydra names prim types, schemas and their members by, as C++
//! `HdPrimTypeTokens` and each schema's tokens (`HdXformSchemaTokens`, ...)
//! name them at OpenUSD 26.08.

/// Hydra prim types (`HdPrimTypeTokens`, and the render product and render
/// var schemas' own).
pub mod prim_type {
    pub const MESH: &str = "mesh";
    pub const TET_MESH: &str = "tetMesh";
    pub const BASIS_CURVES: &str = "basisCurves";
    pub const NURBS_CURVES: &str = "nurbsCurves";
    pub const NURBS_PATCH: &str = "nurbsPatch";
    pub const POINTS: &str = "points";
    pub const SPHERE: &str = "sphere";
    pub const CUBE: &str = "cube";
    pub const CONE: &str = "cone";
    pub const CYLINDER: &str = "cylinder";
    pub const CAPSULE: &str = "capsule";
    pub const PLANE: &str = "plane";
    pub const GEOM_SUBSET: &str = "geomSubset";
    pub const MODEL: &str = "model";
    pub const CAMERA: &str = "camera";
    pub const MATERIAL: &str = "material";
    pub const LIGHT: &str = "light";
    pub const SPHERE_LIGHT: &str = "sphereLight";
    pub const RECT_LIGHT: &str = "rectLight";
    pub const DISK_LIGHT: &str = "diskLight";
    pub const CYLINDER_LIGHT: &str = "cylinderLight";
    pub const DISTANT_LIGHT: &str = "distantLight";
    pub const DOME_LIGHT: &str = "domeLight";
    pub const MESH_LIGHT: &str = "meshLight";
    pub const PLUGIN_LIGHT: &str = "pluginLight";
    pub const SIMPLE_LIGHT: &str = "simpleLight";
    pub const LIGHT_FILTER: &str = "lightFilter";
    pub const INSTANCER: &str = "instancer";
    pub const VOLUME: &str = "volume";
    pub const PARTICLE_FIELD: &str = "particleField";
    pub const RENDER_SETTINGS: &str = "renderSettings";
    /// `HdRenderProductSchemaTokens->renderProduct`.
    pub const RENDER_PRODUCT: &str = "renderProduct";
    /// `HdRenderVarSchemaTokens->renderVar`.
    pub const RENDER_VAR: &str = "renderVar";
    pub const RENDER_PASS: &str = "renderPass";
    pub const COORD_SYS: &str = "coordSys";
}

/// `HdXformSchemaTokens`.
pub mod xform {
    pub const XFORM: &str = "xform";
    pub const MATRIX: &str = "matrix";
    pub const RESET_XFORM_STACK: &str = "resetXformStack";
}

/// `HdMeshSchemaTokens`, `HdMeshTopologySchemaTokens` and
/// `HdSubdivisionTagsSchemaTokens`.
pub mod mesh {
    pub const MESH: &str = "mesh";
    pub const TOPOLOGY: &str = "topology";
    pub const SUBDIVISION_SCHEME: &str = "subdivisionScheme";
    pub const SUBDIVISION_TAGS: &str = "subdivisionTags";
    pub const DOUBLE_SIDED: &str = "doubleSided";

    pub const FACE_VERTEX_COUNTS: &str = "faceVertexCounts";
    pub const FACE_VERTEX_INDICES: &str = "faceVertexIndices";
    pub const HOLE_INDICES: &str = "holeIndices";
    pub const ORIENTATION: &str = "orientation";
    pub const LEFT_HANDED: &str = "leftHanded";
    pub const RIGHT_HANDED: &str = "rightHanded";

    pub const FACE_VARYING_LINEAR_INTERPOLATION: &str = "faceVaryingLinearInterpolation";
    pub const INTERPOLATE_BOUNDARY: &str = "interpolateBoundary";
    pub const TRIANGLE_SUBDIVISION_RULE: &str = "triangleSubdivisionRule";
    pub const CORNER_INDICES: &str = "cornerIndices";
    pub const CORNER_SHARPNESSES: &str = "cornerSharpnesses";
    pub const CREASE_INDICES: &str = "creaseIndices";
    pub const CREASE_LENGTHS: &str = "creaseLengths";
    pub const CREASE_SHARPNESSES: &str = "creaseSharpnesses";
}

/// `HdPrimvarsSchemaTokens` and `HdPrimvarSchemaTokens`.
pub mod primvars {
    pub const PRIMVARS: &str = "primvars";
    pub const POINTS: &str = "points";
    pub const NORMALS: &str = "normals";
    pub const WIDTHS: &str = "widths";

    /// `HdTokens->velocities` and `accelerations`, the motion primvars.
    pub const VELOCITIES: &str = "velocities";
    pub const ACCELERATIONS: &str = "accelerations";
    /// The number of samples a renderer takes across the shutter for
    /// nonlinear motion (`HdTokens->nonlinearSampleCount`).
    pub const NONLINEAR_SAMPLE_COUNT: &str = "nonlinearSampleCount";
    /// The scale of the motion blur (`HdTokens->blurScale`).
    pub const BLUR_SCALE: &str = "blurScale";

    pub const PRIMVAR_VALUE: &str = "primvarValue";
    pub const INDEXED_PRIMVAR_VALUE: &str = "indexedPrimvarValue";
    pub const INDICES: &str = "indices";
    pub const INTERPOLATION: &str = "interpolation";
    pub const ROLE: &str = "role";
    pub const ELEMENT_SIZE: &str = "elementSize";
    pub const COLOR_SPACE: &str = "colorSpace";

    /// Interpolations.
    pub const CONSTANT: &str = "constant";
    pub const UNIFORM: &str = "uniform";
    pub const VARYING: &str = "varying";
    pub const VERTEX: &str = "vertex";
    pub const FACE_VARYING: &str = "faceVarying";
    pub const INSTANCE: &str = "instance";

    /// Roles.
    pub const POINT: &str = "point";
    pub const NORMAL: &str = "normal";
    pub const VECTOR: &str = "vector";
    pub const COLOR: &str = "color";
    pub const POINT_INDEX: &str = "pointIndex";
    pub const EDGE_INDEX: &str = "edgeIndex";
    pub const FACE_INDEX: &str = "faceIndex";
    pub const TEXTURE_COORDINATE: &str = "textureCoordinate";
    pub const TRANSFORM: &str = "transform";
}

/// `HdVisibilitySchemaTokens`, `HdPurposeSchemaTokens` and
/// `HdExtentSchemaTokens`.
pub mod imageable {
    pub const VISIBILITY: &str = "visibility";
    pub const PURPOSE: &str = "purpose";
    pub const INHERITABLE: &str = "inheritable";
    pub const FALLBACK: &str = "fallback";
    /// `HdTokens->geometry`, the purpose USD names `default`.
    pub const GEOMETRY: &str = "geometry";
    pub const EXTENT: &str = "extent";
    pub const MIN: &str = "min";
    pub const MAX: &str = "max";
}

/// `HdDependenciesSchemaTokens` and `HdDependencySchemaTokens`.
pub mod dependencies {
    pub const DEPENDENCIES: &str = "__dependencies";
    pub const DEPENDED_ON_PRIM_PATH: &str = "dependedOnPrimPath";
    pub const DEPENDED_ON_DATA_SOURCE_LOCATOR: &str = "dependedOnDataSourceLocator";
    pub const AFFECTED_DATA_SOURCE_LOCATOR: &str = "affectedDataSourceLocator";
}

/// `HdCoordSysBindingSchemaTokens` and `HdCoordSysSchemaTokens`.
pub mod coord_sys {
    /// A prim's bindings: each name to the path of the prim it designates.
    pub const COORD_SYS_BINDING: &str = "coordSysBinding";
    /// A `coordSys` prim's own schema.
    pub const COORD_SYS: &str = "coordSys";
    /// The coordinate system's name.
    pub const NAME: &str = "name";
}

/// `HdRenderSettingsSchemaTokens` and `HdRenderProductSchemaTokens`.
pub mod render {
    pub const RENDER_SETTINGS: &str = "renderSettings";
    pub const ACTIVE: &str = "active";
    pub const CAMERA: &str = "camera";
    pub const NAMESPACED_SETTINGS: &str = "namespacedSettings";
    pub const RENDER_PRODUCTS: &str = "renderProducts";
    pub const INCLUDED_PURPOSES: &str = "includedPurposes";
    pub const MATERIAL_BINDING_PURPOSES: &str = "materialBindingPurposes";
    pub const RENDERING_COLOR_SPACE: &str = "renderingColorSpace";
    pub const UNIONED_SAMPLING_INTERVAL: &str = "unionedSamplingInterval";
    pub const DISABLE_MOTION_BLUR: &str = "disableMotionBlur";
    pub const DISABLE_DEPTH_OF_FIELD: &str = "disableDepthOfField";

    pub const PATH: &str = "path";
    pub const TYPE: &str = "type";
    pub const NAME: &str = "name";
    pub const RESOLUTION: &str = "resolution";
    pub const RENDER_VARS: &str = "renderVars";
    pub const CAMERA_PRIM: &str = "cameraPrim";
    pub const PIXEL_ASPECT_RATIO: &str = "pixelAspectRatio";
    pub const ASPECT_RATIO_CONFORM_POLICY: &str = "aspectRatioConformPolicy";
    pub const APERTURE_SIZE: &str = "apertureSize";
    pub const DATA_WINDOW_NDC: &str = "dataWindowNDC";

    pub const PASS_TYPE: &str = "passType";
    pub const RENDER_PASS: &str = "renderPass";
    pub const RENDER_SOURCE: &str = "renderSource";
    pub const DATA_TYPE: &str = "dataType";
    pub const SOURCE_NAME: &str = "sourceName";
    pub const SOURCE_TYPE: &str = "sourceType";
}

/// `HdDataSourceLocatorSentinelTokens`: locator elements that stand for
/// something other than a data source name.
pub mod sentinel {
    /// Asks a filter to read a prim's container again, whatever it holds.
    pub const CONTAINER: &str = "__containerDataSource";
}

/// `HdCollectionsSchemaTokens`, `HdCollectionSchemaTokens`,
/// `HdCategoriesSchemaTokens` and `HdInstanceCategoriesSchemaTokens`.
pub mod collections {
    pub const COLLECTIONS: &str = "collections";
    pub const MEMBERSHIP_EXPRESSION: &str = "membershipExpression";
    pub const CATEGORIES: &str = "categories";
    pub const INSTANCE_CATEGORIES: &str = "instanceCategories";
    pub const CATEGORIES_VALUES: &str = "categoriesValues";
}

/// `HdLightSchemaTokens`, and the linking names of `HdTokens`: the
/// collections a light authors (`lightLink`, `shadowLink`, `filterLink`)
/// and the light's members holding their category ids (`lightLink`,
/// `shadowLink`, and `lightFilterLink` for `filterLink`).
pub mod light {
    pub const LIGHT: &str = "light";
    pub const LIGHT_LINK: &str = "lightLink";
    pub const SHADOW_LINK: &str = "shadowLink";
    pub const FILTER_LINK: &str = "filterLink";
    pub const LIGHT_FILTER_LINK: &str = "lightFilterLink";

    pub const DOME_OFFSET: &str = "domeOffset";
    pub const FILTERS: &str = "filters";
    pub const IS_LIGHT: &str = "isLight";
    pub const MATERIAL_SYNC_MODE: &str = "materialSyncMode";
    pub const PORTALS: &str = "portals";
}

/// `HdInstancerTopologySchemaTokens` and `HdInstancedBySchemaTokens`.
pub mod instancing {
    pub const INSTANCER_TOPOLOGY: &str = "instancerTopology";
    pub const PROTOTYPES: &str = "prototypes";
    pub const INSTANCE_INDICES: &str = "instanceIndices";
    pub const MASK: &str = "mask";
    pub const INSTANCE_LOCATIONS: &str = "instanceLocations";

    pub const INSTANCED_BY: &str = "instancedBy";
    pub const PATHS: &str = "paths";
    pub const PROTOTYPE_ROOTS: &str = "prototypeRoots";

    /// The instance primvars (`HdInstancerTokens`).
    pub const INSTANCE_TRANSFORMS: &str = "hydra:instanceTransforms";
    pub const INSTANCE_ROTATIONS: &str = "hydra:instanceRotations";
    pub const INSTANCE_SCALES: &str = "hydra:instanceScales";
    pub const INSTANCE_TRANSLATIONS: &str = "hydra:instanceTranslations";
    pub const INSTANCE: &str = "instance";
    pub const INSTANCER: &str = "instancer";
    pub const INSTANCE_INDEX: &str = "instanceIndex";
    pub const PROTOTYPE_INDEX: &str = "prototypeIndex";
}

/// `HdSceneGlobalsSchemaTokens`.
pub mod scene_globals {
    pub const SCENE_GLOBALS: &str = "sceneGlobals";
    pub const PRIMARY_CAMERA_PRIM: &str = "primaryCameraPrim";
    pub const ACTIVE_RENDER_PASS_PRIM: &str = "activeRenderPassPrim";
    pub const ACTIVE_RENDER_SETTINGS_PRIM: &str = "activeRenderSettingsPrim";
    pub const START_TIME_CODE: &str = "startTimeCode";
    pub const END_TIME_CODE: &str = "endTimeCode";
    pub const TIME_CODES_PER_SECOND: &str = "timeCodesPerSecond";
    pub const CURRENT_FRAME: &str = "currentFrame";
    pub const SCENE_STATE_ID: &str = "sceneStateId";
}

/// `HdLegacyDisplayStyleSchemaTokens`.
pub mod display_style {
    pub const DISPLAY_STYLE: &str = "displayStyle";
    pub const REFINE_LEVEL: &str = "refineLevel";
    pub const FLAT_SHADING_ENABLED: &str = "flatShadingEnabled";
    pub const DISPLACEMENT_ENABLED: &str = "displacementEnabled";
    pub const DISPLAY_IN_OVERLAY: &str = "displayInOverlay";
    pub const OCCLUDED_SELECTION_SHOWS_THROUGH: &str = "occludedSelectionShowsThrough";
    pub const POINTS_SHADING_ENABLED: &str = "pointsShadingEnabled";
    pub const MATERIAL_IS_FINAL: &str = "materialIsFinal";
    pub const SHADING_STYLE: &str = "shadingStyle";
    pub const REPR_SELECTOR: &str = "reprSelector";
    pub const CULL_STYLE: &str = "cullStyle";
    pub const BACK: &str = "back";
}

/// `HdMaterialBindingsSchemaTokens` and `HdMaterialBindingSchemaTokens`.
pub mod material_bindings {
    pub const MATERIAL_BINDINGS: &str = "materialBindings";
    /// The purpose every renderer reads (`allPurpose`, the empty token).
    pub const ALL_PURPOSE: &str = "";
    pub const PATH: &str = "path";
}

/// `HdBasisCurvesSchemaTokens`, `HdBasisCurvesTopologySchemaTokens` and
/// `HdNurbsCurvesSchemaTokens`.
pub mod curves {
    pub const BASIS_CURVES: &str = "basisCurves";
    pub const NURBS_CURVES: &str = "nurbsCurves";
    pub const TOPOLOGY: &str = "topology";
    pub const CURVE_VERTEX_COUNTS: &str = "curveVertexCounts";
    pub const CURVE_INDICES: &str = "curveIndices";
    pub const BASIS: &str = "basis";
    pub const TYPE: &str = "type";
    pub const WRAP: &str = "wrap";
    pub const ORDER: &str = "order";
    pub const KNOTS: &str = "knots";
    pub const RANGES: &str = "ranges";
    pub const BEZIER: &str = "bezier";
    pub const LINEAR: &str = "linear";
    pub const SEGMENTED: &str = "segmented";
}

/// `HdNurbsPatchSchemaTokens` and `HdNurbsPatchTrimCurveSchemaTokens`.
pub mod nurbs_patch {
    pub const NURBS_PATCH: &str = "nurbsPatch";
    pub const U_VERTEX_COUNT: &str = "uVertexCount";
    pub const V_VERTEX_COUNT: &str = "vVertexCount";
    pub const U_ORDER: &str = "uOrder";
    pub const V_ORDER: &str = "vOrder";
    pub const U_KNOTS: &str = "uKnots";
    pub const V_KNOTS: &str = "vKnots";
    pub const U_FORM: &str = "uForm";
    pub const V_FORM: &str = "vForm";
    pub const U_RANGE: &str = "uRange";
    pub const V_RANGE: &str = "vRange";
    pub const TRIM_CURVE: &str = "trimCurve";
    pub const ORIENTATION: &str = "orientation";
    pub const DOUBLE_SIDED: &str = "doubleSided";

    pub const COUNTS: &str = "counts";
    pub const ORDERS: &str = "orders";
    pub const VERTEX_COUNTS: &str = "vertexCounts";
    pub const KNOTS: &str = "knots";
    pub const RANGES: &str = "ranges";
    pub const POINTS: &str = "points";
}

/// `HdGeomSubsetSchemaTokens`.
pub mod geom_subset {
    pub const GEOM_SUBSET: &str = "geomSubset";
    pub const TYPE: &str = "type";
    pub const INDICES: &str = "indices";
    pub const TYPE_FACE_SET: &str = "typeFaceSet";
    pub const TYPE_POINT_SET: &str = "typePointSet";
    pub const TYPE_CURVE_SET: &str = "typeCurveSet";
}

/// The implicit shape schemas' members (`HdSphereSchemaTokens`,
/// `HdCubeSchemaTokens`, ...). Each schema's own token is its prim type.
pub mod implicit {
    pub const RADIUS: &str = "radius";
    pub const RADIUS_TOP: &str = "radiusTop";
    pub const RADIUS_BOTTOM: &str = "radiusBottom";
    pub const HEIGHT: &str = "height";
    pub const SIZE: &str = "size";
    pub const AXIS: &str = "axis";
    pub const WIDTH: &str = "width";
    pub const LENGTH: &str = "length";
    pub const DOUBLE_SIDED: &str = "doubleSided";
}

/// `HdPrimOriginSchemaTokens`.
pub mod prim_origin {
    pub const PRIM_ORIGIN: &str = "primOrigin";
    pub const SCENE_PATH: &str = "scenePath";
}

/// `HdMaterialSchemaTokens`.
pub mod material {
    pub const MATERIAL: &str = "material";

    pub const ALL: &str = "__all";
    pub const COLOR_SPACE: &str = "colorSpace";
    pub const CONFIG: &str = "config";
    pub const DISPLACEMENT: &str = "displacement";
    pub const DISPLAY_GROUP: &str = "displayGroup";
    pub const DISPLAY_NAME: &str = "displayName";
    pub const INPUT_CONNECTIONS: &str = "inputConnections";
    pub const INPUT_NAME: &str = "inputName";
    pub const INTERFACE: &str = "interface";
    pub const LIGHT: &str = "light";
    pub const LIGHT_FILTER: &str = "lightFilter";
    pub const MAPPINGS: &str = "mappings";
    pub const NODES: &str = "nodes";
    pub const NODE_IDENTIFIER: &str = "nodeIdentifier";
    pub const NODE_PATH: &str = "nodePath";
    pub const NODE_TYPE_INFO: &str = "nodeTypeInfo";
    pub const PARAMETERS: &str = "parameters";
    pub const PARAMETER_ORDER: &str = "parameterOrder";
    pub const RENDER_CONTEXT_NODE_IDENTIFIERS: &str = "renderContextNodeIdentifiers";
    pub const SURFACE: &str = "surface";
    pub const TERMINALS: &str = "terminals";
    pub const TYPE_NAME: &str = "typeName";
    pub const UNIVERSAL: &str = "";
    pub const UPSTREAM_NODE_OUTPUT_NAME: &str = "upstreamNodeOutputName";
    pub const UPSTREAM_NODE_PATH: &str = "upstreamNodePath";
    pub const VALUE: &str = "value";
    pub const VOLUME: &str = "volume";
}

/// `HdCameraSchemaTokens`.
pub mod camera {
    pub const CAMERA: &str = "camera";
    pub const LINEAR_EXPOSURE_SCALE: &str = "linearExposureScale";
}

/// `HdVolumeFieldBindingSchemaTokens` and `HdVolumeFieldSchemaTokens`.
pub mod volume {
    pub const FIELD_DATA_TYPE: &str = "fieldDataType";
    pub const FIELD_INDEX: &str = "fieldIndex";
    pub const FIELD_NAME: &str = "fieldName";
    pub const FILE_PATH: &str = "filePath";
    pub const VECTOR_DATA_ROLE_HINT: &str = "vectorDataRoleHint";
    pub const VOLUME_FIELD: &str = "volumeField";
    pub const VOLUME_FIELD_BINDING: &str = "volumeFieldBinding";
}

/// `HdBuiltinMaterialSchemaTokens` (`builtinMaterial`).
pub mod builtin_material {
    pub const BUILTIN_MATERIAL: &str = "builtinMaterial";
}

/// `HdRendererCreateArgsSchemaTokens`: the arguments a host creates a
/// renderer with.
pub mod renderer_create_args {
    pub const RENDERER_CREATE_ARGS: &str = "rendererCreateArgs";
    pub const GPU_ENABLED: &str = "gpuEnabled";
    pub const DRIVERS: &str = "drivers";
    pub const HGI: &str = "hgi";
}
