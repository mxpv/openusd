# openusd-imaging

[![Crates.io Version](https://img.shields.io/crates/v/openusd-imaging)](https://crates.io/crates/openusd-imaging)
[![docs.rs](https://img.shields.io/docsrs/openusd-imaging)](https://docs.rs/crate/openusd-imaging/latest)
[![CI](https://github.com/mxpv/openusd/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/mxpv/openusd/actions/workflows/ci.yml)

Hydra 2.0-style scene indices for [openusd](https://github.com/mxpv/openusd/tree/main/crates/openusd):
a renderer reads a scene as prims, each a lazily read tree of data, and is
told which prims were added, removed and dirtied, as C++ Hydra's scene
indices and UsdImaging build them over a USD stage. Prim paths, schema and
token names, data layout and dirty locators follow OpenUSD 26.08.
The stage scene index also supports
[`hydra:expandInstances`](https://github.com/PixarAnimationStudios/OpenUSD/commit/bf59aa4325f41a537aa360f78f88333d0ed32871).
Set this uniform boolean on a native instance to expose its descendants
in Hydra while keeping the USD instance intact.

The crate is being filled in, along the C++ libraries: Hydra's core and
filters (`hd`), the `hdsi` filters, UsdImaging's stage scene index,
filters and chain (`usd_imaging`), and render control (`render`) are here. See
[issue #200](https://github.com/mxpv/openusd/issues/200).

## What it has

| C++ | Here | Notes |
|-----|------|-------|
| `HdDataSourceLocator`, `HdDataSourceLocatorSet` | `hd::{Locator, LocatorSet}` | A set is kept minimal: a locator covered by another is dropped |
| `HdContainerDataSource`, `HdVectorDataSource`, `HdSampledDataSource`, `HdBlockDataSource` | `hd::{Container, Vector, Sampled, DataSource}` | `Rc` handles; values are `vt::Value`s |
| `HdOverlayContainerDataSource` | `hd::Overlay` | A block hides weaker data |
| `HdInvalidatableContainerDataSource` | `hd::data_source::Invalidatable`, through `Container::as_invalidatable` | |
| `HdRetainedContainerDataSource`, `HdRetainedSmallVectorDataSource`, `HdRetainedTypedSampledDataSource`, `HdRetainedTypedMultisampledDataSource` | `hd::data_source::retained::{RetainedContainer, RetainedVector, RetainedSampled}` | |
| `HdGetContributingSampleTimesForInterval`, `HdGetMergedContributingSampleTimesForInterval` | `hd::data_source::{contributing_sample_times, merged_sample_times}` | |
| `HdSceneIndexBase`, `HdSceneIndexObserver` | `hd::{SceneIndex, Observer}` | Added, removed, dirtied and renamed notices |
| `HdRetainedSceneIndex` | `hd::RetainedSceneIndex` | |
| `HdSceneIndexPrimView` | `hd::prim_view` | |
| `HdMergingSceneIndex` | `hd::MergingSceneIndex` | Children of a path are listed in input order |
| `HdFlatteningSceneIndex`, `HdFlattenedDataSourceProvider` | `hd::{FlatteningSceneIndex, FlattenedDataSourceProvider}` | Providers given as name and provider pairs |
| `HdFlattenedDataSourceProviders` | `hd::flattened_data_source_providers` | xform, visibility, purpose, primvars, coordinate system bindings |
| `HdDependencyForwardingSceneIndex` | `hd::DependencyForwardingSceneIndex` | |
| `HdRenderer`, `HdRendererPlugin` | `hd::{Renderer, RendererPlugin, create_renderer}` | Hydra 2.0's API: a renderer's `update`, a plugin's support, filters and renderer. Remaining — render control, which Hydra has not settled |
| `HdSceneIndexPluginRegistry` | `hd::{RendererFilter, InsertionOrder, renderer_filters}` | The host's filters and a renderer's, in the default `CppRegistrationOnly` order; no registry, nothing loaded at run time. Remaining — the dome light camera visibility and scene material pruning indices `UsdImagingGLEngine` adds with its scene globals |
| `HdRendererCreateArgsSchema` | `hd::schema::RendererCreateArgsSchema` | `gpuEnabled`. Remaining — `drivers` (`hgi`) |
| Schemas | `hd::schema` | Xform, mesh, mesh topology, subdivision tags, primvars (flattened as Hydra flattens them), visibility, purpose, extent, dependencies, coordinate systems, render settings and products. Remaining — a product's render vars (`HdRenderVarSchema`) |
| `HdPrimTypeTokens` and the schemas' tokens | `hd::tokens` | |
| `HdCollectionExpressionEvaluator`, `HdGetCollectionPredicateLibrary` | `hd::{CollectionExpressionEvaluator, collection::predicate_library}` | Predicates are judged on the scene index's prim |
| `HdsiLightLinkingSceneIndex` | `hdsi::LightLinkingSceneIndex` | Category ids `group_N` in the order collections are met |
| `HdsiPrimTypeNoticeBatchingSceneIndex` | `hdsi::PrimTypeNoticeBatchingSceneIndex` | |
| `HdsiSceneGlobalsSceneIndex` | `hdsi::SceneGlobalsSceneIndex` | |
| `HdsiCoordSysPrimSceneIndex` | `hdsi::CoordSysPrimSceneIndex` | |
| `HdsiLegacyDisplayStyleOverrideSceneIndex` | `hdsi::LegacyDisplayStyleOverrideSceneIndex` | |
| `HdsiPrimManagingSceneIndexObserver` | `hdsi::PrimManagingObserver` | Managed prims from a factory, with a typed lookup |
| Render control (ahead of Hydra) | `render` | Starting, pausing, stopping a renderer, its frames and progress, its state and outputs as a scene index; on `HdRenderDelegate`'s and `HdRenderBuffer`'s shapes where C++ has them. The `testing` feature adds a test renderer. Remaining — two-channel, 64-bit and half pixel formats; a device frame's format and size checked against its image; empty output namespaces pruned on a target switch |
| `UsdImagingStageSceneIndex` | `usd_imaging::StageSceneIndex` | Edits queue until `apply_pending_updates`. The index respects the stage's load set and population mask. `hydra:expandInstances` exposes an instance's descendants recursively. Remaining — a direct edit of a referenced layer also dirties a stage prim spelled as its paths |
| `UsdImagingPrimAdapter`, the adapter manager | `usd_imaging::adapter::{Adapter, AdapterRegistry}` | A prim's adapters in C++'s order: keyless, its type's (or the prim data), then each applied API schema's. Remaining — imaging subprims; a property change that repopulates |
| Data on every prim | `usd_imaging::{xform, primvars, imageable, model, prim_info, prim_origin, globals}` | Transform and `geomXformVectors`, primvars, visibility, purpose, extent, `extentsHint`, `model`, `__usdPrimInfo`, `primOrigin`; the root's `sceneGlobals` and `__usdUpAxis`. Remaining — `primOrigin`'s path as an `OriginPath` |
| Geometry adapters | `usd_imaging::{mesh, curves, nurbs_patch, implicit, geom_subset}` | Mesh, basis and NURBS curves, NURBS patches, points, the implicit shapes and geometry subsets. Remaining — tetrahedral meshes |
| `UsdImagingCameraAdapter` | `usd_imaging::camera` | |
| `UsdImagingMaterialAdapter`, `UsdImagingMaterialBindingAPIAdapter` | `usd_imaging::{material, material_binding}` | The material network in each render context and `__all`; a material represents its shaders and node graphs. Remaining — the node identifiers Sdr gives a shader without `info:id` |
| Light adapters, `UsdImagingLightAPIAdapter`, `UsdImagingLightFilterAdapter` | `usd_imaging::light` | A light filter represents its shaders |
| `UsdImagingCollectionAPIAdapter`, `UsdImagingCoordSysAPIAdapter` | `usd_imaging::{collection, coord_sys}` | One per applied instance; a rule-based collection's membership as one path expression |
| Render settings, product, var and pass adapters | `usd_imaging::render` | `__usdRenderSettings`, `__usdRenderProduct`, `__usdRenderVar`, and `renderPass` |
| `UsdImagingVolumeAdapter`, the field asset adapters | `usd_imaging::volume` | |
| `UsdImagingParticleFieldAdapter` | `usd_imaging::particle_field` | A field's float or `half` attributes as its primvars |
| `UsdImagingGeomModelAPIAdapter` | `usd_imaging::model` | `geomModel` |
| `UsdImagingPointInstancerAdapter` | `usd_imaging::point_instancer` | `instancerTopology`, and the instance data as primvars |
| `UsdImagingFlattenedDataSourceProviders` | `usd_imaging::flattened_data_source_providers` | Hydra's, with material bindings, `geomModel`, `model` and `__usdUpAxis` |
| `UsdImagingNiPrototypePropagatingSceneIndex` | `usd_imaging::native_instancing::NativeInstancingSceneIndex` | Instances aggregated by prototype and their bindings; prototypes under `UsdNiPropagatedPrototypes` |
| `UsdImagingPiPrototypePropagatingSceneIndex` | `usd_imaging::point_instancing::PointInstancingSceneIndex` | Prototypes copied under `ForInstancer<hash>` |
| `UsdImagingRerootingContainerDataSource` | `usd_imaging::rerooting` | |
| `UsdImaging_InstanceProxyPathTranslationSceneIndex` | `usd_imaging::instance_proxy_path_translation::InstanceProxyPathTranslationSceneIndex` | |
| `UsdImagingDrawModeSceneIndex`, `UsdImagingUnloadedDrawModeSceneIndex` | `usd_imaging::{draw_mode, unloaded_draw_mode}` | Origin, bounds and cards stand-ins. Remaining — `fromTexture` cards, which need image metadata |
| `UsdImagingExtentResolvingSceneIndex` | `usd_imaging::extent_resolving::ExtentResolvingSceneIndex` | |
| `UsdImagingMaterialBindingsResolvingSceneIndex` | `usd_imaging::material_bindings_resolving::MaterialBindingResolvingSceneIndex` | |
| `UsdImagingRenderSettingsFlatteningSceneIndex` | `usd_imaging::render_settings_flattening::RenderSettingsFlatteningSceneIndex` | |
| `UsdImagingUsdRenderSettingsSchema` | `usd_imaging::schema::UsdRenderSettingsSchema` | A settings prim's `__usdRenderSettings`, before flattening. Remaining — `UsdImagingUsdRenderProductSchema`, `UsdImagingUsdRenderVarSchema` |
| `UsdImagingCreateSceneIndices` | `usd_imaging::chain::{standard, standard_with}` | The scene indices UsdImaging stacks over a stage scene index, in its order. Remaining — UsdImaging scene index plugins |

A scene index and its data sources stay on the thread that owns the index.
The values they hand out are openusd values, which can cross threads.

## Cargo features

| Feature | Adds |
|---|---|
| `testing` | `render::testing`: a renderer whose pixels tests can predict, for a host testing its render loop |

## License

MIT
