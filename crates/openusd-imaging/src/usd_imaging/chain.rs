//! UsdImaging's chain of scene indices over a stage scene index
//! (`UsdImagingCreateSceneIndices`).

use std::rc::Rc;

use crate::hd::scene_index::SceneIndexHandle;
use crate::usd_imaging::StageSceneIndex;
use crate::usd_imaging::draw_mode::DrawModeSceneIndex;
use crate::usd_imaging::extent_resolving::{self, ExtentResolvingSceneIndex};
use crate::usd_imaging::instance_proxy_path_translation::InstanceProxyPathTranslationSceneIndex;
use crate::usd_imaging::material_bindings_resolving::MaterialBindingResolvingSceneIndex;
use crate::usd_imaging::native_instancing::NativeInstancingSceneIndex;
use crate::usd_imaging::point_instancing::PointInstancingSceneIndex;
use crate::usd_imaging::render_settings_flattening::RenderSettingsFlatteningSceneIndex;
use crate::usd_imaging::tokens::material_bindings;
use crate::usd_imaging::unloaded_draw_mode::UnloadedDrawModeSceneIndex;

/// The standard chain over `stage`: the filters
/// `UsdImagingCreateSceneIndices` builds with its default options
/// ([`StandardOptions::default`]), no overrides callback and no UsdImaging
/// scene index plugins, in its order:
///
/// 1. extent resolving (`extentsHint` for the `geometry`, `render` and
///    `proxy` purposes);
/// 2. point instancer prototype propagation;
/// 3. native instancer prototype propagation (which flattens the stage and
///    each prototype, and appends the draw mode scene index to each);
/// 4. instance proxy path translation (of `usdMaterialBindings`);
/// 5. material binding resolving;
/// 6. render settings flattening.
///
/// Left out, as they change nothing the chain exposes or notifies: the
/// locator caching scene index on `material` (a cache), the notice batching
/// scene index (a pass-through until a client enables batching) and the
/// selection scene index (adds nothing until something is selected).
///
/// Light linking, dependency forwarding and the scene globals a host sets
/// are not in it: a render index adds them over it, as a renderer's scene
/// index plugins ([`renderer_filters`](crate::hd::renderer_filters),
/// [`create_renderer`](crate::hd::create_renderer)).
///
/// [`standard_with`] builds it with UsdImaging's options.
pub fn standard(stage: Rc<StageSceneIndex>) -> SceneIndexHandle {
    standard_with(stage, StandardOptions::default())
}

/// The options of [`standard_with`], those of
/// `UsdImagingCreateSceneIndicesInfo` that change the chain, with its
/// defaults: the draw mode scene index added, unloaded prims left out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StandardOptions {
    /// `addDrawModeSceneIndex`: a [`DrawModeSceneIndex`] appended to the
    /// flattened scene of the stage and of each propagated prototype, so
    /// that a model with `model:drawMode` `origin`, `bounds` or `cards`
    /// (and `model:applyDrawMode`) is drawn as its standin.
    pub add_draw_mode_scene_index: bool,
    /// `displayUnloadedPrimsWithBounds`: the stage index includes unloaded
    /// prims ([`StageSceneIndex::set_include_unloaded_prims`]), and an
    /// [`UnloadedDrawModeSceneIndex`] after it draws each unloaded prim as
    /// its bounds (through the draw mode scene index, so it needs
    /// [`add_draw_mode_scene_index`](Self::add_draw_mode_scene_index) too to
    /// draw anything). As in UsdImaging, build the chain before setting the
    /// stage.
    pub display_unloaded_prims_with_bounds: bool,
}

impl Default for StandardOptions {
    fn default() -> Self {
        Self {
            add_draw_mode_scene_index: true,
            display_unloaded_prims_with_bounds: false,
        }
    }
}

/// The standard chain over `stage` with `options`: the filters
/// `UsdImagingCreateSceneIndices` builds with those options, in its order.
/// The options change [`standard`]'s chain so:
///
/// - `display_unloaded_prims_with_bounds` sets the stage index to include
///   unloaded prims and inserts the unloaded draw mode scene index before
///   extent resolving;
/// - `add_draw_mode_scene_index` gives native instancer propagation the
///   draw mode scene index as its append callback, applied to the
///   flattened scene of the stage and of each USD prototype, before
///   instance aggregation.
pub fn standard_with(stage: Rc<StageSceneIndex>, options: StandardOptions) -> SceneIndexHandle {
    let mut input: SceneIndexHandle = stage.clone();
    if options.display_unloaded_prims_with_bounds {
        stage.set_include_unloaded_prims(true);
        input = UnloadedDrawModeSceneIndex::new(input);
    }
    let extents = ExtentResolvingSceneIndex::new(input, extent_resolving::STANDARD_PURPOSES.iter().copied());
    let point = PointInstancingSceneIndex::new(extents);
    let append = options
        .add_draw_mode_scene_index
        .then(DrawModeSceneIndex::append_callback);
    let native = NativeInstancingSceneIndex::with_append_callback(point, append);
    // Bindings may name prims inside native instances.
    let proxies = InstanceProxyPathTranslationSceneIndex::new(native, [material_bindings::USD_MATERIAL_BINDINGS]);
    let bindings = MaterialBindingResolvingSceneIndex::new(proxies);
    RenderSettingsFlatteningSceneIndex::new(bindings)
}
