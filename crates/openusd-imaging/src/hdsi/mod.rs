//! Hydra's scene index filters (C++ `Hdsi`): light linking, notice
//! batching by prim type, scene globals, coordinate system prims and legacy
//! display style overrides; and the prim managing observer a renderer
//! observes its terminal scene index with.

pub mod coord_sys_prim;
pub mod legacy_display_style_override;
pub mod light_linking;
pub mod prim_managing;
pub mod prim_type_notice_batching;
pub mod scene_globals;

pub use coord_sys_prim::CoordSysPrimSceneIndex;
pub use legacy_display_style_override::LegacyDisplayStyleOverrideSceneIndex;
pub use light_linking::{LightLinkingPrimTypes, LightLinkingSceneIndex};
pub use prim_managing::{ManagedPrim, PrimFactory, PrimManagingObserver, PrimManagingRenderer};
pub use prim_type_notice_batching::{PrimTypeNoticeBatchingSceneIndex, PrimTypePriority};
pub use scene_globals::SceneGlobalsSceneIndex;
