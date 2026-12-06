//! Render control over a terminal scene index: what a renderer can do, what
//! it renders, starting, stopping and pausing it, reading its images from
//! any thread, and observing its progress as a scene index.
//!
//! # Ahead of Hydra
//!
//! Hydra 2.0's `HdRenderer` is a stub: its only method returns
//! `HdLegacyRenderControlInterface`, which Hydra plans to replace, so
//! [`Renderer`](crate::hd::renderer::Renderer) has one method, `update`.
//! This module drafts the control side ahead of Hydra, on the pieces C++
//! already has, and is to be reconciled with Hydra's API when it settles:
//!
//! | Here | C++ |
//! |---|---|
//! | [`Control`]'s pause, resume and stop, a new [`render`](ControlledRenderer::render) to restart, [`Capabilities`]' flags | `HdRenderDelegate`'s `Pause`, `Resume`, `Stop`, `Restart`, `IsPauseSupported`, `IsStopSupported`; `UsdImagingGLEngine::PauseRenderer` and friends |
//! | [`Frame`], [`DeviceImage`] | `HdRenderBuffer` (`Map`, `IsConverged`), `UsdImagingGLEngine::GetAovTexture` |
//! | [`RunState`], [`Control::wait`] | `UsdImagingGLEngine::IsConverged` |
//! | [`SettingDescriptor`], [`CommandDescriptor`], [`Capabilities`] | `GetRenderSettingDescriptors`, `GetRendererCommandDescriptors`, `GetCapabilities` |
//! | [`SettingsOverrideSceneIndex`] | `SetRenderSetting` and `HdRenderSettingsMap`, as a filter over the render settings prim instead |
//! | the output index's stats | `GetRenderStats` |
//! | [`targets`] | the render settings, product and var schemas, which Hydra 2.0 renders from |
//! | [`Drivers`] | `HdDriver`, the device a host hands a renderer |
//!
//! What C++ has no counterpart for is the reporting: the renderer's state,
//! progress and outputs as a scene index, and the [`Invalidation`] an edit
//! costs.
//!
//! # Model
//!
//! - What to render is scene data. A render reads the active render
//!   settings prim that the scene globals name, with its products and vars
//!   ([`targets`]). A [`RenderRequest`] carries only per-call overrides.
//!   Host overrides of renderer settings are a filter
//!   ([`SettingsOverrideSceneIndex`]), not a settings map.
//! - What the renderer reports is a scene index. Its state, progress,
//!   stats and capabilities, and one prim per product and per var, are an
//!   [`OutputSceneIndex`], observed like any input index. Pixels are not in
//!   it: a var's `renderBuffer/generation` is dirtied for each new
//!   snapshot, and the host reads the [`Frame`] through the control handle.
//! - Two thread worlds. A [`ControlledRenderer`] stays on the thread
//!   that owns its scene indices, as every scene index does. Its
//!   [`ControlHandle`] is `Send + Sync`: stop, pause, wait and frame reads
//!   work from any thread. Render threads queue their changes, and the owning
//!   thread sends the output notices when it calls
//!   [`poll`](ControlledRenderer::poll) or `update`.
//! - A frame says what it shows. It names its render and carries the
//!   [`RenderView`] that render read (camera, lens, framing, time, colour
//!   space); an identifier var's frame carries an [`IdTable`], so a host
//!   picks from frames alone. Every var refines as the render does.
//! - A host builds its panels from data. Setting descriptors carry a
//!   label, help and group; the `hostBytes` and `deviceBytes` stats
//!   ([`tokens::stats`]) report the memory held, readable from the control
//!   handle.
//! - The renderer decides what an edit costs. After updates it reports
//!   an [`Invalidation`]: keep converging, restart, or recreate it.
//!
//! # The host loop
//!
//! Create the renderer over a chain
//! ([`create_renderer`](crate::hd::renderer::create_renderer)), then
//! on the owning thread: call `update` once per tick (it processes the
//! scene's notices and sends the output notices), `render` when
//! [`invalidation`](ControlledRenderer::invalidation) says the image is
//! stale, and read a var's frame from the [`ControlHandle`] when the output
//! index dirties its `renderBuffer/generation`. A batch host waits for
//! convergence with [`Control::wait`] from any thread.
//!
//! The `testing` feature adds `render::testing`: a renderer meeting
//! every requirement, whose pixels tests can predict. Its module
//! documentation runs this loop as a tested example
//! (`cargo test -p openusd-imaging --features testing --doc`).

mod capabilities;
mod control;
mod device;
mod output;
mod renderer;
mod settings_override;
pub mod targets;
pub mod tokens;
mod types;

pub use capabilities::{AovDescriptor, Capabilities, CommandDescriptor, SettingDescriptor, SettingType};
pub use control::{Changes, Control, ControlHandle, Shared};
pub use device::{DeviceImage, DeviceImageHandle, Drivers, ReadbackError};
pub use output::OutputSceneIndex;
pub use renderer::{ControlledRenderer, InvalidationTracker, TrackedNotice, restart_on_any_notice};
pub use settings_override::SettingsOverrideSceneIndex;
pub use targets::{ProductTarget, RenderTargets, RenderView, VarTarget};
pub use types::{
    Convergence, Frame, FramePixels, IdTable, Invalidation, PixelFormat, PixelRect, ProductWriter, RenderError,
    RenderRequest, RunState,
};

#[cfg(feature = "testing")]
pub mod testing;
