//! Renderers and renderer plugins, the consumer side of a terminal scene
//! index, in Hydra 2.0's shape.
//!
//! - [`Renderer`] is `HdRenderer`: what a plugin creates over the terminal
//!   scene index, and what the host holds and updates. Its one method,
//!   [`update`](Renderer::update), is Hydra 2.0's `HdRenderDelegate::Update`,
//!   called before rendering to process what the terminal index notified
//!   since the last update (`HdRenderer` itself is a stub in 26.08).
//! - [`RendererPlugin`] is `HdRendererPlugin`'s Hydra 2.0 API: whether it is
//!   supported for given create args (`IsSupported`, with the reason why
//!   not), the renderer's scene index plugins (which C++ registers per
//!   renderer in `HdSceneIndexPluginRegistry`), and the renderer over a
//!   terminal index (`CreateRenderer`).
//! - [`create_renderer`] ties them to a host's input, as
//!   `UsdImagingGLEngine::_CreateSceneIndexChainAndRenderer` does.
//!
//! A plugin names its renderer's concrete type: nothing loads at run time,
//! so a host knows its plugin and calls its renderer's own API directly.
//! Hydra's render control (`HdLegacyRenderControlInterface`, which
//! `HdRenderer` is to replace) is not ported: Hydra has not settled it.
//!
//! Like the scene indices it observes, a renderer stays on the thread that
//! owns them.

use std::fmt;

use crate::hd::scene_index::SceneIndexHandle;
use crate::hd::scene_index_plugin::{RendererFilter, renderer_filters};
use crate::hd::schema::RendererCreateArgsSchema;

/// A renderer over a terminal scene index (`HdRenderer`). Dropping it
/// releases it, as destroying Hydra's renderer handle does.
pub trait Renderer {
    /// Processes what the terminal index notified since the last update
    /// (`HdRenderDelegate::Update`). The host calls it before rendering.
    fn update(&self);
}

/// Why a plugin is not supported (`IsSupported`'s `reasonWhyNot`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    pub reason: String,
}

impl Unsupported {
    pub fn new(reason: impl Into<String>) -> Self {
        Self { reason: reason.into() }
    }
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "renderer not supported: {}", self.reason)
    }
}

impl std::error::Error for Unsupported {}

/// A renderer plugin (`HdRendererPlugin`'s Hydra 2.0 API).
pub trait RendererPlugin {
    /// The renderer it creates.
    type Renderer: Renderer;

    /// Whether the plugin is supported for `args`, and why not
    /// (`IsSupported`).
    fn is_supported(&self, args: &RendererCreateArgsSchema) -> Result<(), Unsupported>;

    /// The renderer's scene index plugins. A fresh list on each call: a
    /// filter's builder is not shared.
    fn renderer_filters(&self) -> Vec<RendererFilter> {
        Vec::new()
    }

    /// The renderer over `terminal`, or `None` when the plugin declines
    /// (`CreateRenderer`). Asked only once
    /// [`is_supported`](Self::is_supported) has answered yes.
    fn create_renderer(&self, terminal: SceneIndexHandle, args: &RendererCreateArgsSchema) -> Option<Self::Renderer>;
}

/// A renderer with the terminal scene index it was created over, as
/// `UsdImagingGLEngine` keeps `_terminalSceneIndex` beside `_renderer`.
pub struct CreatedRenderer<R> {
    /// The scene index the renderer observes: the input with the host's and
    /// the plugin's filters applied.
    pub terminal: SceneIndexHandle,
    pub renderer: R,
}

/// Why [`create_renderer`] gave no renderer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CreateRendererError {
    /// The plugin is not supported for the create args; no filter was
    /// built.
    Unsupported(Unsupported),
    /// The plugin is supported but created no renderer.
    Declined,
}

impl From<Unsupported> for CreateRendererError {
    fn from(unsupported: Unsupported) -> Self {
        Self::Unsupported(unsupported)
    }
}

impl fmt::Display for CreateRendererError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(unsupported) => unsupported.fmt(f),
            Self::Declined => f.write_str("the renderer plugin created no renderer"),
        }
    }
}

impl std::error::Error for CreateRendererError {}

/// A renderer created by `plugin` over `input`, as
/// `UsdImagingGLEngine::_CreateSceneIndexChainAndRenderer`.
///
/// Support is checked first (`IsSupported`), before any filter is built.
/// Then the host's filters (`host_filters`, for every renderer) and the
/// plugin's ([`RendererPlugin::renderer_filters`]) are applied over `input`
/// in [`renderer_filters`]' order, and the plugin creates its renderer over
/// the result, returned with it as the terminal scene index.
pub fn create_renderer<P: RendererPlugin>(
    input: SceneIndexHandle,
    host_filters: &[RendererFilter],
    plugin: &P,
    args: &RendererCreateArgsSchema,
) -> Result<CreatedRenderer<P::Renderer>, CreateRendererError> {
    plugin.is_supported(args)?;
    let terminal = renderer_filters(input, host_filters, &plugin.renderer_filters());
    let renderer = plugin
        .create_renderer(terminal.clone(), args)
        .ok_or(CreateRendererError::Declined)?;
    Ok(CreatedRenderer { terminal, renderer })
}
