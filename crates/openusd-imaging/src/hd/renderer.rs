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
//! - [`create_renderer`] ties them to a host's inputs, as
//!   `UsdImagingGLEngine::_CreateSceneIndicesAndRenderer` does.
//!
//! A plugin names its renderer's concrete type, so a host calls its
//! renderer's own API directly.
//!
//! Like the scene indices it observes, a renderer stays on the thread that
//! owns them.

use std::rc::Rc;

use crate::hd::merging::MergingSceneIndex;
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
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("renderer not supported: {reason}")]
pub struct Unsupported {
    /// The plugin's reason, for the host to show.
    pub reason: String,
}

impl Unsupported {
    /// Not supported for `reason`.
    pub fn new(reason: impl Into<String>) -> Self {
        Self { reason: reason.into() }
    }
}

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
///
/// The renderer is declared first. Dropping the pair releases the renderer
/// while its terminal is still alive, as the engine destroys them.
pub struct CreatedRenderer<R> {
    /// The renderer the plugin created.
    pub renderer: R,
    /// The scene index the renderer observes: [`merging`](Self::merging)
    /// with the host's and the plugin's filters applied.
    pub terminal: SceneIndexHandle,
    /// The merging index the filters apply over, which the host adds its
    /// inputs to (`_mergingSceneIndex`).
    pub merging: Rc<MergingSceneIndex>,
}

/// Why [`create_renderer`] gave no renderer.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CreateRendererError {
    /// The plugin is not supported for the create args; no filter was
    /// built.
    #[error(transparent)]
    Unsupported(#[from] Unsupported),
    /// The plugin is supported but created no renderer. The filters were
    /// built and their callbacks called.
    #[error("the renderer plugin created no renderer")]
    Declined,
}

/// A renderer created by `plugin`, as
/// `UsdImagingGLEngine::_CreateSceneIndicesAndRenderer`.
///
/// Support is checked first (`IsSupported`), before any filter is built.
/// Then the host's filters (`host_filters`, for every renderer) and the
/// plugin's ([`RendererPlugin::renderer_filters`]) are applied over an empty
/// [`MergingSceneIndex`] in [`renderer_filters`]' order, and the plugin
/// creates its renderer over the result, the terminal scene index. The host
/// then adds its inputs to [`CreatedRenderer::merging`], and the renderer is
/// notified of each of their prims as added.
pub fn create_renderer<P: RendererPlugin>(
    host_filters: &[RendererFilter],
    plugin: &P,
    args: &RendererCreateArgsSchema,
) -> Result<CreatedRenderer<P::Renderer>, CreateRendererError> {
    plugin.is_supported(args)?;
    let merging = MergingSceneIndex::new();
    let terminal = renderer_filters(merging.clone(), host_filters, &plugin.renderer_filters());
    let renderer = plugin
        .create_renderer(terminal.clone(), args)
        .ok_or(CreateRendererError::Declined)?;
    Ok(CreatedRenderer {
        renderer,
        terminal,
        merging,
    })
}
