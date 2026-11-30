//! Hydra's core (C++ `Hd`): the scene index and its observers, the data
//! sources a prim's data is read through, locators naming that data, the
//! schemas and tokens Hydra reads it by, and Hydra's own filters: merging,
//! flattening and dependency forwarding. Its renderer side: renderers and
//! their plugins, and the filters a render index applies before a renderer.
//!
//! A scene index and its data sources are `Rc`-based: they stay on the
//! thread that owns the index. The values they hand out are openusd values,
//! which can cross threads.

pub mod collection;
pub mod data_source;
pub mod dependency_forwarding;
pub mod flattening;
pub mod locator;
pub mod merging;
pub mod renderer;
pub mod scene_index;
pub mod scene_index_plugin;
pub mod schema;
pub mod tokens;

pub use collection::{CollectionExpressionEvaluator, MatchKind};
pub use data_source::{
    Container, ContainerHandle, DataSource, Overlay, Sampled, SampledHandle, Vector, VectorHandle, locate,
};
pub use dependency_forwarding::DependencyForwardingSceneIndex;
pub use flattening::{
    FlattenedDataSourceContext, FlattenedDataSourceProvider, FlattenedDataSourceProviderHandle, FlatteningSceneIndex,
    flattened_data_source_providers,
};
pub use locator::{Locator, LocatorSet};
pub use merging::MergingSceneIndex;
pub use renderer::{CreateRendererError, CreatedRenderer, Renderer, RendererPlugin, Unsupported, create_renderer};
pub use scene_index::{
    Added, Dirtied, Observer, Observers, Prim, PrimView, Removed, Renamed, RetainedSceneIndex, SceneIndex,
    SceneIndexHandle, prim_view, renamed_as_removed_and_added,
};
pub use scene_index_plugin::{InsertionOrder, RendererFilter, renderer_filters};
