//! Hydra's core (C++ `Hd`): the scene index and its observers, the data
//! sources a prim's data is read through, locators naming that data, and
//! the schemas and tokens Hydra reads it by.
//!
//! A scene index and its data sources are `Rc`-based: they stay on the
//! thread that owns the index. The values they hand out are openusd values,
//! which can cross threads.

pub mod data_source;
pub mod locator;
pub mod scene_index;
pub mod schema;
pub mod tokens;

pub use data_source::{
    Container, ContainerHandle, DataSource, Overlay, Sampled, SampledHandle, Vector, VectorHandle, locate,
};
pub use locator::{Locator, LocatorSet};
pub use scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, RetainedSceneIndex, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
