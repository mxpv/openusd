//! A Hydra-style imaging layer for openusd: scene indices over a USD stage,
//! as C++ Hydra 2.0 and UsdImaging build them.
//!
//! - [`hd`]: Hydra's core, the scene index contract, data sources,
//!   locators, schemas and tokens, collection expressions, and the merging,
//!   flattening and dependency forwarding scene indices.
//! - [`hdsi`]: Hydra's scene index filters.
//! - [`usd_imaging`]: UsdImaging's stage scene index, a USD stage read as a
//!   scene index through prim adapters.
//! - [`render`]: render control over a terminal scene index, ahead of
//!   Hydra's own.

pub mod hd;
pub mod hdsi;
pub mod render;
pub mod usd_imaging;
