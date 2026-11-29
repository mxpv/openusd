//! A Hydra-style imaging layer for openusd: scene indices over a USD stage,
//! as C++ Hydra 2.0 and UsdImaging build them.
//!
//! - [`hd`]: Hydra's core, the scene index contract, data sources,
//!   locators, schemas and tokens, and the merging, flattening and
//!   dependency forwarding scene indices.

pub mod hd;
