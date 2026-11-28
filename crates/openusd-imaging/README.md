# openusd-imaging

[![Crates.io Version](https://img.shields.io/crates/v/openusd-imaging)](https://crates.io/crates/openusd-imaging)
[![docs.rs](https://img.shields.io/docsrs/openusd-imaging)](https://docs.rs/crate/openusd-imaging/latest)
[![CI](https://github.com/mxpv/openusd/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/mxpv/openusd/actions/workflows/ci.yml)

Hydra 2.0-style scene indices for [openusd](https://github.com/mxpv/openusd/tree/main/crates/openusd):
a renderer reads a scene as prims, each a lazily read tree of data, and is
told which prims were added, removed and dirtied, as C++ Hydra's scene
indices and UsdImaging build them over a USD stage. Prim paths, schema and
token names, data layout and dirty locators follow OpenUSD 26.08.

The crate is being filled in, along the C++ libraries: Hydra's core (`hd`)
is here; Hydra's filters, the `hdsi` filters and UsdImaging's stage scene
index follow. See [issue #200](https://github.com/mxpv/openusd/issues/200).

## What it has

| C++ | Here | Notes |
|-----|------|-------|
| `HdDataSourceLocator`, `HdDataSourceLocatorSet` | `hd::locator::{Locator, LocatorSet}` | A set is kept minimal: a locator covered by another is dropped |
| `HdContainerDataSource`, `HdVectorDataSource`, `HdSampledDataSource`, `HdBlockDataSource` | `hd::data_source::{Container, Vector, Sampled, DataSource}` | `Rc` handles; values are `vt::Value`s |
| `HdOverlayContainerDataSource` | `hd::data_source::Overlay` | A block hides weaker data |
| `HdRetainedContainerDataSource`, `HdRetainedSmallVectorDataSource`, `HdRetainedTypedSampledDataSource` | `hd::data_source::retained::{RetainedContainer, RetainedVector, RetainedSampled}` | A retained value may also hold samples, read held between them |
| `HdSceneIndexBase`, `HdSceneIndexObserver` | `hd::scene_index::{SceneIndex, Observer}` | Added, removed, dirtied and renamed notices |
| `HdRetainedSceneIndex` | `hd::scene_index::RetainedSceneIndex` | |
| Schemas | `hd::schema` | Xform, mesh, mesh topology, subdivision tags, primvars, visibility, purpose, extent, dependencies, coordinate systems, render settings and products |
| `HdPrimTypeTokens` and the schemas' tokens | `hd::tokens` | |

A scene index and its data sources stay on the thread that owns the index.
The values they hand out are openusd values, which can cross threads.

## License

MIT
