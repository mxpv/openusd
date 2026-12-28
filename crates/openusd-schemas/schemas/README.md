# Vendored OpenUSD schema definitions

Except for `usdHydra`, each `<library>/schema.usda` is copied from
[OpenUSD](https://github.com/PixarAnimationStudios/OpenUSD) v26.08 (commit
`ee47c679abde5b467a7b6a41f3b2285564a4222e`), where it lives at
`pxr/usd/<library>/schema.usda`. These are the definitions upstream's own
`usdGenSchema` reads, and this crate's `build.rs` generates its views from
them through `openusd-build`.

`usdHydra/schema.usda` comes from OpenUSD commit
`bf59aa4325f41a537aa360f78f88333d0ed32871`, which adds `HydraPrimAPI`.

Beside the families that register metadata fields, `<library>/plugInfo.json`
is copied from the same commit, where it lives at
`pxr/usd/<library>/plugInfo.json`. `build.rs` reads the `SdfMetadata` block of
each, which is where upstream declares those fields.

`usdShaders/shaderDefs.usda` is copied from the same commit, where it lives at
`pxr/usd/plugin/usdShaders/shaders/shaderDefs.usda`. It defines the shader
nodes `UsdPreviewSurface`, `UsdUVTexture` and their companions, which `build.rs`
generates the `shade::nodes` views of.

`usd/schema.usda` is here because every other file sublayers it: it declares
`Typed`, `APISchemaBase` and the core API schemas the domain families inherit
from. This crate generates nothing from it: the core crate carries the `usd`
family itself, its views included, in a file generated once and committed.

Every file is verbatim but that one, which adds a `SchemaBase` class upstream
registers through `plugInfo.json` instead. The addition is marked in the file
itself; `vendor/OpenUSD/README.md` in the repository says why it is needed and
what to re-apply after vendoring a newer OpenUSD.

## License

This subtree is licensed under the Tomorrow Open Source Technology License
1.0, not this crate's MIT license. `LICENSE` and `NOTICE.txt` are upstream's
own, copied beside the definitions as §4 of that license requires.
