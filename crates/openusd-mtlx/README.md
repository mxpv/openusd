# openusd-mtlx

[![Crates.io Version](https://img.shields.io/crates/v/openusd-mtlx)](https://crates.io/crates/openusd-mtlx)
[![docs.rs](https://img.shields.io/docsrs/openusd-mtlx)](https://docs.rs/crate/openusd-mtlx/latest)
[![CI](https://github.com/mxpv/openusd/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/mxpv/openusd/actions/workflows/ci.yml)

A read-only `.mtlx` file format for [openusd](https://github.com/mxpv/openusd/tree/main/crates/openusd): a MaterialX
document opens as a USD layer laid out the way C++ OpenUSD's `usdMtlx`
plugin lays it out, so a reference, payload or sublayer naming a `.mtlx`
composes into ordinary `UsdShade` prims.

```rust,no_run
use openusd::usd;

let stage = usd::Stage::builder()
    .format(&openusd_mtlx::MTLX)
    .open("shot.usda")?;
# Ok::<(), openusd::Error>(())
```

Shading the result is a renderer's work, as it is in C++: this crate
translates the document and evaluates nothing.

## What it reads

- Material nodes, each a `Material` at `/MaterialX/Materials/<name>` with
  the `MaterialXConfigAPI` schema and one interface input per input of its
  shaders' nodedefs. A material that inherits from another specializes it.
- Surface, volume, displacement and light shader nodes, each a `Shader`
  under its material whose `info:id` names its MaterialX nodedef, connected
  to the material's `outputs:mtlx:surface`, `outputs:mtlx:volume`,
  `outputs:mtlx:displacement` or `outputs:light`.
- `<nodegraph>`s and the nodes at the document's own level, as `NodeGraph`s
  under `/MaterialX/NodeGraphs` that a material brings under itself by an
  internal reference.
- A shader node a material reads through a node graph's output, translated
  as a shader of the material like one at the document's own level; as in
  `usdMtlx`, its inputs read the document's own nodes.
- Custom nodes: a `<nodegraph>` implementing one of the document's
  nodedefs, by its own `nodedef` or an `<implementation>` naming it, is
  the `NodeGraph` named for the nodedef, with the nodedef's inputs as its
  interface. A node instantiating a nodedef whose first implementation is
  a node graph carries the document declaring it as its `sourceAsset`.
- Nodedefs from MaterialX 1.39's libraries (`stdlib`, `pbrlib`, `nprlib`,
  `cmlib`, `lights` and `bxdf`), embedded under `libraries/` (Apache-2.0,
  see `libraries/LICENSE`), and from those the document declares, for the
  node's `target`.
- `<typedef>`s of the `shader` semantic: an output of such a type is a
  shader output, named for its `context` where that is `surface`,
  `displacement`, `volume` or `light`, and otherwise for the type.
- `xi:include`, each included document found from the one including it,
  inside a package too. The `namespace` of an included document, or of one
  of its nodes, nodedefs, node graphs, looks or implementations,
  qualifies the names of its elements (`ns:name`, a prim `ns__name`) and
  the categories of its nodedefs. As in `usdMtlx`, a `nodename`,
  `nodegraph` or `inherit` inside it naming another of its elements by
  plain name no longer finds it; a node's `nodedef` does.
- The included documents as the layer's external dependencies
  (`sdf::Layer::external_dependencies`): a reload reads the layer again
  when one of them changed, and `usd_utils::all_dependencies` and
  `create_usdz_package` report and package them.
- Values of every MaterialX type USD has a value type for; a type it has
  none for (`BSDF`) is a `token` with the type as its `renderType`.
- A 1.38 document, upgraded to 1.39 as MaterialX upgrades it on read:
  `swizzle` nodes and `channels` as the nodes 1.39 has for them, and
  `atan2`, `normalmap`, `subsurface_bsdf`, `switch` and a thin-film
  `layer` with their 1.39 inputs.
- Documents in UTF-8, UTF-16, UTF-32 or Latin-1, the encoding found as
  MaterialX's XML reader finds it: by a byte order mark, by the zeros
  around the opening `<`, or by the XML declaration's `encoding`.
- `fileprefix`, folded into each `filename` value.
- `colorspace`, as `colorSpace` metadata on an input where it is not the
  document's, and the document's `colorspace`, `cms` and `cmsconfig` as
  layer metadata.
- `<token>`s of a shader node, as string primvars of its material.
- `<look>`s, each a prim under `/MaterialX/Looks` binding its material
  assigns, and a variant of the `LookVariant` set of `/ModelRoot`. A
  `<variantset>` a material assign selects from is a variant set of the
  material; a `<collection>`, and the `geom` of a material assign, is a
  `CollectionAPI` instance of `/MaterialX/Collections`.
- `valuecurve` over `valuerange`, as time samples.
- `doc`, `helptext`, `enum`, `uifolder` and `uiname`, as documentation,
  allowed tokens, display group and display name.

Whatever the translation leaves out is listed in the layer's
`customLayerData`, as the strings of `mtlx:warnings`.

## What it does not read yet

- A document older than MaterialX 1.38 is not upgraded before it is read:
  it keeps its declared version, and a 1.37 `<material>` with its
  `<shaderref>`s is not translated.

## Differences from `usdMtlx`

- A node no nodedef matches by its inputs is given the nodedef of its
  category and type, with a warning. `usdMtlx` writes it with no `info:id`.
- A layer reports the documents it includes as its external
  dependencies. `usdMtlx` reports none, so a reload of its layer misses a
  change to an included document.
- Bytes a document read as UTF-8 does not hold in UTF-8 are read as
  U+FFFD, with a warning. `usdMtlx` keeps them as they are.
- An input of a node at the document's own level that reads a
  `<nodegraph>`'s output connects to it. `usdMtlx` leaves the input
  unconnected.
- A custom node's `sourceAsset` is the path the resolver resolves the
  document declaring its nodedef to, which on Windows has the verbatim
  prefix (`\\?\C:\…`) that `usdMtlx`'s path (`C:\…`) has not.
- A qualified name (`ns:x`) is the USD name `ns__x` wherever it names a
  prim or property. `usdMtlx` takes it as written in places: it fails to
  read a document with a look of a namespaced included document, and
  leaves unconnected a shader input reading a qualified node graph output
  or node of the document's own nodes.
- Of two inputs or outputs whose names make one USD name (`ns:x` and
  `ns__x`), on one element or on a material through its shader nodes and
  variants, the first is translated and the second is reported. `usdMtlx`
  writes both to one property.
