# Hydra parity

The baselines of `tests/hydra_parity.rs`: what C++ UsdImaging and Hydra
give for a corpus of scenes, before and after a script of edits. The test
builds the same chain over the same stages, applies the same edits, and
compares what it gives with these baselines.

## The reference

OpenUSD 26.08, conda-forge's build `openusd-26.08-py313h6963fe8_0`, which
has no `usdMtlx` (the test opens its stages without the `.mtlx` format
too). `hydradump.cpp` builds `UsdImagingCreateSceneIndices` (draw mode off)
and, as a render index with hdPrman's or arnold-usd's filters does, an
`HdMergingSceneIndex` with `HdsiLightLinkingSceneIndex` and
`HdDependencyForwardingSceneIndex` over it. The filters are built before
the scene is added to the merge, so that they see every prim added.

## The corpus

`corpus.txt` names each scene and its file:

- `scenes/`: the usda literals of this crate's tests, each a scene, but for
  `point_instancing`'s large instancer;
- `usd-wg-assets/`, under the workspace's `vendor/`: every layer of the
  submodule's `test_assets/` and `docs/` (its `full_assets/` would make
  the test several times slower), but the skeleton assets (`BrainStem`, `CarbonFrameBike`,
  `CesiumMan`, `ElephantWithMonochord`, `RiggedFigure`, `RiggedSimple`;
  UsdSkelImaging is not ported) and `framesPerSecond_0` and
  `framesPerSecond_-1`, which USD's Python cannot write an edit script
  for.

Each scene has an edit script in `edits/`, from its own data
(`edits.py`): a transform, visibility, purpose, a `displayColor` primvar, a
material parameter, a binding retargeted, a light's intensity, a light link
and then `includeRoot`, point instancer positions, a prim defined, an
instance made non-instanceable, a prim removed, and a time change. An
attribute the scene does not author is set twice, so that the second set is
a plain value change. A line is one of:

```text
set <attribute> <type> <usda value>
define <prim> <type>
remove <prim>
instanceable <prim> <true|false>
targets <relationship> <path>...
time <time>
```

## The baselines

`baselines/<scene>.none.txt` and `<scene>.read.txt` hold the dumps of the
index in two modes: in `read`, every data source is read before the edits;
in `none`, only the prims and their types are, which changes what the
flattening and the dependency forwarding dirty. Each is normalized as the
test normalizes its own (`normalize` in the test says how):

| Line | Meaning |
|---|---|
| `section static`, `section final` | The index before the edits, and after them (`read` only, with only the prims that changed, then `gone <prim>` for each removed) |
| `proto P I` | USD prototype `P`, whose smallest instance is `I` |
| `prim P T` | Prim `P` of Hydra type `T`, then its data |
| `  L = V` | The value at locator `L`, as C++ `TfStringify` writes it (`=none`, `=block` otherwise), its floating-point numbers to 10 significant digits (math libraries round differently on each platform); for `usd-wg-assets`, one hash of all of them |
| `edit N LINE` | Line `N` of the edit script, applied, then the notices it gave, as a set |
| `editerror E` | The edit failed |

## Regenerating

```sh
crates/openusd-imaging/fixtures/hydra/build.sh "$BIN"
crates/openusd-imaging/fixtures/hydra/generate.sh "$BIN" "$WORK"
```

`build.sh` builds the dumper in a [pixi](https://pixi.sh) environment with
the reference build; `generate.sh` writes the edit scripts, runs the dumper
over the corpus into `$WORK`, and writes the baselines from its dumps
through the test (`HYDRA_PARITY_BLESS`).

`HYDRA_PARITY_WRITE=<dir>` makes the test write its own normalized dumps,
and `HYDRA_PARITY_ONLY=<text>` limits it to the scenes whose name holds
the text.
