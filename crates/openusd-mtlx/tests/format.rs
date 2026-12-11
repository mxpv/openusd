//! The `.mtlx` format through a stage: the documents of `usd-wg-assets`
//! composed by reference, by payload and as a root layer, and their
//! translations pinned against the layers under `tests/expected/`.
//!
//! The goldens regenerate with `UPDATE_EXPECTED=1`. `fixtures/usd_mtlx`
//! holds documents of C++ `testUsdMtlxFileFormat` with the layers C++
//! `usdMtlx` wrote for them, and under `looks/` documents of the crate's own
//! with the layers `usdcat` of OpenUSD 25.08 wrote for them.

use std::env;
use std::fs;
use std::io;
use std::path::{self, MAIN_SEPARATOR, Path, PathBuf};
use std::time::Duration;

use openusd::{ar, sdf, usd, usd_utils, vt};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

fn vendor(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../vendor/usd-wg-assets")
        .join(relative)
}

fn stage(root: &Path) -> Result<usd::Stage> {
    Ok(usd::Stage::builder()
        .format(&openusd_mtlx::MTLX)
        .open(root.to_str().expect("utf-8 path"))?)
}

/// The value of `attr` on the prim at `prim`.
fn value(stage: &usd::Stage, prim: &str, attr: &str) -> Result<Option<vt::Value>> {
    Ok(stage.prim(prim)?.attribute(attr).get::<vt::Value>()?)
}

/// The asset path `attr` holds on the prim at `prim`.
fn asset(stage: &usd::Stage, prim: &str, attr: &str) -> Result<sdf::AssetPath> {
    Ok(value(stage, prim, attr)?
        .and_then(vt::Value::try_as_asset_path)
        .expect("an asset path"))
}

/// The layer the document at `path` reads as, in `usda` text.
fn exported(path: &Path) -> Result<String> {
    let registry = sdf::LayerRegistry::default().with_format(&openusd_mtlx::MTLX);
    let layer = registry
        .find_or_open(path.to_str().expect("utf-8 path"), None)?
        .expect("resolves");
    let text = layer.borrow().export_to_string()?;
    Ok(text)
}

/// The one connection of `attr` on the prim at `prim`.
fn source(stage: &usd::Stage, prim: &str, attr: &str) -> Result<String> {
    let connections = stage.prim(prim)?.attribute(attr).connections()?;
    assert_eq!(connections.len(), 1, "{prim}.{attr}: {connections:?}");
    Ok(connections[0].to_string())
}

/// The teapot binds two materials from two `.mtlx` files it references:
/// each composes into a `Material`, its shader and its node graph.
#[test]
fn referenced_documents() -> Result {
    let stage = stage(&vendor("test_assets/MaterialXTest/basicTextured.usda"))?;
    let brass = "/MaterialX/Materials/Tiled_Brass";
    assert_eq!(
        stage.prim(brass)?.type_name()?.as_ref().map(|t| t.as_str()),
        Some("Material")
    );
    assert_eq!(
        source(&stage, brass, "outputs:mtlx:surface")?,
        format!("{brass}/SR_brass1.outputs:surface")
    );
    assert_eq!(
        value(&stage, &format!("{brass}/SR_brass1"), "info:id")?,
        Some(vt::Value::token("ND_standard_surface_surfaceshader"))
    );
    assert_eq!(value(&stage, brass, "inputs:metalness")?, Some(vt::Value::Float(1.0)));
    assert_eq!(
        source(&stage, &format!("{brass}/SR_brass1"), "inputs:coat_color")?,
        format!("{brass}/NG_brass1.outputs:out_color")
    );
    // The node graph composes under the material, its connections mapped
    // there through the internal reference.
    let graph = format!("{brass}/NG_brass1");
    assert_eq!(
        source(&stage, &graph, "outputs:out_color")?,
        format!("{graph}/image_color.outputs:out")
    );
    let image = stage.prim(format!("{graph}/image_color"))?;
    assert_eq!(
        image.attribute("info:id").get::<vt::Value>()?,
        Some(vt::Value::token("ND_tiledimage_color3"))
    );
    let file = image.attribute("inputs:file");
    assert_eq!(file.color_space()?.as_ref().map(|t| t.as_str()), Some("srgb_texture"));
    // `fileprefix` is folded in, as MaterialX's `flattenFilenames` folds it.
    let asset = asset(&stage, &format!("{graph}/image_color"), "inputs:file")?;
    // The document's own `colorspace` is not written on an input.
    assert_eq!(
        stage
            .prim(format!("{brass}/SR_brass1"))?
            .attribute("inputs:base_color")
            .color_space()?,
        None
    );
    assert_eq!(asset.asset_path(), "./textures/./textures/brass_color.jpg");

    let plastic = "/MaterialX/Materials/USD_Plastic";
    assert!(source(&stage, plastic, "outputs:mtlx:surface")?.ends_with(".outputs:surface"));
    Ok(())
}

/// A material reached by a payload composes as through a reference, and its
/// asset paths anchor at the `.mtlx`, not at the layer naming it.
#[test]
fn payload_anchors_at_document() -> Result {
    let dir = tempfile::tempdir()?;
    let looks = dir.path().join("looks");
    fs::create_dir_all(looks.join("textures"))?;
    fs::write(looks.join("textures/albedo.png"), b"")?;
    fs::write(
        looks.join("lib.mtlx"),
        r#"<materialx version="1.39">
             <image name="albedo" type="color3"><input name="file" type="filename" value="textures/albedo.png" /></image>
             <standard_surface name="surf" type="surfaceshader"><input name="base_color" type="color3" nodename="albedo" /></standard_surface>
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="surf" /></surfacematerial>
           </materialx>"#,
    )?;
    let shot = dir.path().join("shots/shot.usda");
    fs::create_dir_all(shot.parent().expect("a parent"))?;
    fs::write(
        &shot,
        "#usda 1.0\ndef Material \"Look\" (payload = @../looks/lib.mtlx@</MaterialX/Materials/m>)\n{\n}\n",
    )?;
    let stage = stage(&shot)?;
    assert_eq!(
        source(&stage, "/Look", "outputs:mtlx:surface")?,
        "/Look/surf.outputs:surface"
    );
    let asset = asset(&stage, "/Look/NodeGraphs/albedo", "inputs:file")?;
    let resolved = asset.resolved_path().expect("resolves");
    assert_eq!(
        Path::new(resolved).canonicalize()?,
        looks.join("textures/albedo.png").canonicalize()?
    );
    Ok(())
}

/// A `.mtlx` opened as a stage's root layer is a stage of its materials.
#[test]
fn root_layer() -> Result {
    let stage = stage(&vendor("test_assets/MaterialXTest/usd_preview_surface_plastic.mtlx"))?;
    let material = stage.prim("/MaterialX/Materials/USD_Plastic")?;
    assert!(material.is_valid()?);
    assert_eq!(
        material.attribute("config:mtlx:version").get::<vt::Value>()?,
        Some(vt::Value::String("1.39".into()))
    );
    Ok(())
}

/// A node of `nprlib` composes with its nodedef's `info:id` and output.
#[test]
fn nprlib_nodes() -> Result {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("npr.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39">
             <nodegraph name="g">
               <viewdirection name="v" type="vector3" nodedef="ND_viewdirection_vector3" />
               <facingratio name="f" type="float"><input name="viewdirection" type="vector3" nodename="v" /></facingratio>
               <output name="out" type="float" nodename="f" />
             </nodegraph>
             <standard_surface name="s" type="surfaceshader"><input name="base" type="float" nodegraph="g" output="out" /></standard_surface>
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
           </materialx>"#,
    )?;
    let stage = stage(&path)?;
    let graph = "/MaterialX/Materials/m/g";
    let view = stage.prim(format!("{graph}/v"))?;
    assert_eq!(
        view.attribute("info:id").get::<vt::Value>()?,
        Some(vt::Value::token("ND_viewdirection_vector3"))
    );
    assert_eq!(
        view.attribute("outputs:out").type_name()?.as_ref().map(|t| t.as_str()),
        Some("float3")
    );
    assert_eq!(
        value(&stage, &format!("{graph}/f"), "info:id")?,
        Some(vt::Value::token("ND_facingratio_float"))
    );
    assert_eq!(
        source(&stage, &format!("{graph}/f"), "inputs:viewdirection")?,
        format!("{graph}/v.outputs:out")
    );
    Ok(())
}

/// A registry without the format reads no `.mtlx`.
#[test]
fn needs_format() {
    let path = vendor("test_assets/MaterialXTest/usd_preview_surface_plastic.mtlx");
    assert!(usd::Stage::builder().open(path.to_str().expect("utf-8 path")).is_err());
}

/// Documents of `usd-wg-assets` translate exactly as pinned under
/// `tests/expected/`, what they report included.
#[test]
fn vendor_goldens() -> Result {
    let registry = sdf::LayerRegistry::default().with_format(&openusd_mtlx::MTLX);
    let expected = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/expected");
    let update = env::var_os("UPDATE_EXPECTED").is_some();
    let mut documents = Vec::new();
    for dir in [
        "test_assets/MaterialXTest",
        "full_assets/StandardShaderBall/example_materials",
        "full_assets/OpenChessSet/assets/Rook",
    ] {
        for entry in fs::read_dir(vendor(dir))? {
            let path = entry?.path();
            if path.extension().is_some_and(|e| e == "mtlx") {
                documents.push(path);
            }
        }
    }
    documents.sort();
    assert!(documents.len() >= 6, "{documents:?}");
    let mut failures = Vec::new();
    for path in &documents {
        let layer = registry
            .find_or_open(path.to_str().expect("utf-8 path"), None)?
            .expect("resolves");
        let layer = layer.borrow();
        let text = layer.export_to_string()?;
        let golden = expected.join(path.with_extension("usda").file_name().expect("a name"));
        if update {
            fs::create_dir_all(&expected)?;
            fs::write(&golden, &text)?;
        } else if fs::read_to_string(&golden)? != text {
            failures.push(format!("{} differs from {}", path.display(), golden.display()));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    Ok(())
}

/// What the translation cannot represent it reports in the layer's
/// `customLayerData`.
#[test]
fn reports_warnings() -> Result {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("w.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39">
             <subsurface_bsdf name="b" type="BSDF"><input name="radius" type="vector3" value="1, 1, 1" /></subsurface_bsdf>
             <surface name="s" type="surfaceshader"><input name="bsdf" type="BSDF" nodename="b" /></surface>
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
             <propertyset name="p" />
           </materialx>"#,
    )?;
    assert_eq!(
        split_warnings(&path)?.1,
        [
            "<propertyset> elements are not translated",
            "b: no subsurface_bsdf nodedef takes radius (vector3); written as ND_subsurface_bsdf",
        ]
    );
    // Still translated, so a renderer can read it.
    let stage = stage(&path)?;
    assert_eq!(
        value(&stage, "/MaterialX/NodeGraphs/b", "info:id")?,
        Some(vt::Value::token("ND_subsurface_bsdf"))
    );
    Ok(())
}

/// Documents of C++ `testUsdMtlxFileFormat`, and documents of this crate's
/// own whose layers `usdcat` of OpenUSD 25.08 wrote, translate into the
/// layers C++ `usdMtlx` wrote for them, but for the warnings, which C++
/// posts.
#[test]
fn cpp_baselines() -> Result {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/usd_mtlx");
    // What the looks leave out: the elements C++ does not read either, and
    // the collection paths USD cannot hold, which C++ warns of.
    let looks = [
        "<propertyset> elements are not translated",
        "<visibility> elements are not translated",
        "<propertysetassign> elements are not translated",
        "collection:c_lamphouse:includes: /X/Y/a/lamp1/housing*Mesh is not a USD path, and is left out",
        "collection:c_setgeom:includes: /X/Y/b//* is not a USD path, and is left out",
    ];
    // Each document, with its warnings.
    let cases: [(&str, &[&str]); 24] = [
        ("GraphlessNodes", &[]),
        ("LocalCustomNodes", &[]),
        ("upgrade/Rules", &[]),
        ("encoding/Latin1", &[]),
        ("encoding/Utf16", &[]),
        ("encoding/Utf32", &[]),
        ("upgrade/Included", &[]),
        (
            "upgrade/ChannelsInGraph",
            &["swizzle.in: a node graph (other) read inside a node graph is not translated"],
        ),
        ("NestedLocalCustomNodes", &[]),
        ("custom/CustomMaterial", &[]),
        ("custom/Implementation", &[]),
        ("graphs/ShaderInGraph", &["base_color: no node c"]),
        ("graphs/FirstOutput", &[]),
        ("usd_preview_surface_gold", &[]),
        ("Looks", &looks),
        ("include/Include", &looks),
        ("looks/GeomBinding", &[]),
        ("looks/InheritedReread", &[]),
        (
            "looks/LookVariantAssign",
            &["l: the look's own variant assignment la selects no variant, as in usdMtlx"],
        ),
        ("looks/EmptySelection", &[]),
        ("nodedefs/Target", &[]),
        ("nodedefs/ShaderTypeDef", &[]),
        ("nodedefs/StandardType", &[]),
        (
            "namespace/Namespace",
            &[
                "ns:m.surfaceshader: no node s",
                "ns:m2.surfaceshader: no node s",
                "ns:s.g: no node graph g; the document's own nodes are read",
                "g: no output o to read",
                "ns:m2: no material m to inherit from",
            ],
        ),
    ];
    let documents = cases
        .into_iter()
        .map(|(name, noted)| (fixtures.join(name).with_extension("mtlx"), name, noted));
    // A document inside a package includes the documents beside it there.
    let package = fixtures.join("include/Include.usdz");
    let packaged = (
        PathBuf::from(ar::join_package_relative_path(
            &package.to_string_lossy(),
            "Include.mtlx",
        )),
        "include/Include_From_Usdz",
        &looks[..],
    );
    for (document, name, noted) in documents.chain([packaged]) {
        let (text, warnings) = split_warnings(&document)?;
        // A custom node's source asset is the document declaring its
        // nodedef, by its absolute path; the baseline names it from the
        // document's directory, where C++ ran its test.
        let directory = document.parent().expect("a directory");
        let anchor = format!("@{}{MAIN_SEPARATOR}", path::absolute(directory)?.display());
        let text: String = text
            .lines()
            .map(|line| match line.contains("info:mtlx:sourceAsset =") {
                true => format!("{}\n", line.replace(&anchor, "@")),
                false => format!("{line}\n"),
            })
            .collect();
        assert_eq!(warnings, noted, "{name}");
        let expected = fs::read_to_string(fixtures.join(name).with_extension("usda"))?.replace("\r\n", "\n");
        assert_eq!(text, expected, "{name}");
    }
    Ok(())
}

/// The layer the document at `path` translates into, in `usda`, with the
/// `mtlx` dictionary taken out of its `customLayerData`, and the warnings
/// that dictionary held. The layer's `customLayerData` goes with it where
/// the dictionary was all it held.
fn split_warnings(path: &Path) -> Result<(String, Vec<String>)> {
    let registry = sdf::LayerRegistry::default().with_format(&openusd_mtlx::MTLX);
    let layer = registry
        .find_or_open(path.to_str().expect("utf-8 path"), None)?
        .expect("resolves");
    let key = sdf::FieldKey::CustomLayerData.as_str();
    let mut data = layer
        .borrow()
        .pseudo_root()
        .expect("a pseudo-root")
        .field(key)?
        .and_then(vt::Value::try_as_dictionary)
        .unwrap_or_default();
    let warnings = data
        .get_at("mtlx:warnings")
        .and_then(vt::Value::try_as_string_vec_ref)
        .cloned()
        .unwrap_or_default();
    data.remove("mtlx");
    layer.edit(|edit| {
        let root = sdf::Path::abs_root();
        match data.is_empty() {
            true => edit.data_mut().erase_field(&root, key),
            false => edit.data_mut().set_field(&root, key, vt::Value::Dictionary(data)),
        }
        Ok(())
    })?;
    let text = layer.borrow().export_to_string()?;
    Ok((text, warnings.into()))
}

/// A document reads the documents it includes, each found from the one
/// including it, whether or not it declares the `xi` prefix.
#[test]
fn includes_read() -> Result {
    let dir = tempfile::tempdir()?;
    let stage = stage(&included(dir.path())?)?;
    assert_eq!(
        value(&stage, "/MaterialX/Materials/m/s", "info:id")?,
        Some(vt::Value::token("ND_mine"))
    );
    assert_eq!(
        value(&stage, "/MaterialX/Materials/m", "inputs:tint")?,
        Some(vt::Value::Vec3f([1.0, 0.0, 0.0].into()))
    );
    Ok(())
}

/// Writes `look.mtlx` into `dir`, including `lib/shaders.mtlx`, which
/// includes `lib/deep/defs.mtlx`, and returns its path. The shader is red.
fn included(dir: &Path) -> Result<PathBuf> {
    fs::create_dir_all(dir.join("lib/deep"))?;
    fs::write(
        dir.join("lib/deep/defs.mtlx"),
        r#"<materialx version="1.39">
             <nodedef name="ND_mine" node="mine"><input name="tint" type="color3" /><output name="out" type="surfaceshader" /></nodedef>
           </materialx>"#,
    )?;
    shaders(dir, "1, 0, 0")?;
    let path = dir.join("look.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39">
             <xi:include href="lib/shaders.mtlx" />
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
           </materialx>"#,
    )?;
    Ok(path)
}

/// Writes `lib/shaders.mtlx` into `dir`, its shader of the color `tint`.
fn shaders(dir: &Path, tint: &str) -> Result {
    fs::write(
        dir.join("lib/shaders.mtlx"),
        format!(
            r#"<materialx version="1.39" xmlns:xi="http://www.w3.org/2001/XInclude">
             <xi:include href="deep/defs.mtlx" />
             <mine name="s" type="surfaceshader"><input name="tint" type="color3" value="{tint}" /></mine>
           </materialx>"#
        ),
    )?;
    Ok(())
}

/// The documents a document includes are its layer's external
/// dependencies: a reload of the stage reads the layer again when one of
/// them changed.
#[test]
fn included_reload() -> Result {
    let dir = tempfile::tempdir()?;
    let stage = stage(&included(dir.path())?)?;
    let dependencies = stage
        .root_layer()
        .borrow()
        .external_dependencies()
        .map(|dependency| Path::new(dependency.as_str()).canonicalize())
        .collect::<io::Result<Vec<_>>>()?;
    let lib = dir.path().join("lib").canonicalize()?;
    assert_eq!(
        dependencies,
        [lib.join("shaders.mtlx"), lib.join("deep").join("defs.mtlx")]
    );
    let path = dir.path().join("lib/shaders.mtlx");
    let read = fs::metadata(&path)?.modified()?;
    shaders(dir.path(), "0, 1, 0")?;
    fs::File::options()
        .write(true)
        .open(&path)?
        .set_modified(read + Duration::from_secs(60))?;
    stage.reload()?;
    assert_eq!(
        value(&stage, "/MaterialX/Materials/m", "inputs:tint")?,
        Some(vt::Value::Vec3f([0.0, 1.0, 0.0].into()))
    );
    Ok(())
}

/// The documents a document includes are among the dependencies of a layer
/// referencing it, and are packaged beside it, where it finds them.
#[test]
fn included_packaged() -> Result {
    let dir = tempfile::tempdir()?;
    included(dir.path())?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Look\" (references = @./look.mtlx@</MaterialX>) {}\n",
    )?;
    let scene = stage(&root)?;
    let root = root.to_str().expect("utf-8 path");
    let assets = usd_utils::all_dependencies(&scene, root)?
        .assets
        .iter()
        .map(|asset| Path::new(asset).canonicalize())
        .collect::<io::Result<Vec<_>>>()?;
    let lib = dir.path().join("lib").canonicalize()?;
    assert_eq!(assets, [lib.join("deep").join("defs.mtlx"), lib.join("shaders.mtlx")]);
    let output = dir.path().join("look.usdz");
    assert!(usd_utils::create_usdz_package(&scene, root, &output, None)?.is_empty());
    let mut names = sdf::usdz::Archive::open(&output)?.entry_names()?;
    names.sort();
    assert_eq!(
        names,
        ["lib/deep/defs.mtlx", "lib/shaders.mtlx", "look.mtlx", "root.usda"]
    );
    let packaged = stage(&output)?;
    assert_eq!(
        value(&packaged, "/Look/Materials/m", "inputs:tint")?,
        Some(vt::Value::Vec3f([1.0, 0.0, 0.0].into()))
    );
    Ok(())
}

/// A document a layer inside a package references from outside it is
/// carried into the package, with the documents it includes beside it.
#[test]
fn included_nested_packaged() -> Result {
    let dir = tempfile::tempdir()?;
    let look = included(dir.path())?.canonicalize()?;
    let model = dir.path().join("model.usdz");
    let mut writer = sdf::usdz::ArchiveWriter::new(fs::File::create(&model)?);
    let text = format!(
        "#usda 1.0\n(defaultPrim = \"Model\")\ndef \"Model\" (references = @{}@</MaterialX>) {{}}\n",
        look.to_str().expect("utf-8 path")
    );
    writer.add_layer("model.usda", text.as_bytes())?;
    writer.finish()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"Model\" (references = @./model.usdz@) {}\n")?;
    let scene = stage(&root)?;
    assert_eq!(
        value(&scene, "/Model/Materials/m", "inputs:tint")?,
        Some(vt::Value::Vec3f([1.0, 0.0, 0.0].into()))
    );
    let output = dir.path().join("scene.usdz");
    let skipped = usd_utils::create_usdz_package(&scene, root.to_str().expect("utf-8 path"), &output, None)?;
    assert!(skipped.is_empty(), "{skipped:?}");
    let nested = sdf::usdz::Archive::open(&output)?.entry("model.usdz")?;
    let mut names = sdf::usdz::Archive::from_bytes(nested)?.entry_names()?;
    names.sort();
    assert_eq!(names.len(), 4, "{names:?}");
    assert!(
        names.iter().any(|name| name.ends_with("lib/deep/defs.mtlx")),
        "{names:?}"
    );
    let packaged = stage(&output)?;
    assert_eq!(
        value(&packaged, "/Model/Materials/m", "inputs:tint")?,
        Some(vt::Value::Vec3f([1.0, 0.0, 0.0].into()))
    );
    Ok(())
}

/// A document a document includes from outside its directory is left out
/// of a package, and reported.
#[test]
fn included_outside_skipped() -> Result {
    let dir = tempfile::tempdir()?;
    fs::create_dir_all(dir.path().join("looks"))?;
    let outside = dir.path().join("defs.mtlx");
    fs::write(&outside, "<materialx version=\"1.39\" />")?;
    fs::write(
        dir.path().join("looks/look.mtlx"),
        r#"<materialx version="1.39"><xi:include href="../defs.mtlx" /></materialx>"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Look\" (references = @./looks/look.mtlx@</MaterialX>) {}\n",
    )?;
    let stage = stage(&root)?;
    let skipped = usd_utils::create_usdz_package(
        &stage,
        root.to_str().expect("utf-8 path"),
        dir.path().join("look.usdz"),
        None,
    )?;
    let skipped = skipped
        .iter()
        .map(|path| Path::new(path).canonicalize())
        .collect::<io::Result<Vec<_>>>()?;
    assert_eq!(skipped, [outside.canonicalize()?]);
    Ok(())
}

/// A document two contexts reach as one file is read once, under the
/// context that opened it: an include the two contexts find in different
/// libraries is the opening context's for both.
#[test]
fn shared_include_context() -> Result {
    let dir = tempfile::tempdir()?;
    for (library, tint) in [("one", "1, 0, 0"), ("two", "0, 1, 0")] {
        fs::create_dir_all(dir.path().join(library))?;
        fs::write(
            dir.path().join(library).join("shaders.mtlx"),
            format!(
                r#"<materialx version="1.39">
                     <nodedef name="ND_mine" node="mine"><input name="tint" type="color3" /><output name="out" type="surfaceshader" /></nodedef>
                     <mine name="s" type="surfaceshader"><input name="tint" type="color3" value="{tint}" /></mine>
                   </materialx>"#
            ),
        )?;
    }
    let path = dir.path().join("look.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39">
             <xi:include href="shaders.mtlx" />
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
           </materialx>"#,
    )?;
    let searching =
        |library: &str| ar::ResolverContext::new().with(ar::DefaultResolverContext::new([dir.path().join(library)]));
    let (one, two) = (searching("one"), searching("two"));
    let registry = sdf::LayerRegistry::default().with_format(&openusd_mtlx::MTLX);
    let path = path.to_str().expect("utf-8 path");

    let first = registry.find_or_open(path, &one)?.expect("resolves");
    let second = registry.find_or_open(path, &two)?.expect("resolves");
    assert_eq!(first, second, "one file, one layer");
    let text = second.borrow().export_to_string()?;
    assert!(text.contains("(1, 0, 0)"), "{text}");
    assert!(!text.contains("(0, 1, 0)"), "{text}");
    Ok(())
}

/// A library a context's search directory holds, included by a document
/// whose `file` URI names it, anchors the files it names beside itself: the
/// include is not beside the document though its identifier is a URI.
#[test]
fn searched_include_anchors() -> Result {
    /// A primary resolver that resolves nothing, leaving `file` URIs to the
    /// default resolver.
    struct Primary;

    impl ar::Resolver for Primary {
        fn create_identifier(&self, asset_path: &str, _: Option<&ar::ResolvedPath>, _: &ar::ResolverContext) -> String {
            asset_path.to_owned()
        }

        fn resolve(&self, _: &str, _: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
            None
        }

        fn resolve_for_new_asset(&self, _: &str) -> Option<ar::ResolvedPath> {
            None
        }

        fn open_asset(&self, _: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
            Err(io::ErrorKind::NotFound.into())
        }

        fn open_asset_for_write(&self, _: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }

    let dir = tempfile::tempdir()?;
    for sub in ["show", "library"] {
        fs::create_dir_all(dir.path().join(sub))?;
    }
    fs::write(dir.path().join("library/a.png"), b"")?;
    fs::write(
        dir.path().join("library/shaders.mtlx"),
        r#"<materialx version="1.39">
             <image name="albedo" type="color3"><input name="file" type="filename" value="./a.png" /></image>
           </materialx>"#,
    )?;
    let look = dir.path().join("show/look.mtlx");
    fs::write(
        &look,
        r#"<materialx version="1.39">
             <xi:include href="shaders.mtlx" />
             <standard_surface name="s" type="surfaceshader"><input name="base_color" type="color3" nodename="albedo" /></standard_surface>
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
           </materialx>"#,
    )?;
    let uri = |path: &Path| {
        let path = path.to_str().expect("utf-8 path").replace('\\', "/");
        format!("file:///{}", path.trim_start_matches('/'))
    };
    let schemes: Vec<Box<dyn ar::Resolver>> = vec![Box::new(ar::DefaultResolver::new())];
    let registry = sdf::LayerRegistry::with_uri_resolvers(Box::new(Primary), schemes)?.with_format(&openusd_mtlx::MTLX);
    let context = ar::ResolverContext::new().with(ar::DefaultResolverContext::new([dir.path().join("library")]));

    let layer = registry.find_or_open(uri(&look), &context)?.expect("resolves");
    let text = layer.borrow().export_to_string()?;
    assert!(text.contains("library/a.png"), "{text}");
    Ok(())
}

/// A document that includes itself, or a document that is not there, does
/// not read.
#[test]
fn bad_includes_fail() -> Result {
    let dir = tempfile::tempdir()?;
    let registry = sdf::LayerRegistry::default().with_format(&openusd_mtlx::MTLX);
    for (name, href, reason) in [
        ("cycle.mtlx", "cycle.mtlx", "forms a cycle"),
        ("lost.mtlx", "none.mtlx", "does not resolve"),
    ] {
        let path = dir.path().join(name);
        fs::write(
            &path,
            format!(r#"<materialx version="1.39"><xi:include href="{href}" /></materialx>"#),
        )?;
        let error = registry
            .find_or_open(path.to_str().expect("utf-8 path"), None)
            .expect_err("does not read")
            .to_string();
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}

/// What a material carries beside its surface: the base it inherits from,
/// a light shader's terminal, a token as a primvar, and the documentation
/// and interface metadata of its inputs.
#[test]
fn material_extras() -> Result {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("m.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39" colorspace="acescg" cms="ocio">
             <nodegraph name="g" doc="A graph">
               <input name="gain" type="float" value="2" uiname="Gain" uifolder="Look/Main" helptext="How bright" />
               <input name="tint" type="color3" value="1, 1, 1" colorspace="lin_rec709" />
               <input name="plain" type="color3" value="1, 1, 1" />
               <multiply name="ns:mul" type="float"><input name="in1" type="float" interfacename="gain" /></multiply>
               <output name="out" type="float" nodename="ns:mul" />
             </nodegraph>
             <point_light name="lamp" type="lightshader" doc="A lamp">
               <input name="intensity" type="float" nodegraph="g" output="out" />
               <token name="mumble" type="string" value="shout" />
             </point_light>
             <surfacematerial name="base" type="material" />
             <surfacematerial name="m" type="material" inherit="base" doc="A material">
               <input name="lightshader" type="lightshader" nodename="lamp" />
             </surfacematerial>
           </materialx>"#,
    )?;
    let text = exported(&path)?;
    for expected in [
        "colorManagementSystem = \"ocio\"",
        "doc = \"A material\"",
        "prepend specializes = </MaterialX/Materials/base>",
        "token outputs:light.connect = </MaterialX/Materials/m/lamp.outputs:light>",
        "string primvars:mumble = \"shout\"",
        "float inputs:intensity.connect = </MaterialX/Materials/m/g.outputs:out>",
        "uniform token info:id = \"ND_point_light\"",
        "doc = \"A graph\"",
        "displayGroup = \"Look:Main\"",
        "displayName = \"Gain\"",
        "doc = \"How bright\"",
        "def Shader \"ns__mul\"",
        "float outputs:out.connect = </MaterialX/NodeGraphs/g/ns__mul.outputs:out>",
    ] {
        assert!(text.contains(expected), "no {expected} in:\n{text}");
    }
    // A colour space is written where it is not the document's.
    let stage = stage(&path)?;
    let graph = stage.prim("/MaterialX/NodeGraphs/g")?;
    assert_eq!(
        graph
            .attribute("inputs:tint")
            .color_space()?
            .as_ref()
            .map(|t| t.as_str()),
        Some("lin_rec709")
    );
    assert_eq!(graph.attribute("inputs:plain").color_space()?, None);
    Ok(())
}

/// A file an included document names beside itself resolves there, not
/// beside the document that includes it, by a path that stays relative to
/// the document opened; a document two others include is read once.
#[test]
fn included_files_anchor() -> Result {
    let dir = tempfile::tempdir()?;
    for sub in ["lib/tex", "tex"] {
        fs::create_dir_all(dir.path().join(sub))?;
        fs::write(dir.path().join(sub).join("a.png"), b"")?;
    }
    fs::write(
        dir.path().join("lib/shared.mtlx"),
        r#"<materialx version="1.39" fileprefix="tex/">
             <image name="albedo" type="color3"><input name="file" type="filename" value="a.png" /></image>
             <image name="tiles" type="color3"><input name="file" type="filename" value="t.<UDIM>.png" /></image>
           </materialx>"#,
    )?;
    for name in ["one", "two"] {
        fs::write(
            dir.path().join("lib").join(name).with_extension("mtlx"),
            r#"<materialx version="1.39"><xi:include href="shared.mtlx" /></materialx>"#,
        )?;
    }
    let path = dir.path().join("look.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39">
             <xi:include href="lib/one.mtlx" />
             <xi:include href="lib/two.mtlx" />
             <standard_surface name="s" type="surfaceshader">
               <input name="base_color" type="color3" nodename="albedo" />
               <input name="coat_color" type="color3" nodename="tiles" />
             </standard_surface>
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
           </materialx>"#,
    )?;
    let composed = stage(&path)?;
    let asset = asset(&composed, "/MaterialX/Materials/m/NodeGraphs/albedo", "inputs:file")?;
    assert_eq!(
        Path::new(asset.resolved_path().expect("resolves")).canonicalize()?,
        dir.path().join("lib/tex/a.png").canonicalize()?
    );
    // A pattern naming no file anchors beside the library too.
    let tiles = self::asset(&composed, "/MaterialX/Materials/m/NodeGraphs/tiles", "inputs:file")?;
    assert_eq!(tiles.asset_path(), "lib/tex/t.<UDIM>.png");

    // A library included by an absolute path anchors its names at itself.
    let absolute = dir.path().join("absolute.mtlx");
    fs::write(
        &absolute,
        format!(
            r#"<materialx version="1.39">
                 <xi:include href="{}" />
                 <standard_surface name="s" type="surfaceshader"><input name="coat_color" type="color3" nodename="tiles" /></standard_surface>
                 <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
               </materialx>"#,
            dir.path().join("lib/shared.mtlx").display()
        ),
    )?;
    let composed = stage(&absolute)?;
    let tiles = self::asset(&composed, "/MaterialX/Materials/m/NodeGraphs/tiles", "inputs:file")?;
    let pattern = Path::new(tiles.asset_path());
    assert!(pattern.is_absolute(), "{pattern:?}");
    assert!(pattern.ends_with("lib/tex/t.<UDIM>.png"), "{pattern:?}");
    Ok(())
}

/// A node of the document's own nodes reading a node graph's output
/// connects to it, the graph composing under each material with the
/// document's node graph (issue 238).
#[test]
fn top_level_reads_graph() -> Result {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("graph.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39">
             <nodegraph name="g">
               <constant name="c" type="color3"><input name="value" type="color3" value="1, 0, 0" /></constant>
               <output name="out" type="color3" nodename="c" />
             </nodegraph>
             <oren_nayar_diffuse_bsdf name="d" type="BSDF"><input name="color" type="color3" nodegraph="g" output="out" /></oren_nayar_diffuse_bsdf>
             <surface name="s" type="surfaceshader"><input name="bsdf" type="BSDF" nodename="d" /></surface>
             <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
           </materialx>"#,
    )?;
    let stage = stage(&path)?;
    assert_eq!(
        source(&stage, "/MaterialX/Materials/m/NodeGraphs/d", "inputs:color")?,
        "/MaterialX/Materials/m/NodeGraphs/g.outputs:out"
    );
    assert!(stage.prim("/MaterialX/Materials/m/NodeGraphs/g/c")?.is_valid()?);
    Ok(())
}

/// The defaults of a nodedef an included document declares anchor beside
/// it, as the custom node's interface.
#[test]
fn included_defaults_anchor() -> Result {
    let dir = tempfile::tempdir()?;
    fs::create_dir_all(dir.path().join("lib"))?;
    fs::write(
        dir.path().join("lib/textured.mtlx"),
        r#"<materialx version="1.39">
             <nodedef name="ND_textured" node="textured">
               <input name="file" type="filename" value="tex.png" />
               <output name="out" type="color3" />
             </nodedef>
             <nodegraph name="NG_textured" nodedef="ND_textured">
               <image name="img" type="color3"><input name="file" type="filename" interfacename="file" /></image>
               <output name="out" type="color3" nodename="img" />
             </nodegraph>
           </materialx>"#,
    )?;
    let path = dir.path().join("look.mtlx");
    fs::write(
        &path,
        r#"<materialx version="1.39"><xi:include href="lib/textured.mtlx" /></materialx>"#,
    )?;
    let file = asset(&stage(&path)?, "/MaterialX/NodeGraphs/ND_textured", "inputs:file")?;
    assert_eq!(file.asset_path(), "lib/tex.png");
    Ok(())
}
