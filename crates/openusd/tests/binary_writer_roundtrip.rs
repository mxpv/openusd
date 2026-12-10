//! Round-trip tests for the USDC binary writer.
//!
//! For each `.usdc` fixture: parse, emit, re-parse, assert both in-memory
//! layers are structurally equal.

use std::collections::BTreeMap;
use std::io::Cursor;
use std::path::Path;

use openusd::sdf::usda;
use openusd::sdf::usdc::{CrateData, CrateFile, CrateWriter};
use openusd::sdf::{self, AbstractData, ChildrenKey, Data, FieldKey, SpecType, Specifier, path};
use openusd::vt::{self, Value};

fn snapshot(data: &dyn AbstractData) -> serde_json::Value {
    let mut out: BTreeMap<String, BTreeMap<String, vt::Value>> = BTreeMap::new();
    for path in data.spec_paths() {
        let mut fields: BTreeMap<String, vt::Value> = BTreeMap::new();
        if let Some(names) = data.list_fields(&path) {
            for name in names {
                let v = data.field(&path, &name).unwrap().into_owned();
                fields.insert(name, v);
            }
        }
        out.insert(path.to_string(), fields);
    }
    serde_json::to_value(&out).expect("serialize")
}

fn assert_roundtrip(usdc_path: &Path) {
    let bytes = std::fs::read(usdc_path).unwrap_or_else(|e| panic!("cannot open {}: {e}", usdc_path.display()));
    let original =
        CrateData::open(bytes, true).unwrap_or_else(|e| panic!("failed to parse {}: {e:#}", usdc_path.display()));

    let mut buf = Vec::new();
    {
        let mut cursor = Cursor::new(&mut buf);
        CrateWriter::write(&original as &dyn AbstractData, &mut cursor)
            .unwrap_or_else(|e| panic!("emit failed for {}: {e:#}", usdc_path.display()));
    }

    let round = CrateData::open(buf.clone(), true)
        .unwrap_or_else(|e| panic!("re-parse failed for {}: {e:#}", usdc_path.display()));

    let orig_json = snapshot(&original as &dyn AbstractData);
    let round_json = snapshot(&round as &dyn AbstractData);

    let diffs = diff_json::compare_values(&orig_json, &round_json);
    assert!(
        diffs.is_empty(),
        "round-trip mismatch for {}:\n{}",
        usdc_path.display(),
        diff_json::DiffFormatter::new().format(&diffs)
    );
}

macro_rules! binary_tests {
    ($($name:ident => $path:expr),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                assert_roundtrip(Path::new($path));
            }
        )*
    };
}

#[test]
fn compressed_int_array_roundtrips() {
    // Arrays of 4+ integers are emitted through `encode_ints` + LZ4 with
    // the compressed bit set. Anything shorter falls through to a raw POD
    // array. Cover both paths on the same layer.
    let mut data = Data::new();
    let root = sdf::Path::abs_root();
    let root_spec = data.create_spec(root.clone(), SpecType::PseudoRoot);
    root_spec.add(ChildrenKey::PrimChildren, Value::TokenVec(vec!["A".into()].into()));

    let prim = path("/A").unwrap();
    let prim_spec = data.create_spec(prim.clone(), SpecType::Prim);
    prim_spec.add(FieldKey::Specifier, Value::Specifier(Specifier::Def));
    prim_spec.add(FieldKey::TypeName, Value::Token("Scope".into()));
    prim_spec.add(
        ChildrenKey::PropertyChildren,
        Value::TokenVec(vec!["short".into(), "long".into()].into()),
    );

    let short_prop = prim.append_property("short").unwrap();
    let short_spec = data.create_spec(short_prop.clone(), SpecType::Attribute);
    short_spec.add(FieldKey::TypeName, Value::Token("int[]".into()));
    short_spec.add(FieldKey::Default, Value::IntVec(vec![1, 2, 3].into()));

    let long: Vec<i32> = (0..1000).collect();
    let long_prop = prim.append_property("long").unwrap();
    let long_spec = data.create_spec(long_prop.clone(), SpecType::Attribute);
    long_spec.add(FieldKey::TypeName, Value::Token("int[]".into()));
    long_spec.add(FieldKey::Default, Value::IntVec(long.clone().into()));

    let mut buf = Vec::new();
    CrateWriter::write(&data as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("write");

    // The 1000-i32 monotonic sequence is 4000 bytes raw. With delta+common
    // coding and LZ4 on top it collapses to a small constant. If this ever
    // regresses past a few hundred bytes, compression is silently broken.
    let raw_long_bytes = (long.len() * std::mem::size_of::<i32>()) as u64;
    assert!(
        (buf.len() as u64) < raw_long_bytes / 4,
        "int array did not compress: total file size {} bytes vs {} raw payload",
        buf.len(),
        raw_long_bytes
    );

    let round = CrateData::open(buf.clone(), true).expect("re-parse");
    let round_short = (&round as &dyn AbstractData)
        .field(&short_prop, "default")
        .unwrap()
        .into_owned();
    let round_long = (&round as &dyn AbstractData)
        .field(&long_prop, "default")
        .unwrap()
        .into_owned();
    assert_eq!(round_short, Value::IntVec(vec![1, 2, 3].into()));
    assert_eq!(round_long, Value::IntVec(long.into()));
}

/// An unregistered value decodes out of a crate file upstream wrote.
///
/// These two come from the vendored compliance suite and are real
/// `PXR-USDC` files, so they pin the wrapper layout - a forward offset, the
/// body, then the nested value's own rep - against something this crate did
/// not produce. Each expectation is the literal the file's own `.usda` twin
/// authors, so a decode that drifts shows up as text that no longer matches.
#[test]
fn cpp_authored_unregistered_values() {
    const ASSETS: &str = concat!(
        env!("CARGO_WORKSPACE_DIR"),
        "vendor/core-spec-supplemental-release_dec2025/composition/tests/assets"
    );

    for (file, spec, field, literal) in [
        ("relocates/entry.usd", "/", "sublayers", "[@sublayer.usd@]"),
        (
            "BasicVariantWithConnections_root/camera.usd",
            "/camera{projection=perspective}Lens.focalLength",
            "avar",
            "true",
        ),
    ] {
        let full = Path::new(ASSETS).join(file);
        let bytes = std::fs::read(&full).unwrap_or_else(|e| panic!("open {}: {e}", full.display()));
        let data = CrateData::open(bytes, true).unwrap_or_else(|e| panic!("parse {}: {e:#}", full.display()));

        let value = (&data as &dyn AbstractData)
            .field(&path(spec).expect("a path"), field)
            .unwrap_or_else(|e| panic!("{file} has no {field}: {e}"))
            .into_owned();
        assert_eq!(value, Value::UnregisteredValue(literal.to_owned()), "{file}");
    }
}

/// The three shapes an unregistered field can hold survive the crate format.
///
/// Each is wrapped in one `SdfUnregisteredValue` on disk, whose body is a
/// nested, self-describing value, so reading one back means telling a string,
/// a dictionary and a list op apart by what that nested value holds.
#[test]
fn unregistered_values_roundtrip() {
    let mut data = Data::new();
    let root = sdf::Path::abs_root();
    let root_spec = data.create_spec(root.clone(), SpecType::PseudoRoot);
    root_spec.add(ChildrenKey::PrimChildren, Value::TokenVec(vec!["M".into()].into()));

    let prim = path("/M").unwrap();
    let prim_spec = data.create_spec(prim.clone(), SpecType::Prim);
    prim_spec.add(FieldKey::Specifier, Value::Specifier(Specifier::Def));

    let list_op =
        sdf::ListOp::<String>::prepended(["1, 2".to_owned()]).with(sdf::ListOpType::Deleted, ["3".to_owned()]);
    let dictionary = vt::Dictionary::from([("myKey".to_owned(), Value::Int(8))]);
    let fields = [
        ("madeUpField", Value::UnregisteredValue("1.50".to_owned())),
        ("madeUpList", Value::UnregisteredValueListOp(list_op)),
        ("madeUpDict", Value::UnregisteredDictionary(dictionary)),
    ];
    for (name, value) in &fields {
        prim_spec.add(*name, value.clone());
    }

    let mut buf = Vec::new();
    CrateWriter::write(&data as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("write");

    let round = CrateData::open(buf.clone(), true).expect("re-parse");
    for (name, value) in &fields {
        let read = (&round as &dyn AbstractData)
            .field(&prim, name)
            .expect("field")
            .into_owned();
        assert_eq!(&read, value, "{name}");
    }
}

#[test]
fn asset_array_roundtrips() {
    // `asset[]` is written with the `AssetPath` type code (string-table
    // indices) and must read back as `AssetPathVec`, not `StringVec`.
    let mut data = Data::new();
    let root = sdf::Path::abs_root();
    let root_spec = data.create_spec(root.clone(), SpecType::PseudoRoot);
    root_spec.add(ChildrenKey::PrimChildren, Value::TokenVec(vec!["M".into()].into()));

    let prim = path("/M").unwrap();
    let prim_spec = data.create_spec(prim.clone(), SpecType::Prim);
    prim_spec.add(FieldKey::Specifier, Value::Specifier(Specifier::Def));
    prim_spec.add(
        ChildrenKey::PropertyChildren,
        Value::TokenVec(vec!["files".into()].into()),
    );

    let files = prim.append_property("files").unwrap();
    let files_spec = data.create_spec(files.clone(), SpecType::Attribute);
    files_spec.add(FieldKey::TypeName, Value::Token("asset[]".into()));
    let paths = vec![sdf::AssetPath::new("./tex_a.png"), sdf::AssetPath::new("./tex_b.png")];
    files_spec.add(FieldKey::Default, Value::AssetPathVec(paths.clone().into()));

    let mut buf = Vec::new();
    CrateWriter::write(&data as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("write");

    let round = CrateData::open(buf.clone(), true).expect("re-parse");
    let value = (&round as &dyn AbstractData)
        .field(&files, "default")
        .unwrap()
        .into_owned();
    assert_eq!(value, Value::AssetPathVec(paths.into()));
}

#[test]
fn empty_layer_roundtrips_through_crate_writer() {
    // `cross_empty` covers USDA -> USDC. An empty `Data` built in memory also
    // writes and reads back, as the reader and writer branch on empty path
    // and field tables.
    let data = Data::new();
    let mut buf = Vec::new();
    CrateWriter::write(&data as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("empty layer write");

    // The tokens are the one at index 0 and the root's empty element, whose
    // index C++ range-checks against them.
    let file = CrateFile::open(buf.clone()).expect("empty layer header");
    assert_eq!(
        file.tokens.iter().map(|token| token.as_str()).collect::<Vec<_>>(),
        [";-)", ""]
    );

    let round = CrateData::open(buf.clone(), true).expect("empty layer re-parse");

    let orig_paths = (&data as &dyn AbstractData).spec_paths();
    let round_paths = (&round as &dyn AbstractData).spec_paths();
    assert_eq!(orig_paths, round_paths);

    let orig_json = snapshot(&data as &dyn AbstractData);
    let round_json = snapshot(&round as &dyn AbstractData);
    let diffs = diff_json::compare_values(&orig_json, &round_json);
    assert!(
        diffs.is_empty(),
        "empty-layer mismatch:\n{}",
        diff_json::DiffFormatter::new().format(&diffs)
    );
}

/// A property named as its prim reads back as a property, and token 0 is
/// the one C++ writes there.
#[test]
fn property_named_first_token() {
    let data = usda::parse("#usda 1.0\ndef \"A\" {\n    float A = 1\n}\n").expect("parse");
    let mut buf = Vec::new();
    CrateWriter::write(&data as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("write");
    assert_eq!(CrateFile::open(buf.clone()).expect("header").tokens[0].as_str(), ";-)");
    let round = CrateData::open(buf, true).expect("re-parse");
    assert_eq!(
        (&round as &dyn AbstractData).spec_type(&path("/A.A").unwrap()),
        Some(SpecType::Attribute)
    );
}

binary_tests! {
    binary_fields => "fixtures/fields.usdc",
    binary_floats => "fixtures/floats.usdc",
    binary_ints => "fixtures/ints.usdc",
    binary_connection => "fixtures/connection.usdc",
    binary_payload => "fixtures/payload.usdc",
    binary_reference => "fixtures/reference.usdc",
    binary_sdf_types => "fixtures/sdf_types.usdc",
    binary_expressions => "fixtures/expressions.usdc",
    binary_timesamples => "fixtures/timesamples.usdc",
}

// Vendor compliance suite.
const VENDOR: &str = concat!(
    env!("CARGO_WORKSPACE_DIR"),
    "vendor/core-spec-supplemental-release_dec2025/file_formats/tests/assets/binary"
);

macro_rules! vendor_tests {
    ($($name:ident),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                let file = format!("{}/{}.usdc", VENDOR, stringify!($name).trim_start_matches("vendor_"));
                assert_roundtrip(Path::new(&file));
            }
        )*
    };
}

vendor_tests! {
    vendor_gen_assetpath,
    vendor_gen_bool,
    vendor_gen_uchar,
    vendor_gen_int,
    vendor_gen_uint,
    vendor_gen_int64,
    vendor_gen_uint64,
    vendor_gen_half,
    vendor_gen_float,
    vendor_gen_double,
    vendor_gen_string,
    vendor_gen_token,
    vendor_gen_listops,
    vendor_gen_matrix2d,
    vendor_gen_matrix3d,
    vendor_gen_matrix4d,
    vendor_gen_permissions,
    vendor_gen_quatd,
    vendor_gen_quatf,
    vendor_gen_quath,
    vendor_gen_pathexpression,
    vendor_gen_relocates,
    vendor_gen_splines,
    vendor_gen_timecodes,
    vendor_gen_timesamples,
    vendor_gen_variants,
    vendor_gen_vec2d,
    vendor_gen_vec2f,
    vendor_gen_vec2h,
    vendor_gen_vec2i,
    vendor_gen_vec3d,
    vendor_gen_vec3f,
    vendor_gen_vec3h,
    vendor_gen_vec3i,
    vendor_gen_vec4d,
    vendor_gen_vec4f,
    vendor_gen_vec4h,
    vendor_gen_vec4i,
    vendor_gen_vectors,
    vendor_gen_dict,
    vendor_fender_stratocaster,
    vendor_toy_biplane_idle,
}

#[test]
fn vendor_ball_maya() {
    // Filename has a dot so it can't be expressed via the `vendor_` macro.
    assert_roundtrip(Path::new(&format!("{VENDOR}/ball.maya.usdc")));
}

#[test]
fn quat_write_read_preserves_wxyz_convention() {
    // Regression: Pixar's GfQuat stores components on disk as [x, y, z, w].
    // The reader must reorder to (w, x, y, z), and the writer must apply the
    // inverse so that written files remain Pixar-compatible and a second read
    // yields the same value.
    //
    // fields.usdc is generated by Pixar's usdcat from fields.usda, which
    // specifies quats in (w, x, y, z) text form. We write it back to USDC
    // and assert the re-read values still match the USDA-defined semantics.
    let bytes = std::fs::read("fixtures/fields.usdc").expect("open fields.usdc");
    let original = CrateData::open(bytes, true).expect("parse fields.usdc");

    let mut buf = Vec::new();
    CrateWriter::write(&original as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("write");
    let round = CrateData::open(buf.clone(), true).expect("re-parse");
    let round: &dyn AbstractData = &round;

    // fields.usda: quatf quatfSingle = (1.4, 2.9, 8.5, 4.6)
    let scalar = round
        .field(&sdf::path("/World.quatfSingle").unwrap(), "default")
        .unwrap()
        .into_owned();
    assert_eq!(
        scalar,
        Value::Quatf(openusd::gf::Quatf {
            w: 1.4,
            x: 2.9,
            y: 8.5,
            z: 4.6
        })
    );

    // fields.usda: quatf[] quatfArr = [(4.2, 3.5, 2.6, 3.6), (2.4, 5.3, 6.3, 5.2), (7.1, 4.3, 2.4, 6.4)]
    let arr = round
        .field(&sdf::path("/World.quatfArr").unwrap(), "default")
        .unwrap()
        .into_owned();
    assert_eq!(
        arr,
        Value::QuatfVec(
            vec![
                openusd::gf::Quatf {
                    w: 4.2,
                    x: 3.5,
                    y: 2.6,
                    z: 3.6
                },
                openusd::gf::Quatf {
                    w: 2.4,
                    x: 5.3,
                    y: 6.3,
                    z: 5.2
                },
                openusd::gf::Quatf {
                    w: 7.1,
                    x: 4.3,
                    y: 2.4,
                    z: 6.4
                },
            ]
            .into()
        )
    );

    // fields.usda: quatd quatdSingle = (2.4, 5.3, 6.3, 5.2)
    let scalar = round
        .field(&sdf::path("/World.quatdSingle").unwrap(), "default")
        .unwrap()
        .into_owned();
    assert_eq!(
        scalar,
        Value::Quatd(openusd::gf::Quatd {
            w: 2.4,
            x: 5.3,
            y: 6.3,
            z: 5.2
        })
    );

    // fields.usda: quatd[] quatdArr = [(4.2, 3.5, 2.6, 3.6), (7.1, 4.3, 2.4, 6.4)]
    let arr = round
        .field(&sdf::path("/World.quatdArr").unwrap(), "default")
        .unwrap()
        .into_owned();
    assert_eq!(
        arr,
        Value::QuatdVec(
            vec![
                openusd::gf::Quatd {
                    w: 4.2,
                    x: 3.5,
                    y: 2.6,
                    z: 3.6
                },
                openusd::gf::Quatd {
                    w: 7.1,
                    x: 4.3,
                    y: 2.4,
                    z: 6.4
                },
            ]
            .into()
        )
    );
}

/// A crate file may store its samples in any order and repeat a time; the
/// reader orders them as every `sdf::TimeSampleMap` is ordered, keeping the
/// last value of a repeated time.
#[test]
fn unsorted_samples_sorted() {
    let mut data = Data::new();
    let attr = path("/A.x").unwrap();
    sdf::AttributeSpec::new(&mut data, attr.clone(), "double", sdf::Variability::Varying, false)
        .expect("attribute spec")
        .set(
            FieldKey::TimeSamples.as_str(),
            Value::TimeSamples(vec![
                (10.0, Value::Double(1.0)),
                (0.0, Value::Double(2.0)),
                (10.0, Value::Double(5.0)),
            ]),
        );

    let mut buf = Vec::new();
    CrateWriter::write(&data as &dyn AbstractData, &mut Cursor::new(&mut buf)).expect("write");
    let round = CrateData::open(buf.clone(), true).expect("re-parse");
    let samples = (&round as &dyn AbstractData)
        .field(&attr, "timeSamples")
        .expect("samples")
        .into_owned();
    assert_eq!(
        samples,
        Value::TimeSamples(vec![(0.0, Value::Double(2.0)), (10.0, Value::Double(5.0))])
    );
}
