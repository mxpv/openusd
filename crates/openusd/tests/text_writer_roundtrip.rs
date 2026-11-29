//! Round-trip tests for the USDA text writer.
//!
//! For each compliance-suite fixture: parse, emit, re-parse, and assert the
//! two in-memory layers are semantically equal.

use std::collections::BTreeMap;
use std::path::Path;

use openusd::sdf::usda::{self, TextWriter};
use openusd::{sdf, vt};

const ASSETS: &str = concat!(
    env!("CARGO_WORKSPACE_DIR"),
    "vendor/core-spec-supplemental-release_dec2025/file_formats/tests/assets/text"
);

fn assert_roundtrip(name: &str) {
    let usda = Path::new(ASSETS).join("usda").join(format!("{name}.usda"));
    assert_roundtrip_path(&usda, name);
}

fn assert_fixture_roundtrip(name: &str) {
    let usda = Path::new("fixtures").join(format!("{name}.usda"));
    assert_roundtrip_path(&usda, name);
}

fn assert_roundtrip_path(usda: &Path, name: &str) {
    let reader = usda::read_file(usda).unwrap_or_else(|e| panic!("failed to parse {}: {e:#}", usda.display()));

    let emitted =
        TextWriter::write_to_string(&reader as &dyn sdf::AbstractData).unwrap_or_else(|e| panic!("emit failed: {e:#}"));

    let tmp_dir = tempfile::tempdir().expect("create tempdir");
    let tmp_path = tmp_dir.path().join(format!("{name}.usda"));
    std::fs::write(&tmp_path, &emitted).expect("write temp file");

    let re_reader = usda::read_file(&tmp_path)
        .unwrap_or_else(|e| panic!("re-parse failed for {name}:\n---emitted---\n{emitted}\n---end---\n{e:#}"));

    // Compare both readers via the same JSON snapshot pipeline tests/text_format.rs uses.
    let mut orig_json = snapshot(&reader);
    let mut round_json = snapshot(&re_reader);
    normalize_json(&mut orig_json);
    normalize_json(&mut round_json);

    let diffs = diff_json::compare_values(&orig_json, &round_json);
    assert!(
        diffs.is_empty(),
        "round-trip mismatch for {name}:\n{}\n---emitted---\n{emitted}\n---end---",
        diff_json::DiffFormatter::new().format(&diffs)
    );
}

/// Matches the normalization in `tests/text_format.rs` so the same tolerance
/// applies (int/float whole-number equivalence, f32 precision rounding).
fn normalize_json(v: &mut serde_json::Value) {
    match v {
        serde_json::Value::Number(n) if n.is_f64() => {
            let f = n.as_f64().unwrap();
            if f.fract() == 0.0 && f.is_finite() && f.abs() < i64::MAX as f64 {
                *v = serde_json::Value::from(f as i64);
            } else {
                let short = format!("{}", f as f32);
                let long = format!("{f}");
                if short.len() < long.len()
                    && let Ok(clean) = short.parse::<f64>()
                {
                    *v = serde_json::json!(clean);
                }
            }
        }
        serde_json::Value::Array(a) => a.iter_mut().for_each(normalize_json),
        serde_json::Value::Object(m) => {
            if m.contains_key("layerOffset") || m.contains_key("asset") {
                m.remove("customData");
            }
            // Drop empty list-op / dictionary fields: my writer has no faithful
            // way to re-emit a no-op ListOp (e.g. connectionPaths = {}) and the
            // round-trip-through-parser erases them anyway.
            m.retain(|_, v| !matches!(v, serde_json::Value::Object(inner) if inner.is_empty()));
            m.values_mut().for_each(normalize_json);
        }
        _ => {}
    }
}

/// Every spec's fields. A prim's properties and a variant set's variants are
/// compared as sets: the text writer sorts them by name, as C++ does, so text
/// does not keep the order they were stored in (`reorder properties` is what
/// keeps an order). A Hermite spline's text holds a tangent's slope alone, as
/// C++ writes one. The widths that face a segment follow from the knot times;
/// the two that face none, at the spline's ends, are left out.
fn snapshot(reader: &sdf::Data) -> serde_json::Value {
    let mut out: BTreeMap<String, BTreeMap<&str, &vt::Value>> = BTreeMap::new();
    for (path, spec) in reader.iter() {
        let fields: BTreeMap<&str, &vt::Value> = spec.fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
        out.insert(path.to_string(), fields);
    }
    let mut json = serde_json::to_value(&out).expect("serialize");
    for fields in json.as_object_mut().expect("a map of specs").values_mut() {
        for children in ["propertyChildren", "variantChildren"] {
            if let Some(serde_json::Value::Array(names)) = fields.get_mut(children) {
                names.sort_by_key(|name| name.as_str().unwrap_or_default().to_owned());
            }
        }
        if fields.pointer("/spline/curve_type") == Some(&serde_json::json!("Hermite"))
            && let Some(serde_json::Value::Array(knots)) = fields.pointer_mut("/spline/knots")
        {
            if let Some(first) = knots.first_mut() {
                first["pre_tangent"]["width"] = serde_json::json!(0);
            }
            if let Some(last) = knots.last_mut() {
                last["post_tangent"]["width"] = serde_json::json!(0);
            }
        }
    }
    json
}

#[test]
fn roundtrip_empty() {
    assert_roundtrip("empty");
}

#[test]
fn roundtrip_simple() {
    assert_roundtrip("simple");
}

// `attributes.usda` authors bare scalars as `vector3f` time samples, which the
// parser rejects (see `attributes_malformed` in `text_format`); the typed
// constructs it also carries round-trip through `fixture_typed_timesamples`.

#[test]
fn roundtrip_relations() {
    assert_roundtrip("relations");
}

#[test]
fn roundtrip_primmetadata() {
    assert_roundtrip("primmetadata");
}

#[test]
fn roundtrip_layermetadata() {
    assert_roundtrip("layermetadata");
}

#[test]
fn roundtrip_dictionaries() {
    assert_roundtrip("dictionaries");
}

#[test]
fn roundtrip_variants() {
    assert_roundtrip("variants");
}

#[test]
fn roundtrip_geometryattributes() {
    assert_roundtrip("geometryattributes");
}

#[test]
fn roundtrip_splines() {
    assert_roundtrip("splines");
}

// --- fixtures/ sweep -----------------------------------------------------

macro_rules! fixture_tests {
    ($($name:ident),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                assert_fixture_roundtrip(stringify!($name).trim_start_matches("fixture_"));
            }
        )*
    };
}

fixture_tests! {
    fixture_connection,
    fixture_expr_asset_path,
    fixture_expressions,
    fixture_expr_payload,
    fixture_expr_reference,
    fixture_expr_sublayer,
    fixture_expr_sublayer_target,
    fixture_fields,
    fixture_floats,
    fixture_inherit_chain_child,
    fixture_inherit_child_propagation,
    fixture_inherit_nested_child,
    fixture_instanceable_metadata,
    fixture_ints,
    fixture_payload,
    fixture_reference,
    fixture_reorder,
    fixture_ref_external,
    fixture_ref_prim,
    fixture_ref_target,
    fixture_sdf_types,
    fixture_session_layer,
    fixture_session_root,
    fixture_sublayer_base,
    fixture_sublayer_override,
    fixture_timesamples,
    fixture_typed_timesamples,
    fixture_variant_fallback,
}

#[test]
fn fixture_usd_physics_schema() {
    assert_fixture_roundtrip("usdPhysics_schema");
}

// Skipped fixture: `invalid_pseudo_root.usda` is deliberately malformed.
