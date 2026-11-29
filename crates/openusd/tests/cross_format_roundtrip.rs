//! Cross-format round-trip: parse `.usda`, emit `.usdc`, parse the `.usdc`,
//! and assert the resulting layer is equal to the original parse.

use std::collections::BTreeMap;
use std::io::Cursor;
use std::path::Path;

use openusd::sdf::AbstractData;
use openusd::sdf::usda;
use openusd::sdf::usdc::{CrateData, CrateWriter};
use openusd::vt;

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
    let mut json = serde_json::to_value(&out).expect("serialize");
    // A crate file holds no tangent widths for a Hermite spline. Those that
    // face a segment follow from the knot times; the two that face none, at
    // the spline's ends, are not kept.
    for fields in json.as_object_mut().expect("a map of specs").values_mut() {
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

fn is_default_layer_offset(v: &serde_json::Value) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    let offset = obj.get("offset").and_then(|n| n.as_f64()).unwrap_or(0.0);
    let scale = obj.get("scale").and_then(|n| n.as_f64()).unwrap_or(1.0);
    offset == 0.0 && scale == 1.0
}

fn normalize(v: &mut serde_json::Value) {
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
        serde_json::Value::Array(a) => a.iter_mut().for_each(normalize),
        serde_json::Value::Object(m) => {
            if m.contains_key("layerOffset") || m.contains_key("asset") {
                m.remove("customData");
            }
            // A default layerOffset (offset=0, scale=1) is a no-op. The USDC
            // binary slot is mandatory for payloads (≥0.8.0) so we always emit
            // one; strip defaults on both sides to compare fairly.
            if let Some(lo) = m.get("layerOffset")
                && is_default_layer_offset(lo)
            {
                m.remove("layerOffset");
            }
            m.retain(|_, v| !matches!(v, serde_json::Value::Object(inner) if inner.is_empty()));
            m.values_mut().for_each(normalize);
        }
        _ => {}
    }
}

fn assert_cross(name: &str, usda_path: &Path) {
    let text = usda::read_file(usda_path).unwrap_or_else(|e| panic!("failed to parse {}: {e:#}", usda_path.display()));

    let mut buf = Vec::new();
    {
        let mut cursor = Cursor::new(&mut buf);
        CrateWriter::write(&text as &dyn AbstractData, &mut cursor)
            .unwrap_or_else(|e| panic!("usdc emit failed for {name}: {e:#}"));
    }

    let crate_data = CrateData::open(buf.clone(), true)
        .unwrap_or_else(|e| panic!("re-parse of emitted usdc failed for {name}: {e:#}"));

    let mut a = snapshot(&text as &dyn AbstractData);
    let mut b = snapshot(&crate_data as &dyn AbstractData);
    normalize(&mut a);
    normalize(&mut b);

    let diffs = diff_json::compare_values(&a, &b);
    assert!(
        diffs.is_empty(),
        "cross-format mismatch for {name}:\n{}",
        diff_json::DiffFormatter::new().format(&diffs)
    );
}

const ASSETS: &str = concat!(
    env!("CARGO_WORKSPACE_DIR"),
    "vendor/core-spec-supplemental-release_dec2025/file_formats/tests/assets/text"
);

macro_rules! cross_tests {
    ($($name:ident),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                let stem = stringify!($name).trim_start_matches("cross_");
                let p = Path::new(ASSETS).join("usda").join(format!("{stem}.usda"));
                assert_cross(stem, &p);
            }
        )*
    };
}

cross_tests! {
    cross_empty,
    cross_simple,
    cross_relations,
    cross_primmetadata,
    cross_layermetadata,
    cross_variants,
    cross_geometryattributes,
    cross_dictionaries,
    cross_splines,
}

// Typed time samples of every shape (scalar, token, array, tuple, timecode)
// survive both formats.
#[test]
fn cross_typed_timesamples() {
    assert_cross("typed_timesamples", Path::new("fixtures/typed_timesamples.usda"));
}

// Splines of every value type, with loops, dual-valued knots, tangent
// algorithms' absence and knot custom data, survive both formats.
#[test]
fn cross_cpp_splines() {
    assert_cross("220_splines", Path::new("fixtures/sdf_parsing/220_splines.usda"));
}

// Skipped fixtures:
//   - `attributes.usda`: authors bare scalars as `vector3f` time samples, which
//     the parser rejects (see `attributes_malformed` in `text_format`).
