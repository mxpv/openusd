//! Value resolution anchors and resolves `asset` / `asset[]` paths against
//! the layer of the strongest opinion, populating `AssetPath::resolved_path`.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::io;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::SystemTime;

use openusd::pcp;
use openusd::sdf;
use openusd::sdf::usdz::ArchiveWriter;
use openusd::usd::{self, Stage};
use openusd::{ar, gf, usd_utils, vt};

/// Writes `source` as `scene.usda` under `dir` and opens it against the
/// process-wide schemas.
fn open_scene(dir: &tempfile::TempDir, source: &str) -> Stage {
    open_scene_with(dir, source, usd::SchemaRegistry::global().clone())
}

/// Writes `source` as `scene.usda` under `dir` and opens it against `registry`.
fn open_scene_with(dir: &tempfile::TempDir, source: &str, registry: Arc<usd::SchemaRegistry>) -> Stage {
    let usda = dir.path().join("scene.usda");
    fs::write(&usda, source).expect("write layer");
    Stage::builder()
        .schema_registry(registry)
        .open(usda.to_str().unwrap())
        .expect("open stage")
}

/// The composed `asset` value at `path`, which must be authored.
fn asset_at(stage: &Stage, path: &str) -> sdf::AssetPath {
    stage
        .attribute(path)
        .expect("attribute")
        .get::<sdf::AssetPath>()
        .expect("read")
        .expect("asset value")
}

/// The composed `asset` value at `path` at `time`, which must be authored.
fn asset_at_time(stage: &Stage, path: &str, time: f64) -> sdf::AssetPath {
    stage
        .attribute(path)
        .expect("attribute")
        .get_at::<sdf::AssetPath>(usd::TimeCode::from(time))
        .expect("read")
        .expect("asset value")
}

/// Asserts `asset` resolved to a location ending in `suffix`, compared with
/// forward slashes so the check reads the same on Windows. `what` names the
/// anchor the suffix is proving.
fn assert_resolved_under(asset: &sdf::AssetPath, suffix: &str, what: &str) {
    let resolved = asset.resolved_path().expect("the value resolves");
    assert!(
        resolved.replace('\\', "/").contains(suffix),
        "expected {what} ({suffix}), got {resolved}"
    );
}

/// Whether the stage reports a clip it could not read.
fn reports_unreadable_clip(stage: &Stage) -> bool {
    stage
        .composition_errors()
        .iter()
        .any(|e| matches!(e, pcp::CompositionDiagnostic::UnreadableClip { .. }))
}

/// The authored site of every reported invalid-expression diagnostic.
fn expression_error_sites(stage: &Stage) -> Vec<sdf::Path> {
    stage
        .composition_errors()
        .into_iter()
        .filter_map(|e| match e {
            pcp::CompositionDiagnostic::InvalidExpression { site_path, .. } => Some(site_path),
            _ => None,
        })
        .collect()
}

#[test]
fn resolved_path_populated() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tex = dir.path().join("tex.png");
    fs::write(&tex, b"x").expect("write asset");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def Material \"M\"\n{\n",
            "    asset inputs:file = @./tex.png@\n",
            "    asset[] inputs:files = [@./tex.png@, @./missing.png@]\n",
            "}\n",
        ),
    );
    let resolved = tex.to_string_lossy().into_owned();

    // Scalar `asset`: authored path preserved, resolved path filled in.
    let asset = stage
        .attribute("/M.inputs:file")
        .unwrap()
        .get::<sdf::AssetPath>()
        .unwrap()
        .expect("asset value");
    assert_eq!(asset.as_str(), "./tex.png");
    assert_eq!(asset.resolved_path(), Some(resolved.as_str()));

    // `asset[]`: each element resolved against the same layer; a missing
    // target stays unresolved.
    let files = stage
        .attribute("/M.inputs:files")
        .unwrap()
        .get::<Vec<sdf::AssetPath>>()
        .unwrap()
        .expect("asset array value");
    assert_eq!(files.len(), 2);
    assert_eq!(files[0].resolved_path(), Some(resolved.as_str()));
    assert_eq!(files[1].as_str(), "./missing.png");
    assert_eq!(files[1].resolved_path(), None);

    // The time-aware read anchors the default-sourced value the same way.
    let at_time = stage
        .attribute("/M.inputs:file")
        .unwrap()
        .get_at::<sdf::AssetPath>(openusd::usd::TimeCode::new(0.0))
        .unwrap()
        .expect("asset value at time");
    assert_eq!(at_time.resolved_path(), Some(resolved.as_str()));
}

/// Resolution owns the derived resolved path: an authored value that carries a
/// stale resolved path does not survive a read where the path is unresolvable.
#[test]
fn stale_resolved_path_cleared() {
    let stage = Stage::builder().in_memory("stale.usda").expect("in-memory stage");
    stage.define_prim("/M").expect("define prim");
    stage
        .create_attribute("/M.inputs:file", "asset")
        .expect("create attribute")
        .set(sdf::AssetPath::with_resolved_path("./missing.png", "/stale/location"))
        .expect("set asset");

    let asset = stage
        .attribute("/M.inputs:file")
        .unwrap()
        .get::<sdf::AssetPath>()
        .unwrap()
        .expect("asset value");
    assert_eq!(asset.as_str(), "./missing.png");
    assert_eq!(asset.resolved_path(), None);
}

/// An asset path authored as a variable expression is evaluated against the
/// layer's `expressionVariables` before anchoring and resolution.
#[test]
fn expression_evaluated_and_resolved() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tex = dir.path().join("tex.png");
    fs::write(&tex, b"x").expect("write asset");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "(\n",
            "    expressionVariables = {\n",
            "        string NAME = \"tex\"\n",
            "    }\n",
            ")\n",
            "def Material \"M\"\n{\n",
            "    asset inputs:file = @`\"./${NAME}.png\"`@\n",
            "}\n",
        ),
    );
    let resolved = tex.to_string_lossy().into_owned();

    let asset = stage
        .attribute("/M.inputs:file")
        .unwrap()
        .get::<sdf::AssetPath>()
        .unwrap()
        .expect("asset value");
    // Authored path keeps the expression; evaluated path substitutes the var.
    assert_eq!(asset.as_str(), "`\"./${NAME}.png\"`");
    assert_eq!(asset.evaluated_path(), Some("./tex.png"));
    assert_eq!(asset.asset_path(), "./tex.png");
    assert_eq!(asset.resolved_path(), Some(resolved.as_str()));
}

/// A malformed asset-path expression is reported, not dropped silently — the
/// same diagnostic a reference or payload arc records for its asset path.
/// Repeated reads keep reporting it exactly once.
#[test]
fn bad_expression_reported_once() {
    let dir = tempfile::tempdir().expect("tempdir");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0
",
            "def Material \"M\"
{
",
            "    asset inputs:file = @`\"./${NAME}.png\" +`@
",
            "}
",
        ),
    );

    let asset = asset_at(&stage, "/M.inputs:file");
    assert_eq!(
        asset.as_str(),
        "`\"./${NAME}.png\" +`",
        "the authored expression is kept"
    );
    assert!(asset.evaluated_path().is_none(), "a failed expression derives nothing");
    assert_eq!(expression_error_sites(&stage).len(), 1, "the failure is reported");

    asset_at(&stage, "/M.inputs:file");
    asset_at(&stage, "/M.inputs:file");
    assert_eq!(
        expression_error_sites(&stage).len(),
        1,
        "re-reading does not duplicate it"
    );
}

/// The reported site is the path in the layer that authored the expression,
/// not the composed stage path — they differ across a reference arc.
#[test]
fn error_names_authored_site() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
def \"Ref\" (
    references = @t.usda@
) {}
",
    )
    .expect("write root");
    fs::write(
        dir.path().join("t.usda"),
        concat!(
            "#usda 1.0
(
    defaultPrim = \"P\"
)
",
            "def \"P\" {
",
            "    asset inputs:file = @`\"./${NAME}.png\" +`@
",
            "}
",
        ),
    )
    .expect("write target");

    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap()).expect("open stage");
    assert!(asset_at(&stage, "/Ref.inputs:file").evaluated_path().is_none());
    assert_eq!(
        expression_error_sites(&stage),
        vec![sdf::path("/P.inputs:file").unwrap()],
        "the site is the authored path in t.usda, not the composed /Ref.inputs:file"
    );
}

/// A recorded diagnostic does not outlive the edit that fixed it. The edit is
/// a plain value change, which drops no prim index, so the revision bump is the
/// only thing that can clear a value-time asset error — nothing records it as a
/// dependency.
#[test]
fn fixing_value_clears_error() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("tex.png"), b"x").expect("write asset");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0
",
            "def Material \"M\"
{
",
            "    asset inputs:file = @`\"./tex.png\" +`@
",
            "}
",
        ),
    );
    assert!(
        asset_at(&stage, "/M.inputs:file").resolved_path().is_none(),
        "a malformed expression derives nothing"
    );
    assert_eq!(expression_error_sites(&stage).len(), 1, "and is reported");

    stage
        .attribute("/M.inputs:file")
        .expect("attribute")
        .set(sdf::AssetPath::new("./tex.png"))
        .expect("author a literal path");

    assert!(
        asset_at(&stage, "/M.inputs:file").resolved_path().is_some(),
        "the repaired value resolves"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "the diagnostic does not outlive the edit that fixed it, got {:?}",
        stage.composition_errors()
    );
}

/// A time-sampled `asset` resolves like a default-sourced one: the selected
/// sample is anchored against, and evaluated with the variables of, the layer
/// that authored the samples. A cached `AttributeQuery` replays it identically.
#[test]
fn time_sampled_expression_resolved() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("a.png"), b"a").expect("write asset");
    fs::write(dir.path().join("b.png"), b"b").expect("write asset");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "(\n    expressionVariables = { string DIR = \".\" }\n)\n",
            "def Material \"M\"\n{\n",
            "    asset inputs:file.timeSamples = {\n",
            "        0: @`\"${DIR}/a.png\"`@,\n",
            "        10: @`\"${DIR}/b.png\"`@,\n",
            "    }\n",
            "}\n",
        ),
    );
    let query = stage.attribute_query("/M.inputs:file").expect("query");

    for (time, leaf) in [(0.0, "./a.png"), (10.0, "./b.png")] {
        let direct = asset_at_time(&stage, "/M.inputs:file", time);
        assert_eq!(direct.evaluated_path(), Some(leaf), "direct read at {time}");
        assert!(direct.resolved_path().is_some(), "direct read resolves at {time}");

        let replayed = query
            .get_at::<sdf::AssetPath>(usd::TimeCode::from(time))
            .expect("query read")
            .expect("asset value");
        assert_eq!(
            replayed.evaluated_path(),
            direct.evaluated_path(),
            "the cached query replays the direct read at {time}"
        );
        assert_eq!(replayed.resolved_path(), direct.resolved_path());
    }
}

/// Only the sample a read selects is evaluated, so a malformed expression
/// authored at one time is not reported by a read at another (see
/// `AttributeValueSource::TimeSamples`).
#[test]
fn unselected_sample_not_reported() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("a.png"), b"a").expect("write asset");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def Material \"M\"\n{\n",
            "    asset inputs:file.timeSamples = {\n",
            "        0: @`\"./a.png\"`@,\n",
            "        10: @`\"./b.png\" +`@,\n",
            "    }\n",
            "}\n",
        ),
    );
    let query = stage.attribute_query("/M.inputs:file").expect("query");
    let at_zero = query
        .get_at::<sdf::AssetPath>(usd::TimeCode::from(0.0))
        .expect("read")
        .expect("asset value");
    assert_eq!(at_zero.evaluated_path(), Some("./a.png"));
    assert!(
        stage.composition_errors().is_empty(),
        "the malformed sample at time 10 was never selected, got {:?}",
        stage.composition_errors()
    );

    assert!(
        query
            .get_at::<sdf::AssetPath>(usd::TimeCode::from(10.0))
            .expect("read")
            .expect("asset value")
            .evaluated_path()
            .is_none()
    );
    assert_eq!(stage.composition_errors().len(), 1, "reading it does report it");
}

/// The authored site of an expression inside a variant is the variant-decorated
/// path, which the composed stage path strips.
#[test]
fn error_names_variant_site() {
    let dir = tempfile::tempdir().expect("tempdir");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0
",
            "def Material \"M\" (
",
            "    variantSets = \"v\"
",
            "    variants = { string v = \"sel\" }
",
            ")
{
",
            "    variantSet \"v\" = {
",
            "        \"sel\" {
",
            "            asset inputs:file = @`\"./x.png\" +`@
",
            "        }
",
            "    }
",
            "}
",
        ),
    );
    asset_at(&stage, "/M.inputs:file");

    assert_eq!(
        expression_error_sites(&stage),
        vec![sdf::path("/M{v=sel}.inputs:file").unwrap()],
        "the site keeps the variant selection the composed path strips"
    );
}

/// A cached value source replays without re-entering resolution, so its
/// diagnostic must survive anything that is not an edit. Materializing a
/// prototype drops indices mid-query — it composes more of the scene rather
/// than invalidating it — and must not take unrelated diagnostics with it.
#[test]
fn lazy_prototype_keeps_error() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    def \"Inner\" { custom double y = 2 }\n}\n",
    )
    .expect("write target");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def Material \"M\"\n{\n",
            "    asset inputs:file = @`\"./x.png\" +`@\n",
            "}\n",
            "def \"A\" (\n    references = @t.usda@\n    instanceable = true\n) {}\n",
            "def \"B\" (\n    references = @t.usda@\n    instanceable = true\n) {}\n",
        ),
    );

    let query = stage.attribute_query("/M.inputs:file").expect("query");
    assert!(
        query
            .get_at::<sdf::AssetPath>(usd::TimeCode::from(0.0))
            .expect("read")
            .expect("asset value")
            .evaluated_path()
            .is_none()
    );
    assert_eq!(expression_error_sites(&stage).len(), 1, "the failure is reported");

    // Reading through an instance proxy mints and materializes the shared
    // prototype, which drops indices without advancing the revision.
    assert_eq!(
        stage.attribute("/A/Inner.y").expect("attr").get::<f64>().unwrap(),
        Some(2.0)
    );

    query
        .get_at::<sdf::AssetPath>(usd::TimeCode::from(0.0))
        .expect("read")
        .expect("asset value");
    assert_eq!(
        expression_error_sites(&stage).len(),
        1,
        "the diagnostic survives an unrelated prototype materialization"
    );
}

/// A clip-sourced `asset` anchors on the *clip's own layer*, not on the layer
/// that authored the clip metadata, while its `${VAR}` resolves against the
/// variables of the node that introduced the clips. The clips live in a
/// subdirectory, so a relative path resolves only under the right anchor.
#[test]
fn clip_sample_anchor() {
    let dir = tempfile::tempdir().expect("tempdir");
    let sub = dir.path().join("sub");
    fs::create_dir(&sub).expect("mkdir");
    fs::write(sub.join("texA.png"), b"a").expect("write asset");
    fs::write(sub.join("fallback.png"), b"f").expect("write asset");
    fs::write(
        sub.join("clip0.usda"),
        "#usda 1.0\ndef \"Model\" {\n    asset file.timeSamples = {\n        0: @`\"./tex${SUF}.png\"`@,\n    }\n}\n",
    )
    .expect("write clip0");
    fs::write(sub.join("clip1.usda"), "#usda 1.0\ndef \"Model\" {\n}\n").expect("write clip1");
    fs::write(
        sub.join("manifest.usda"),
        "#usda 1.0\ndef \"Model\" {\n    asset file = @./fallback.png@\n}\n",
    )
    .expect("write manifest");

    let stage = open_scene(
        &dir,
        r#"#usda 1.0
(
    defaultPrim = "Model"
    expressionVariables = { string SUF = "A" }
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./sub/clip0.usda@, @./sub/clip1.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1)]
            asset manifestAssetPath = @./sub/manifest.usda@
        }
    }
)
{
    asset file
}
"#,
    );

    // The active clip's sample: evaluated against the introducing stack's
    // variables and anchored on the clip layer.
    let active = asset_at_time(&stage, "/Model.file", 0.0);
    assert_eq!(active.evaluated_path(), Some("./texA.png"));
    assert_resolved_under(&active, "/sub/texA.png", "the clip layer's anchor");

    // A gap in the active clip falls to the manifest default, which anchors on
    // the manifest layer rather than on either clip.
    let fallback = asset_at_time(&stage, "/Model.file", 10.0);
    assert_eq!(fallback.as_str(), "./fallback.png");
    assert_resolved_under(&fallback, "/sub/fallback.png", "the manifest layer's anchor");
}

/// `interpolateMissingClipValues` fills a gap from the surrounding clips, and
/// each contributing value is resolved against its own clip layer before
/// anything combines them. An asset path does not interpolate, so the bracket
/// holds the lower clip's value — which therefore carries the lower clip's
/// anchor, not the active clip's.
#[test]
fn clip_gap_anchor() {
    let dir = tempfile::tempdir().expect("tempdir");
    let lo = dir.path().join("lo");
    let hi = dir.path().join("hi");
    fs::create_dir(&lo).expect("mkdir");
    fs::create_dir(&hi).expect("mkdir");
    fs::write(lo.join("tex.png"), b"l").expect("write asset");
    fs::write(hi.join("tex.png"), b"h").expect("write asset");
    // The low and high clips each carry a sample naming the same relative path;
    // only the anchor distinguishes them.
    for at in [&lo, &hi] {
        fs::write(
            at.join("clip.usda"),
            r#"#usda 1.0
def "Model" {
    asset file.timeSamples = {
        0: @./tex.png@,
    }
}
"#,
        )
        .expect("write clip");
    }
    // The middle clip declares nothing, so it is the gap.
    fs::write(
        dir.path().join("mid.usda"),
        "#usda 1.0
def \"Model\" {
}
",
    )
    .expect("write mid");
    fs::write(
        dir.path().join("manifest.usda"),
        r#"#usda 1.0
def "Model" {
    asset file
}
"#,
    )
    .expect("write manifest");

    let stage = open_scene(
        &dir,
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./lo/clip.usda@, @./mid.usda@, @./hi/clip.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1), (20, 2)]
            asset manifestAssetPath = @./manifest.usda@
            bool interpolateMissingClipValues = true
        }
    }
)
{
    asset file
}
"#,
    );

    // Inside the middle clip's window both sides contribute; the hold picks the
    // lower one, already anchored on the low clip.
    let gap = asset_at_time(&stage, "/Model.file", 15.0);
    assert_eq!(gap.as_str(), "./tex.png");
    assert_resolved_under(&gap, "/lo/tex.png", "the lower clip's anchor, held through the gap");

    // The high clip's own window anchors on the high clip, proving the two
    // relative paths really do resolve differently.
    let high = asset_at_time(&stage, "/Model.file", 20.0);
    assert_resolved_under(&high, "/hi/tex.png", "the high clip's anchor");
}

/// A malformed expression in a clip-sourced `asset` reports through the clip
/// cache's own diagnostics, which merge into the same query channel a composed
/// opinion's failure uses.
#[test]
fn clip_bad_expression_reported() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join("clip.usda"),
        "#usda 1.0\ndef \"Model\" {\n    asset file.timeSamples = {\n        0: @`\"./x.png\" +`@,\n    }\n}\n",
    )
    .expect("write clip");
    fs::write(
        dir.path().join("manifest.usda"),
        "#usda 1.0\ndef \"Model\" {\n    asset file\n}\n",
    )
    .expect("write manifest");

    let stage = open_scene(
        &dir,
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0)]
            asset manifestAssetPath = @./manifest.usda@
        }
    }
)
{
    asset file
}
"#,
    );

    let value = asset_at_time(&stage, "/Model.file", 0.0);
    assert!(value.evaluated_path().is_none(), "a failed expression derives nothing");
    assert_eq!(
        expression_error_sites(&stage),
        vec![sdf::path("/Model.file").unwrap()],
        "the site is the attribute's path inside the clip"
    );
}

/// A gap fill reads both brackets but returns only one, so a malformed
/// expression in the discarded upper clip must not be reported for a value
/// nobody sees — the same rule an unselected time sample follows.
#[test]
fn clip_gap_ignores_upper() {
    let dir = tempfile::tempdir().expect("tempdir");
    let lo = dir.path().join("lo");
    fs::create_dir(&lo).expect("mkdir");
    fs::write(lo.join("tex.png"), b"l").expect("write asset");
    fs::write(
        lo.join("clip.usda"),
        r#"#usda 1.0
def "Model" {
    asset file.timeSamples = {
        0: @./tex.png@,
    }
}
"#,
    )
    .expect("write low clip");
    // The later clip's sample is malformed; the hold never selects it.
    fs::write(
        dir.path().join("hi.usda"),
        r#"#usda 1.0
def "Model" {
    asset file.timeSamples = {
        0: @`"./x.png" +`@,
    }
}
"#,
    )
    .expect("write high clip");
    fs::write(
        dir.path().join("mid.usda"),
        "#usda 1.0
def \"Model\" {
}
",
    )
    .expect("write mid");
    fs::write(
        dir.path().join("manifest.usda"),
        r#"#usda 1.0
def "Model" {
    asset file
}
"#,
    )
    .expect("write manifest");

    let stage = open_scene(
        &dir,
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./lo/clip.usda@, @./mid.usda@, @./hi.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1), (20, 2)]
            asset manifestAssetPath = @./manifest.usda@
            bool interpolateMissingClipValues = true
        }
    }
)
{
    asset file
}
"#,
    );

    let gap = asset_at_time(&stage, "/Model.file", 15.0);
    assert_resolved_under(&gap, "/lo/tex.png", "the lower clip's anchor");
    assert!(
        stage.composition_errors().is_empty(),
        "the discarded upper bracket must not report, got {:?}",
        stage.composition_errors()
    );

    // Reading the high clip's own window does report it.
    assert!(
        asset_at_time(&stage, "/Model.file", 20.0).evaluated_path().is_none(),
        "the malformed sample derives nothing when it is the one selected"
    );
    assert_eq!(expression_error_sites(&stage).len(), 1);
}

/// Writes a clip layer under `dir` holding `v` time samples, one per entry.
fn write_clip(dir: &tempfile::TempDir, name: &str, samples: &[(f64, f64)]) {
    let entries: String = samples
        .iter()
        .map(|(t, v)| format!("            {t}: {v:?},\n"))
        .collect();
    fs::write(
        dir.path().join(name),
        format!("#usda 1.0\n\ndef \"P\"\n{{\n    double v.timeSamples = {{\n{entries}    }}\n}}\n"),
    )
    .expect("write clip");
}

/// The composed `double` at `path` and `time`.
fn value_at(stage: &Stage, path: &str, time: f64) -> Option<f64> {
    stage
        .attribute(path)
        .expect("attribute")
        .get_at::<f64>(usd::TimeCode::from(time))
        .expect("read")
}

/// A stage whose `clips` metadata is `fields`, with `SHOT` in scope.
fn clip_scene(dir: &tempfile::TempDir, shot: &str, fields: &str) -> Stage {
    open_scene(
        dir,
        &format!(
            concat!(
                "#usda 1.0\n",
                "(\n",
                "    expressionVariables = {{ string SHOT = \"{shot}\" }}\n",
                ")\n",
                "def \"P\" (\n",
                "    clips = {{\n",
                "        dictionary default = {{\n",
                "{fields}",
                "            string primPath = \"/P\"\n",
                "        }}\n",
                "    }}\n",
                ")\n",
                "{{\n",
                "    double v\n",
                "}}\n",
            ),
            shot = shot,
            fields = fields,
        ),
    )
}

/// A `templateAssetPath` whose pattern comes from a variable expands to the
/// sequence the evaluated pattern names, so the clips are found and sourced.
/// The pattern must be evaluated before its `#` groups are read.
#[test]
fn clip_template_expression() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s010.1.usda", &[(1.0, 11.0)]);
    write_clip(&dir, "s010.2.usda", &[(2.0, 22.0)]);
    let stage = clip_scene(
        &dir,
        "s010",
        concat!(
            "            asset templateAssetPath = @`\"./${SHOT}.#.usda\"`@\n",
            "            double templateStartTime = 1\n",
            "            double templateEndTime = 2\n",
            "            double templateStride = 1\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(11.0));
    assert_eq!(value_at(&stage, "/P.v", 2.0), Some(22.0));
    assert!(stage.composition_errors().is_empty());
}

/// C++ authors `templateAssetPath` as a `string`, so the pattern arrives
/// string-typed from any asset it wrote. An expression in it is evaluated just
/// as the `asset`-typed spelling is.
#[test]
fn clip_string_template_expression() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s140.1.usda", &[(1.0, 140.0)]);
    let stage = clip_scene(
        &dir,
        "s140",
        concat!(
            "            string templateAssetPath = '`\"./${SHOT}.#.usda\"`'\n",
            "            double templateStartTime = 1\n",
            "            double templateEndTime = 1\n",
            "            double templateStride = 1\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(140.0));
    assert!(stage.composition_errors().is_empty());
}

/// An expression element of an explicit `assetPaths` is evaluated, so the clip
/// it names is opened and sources the value.
#[test]
fn clip_asset_paths_expression() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 33.0)]);
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\"`@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(33.0));
    assert!(stage.composition_errors().is_empty());
}

/// A variable edit that points a clip set at another clip releases the one
/// it left as the edit ends, though nothing read the clipped value since.
#[test]
fn stepped_clip_released() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);
    write_clip(&dir, "s021.usda", &[(1.0, 21.0)]);
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\"`@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));
    let holds = |stage: &Stage, name: &str| stage.layer_identifiers().iter().any(|id| id.ends_with(name));
    assert!(holds(&stage, "s020.usda"));

    stage.set_expression_variables(HashMap::from([(
        "SHOT".to_string(),
        vt::Value::String("s021".to_string()),
    )]))?;
    assert!(!holds(&stage, "s020.usda"), "the clip the set left is released");
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(21.0));
    Ok(())
}

/// A clip set stepped away and back with no read between reads its clip
/// again, and keeps it through a later edit.
#[test]
fn stepped_clip_returns() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);
    write_clip(&dir, "s021.usda", &[(1.0, 21.0)]);
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\"`@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));
    let shot = |name: &str| HashMap::from([("SHOT".to_string(), vt::Value::String(name.to_string()))]);

    stage.set_expression_variables(shot("s021"))?;
    stage.set_expression_variables(shot("s020"))?;
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));
    stage.define_prim("/Other")?;
    let held = stage.layer_identifiers();
    assert!(held.iter().any(|id| id.ends_with("s020.usda")), "{held:?}");
    Ok(())
}

/// An edit to an anchor's clip metadata tries a clip that failed to read
/// again, so a repaired clip sources the value.
#[test]
fn clip_edit_retries_clip() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("s020.usda"), "#usda 1.0\ndef Broken {{{ not valid\n").expect("write clip");
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@./s020.usda@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    // The read records the clip's failure.
    let unread = stage.attribute("/P.v")?.get_at::<f64>(usd::TimeCode::from(1.0));
    assert!(!matches!(unread, Ok(Some(_))), "{unread:?}");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);

    usd::ClipsAPI::from_prim_unchecked(stage.prim("/P")?).set_clip_active("default", vec![gf::vec2d(0.0, 0.0)])?;
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));
    Ok(())
}

/// Deleting a clip anchor frees the clip layers its sets read.
#[test]
fn deleted_anchor_frees_clips() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@./s020.usda@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));

    assert!(stage.remove_prim("/P")?);
    let held = stage.layer_identifiers();
    assert!(!held.iter().any(|id| id.ends_with("s020.usda")), "{held:?}");
    Ok(())
}

/// An edit that composes a clip anchor again, its clips unchanged, keeps the
/// clip layers it reads.
#[test]
fn rebuilt_anchor_keeps_clips() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@./s020.usda@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));
    stage.define_prim("/Empty")?;

    stage.prim("/P")?.references().add(sdf::Reference {
        prim_path: sdf::Path::new("/Empty")?,
        ..Default::default()
    })?;
    let held = stage.layer_identifiers();
    assert!(held.iter().any(|id| id.ends_with("s020.usda")), "{held:?}");
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));
    Ok(())
}

/// An edit to a clip set's schedule that leaves its clips keeps the clip
/// layer it reads.
#[test]
fn clip_schedule_edit_keeps() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);
    let stage = clip_scene(
        &dir,
        "s020",
        concat!(
            "            asset[] assetPaths = [@./s020.usda@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));

    usd::ClipsAPI::from_prim_unchecked(stage.prim("/P")?).set_clip_active("default", vec![gf::vec2d(0.0, 0.0)])?;
    let held = stage.layer_identifiers();
    assert!(held.iter().any(|id| id.ends_with("s020.usda")), "{held:?}");
    Ok(())
}

/// A variant switch that points a clip set at another clip releases the
/// one it left as the edit ends.
#[test]
fn clip_variant_switch_releases() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s020.usda", &[(1.0, 20.0)]);
    write_clip(&dir, "s021.usda", &[(1.0, 21.0)]);
    let clips = |clip: &str| {
        format!(
            "            clips = {{\n                dictionary default = {{\n                    asset[] assetPaths \
             = [@./{clip}@]\n                    double2[] active = [(1, 0)]\n                    string primPath = \
             \"/P\"\n                }}\n            }}\n"
        )
    };
    let stage = open_scene(
        &dir,
        &format!(
            "#usda 1.0\ndef \"P\" (\n    variants = {{ string shot = \"a\" }}\n    prepend variantSets = \"shot\"\n)\n{{\n    \
             double v\n    variantSet \"shot\" = {{\n        \"a\" (\n{}        ) {{}}\n        \"b\" (\n{}        ) {{}}\n    \
             }}\n}}\n",
            clips("s020.usda"),
            clips("s021.usda"),
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(20.0));

    stage.prim("/P")?.variant_sets().set_selection("shot", "b")?;
    let held = stage.layer_identifiers();
    assert!(!held.iter().any(|id| id.ends_with("s020.usda")), "{held:?}");
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(21.0));
    Ok(())
}

/// An expression `manifestAssetPath` is evaluated, so the manifest it names is
/// the one that gates the set. The clip's `v` is declared only by that manifest,
/// so a path left unevaluated gates the set out entirely.
#[test]
fn clip_manifest_expression() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s030.usda", &[(1.0, 44.0)]);
    fs::write(
        dir.path().join("s030_man.usda"),
        "#usda 1.0\n\ndef \"P\"\n{\n    double v\n}\n",
    )
    .expect("write manifest");
    let stage = clip_scene(
        &dir,
        "s030",
        concat!(
            "            asset[] assetPaths = [@./s030.usda@]\n",
            "            asset manifestAssetPath = @`\"./${SHOT}_man.usda\"`@\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );

    assert_eq!(
        value_at(&stage, "/P.v", 1.0),
        Some(44.0),
        "the manifest the expression names is the one that gates the set"
    );
    assert!(stage.composition_errors().is_empty());
}

/// A `manifestAssetPath` authored as an array is not a scalar asset path, so
/// the set ignores it and synthesizes a manifest instead. A malformed
/// expression inside the field nobody reads must not drop the set.
#[test]
fn clip_array_manifest_ignored() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s150.usda", &[(1.0, 150.0)]);
    let stage = clip_scene(
        &dir,
        "s150",
        concat!(
            "            asset[] assetPaths = [@./s150.usda@]
",
            "            asset[] manifestAssetPath = [@`\"./m.usda\" +`@]
",
            "            double2[] active = [(1, 0)]
",
        ),
    );

    assert_eq!(
        value_at(&stage, "/P.v", 1.0),
        Some(150.0),
        "the set resolves through a synthesized manifest"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "the unread field is not evaluated: {:?}",
        stage.composition_errors()
    );
}

/// The same rule for a `templateAssetPath` authored as an array: the set has no
/// usable asset field either way, but the one it never reads is not evaluated,
/// so no diagnostic blames the author for it.
#[test]
fn clip_array_template_ignored() {
    let dir = tempfile::tempdir().expect("tempdir");
    let stage = clip_scene(
        &dir,
        "s160",
        concat!(
            "            asset[] templateAssetPath = [@`\"./${SHOT}.#.usda\" +`@]
",
            "            double templateStartTime = 1
",
            "            double templateEndTime = 1
",
            "            double templateStride = 1
",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), None, "the set has no usable asset field");
    assert!(
        stage.composition_errors().is_empty(),
        "the unread field is not evaluated: {:?}",
        stage.composition_errors()
    );
}

/// A malformed expression in a clip asset path is reported once, at the site
/// that authored it, and drops its set rather than reaching the resolver as a
/// literal — which would report a second, misleading unreadable-clip error.
#[test]
fn clip_metadata_expression_error() {
    let dir = tempfile::tempdir().expect("tempdir");
    let stage = clip_scene(
        &dir,
        "s040",
        concat!(
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\" +`@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), None, "the set contributes nothing");
    assert_eq!(expression_error_sites(&stage), vec![sdf::path("/P").expect("path")]);
    assert!(
        !reports_unreadable_clip(&stage),
        "the failed expression is reported once, not twice: {:?}",
        stage.composition_errors()
    );
}

/// Editing the variable moves the set to the clips the new value names. Nothing
/// records a per-variable dependency for a value-time read, so the revision bump
/// every edit funnels through is what re-resolves the clips.
#[test]
fn clip_expression_reevaluated() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s050.usda", &[(1.0, 55.0)]);
    write_clip(&dir, "s060.usda", &[(1.0, 66.0)]);
    let stage = clip_scene(
        &dir,
        "s050",
        concat!(
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\"`@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(55.0));

    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let resynced = resynced.clone();
        stage
            .add_sink(usd::ObjectsSink(
                move |_stage: &Stage, change: &usd::ObjectsChanged<'_>| {
                    resynced
                        .borrow_mut()
                        .extend(change.asset_paths_resynced.iter().cloned());
                },
            ))
            .unwrap()
    };

    stage
        .root_layer()
        .edit(|e| {
            e.set_expression_variables(HashMap::from([(
                "SHOT".to_string(),
                vt::Value::String("s060".to_string()),
            )]))
        })
        .expect("author variables");

    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(66.0));
    assert_eq!(
        *resynced.borrow(),
        vec![sdf::Path::abs_root()],
        "the asset-path channel names what may re-resolve — the whole stage here, \
         since the variables that moved are the root stack's"
    );
}

/// Explicit `assetPaths` win over a `templateAssetPath`, so a malformed
/// expression in the template nobody reads must neither drop the set nor be
/// reported: only the fields a set actually uses are evaluated.
#[test]
fn clip_ignored_template_skipped() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s070.usda", &[(1.0, 88.0)]);
    let stage = clip_scene(
        &dir,
        "s070",
        concat!(
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\"`@]\n",
            "            asset templateAssetPath = @`\"./${SHOT}.#.usda\" +`@\n",
            "            double templateStartTime = 1\n",
            "            double templateEndTime = 2\n",
            "            double templateStride = 1\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );

    assert_eq!(
        value_at(&stage, "/P.v", 1.0),
        Some(88.0),
        "the explicit paths still win"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "the ignored template is never evaluated: {:?}",
        stage.composition_errors()
    );
}

/// Whether a set is explicit is the strict `asset[]` read, the same one
/// `parse_set` uses to choose between explicit paths and a template. A
/// wrongly-typed `assetPaths` is unauthored to both, so the template is read —
/// and therefore must be evaluated.
#[test]
fn clip_mistyped_assets_template() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s100.1.usda", &[(1.0, 99.0)]);
    let stage = clip_scene(
        &dir,
        "s100",
        concat!(
            "            string[] assetPaths = [\"./ignored.usda\"]
",
            "            asset templateAssetPath = @`\"./${SHOT}.#.usda\"`@
",
            "            double templateStartTime = 1
",
            "            double templateEndTime = 1
",
            "            double templateStride = 1
",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(99.0));
    assert!(stage.composition_errors().is_empty());
}

/// A set whose `assetPaths` is wrongly typed reads its template instead, so the
/// mistyped field is never evaluated — an expression that would not evaluate
/// there must not drop a set that never reads it.
#[test]
fn clip_mistyped_assets_unevaluated() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_clip(&dir, "s110.1.usda", &[(1.0, 111.0)]);
    let stage = clip_scene(
        &dir,
        "s110",
        concat!(
            "            asset assetPaths = @`\"./x.usda\" +`@\n",
            "            asset templateAssetPath = @`\"./${SHOT}.#.usda\"`@\n",
            "            double templateStartTime = 1\n",
            "            double templateEndTime = 1\n",
            "            double templateStride = 1\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), Some(111.0));
    assert!(
        stage.composition_errors().is_empty(),
        "the unread field is not evaluated: {:?}",
        stage.composition_errors()
    );
}

/// A manifest synthesized from a set's clips is memoized on the set, whose
/// identity is its authored paths — so moving the expression to different clips
/// must not reuse a manifest generated from the old ones.
#[test]
fn clip_expression_remanifests() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join("s120.usda"),
        "#usda 1.0\n\ndef \"P\"\n{\n    double a.timeSamples = {\n        1: 7.0,\n    }\n}\n",
    )
    .expect("write clip");
    fs::write(
        dir.path().join("s130.usda"),
        "#usda 1.0\n\ndef \"P\"\n{\n    double b.timeSamples = {\n        1: 8.0,\n    }\n}\n",
    )
    .expect("write clip");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "(\n",
            "    expressionVariables = { string SHOT = \"s120\" }\n",
            ")\n",
            "def \"P\" (\n",
            "    clips = {\n",
            "        dictionary default = {\n",
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\"`@]\n",
            "            double2[] active = [(1, 0)]\n",
            "            string primPath = \"/P\"\n",
            "        }\n",
            "    }\n",
            ")\n",
            "{\n",
            "    double a\n",
            "    double b\n",
            "}\n",
        ),
    );
    assert_eq!(value_at(&stage, "/P.a", 1.0), Some(7.0));

    stage
        .root_layer()
        .edit(|e| {
            e.set_expression_variables(HashMap::from([(
                "SHOT".to_string(),
                vt::Value::String("s130".to_string()),
            )]))
        })
        .expect("author variables");

    assert_eq!(
        value_at(&stage, "/P.b", 1.0),
        Some(8.0),
        "the manifest is regenerated from the clips the expression now names"
    );
}

/// The same malformed expression in two sets drops both. The diagnostic is
/// recorded once, so a set cannot be judged by whether it grew the error list.
#[test]
fn clip_duplicate_bad_expression() {
    let dir = tempfile::tempdir().expect("tempdir");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "(\n",
            "    expressionVariables = { string SHOT = \"s080\" }\n",
            ")\n",
            "def \"P\" (\n",
            "    clips = {\n",
            "        dictionary a = {\n",
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\" +`@]\n",
            "            double2[] active = [(1, 0)]\n",
            "            string primPath = \"/P\"\n",
            "        }\n",
            "        dictionary b = {\n",
            "            asset[] assetPaths = [@`\"./${SHOT}.usda\" +`@]\n",
            "            double2[] active = [(1, 0)]\n",
            "            string primPath = \"/P\"\n",
            "        }\n",
            "    }\n",
            ")\n",
            "{\n",
            "    double v\n",
            "}\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), None, "neither set contributes");
    assert!(
        !reports_unreadable_clip(&stage),
        "the second set's expression must not reach the resolver: {:?}",
        stage.composition_errors()
    );
}

/// An asset path evaluating to the expression-language `None` names no clip.
/// It is accepted silently — but the authored expression must never be handed
/// to resolution as though it were a file name.
#[test]
fn clip_expression_none_silent() {
    let dir = tempfile::tempdir().expect("tempdir");
    let stage = clip_scene(
        &dir,
        "s090",
        concat!(
            "            asset[] assetPaths = [@`None`@]\n",
            "            double2[] active = [(1, 0)]\n",
        ),
    );

    assert_eq!(value_at(&stage, "/P.v", 1.0), None, "the set names no clip");
    assert!(
        stage.composition_errors().is_empty(),
        "`None` is accepted silently, not attempted as a path: {:?}",
        stage.composition_errors()
    );
}

// Schema-declared `asset` fallbacks. A fallback is authored in a schematics
// layer that belongs to no layer stack, so the schema tier anchors it rather
// than composition — and only when the family said where it resolved from.

/// Manifest for the family declaring the concrete type `Widget`.
const WIDGET_MANIFEST: &str = r#"#usda 1.0

def "Typed"
{
    uniform token schemaKind = "abstractBase"
}

def "APISchemaBase"
{
    uniform token schemaKind = "abstractBase"
}

def "Widget"
{
    uniform token schemaKind = "concreteTyped"
    uniform token[] bases = ["Typed"]
}
"#;

/// Manifest for a second family, so a composed property's two contributors can
/// come from schematics at different locations.
const FILE_API_MANIFEST: &str = r#"#usda 1.0

def "FileAPI"
{
    uniform token schemaKind = "singleApplyAPI"
    uniform token[] bases = ["APISchemaBase"]
}
"#;

/// A resolver that echoes the anchor it was handed back into the identifier,
/// so a test can prove a location reached it untouched. Its identifiers are not
/// filesystem paths, which is the point: canonicalizing one would destroy it.
/// Every asset it opens serves the same bytes, so a layer can be opened from an
/// identifier that names no file.
#[derive(Default)]
struct EchoAnchorResolver(Vec<u8>);

impl ar::Resolver for EchoAnchorResolver {
    fn create_identifier(
        &self,
        asset_path: &str,
        anchor: Option<&ar::ResolvedPath>,
        _context: &ar::ResolverContext,
    ) -> String {
        match anchor {
            Some(anchor) => format!("{}|{asset_path}", anchor.as_str()),
            None => asset_path.to_string(),
        }
    }

    fn resolve(&self, asset_path: &str, _context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        Some(ar::ResolvedPath::new(asset_path))
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
        self.resolve(asset_path, ar::ResolverContext::empty())
    }

    fn open_asset(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
        Ok(Box::new(io::Cursor::new(self.0.clone())))
    }

    fn open_asset_for_write(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
        Err(io::ErrorKind::Unsupported.into())
    }
}

/// Class-prim schematics declaring `Widget.inputs:file` with `default` as its
/// authored fallback.
fn widget_schematics(default: &str) -> String {
    format!("#usda 1.0\n\nclass Widget \"Widget\"\n{{\n    asset inputs:file = {default}\n}}\n")
}

/// A registry declaring the concrete type `Widget` from the `schematics`
/// layer, whose own location is what its fallbacks anchor against.
fn widget_registry(schematics: &sdf::Layer) -> Arc<usd::SchemaRegistry> {
    usd::SchemaRegistryBuilder::empty()
        .family(usd::FamilySource {
            name: "widget",
            manifest: &anon_layer("manifest.usda", WIDGET_MANIFEST),
            schematics,
        })
        .build()
        .expect("registry builds")
}

/// A layer over `text` that resolved from nowhere, the way one compiled into a
/// program does. `tag` names it for diagnostics only.
fn anon_layer(tag: &str, text: &str) -> sdf::Layer {
    sdf::Layer::from_bytes(tag, text.as_bytes().to_vec()).expect("the layer parses")
}

/// Writes `schematics` into `dir` and opens it, so the family resolves from
/// there and anchors its fallbacks beside it.
fn schema_layer(dir: &Path, schematics: &str) -> sdf::Layer {
    let path = dir.join("generatedSchema.usda");
    fs::write(&path, schematics).expect("write schematics");
    sdf::Layer::open(path.to_string_lossy()).expect("the schematics layer opens")
}

/// A registry whose two families sit at different locations, so which one
/// anchored a composed fallback is visible in the resolved path.
fn two_family_registry(core_schematics: &sdf::Layer, ext_schematics: &sdf::Layer) -> Arc<usd::SchemaRegistry> {
    usd::SchemaRegistryBuilder::empty()
        .family(usd::FamilySource {
            name: "core",
            manifest: &anon_layer("manifest.usda", WIDGET_MANIFEST),
            schematics: core_schematics,
        })
        .family(usd::FamilySource {
            name: "ext",
            manifest: &anon_layer("manifest.usda", FILE_API_MANIFEST),
            schematics: ext_schematics,
        })
        .build()
        .expect("registry builds")
}

/// An in-memory stage over `registry` holding one `Widget`, so every read of
/// `/W.inputs:file` comes from the schema alone.
fn widget_stage(registry: Arc<usd::SchemaRegistry>) -> Stage {
    widget_stage_from(Stage::builder(), registry)
}

/// [`widget_stage`] over an already-configured builder, for a stage that also
/// needs its own resolver.
fn widget_stage_from(builder: usd::StageBuilder, registry: Arc<usd::SchemaRegistry>) -> Stage {
    let stage = builder
        .schema_registry(registry)
        .in_memory("anon.usda")
        .expect("open stage");
    stage
        .define_prim("/W")
        .expect("define prim")
        .set_type_name("Widget")
        .expect("set type");
    stage
}

/// Creates and returns `dir/<name>`.
fn schema_dir(dir: &tempfile::TempDir, name: &str) -> PathBuf {
    let schemas = dir.path().join(name);
    fs::create_dir(&schemas).expect("create schema directory");
    schemas
}

/// A stage whose `Widget` class prim declares `core_property` and overrides the
/// `FileAPI` built-in that declares `inputs:file` too, with the two families
/// registered in sibling directories so the resolved path names which one the
/// value came from.
fn composed_widget(core_property: &str) -> (tempfile::TempDir, Stage) {
    let dir = tempfile::tempdir().expect("tempdir");
    let core = schema_dir(&dir, "core");
    let ext = schema_dir(&dir, "ext");
    fs::write(core.join("core.png"), b"png").expect("write core texture");
    fs::write(core.join("ext.png"), b"png").expect("write core decoy");
    fs::write(ext.join("ext.png"), b"png").expect("write ext texture");

    let core_schematics = format!(
        r#"#usda 1.0

class Widget "Widget" (
    apiSchemas = ["FileAPI"]
    customData = {{
        token[] apiSchemaOverridePropertyNames = ["inputs:file"]
    }}
)
{{
    {core_property}
}}
"#
    );
    let ext_schematics = "#usda 1.0\n\nclass \"FileAPI\"\n{\n    asset inputs:file = @./ext.png@\n}\n";

    let registry = two_family_registry(
        &schema_layer(&core, &core_schematics),
        &schema_layer(&ext, ext_schematics),
    );
    (dir, widget_stage(registry))
}

/// A stage whose `Widget.inputs:file` falls back to `default`, declared by
/// schematics registered as resolving from a `schemas` directory that holds
/// `tex.png`. The directory is returned so it outlives the stage.
fn located_widget(default: &str) -> (tempfile::TempDir, Stage) {
    let dir = tempfile::tempdir().expect("tempdir");
    let schemas = schema_dir(&dir, "schemas");
    fs::write(schemas.join("tex.png"), b"png").expect("write texture");

    let stage = widget_stage(widget_registry(&schema_layer(&schemas, &widget_schematics(default))));
    (dir, stage)
}

/// A family registered with no location anchors nothing, which is the position
/// C++ is always in — `UsdSchemaRegistry` opens every `generatedSchema.usda`
/// anonymously. The authored path names a file that really does exist in the
/// process working directory, so an unanchored resolve would find it.
#[test]
fn unlocated_schema_keeps_relative() {
    // Whatever the working directory happens to be, an unanchored relative path
    // resolves against it — so the fixture is a file that is really there.
    let present = fs::read_dir(".")
        .expect("the working directory is readable")
        .flatten()
        .find(|entry| entry.file_type().is_ok_and(|kind| kind.is_file()))
        .expect("the working directory holds a file to name");
    let authored = format!("./{}", present.file_name().to_string_lossy());

    let schematics = anon_layer(
        "widget/generatedSchema.usda",
        &widget_schematics(&format!("@{authored}@")),
    );
    let stage = widget_stage(widget_registry(&schematics));
    let asset = asset_at(&stage, "/W.inputs:file");

    assert_eq!(asset.as_str(), authored);
    assert_eq!(asset.resolved_path(), None, "an unlocated schema anchors nothing");
}

/// The same boundary for a path that needs no anchor at all: an absolute
/// fallback from an unlocated family is still left exactly as authored.
#[test]
fn unlocated_schema_keeps_absolute() {
    let dir = tempfile::tempdir().expect("tempdir");
    let texture = dir.path().join("tex.png");
    fs::write(&texture, b"png").expect("write texture");
    let authored = texture.to_string_lossy().replace('\\', "/");

    let schematics = widget_schematics(&format!("@{authored}@"));
    let stage = widget_stage(widget_registry(&anon_layer("widget/generatedSchema.usda", &schematics)));
    let asset = asset_at(&stage, "/W.inputs:file");

    assert_eq!(
        asset.resolved_path(),
        None,
        "an unlocated schema anchors nothing, absolute or not"
    );
}

/// A fallback anchors on the schematics that declared it, not on the stage's
/// root layer: both directories hold a `tex.png` and the schema's one wins.
#[test]
fn fallback_anchors_on_schema() {
    let dir = tempfile::tempdir().expect("tempdir");
    let schemas = schema_dir(&dir, "schemas");
    fs::write(schemas.join("tex.png"), b"png").expect("write schema texture");
    fs::write(dir.path().join("tex.png"), b"png").expect("write scene texture");

    let registry = widget_registry(&schema_layer(&schemas, &widget_schematics("@./tex.png@")));
    let stage = open_scene_with(&dir, "#usda 1.0\n\ndef Widget \"W\"\n{\n}\n", registry);

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_resolved_under(&asset, "/schemas/tex.png", "the schematics directory");
}

/// An authored opinion still wins over the fallback, and still anchors on its
/// own layer rather than on the schema.
#[test]
fn authored_beats_schema_anchor() {
    let dir = tempfile::tempdir().expect("tempdir");
    let schemas = schema_dir(&dir, "schemas");
    fs::write(schemas.join("tex.png"), b"png").expect("write schema texture");
    fs::write(dir.path().join("scene.png"), b"png").expect("write scene texture");

    let registry = widget_registry(&schema_layer(&schemas, &widget_schematics("@./tex.png@")));
    let source = "#usda 1.0\n\ndef Widget \"W\"\n{\n    asset inputs:file = @./scene.png@\n}\n";
    let stage = open_scene_with(&dir, source, registry);

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_eq!(asset.as_str(), "./scene.png");
    assert_resolved_under(&asset, "/scene.png", "the layer that authored the opinion");
}

/// The location a family was registered with reaches the resolver verbatim:
/// the registry neither canonicalizes nor re-resolves it, so a resolver whose
/// locations are not filesystem paths keeps working.
#[test]
fn schema_location_used_verbatim() {
    let schematics = widget_schematics("@./tex.png@");
    let resolver = EchoAnchorResolver(schematics.into_bytes());
    let schematics = sdf::Layer::open_with(resolver, "vault://schemas/generatedSchema.usda")
        .expect("the schematics layer opens through the resolver");

    let registry = widget_registry(&schematics);
    let stage = widget_stage_from(Stage::builder().resolver(EchoAnchorResolver::default()), registry);

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_eq!(
        asset.resolved_path(),
        Some("vault://schemas/generatedSchema.usda|./tex.png"),
        "the registered location reached the resolver unchanged",
    );
}

/// A schematics inside a package anchors its fallbacks in that package, the
/// way a layer read out of one does.
#[test]
fn packaged_schema_anchors_inside() {
    let dir = tempfile::tempdir().expect("tempdir");
    let package = dir.path().join("schemas.usdz");
    {
        let mut writer = ArchiveWriter::create(&package).expect("create archive");
        writer
            .add_layer("gen/generatedSchema.usda", widget_schematics("@./tex.png@").as_bytes())
            .expect("add schematics");
        writer.add_layer("gen/tex.png", b"png").expect("add texture");
        writer.finish().expect("finish archive");
    }

    let package = package.to_string_lossy().replace('\\', "/");
    let schematics =
        sdf::Layer::open(format!("{package}[gen/generatedSchema.usda]")).expect("the packaged schematics layer opens");
    let stage = widget_stage(widget_registry(&schematics));

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_resolved_under(&asset, "[gen/tex.png]", "the package holding the schematics");
}

/// Every element of an `asset[]` fallback is anchored on its own terms: a
/// relative one against the schematics, an absolute one on itself, and an empty
/// one names nothing.
#[test]
fn mixed_asset_array_fallback() {
    let dir = tempfile::tempdir().expect("tempdir");
    let schemas = schema_dir(&dir, "schemas");
    fs::write(schemas.join("near.png"), b"png").expect("write near texture");
    let far = dir.path().join("far.png");
    fs::write(&far, b"png").expect("write far texture");
    let far = far.to_string_lossy().replace('\\', "/");

    let schematics = format!(
        "#usda 1.0\n\nclass Widget \"Widget\"\n{{\n    asset[] inputs:files = [@./near.png@, @@, @{far}@]\n}}\n"
    );
    let stage = widget_stage(widget_registry(&schema_layer(&schemas, &schematics)));

    let values = stage
        .attribute("/W.inputs:files")
        .expect("attribute")
        .get::<vt::Value>()
        .expect("read")
        .expect("asset array value")
        .try_as_asset_path_vec()
        .expect("the fallback is asset-array-typed");

    assert_resolved_under(&values[0], "/schemas/near.png", "the schematics directory");
    assert!(values[1].is_empty(), "the empty element stays empty");
    assert_eq!(
        values[1].resolved_path(),
        None,
        "an element naming nothing resolves to nothing"
    );
    assert_resolved_under(&values[2], "/far.png", "the absolute path it was authored with");
}

/// A located family whose fallback names a file that is not there resolves to
/// nothing — the same empty resolved path an unlocated family gives, reached by
/// a different route, so neither state can stand in for the other.
#[test]
fn located_schema_missing_asset() {
    let (_dir, stage) = located_widget("@./absent.png@");

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_eq!(asset.as_str(), "./absent.png", "the authored path is kept");
    assert_eq!(asset.resolved_path(), None, "the anchor resolved to nothing");

    // The anchoring itself still ran: a sibling that does exist resolves.
    let (_dir, stage) = located_widget("@./tex.png@");
    assert!(asset_at(&stage, "/W.inputs:file").resolved_path().is_some());
}

/// An expression in a fallback is left exactly as authored and reports nothing:
/// a schematics layer is in no layer stack, so there are no variables in scope
/// for the author to have been wrong about.
#[test]
fn expression_fallback_unevaluated() {
    let (_dir, stage) = located_widget("@`\"./${NAME}.png\"`@");

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_eq!(asset.evaluated_path(), None, "no scope means no evaluation");
    assert_eq!(
        asset.resolved_path(),
        None,
        "an unevaluated expression is not a file name"
    );
    assert!(
        expression_error_sites(&stage).is_empty(),
        "no scope means no diagnostic"
    );
}

/// A timed read reaches the fallback through the same anchoring as an untimed
/// one, so `AttributeQuery` and `Attribute` agree.
#[test]
fn fallback_asset_timed_read() {
    let (_dir, stage) = located_widget("@./tex.png@");
    let attribute = stage.attribute("/W.inputs:file").expect("attribute");

    let untimed = asset_at(&stage, "/W.inputs:file");
    let timed = usd::AttributeQuery::new(&attribute)
        .get_at::<sdf::AssetPath>(usd::TimeCode::from(0.0))
        .expect("read")
        .expect("asset value");

    assert_eq!(untimed.resolved_path(), timed.resolved_path());
    assert!(
        untimed.resolved_path().is_some(),
        "the located schema anchors both reads"
    );
}

/// A composed property anchors on the contributor that authored its `default`:
/// here the class prim's own override does, so the override's family wins over
/// the API schema it composes with.
#[test]
fn composed_default_from_override() {
    let (_dir, stage) = composed_widget("asset inputs:file = @./core.png@");

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_eq!(asset.as_str(), "./core.png", "the override supplies the value");
    assert_resolved_under(
        &asset,
        "/core/core.png",
        "the family whose override authored the default",
    );
}

/// The other direction: the class prim overrides the declaration but authors no
/// `default`, so the value — and therefore the anchor — comes from the weaker
/// API schema's own family.
#[test]
fn composed_default_from_weaker() {
    let (_dir, stage) = composed_widget("asset inputs:file");

    let asset = asset_at(&stage, "/W.inputs:file");
    assert_eq!(asset.as_str(), "./ext.png", "the API schema supplies the value");
    assert_resolved_under(&asset, "/ext/ext.png", "the family that authored the default");
}

/// The parity boundary: only the fallback *value* is anchored. The same schema
/// declaration read as metadata comes back exactly as authored, as it does in
/// C++, where a fallback metadatum is taken straight off the prim definition.
#[test]
fn schema_metadatum_stays_unanchored() {
    let (_dir, stage) = located_widget("@./tex.png@");
    let attribute = stage.attribute("/W.inputs:file").expect("attribute");

    assert!(
        asset_at(&stage, "/W.inputs:file").resolved_path().is_some(),
        "the value read is anchored",
    );

    let declared = attribute
        .metadata::<vt::Value>("default")
        .expect("read metadata")
        .expect("the schema declares a default")
        .try_as_asset_path()
        .expect("the declaration is asset-typed");
    assert_eq!(
        declared.resolved_path(),
        None,
        "a schema value read as metadata is not anchored"
    );
}

/// An `expressionVariables` edit re-points a value-time `${VAR}` in an `asset`
/// value without touching the prim that composes it, so no dependency record
/// names it — the asset-path channel is what carries it. A warmed query holds
/// the value it already resolved, so that channel has to restale the same
/// subtrees it reports, or the query keeps replaying the old asset.
///
/// The read must be timed: the untimed one goes through the attribute and
/// resolves live, so it would pass whatever the memo held.
#[test]
fn expr_edit_restales_asset() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("a.png"), b"a").expect("write asset");
    fs::write(dir.path().join("b.png"), b"b").expect("write asset");
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "(\n    expressionVariables = { string WHICH = \"a\" }\n)\n",
            "def Material \"M\"\n{\n",
            "    asset inputs:file = @`\"./${WHICH}.png\"`@\n",
            "}\n",
        ),
    );
    let query = stage.attribute_query("/M.inputs:file").expect("query");
    let at_zero = usd::TimeCode::from(0.0);
    assert_eq!(
        query
            .get_at::<sdf::AssetPath>(at_zero)
            .expect("query read")
            .expect("asset value")
            .evaluated_path(),
        Some("./a.png"),
    );

    stage
        .set_expression_variables(HashMap::from([(
            "WHICH".to_string(),
            vt::Value::String("b".to_string()),
        )]))
        .expect("author expression variables");

    assert_eq!(
        query
            .get_at::<sdf::AssetPath>(at_zero)
            .expect("query read")
            .expect("asset value")
            .evaluated_path(),
        Some("./b.png"),
        "the warmed query must re-resolve the expression the edit re-pointed",
    );
}

/// Creates `scene/` and `library/lib/` under `dir` and writes `root` as
/// `scene/root.usda`, returning both directories. The library's layers are
/// the test's to write; [`open_with_search_paths`] then opens the root.
fn search_path_dirs(dir: &tempfile::TempDir, root: &str) -> (PathBuf, PathBuf) {
    let scene = dir.path().join("scene");
    let library = dir.path().join("library");
    fs::create_dir_all(&scene).expect("scene dir");
    fs::create_dir_all(library.join("lib")).expect("library dir");
    fs::write(scene.join("root.usda"), root).expect("write root");
    (scene, library)
}

/// Opens `scene/root.usda` with `search_paths` as the resolver's search
/// directories, in order.
fn open_with_search_paths(scene: &Path, search_paths: &[&Path]) -> Stage {
    Stage::builder()
        .resolver(ar::DefaultResolver::with_search_paths(search_paths.iter().copied()))
        .open(scene.join("root.usda").to_str().unwrap())
        .expect("open stage")
}

/// The composed `double` at `path`, `None` when nothing authors it.
fn double_at(stage: &Stage, path: &str) -> Option<f64> {
    stage.attribute(path).expect("attribute").get::<f64>().expect("read")
}

const SUBLAYER_ROOT: &str = "#usda 1.0\n(\n    subLayers = [@lib/sub.usda@]\n)\nover \"P\"\n{\n    double x = 2\n}\n";
const SUBLAYER: &str = "#usda 1.0\ndef \"P\"\n{\n    double x = 1\n    double y = 3\n}\n";
const LATE: &str = "#usda 1.0\ndef \"L\" {\n    custom double z = 5\n}\n";

/// A sublayer authored as a search path (`@lib/sub.usda@`, no `./`) that is
/// not beside the root layer resolves through the resolver's search
/// directories, the way C++ `ArDefaultResolver` finds `@usd/schema.usda@` next
/// to any schema library that sublayers it. The sublayer's opinion composes and
/// the open reports no unresolved sublayer.
#[test]
fn sublayer_via_search_path() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (scene, library) = search_path_dirs(&dir, SUBLAYER_ROOT);
    fs::write(library.join("lib/sub.usda"), SUBLAYER).expect("write sublayer");
    let stage = open_with_search_paths(&scene, &[&library]);

    assert!(
        stage.composition_errors().is_empty(),
        "the search-path sublayer resolves: {:?}",
        stage.composition_errors()
    );
    assert_eq!(double_at(&stage, "/P.y"), Some(3.0), "authored in the sublayer");
    assert_eq!(
        double_at(&stage, "/P.x"),
        Some(2.0),
        "the root layer's opinion is stronger than its sublayer's"
    );
}

/// A root layer and a sublayer found through a search directory keep the
/// search path as their identifier, and `Stage::layer` finds each by that
/// identifier and by the real path it was read from.
#[test]
fn layer_by_real_path() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    let (_, library) = search_path_dirs(&dir, "");
    fs::write(library.join("lib/root.usda"), SUBLAYER_ROOT).expect("write root");
    fs::write(library.join("lib/sub.usda"), SUBLAYER).expect("write sublayer");
    let stage = Stage::builder()
        .resolver(ar::DefaultResolver::with_search_paths([library.as_path()]))
        .open("lib/root.usda")?;

    let root = stage.root_layer();
    for (identifier, layer) in [
        ("lib/root.usda", root.clone()),
        ("lib/sub.usda", stage.layer("lib/sub.usda")?.expect("sub")),
    ] {
        assert_eq!(layer.identifier(), identifier);
        let real = layer.resolved_path().expect("read from a file");
        assert_ne!(real, identifier, "the real path is another spelling");
        assert_eq!(stage.layer(real)?.as_ref(), Some(&layer), "{identifier} by real path");
    }
    Ok(())
}

/// A layer opened through a link to its file is a layer of its own, as C++
/// opens it: its sublayer anchors beside the link, not beside the link's
/// target.
#[cfg(unix)]
#[test]
fn link_own_layer() -> openusd::Result<()> {
    let dir = tempfile::tempdir().expect("tempdir");
    for (sub, z) in [("real", 1), ("linked", 2)] {
        fs::create_dir(dir.path().join(sub)).expect("create dir");
        fs::write(
            dir.path().join(sub).join("child.usda"),
            format!("#usda 1.0\ndef \"C\" {{\n    custom double z = {z}\n}}\n"),
        )
        .expect("write child");
    }
    let root = dir.path().join("real/root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@./child.usda@]\n)\n").expect("write root");
    let link = dir.path().join("linked/root.usda");
    symlink(&root, &link).expect("link");

    let real = Stage::open(root.to_str().unwrap())?;
    let linked = Stage::open(link.to_str().unwrap())?;
    assert_eq!(linked.root_layer().identifier(), link.to_str().unwrap());
    assert_eq!(double_at(&real, "/C.z"), Some(1.0));
    assert_eq!(double_at(&linked, "/C.z"), Some(2.0), "the sublayer beside the link");
    Ok(())
}

/// A reference and a payload authored as search paths open through the search
/// directories too: the arc's canonical identifier is the search path, and
/// the barrier opens it as is.
#[test]
fn arcs_via_search_path() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (scene, library) = search_path_dirs(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def \"P\" (\n    references = @lib/model.usda@</M>\n) {}\n",
            "def \"Q\" (\n    payload = @lib/model.usda@</M>\n) {}\n",
        ),
    );
    fs::write(
        library.join("lib/model.usda"),
        "#usda 1.0\ndef \"M\" {\n    custom double z = 5\n}\n",
    )
    .expect("write model");
    let stage = open_with_search_paths(&scene, &[&library]);

    assert_eq!(double_at(&stage, "/P.z"), Some(5.0), "the reference target loads");
    assert_eq!(double_at(&stage, "/Q.z"), Some(5.0), "the payload target loads");
    assert!(
        stage.composition_errors().is_empty(),
        "the search-path targets resolve: {:?}",
        stage.composition_errors()
    );
}

/// A layer found through a search directory is interned under the search path
/// it was authored as, and its resolved file is a second name for the same
/// layer: muting by either spelling drops its opinions, unmuting by either
/// restores them, and the two spellings share one muted entry.
#[test]
fn mute_by_either_spelling() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (scene, library) = search_path_dirs(&dir, SUBLAYER_ROOT);
    let sub = library.join("lib/sub.usda");
    fs::write(&sub, SUBLAYER).expect("write sublayer");
    let stage = open_with_search_paths(&scene, &[&library]);
    let real_path = sub.to_string_lossy().into_owned();

    assert_eq!(double_at(&stage, "/P.y"), Some(3.0));
    assert!(
        stage.layer_identifiers().iter().any(|id| id == "lib/sub.usda"),
        "the sublayer keeps its search-path identifier: {:?}",
        stage.layer_identifiers()
    );

    stage.mute_layer(real_path.clone());
    assert_eq!(double_at(&stage, "/P.y"), None, "muted by its real path");
    assert!(stage.is_layer_muted(&real_path));
    assert!(stage.is_layer_muted("lib/sub.usda"), "the identifier reads muted too");
    stage.unmute_layer(&real_path);
    assert_eq!(double_at(&stage, "/P.y"), Some(3.0), "unmuted by the same spelling");

    stage.mute_layer("lib/sub.usda");
    assert_eq!(double_at(&stage, "/P.y"), None, "muted by its identifier");
    assert!(stage.is_layer_muted(&real_path), "the real path reads muted too");
    stage.unmute_layer("lib/sub.usda");
    assert_eq!(double_at(&stage, "/P.y"), Some(3.0));

    stage.mute_layer(real_path.clone());
    stage.unmute_layer("lib/sub.usda");
    assert_eq!(
        double_at(&stage, "/P.y"),
        Some(3.0),
        "muted by real path, unmuted by identifier"
    );
    assert!(!stage.is_layer_muted(&real_path));
    assert!(stage.muted_layers().is_empty());

    stage.mute_layer("lib/sub.usda");
    stage.unmute_layer(&real_path);
    assert_eq!(
        double_at(&stage, "/P.y"),
        Some(3.0),
        "muted by identifier, unmuted by real path"
    );
    assert!(!stage.is_layer_muted("lib/sub.usda"));

    stage.mute_layer("lib/sub.usda");
    stage.mute_layer(real_path.clone());
    assert_eq!(
        stage.muted_layers(),
        vec!["lib/sub.usda".to_string()],
        "one layer, one muted entry"
    );
    stage.unmute_layer(&real_path);
    assert_eq!(
        double_at(&stage, "/P.y"),
        Some(3.0),
        "a single unmute clears both spellings"
    );
    assert!(stage.muted_layers().is_empty());
}

/// A search-path sublayer missing at open keeps its bare identifier, so a
/// later rebuild — here the mute of an unrelated layer — re-resolves it through
/// the search directories and loads the file that has since appeared there,
/// away from the root.
#[test]
fn search_path_appears_later() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (scene, library) = search_path_dirs(
        &dir,
        "#usda 1.0\n(\n    subLayers = [@other.usda@, @lib/late.usda@]\n)\ndef \"W\" {}\n",
    );
    fs::write(scene.join("other.usda"), "#usda 1.0\ndef \"O\" {}\n").expect("write other");
    let stage = open_with_search_paths(&scene, &[&library]);
    let unresolved = |stage: &Stage| {
        stage
            .composition_errors()
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path == "lib/late.usda"))
    };
    assert!(unresolved(&stage), "the missing sublayer is reported at open");

    fs::write(library.join("lib/late.usda"), LATE).expect("write late");
    stage.mute_layer("other.usda");
    assert_eq!(
        double_at(&stage, "/L.z"),
        Some(5.0),
        "the rebuild re-resolves the search path and loads the appeared file"
    );
    assert!(
        !unresolved(&stage),
        "the healed diagnostic drops: {:?}",
        stage.composition_errors()
    );
}

/// Two identifiers that resolve to one file intern one layer (C++
/// `Sdf_LayerRegistry` collides on real path): the root's file-relative
/// `./lib/sub.usda` and a search path `lib/sub.usda` in a library layer, found
/// through the scene directory, are the same layer and compose once.
#[test]
fn shared_file_one_layer() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (scene, library) = search_path_dirs(
        &dir,
        "#usda 1.0\n(\n    subLayers = [@./lib/sub.usda@, @mid.usda@]\n)\ndef \"P\" {}\n",
    );
    fs::create_dir_all(scene.join("lib")).expect("scene lib dir");
    fs::write(
        scene.join("lib/sub.usda"),
        "#usda 1.0\nover \"P\"\n{\n    double y = 3\n}\n",
    )
    .expect("write sub");
    fs::write(
        library.join("mid.usda"),
        "#usda 1.0\n(\n    subLayers = [@lib/sub.usda@]\n)\nover \"P\"\n{\n    double x = 1\n}\n",
    )
    .expect("write mid");
    let stage = open_with_search_paths(&scene, &[&library, &scene]);

    assert!(
        stage.composition_errors().is_empty(),
        "every entry resolves: {:?}",
        stage.composition_errors()
    );
    let subs = stage
        .layer_identifiers()
        .into_iter()
        .filter(|id| id.ends_with("sub.usda"))
        .collect::<Vec<_>>();
    assert_eq!(subs.len(), 1, "one file, one layer: {subs:?}");
    assert_eq!(double_at(&stage, "/P.y"), Some(3.0));
    assert_eq!(double_at(&stage, "/P.x"), Some(1.0));
}

/// A scene directory holding a texture, a sublayer and a model, each in a
/// directory of its own, for layers that author paths to them in either
/// separator.
fn separator_dir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    for sub in ["textures", "sub", "models"] {
        fs::create_dir(dir.path().join(sub)).expect("create dir");
    }
    fs::write(dir.path().join("textures/stone.png"), b"png").expect("write texture");
    fs::write(dir.path().join("sub/layer.usda"), SUBLAYER).expect("write sublayer");
    fs::write(
        dir.path().join("models/model.usda"),
        "#usda 1.0\ndef \"M\" {\n    custom double z = 5\n}\n",
    )
    .expect("write model");
    dir
}

/// An asset attribute authored with `\` separators resolves to the file its
/// `/` spelling names, on every host, and keeps its authored spelling.
#[test]
fn backslash_asset_attribute() {
    let dir = separator_dir();
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def \"A\" {\n",
            "    asset back = @textures\\stone.png@\n",
            "    asset forward = @textures/stone.png@\n",
            "    asset dot = @.\\textures\\stone.png@\n",
            "}\n",
        ),
    );

    let forward = asset_at(&stage, "/A.forward");
    assert_resolved_under(&forward, "textures/stone.png", "the scene directory");
    for attribute in ["/A.back", "/A.dot"] {
        let asset = asset_at(&stage, attribute);
        assert_eq!(asset.resolved_path(), forward.resolved_path(), "{attribute}");
    }
    assert_eq!(
        asset_at(&stage, "/A.back").asset_path(),
        r"textures\stone.png",
        "the authored value keeps its spelling"
    );
}

/// A sublayer authored with `\` separators composes as its `/` spelling
/// does.
#[test]
fn backslash_sublayer() {
    for entry in [r"sub\layer.usda", "sub/layer.usda", r".\sub\layer.usda"] {
        let dir = separator_dir();
        let stage = open_scene(&dir, &format!("#usda 1.0\n(\n    subLayers = [@{entry}@]\n)\n"));
        assert!(
            stage.composition_errors().is_empty(),
            "{entry} resolves: {:?}",
            stage.composition_errors()
        );
        assert_eq!(double_at(&stage, "/P.y"), Some(3.0), "{entry}");
    }
}

/// A reference and a payload authored with `\` separators load their
/// target, and every spelling of one file is one layer of the stage.
#[test]
fn backslash_arcs_share_layer() {
    let dir = separator_dir();
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def \"Back\" (\n    references = @models\\model.usda@</M>\n) {}\n",
            "def \"Forward\" (\n    references = @models/model.usda@</M>\n) {}\n",
            "def \"Payload\" (\n    payload = @models\\model.usda@</M>\n) {}\n",
        ),
    );

    for prim in ["/Back.z", "/Forward.z", "/Payload.z"] {
        assert_eq!(double_at(&stage, prim), Some(5.0), "{prim}");
    }
    assert!(
        stage.composition_errors().is_empty(),
        "every target resolves: {:?}",
        stage.composition_errors()
    );
    let models = stage
        .layer_identifiers()
        .into_iter()
        .filter(|id| id.ends_with("model.usda"))
        .collect::<Vec<_>>();
    assert_eq!(models.len(), 1, "one file, one layer: {models:?}");
}

/// Inside a package, and naming one from outside, a `\`-separated path
/// reaches the entry its `/` spelling names.
#[test]
fn backslash_packaged_asset() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir(dir.path().join("packages")).expect("create dir");
    {
        let mut writer = ArchiveWriter::create(dir.path().join("packages/model.usdz")).expect("create archive");
        writer
            .add_layer(
                "root.usda",
                b"#usda 1.0\ndef \"M\" {\n    asset tex = @tex\\stone.png@\n}\n",
            )
            .expect("add root");
        writer.add_layer("tex/stone.png", b"png").expect("add texture");
        writer.finish().expect("finish archive");
    }
    let stage = open_scene(
        &dir,
        concat!(
            "#usda 1.0\n",
            "def \"Ref\" (\n    references = @packages\\model.usdz@</M>\n) {}\n",
            "def \"A\" {\n    asset tex = @packages\\model.usdz[tex\\stone.png]@\n}\n",
        ),
    );

    for attribute in ["/Ref.tex", "/A.tex"] {
        let asset = asset_at(&stage, attribute);
        assert_resolved_under(&asset, "packages/model.usdz[tex/stone.png]", attribute);
    }
}

/// A custom resolver receives every asset path as authored: nothing ahead
/// of it rewrites a separator or collapses the `//` of a URI.
#[test]
fn custom_resolver_path_verbatim() {
    let scene = concat!(
        "#usda 1.0\n",
        "def \"A\" {\n",
        "    asset uri = @http://host/tex.png@\n",
        "    asset back = @tex\\stone.png@\n",
        "    asset dot = @./a/./b.png@\n",
        "}\n",
    );
    let stage = Stage::builder()
        .resolver(EchoAnchorResolver(scene.as_bytes().to_vec()))
        .open("vault://scene.usda")
        .expect("open stage");

    for (attribute, authored) in [
        ("/A.uri", "http://host/tex.png"),
        ("/A.back", r"tex\stone.png"),
        ("/A.dot", "./a/./b.png"),
    ] {
        assert_eq!(
            asset_at(&stage, attribute).resolved_path(),
            Some(format!("vault://scene.usda|{authored}").as_str()),
            "{attribute}"
        );
    }
}

/// A layer opened through another resolver under `identifier`.
fn foreign_layer(identifier: &str) -> sdf::Layer {
    sdf::Layer::open_with(EchoAnchorResolver(SUBLAYER.as_bytes().to_vec()), identifier).expect("the layer opens")
}

/// A layer joins a stage under an identifier the stage's resolver spells
/// the same way, whichever resolver opened it.
#[test]
fn insert_layer_compatible_identifier() {
    let stage = Stage::builder().in_memory("root.usda").expect("stage");
    let root = stage.root_layer().identifier().to_string();

    stage
        .insert_layer(&root, 0, foreign_layer("lib/sub.usda"), sdf::LayerOffset::IDENTITY)
        .expect("a canonical identifier joins");
    stage
        .insert_layer(&root, 0, sdf::Layer::new_anonymous("extra"), sdf::LayerOffset::IDENTITY)
        .expect("an anonymous identifier joins");
    assert_eq!(double_at(&stage, "/P.y"), Some(3.0));
    assert_eq!(stage.sub_layers(&root).len(), 3, "the root and both sublayers");
}

/// A layer whose identifier the stage's resolver spells another way is
/// refused with both spellings, and the stage is left as it was.
#[test]
fn insert_layer_incompatible_identifier() {
    let stage = Stage::builder().in_memory("root.usda").expect("stage");
    let root = stage.root_layer().identifier().to_string();

    for (identifier, canonical) in [
        ("scheme://x.usda", "scheme:/x.usda"),
        (r"sub\a.usda", "sub/a.usda"),
        ("./sub.usda", "sub.usda"),
    ] {
        let error = stage
            .insert_layer(&root, 0, foreign_layer(identifier), sdf::LayerOffset::IDENTITY)
            .expect_err("a non-canonical identifier is refused");
        assert!(
            matches!(
                &error,
                usd::StageAuthoringError::Registry(sdf::LayerError::Misnamed { identifier: found, named })
                    if found == identifier && named == canonical
            ),
            "{identifier}: {error}"
        );
    }
    let authored = stage
        .root_layer()
        .borrow()
        .pseudo_root()
        .and_then(|root| root.sublayers());
    assert!(authored.unwrap_or_default().is_empty(), "nothing was authored");
    assert_eq!(stage.layer_count(), 1, "nothing joined the stage");
    assert_eq!(double_at(&stage, "/P.y"), None);
}

/// A scheme resolver that serves the files it holds at `mem://` locations
/// and knows nothing of local files or packages: a relative path is anchored
/// beside the `mem://` layer that authors it, and any other path is left as
/// written.
struct Mem {
    files: HashMap<String, Vec<u8>>,
    schemes: &'static [&'static str],
    /// The location each logical identifier is stored at.
    aliases: HashMap<String, String>,
}

impl Mem {
    /// A resolver over `files`, by `mem://` location, declaring `mem`.
    fn new(files: impl IntoIterator<Item = (&'static str, Vec<u8>)>) -> Self {
        let files = files
            .into_iter()
            .map(|(path, bytes)| (path.to_owned(), bytes))
            .collect();
        Self {
            files,
            schemes: &["mem"],
            aliases: HashMap::new(),
        }
    }

    /// `path` with its scheme spelled `mem`, if it opens with one.
    fn canonical(path: &str) -> Option<String> {
        let (scheme, rest) = path.split_once("://")?;
        scheme.eq_ignore_ascii_case("mem").then(|| format!("mem://{rest}"))
    }
}

impl ar::Resolver for Mem {
    fn create_identifier(
        &self,
        asset_path: &str,
        anchor: Option<&ar::ResolvedPath>,
        _context: &ar::ResolverContext,
    ) -> String {
        if let Some(canonical) = Mem::canonical(asset_path) {
            return canonical;
        }
        if self.is_uri(asset_path) {
            return asset_path.to_owned();
        }
        match anchor.map(ar::ResolvedPath::as_str).and_then(Mem::canonical) {
            Some(anchor) if !Path::new(asset_path).is_absolute() => {
                let mut dir: Vec<&str> = anchor.rsplit_once('/').map_or("", |(dir, _)| dir).split('/').collect();
                for part in asset_path.split('/') {
                    match part {
                        "." => {}
                        ".." => {
                            dir.pop();
                        }
                        other => dir.push(other),
                    }
                }
                dir.join("/")
            }
            _ => asset_path.to_owned(),
        }
    }

    fn resolve(&self, asset_path: &str, _context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        let stored = self.aliases.get(asset_path).map_or(asset_path, String::as_str);
        self.files.contains_key(stored).then(|| ar::ResolvedPath::new(stored))
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
        Some(ar::ResolvedPath::new(asset_path))
    }

    fn open_asset(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
        let bytes = self.files.get(resolved_path.as_str()).ok_or(io::ErrorKind::NotFound)?;
        Ok(Box::new(io::Cursor::new(bytes.clone())))
    }

    fn uri_schemes(&self) -> &[&str] {
        self.schemes
    }

    /// The extension up to the query a location may carry.
    fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        let path = asset_path.split_once('?').map_or(asset_path, |(path, _)| path);
        Cow::Borrowed(
            Path::new(path)
                .extension()
                .and_then(|extension| extension.to_str())
                .unwrap_or_default(),
        )
    }

    fn modification_timestamp(&self, _asset_path: &str, _resolved_path: &ar::ResolvedPath) -> Option<SystemTime> {
        Some(SystemTime::UNIX_EPOCH)
    }

    fn identity(&self) -> String {
        "mem".to_owned()
    }

    fn open_asset_for_write(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
        Err(io::ErrorKind::Unsupported.into())
    }
}

/// The bytes of a usdz package holding `entries`, in order.
fn usdz(entries: &[(&str, &[u8])]) -> Vec<u8> {
    let mut writer = ArchiveWriter::new(io::Cursor::new(Vec::new()));
    for (name, bytes) in entries {
        writer.add_layer(name, bytes).expect("add an entry");
    }
    writer.finish().expect("finish the package").into_inner()
}

/// A stage on `mem://shots/root.usda`, which sublayers `./layout.usda` on the
/// scheme and references the local `model.usda` in `dir` by absolute path.
fn mixed_stage(dir: &Path) -> openusd::Result<Stage> {
    let model = dir.join("model.usda");
    fs::write(&model, "#usda 1.0\ndef \"Model\" {\n    def \"Mesh\" {}\n}\n")?;
    let root = format!(
        "#usda 1.0\n(\n    subLayers = [@./layout.usda@]\n)\ndef \"Shot\" (\n    references = @{}@</Model>\n)\n{{\n}}\n",
        model.display().to_string().replace('\\', "/")
    );
    let mem = Mem::new([
        ("mem://shots/root.usda", root.into_bytes()),
        ("mem://shots/layout.usda", b"#usda 1.0\ndef \"Layout\" {}\n".to_vec()),
    ]);
    Stage::builder().uri_resolver(mem).open("mem://shots/root.usda")
}

/// A stage on a scheme root composes the layer a `./` path authored in it
/// names on the scheme, and a local file it names by absolute path, through
/// the primary resolver.
#[test]
fn scheme_root_composes() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = mixed_stage(dir.path())?;
    assert!(stage.prim("/Layout")?.is_valid()?, "the scheme sublayer composes");
    assert!(stage.prim("/Shot/Mesh")?.is_valid()?, "the local reference composes");
    Ok(())
}

/// A local layer composes a layer it names on the scheme, the scheme matched
/// case-insensitively.
#[test]
fn local_root_scheme_reference() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Shot\" (\n    references = @MEM://props/prop.usda@</Prop>\n)\n{\n}\n",
    )?;
    let mem = Mem::new([(
        "mem://props/prop.usda",
        b"#usda 1.0\ndef \"Prop\" {\n    def \"Leg\" {}\n}\n".to_vec(),
    )]);
    let stage = Stage::builder().uri_resolver(mem).open(root.to_str().unwrap())?;
    assert!(stage.prim("/Shot/Leg")?.is_valid()?);
    Ok(())
}

/// A package on the scheme, and one nested in it, is read through the stage:
/// the scheme resolver serves only the package file.
#[test]
fn scheme_package_composes() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let inner = usdz(&[("inner.usda", b"#usda 1.0\ndef \"Inner\" {\n    def \"Deep\" {}\n}\n")]);
    let outer = usdz(&[("root.usda", b"#usda 1.0\ndef \"Outer\" {}\n"), ("inner.usdz", &inner)]);
    let model = usdz(&[("model.usda", b"#usda 1.0\ndef \"Model\" {\n    def \"Mesh\" {}\n}\n")]);
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" (\n    references = @mem://pkg/model.usdz@</Model>\n)\n{\n}\n\
         def \"B\" (\n    references = @mem://pkg/outer.usdz[inner.usdz]@</Inner>\n)\n{\n}\n",
    )?;
    let mem = Mem::new([("mem://pkg/model.usdz", model), ("mem://pkg/outer.usdz", outer)]);
    let stage = Stage::builder().uri_resolver(mem).open(root.to_str().unwrap())?;
    assert!(stage.prim("/A/Mesh")?.is_valid()?, "the package's root layer composes");
    assert!(
        stage.prim("/B/Deep")?.is_valid()?,
        "the nested package's root layer composes"
    );
    assert!(
        stage.root_layer().identifier().ends_with("root.usda"),
        "the root stays local"
    );
    Ok(())
}

/// A reload asks the scheme resolver for a scheme layer's modification time:
/// a layer whose time is unchanged is not read again.
#[test]
fn scheme_reload_timestamp() -> openusd::Result<()> {
    let mem = Mem::new([("mem://shots/root.usda", b"#usda 1.0\ndef \"Shot\" {}\n".to_vec())]);
    let stage = Stage::builder().uri_resolver(mem).open("mem://shots/root.usda")?;
    assert!(
        !stage.root_layer().reload(false)?,
        "an unchanged layer is not read again"
    );
    Ok(())
}

/// The dependencies of a scheme root are found through the scheme resolver
/// and the primary one alike.
#[test]
fn scheme_dependencies() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = mixed_stage(dir.path())?;
    let dependencies = usd_utils::all_dependencies(&stage, "mem://shots/root.usda")?;
    assert_eq!(dependencies.layers[0], "mem://shots/root.usda");
    assert!(
        dependencies
            .layers
            .iter()
            .any(|layer| layer == "mem://shots/layout.usda")
    );
    assert!(dependencies.layers.iter().any(|layer| layer.ends_with("model.usda")));
    assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
    Ok(())
}

/// A scheme resolver is refused when it declares no scheme, a scheme that is
/// not one, or one another declares.
#[test]
fn scheme_resolver_refused() {
    let refused = |builder: usd::StageBuilder| match builder.in_memory("refused") {
        Err(openusd::Error::Scheme(error)) => error,
        other => panic!("not refused: {:?}", other.map(|_| ())),
    };
    let declaring = |schemes: &'static [&'static str]| Mem {
        files: HashMap::new(),
        schemes,
        aliases: HashMap::new(),
    };
    assert_eq!(
        refused(Stage::builder().uri_resolver(declaring(&[]))),
        ar::SchemeError::NoScheme
    );
    assert_eq!(
        refused(Stage::builder().uri_resolver(declaring(&["1x"]))),
        ar::SchemeError::Invalid("1x".into())
    );
    assert_eq!(
        refused(Stage::builder().uri_resolver(declaring(&["s 3"]))),
        ar::SchemeError::Invalid("s 3".into())
    );
    assert_eq!(
        refused(
            Stage::builder()
                .uri_resolver(declaring(&["mem"]))
                .uri_resolver(declaring(&["MEM"]))
        ),
        ar::SchemeError::Duplicate("mem".into())
    );
}

/// A package a layer on the scheme names by a relative path is told a
/// package as the scheme's resolver reads its extension, so what it holds
/// is found too.
#[test]
fn scheme_relative_package() -> openusd::Result<()> {
    let package = usdz(&[
        (
            "root.usda",
            b"#usda 1.0
def \"Look\" {
    asset tex = @./tex.png@
}
",
        ),
        ("tex.png", b"png"),
    ]);
    let mem = Mem::new([
        (
            "mem://shots/root.usda",
            b"#usda 1.0
def \"Shot\" {
    asset look = @./pkg.usdz?rev=2@
}
"
            .to_vec(),
        ),
        ("mem://shots/pkg.usdz?rev=2", package),
    ]);
    let stage = Stage::builder().uri_resolver(mem).open("mem://shots/root.usda")?;
    let dependencies = usd_utils::all_dependencies(&stage, "mem://shots/root.usda")?;
    assert!(
        dependencies
            .layers
            .iter()
            .any(|layer| layer == "mem://shots/pkg.usdz?rev=2"),
        "{:?}",
        dependencies.layers
    );
    assert!(
        dependencies.assets.iter().any(|asset| asset.ends_with("[tex.png]")),
        "{:?}",
        dependencies.assets
    );
    assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
    Ok(())
}

/// A versioned root and the versioned sublayer it names relative to itself
/// are packaged under names ending in the extension the scheme's resolver
/// reads, the sublayer path rewritten to its entry, so the package composes
/// as the stage did.
#[test]
fn versioned_names_packaged() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let mem = Mem::new([
        (
            "mem://shots/root.usda?rev=2",
            b"#usda 1.0
(
    subLayers = [@./layout.usda?rev=2@]
)
"
            .to_vec(),
        ),
        (
            "mem://shots/layout.usda?rev=2",
            b"#usda 1.0
def \"Layout\" {}
"
            .to_vec(),
        ),
    ]);
    let stage = Stage::builder().uri_resolver(mem).open("mem://shots/root.usda?rev=2")?;
    assert!(stage.prim("/Layout")?.is_valid()?);
    let output = dir.path().join("out.usdz");
    let skipped = usd_utils::create_usdz_package(&stage, "mem://shots/root.usda?rev=2", &output, None)?;
    assert!(skipped.is_empty(), "{skipped:?}");
    let packaged = Stage::open(output.to_str().unwrap())?;
    assert!(
        packaged.prim("/Layout")?.is_valid()?,
        "the sublayer composes from the package"
    );
    Ok(())
}

/// A layer whose identifier has no extension is packaged under a name
/// ending in the extension of the location its resolver stores it at, so
/// the package composes as the stage did.
#[test]
fn alias_extension_packaged() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut mem = Mem::new([
        (
            "mem://shots/root.usda",
            b"#usda 1.0\ndef \"Shot\" (\n    references = @mem://catalog/chair@</Chair>\n)\n{\n}\n".to_vec(),
        ),
        (
            "mem://storage/chair.usda",
            b"#usda 1.0\ndef \"Chair\" {\n    def \"Seat\" {}\n}\n".to_vec(),
        ),
    ]);
    mem.aliases
        .insert("mem://catalog/chair".into(), "mem://storage/chair.usda".into());
    let stage = Stage::builder().uri_resolver(mem).open("mem://shots/root.usda")?;
    assert!(stage.prim("/Shot/Seat")?.is_valid()?);
    let output = dir.path().join("out.usdz");
    usd_utils::create_usdz_package(&stage, "mem://shots/root.usda", &output, None)?;
    let packaged = Stage::open(output.to_str().unwrap())?;
    assert!(
        packaged.prim("/Shot/Seat")?.is_valid()?,
        "the chair composes from the package"
    );
    Ok(())
}

/// An edit the stage holds in a package whose identifier names another
/// stored location is packaged with it.
#[test]
fn aliased_package_edit() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let model = usdz(&[("root.usda", b"#usda 1.0\ndef \"Model\" {}\n")]);
    let mut mem = Mem::new([
        (
            "mem://shots/root.usda",
            b"#usda 1.0\ndef \"Shot\" (\n    references = @mem://catalog/model.usdz@</Model>\n)\n{\n}\n".to_vec(),
        ),
        ("mem://storage/v1.usdz", model),
    ]);
    mem.aliases
        .insert("mem://catalog/model.usdz".into(), "mem://storage/v1.usdz".into());
    let registry = sdf::LayerRegistry::with_uri_resolvers(Box::new(ar::DefaultResolver::new()), vec![Box::new(mem)])?;
    let stage = Stage::builder()
        .registry(registry.clone())
        .open("mem://shots/root.usda")?;
    assert!(stage.prim("/Shot")?.is_valid()?);
    let model = registry
        .find("mem://catalog/model.usdz", None)?
        .expect("the stage holds the package's root layer");
    model.edit(|edit| {
        sdf::PrimSpec::new(edit.data_mut(), "/Model/Edited", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    let output = dir.path().join("out.usdz");
    usd_utils::create_usdz_package(&stage, "mem://shots/root.usda", &output, None)?;
    let packaged = Stage::open(output.to_str().unwrap())?;
    assert!(packaged.prim("/Shot/Edited")?.is_valid()?, "the edit is packaged");
    Ok(())
}

/// A URI the primary resolver declares reaches it from a layer another
/// scheme resolver serves, not that resolver as a path beside the layer.
#[test]
fn primary_uri_from_scheme() -> openusd::Result<()> {
    let primary = Mem {
        files: HashMap::from([(
            "repo:chair.usda".to_owned(),
            b"#usda 1.0\ndef \"Chair\" {\n    def \"Seat\" {}\n}\n".to_vec(),
        )]),
        schemes: &["repo"],
        aliases: HashMap::new(),
    };
    let mem = Mem::new([(
        "mem://shots/root.usda",
        b"#usda 1.0\ndef \"Shot\" (\n    references = @repo:chair.usda@</Chair>\n)\n{\n}\n".to_vec(),
    )]);
    let stage = Stage::builder()
        .resolver(primary)
        .uri_resolver(mem)
        .open("mem://shots/root.usda")?;
    assert!(stage.prim("/Shot/Seat")?.is_valid()?);
    Ok(())
}

/// A one-letter scheme a resolver declares opens its `x://` paths.
#[test]
fn one_letter_scheme() -> openusd::Result<()> {
    let catalog = Mem {
        files: HashMap::from([(
            "x://catalog/model.usda".to_owned(),
            b"#usda 1.0\ndef \"Model\" {}\n".to_vec(),
        )]),
        schemes: &["x"],
        aliases: HashMap::new(),
    };
    let stage = Stage::builder().uri_resolver(catalog).open("x://catalog/model.usda")?;
    assert!(stage.prim("/Model")?.is_valid()?);
    Ok(())
}

/// A stage opened over a registry handed to the builder refuses scheme
/// resolvers, named before the registry or after it.
#[test]
fn uri_resolver_given_registry() {
    let shared = sdf::LayerRegistry::default();
    for builder in [
        Stage::builder().registry(shared.clone()).uri_resolver(Mem::new([])),
        Stage::builder().uri_resolver(Mem::new([])).registry(shared.clone()),
    ] {
        let refused = builder.in_memory("refused").map(|_| ());
        assert!(
            matches!(
                refused,
                Err(openusd::Error::StageBuilder(
                    usd::StageBuilderError::UriResolversOverRegistry
                ))
            ),
            "{refused:?}"
        );
    }
}

/// The `file` URI of the absolute host path `path`, spelled with `/`, a root
/// before a drive letter, and each byte outside the unreserved characters of
/// a segment escaped.
fn file_uri(path: &Path) -> String {
    let path = path.to_string_lossy().replace('\\', "/");
    let rooted = if path.starts_with('/') {
        path
    } else {
        format!("/{path}")
    };
    let mut uri = String::from("file://");
    for byte in rooted.bytes() {
        if byte.is_ascii_alphanumeric() || b"-._~/:".contains(&byte) {
            uri.push(char::from(byte));
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri
}

/// Writes `child.usda`, whose `/P` holds `/P/Disk`, and `root.usda`, whose
/// `/S` references it by its `file` URI and `/T` by a relative path, under
/// `dir`. Returns their paths.
fn file_uri_scene(dir: &Path) -> io::Result<(PathBuf, PathBuf)> {
    let child = dir.join("child.usda");
    fs::write(&child, "#usda 1.0\ndef \"P\" {\n    def \"Disk\" {}\n}\n")?;
    let root = dir.join("root.usda");
    fs::write(
        &root,
        format!(
            "#usda 1.0\ndef \"S\" (\n    references = @{}@</P>\n)\n{{\n}}\ndef \"T\" (\n    references = @./child.usda@</P>\n)\n{{\n}}\n",
            file_uri(&child)
        ),
    )?;
    Ok((child, root))
}

/// A stage opens at a `file` URI, and a reference spelled as one composes
/// the same layer its path names.
#[test]
fn file_uri_composes() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let (child, root) = file_uri_scene(dir.path())?;
    let registry = sdf::LayerRegistry::default();
    let stage = Stage::builder().registry(registry.clone()).open(file_uri(&root))?;
    assert!(stage.prim("/S/Disk")?.is_valid()?, "the URI reference composes");
    assert!(
        stage.prim("/T/Disk")?.is_valid()?,
        "a relative path anchors beside the root"
    );
    let by_uri = registry.find(file_uri(&child), None)?.expect("the URI names the layer");
    let by_path = registry
        .find(child.to_string_lossy(), None)?
        .expect("the path names the layer");
    assert_eq!(by_uri.borrow().identifier(), by_path.borrow().identifier());
    Ok(())
}

/// A stage opens into a package whose directory name holds brackets, at the
/// package's `file` URI and at its path: the package path ends at the `[`
/// matching the final `]`.
#[test]
fn package_bracket_dir() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let shot = dir.path().join("shot[1]");
    fs::create_dir(&shot)?;
    let package = shot.join("model.usdz");
    fs::write(
        &package,
        usdz(&[(
            "root.usda",
            b"#usda 1.0
def \"M\" {}
",
        )]),
    )?;
    for location in [file_uri(&package), package.to_string_lossy().into_owned()] {
        let stage = Stage::builder().open(format!("{location}[root.usda]"))?;
        assert!(stage.prim("/M")?.is_valid()?, "{location}");
    }
    Ok(())
}

/// A layer opened through a [`ar::FileResolver`] keeps its `file` URI, which
/// a stage over the default resolver names otherwise: the stage refuses it.
#[test]
fn file_uri_layer_misnamed() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let (_, root) = file_uri_scene(dir.path())?;
    let layer = sdf::Layer::open_with(ar::FileResolver::new(ar::DefaultResolver::new()), file_uri(&root))?;
    assert!(layer.identifier().starts_with("file:"), "{}", layer.identifier());
    let opened = Stage::builder().open_layer(layer);
    assert!(
        matches!(opened, Err(openusd::Error::Layer(sdf::LayerError::Misnamed { .. }))),
        "{:?}",
        opened.err()
    );
    Ok(())
}

/// A primary resolver of an asset catalog that knows every path, serving
/// each as a layer whose `/P` holds `Catalog`.
struct Catalog;

impl ar::Resolver for Catalog {
    fn create_identifier(
        &self,
        asset_path: &str,
        _anchor: Option<&ar::ResolvedPath>,
        _context: &ar::ResolverContext,
    ) -> String {
        asset_path.to_owned()
    }

    fn resolve(&self, asset_path: &str, _context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        Some(ar::ResolvedPath::new(asset_path))
    }

    fn resolve_for_new_asset(&self, _asset_path: &str) -> Option<ar::ResolvedPath> {
        None
    }

    fn open_asset(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
        let layer = b"#usda 1.0\ndef \"P\" {\n    def \"Catalog\" {}\n}\n".to_vec();
        Ok(Box::new(io::Cursor::new(layer)))
    }

    fn open_asset_for_write(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
        Err(io::ErrorKind::Unsupported.into())
    }
}

/// With a catalog as the primary resolver and the filesystem beside it, a
/// `file` URI stays with the filesystem through every open: the root, a
/// reference spelled as a URI and a relative one compose the files on disk,
/// though the catalog would answer for each of their paths.
#[test]
fn file_uri_keeps_owner() -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let (_, root) = file_uri_scene(dir.path())?;
    let stage = Stage::builder()
        .resolver(Catalog)
        .uri_resolver(ar::DefaultResolver::new())
        .open(file_uri(&root))?;
    for prim in ["/S/Disk", "/T/Disk"] {
        assert!(stage.prim(prim)?.is_valid()?, "{prim} composes from disk");
    }
    assert!(!stage.prim("/S/Catalog")?.is_valid()?, "the catalog answers for no URI");
    Ok(())
}

/// A primary resolver of assets kept in memory, by `store:` location, that
/// writes them too: an asset it opens for writing is stored at commit.
#[derive(Clone, Default)]
struct Store(Arc<Mutex<HashMap<String, Vec<u8>>>>);

/// An asset a [`Store`] writes: its bytes, stored at `location` at commit.
struct StoreWrite {
    store: Store,
    location: String,
    bytes: io::Cursor<Vec<u8>>,
}

impl io::Write for StoreWrite {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.bytes.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl io::Seek for StoreWrite {
    fn seek(&mut self, pos: io::SeekFrom) -> io::Result<u64> {
        self.bytes.seek(pos)
    }
}

impl ar::AssetWrite for StoreWrite {
    fn commit(self: Box<Self>) -> io::Result<()> {
        let mut files = self.store.0.lock().unwrap();
        files.insert(self.location, self.bytes.into_inner());
        Ok(())
    }
}

impl Store {
    fn get(&self, location: &str) -> Option<Vec<u8>> {
        self.0.lock().unwrap().get(location).cloned()
    }
}

impl ar::Resolver for Store {
    fn create_identifier(
        &self,
        asset_path: &str,
        _anchor: Option<&ar::ResolvedPath>,
        _context: &ar::ResolverContext,
    ) -> String {
        asset_path.to_owned()
    }

    fn resolve(&self, asset_path: &str, _context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        self.0
            .lock()
            .unwrap()
            .contains_key(asset_path)
            .then(|| ar::ResolvedPath::new(asset_path))
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
        asset_path
            .starts_with("store:")
            .then(|| ar::ResolvedPath::new(asset_path))
    }

    fn open_asset(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
        let bytes = self.get(resolved_path.as_str()).ok_or(io::ErrorKind::NotFound)?;
        Ok(Box::new(io::Cursor::new(bytes)))
    }

    fn open_asset_for_write(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
        if !resolved_path.as_str().starts_with("store:") {
            return Err(io::ErrorKind::Unsupported.into());
        }
        Ok(Box::new(StoreWrite {
            store: self.clone(),
            location: resolved_path.as_str().to_owned(),
            bytes: io::Cursor::new(Vec::new()),
        }))
    }
}

/// A layer read through a resolver that writes its own assets is saved and
/// exported through it, and a plain path is that resolver's to place.
#[test]
fn save_through_resolver() -> openusd::Result<()> {
    let store = Store::default();
    store.0.lock().unwrap().insert(
        "store:/root.usda".to_owned(),
        b"#usda 1.0\ndef \"A\" {\n    int probe = 1\n}\n".to_vec(),
    );
    let mut layer = sdf::Layer::open_with(store.clone(), "store:/root.usda")?;
    let probe = sdf::path("/A.probe")?;
    layer.edit(|edit| {
        edit.data_mut()
            .set_field(&probe, sdf::FieldKey::Default.as_str(), vt::Value::Int(42));
        Ok(())
    })?;
    layer.save()?;
    let saved = String::from_utf8(store.get("store:/root.usda").unwrap()).unwrap();
    assert!(saved.contains("int probe = 42"), "{saved}");

    layer.export("store:/copy.usda")?;
    assert_eq!(store.get("store:/copy.usda"), store.get("store:/root.usda"));
    let dir = tempfile::tempdir()?;
    let plain = dir.path().join("copy.usda");
    assert!(
        layer.export(plain.to_string_lossy()).is_err(),
        "the store gives a plain path no location"
    );
    assert!(!plain.exists());
    Ok(())
}

/// A [`Store`] whose resolve of one location panics while armed.
struct Trap {
    store: Store,
    location: &'static str,
    armed: Arc<AtomicBool>,
}

impl ar::Resolver for Trap {
    fn create_identifier(
        &self,
        asset_path: &str,
        anchor: Option<&ar::ResolvedPath>,
        context: &ar::ResolverContext,
    ) -> String {
        self.store.create_identifier(asset_path, anchor, context)
    }

    fn resolve(&self, asset_path: &str, context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        assert!(
            asset_path != self.location || !self.armed.load(Ordering::Relaxed),
            "resolving {asset_path}"
        );
        self.store.resolve(asset_path, context)
    }

    fn create_default_context(&self) -> ar::ResolverContext {
        self.store.create_default_context()
    }

    fn create_default_context_for_asset(&self, asset_path: &str) -> ar::ResolverContext {
        self.store.create_default_context_for_asset(asset_path)
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
        self.store.resolve_for_new_asset(asset_path)
    }

    fn open_asset(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
        self.store.open_asset(resolved_path)
    }

    fn open_asset_for_write(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
        self.store.open_asset_for_write(resolved_path)
    }
}

/// A stage opened on a registry after a load pass whose resolver panicked on
/// a sublayer of a referenced layer composes that layer as its asset then
/// stands. Under the `rayon` feature the stages open in a pool of two
/// threads, so the pass reads ahead whatever the host's thread count.
#[test]
fn read_ahead_forgotten_on_panic() -> openusd::Result<()> {
    #[cfg(feature = "rayon")]
    return rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap()
        .install(forgotten_on_panic);
    #[cfg(not(feature = "rayon"))]
    forgotten_on_panic()
}

/// The body of [`read_ahead_forgotten_on_panic`], run on the pool it picks.
fn forgotten_on_panic() -> openusd::Result<()> {
    let store = Store::default();
    let put = |location: &str, text: &str| {
        store
            .0
            .lock()
            .unwrap()
            .insert(location.to_owned(), text.as_bytes().to_vec());
    };
    put(
        "store:/root.usda",
        "#usda 1.0\ndef \"Shot\" (\n    references = @store:/model.usda@</Model>\n)\n{\n}\n",
    );
    put(
        "store:/model.usda",
        "#usda 1.0\n(\n    subLayers = [@store:/sub.usda@]\n)\ndef \"Model\" {\n    double x = 1\n}\n",
    );
    put("store:/sub.usda", "#usda 1.0\n");
    let armed = Arc::new(AtomicBool::new(true));
    let registry = sdf::LayerRegistry::new(Box::new(Trap {
        store: store.clone(),
        location: "store:/sub.usda",
        armed: armed.clone(),
    }));

    let unwound = panic::catch_unwind(AssertUnwindSafe(|| {
        let stage = Stage::builder().registry(registry.clone()).open("store:/root.usda")?;
        stage.attribute("/Shot.x")?.get::<f64>()
    }));
    assert!(unwound.is_err(), "the resolver panics on the sublayer");

    armed.store(false, Ordering::Relaxed);
    put("store:/model.usda", "#usda 1.0\ndef \"Model\" {\n    double x = 2\n}\n");
    let stage = Stage::builder().registry(registry).open("store:/root.usda")?;
    assert_eq!(double_at(&stage, "/Shot.x"), Some(2.0));
    Ok(())
}
