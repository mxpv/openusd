//! Integration tests for `usd::Stage` exercised purely through its public
//! API: opening composed stages, querying composition results, value
//! resolution, prim/attribute/relationship handles, instancing, value
//! clips, and stage-tier authoring.

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::fs;
use std::io;
use std::path::Path as FsPath;
use std::rc::Rc;
use std::slice;
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};

use openusd::Result;
use openusd::ar::Resolver as _;
use openusd::sdf::usdz::ArchiveWriter;
use openusd::usd::{
    CommittedChange, EditTarget, EditTargetArc, InitialLoadSet, LoadPolicy, ObjectsChanged, PrimPredicate, PrimStatus,
    Property, Stage, StageAuthoringError, StagePopulationMask, StageSink,
};
use openusd::{ar, gf, kind, pcp, sdf, tf, usd, vt};

/// A [`StageSink`] for tests: holds optional closures for the composed-change and
/// lifecycle hooks a test cares about, recording into shared state it inspects
/// afterward. An [`ObjectsChanged`] reaches the closure of its cause.
#[derive(Default)]
#[allow(clippy::type_complexity)]
struct RecordingSink {
    after: Option<Box<dyn Fn(&Stage, &CommittedChange<'_>)>>,
    /// What a committed transaction changed ([`usd::Cause::Commit`]).
    objects: Option<Box<dyn Fn(&Stage, &ObjectsChanged<'_>)>>,
    edit_target: Option<Box<dyn Fn(&Stage)>>,
    /// A mute or unmute itself.
    muting: Option<Box<dyn Fn(&Stage, &str, bool)>>,
    /// What a mute or unmute recomposed.
    mute_objects: Option<Box<dyn Fn(&Stage, &Resynced)>>,
    load_rules: Option<Box<dyn Fn(&Stage, &Resynced)>>,
    loads_retried: Option<Box<dyn Fn(&Stage, &Resynced)>>,
    /// What settling or reads found, or an interpolation change resynced.
    recomposed: Option<Box<dyn Fn(&Stage, &Resynced)>>,
    /// The prototypes reads discovered, of a notice naming any.
    discovered: Option<Box<dyn Fn(&Stage, &[sdf::Path])>>,
    /// Whether the sink asks for every prototype a resync covers.
    complete: bool,
}

/// The structural rows of an [`ObjectsChanged`]: each subtree, and each
/// prim whose load rule alone changed, and the notice's flat path sets.
#[derive(Debug, Default)]
struct Resynced {
    subtrees: Vec<sdf::Path>,
    ruled: Vec<sdf::Path>,
    /// The notice's `resynced` paths.
    flat_resynced: Vec<sdf::Path>,
    /// The notice's `changed_info_only` paths.
    flat_info: Vec<sdf::Path>,
}

impl Resynced {
    fn of(change: &ObjectsChanged<'_>) -> Self {
        let mut resynced = Self {
            flat_resynced: change.resynced.to_vec(),
            flat_info: change.changed_info_only.to_vec(),
            ..Self::default()
        };
        for row in change.objects.iter() {
            match row.coverage() {
                Some(usd::ObjectCoverage::SubtreeResync) => resynced.subtrees.push(row.path().clone()),
                Some(usd::ObjectCoverage::LoadRule) => resynced.ruled.push(row.path().clone()),
                _ => {}
            }
        }
        resynced
    }
}

impl StageSink for RecordingSink {
    fn interests(&self) -> usd::Interests {
        match self.complete {
            true => usd::Interests::all(),
            false => usd::Interests::default(),
        }
    }
    fn after_commit(&self, stage: &Stage, change: &CommittedChange<'_>) {
        if let Some(f) = &self.after {
            f(stage, change);
        }
    }
    fn edit_target_changed(&self, stage: &Stage) {
        if let Some(f) = &self.edit_target {
            f(stage);
        }
    }
    fn layer_muting_changed(&self, stage: &Stage, layer: &str, muted: bool) {
        if let Some(f) = &self.muting {
            f(stage, layer, muted);
        }
    }
    fn objects_changed(&self, stage: &Stage, change: &ObjectsChanged<'_>) {
        assert!(
            !(change.objects.is_empty() && change.discovered.is_empty()),
            "a {:?} notice names nothing",
            change.cause
        );
        let f = match change.cause {
            usd::Cause::Commit(_) => {
                if let Some(f) = &self.objects {
                    f(stage, change);
                }
                return;
            }
            usd::Cause::Mute { .. } => &self.mute_objects,
            usd::Cause::LoadRules => &self.load_rules,
            usd::Cause::LoadsRetried => &self.loads_retried,
            usd::Cause::Settlement(_) | usd::Cause::Found | usd::Cause::Interpolation => &self.recomposed,
        };
        if let Some(f) = f
            && !change.objects.is_empty()
        {
            f(stage, &Resynced::of(change));
        }
        if let Some(f) = &self.discovered
            && !change.discovered.is_empty()
        {
            f(stage, change.discovered);
        }
    }
}

/// An [`sdf::LayerSink`] for tests: optional closures for the layer-tier
/// pre-commit (with veto) and post-commit hooks.
#[allow(clippy::type_complexity)]
#[derive(Default)]
struct RecordingLayerSink {
    before: Option<Box<dyn Fn(&sdf::PendingLayerChange<'_>) -> Result<(), sdf::sink::Error>>>,
    after: Option<Box<dyn Fn(&str, &sdf::ChangeList)>>,
}

impl sdf::LayerSink for RecordingLayerSink {
    fn before_commit(&self, change: &sdf::PendingLayerChange<'_>) -> Result<(), sdf::sink::Error> {
        match &self.before {
            Some(f) => f(change),
            None => Ok(()),
        }
    }
    fn after_commit(&self, change: &sdf::CommittedLayerChange<'_>) {
        if let Some(f) = &self.after {
            f(change.layer_identifier, change.change_list);
        }
    }
}

const VENDOR_COMPOSITION: &str = concat!(
    env!("CARGO_WORKSPACE_DIR"),
    "vendor/usd-wg-assets/test_assets/foundation/stage_composition"
);

fn manifest_dir() -> String {
    std::env::var("CARGO_MANIFEST_DIR").unwrap()
}

fn composition_path(relative: &str) -> String {
    format!("{VENDOR_COMPOSITION}/{relative}")
}

fn fixture_path(relative: &str) -> String {
    format!("{}/fixtures/{relative}", manifest_dir())
}

/// The head of a layer with the relocates `pairs`.
fn relocates(pairs: &str) -> String {
    format!("#usda 1.0\n(\n    relocates = {{ {pairs} }}\n)\n")
}

// Composed-scene query shims used throughout these tests: each routes
// through the handle that now owns the query so the assertions stay terse.
fn child_names(stage: &Stage, path: impl sdf::IntoPath) -> Result<Vec<String>> {
    Ok(stage.prim(path)?.child_names()?.into_iter().map(String::from).collect())
}

/// The child names of `path`, sorted.
fn sorted_child_names(stage: &Stage, path: impl sdf::IntoPath) -> Result<Vec<String>> {
    let mut names = child_names(stage, path)?;
    names.sort();
    Ok(names)
}

/// Writes `text` as the root layer of a stage in `dir` and opens it.
fn open_text(dir: &tempfile::TempDir, text: &str) -> Result<Stage> {
    let root = dir.path().join("root.usda");
    fs::write(&root, text)?;
    Stage::open(root.to_str().unwrap())
}

/// The relocates the root layer of `stage` authors, as `source: target`.
fn authored_relocates(stage: &Stage) -> Vec<String> {
    let pairs = stage.root_layer().relocates().expect("a live read");
    pairs.iter().map(|(from, to)| format!("{from}: {to}")).collect()
}

/// How many composition errors of `stage` report a prohibited relocation
/// source.
fn prohibited_sources(stage: &Stage) -> usize {
    stage
        .composition_errors()
        .iter()
        .filter(|error| matches!(error, pcp::CompositionDiagnostic::ProhibitedRelocationSource { .. }))
        .count()
}

fn prop_names(stage: &Stage, path: impl sdf::IntoPath) -> Result<Vec<String>> {
    Ok(stage
        .prim(path)?
        .property_names()?
        .into_iter()
        .map(String::from)
        .collect())
}

fn selections(stage: &Stage, path: impl sdf::IntoPath) -> Result<Vec<(String, String)>> {
    stage.prim(path)?.variant_sets().selections()
}

/// Edits an over at `path` in the layer `layer`.
fn edit_over(
    stage: &Stage,
    layer: &str,
    path: &str,
    f: impl FnOnce(&mut sdf::PrimSpecMut<'_>) -> Result<(), sdf::AuthoringError>,
) -> Result<()> {
    stage.edit_layer(layer, |e| {
        f(&mut sdf::PrimSpec::over(e.data_mut(), path)?)?;
        Ok(())
    })?;
    Ok(())
}

/// Removes the spec at `path` from the layer whose file is `leaf`, and returns
/// the paths that resynced.
fn removal_resyncs(stage: &Stage, leaf: &str, path: &str) -> Result<Vec<sdf::Path>> {
    let (notices, _sink) = capture_complete(stage);
    let path = sdf::path(path)?;
    stage.edit_layer(&identifier_by_leaf(stage, leaf), |edit| {
        assert!(edit.remove_spec(&path)?);
        Ok(())
    })?;
    let resynced = notices.borrow().resynced.clone();
    Ok(resynced)
}

/// The prototype of the instance at `path`.
fn prototype_of(stage: &Stage, path: &str) -> Result<sdf::Path> {
    Ok(stage.prim(path)?.prototype()?.expect("an instance"))
}

/// The selection of variant `sel` in the set `set`, as [`selections`] gives it.
fn selection(set: &str, sel: &str) -> (String, String) {
    (set.to_string(), sel.to_string())
}

fn connections(stage: &Stage, attr: &sdf::Path) -> Result<Vec<sdf::Path>> {
    stage.attribute(attr)?.connections()
}

fn rel_targets(stage: &Stage, rel: &sdf::Path) -> Result<Vec<sdf::Path>> {
    stage.relationship(rel)?.targets()
}

/// The targets of the relationship at `rel`, as text.
fn target_names(stage: &Stage, rel: &str) -> Result<Vec<String>> {
    let targets = stage.relationship(rel)?.targets()?;
    Ok(targets.iter().map(ToString::to_string).collect())
}

fn fwd_targets(stage: &Stage, rel: &sdf::Path) -> Result<Vec<sdf::Path>> {
    stage.relationship(rel)?.forwarded_targets()
}

/// Number of `UnresolvedSublayer` collection diagnostics the stage reports for
/// `asset_path` — the assertion the muted-diagnostic tests share.
fn unresolved_sublayer_count(stage: &Stage, asset_path: &str) -> usize {
    stage
        .composition_errors()
        .iter()
        .filter(
            |e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path: a, .. } if a == asset_path),
        )
        .count()
}

/// How many unresolved-layer errors the stage reports for `asset_path`.
fn unresolved_layer_count(stage: &Stage, asset_path: &str) -> usize {
    stage
        .composition_errors()
        .iter()
        .filter(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedLayer { asset_path: a, .. } if a == asset_path))
        .count()
}

/// Whether the stage reports an `UnresolvedSublayer` for `asset_path`.
fn reports_unresolved_sublayer(stage: &Stage, asset_path: &str) -> bool {
    unresolved_sublayer_count(stage, asset_path) > 0
}

/// Every path channel a stage publishes, accumulated across the notices one
/// edit or toggle produces.
#[derive(Default, Debug)]
struct Notices {
    resynced: Vec<sdf::Path>,
    changed_info_only: Vec<sdf::Path>,
    asset_paths_resynced: Vec<sdf::Path>,
    /// What a layer mute/unmute invalidated.
    muting: Vec<sdf::Path>,
    /// What a load-rules edit resynced, as subtrees.
    load_rules: Vec<sdf::Path>,
    /// The prims whose load rule alone a load-rules edit changed.
    load_rules_ruled: Vec<sdf::Path>,
    /// The `resynced` paths of a load-rules edit's notices.
    load_rules_resynced: Vec<sdf::Path>,
    /// The `changed_info_only` paths of a load-rules edit's notices.
    load_rules_info: Vec<sdf::Path>,
    /// What settling or a delivery's walks found, as subtrees.
    recomposed: Vec<sdf::Path>,
    /// The prototypes reads discovered.
    discovered: Vec<sdf::Path>,
    /// Each `after_commit`, commit `objects_changed`, `recomposed` and
    /// discovery in the order it came, with the resyncs (subtrees for
    /// `recomposed`, none for `after_commit`) or roots it carried.
    deliveries: Vec<(&'static str, Vec<sdf::Path>)>,
}

/// Installs a sink recording every channel, for tests asserting exactly what an
/// edit or toggle publishes.
fn capture_notices(stage: &Stage) -> (Rc<RefCell<Notices>>, usd::Subscription) {
    capture(stage, false)
}

/// Installs a sink recording every channel that asks for every prototype a
/// resync covers ([`usd::Interests::PROTOTYPES`]).
fn capture_complete(stage: &Stage) -> (Rc<RefCell<Notices>>, usd::Subscription) {
    capture(stage, true)
}

/// Installs a sink recording every channel, asking for complete prototype
/// notices when `complete`. It records while the returned subscription
/// lives.
fn capture(stage: &Stage, complete: bool) -> (Rc<RefCell<Notices>>, usd::Subscription) {
    let notices = Rc::new(RefCell::new(Notices::default()));
    let (commit, muting, load_rules, recomposed) = (notices.clone(), notices.clone(), notices.clone(), notices.clone());
    let (record, discovered) = (notices.clone(), notices.clone());
    let sink = stage
        .add_sink(RecordingSink {
            discovered: Some(Box::new(move |_stage: &Stage, roots: &[sdf::Path]| {
                let mut n = discovered.borrow_mut();
                n.discovered.extend(roots.iter().cloned());
                n.deliveries.push(("discovered", roots.to_vec()));
            })),
            after: Some(Box::new(move |_stage: &Stage, _change: &CommittedChange<'_>| {
                record.borrow_mut().deliveries.push(("after_commit", Vec::new()));
            })),
            recomposed: Some(Box::new(move |_stage: &Stage, resynced: &Resynced| {
                let mut n = recomposed.borrow_mut();
                n.recomposed.extend(resynced.subtrees.iter().cloned());
                n.deliveries.push(("recomposed", resynced.subtrees.clone()));
            })),
            objects: Some(Box::new(move |_stage: &Stage, change: &ObjectsChanged<'_>| {
                let mut n = commit.borrow_mut();
                n.deliveries.push(("objects", change.resynced.to_vec()));
                n.resynced.extend(change.resynced.iter().cloned());
                n.changed_info_only.extend(change.changed_info_only.iter().cloned());
                n.asset_paths_resynced
                    .extend(change.asset_paths_resynced.iter().cloned());
            })),
            mute_objects: Some(Box::new(move |_stage: &Stage, resynced: &Resynced| {
                muting.borrow_mut().muting.extend(resynced.subtrees.iter().cloned());
            })),
            load_rules: Some(Box::new(move |_stage: &Stage, resynced: &Resynced| {
                let mut notices = load_rules.borrow_mut();
                notices.load_rules.extend(resynced.subtrees.iter().cloned());
                notices.load_rules_ruled.extend(resynced.ruled.iter().cloned());
                notices
                    .load_rules_resynced
                    .extend(resynced.flat_resynced.iter().cloned());
                notices.load_rules_info.extend(resynced.flat_info.iter().cloned());
            })),
            complete,
            ..Default::default()
        })
        .unwrap();
    (notices, sink)
}

/// The stage's first prototype by path. Instancing tests ask the stage for it
/// rather than naming `/__Prototype_1`, whose number depends on which instance
/// registered first.
fn first_prototype(stage: &Stage) -> Result<sdf::Path> {
    Ok(stage
        .prototypes()?
        .first()
        .cloned()
        .expect("the scene instances no prim"))
}

/// Whether `path` lies in a `/__Prototype_N` namespace.
fn is_prototype(path: &sdf::Path) -> bool {
    path.root_prim_name()
        .is_some_and(|name| name.starts_with("__Prototype_"))
}

/// Parses each of `paths`, for comparing a captured channel against literals.
fn paths(paths: &[&str]) -> Vec<sdf::Path> {
    paths.iter().map(|p| sdf::path(p).expect("valid path")).collect()
}

/// The identifier of the loaded layer whose file name is `leaf`.
fn identifier_by_leaf(stage: &Stage, leaf: &str) -> String {
    stage
        .layer_identifiers()
        .into_iter()
        .find(|id| FsPath::new(id).ends_with(leaf))
        .expect("layer is loaded")
}

// --- Basic stage opening (vendor/usd-wg-assets) ---

/// Holding a stage's root layer, as a handle, a live spec handle or a
/// borrow, does not stop a traversal from loading the layers its references
/// and payloads target, and each stays readable inside it (issue #184).
#[test]
fn layer_held_across_loads() -> Result<()> {
    let path = concat!(
        env!("CARGO_WORKSPACE_DIR"),
        "vendor/usd-wg-assets/docs/CompositionPuzzles/PayloadAndReference/solution/shot.usda"
    );
    let expected = {
        let stage = Stage::open(path)?;
        let mut prims = Vec::new();
        stage.traverse(PrimPredicate::DEFAULT, |p| prims.push(p.to_string()))?;
        prims
    };
    assert!(expected.iter().any(|p| p == "/World/Character"), "{expected:?}");

    let stage = Stage::open(path)?;
    let loaded = stage.layer_identifiers().len();
    let root = stage.root_layer();
    let world = root.prim("/World")?.expect("authored on the root layer");
    let guard = root.try_borrow()?;
    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT, |p| {
        assert!(world.specifier().is_ok());
        assert!(guard.prim("/World").expect("a prim path").is_some());
        prims.push(p.to_string());
    })?;
    assert_eq!(prims, expected);
    assert!(
        stage.layer_identifiers().len() > loaded,
        "the traversal loads the arc targets"
    );
    assert_eq!(root.default_prim()?.as_deref(), Some("World"));
    Ok(())
}

/// A live handle to a stage's layer reads the layer as it is at each query:
/// holding it stops no authoring, and a value read before an edit keeps
/// what it read.
#[test]
fn layer_held_handle_reads() -> Result<()> {
    let stage = Stage::builder().in_memory("root.usda")?;
    stage.define_prim("/P")?;
    stage.create_attribute("/P.x", sdf::ValueTypeName::DOUBLE)?.set(1.0)?;
    let root = stage.root_layer();
    let attr = root.attribute("/P.x")?.expect("authored on the root layer");

    let before = attr.default()?;
    stage.attribute("/P.x")?.set(42.0)?;
    let after = attr.default()?;
    let double = |value: Option<vt::Value>| value.map(|value| value.try_as_double().expect("a double"));
    assert_eq!(double(before), Some(1.0));
    assert_eq!(double(after), Some(42.0));

    stage.remove_prim("/P")?;
    assert_eq!(attr.spec_type()?, None, "the removed attribute reads as absent");
    assert_eq!(attr.default()?, None);
    Ok(())
}

/// A root layer with a sublayer and a reference, written to `dir`.
fn borrow_fixture(dir: &FsPath) -> Result<String> {
    fs::write(
        dir.join("sub.usda"),
        "#usda 1.0
",
    )?;
    fs::write(
        dir.join("ref.usda"),
        "#usda 1.0
def \"Model\" {
    def \"Child\" {}
}
",
    )?;
    let root = dir.join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
(
    subLayers = [@./sub.usda@]
)
def \"Ref\" (references = @./ref.usda@</Model>) {}
",
    )?;
    Ok(root.to_string_lossy().into_owned())
}

/// Whether `result` failed because a layer it would change is borrowed.
fn borrowed<T>(result: &Result<T, StageAuthoringError>) -> bool {
    matches!(result, Err(StageAuthoringError::Registry(sdf::LayerError::Busy)))
}

/// Authoring on a borrowed layer fails with `Busy` and composes nothing,
/// while authoring on another layer of the stage succeeds. Once the guard
/// drops, the first edit lands.
#[test]
fn layer_held_blocks_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = Stage::open(borrow_fixture(dir.path())?)?;
    let root = stage.root_layer();
    let sub = identifier_by_leaf(&stage, "sub.usda");

    let guard = root.try_borrow()?;
    let defined = stage.define_prim("/Blocked");
    assert!(borrowed(&defined), "{defined:?}");
    assert!(
        !stage.prim("/Blocked")?.is_valid()?,
        "the refused edit composes nothing"
    );
    stage.set_edit_target(stage.edit_target_for_local_layer(&sub).expect("sub is local"))?;
    stage.define_prim("/OnSub")?;
    assert!(stage.prim("/OnSub")?.is_valid()?);
    drop(guard);

    let target = stage
        .edit_target_for_local_layer(root.identifier())
        .expect("root is local");
    stage.set_edit_target(target)?;
    stage.define_prim("/Blocked")?;
    assert!(stage.prim("/Blocked")?.is_valid()?);
    Ok(())
}

/// A batch edit naming a borrowed layer fails as a whole, leaving its other
/// layers as they were.
#[test]
fn layer_held_batch_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = Stage::open(borrow_fixture(dir.path())?)?;
    let root = stage.root_layer();
    let sub = identifier_by_leaf(&stage, "sub.usda");

    let guard = root.try_borrow()?;
    let edited = stage.batch_edit(&[&sub, root.identifier()], |edits| {
        for edit in edits.iter_mut() {
            sdf::PrimSpec::new(edit.data_mut(), "/Batch", sdf::Specifier::Def, "")?;
        }
        Ok(())
    });
    assert!(borrowed(&edited), "{edited:?}");
    drop(guard);
    let sub = stage.layer(&sub)?.expect("sub is loaded");
    assert!(sub.prim("/Batch")?.is_none(), "the sublayer is unchanged");
    assert!(!stage.prim("/Batch")?.is_valid()?);
    Ok(())
}

/// A batch that deactivates a root-layer prim and adds an inert spec at the
/// same path in a referenced layer rescans that spec: the root prefix leaves
/// the reference's surviving dependent standing, which gains the new opinion.
#[test]
fn batch_rescan_other_layer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"A\" {}\ndef \"Mount\" (references = @./target.usda@</A>) {}\n",
    )?;
    fs::write(
        dir.path().join("target.usda"),
        "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)\nover \"A\" {}\n",
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0\ndef \"A\" {\n    def \"B\" {}\n}\n",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    let stack = |stage: &Stage| -> Result<Vec<(String, sdf::Path)>> {
        Ok(stage
            .prim("/Mount/B")?
            .prim_stack()?
            .into_iter()
            .map(|site| (site.layer.identifier().to_string(), site.path))
            .collect())
    };
    let warm = stack(&stage)?;
    let root = stage.root_layer();
    let target = identifier_by_leaf(&stage, "target.usda");
    let weak = identifier_by_leaf(&stage, "weak.usda");
    let b = sdf::path("/A/B")?;
    assert_eq!(warm, [(weak.clone(), b.clone())]);

    stage.batch_edit(&[root.identifier(), &target], |edits| {
        edits[0].data_mut().set_field(
            &sdf::path("/A")?,
            sdf::FieldKey::Active.as_str(),
            vt::Value::Bool(false),
        );
        sdf::PrimSpecMut::over(edits[1].data_mut(), "/A/B")?;
        Ok(())
    })?;
    assert_eq!(stack(&stage)?, [(target, b.clone()), (weak, b)]);
    Ok(())
}

/// Removing an inert spec at a site a prim reads only through its parent's
/// reference rescans the prim in place: its prim stack loses the spec.
#[test]
fn ancestral_rescan_spec_remove() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"Source\" {\n    over \"Inner\" {}\n}\n\
         def \"Ref\" (references = </Source>) {\n    def \"Inner\" {}\n}\n",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    let stack = |stage: &Stage| -> Result<Vec<sdf::Path>> {
        Ok(stage
            .prim("/Ref/Inner")?
            .prim_stack()?
            .into_iter()
            .map(|site| site.path)
            .collect())
    };
    assert_eq!(stack(&stage)?, [sdf::path("/Ref/Inner")?, sdf::path("/Source/Inner")?]);

    assert!(stage.remove_prim("/Source/Inner")?);
    assert_eq!(stack(&stage)?, [sdf::path("/Ref/Inner")?]);
    Ok(())
}

/// A borrowed layer the stage stops composing leaves the stage at once and
/// stays readable through its guard. The registry frees it once the guard
/// drops.
#[test]
fn layer_held_reclaim() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let registry = sdf::LayerRegistry::default();
    let stage = Stage::builder()
        .registry(registry.clone())
        .open(&borrow_fixture(dir.path())?)?;
    assert!(stage.prim("/Ref/Child")?.is_valid()?);
    let reference = identifier_by_leaf(&stage, "ref.usda");
    let layer = stage.layer(&reference)?.expect("the reference is loaded");
    let sentinel = Rc::new(());
    let freed = Rc::downgrade(&sentinel);
    layer.add_sink(move |_: &str, _: &sdf::ChangeList| {
        let _ = &sentinel;
    })?;
    let guard = layer.try_borrow()?;
    drop(layer);

    assert!(stage.remove_prim("/Ref")?);
    assert!(!stage.prim("/Ref/Child")?.is_valid()?);
    assert!(stage.layer(&reference)?.is_none(), "the layer left the stage");
    assert!(guard.prim("/Model/Child")?.is_some(), "the guard still reads its layer");
    assert!(
        registry.find(&reference, None)?.is_some(),
        "the guard keeps the layer open"
    );
    assert!(freed.upgrade().is_some(), "the guard keeps the layer in memory");
    drop(guard);
    registry.sweep();
    assert!(
        registry.find(&reference, None)?.is_none(),
        "the layer left the registry"
    );
    assert!(freed.upgrade().is_none(), "the registry freed the layer");
    Ok(())
}

/// `Stage::layer` finds the root and session layers by identifier, and a
/// session sublayer through the layer graph.
#[test]
fn layer_lookup_spellings() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(
        &root,
        "#usda 1.0
",
    )?;
    fs::write(
        &session,
        "#usda 1.0
(
    subLayers = [@./extra.usda@]
)
",
    )?;
    fs::write(
        dir.path().join("extra.usda"),
        "#usda 1.0
",
    )?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    for layer in [stage.root_layer(), stage.session_layer().expect("session layer")] {
        assert_eq!(stage.layer(layer.identifier())?.as_ref(), Some(&layer));
    }
    let extra = identifier_by_leaf(&stage, "extra.usda");
    assert_eq!(stage.layer(&extra)?.expect("sublayer is loaded").identifier(), extra);
    assert!(stage.layer("missing.usda")?.is_none());
    Ok(())
}

/// A prim stack's site reads its layer live, and keeps that layer open after
/// the stage lets it go: reading it again finds the held layer, and the site
/// reads it after the stage drops.
#[test]
fn site_keeps_layer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = Stage::open(borrow_fixture(dir.path())?)?;
    let site = stage
        .prim("/Ref/Child")?
        .prim_stack()?
        .into_iter()
        .find(|site| site.layer.identifier().ends_with("ref.usda"))
        .expect("the reference contributes a spec");
    assert!(site.layer.prim(&site.path)?.is_some(), "the site reads its spec");

    assert!(stage.remove_prim("/Ref")?);
    assert!(
        stage.layer(site.layer.identifier())?.is_none(),
        "the layer left the stage"
    );
    assert!(site.layer.prim(&site.path)?.is_some(), "the site keeps its layer");

    let (prim, model) = (sdf::path("/Ref")?, sdf::path("/Model")?);
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Ref", sdf::Specifier::Def, "")?;
        e.data_mut().set_field(
            &prim,
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                asset_path: "./ref.usda".into(),
                prim_path: model.clone(),
                ..Default::default()
            }])),
        );
        Ok(())
    })?;
    let again = stage
        .prim("/Ref/Child")?
        .prim_stack()?
        .into_iter()
        .find(|again| again.layer.identifier().ends_with("ref.usda"))
        .expect("the reference contributes again");
    assert_eq!(again.layer, site.layer, "the stage reads the held layer");

    drop((again, stage));
    assert!(site.layer.prim(&site.path)?.is_some(), "the site outlives the stage");
    Ok(())
}

/// A reference or payload to a prim missing from the stage's own root layer
/// names that root layer as the target layer, not the session layer ahead of
/// it in the root stack.
#[test]
fn internal_target_root_diagnostic() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(&session, "#usda 1.0\n")?;
    for field in ["references", "payload"] {
        for target in ["/Missing", "/Present/Missing"] {
            fs::write(
                &root,
                format!("#usda 1.0\ndef \"Present\" {{}}\ndef \"Root\" ({field} = <{target}>) {{}}\n"),
            )?;
            let stage = Stage::builder()
                .session_layer(session.to_str().unwrap())
                .open(root.to_str().unwrap())?;
            assert!(stage.prim("/Root")?.is_valid()?);
            let errors = stage.composition_errors();
            let target_layer = errors
                .iter()
                .find_map(|error| match error {
                    pcp::CompositionDiagnostic::UnresolvedPrimPath { target_layer, .. } => Some(target_layer),
                    _ => None,
                })
                .expect("missing target diagnostic");
            assert_eq!(target_layer, stage.root_layer().identifier(), "{field} = <{target}>");
        }
    }
    Ok(())
}

/// A stage opened on a layer already read composes it as it stands, an
/// unsaved edit included, with the sublayers it names.
#[test]
fn open_layer_unsaved() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"FromSub\" {}\n")?;
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\ndef \"Saved\" {}\n",
    )?;
    let mut layer = sdf::Layer::open(root.to_str().unwrap())?;
    layer.edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Unsaved", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    let identifier = layer.identifier().to_string();

    let stage = Stage::builder().open_layer(layer)?;
    assert_eq!(stage.root_layer().identifier(), identifier);
    for path in ["/Saved", "/Unsaved", "/FromSub"] {
        assert!(stage.prim(path)?.is_valid()?, "{path}");
    }
    Ok(())
}

/// A stage opened on an anonymous layer opens the sublayer it names by an
/// absolute path, which resolves without an anchor.
#[test]
fn open_layer_anonymous() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let sub = dir.path().join("sub.usda");
    fs::write(&sub, "#usda 1.0\ndef \"FromSub\" {}\n")?;
    let mut layer = sdf::Layer::new_anonymous("root.usda");
    let sub = sub.to_str().unwrap().to_string();
    layer.edit(|e| {
        e.pseudo_root_mut()?.set_sublayers([sub]);
        Ok(())
    })?;

    let stage = Stage::builder().open_layer(layer)?;
    assert!(stage.root_layer().is_anonymous());
    assert!(stage.prim("/FromSub")?.is_valid()?);
    Ok(())
}

/// A stage opened on a layer under a mask holds what the mask admits.
#[test]
fn open_layer_masked() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"A\" {\n    def \"Child\" {}\n}\ndef \"B\" {}\n")?;
    let layer = sdf::Layer::open(root.to_str().unwrap())?;
    let stage = Stage::builder()
        .mask(usd::StagePopulationMask::new(["/A/__No_Such_Prim__"])?)
        .open_layer(layer)?;
    assert!(stage.prim("/A")?.is_valid()?);
    assert!(!stage.prim("/A/Child")?.is_valid()?);
    assert!(!stage.prim("/B")?.is_valid()?);
    Ok(())
}

#[test]
fn missing_sublayer_retained() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n)\ndef \"Root\" {}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.composition_errors().iter().any(|error| matches!(
        error,
        pcp::CompositionDiagnostic::UnresolvedSublayer {
            asset_path,
            introduced_by,
        } if asset_path == "missing.usda" && introduced_by.ends_with("root.usda")
    )));
    assert!(stage.prim("/Root")?.is_valid()?);
    Ok(())
}

/// A missing sublayer under a muted branch raises no diagnostic: the muted layer
/// and its whole subtree contribute nothing to composition, so its absent
/// descendants are not stage errors. The same missing sublayer that surfaces as
/// `UnresolvedSublayer` without the mute is filtered out with it.
#[test]
fn muted_branch_suppresses_missing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let muted = dir.path().join("muted.usda");
    // `root` sublayers `muted`, which in turn sublayers a file that does not exist.
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@muted.usda@]\n)\n")?;
    fs::write(&muted, "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n)\n")?;
    let root_path = root.to_str().unwrap();

    // Without muting, the missing sublayer under `muted` is reported.
    let plain = Stage::open(root_path)?;
    assert!(
        reports_unresolved_sublayer(&plain, "missing.usda"),
        "an unmuted missing sublayer must be reported, got {:?}",
        plain.composition_errors()
    );

    // Muting `muted.usda` prunes its subtree, so its missing sublayer is silent.
    let muted_stage = Stage::builder().mute(["muted.usda"]).open(root_path)?;
    assert!(
        !reports_unresolved_sublayer(&muted_stage, "missing.usda"),
        "a missing sublayer under a muted branch must raise no diagnostic, got {:?}",
        muted_stage.composition_errors()
    );
    Ok(())
}

/// Muting a layer that is itself a missing sublayer suppresses its
/// `UnresolvedSublayer` diagnostic — a muted layer contributes nothing whether it
/// resolves or not, so its absence is not reported.
#[test]
fn muted_missing_sublayer_suppressed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@gone.usda@]\n)\n")?;
    let root_path = root.to_str().unwrap();

    let plain = Stage::open(root_path)?;
    assert!(
        reports_unresolved_sublayer(&plain, "gone.usda"),
        "an unmuted missing sublayer is reported"
    );

    let muted = Stage::builder().mute(["gone.usda"]).open(root_path)?;
    assert!(
        !reports_unresolved_sublayer(&muted, "gone.usda"),
        "muting the missing sublayer suppresses its diagnostic, got {:?}",
        muted.composition_errors()
    );
    Ok(())
}

/// A missing sublayer reached through both a muted and an unmuted branch of one
/// stack is still reported. The muted branch is declared (and loaded) first, but
/// the diagnostic decision is made from the graph's reachability, not the load
/// order, so the unmuted branch that genuinely needs it keeps its
/// `UnresolvedSublayer`.
#[test]
fn muted_diamond_keeps_active() -> Result<()> {
    let dir = tempfile::tempdir()?;
    // `root` sublayers `muted` (declared first, so walked first) then `active`;
    // both sublayer the same missing layer.
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@muted.usda@, @active.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("muted.usda"),
        "#usda 1.0\n(\n    subLayers = [@shared_missing.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("active.usda"),
        "#usda 1.0\n(\n    subLayers = [@shared_missing.usda@]\n)\n",
    )?;
    let root_path = dir.path().join("root.usda");
    let root_path = root_path.to_str().unwrap();

    // With `muted.usda` muted, its reference to the missing layer is suppressed,
    // but `active.usda` still contributes it, so the diagnostic must survive.
    let stage = Stage::builder().mute(["muted.usda"]).open(root_path)?;
    assert_eq!(
        unresolved_sublayer_count(&stage, "shared_missing.usda"),
        1,
        "the unmuted branch's missing sublayer must be reported exactly once, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A *readable, shared* layer reached through both a muted and an unmuted branch
/// keeps the diagnostics for its own missing descendants. `shared` loads once
/// (deduplicated by identity), and its missing sublayer is reported because
/// `shared` is reachable through the unmuted `active` branch, regardless of which
/// branch reaches it first.
#[test]
fn muted_diamond_keeps_descendant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    // Both `muted` (walked first) and `active` sublayer the same readable `shared`
    // layer, which in turn sublayers a missing one.
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@muted.usda@, @active.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("muted.usda"),
        "#usda 1.0\n(\n    subLayers = [@shared.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("active.usda"),
        "#usda 1.0\n(\n    subLayers = [@shared.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("shared.usda"),
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n)\n",
    )?;
    let root_path = dir.path().join("root.usda");
    let root_path = root_path.to_str().unwrap();

    let stage = Stage::builder().mute(["muted.usda"]).open(root_path)?;
    assert!(
        reports_unresolved_sublayer(&stage, "missing.usda"),
        "the shared layer is reachable through the unmuted branch, so its missing sublayer must be reported, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// Muting a branch suppresses its missing-sublayer diagnostic and unmuting
/// restores it. The loader records the raw diagnostic once; filtering happens at
/// report time against the current composed state, so the one-shot error is never
/// discarded and reappears when the branch rejoins composition.
#[test]
fn unmute_restores_diagnostic() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@muted.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("muted.usda"),
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n)\n",
    )?;
    let root_path = dir.path().join("root.usda");
    let root_path = root_path.to_str().unwrap();

    let stage = Stage::builder().mute(["muted.usda"]).open(root_path)?;
    assert!(
        !reports_unresolved_sublayer(&stage, "missing.usda"),
        "while muted the missing sublayer must be silent, got {:?}",
        stage.composition_errors()
    );

    stage.unmute_layer("muted.usda");
    assert!(
        reports_unresolved_sublayer(&stage, "missing.usda"),
        "unmuting the branch must restore its missing-sublayer diagnostic, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// `composition_errors()` reflects the current composition: an unrelated mute
/// composes the prim that references a target again, which still reaches the
/// target's missing sublayer, and deleting the prim releases the target
/// stack's last owner, so the sweep at that edit retires the stack and its
/// diagnostic together.
#[test]
fn retired_prim_retires_diagnostic() -> Result<()> {
    let dir = tempfile::tempdir()?;
    // `/A` references `target` (which has a missing sublayer); the unrelated
    // sublayer `s` also contributes an opinion to `/A`, so muting `s` evicts `/A`'s
    // index without touching the `/A -> target` arc authored in the root.
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@s.usda@]\n)\ndef \"A\" (\n    references = @target.usda@\n) {}\n",
    )?;
    fs::write(
        dir.path().join("s.usda"),
        "#usda 1.0\nover \"A\" {\n    custom int x = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("target.usda"),
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n    defaultPrim = \"T\"\n)\ndef \"T\" {}\n",
    )?;
    let root_path = dir.path().join("root.usda");
    let root_path = root_path.to_str().unwrap();

    let stage = Stage::open(root_path)?;
    let _ = child_names(&stage, "/A")?;
    assert!(
        reports_unresolved_sublayer(&stage, "missing.usda"),
        "the reached target's missing sublayer is reported"
    );

    // Muting the unrelated `s` composes `/A` again, which still reaches the
    // target.
    stage.mute_layer("s.usda");
    assert!(
        reports_unresolved_sublayer(&stage, "missing.usda"),
        "the recomposed prim still reaches the target, got {:?}",
        stage.composition_errors()
    );

    // Deleting `/A` retires it, the target stack's only owner, so the edit's
    // sweep retires the stack and its diagnostic together.
    let root = stage.root_layer().identifier().to_owned();
    stage.edit_layer(&root, |e| {
        e.remove_spec(&sdf::path("/A")?)?;
        Ok(())
    })?;
    assert!(
        !reports_unresolved_sublayer(&stage, "missing.usda"),
        "the orphaned target's diagnostic retires with its stack, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// Muting a reference target that has already loaded suppresses the target's own
/// missing-sublayer diagnostic: the muted target root resolves to an empty stack,
/// so it drops out of the composed-stack effective set and no longer counts as an
/// effective referrer.
#[test]
fn mute_loaded_target_suppresses() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"A\" (\n    references = @target.usda@\n) {}\n",
    )?;
    fs::write(
        dir.path().join("target.usda"),
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n    defaultPrim = \"T\"\n)\ndef \"T\" {}\n",
    )?;
    let root_path = dir.path().join("root.usda");
    let root_path = root_path.to_str().unwrap();

    let stage = Stage::open(root_path)?;
    // Composing `/A` loads the target and records its missing sublayer.
    let _ = child_names(&stage, "/A")?;
    assert!(
        reports_unresolved_sublayer(&stage, "missing.usda"),
        "the loaded target's missing sublayer is reported"
    );

    stage.mute_layer("target.usda");
    // Recompose `/A` so it records the now-muted target as an external target.
    let _ = child_names(&stage, "/A")?;
    assert!(
        !reports_unresolved_sublayer(&stage, "missing.usda"),
        "muting the target suppresses its own sublayer diagnostic, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A layer that authors the same missing sublayer twice reports it once. The
/// loader deduplicates failures per referrer, so a duplicate `subLayers` entry
/// does not double the diagnostic — while a genuinely separate referrer still
/// reports its own (see `muted_diamond_keeps_active`).
#[test]
fn duplicate_missing_reported_once() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@missing.usda@, @missing.usda@]\n)\n",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert_eq!(
        unresolved_sublayer_count(&stage, "missing.usda"),
        1,
        "a duplicate missing sublayer is reported once, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A missing sublayer of a reference target opened on demand surfaces the same
/// `UnresolvedSublayer` diagnostic as a missing root sublayer: composition reaches
/// the target lazily, so the load barrier records it. The target still loads, so
/// the reference composes (`/P.x` resolves).
#[test]
fn lazy_ref_missing_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @target.usda@\n) {}\n")?;
    fs::write(
        &target,
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0)),
        "the reference target loads despite its missing sublayer"
    );
    assert!(
        stage.composition_errors().iter().any(|error| matches!(
            error,
            pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, introduced_by }
                if asset_path == "missing.usda" && introduced_by.ends_with("target.usda")
        )),
        "expected UnresolvedSublayer, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A reference target that resolves but cannot be parsed is reported
/// `MalformedLayer` (carrying the parse error) rather than silently dropped, and
/// composition still completes — the demanding prim composes without the arc
/// instead of looping on the unreadable target.
#[test]
fn lazy_ref_unreadable_target() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("broken.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @broken.usda@\n) {}\n")?;
    // Resolves (the file exists) but the parser rejects the body.
    fs::write(&target, "#usda 1.0\ndef Broken {{{ not valid\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?, "/P still composes without the arc");
    assert!(
        stage.composition_errors().iter().any(|error| matches!(
            error,
            pcp::CompositionDiagnostic::MalformedLayer { asset_path, reason, .. }
                if asset_path.contains("broken.usda") && !reason.is_empty()
        )),
        "expected MalformedLayer carrying the parse error, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A reference target that failed to read stays failed through an unrelated
/// edit, and an explicit retry loads it once repaired.
#[test]
fn failed_load_retried_explicitly() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @target.usda@\n) {}\n")?;
    fs::write(&target, "#usda 1.0\ndef Broken {{{ not valid\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?);
    let malformed = |stage: &Stage| {
        stage.composition_errors().iter().any(|e| {
            matches!(
                e,
                pcp::CompositionDiagnostic::MalformedLayer { asset_path, .. } if asset_path.contains("target.usda")
            )
        })
    };
    assert!(malformed(&stage), "the unreadable target is reported malformed");

    fs::write(
        &target,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom double x = 7\n}\n",
    )?;
    stage.define_prim("/Trigger")?;
    assert!(malformed(&stage), "an unrelated edit leaves the failure");

    stage.retry_loads()?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(7.0)),
        "the repaired reference composes once retried"
    );
    assert!(!malformed(&stage));
    Ok(())
}

/// What the stage's sinks heard, in order: each transaction's resyncs as
/// `("commit", paths)`, each retry's as `("retried", paths)` and each
/// recomposed notice's subtrees as `("recomposed", paths)`.
type Heard = Rc<RefCell<Vec<(&'static str, Vec<sdf::Path>)>>>;

/// Opens `root.usda` in `dir`, whose `/P` references each of the unreadable
/// `targets`, composes `/P` so the failures are recorded, and installs a
/// sink recording what it hears, with its subscription.
fn open_broken_targets(dir: &FsPath, targets: &[&str]) -> Result<(Stage, Heard, usd::Subscription)> {
    let references: Vec<String> = targets.iter().map(|target| format!("@{target}@")).collect();
    fs::write(
        dir.join("root.usda"),
        format!(
            "#usda 1.0\ndef \"P\" (\n    references = [{}]\n) {{}}\n",
            references.join(", ")
        ),
    )?;
    for target in targets {
        fs::write(dir.join(target), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    }
    let stage = Stage::open(dir.join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?);
    let heard: Heard = Rc::new(RefCell::new(Vec::new()));
    let (commits, retried, recomposed) = (Rc::clone(&heard), Rc::clone(&heard), Rc::clone(&heard));
    let sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_, change| {
            commits.borrow_mut().push(("commit", change.resynced.to_vec()));
        })),
        loads_retried: Some(Box::new(move |_, resynced| {
            retried.borrow_mut().push(("retried", resynced.subtrees.clone()));
        })),
        recomposed: Some(Box::new(move |_, resynced| {
            recomposed.borrow_mut().push(("recomposed", resynced.subtrees.clone()));
        })),
        ..Default::default()
    })?;
    Ok((stage, heard, sink))
}

/// Repairs `target` in `dir` to supply the child `name`.
fn repair(dir: &FsPath, target: &str, name: &str) -> Result<()> {
    fs::write(
        dir.join(target),
        format!("#usda 1.0\n(\n    defaultPrim = \"T\"\n)\ndef \"T\" {{\n    def \"{name}\" {{}}\n}}\n"),
    )?;
    Ok(())
}

/// An unrelated edit leaves a repaired target unloaded and reports
/// nothing for it.
#[test]
fn unrelated_edit_skips_retry() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let (stage, heard, _sink) = open_broken_targets(dir.path(), &["target.usda"])?;
    repair(dir.path(), "target.usda", "Child")?;

    stage.define_prim("/Trigger")?;
    assert_eq!(*heard.borrow(), [("commit", paths(&["/Trigger"]))]);
    assert!(!stage.prim("/P/Child")?.is_valid()?);
    Ok(())
}

/// An explicit retry reports the prims it recomposes, one whose targets are
/// only partly repaired included.
#[test]
fn retry_reports_recovery() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let (stage, heard, _sink) = open_broken_targets(dir.path(), &["a.usda", "b.usda"])?;
    repair(dir.path(), "a.usda", "Child")?;

    stage.retry_loads()?;
    assert_eq!(*heard.borrow(), [("retried", paths(&["/P"]))]);
    assert!(stage.prim("/P/Child")?.is_valid()?);
    Ok(())
}

/// A mute that composes a prim with a failed load again opens the repaired
/// target for every prim that recorded the failure, and the toggle's notice
/// names them all.
#[test]
fn mute_names_other_referrers() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (\n    references = @ref.usda@</R>\n) {}\n\
         def \"Q\" (\n    references = @target.usda@\n) {}\n",
    )?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0\n(\n    subLayers = [@sub.usda@]\n)\ndef \"R\" (\n    references = @target.usda@\n) {}\n",
    )?;
    fs::write(dir.path().join("sub.usda"), "#usda 1.0\nover \"R\" {}\n")?;
    fs::write(dir.path().join("target.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()? && stage.prim("/Q")?.is_valid()?);
    let heard: Heard = Rc::new(RefCell::new(Vec::new()));
    let (muted, recomposed) = (Rc::clone(&heard), Rc::clone(&heard));
    let _sink = stage.add_sink(RecordingSink {
        mute_objects: Some(Box::new(move |_, resynced| {
            muted.borrow_mut().push(("muted", resynced.subtrees.clone()));
        })),
        recomposed: Some(Box::new(move |_, resynced| {
            recomposed.borrow_mut().push(("recomposed", resynced.subtrees.clone()));
        })),
        ..Default::default()
    })?;
    let sub = stage
        .layer_identifiers()
        .into_iter()
        .find(|identifier| identifier.ends_with("sub.usda"))
        .expect("the sublayer");

    repair(dir.path(), "target.usda", "Child")?;
    stage.mute_layer(sub);
    assert_eq!(*heard.borrow(), [("muted", paths(&["/P", "/Q"]))]);
    assert!(stage.prim("/P/Child")?.is_valid()? && stage.prim("/Q/Child")?.is_valid()?);
    Ok(())
}

/// A retry from inside an edit of the registry's layers fails with `Busy`
/// and keeps the failures, so a later retry loads the repaired sublayer.
#[test]
fn busy_retry_keeps_failures() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@late.usda@]\n)\n")?;
    fs::write(dir.path().join("late.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(!stage.prim("/L")?.is_valid()?);
    fs::write(dir.path().join("late.usda"), "#usda 1.0\ndef \"L\" {}\n")?;

    let mut inside = None;
    stage.root_layer().edit(|_| {
        inside = Some(stage.retry_loads());
        Ok(())
    })?;
    let inside = inside.expect("the edit ran");
    assert!(
        matches!(inside, Err(openusd::Error::Layer(sdf::LayerError::Busy))),
        "{inside:?}"
    );
    stage.retry_loads()?;
    assert!(stage.prim("/L")?.is_valid()?, "the repaired sublayer loads");
    Ok(())
}

/// A retry whose target still fails composes the prim as before, with the
/// failure reported again.
#[test]
fn retry_still_broken() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let (stage, heard, _sink) = open_broken_targets(dir.path(), &["target.usda"])?;
    let errors = stage.composition_errors();

    stage.retry_loads()?;
    assert_eq!(*heard.borrow(), [("retried", paths(&["/P"]))]);
    assert!(stage.prim("/P")?.is_valid()?);
    assert_eq!(stage.composition_errors(), errors);
    Ok(())
}

/// A reference an edit authors to an asset that failed before resolves it
/// afresh: a repaired asset loads with no retry, for the prim that recorded
/// the failure too, which the drain reports after the edit.
#[test]
fn new_reference_escapes_failure() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let (stage, heard, _sink) = open_broken_targets(dir.path(), &["target.usda"])?;
    repair(dir.path(), "target.usda", "Child")?;
    let q = stage.define_prim("/Q")?;
    heard.borrow_mut().clear();

    q.references().add("target.usda")?;
    assert!(stage.prim("/Q/Child")?.is_valid()?);
    assert!(stage.prim("/P/Child")?.is_valid()?, "the prim that failed recovers");
    assert_eq!(
        *heard.borrow(),
        [("commit", paths(&["/Q"])), ("recomposed", paths(&["/P"]))]
    );
    Ok(())
}

/// An expression reference an edit authors to an asset that failed before
/// resolves it afresh, as a literal one does.
#[test]
fn expression_reference_escapes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string T = \"target\" }\n)\ndef \"P\" (references = \
         @target.usda@) {}\ndef \"Q\" {}\n",
    )?;
    fs::write(dir.path().join("target.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()? && stage.prim("/Q")?.is_valid()?);
    repair(dir.path(), "target.usda", "Child")?;

    stage.prim("/Q")?.references().add("`\"./${T}.usda\"`")?;
    assert!(stage.prim("/Q/Child")?.is_valid()?);
    assert!(stage.prim("/P/Child")?.is_valid()?);
    Ok(())
}

/// A variable edit that selects an asset again, after it failed and was
/// repaired, resolves it afresh.
#[test]
fn variable_escapes_failure() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string V = \"a\" }\n)\ndef \"P\" (\n    references = \
         @`\"./${V}.usda\"`@\n) {}\n",
    )?;
    fs::write(dir.path().join("a.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    repair(dir.path(), "b.usda", "B")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?);
    let select = |value: &str| HashMap::from([("V".to_string(), vt::Value::String(value.to_string()))]);

    stage.set_expression_variables(select("b"))?;
    assert!(stage.prim("/P/B")?.is_valid()?);
    repair(dir.path(), "a.usda", "A")?;
    stage.set_expression_variables(select("a"))?;
    assert!(stage.prim("/P/A")?.is_valid()?, "the repaired asset loads");
    Ok(())
}

/// A variant switched away from a broken reference and back, once the
/// asset is repaired, composes it: the prim composed again tries it again.
#[test]
fn variant_back_retries() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (\n    variants = { string v = \"a\" }\n    prepend variantSets = \"v\"\n)\n{\n    \
         variantSet \"v\" = {\n        \"a\" (references = @a.usda@) {}\n        \"b\" {}\n    }\n}\n",
    )?;
    fs::write(dir.path().join("a.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?);

    stage.prim("/P")?.variant_sets().set_selection("v", "b")?;
    repair(dir.path(), "a.usda", "A")?;
    stage.prim("/P")?.variant_sets().set_selection("v", "a")?;
    assert!(stage.prim("/P/A")?.is_valid()?);
    Ok(())
}

/// An edit that composes one prim with a repaired target again recomposes
/// every other prim that recorded the same failure.
#[test]
fn other_referrer_recovers() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (references = @t.usda@) {}\ndef \"Q\" (references = @t.usda@) {}\ndef \"E\" {}\n",
    )?;
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()? && stage.prim("/Q")?.is_valid()?);
    repair(dir.path(), "t.usda", "Child")?;

    stage.prim("/P")?.set_instanceable(true)?;
    assert!(stage.prim("/Q/Child")?.is_valid()?, "the other referrer recovers");
    Ok(())
}

/// A repaired target recovers for the prims that reported it where another
/// layer brings it in as its sublayer.
#[test]
fn nested_repair_recovers() -> Result<()> {
    for referenced in [true, false] {
        repair_nested(referenced)?;
    }
    Ok(())
}

/// Repairs `t.usda`, which `/Q` references, and brings it in beneath
/// `over.usda`, a layer `/E` then references or the layer of `/F` sublayers.
fn repair_nested(referenced: bool) -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"Q\" (references = @./t.usda@) {}\ndef \"E\" {}\ndef \"F\" (references = @./f.usda@</O>) {}\n",
    )?;
    fs::write(
        dir.path().join("f.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string V = \"none\" }\n    \
         subLayers = [@`\"./${V}.usda\"`@]\n)\ndef \"O\" {}\n",
    )?;
    fs::write(dir.path().join("none.usda"), "#usda 1.0\n")?;
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    fs::write(
        dir.path().join("over.usda"),
        "#usda 1.0\n(\n    subLayers = [@./t.usda@]\n)\ndef \"O\" { def \"New\" {} }\n",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/Q")?.is_valid()? && stage.prim("/F")?.is_valid()?);
    repair(dir.path(), "t.usda", "Child")?;

    if referenced {
        let over = sdf::Reference {
            asset_path: "./over.usda".into(),
            prim_path: sdf::path("/O")?,
            ..Default::default()
        };
        stage.prim("/E")?.references().set([over])?;
    } else {
        let over = vt::Value::String("over".to_string());
        let variables = HashMap::from([("V".to_string(), over)]);
        stage.edit_layer(&identifier_by_leaf(&stage, "f.usda"), |e| {
            e.set_expression_variables(variables.clone())
        })?;
        assert!(stage.prim("/F/New")?.is_valid()?);
    }
    assert!(stage.prim("/E")?.is_valid()?);
    assert!(stage.prim("/Q/Child")?.is_valid()?, "{referenced}");
    Ok(())
}

/// A variant switched back to a repaired target composes it, though
/// another prim recorded the target's failure again in between.
#[test]
fn variant_back_past_referrer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (\n    variants = { string v = \"a\" }\n    prepend variantSets = \"v\"\n)\n{\n    \
         variantSet \"v\" = {\n        \"a\" (references = @a.usda@) {}\n        \"b\" {}\n    }\n}\ndef \"Q\" \
         (references = @a.usda@) {}\n",
    )?;
    fs::write(dir.path().join("a.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()? && stage.prim("/Q")?.is_valid()?);

    stage.prim("/P")?.variant_sets().set_selection("v", "b")?;
    assert!(stage.prim("/Q")?.is_valid()?);
    repair(dir.path(), "a.usda", "A")?;
    stage.prim("/P")?.variant_sets().set_selection("v", "a")?;
    assert!(stage.prim("/P/A")?.is_valid()?);
    assert!(stage.prim("/Q/A")?.is_valid()?);
    Ok(())
}

/// A sublayer edit that loads a repaired asset recomposes a prim whose
/// reference to the same asset recorded its failure.
#[test]
fn sublayer_retry_recomposes_referrer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (references = @t.usda@) {}\ndef \"Q\" (references = @e.usda@) {}\n",
    )?;
    fs::write(
        dir.path().join("e.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"E\"\n    subLayers = [@t.usda@]\n)\ndef \"E\" {}\n",
    )?;
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()? && stage.prim("/Q")?.is_valid()?);
    repair(dir.path(), "t.usda", "Child")?;

    let e = stage
        .layer_identifiers()
        .into_iter()
        .find(|id| id.ends_with("e.usda"))
        .expect("e.usda is loaded");
    stage.layer(&e)?.expect("loaded").edit(|e| {
        e.pseudo_root_mut().unwrap().set_sublayers(["./t.usda"]);
        Ok(())
    })?;
    assert!(stage.prim("/P/Child")?.is_valid()?, "the reference recovers");
    Ok(())
}

/// A broken payload unloaded, repaired and loaded again composes.
#[test]
fn reloaded_payload_retries() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (payload = @p.usda@) {}\n",
    )?;
    fs::write(dir.path().join("p.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?);

    stage.unload("/P")?;
    repair(dir.path(), "p.usda", "C")?;
    stage.load("/P", LoadPolicy::WithDescendants)?;
    assert!(stage.prim("/P/C")?.is_valid()?);
    Ok(())
}

/// A request to load and unload resyncs the prims it names, and so tries a
/// payload that failed again, also where the load rules stay as they were.
#[test]
fn requested_payload_retries() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (payload = @p.usda@) {}\ndef \"Q\" {}\n",
    )?;
    fs::write(dir.path().join("p.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    stage.unload("/Q")?;
    assert!(stage.prim("/P")?.is_valid()?);

    repair(dir.path(), "p.usda", "C")?;
    stage.load_and_unload([("/P", LoadPolicy::WithDescendants)], ["/Q"])?;
    assert!(stage.prim("/P/C")?.is_valid()?);
    Ok(())
}

/// A variable edit that selects a repaired sublayer again loads it.
#[test]
fn variable_reselects_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string V = \"a\" }\n    subLayers = [@`\"./${V}.usda\"`@]\n)\n",
    )?;
    fs::write(dir.path().join("a.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
    fs::write(dir.path().join("b.usda"), "#usda 1.0\ndef \"B\" {}\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    let select = |value: &str| HashMap::from([("V".to_string(), vt::Value::String(value.to_string()))]);

    stage.set_expression_variables(select("b"))?;
    assert!(stage.prim("/B")?.is_valid()?);
    fs::write(dir.path().join("a.usda"), "#usda 1.0\ndef \"A\" {}\n")?;
    stage.set_expression_variables(select("a"))?;
    assert!(stage.prim("/A")?.is_valid()?, "the repaired sublayer loads");
    Ok(())
}

/// A referenced stack's sublayer diagnostic survives a resync of the prim
/// that uses the stack, and goes once nothing uses it.
#[test]
fn stack_diagnostic_lifetime() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"P\" (\n    references = @ref.usda@</R>\n) {}\n",
    )?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0\n(\n    subLayers = [@missing.usda@]\n)\ndef \"R\" {}\n",
    )?;
    fs::write(dir.path().join("other.usda"), "#usda 1.0\ndef \"O\" {}\n")?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    let prim = stage.prim("/P")?;
    assert!(prim.is_valid()?);
    assert_eq!(unresolved_sublayer_count(&stage, "missing.usda"), 1);

    let other = sdf::Reference {
        asset_path: "other.usda".into(),
        prim_path: sdf::Path::new("/O")?,
        ..Default::default()
    };
    prim.references().add(other.clone())?;
    assert!(stage.prim("/P")?.is_valid()?);
    assert_eq!(
        unresolved_sublayer_count(&stage, "missing.usda"),
        1,
        "the stack survives the resync"
    );

    stage.prim("/P")?.references().set([other])?;
    assert!(stage.prim("/P")?.is_valid()?);
    assert_eq!(
        unresolved_sublayer_count(&stage, "missing.usda"),
        0,
        "nothing uses the stack"
    );
    Ok(())
}

/// Removing the instance a prototype was composed from keeps the prototype
/// for the instances left (C++ `Usd_InstanceCache` assigns it a new source):
/// they stay on `/__Prototype_1`, and the notice resyncs the prototype.
#[test]
fn prototype_outlives_source() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "A" (
    references = </Source>
    instanceable = true
) {}
def "B" (
    references = </Source>
    instanceable = true
) {}
def "Source" {
    def "Child" { custom double x = 1 }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let prototype = sdf::path("/__Prototype_1")?;
    assert_eq!(stage.prim("/A")?.prototype()?, Some(prototype.clone()));
    assert_eq!(stage.prim("/B")?.prototype()?, Some(prototype.clone()));

    let resynced = Rc::new(RefCell::new(Vec::new()));
    let sink = resynced.clone();
    let _sink = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
        sink.borrow_mut().extend(change.resynced.iter().cloned());
    }))?;
    stage.remove_prim("/A")?;

    assert_eq!(stage.prim("/B")?.prototype()?, Some(prototype.clone()));
    assert_eq!(stage.prototypes()?, slice::from_ref(&prototype));
    assert_eq!(
        stage
            .attribute("/B/Child.x")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0))
    );
    assert!(resynced.borrow().contains(&prototype), "{:?}", resynced.borrow());
    Ok(())
}

/// An instance of `t.usda`, for the scenes that read one.
const INSTANCE_OF_T: &str = "    def \"I\" (\n        instanceable = true\n        references = @t.usda@\n    ) {}\n";

/// A stage whose `/F` recorded the failure of `m.usda`, written once the
/// stage has read `/F`, with `body` following `/F`'s header in the root
/// layer: a read that joins `t.usda` forgets the failure and drops `/F`.
fn forgotten_failure(dir: &tempfile::TempDir, body: &str) -> Result<Stage> {
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\"\n{\n    def \"C\" {}\n}\n",
    )?;
    let m = dir.path().join("m.usda");
    let stage = open_text(
        dir,
        &format!("#usda 1.0\ndef \"F\" (\n    references = @{}@\n)\n{body}", m.display()),
    )?;
    assert!(stage.prim("/F")?.is_valid()?);
    fs::write(&m, "#usda 1.0\n(\n    defaultPrim = \"M\"\n)\ndef \"M\" {}\n")?;
    Ok(stage)
}

/// [`two_referrers`] with `B` an instance, its root layer sublayering
/// `v1.usda` or `v2.usda` as the variable `V` selects, `v1.usda` at open.
fn selecting_referrers(dir: &tempfile::TempDir) -> Result<Stage> {
    for leaf in ["v1.usda", "v2.usda"] {
        fs::write(dir.path().join(leaf), "#usda 1.0\n")?;
    }
    let header = r#"(
    expressionVariables = { string V = "v1" }
    subLayers = [@`"./${V}.usda"`@]
)
"#;
    two_referrers(dir, true, header)
}

/// Selects `v2.usda` on a [`selecting_referrers`] stage.
fn select_v2(stage: &Stage) -> Result<()> {
    stage.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("v2".into()))]))?;
    Ok(())
}

/// Two prims referencing one class, `B` instanceable when `b_instanceable`,
/// for the edits that make `A` an instance too, `header` the layer's
/// metadata.
fn two_referrers(dir: &tempfile::TempDir, b_instanceable: bool, header: &str) -> Result<Stage> {
    open_text(
        dir,
        &format!(
            r#"#usda 1.0
{header}class "Lib"
{{
    def "P"
    {{
        def "Body" {{}}
    }}
}}
over "W"
{{
    def "A" (
        instanceable = false
        references = </Lib/P>
    ) {{}}
    def "B" (
        instanceable = {b_instanceable}
        references = </Lib/P>
    ) {{}}
}}
"#
        ),
    )
}

/// A prototype a read composes while a sink listens reaches the sink as a
/// discovery, at the next delivery: an edit whose instance joins it resyncs
/// the instance alone.
#[test]
fn read_mint_recomposed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = two_referrers(&dir, true, "")?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/W/B")?.prototype()?.expect("/W/B is an instance");
    stage.prim("/W/A")?.set_instanceable(true)?;
    assert_eq!(notices.borrow().resynced, paths(&["/W/A"]));
    assert!(notices.borrow().recomposed.is_empty());
    assert_eq!(notices.borrow().discovered, [prototype]);
    Ok(())
}

/// An edit that gives a prototype its first instance resyncs the prototype
/// it composes, as C++ `UsdStage` names every prototype its
/// `Usd_InstanceCache` adds; a second instance joining it then resyncs the
/// instance alone.
#[test]
fn new_prototype_notified() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = two_referrers(&dir, false, "")?;
    assert!(stage.prototypes()?.is_empty());
    let (notices, _sink) = capture_notices(&stage);
    stage.prim("/W/A")?.set_instanceable(true)?;
    let prototype = first_prototype(&stage)?;
    assert_eq!(notices.borrow().resynced, [sdf::path("/W/A")?, prototype.clone()]);
    assert!(
        notices.borrow().discovered.is_empty(),
        "an edit's prototype is a change"
    );
    notices.borrow_mut().resynced.clear();
    stage.prim("/W/B")?.set_instanceable(true)?;
    assert_eq!(stage.prim("/W/B")?.prototype()?, Some(prototype));
    assert_eq!(notices.borrow().resynced, paths(&["/W/B"]));
    Ok(())
}

/// A prototype a read composed is covered by a `/` resync, as the edit
/// retired and took it back: an instance joining it afterwards resyncs the
/// instance alone.
#[test]
fn root_resync_covers_read() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = selecting_referrers(&dir)?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/W/B")?.prototype()?.expect("/W/B is an instance");
    select_v2(&stage)?;
    assert_eq!(notices.borrow().resynced, paths(&["/"]));
    assert!(notices.borrow().discovered.is_empty());
    notices.borrow_mut().resynced.clear();
    stage.prim("/W/A")?.set_instanceable(true)?;
    assert_eq!(stage.prim("/W/A")?.prototype()?, Some(prototype));
    assert_eq!(notices.borrow().resynced, paths(&["/W/A"]));
    Ok(())
}

/// An edit that resyncs the subtree a read found covers the find. The edit
/// drops the prototype the read composed under it, and its settling gives
/// the prototype its source again, which its notice names, as C++ names
/// each prototype that changes its source: told as a change, the prototype
/// is no discovery after it.
#[test]
fn edit_covers_read_find() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = forgotten_failure(&dir, &format!("{{\n{INSTANCE_OF_T}}}\n"))?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/F/I")?.prototype()?.expect("/F/I is an instance");
    stage.prim("/F")?.set_active(true)?;
    assert_eq!(notices.borrow().resynced, [sdf::path("/F")?, prototype]);
    assert!(notices.borrow().recomposed.is_empty());
    assert!(notices.borrow().discovered.is_empty());
    Ok(())
}

/// Edits a sink makes while it hears a notice reconcile one at a time, each
/// naming what its own settling composed, as C++ processes each change as it
/// lands: activating `/W` composes no prototype, and the instance made next
/// names its own.
#[test]
fn sink_edits_attributed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = two_referrers(&dir, false, "")?;
    let commits: Rc<RefCell<Vec<Vec<sdf::Path>>>> = Rc::default();
    let fired = Rc::new(Cell::new(false));
    let (log, once) = (commits.clone(), fired.clone());
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |stage: &Stage, change: &ObjectsChanged<'_>| {
            log.borrow_mut().push(change.resynced.to_vec());
            if !once.replace(true) {
                stage.prim("/W").unwrap().set_active(true).unwrap();
                stage.prim("/W/A").unwrap().set_instanceable(true).unwrap();
            }
        })),
        complete: true,
        ..Default::default()
    })?;
    stage.define_prim("/Trigger")?;
    let prototype = first_prototype(&stage)?;
    assert_eq!(
        *commits.borrow(),
        [
            paths(&["/Trigger"]),
            paths(&["/W"]),
            vec![sdf::path("/W/A")?, prototype]
        ]
    );
    Ok(())
}

/// A prim whose composition cannot be read stops only its own walk: the
/// instance beside it registers, with the prototype nested in its own, in
/// the commit that resynced them, and an instance joining the outer
/// prototype later resyncs the instance alone.
#[test]
fn nested_spared_by_failure() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Inner" (
            instanceable = true
            references = </Geo>
        ) {}
    }
}
def "Geo"
{
    def "m" {}
}
def "W"
{
    def "A" (
        instanceable = true
        references = </Lib/P>
    ) {}
    def "Z" {}
}
def "B" (
    instanceable = false
    references = </Lib/P>
) {}
"#,
    )?;
    let z = sdf::path("/W/Z")?;
    stage.root_layer().edit(|e| {
        e.data_mut()
            .set_field(&z, "active", vt::Value::String("nope".to_string()));
        Ok(())
    })?;
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/W")?.set_active(true)?;
    let outer = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
    let inner = stage
        .prim("/W/A/Inner")?
        .prototype()?
        .expect("/W/A/Inner is an instance");
    let resynced = notices.borrow().resynced.clone();
    assert_eq!(resynced.len(), 3, "{resynced:?}");
    assert!(resynced.contains(&outer) && resynced.contains(&inner), "{resynced:?}");
    notices.borrow_mut().resynced.clear();
    stage.prim("/B")?.set_instanceable(true)?;
    stage.flush()?;
    assert_eq!(notices.borrow().resynced, paths(&["/B"]));
    assert!(
        notices.borrow().recomposed.is_empty(),
        "{:?}",
        notices.borrow().recomposed
    );
    Ok(())
}

/// What a read found is composed with what it found, after the edit's own
/// walk: the prototype nested in one a read composed goes out with the
/// read's, a discovery too, and the edit's commit names neither.
#[test]
fn read_nested_discovered() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Inner" (
            instanceable = true
            references = </Geo>
        ) {}
    }
}
def "Geo"
{
    def "m" {}
}
def "A" (
    instanceable = true
    references = </Lib/P>
) {}
"#,
    )?;
    let (notices, _sink) = capture_complete(&stage);
    let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    stage.define_prim("/Z")?;
    assert_eq!(notices.borrow().resynced, paths(&["/Z"]));
    let prototypes = stage.prototypes()?;
    assert_eq!(prototypes.len(), 2, "{prototypes:?}");
    // The read discovered the outer prototype; the work it left composed
    // the nested one after it, which the read discovered as well.
    let notices = notices.borrow();
    assert!(notices.recomposed.is_empty(), "{:?}", notices.deliveries);
    assert_eq!(notices.discovered, prototypes, "{:?}", notices.deliveries);
    assert!(prototypes.contains(&outer));
    Ok(())
}

/// A prim whose composition cannot be read waits for its own repair, and
/// spares its siblings: the instance beside it registers in the commit
/// that resynced it, and once the prim reads again, its own prototype is
/// named exactly once.
#[test]
fn failed_prim_spares_siblings() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" {}
    }
    def "Q"
    {
        def "Leg" {}
    }
}
def "W"
{
    def "A" (
        instanceable = true
        references = </Lib/Q>
    ) {}
    def "B" (
        instanceable = true
        references = </Lib/P>
    ) {}
}
"#,
    )?;
    let a = sdf::path("/W/A")?;
    let set_active = |value: vt::Value| {
        stage.root_layer().edit(|e| {
            e.data_mut().set_field(&a, "active", value);
            Ok(())
        })
    };
    set_active(vt::Value::String("nope".to_string()))?;
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/W")?.set_active(true)?;
    let sibling = stage.prim("/W/B")?.prototype()?.expect("/W/B is an instance");
    assert_eq!(notices.borrow().resynced, [sdf::path("/W")?, sibling]);
    set_active(vt::Value::Bool(true))?;
    stage.flush()?;
    let repaired = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
    let heard = notices.borrow();
    let named = heard
        .resynced
        .iter()
        .chain(&heard.recomposed)
        .filter(|path| **path == repaired)
        .count();
    assert_eq!(named, 1, "{heard:?}");
    Ok(())
}

/// A library class whose `Q` holds a nested instance, and the instance `/A`
/// of its `P`, for the edits that retarget `/A`.
const RETARGET: &str = r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" {}
    }
    def "Q"
    {
        def "Inner" (
            instanceable = true
            references = </Geo>
        ) {}
    }
}
def "Geo"
{
    def "m" {}
}
def "A" (
    instanceable = true
    references = </Lib/P>
) {}
"#;

/// Retargeting an instance names its new prototype and the one nested in
/// it, in the commit that retargeted it.
#[test]
fn retarget_names_nested() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, RETARGET)?;
    let retired = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/A")?.references().set([sdf::Reference {
        prim_path: sdf::path("/Lib/Q")?,
        ..Default::default()
    }])?;
    let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    let inner = stage.prim("/A/Inner")?.prototype()?.expect("/A/Inner is an instance");
    let resynced = notices.borrow().resynced.clone();
    for path in [sdf::path("/A")?, retired, outer, inner] {
        assert!(resynced.contains(&path), "{path} in {resynced:?}");
    }
    assert!(notices.borrow().discovered.is_empty(), "a changed source is a change");
    Ok(())
}

/// A read that composes an instance names its prototype, and the one nested
/// in it, with what the read found, at the first flush, and no flush after
/// names them again.
#[test]
fn flush_names_read_nested() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, &RETARGET.replace("</Lib/P>", "</Lib/Q>"))?;
    let (notices, _sink) = capture_notices(&stage);
    let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    stage.flush()?;
    stage.flush()?;
    let inner = stage.prim("/A/Inner")?.prototype()?.expect("/A/Inner is an instance");
    stage.flush()?;
    let notices = notices.borrow();
    let found: Vec<&sdf::Path> = notices.recomposed.iter().chain(&notices.discovered).collect();
    for prototype in [&outer, &inner] {
        let named = found.iter().filter(|path| **path == prototype).count();
        assert_eq!(named, 1, "{prototype} in {found:?}");
    }
    Ok(())
}

/// A prim a walk's load drops composes in the same settlement, and the
/// instance it then holds is named once: walking `/G` joins `t.usda`, which
/// forgets the failure `/F` recorded for `m.usda`, now holding the instance
/// `New`.
#[test]
fn load_resync_names_new() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\"\n{\n    def \"C\" {}\n}\n",
    )?;
    let m = dir.path().join("m.usda");
    let stage = open_text(
        &dir,
        &format!(
            "#usda 1.0\ndef \"F\" (\n    references = @{}@\n) {{}}\ndef \"G\"\n{{\n{INSTANCE_OF_T}}}\n",
            m.display()
        ),
    )?;
    assert!(stage.prim("/F")?.is_valid()?);
    assert!(stage.prim("/G")?.is_valid()?);
    fs::write(
        &m,
        "#usda 1.0\n(\n    defaultPrim = \"M\"\n)\ndef \"M\"\n{\n    def \"New\" (\n        instanceable = true\n        references = @t.usda@</P/C>\n    ) {}\n}\n",
    )?;
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/G")?.set_instanceable(false)?;
    stage.flush()?;
    let new = stage.prim("/F/New")?.prototype()?.expect("/F/New is an instance");
    let heard = notices.borrow();
    let named = heard
        .resynced
        .iter()
        .chain(&heard.recomposed)
        .filter(|path| **path == new)
        .count();
    assert_eq!(named, 1, "{heard:?}");
    Ok(())
}

/// A library class and an inactive `/W` holding an instance of it.
const COLD: &str = r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" {}
    }
}
def "W" (
    active = false
)
{
    def "A" (
        instanceable = true
        references = </Lib/P>
    ) {}
}
"#;

/// A resync of a subtree nothing has read names no prototype beneath it by
/// default: the stage composes nothing there, and the read that first
/// reaches the instance names its prototype, once.
#[test]
fn cold_resync_lazy() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, COLD)?;
    let (notices, _sink) = capture_notices(&stage);
    stage.prim("/W")?.set_active(true)?;
    assert_eq!(notices.borrow().resynced, paths(&["/W"]));
    let prototype = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
    stage.flush()?;
    assert_eq!(notices.borrow().resynced, paths(&["/W"]));
    assert!(notices.borrow().recomposed.is_empty());
    assert_eq!(notices.borrow().discovered, [prototype]);
    Ok(())
}

/// A sink asking for complete prototype notices hears the prototype beneath
/// a cold resync in the edit's own commit.
#[test]
fn cold_resync_complete() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, COLD)?;
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/W")?.set_active(true)?;
    let prototype = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
    stage.flush()?;
    assert_eq!(notices.borrow().resynced, [sdf::path("/W")?, prototype]);
    assert!(notices.borrow().recomposed.is_empty());
    Ok(())
}

/// `find_loadable` leaves the population as it was: a prototype registered
/// before it is the same root after it, a failure recorded under it is
/// unchanged, and no notice names a prototype root.
#[test]
fn find_loadable_keeps_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("w.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"R\"\n)\ndef \"R\"\n{\n    def \"I\" (\n        instanceable = true\n        references = @lib.usda@</Q>\n    ) {}\n}\n",
    )?;
    fs::write(
        dir.path().join("lib.usda"),
        "#usda 1.0\ndef \"P\"\n{\n    def \"Broken\" (references = @missing.usda@) {}\n}\ndef \"Q\"\n{\n    def \"Leg\" {}\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" (\n    instanceable = true\n    references = @lib.usda@</P>\n) {}\ndef \"B\" (references = @lib.usda@</P>) {}\ndef \"W\" (payload = @w.usda@) {}\n",
    )?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    let registered = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    assert!(stage.prim("/A/Broken")?.is_valid()?);
    let errors = stage.composition_errors().len();
    assert!(errors > 0, "the missing reference is recorded");
    let (notices, _sink) = capture_notices(&stage);
    let loadable = stage.find_loadable("/")?;
    assert!(loadable.contains(&sdf::path("/W")?), "{loadable:?}");
    stage.flush()?;
    assert_eq!(stage.prim("/A")?.prototype()?, Some(registered));
    assert_eq!(stage.composition_errors().len(), errors);
    let heard = notices.borrow();
    let named: Vec<_> = heard
        .resynced
        .iter()
        .chain(&heard.recomposed)
        .chain(&heard.load_rules)
        .filter(|path| is_prototype(path) && path.parent().is_some_and(|parent| parent.is_abs_root()))
        .collect();
    assert!(named.is_empty(), "{heard:?}");
    drop(heard);
    // The prototype stays the stage's own, so an instance joining it later
    // resyncs the instance alone.
    notices.borrow_mut().resynced.clear();
    stage.prim("/B")?.set_instanceable(true)?;
    let resynced = notices.borrow().resynced.clone();
    assert!(resynced.contains(&sdf::path("/B")?), "{resynced:?}");
    let roots = resynced
        .iter()
        .filter(|path| is_prototype(path) && path.parent().is_some_and(|parent| parent.is_abs_root()));
    assert_eq!(roots.count(), 0, "{resynced:?}");
    Ok(())
}

/// A walk that fails on a prim whose composition cannot be read names the
/// prototypes it reached before: the `active` of `/W/Z` holds a string.
#[test]
fn partial_walk_names_reached() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" {}
    }
}
def "W"
{
    def "A" (
        instanceable = true
        references = </Lib/P>
    ) {}
    def "Z" {}
}
"#,
    )?;
    let z = sdf::path("/W/Z")?;
    stage.root_layer().edit(|e| {
        e.data_mut()
            .set_field(&z, "active", vt::Value::String("nope".to_string()));
        Ok(())
    })?;
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/W")?.set_active(true)?;
    let resynced = notices.borrow().resynced.clone();
    assert_eq!(resynced.len(), 2, "{resynced:?}");
    assert_eq!(resynced[0], sdf::path("/W")?);
    assert!(is_prototype(&resynced[1]), "{resynced:?}");
    Ok(())
}

/// An instance joining a prototype that existed before any sink listened
/// resyncs only the instance.
#[test]
fn joined_prototype_quiet() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = two_referrers(&dir, true, "")?;
    let prototype = first_prototype(&stage)?;
    let (notices, _sink) = capture_notices(&stage);
    stage.prim("/W/A")?.set_instanceable(true)?;
    assert_eq!(stage.prim("/W/A")?.prototype()?, Some(prototype));
    assert_eq!(notices.borrow().resynced, paths(&["/W/A"]));
    Ok(())
}

/// A load whose payload holds instances resyncs the prototype they compose
/// along with the payload's subtree, whether or not another prototype exists
/// before it.
#[test]
fn load_notifies_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
(
    defaultPrim = "asset"
)
def "asset"
{
    def "i0" (
        instanceable = true
        references = </rock>
    ) {}
    def "i1" (
        instanceable = true
        references = </rock>
    ) {}
}
def "rock"
{
    def "geo" {}
}
"#,
    )?;
    for existing in [false, true] {
        let other = match existing {
            true => "def \"o0\" ( instanceable = true\n references = </other> ) {}\ndef \"other\" { def \"x\" {} }\n",
            false => "",
        };
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            format!("#usda 1.0\ndef \"world\"\n{{\n    def \"a\" ( payload = @./asset.usda@ ) {{}}\n}}\n{other}"),
        )?;
        let stage = Stage::builder()
            .load(InitialLoadSet::LoadNone)
            .open(root.to_str().unwrap())?;
        let before = stage.prototypes()?;
        assert_eq!(before.len(), usize::from(existing));
        let (notices, _sink) = capture_complete(&stage);
        stage.load("/world/a", LoadPolicy::WithDescendants)?;
        let added: Vec<sdf::Path> = stage
            .prototypes()?
            .into_iter()
            .filter(|prototype| !before.contains(prototype))
            .collect();
        assert_eq!(added.len(), 1);
        let mut expected = added;
        expected.push(sdf::path("/world/a")?);
        let notices = notices.borrow();
        assert_eq!(notices.load_rules, expected, "with a prototype before: {existing}");
        assert_eq!(notices.load_rules_ruled, paths(&["/world"]));
    }
    Ok(())
}

/// A read whose loads drop prims reports them at the next delivery, naming
/// the prototype the read composed while a sink listened: reading `/F/I`
/// joins `t.usda`, which forgets the failure `/F` recorded for `m.usda`, now
/// written, and drops `/F`.
#[test]
fn read_prototype_notified() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = forgotten_failure(&dir, &format!("{{\n{INSTANCE_OF_T}}}\n"))?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/F/I")?.prototype()?.expect("/F/I is an instance");
    stage.flush()?;
    assert_eq!(notices.borrow().recomposed, paths(&["/F"]));
    assert_eq!(notices.borrow().discovered, slice::from_ref(&prototype));
    // One notice carries both, the repaired `/F` a change and the prototype
    // a discovery, as for a drained edit (`read_prototype_before_edit`).
    assert_eq!(
        notices.borrow().deliveries,
        [("recomposed", paths(&["/F"])), ("discovered", vec![prototype])]
    );
    Ok(())
}

/// What a read found, and the prototype it composed, go out in the
/// recomposed notice after an edit's own notice, which names neither: the
/// prototype is named once, there.
#[test]
fn read_prototype_before_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = forgotten_failure(&dir, &format!("{{\n{INSTANCE_OF_T}}}\n"))?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/F/I")?.prototype()?.expect("/F/I is an instance");
    stage.define_prim("/Z")?;
    assert_eq!(notices.borrow().resynced, paths(&["/Z"]));
    assert_eq!(notices.borrow().recomposed, paths(&["/F"]));
    assert_eq!(notices.borrow().discovered, slice::from_ref(&prototype));
    // The edit's record comes first, then what it changed, then what the
    // drain found, in one notice: the repaired `/F`, a real invalidation,
    // and the prototype the read composed for the first time, labelled a
    // discovery.
    assert_eq!(
        notices.borrow().deliveries,
        [
            ("after_commit", Vec::new()),
            ("objects", paths(&["/Z"])),
            ("recomposed", paths(&["/F"])),
            ("discovered", vec![prototype])
        ]
    );
    Ok(())
}

/// A prototype a read composed whose last instance an edit removes before
/// the next delivery is reported by the edit, retired, and never after as
/// a discovery.
#[test]
fn read_prototype_retired() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"Geo\"\n{\n    def \"m\" {}\n}\ndef \"A\" (\n    instanceable = true\n    references = </Geo>\n) {}\n",
    )?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    stage.remove_prim("/A")?;
    assert!(stage.prototypes()?.is_empty());
    let notices = notices.borrow();
    assert!(notices.resynced.contains(&prototype), "{:?}", notices.deliveries);
    assert!(notices.discovered.is_empty(), "{:?}", notices.deliveries);
    Ok(())
}

/// An edit whose instance joins a prototype a read composed resyncs the
/// instance alone: the prototype goes out with what the read found.
#[test]
fn edit_joins_read_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = forgotten_failure(
        &dir,
        &format!("{{\n{INSTANCE_OF_T}}}\ndef \"Z\" (\n    instanceable = false\n    references = @t.usda@\n) {{}}\n"),
    )?;
    let (notices, _sink) = capture_notices(&stage);
    let prototype = stage.prim("/F/I")?.prototype()?.expect("/F/I is an instance");
    stage.prim("/Z")?.set_instanceable(true)?;
    assert_eq!(stage.prim("/Z")?.prototype()?, Some(prototype.clone()));
    assert_eq!(notices.borrow().resynced, paths(&["/Z"]));
    assert_eq!(notices.borrow().recomposed, paths(&["/F"]));
    assert_eq!(notices.borrow().discovered, [prototype]);
    Ok(())
}

/// A spec authored under an instance, at a name its prototype has no prim
/// for, composes nothing itself: the notice still names the prototype the
/// walk registered on the way to it.
#[test]
fn missing_proxy_names_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = two_referrers(&dir, true, "")?;
    let (notices, _sink) = capture_complete(&stage);
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/W/B/Missing", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    let prototype = first_prototype(&stage)?;
    let resynced = notices.borrow().resynced.clone();
    assert!(resynced.contains(&prototype), "{resynced:?}");
    assert!(!stage.prim("/W/B/Missing")?.is_valid()?);
    Ok(())
}

/// A resync at a path under an instance, a spec appearing there in a local
/// layer, composes in that instance's prototype: the notice names the
/// prototype, and the one the composed path mints for the instance nested
/// in it.
#[test]
fn proxy_resync_names_prototypes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" (
            instanceable = true
            references = </Geo>
        ) {}
    }
}
def "Geo"
{
    def "m" {}
}
over "W"
{
    def "A" (
        instanceable = true
        references = </Lib/P>
    ) {}
}
"#,
    )?;
    let (notices, _sink) = capture_complete(&stage);
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/W/A/Body", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    let resynced = notices.borrow().resynced.clone();
    assert!(resynced.contains(&sdf::path("/W/A/Body")?), "{resynced:?}");
    let prototypes = stage.prototypes()?;
    assert_eq!(prototypes.len(), 2, "{prototypes:?}");
    for prototype in prototypes {
        assert!(resynced.contains(&prototype), "{resynced:?}");
    }
    Ok(())
}

/// A direct edit of a referenced layer walks only the stage prims it
/// resyncs: a prim the edit defines in that layer's own namespace is not the
/// stage's instance of the same path, whose prototype stays unregistered.
#[test]
fn layer_paths_not_walked() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("x.usda"), "#usda 1.0\ndef \"Source\" {}\n")?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "R" (
    references = @x.usda@</Source>
) {}
def "Other" (
    instanceable = true
    references = </Lib>
) {}
class "Lib"
{
    def "c" {}
}
"#,
    )?;
    assert!(stage.prim("/R")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    let x = identifier_by_leaf(&stage, "x.usda");
    stage.layer(&x)?.expect("x.usda is loaded").edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Other", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    assert!(stage.prim("/R")?.is_valid()?);
    let resynced = notices.borrow().resynced.clone();
    assert!(!resynced.iter().any(is_prototype), "{resynced:?}");
    Ok(())
}

/// A variable selecting another root sublayer resyncs `/` alone, which
/// stands for the prototype the walk of the stage then composes and for the
/// one the edit retired, as C++ `UsdStage::_ProcessPendingChanges` prunes
/// the prototypes `UsdStage::_RecomposePrims` names beneath the
/// pseudo-root. Nothing is left to discover after it, whether a read
/// composed the prototype first or not.
#[test]
fn root_resync_names_root() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for read_first in [false, true] {
        let stage = selecting_referrers(&dir)?;
        if read_first {
            first_prototype(&stage)?;
        }
        let (notices, _sink) = capture_complete(&stage);
        select_v2(&stage)?;
        stage.flush()?;
        assert_eq!(notices.borrow().resynced, paths(&["/"]), "read first: {read_first}");
        assert!(notices.borrow().discovered.is_empty(), "read first: {read_first}");
    }
    Ok(())
}

/// A spec of a composed prim appearing on the way to an attribute is changed
/// info, not a resync (C++ `PcpChanges::DidChangeSpecs`): nothing walks the
/// prim's subtree, the instance beneath it stays uncomposed, and the notice
/// names no prototype.
#[test]
fn spec_resync_leaves_subtree() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let session = dir.path().join("session.usda");
    fs::write(&session, "#usda 1.0\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" {}
    }
}
def "W"
{
    def "A" (
        instanceable = true
        references = </Lib/P>
    ) {}
    def "Z" {}
}
"#,
    )?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    assert!(stage.prim("/W/Z")?.is_valid()?);
    let a = sdf::path("/W/A")?;
    assert_eq!(stage.index_revision(&a), None, "nothing composed the instance");
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    stage.set_edit_target(EditTarget::for_layer(session_id))?;
    let (notices, _sink) = capture_complete(&stage);
    stage.create_attribute("/W.x", sdf::ValueTypeName::DOUBLE)?;
    assert_eq!(notices.borrow().resynced, paths(&["/W.x"]));
    assert!(notices.borrow().changed_info_only.contains(&sdf::path("/W")?));
    assert_eq!(stage.index_revision(&a), None, "nothing walks the subtree");
    Ok(())
}

/// The prims an edit's delivery walk drops are reported before the delivery
/// ends: the walk of `/G` reaches its instance and joins `t.usda`, which
/// forgets the failure `/F` recorded for `m.usda`, written after the open,
/// and drops `/F`.
#[test]
fn walk_drops_reported() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = forgotten_failure(&dir, &format!("{{}}\ndef \"G\"\n{{\n{INSTANCE_OF_T}}}\n"))?;
    assert!(stage.prim("/G")?.is_valid()?);
    let (notices, _sink) = capture_complete(&stage);
    stage.prim("/G")?.set_instanceable(false)?;
    let prototype = first_prototype(&stage)?;
    assert_eq!(notices.borrow().resynced, [sdf::path("/G")?, prototype]);
    assert_eq!(notices.borrow().recomposed, paths(&["/F"]));
    Ok(())
}

/// An instance moving onto a prototype whose own source goes in the same edit
/// keeps that prototype's work: the moved instance takes the root back, and
/// the work the retired prototype held there settles, so its composition
/// errors stay reported without a query.
#[test]
fn prototype_root_taken_back() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" (
    references = </S1>
    instanceable = true
) {}
def "B" (
    references = </S2>
    instanceable = true
) {}
def "S1" {
    def "C" {}
}
def "S2" {
    def "C" (
        references = @missing.usda@</X>
    ) {}
}
"#,
    )?;
    assert!(stage.prim("/A/C")?.is_valid()?);
    assert!(stage.prim("/B/C")?.is_valid()?);
    let kept = stage.prim("/B")?.prototype()?.expect("an instance");
    assert_eq!(unresolved_layer_count(&stage, "missing.usda"), 1);

    let root_id = stage.root_layer().identifier().to_owned();
    stage.edit_layer(&root_id, |e| {
        let references = sdf::ReferenceListOp::explicit([sdf::Reference {
            prim_path: sdf::Path::new("/S2")?,
            ..Default::default()
        }]);
        e.prim_mut("/A")?
            .expect("/A is authored")
            .set("references", vt::Value::ReferenceListOp(references));
        e.remove_spec(&sdf::Path::new("/B")?)?;
        Ok(())
    })?;

    assert_eq!(
        unresolved_layer_count(&stage, "missing.usda"),
        1,
        "the prototype's work settles where it was"
    );
    assert_eq!(stage.prim("/A")?.prototype()?, Some(kept));
    Ok(())
}

/// The same move onto the first prototype, whose source holds the error: the
/// root taken back is the one whose instance goes, and its work still
/// settles.
#[test]
fn prototype_root_kept_reversed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" (
    references = </S1>
    instanceable = true
) {}
def "B" (
    references = </S2>
    instanceable = true
) {}
def "S1" {
    def "C" (
        references = @missing.usda@</X>
    ) {}
}
def "S2" {
    def "C" {}
}
"#,
    )?;
    assert!(stage.prim("/A/C")?.is_valid()?);
    assert!(stage.prim("/B/C")?.is_valid()?);
    let kept = stage.prim("/A")?.prototype()?.expect("an instance");
    assert_eq!(unresolved_layer_count(&stage, "missing.usda"), 1);

    let root_id = stage.root_layer().identifier().to_owned();
    stage.edit_layer(&root_id, |e| {
        let references = sdf::ReferenceListOp::explicit([sdf::Reference {
            prim_path: sdf::Path::new("/S1")?,
            ..Default::default()
        }]);
        e.prim_mut("/B")?
            .expect("/B is authored")
            .set("references", vt::Value::ReferenceListOp(references));
        e.remove_spec(&sdf::Path::new("/A")?)?;
        Ok(())
    })?;

    assert_eq!(
        unresolved_layer_count(&stage, "missing.usda"),
        1,
        "the prototype's work settles where it was"
    );
    assert_eq!(stage.prim("/B")?.prototype()?, Some(kept));
    Ok(())
}

/// An instance of a removed prototype's key that nothing has queried yet
/// does not take the root back: settlement registers only the instances it
/// knows, so `/Z` gets a fresh prototype and the old one's cached error goes
/// until `/Z`'s descendant composes. C++ keeps the root, composing every prim
/// within the change (see the `TODO` in `IndexCache::settle_pass`).
#[test]
fn prototype_late_instance() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" (
    references = </S1>
    instanceable = true
) {}
def "S1" {
    def "C" (
        references = @missing.usda@</X>
    ) {}
}
"#,
    )?;
    assert!(stage.prim("/A/C")?.is_valid()?);
    let first = stage.prim("/A")?.prototype()?.expect("an instance");
    assert_eq!(unresolved_layer_count(&stage, "missing.usda"), 1);

    let root_id = stage.root_layer().identifier().to_owned();
    stage.edit_layer(&root_id, |e| {
        e.remove_spec(&sdf::Path::new("/A")?)?;
        let mut z = sdf::PrimSpec::new(e.data_mut(), "/Z", sdf::Specifier::Def, "")?;
        z.set(
            "references",
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::explicit([sdf::Reference {
                prim_path: sdf::Path::new("/S1")?,
                ..Default::default()
            }])),
        );
        z.set("instanceable", true);
        Ok(())
    })?;

    assert_eq!(
        unresolved_layer_count(&stage, "missing.usda"),
        0,
        "the retired root's error goes with it"
    );
    assert_ne!(
        stage.prim("/Z")?.prototype()?,
        Some(first),
        "/Z mints a fresh prototype"
    );
    assert!(stage.prim("/Z/C")?.is_valid()?);
    assert_eq!(
        unresolved_layer_count(&stage, "missing.usda"),
        1,
        "composing /Z's descendant reports the error again"
    );
    Ok(())
}

/// An instance keeps its prototype when a load includes a payload an
/// ancestor authors, the payload adding no arc at the instance. It reaches
/// the instance as an ancestral arc, and C++ `PcpPrimIndex::HasAnyPayloads`
/// is set only by a payload the prim itself introduces.
#[test]
fn prototype_kept_ancestor_payload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("set.usda"),
        r#"#usda 1.0
over "set" {
    over "inst" {
        double side = 2
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
def "world" (
    payload = @./set.usda@</set>
) {
    def "other" {}
    def "inst" (
        references = </model>
        instanceable = true
    ) {}
}
def "model" (
    references = </base>
) {}
def "base" {}
"#,
    )?;
    let root = dir.path().join("root.usda");
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    let inst = stage.prim("/world/inst")?;
    let before = inst.prototype()?.expect("an instance");
    assert!(!stage.prim("/world")?.is_loaded()?);

    stage.load("/world/other", LoadPolicy::WithDescendants)?;

    assert!(stage.prim("/world")?.is_loaded()?, "the load includes the ancestor");
    assert_eq!(prop_names(&stage, "/world/inst")?, vec!["side"], "the payload composes");
    assert_eq!(inst.prototype()?, Some(before.clone()));
    assert_eq!(stage.prototypes()?, vec![before]);
    Ok(())
}

/// Loading `/` names the prototypes beside it, as C++
/// `UsdStage::LoadAndUnload` names each prototype it recomposed: the one it
/// retired and the one it composed for the instances.
#[test]
fn load_root_names_prototypes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("pay.usda"), "#usda 1.0\ndef \"P\" {}\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
class "Lib"
{
    def "P"
    {
        def "Body" {}
    }
}
def "W"
{
    def "A" (
        instanceable = true
        references = </Lib/P>
    ) {}
    def "L" (
        payload = @pay.usda@</P>
    ) {}
}
"#,
    )?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    let before = first_prototype(&stage)?;
    let (notices, _sink) = capture_complete(&stage);
    stage.load("/", LoadPolicy::WithDescendants)?;
    stage.flush()?;
    let after = first_prototype(&stage)?;
    let resynced = notices.borrow().load_rules.clone();
    assert_eq!(resynced.first(), Some(&sdf::Path::abs_root()), "{resynced:?}");
    assert!(resynced.contains(&before) && resynced.contains(&after), "{resynced:?}");
    Ok(())
}

/// Under `LoadNone`, a payload an instance authors gives it a prototype of
/// its own, and a payload opinion that composes no arc does not (C++
/// `PcpPrimIndex::HasAnyPayloads`).
#[test]
fn prototype_payload_opinions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("content.usda"),
        "#usda 1.0
def \"box\" {}
",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
def "plain" (
    references = </model>
    instanceable = true
) {}
def "deleting" (
    references = </model>
    delete payload = @./content.usda@</box>
    instanceable = true
) {}
def "payloaded" (
    references = </model>
    payload = @./content.usda@</box>
    instanceable = true
) {}
def "model" (
    references = </base>
) {}
def "base" {}
"#,
    )?;
    let root = dir.path().join("root.usda");
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    let plain = stage.prim("/plain")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/deleting")?.prototype()?, Some(plain.clone()));
    let payloaded = stage.prim("/payloaded")?.prototype()?.expect("an instance");
    assert_ne!(payloaded, plain);
    Ok(())
}

/// An invalid expression in the payload list of an unloaded prim is
/// reported, and the prim composes (C++ `_EvalNodePayloads` composes the
/// list before it consults the included payloads).
#[test]
fn unloaded_payload_expression_reported() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
def \"holder\" (
    payload = @`${MISSING}.usda`@</box>
) {}
",
    )?;
    let root = dir.path().join("root.usda");
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    assert!(stage.prim("/holder")?.is_valid()?);
    assert!(
        stage
            .composition_errors()
            .iter()
            .any(|error| matches!(error, pcp::CompositionDiagnostic::InvalidExpression { .. }))
    );
    Ok(())
}

/// A payload an ancestor of a sub-root reference target authors is not one
/// the referencing instance introduces (C++
/// `_BuildInitialPrimIndexFromAncestor` resets the flag behind
/// `PcpPrimIndex::HasAnyPayloads`). The instance shares a prototype with
/// one that differs only by that reference, whose target has no spec with
/// or without the payload.
#[test]
fn prototype_subroot_ancestor_payload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("content.usda"),
        "#usda 1.0
def \"box\" {}
",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
def "plain" (
    references = </model>
    instanceable = true
) {}
def "deep" (
    references = [</model>, </holder/child>]
    instanceable = true
) {}
def "holder" (
    payload = @./content.usda@</box>
) {}
def "model" (
    references = </base>
) {}
def "base" {}
"#,
    )?;
    let root = dir.path().join("root.usda");
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    let plain = stage.prim("/plain")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/deep")?.prototype()?, Some(plain));
    Ok(())
}

/// A variant selected on an instance beneath a reference composes the
/// prototype's children. Reordering them inside the variant reaches the
/// prototype's cached child, whose children the warmed proxy then lists in
/// the new order.
#[test]
fn prototype_variant_reorder() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
def "Base" {}
def "Asset" {
    def "I" (
        instanceable = true
        references = </Base>
        variants = { string v = "x" }
        prepend variantSets = "v"
    ) {
        variantSet "v" = {
            "x" { def "K" { def "A" {} def "B" {} } }
        }
    }
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" (references = @./asset.usda@</Asset>) {}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let children = |path: &str| -> Result<Vec<sdf::Path>> {
        Ok(stage.prim(path)?.children()?.iter().map(|c| c.path().clone()).collect())
    };
    let k = format!("{}/K", first_prototype(&stage)?);
    assert_eq!(children("/World/I/K")?, paths(&["/World/I/K/A", "/World/I/K/B"]));

    let asset = identifier_by_leaf(&stage, "asset.usda");
    stage.layer(&asset)?.expect("loaded").edit(|edit| {
        edit.data_mut().set_field(
            &sdf::path("/Asset/I{v=x}K")?,
            "primOrder",
            vt::Value::token_vec(["B", "A"]),
        );
        Ok(())
    })?;

    assert_eq!(children("/World/I/K")?, paths(&["/World/I/K/B", "/World/I/K/A"]));
    assert_eq!(children(&k)?, paths(&[&format!("{k}/B"), &format!("{k}/A")]));
    Ok(())
}

/// A cold direct query into a descendant of an instanceable reference (no prior
/// traversal) composes through the prototype, not an empty namespace: the
/// instance-proxy redirect is not memoized while the reference layer is still
/// being demanded.
#[test]
fn instance_proxy_cold_query() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let proto = dir.path().join("proto.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"Inst\" (\n        instanceable = true\n        references = @proto.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &proto,
        "#usda 1.0\n(\n    defaultPrim = \"Proto\"\n)\ndef \"Proto\" {\n    def \"Child\" {\n        custom double x = 3\n    }\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    // The first query is the descendant read; it must demand proto.usda, compose
    // the instance, and resolve through the prototype rather than memoizing an
    // identity redirect against the not-yet-loaded reference.
    assert_eq!(
        stage
            .attribute("/World/Inst/Child.x")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(3.0))
    );
    Ok(())
}

/// A reference target's `subLayers` expression resolves against the *referencing*
/// layer stack's variables: the root sets `${V}` but the target only authors the
/// expression, so the on-demand load must carry the referrer's composed
/// expression variables into the target's sublayer evaluation (the closer-to-root
/// referrer wins). Without them `${V}` is unresolved and the sublayer never loads.
#[test]
fn lazy_ref_inherited_expr_var() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::create_dir(dir.path().join("prod"))?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    let over = dir.path().join("prod").join("over.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    expressionVariables = { string V = \"prod\" }\n)\ndef \"P\" (\n    references = @target.usda@\n) {}\n",
    )?;
    fs::write(
        &target,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    subLayers = [@`\"${V}/over.usda\"`@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(&over, "#usda 1.0\ndef \"P\" {\n    custom double x = 9\n}\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(9.0)),
        "the target's `${{V}}` sublayer resolves against the referrer's variable"
    );
    Ok(())
}

/// A root-layer `subLayers` expression composes the layer it names: the
/// expression resolves against the root layer's own `expressionVariables`, so the
/// sublayer edge forms and its prims contribute (the demand path is exercised by
/// [`lazy_ref_inherited_expr_var`]; this covers the root-stack build).
#[test]
fn expr_sublayer_composes() -> Result<()> {
    let stage = Stage::open(fixture_path("expr_sublayer.usda"))?;
    assert_eq!(stage.layer_count(), 2, "root + the expression-resolved sublayer");
    assert_eq!(
        stage.root_prims()?.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
        ["World"],
        "the expression sublayer's prim composes onto the stage"
    );
    Ok(())
}

/// A layer stack's expression variables come from its root layer, not its
/// sublayers (C++ `PcpExpressionVariables`): a variable authored on a *sublayer*
/// is ignored. The root sublayers `a`; `a` defines `V` and sublayers `b`; `b`'s
/// `${V}` sublayer therefore does not resolve, so `leaf` never composes and `/P`
/// has no opinion.
#[test]
fn sublayer_expr_var_ignored() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let a = dir.path().join("a.usda");
    let b = dir.path().join("b.usda");
    let leaf = dir.path().join("leaf.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@a.usda@]\n)\n")?;
    fs::write(
        &a,
        "#usda 1.0\n(\n    expressionVariables = { string V = \"leaf\" }\n    subLayers = [@b.usda@]\n)\n",
    )?;
    fs::write(&b, "#usda 1.0\n(\n    subLayers = [@`\"${V}.usda\"`@]\n)\n")?;
    fs::write(&leaf, "#usda 1.0\ndef \"P\" {\n    custom double x = 7\n}\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        None,
        "`a` is a sublayer, so its `V` is ignored and `b`'s expression sublayer does not resolve"
    );
    Ok(())
}

/// A reference target's `${VAR}` sublayer resolves against a variable authored on
/// a *non-root* referencing layer. The root references `mid`; `mid` defines `V`
/// and references `target`; `target`'s `${V}` sublayer must resolve against
/// `mid`'s value — the variable is on neither `target` nor the root, so the
/// referrer's composed variables carried across the arc are what resolve it.
#[test]
fn cross_ref_expr_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let mid = dir.path().join("mid.usda");
    let target = dir.path().join("target.usda");
    let over = dir.path().join("over.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @mid.usda@\n) {}\n")?;
    fs::write(
        &mid,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    expressionVariables = { string V = \"over\" }\n)\ndef \"P\" (\n    references = @target.usda@\n) {}\n",
    )?;
    fs::write(
        &target,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(&over, "#usda 1.0\ndef \"P\" {\n    custom double x = 9\n}\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(9.0)),
        "the referrer's variable resolves the target's `${{V}}` sublayer"
    );
    Ok(())
}

/// One prim's two references reach the same not-yet-loaded target under
/// different expression-variable contexts, so both demands land in a single
/// load-barrier pass. The barrier opens the target for the first demand only;
/// the second context's instance must not intern against the half-wired graph —
/// its `${V}` sublayer would be silently dropped from the members forever — so
/// it waits a pass and reopens the target with its own variables.
#[test]
fn dual_context_same_pass() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"M\" (\n    references = [@s1.usda@, @s2.usda@]\n) {}\n",
    )?;
    for (name, sel) in [("s1.usda", "x"), ("s2.usda", "y")] {
        fs::write(
            dir.path().join(name),
            format!(
                "#usda 1.0\n(\n    defaultPrim = \"P\"\n    expressionVariables = {{ string V = \"{sel}\" }}\n)\ndef \"P\" (\n    references = @t.usda@\n) {{}}\n",
            ),
        )?;
    }
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(
        dir.path().join("x.usda"),
        "#usda 1.0\ndef \"P\" {\n    custom double vx = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("y.usda"),
        "#usda 1.0\ndef \"P\" {\n    custom double vy = 2\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/M.vx")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0)),
        "s1's V=x resolves the target's sublayer under the first arc"
    );
    assert_eq!(
        stage.attribute("/M.vy")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(2.0)),
        "s2's V=y resolves the target's sublayer under the second arc"
    );
    Ok(())
}

/// A variant selection written as a `${VAR}` expression follows an edit to the
/// variable: the prim that authors it and the child its variant defines both
/// recompose onto the newly selected variant.
#[test]
fn var_edit_reselects_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    expressionVariables = { string SEL = "hi" }
)
def "World" (
    variantSets = "v"
    variants = { string v = "`${SEL}`" }
)
{
    variantSet "v" = {
        "hi" {
            custom double x = 1
            def "Child" { custom double y = 1 }
        }
        "lo" {
            custom double x = 2
            def "Child" { custom double y = 2 }
        }
    }
}
"#,
    )?;
    assert_eq!(stage.attribute("/World.x")?.get::<f64>()?, Some(1.0));
    assert_eq!(stage.attribute("/World/Child.y")?.get::<f64>()?, Some(1.0));

    stage.root_layer().edit(|e| {
        e.set_expression_variables(HashMap::from([(
            "SEL".to_string(),
            vt::Value::String("lo".to_string()),
        )]))
    })?;

    assert_eq!(
        stage.attribute("/World.x")?.get::<f64>()?,
        Some(2.0),
        "the prim reselects"
    );
    assert_eq!(
        stage.attribute("/World/Child.y")?.get::<f64>()?,
        Some(2.0),
        "the child composes through the newly selected variant"
    );
    Ok(())
}

/// A runtime `expressionVariables` edit on the session layer newly selects a
/// root `${VAR}` sublayer that was never opened: the recompose records a
/// sublayer demand and the load barrier opens `b.usda` from disk, so the edit
/// alone swaps the composed selection.
#[test]
fn session_var_edit_loads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@`\"${WHICH}.usda\"`@]\n)\n")?;
    fs::write(
        &session,
        "#usda 1.0\n(\n    expressionVariables = { string WHICH = \"a\" }\n)\n",
    )?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\ndef \"A\" {\n    custom double x = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("b.usda"),
        "#usda 1.0\ndef \"B\" {\n    custom double y = 2\n}\n",
    )?;

    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, Some(1.0), "WHICH=a at open");
    assert_eq!(stage.attribute("/B.y")?.get::<f64>()?, None, "b.usda is not loaded");

    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    stage.layer(&session_id)?.expect("session layer is live").edit(|e| {
        e.set_expression_variables(HashMap::from([(
            "WHICH".to_string(),
            vt::Value::String("b".to_string()),
        )]))
    })?;
    assert_eq!(
        stage.attribute("/B.y")?.get::<f64>()?,
        Some(2.0),
        "the edit loads the newly selected b.usda"
    );
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        None,
        "a.usda's selection dropped"
    );
    Ok(())
}

/// A runtime `expressionVariables` edit on a reference target's root layer
/// re-selects its `${V}` sublayer: the target stack's recompose demands the
/// newly named layer and the load barrier opens it from disk.
#[test]
fn target_var_edit_loads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @t.usda@\n) {}\n")?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    expressionVariables = { string V = \"a\" }\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("b.usda"),
        "#usda 1.0\ndef \"P\" {\n    custom double y = 2\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/P.x")?.get::<f64>()?, Some(1.0), "V=a selects a.usda");

    let target_id = stage
        .layer_identifiers()
        .into_iter()
        .find(|id| FsPath::new(id).ends_with("t.usda"))
        .expect("t.usda is loaded");
    stage
        .layer(&target_id)?
        .expect("target layer is live")
        .edit(|e| e.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("b".to_string()))])))?;
    assert_eq!(
        stage.attribute("/P.y")?.get::<f64>()?,
        Some(2.0),
        "the edit loads the newly selected b.usda into the target stack"
    );
    Ok(())
}

/// An `expressionVariables` edit that changes a composed variable no prim
/// depends on drops no index and resyncs nothing, yet still names the affected
/// subtrees on the asset-path channel — the untracked value-time expression
/// reads. The root stack's users are every composed prim, so that channel
/// reports the pseudo-root.
#[test]
fn vars_edit_notifies_assets() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    expressionVariables = { string FREE = "x" }
)
def "Other" {
    custom double o = 1
}
"#,
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(1.0));
    let other = stage.index_revision(&sdf::path("/Other")?);
    assert!(other.is_some());

    let (notices, _sink) = capture_notices(&stage);
    stage.set_expression_variables(HashMap::from([(
        "FREE".to_string(),
        vt::Value::String("y".to_string()),
    )]))?;

    {
        let notices = notices.borrow();
        assert!(
            notices.resynced.is_empty(),
            "no prim recorded the variable, so nothing resynced, got {:?}",
            notices.resynced
        );
        assert_eq!(
            notices.asset_paths_resynced,
            paths(&["/"]),
            "the root stack's asset values may re-resolve stage-wide"
        );
        assert_eq!(
            notices.changed_info_only,
            paths(&["/"]),
            "the edit is an ordinary layer-metadata info change on the pseudo-root"
        );
    }
    assert_eq!(
        stage.index_revision(&sdf::path("/Other")?),
        other,
        "no prim recorded the variable, so its index survives the edit"
    );
    Ok(())
}

/// Authoring `expressionVariables` on a sublayer changes no stack's composed
/// set — only a stack root's variables contribute — so the edit publishes
/// nothing on either the resync or the asset-path channel and drops no index
/// (the C++ five-step diff's step-1 no-op).
#[test]
fn sublayer_vars_no_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@sub.usda@]\n)\n")?;
    fs::write(
        dir.path().join("sub.usda"),
        "#usda 1.0\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/P.x")?.get::<f64>()?, Some(1.0));
    let before = stage.index_revision(&sdf::path("/P")?);
    assert!(before.is_some());

    let (notices, _sink) = capture_notices(&stage);
    let sub_id = identifier_by_leaf(&stage, "sub.usda");
    stage
        .layer(&sub_id)?
        .expect("sublayer is live")
        .edit(|e| e.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("x".to_string()))])))?;

    // Reading drains the pending edit, delivering the composed change notice.
    assert_eq!(
        stage.index_revision(&sdf::path("/P")?),
        before,
        "no composed variable changed, so the index survives"
    );
    let notices = notices.borrow();
    assert!(
        notices.resynced.is_empty() && notices.asset_paths_resynced.is_empty(),
        "a vars edit that changed no composed set publishes nothing, got {notices:?}"
    );
    Ok(())
}

/// A referenced stack's own `expressionVariables` edit changes only that
/// stack's composed set, so the asset-path channel names exactly the prims
/// composing against it rather than the whole stage. Nothing resyncs — no prim
/// read the variable during composition — and the channel is load-bearing: the
/// value-time expression re-evaluates on the next read, so the prim the notice
/// named really does resolve to a different asset.
#[test]
fn target_vars_notify_referrer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Ref" (
    references = @t.usda@
) {}
def "Other" {
    custom double o = 1
}
"#,
    )?;
    fs::write(
        dir.path().join("t.usda"),
        r#"#usda 1.0
(
    defaultPrim = "P"
    expressionVariables = { string NAME = "a" }
)
def "P" {
    asset inputs:file = @`"./${NAME}.png"`@
}
"#,
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let evaluated = |stage: &Stage| -> Result<Option<String>> {
        Ok(stage
            .attribute("/Ref.inputs:file")?
            .get::<sdf::AssetPath>()?
            .and_then(|a| a.evaluated_path().map(str::to_string)))
    };
    assert_eq!(evaluated(&stage)?.as_deref(), Some("./a.png"));
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(1.0));

    let (notices, _sink) = capture_notices(&stage);
    let target_id = identifier_by_leaf(&stage, "t.usda");
    stage.layer(&target_id)?.expect("target layer is live").edit(|e| {
        e.set_expression_variables(HashMap::from([(
            "NAME".to_string(),
            vt::Value::String("b".to_string()),
        )]))
    })?;

    assert_eq!(
        evaluated(&stage)?.as_deref(),
        Some("./b.png"),
        "the value-time expression re-evaluates against the edited variables"
    );
    {
        let notices = notices.borrow();
        assert_eq!(
            notices.asset_paths_resynced,
            paths(&["/Ref"]),
            "only the prims composing against the edited stack may re-resolve"
        );
        assert!(
            notices.resynced.is_empty(),
            "no prim read the variable during composition, got {:?}",
            notices.resynced
        );
    }
    Ok(())
}

/// An `expressionVariables` edit on a referenced stack names the prims whose
/// own arcs read that stack, not their namespace descendants, nor a prim that
/// reads it only through an arc of the stack itself (`/Ref/D` beneath
/// `/Ref`); one on the root stack names `/` alone (C++ 26.08).
#[test]
fn root_and_external_vars_named() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Ref" (
    references = @t.usda@
) {
    def "Kid" (
        references = </Local>
    ) {}
}
def "Int" (
    references = </Local>
) {}
def "Local" {
    custom double l = 1
}
def "Other" {
    custom double o = 1
}
"#,
    )?;
    fs::write(
        dir.path().join("t.usda"),
        r#"#usda 1.0
(
    defaultPrim = "P"
    expressionVariables = { string NAME = "a" }
)
def "P" {
    def "C" {
        asset inputs:file = @`"./${NAME}.png"`@
    }
    def "D" (
        references = </E>
    ) {}
}
def "E" {}
"#,
    )?;
    for leaf in ["t.usda", "root.usda"] {
        let stage = Stage::open(root.to_str().unwrap())?;
        for path in ["/Ref/C", "/Ref/D", "/Ref/Kid", "/Int", "/Other"] {
            assert!(stage.prim(path)?.is_valid()?, "{path} composes");
        }
        let (notices, _sink) = capture_notices(&stage);
        let id = identifier_by_leaf(&stage, leaf);
        stage.layer(&id)?.expect("the layer is live").edit(|e| {
            e.set_expression_variables(HashMap::from([(
                "NAME".to_string(),
                vt::Value::String("b".to_string()),
            )]))
        })?;
        assert!(stage.prim("/Ref")?.is_valid()?);
        let expected = match leaf {
            "t.usda" => paths(&["/Ref"]),
            _ => paths(&["/"]),
        };
        assert_eq!(notices.borrow().asset_paths_resynced, expected, "{leaf}");
    }
    Ok(())
}

/// A culled node is a virtual dependency, which an `expressionVariables` edit
/// on its stack does not name: `/Mount` reads `leaf.usda` only through a
/// culled node at `/P/Child` (C++ 26.08 names no asset path).
#[test]
fn culled_vars_not_named() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Mount\" (\n    references = @mid.usda@</Parent/Child>\n) {}\n",
    )?;
    fs::write(
        dir.path().join("mid.usda"),
        "#usda 1.0\ndef \"Parent\" (\n    references = @leaf.usda@</P>\n) {\n    \
         def \"Child\" {\n        custom double c = 1\n    }\n}\n",
    )?;
    fs::write(
        dir.path().join("leaf.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string NAME = \"a\" }\n)\n\
         def \"P\" {\n    custom double p = 1\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/Mount.c")?.get::<f64>()?, Some(1.0));
    let (notices, _sink) = capture_notices(&stage);
    let leaf = identifier_by_leaf(&stage, "leaf.usda");
    stage.layer(&leaf)?.expect("the layer is live").edit(|e| {
        e.set_expression_variables(HashMap::from([(
            "NAME".to_string(),
            vt::Value::String("b".to_string()),
        )]))
    })?;
    assert!(stage.prim("/Mount")?.is_valid()?);
    let notices = notices.borrow();
    assert!(notices.asset_paths_resynced.is_empty(), "{notices:?}");
    Ok(())
}

/// An index a spec rebuilds still names what it reads: the first `over` at
/// the empty target `/Q` drops `/Ref` for rebuild, which composes it again
/// before the edit returns, with its registrations, so a variable edit on
/// `t.usda` then names `/Ref` (C++ 26.08).
#[test]
fn vars_after_rebuild_named() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"Ref\" (\n    references = @t.usda@</P>\n) {}\n")?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string NAME = \"a\" }\n)\n\
         def \"P\" (\n    references = </Q>\n) {\n    def \"C\" {\n        custom double c = 1\n    }\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/Ref/C.c")?.get::<f64>()?, Some(1.0));
    let (notices, _sink) = capture_notices(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    let before = stage.index_revision(&sdf::path("/Ref")?);
    stage.layer(&target)?.expect("the layer is live").edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Q", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    let after = stage.index_revision(&sdf::path("/Ref")?);
    assert!(
        after.is_some() && after != before,
        "the spec rebuilds /Ref before the edit returns: {before:?} -> {after:?}"
    );
    stage.layer(&target)?.expect("the layer is live").edit(|e| {
        e.set_expression_variables(HashMap::from([(
            "NAME".to_string(),
            vt::Value::String("b".to_string()),
        )]))
    })?;
    assert_eq!(notices.borrow().asset_paths_resynced, paths(&["/Ref"]));
    Ok(())
}

/// Instancing: two instances sharing a prototype are named at their own
/// roots. The shared `/__Prototype_N` root is not named: C++ remaps only the
/// paths strictly beneath an instance into its prototype, and the root holds
/// no asset value of its own. Only prims with an arc of their own into the
/// edited stacks are named, so `/__Prototype_1/Inner` is not. A prototype no
/// proxy query has materialized is absent: it has produced no asset value to
/// re-read.
///
/// C++ 26.08 names `/A`, `/B`, `/__Prototype_1/Nested` and `/__Prototype_2`
/// for this edit, and `/` alone for the same edit on the root layer: `/`
/// covers every prototype path once they are remapped (stage.cpp:4844).
// TODO: C++ also names each prototype an index beneath an instance serves
// (`GetPrimsInPrototypesUsingPrimIndexPath`), which adds the nested
// `/__Prototype_2`.
#[test]
fn instance_vars_notify_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "A" (
    references = @t.usda@
    instanceable = true
) {}
def "B" (
    references = @t.usda@
    instanceable = true
) {}
"#,
    )?;
    fs::write(
        dir.path().join("t.usda"),
        r#"#usda 1.0
(
    defaultPrim = "P"
    expressionVariables = { string NAME = "a" }
)
def "P" {
    def "Inner" { custom double y = 2 }
    def "Nested" (
        references = @u.usda@
        instanceable = true
    ) {}
}
"#,
    )?;
    fs::write(
        dir.path().join("u.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Q"
)
def "Q" {
    custom double z = 3
}
"#,
    )?;

    // Set `NAME` on `leaf`'s layer.
    let edit_vars = |stage: &Stage, leaf: &str| -> Result<()> {
        let id = identifier_by_leaf(stage, leaf);
        stage.layer(&id)?.expect("the layer is live").edit(|e| {
            e.set_expression_variables(HashMap::from([(
                "NAME".to_string(),
                vt::Value::String("b".to_string()),
            )]))
        })?;
        Ok(())
    };

    let stage = Stage::open(root.to_str().unwrap())?;
    // Query through both proxies so the shared prototype — and the nested
    // instance's own prototype — materialize.
    assert_eq!(stage.attribute("/A/Inner.y")?.get::<f64>()?, Some(2.0));
    assert_eq!(stage.attribute("/B/Inner.y")?.get::<f64>()?, Some(2.0));
    assert_eq!(stage.attribute("/A/Nested.z")?.get::<f64>()?, Some(3.0));

    // Set `NAME` on `t.usda`, whose stack both instances compose against.
    let (notices, _sink) = capture_notices(&stage);
    edit_vars(&stage, "t.usda")?;
    // Reading drains the pending edit, delivering the composed change notice.
    assert!(stage.prim("/A")?.is_valid()?);
    assert_eq!(
        notices.borrow().asset_paths_resynced,
        paths(&["/A", "/B", "/__Prototype_1/Nested"]),
        "both instance roots compose against the edited stack, and their shared \
         prototype's root is named at them; the missing `/__Prototype_2` is the \
         divergence the TODO above names"
    );

    // The root stack's variables reach every prim, so `/` alone is named, the
    // prototypes' paths included.
    let warm = Stage::open(root.to_str().unwrap())?;
    assert_eq!(warm.attribute("/A/Inner.y")?.get::<f64>()?, Some(2.0));
    assert_eq!(warm.attribute("/A/Nested.z")?.get::<f64>()?, Some(3.0));
    let (root_notices, _sink) = capture_notices(&warm);
    edit_vars(&warm, "root.usda")?;
    assert!(warm.prim("/A")?.is_valid()?);
    assert_eq!(root_notices.borrow().asset_paths_resynced, paths(&["/"]));

    // Batched with a `fallbackPrimTypes` edit that resyncs `/`, the variable
    // edit names no asset path: the resync covers each, prototypes included
    // (C++ 26.08 resyncs `/` and names none).
    let batched = Stage::open(root.to_str().unwrap())?;
    assert_eq!(batched.attribute("/A/Inner.y")?.get::<f64>()?, Some(2.0));
    assert_eq!(batched.attribute("/A/Nested.z")?.get::<f64>()?, Some(3.0));
    let (batch_notices, _sink) = capture_notices(&batched);
    let root_id = batched.root_layer().identifier().to_owned();
    let target_id = identifier_by_leaf(&batched, "t.usda");
    batched.batch_edit(&[&root_id, &target_id], |edits| {
        let fallbacks = vt::Dictionary::from([("Light".to_string(), vt::Value::token_vec(["Scope"]))]);
        edits[0]
            .pseudo_root_mut()?
            .set("fallbackPrimTypes", vt::Value::Dictionary(fallbacks));
        edits[1].set_expression_variables(HashMap::from([(
            "NAME".to_string(),
            vt::Value::String("b".to_string()),
        )]))?;
        Ok(())
    })?;
    assert!(batched.prim("/A")?.is_valid()?);
    {
        let notices = batch_notices.borrow();
        assert_eq!(notices.resynced, paths(&["/"]));
        assert!(notices.asset_paths_resynced.is_empty(), "{notices:?}");
    }

    // A stage where no proxy was ever queried materializes no prototype, so the
    // channel names only the instance roots that have composed.
    let cold = Stage::open(root.to_str().unwrap())?;
    assert!(cold.prim("/A")?.is_valid()?);
    assert!(cold.prim("/B")?.is_valid()?);
    let (cold_notices, _sink) = capture_notices(&cold);
    edit_vars(&cold, "t.usda")?;
    assert!(cold.prim("/A")?.is_valid()?);
    assert_eq!(cold_notices.borrow().asset_paths_resynced, paths(&["/A", "/B"]));
    Ok(())
}

/// A runtime session `expressionVariables` edit re-selects the session
/// region's own `${VAR}` sublayer: the session region re-resolves like any
/// stack region, so the newly selected layer loads on demand and the old
/// selection drops out of the membership.
#[test]
fn session_var_swap_loads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(&root, "#usda 1.0\n")?;
    fs::write(
        &session,
        "#usda 1.0\n(\n    expressionVariables = { string S = \"sa\" }\n    subLayers = [@`\"${S}.usda\"`@]\n)\n",
    )?;
    fs::write(
        dir.path().join("sa.usda"),
        "#usda 1.0\ndef \"SA\" {\n    custom double a = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("sb.usda"),
        "#usda 1.0\ndef \"SB\" {\n    custom double b = 2\n}\n",
    )?;

    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/SA.a")?.get::<f64>()?, Some(1.0), "S=sa at open");
    assert_eq!(stage.attribute("/SB.b")?.get::<f64>()?, None, "sb.usda is not loaded");

    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    stage.layer(&session_id)?.expect("session layer is live").edit(|e| {
        e.set_expression_variables(HashMap::from([("S".to_string(), vt::Value::String("sb".to_string()))]))
    })?;

    assert_eq!(
        stage.attribute("/SB.b")?.get::<f64>()?,
        Some(2.0),
        "the edit loads the newly selected session sublayer"
    );
    assert_eq!(
        stage.attribute("/SA.a")?.get::<f64>()?,
        None,
        "the old selection drops out of the session region"
    );
    Ok(())
}

/// `insert_layer` under the session root joins the session region at the next
/// rebuild — the region's membership is a sublayer walk, not the open-time
/// layer list — so the inserted layer's opinion composes.
#[test]
fn session_insert_layer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(&root, "#usda 1.0\n")?;
    fs::write(&session, "#usda 1.0\n")?;

    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    let extra = opinion_layer("extra.usda", 7.0)?;
    stage.insert_layer(&session_id, 0, extra, sdf::LayerOffset::IDENTITY)?;

    assert_eq!(
        stage.attribute("/A.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(7.0)),
        "the inserted session sublayer's opinion composes"
    );
    Ok(())
}

/// A session sublayer missing at open reports once and heals: the session
/// region re-derives the diagnostic per rebuild, so once the file appears and
/// a retry clears the failure memo, the layer loads and the report stops.
#[test]
fn session_missing_heals() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(&root, "#usda 1.0\n")?;
    fs::write(&session, "#usda 1.0\n(\n    subLayers = [@late.usda@]\n)\n")?;

    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    let errors = stage.composition_errors();
    assert_eq!(
        errors.len(),
        1,
        "one missing session sublayer, one diagnostic: {errors:?}"
    );
    assert!(matches!(
        &errors[0],
        pcp::CompositionDiagnostic::UnresolvedSublayer { .. }
    ));

    fs::write(
        dir.path().join("late.usda"),
        "#usda 1.0\ndef \"L\" {\n    custom double x = 4\n}\n",
    )?;
    // A retry clears the failure memo, requeueing the entry for the barrier.
    stage.retry_loads()?;
    assert_eq!(
        stage.attribute("/L.x")?.get::<f64>()?,
        Some(4.0),
        "the repaired session sublayer loads and composes"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "the healed entry stops reporting, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// Muting the session layer exposes the stage root's own `${VAR}` value, whose
/// selection was never opened: the mute's recompose demands it and the load
/// barrier brings it in.
#[test]
fn mute_exposes_selection_loads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    expressionVariables = { string WHICH = \"b\" }\n    subLayers = [@`\"${WHICH}.usda\"`@]\n)\n",
    )?;
    fs::write(
        &session,
        "#usda 1.0\n(\n    expressionVariables = { string WHICH = \"a\" }\n)\n",
    )?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\ndef \"A\" {\n    custom double x = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("b.usda"),
        "#usda 1.0\ndef \"B\" {\n    custom double y = 2\n}\n",
    )?;

    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(1.0),
        "the session's WHICH=a wins"
    );
    assert_eq!(stage.attribute("/B.y")?.get::<f64>()?, None, "b.usda is not loaded");

    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    let a = sdf::path("/A")?;
    let before = stage.index_revision(&a);
    assert!(before.is_some(), "reading /A.x composed its index");
    let (notices, _sink) = capture_notices(&stage);
    stage.mute_layer(session_id);
    // A session mute reaches the root layer and so every cached index. It names
    // each one rather than the pseudo-root: `/` stands for the whole cache only
    // when it was itself composed, and nothing here queried it. `/B` is on the
    // list because the miss above cached it.
    assert_eq!(notices.borrow().muting, paths(&["/A", "/B"]));
    // Muting a session layer is the one toggle that can move a stack's composed
    // expression variables, and it reaches every index composing against the root
    // layer stack — /A among them, though its own opinion comes from a sublayer.
    // That blanket is what lets the mute path discard its variable deltas without
    // losing the asset-path channel a composed-variable move would publish (see
    // `LayerGraph::recompose_for_mute`).
    assert_ne!(stage.index_revision(&a), before, "the mute dropped /A's index");
    assert_eq!(
        stage.attribute("/B.y")?.get::<f64>()?,
        Some(2.0),
        "muting the session exposes the root's WHICH=b and loads its selection"
    );
    Ok(())
}

/// A reference target that already joined the graph as a root-stack sublayer is
/// demanded under the empty root context: no contextual reopen runs, but the
/// mint's own recompose demands the `${V}` sublayer the target's own variables
/// select, and the load barrier opens it.
#[test]
fn self_selected_sublayer_loads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@t.usda@]\n)\ndef \"R\" (\n    references = @t.usda@</P>\n) {}\n",
    )?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\n(\n    expressionVariables = { string V = \"a\" }\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\nover \"P\" {\n    custom double x = 3\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/R.x")?.get::<f64>()?,
        Some(3.0),
        "the target's own V selects a.usda for its reference stack"
    );
    Ok(())
}

/// A runtime `subLayers` edit naming a not-yet-loaded literal layer loads it —
/// and its own nested sublayer — through the same demand path as a `${VAR}`
/// selection: the recompose demands `extra.usda` and the load barrier opens its
/// whole subtree.
#[test]
fn literal_sublayer_edit_loads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"W\" {}\n")?;
    fs::write(
        dir.path().join("extra.usda"),
        "#usda 1.0\n(\n    subLayers = [@nested.usda@]\n)\ndef \"E\" {\n    custom double x = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("nested.usda"),
        "#usda 1.0\ndef \"N\" {\n    custom double y = 2\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    stage.root_layer().edit(|e| {
        e.pseudo_root_mut()
            .expect("pseudo-root")
            .insert_sublayer(0, "extra.usda", sdf::LayerOffset::IDENTITY);
        Ok(())
    })?;
    assert_eq!(
        stage.attribute("/E.x")?.get::<f64>()?,
        Some(1.0),
        "the authored literal sublayer loads"
    );
    assert_eq!(
        stage.attribute("/N.y")?.get::<f64>()?,
        Some(2.0),
        "its nested sublayer loads with it"
    );
    Ok(())
}

/// A `${VAR}` selection naming a file that does not exist fails gracefully: the
/// stage composes without it, the failure is reported once as an
/// `UnresolvedSublayer` diagnostic, repeated queries stay stable, and a later
/// edit retries the (now-present) selection, loads it, and drops the obsolete
/// diagnostic.
#[test]
fn failed_selection_terminates() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@`\"${WHICH}.usda\"`@]\n)\ndef \"W\" {\n    custom double w = 0\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;

    stage.set_expression_variables(HashMap::from([(
        "WHICH".to_string(),
        vt::Value::String("missing".to_string()),
    )]))?;
    assert_eq!(
        stage.attribute("/W.w")?.get::<f64>()?,
        Some(0.0),
        "the stage composes without the missing selection"
    );
    let errors = stage.composition_errors();
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path == "missing.usda")),
        "the failed open is reported: {errors:?}"
    );
    assert_eq!(
        stage.attribute("/W.w")?.get::<f64>()?,
        Some(0.0),
        "the failure is terminal, not re-demanded per query"
    );

    fs::write(
        dir.path().join("late.usda"),
        "#usda 1.0\ndef \"L\" {\n    custom double z = 5\n}\n",
    )?;
    stage.set_expression_variables(HashMap::from([(
        "WHICH".to_string(),
        vt::Value::String("late".to_string()),
    )]))?;
    assert_eq!(
        stage.attribute("/L.z")?.get::<f64>()?,
        Some(5.0),
        "the retried selection loads once the edit re-demands it"
    );
    // The failure diagnostic is regenerated per rebuild, so once the stack no
    // longer selects the missing layer it stops being reported.
    let errors = stage.composition_errors();
    assert!(
        !errors
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path == "missing.usda")),
        "the obsolete failure is dropped once the selection changes: {errors:?}"
    );
    Ok(())
}

/// Two loaded layers each author a `subLayers` entry naming the same missing
/// asset: the open is attempted once, but each referrer gets its own
/// diagnostic, and muting one referrer drops only its own.
#[test]
fn shared_missing_per_referrer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@p1.usda@, @p2.usda@]\n)\n")?;
    fs::write(dir.path().join("p1.usda"), "#usda 1.0\ndef \"A\" {}\n")?;
    fs::write(dir.path().join("p2.usda"), "#usda 1.0\ndef \"B\" {}\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;

    let layer_named = |name: &str| {
        stage
            .layer_identifiers()
            .into_iter()
            .find(|id| FsPath::new(id).ends_with(name))
            .expect("sublayer is loaded")
    };
    for name in ["p1.usda", "p2.usda"] {
        stage.layer(&layer_named(name))?.expect("layer is live").edit(|e| {
            e.pseudo_root_mut().expect("pseudo-root").insert_sublayer(
                0,
                "shared_missing.usda",
                sdf::LayerOffset::IDENTITY,
            );
            Ok(())
        })?;
    }
    let referrers = |stage: &Stage| -> Vec<String> {
        stage
            .composition_errors()
            .into_iter()
            .filter_map(|e| match e {
                pcp::CompositionDiagnostic::UnresolvedSublayer {
                    asset_path,
                    introduced_by,
                } if asset_path == "shared_missing.usda" => Some(introduced_by),
                _ => None,
            })
            .collect()
    };
    let both = referrers(&stage);
    assert_eq!(both.len(), 2, "one diagnostic per referrer: {both:?}");

    stage.mute_layer(layer_named("p1.usda"));
    let remaining = referrers(&stage);
    assert_eq!(
        remaining.len(),
        1,
        "the unmuted referrer keeps its diagnostic: {remaining:?}"
    );
    assert!(
        FsPath::new(&remaining[0]).ends_with("p2.usda"),
        "the surviving diagnostic names the unmuted referrer: {remaining:?}"
    );
    Ok(())
}

/// One edit re-seeds two reference target stacks to the same `${V}` selection,
/// so both demand `shared.usda` in a single load-barrier round: the first
/// demand opens it and the second finds it interned — and its stack must still
/// recompose to pick the member up.
#[test]
fn same_round_shared_selection() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    expressionVariables = { string V = \"a\" }\n)\ndef \"P1\" (\n    references = @t1.usda@</P>\n) {}\ndef \"P2\" (\n    references = @t2.usda@</P>\n) {}\n",
    )?;
    for name in ["t1.usda", "t2.usda"] {
        fs::write(
            dir.path().join(name),
            "#usda 1.0\n(\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {}\n",
        )?;
    }
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\nover \"P\" {\n    custom double x = 1\n}\n",
    )?;
    fs::write(
        dir.path().join("shared.usda"),
        "#usda 1.0\nover \"P\" {\n    custom double y = 7\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/P1.x")?.get::<f64>()?, Some(1.0));
    assert_eq!(stage.attribute("/P2.x")?.get::<f64>()?, Some(1.0));

    stage.set_expression_variables(HashMap::from([(
        "V".to_string(),
        vt::Value::String("shared".to_string()),
    )]))?;
    assert_eq!(
        stage.attribute("/P1.y")?.get::<f64>()?,
        Some(7.0),
        "the stack whose demand opened the layer recomposes"
    );
    assert_eq!(
        stage.attribute("/P2.y")?.get::<f64>()?,
        Some(7.0),
        "the stack whose demand found the layer interned recomposes too"
    );
    Ok(())
}

/// A recorded sublayer resolve-failure does not block the same asset's later
/// arc load: once the file appears, a reference to it composes on the next
/// query with no edit in between, and the healed sublayer diagnostic drops.
#[test]
fn sublayer_failure_keeps_arc_loadable() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@late.usda@]\n)\ndef \"P\" (\n    references = @late.usda@</L>\n) {}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let errors = stage.composition_errors();
    assert!(
        errors.iter().any(
            |e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path == "late.usda")
        ),
        "the missing sublayer is reported at open: {errors:?}"
    );

    fs::write(
        dir.path().join("late.usda"),
        "#usda 1.0\ndef \"L\" {\n    custom double z = 5\n}\n",
    )?;
    assert_eq!(
        stage.attribute("/P.z")?.get::<f64>()?,
        Some(5.0),
        "the appeared file loads through the reference with no edit"
    );
    let errors = stage.composition_errors();
    assert!(
        !errors
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { .. })),
        "the healed sublayer diagnostic drops: {errors:?}"
    );
    Ok(())
}

/// Repairing a missing sublayer on disk and then retrying the loads, which
/// rebuilds no layer stack, loads it: clearing the failure memo requeues
/// the failure diagnostics as demands, so the repaired layer joins and its
/// obsolete diagnostic drops.
#[test]
fn repaired_sublayer_reloads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@late.usda@]\n)\ndef \"W\" {}\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let errors = stage.composition_errors();
    assert!(
        errors.iter().any(
            |e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path == "late.usda")
        ),
        "the missing sublayer is reported at open: {errors:?}"
    );

    fs::write(
        dir.path().join("late.usda"),
        "#usda 1.0\ndef \"L\" {\n    custom double z = 5\n}\n",
    )?;
    // A retry rebuilds no layer stack, so only the requeue loads it.
    stage.retry_loads()?;
    assert_eq!(
        stage.attribute("/L.z")?.get::<f64>()?,
        Some(5.0),
        "the repaired sublayer loads on the retry"
    );
    let errors = stage.composition_errors();
    assert!(
        !errors
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { .. })),
        "the healed diagnostic drops: {errors:?}"
    );
    Ok(())
}

/// Muting an unrelated layer rebuilds the stack, and opens a sublayer of it
/// that was missing or broken and has since been repaired.
#[test]
fn mute_retries_sublayer() -> Result<()> {
    for file in [None, Some("#usda 1.0\ndef Broken {{{ not valid\n")] {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\n(\n    subLayers = [@other.usda@, @late.usda@]\n)\ndef \"W\" {}\n",
        )?;
        fs::write(dir.path().join("other.usda"), "#usda 1.0\ndef \"O\" {}\n")?;
        if let Some(text) = file {
            fs::write(dir.path().join("late.usda"), text)?;
        }
        let stage = Stage::open(root.to_str().unwrap())?;
        let unresolved = stage.composition_errors().iter().any(|error| {
            matches!(error, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path == "late.usda")
        });
        assert_eq!(unresolved, file.is_none(), "{file:?}");

        fs::write(
            dir.path().join("late.usda"),
            "#usda 1.0\ndef \"L\" {\n    custom double z = 5\n}\n",
        )?;
        assert!(stage.prim("/O")?.is_valid()?);
        stage.mute_layer(identifier_by_leaf(&stage, "other.usda"));
        assert!(!stage.prim("/O")?.is_valid()?);
        assert_eq!(stage.attribute("/L.z")?.get::<f64>()?, Some(5.0), "{file:?}");
    }
    Ok(())
}

/// Two authored spellings of one missing sublayer — `./missing.usda` and
/// `././missing.usda`, both file-relative — resolve to the same canonical
/// identifier and report one diagnostic, at open and across a runtime retry,
/// matching open-time collection's per-canonical dedup.
#[test]
fn dual_spelling_reports_once() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./missing.usda@, @././missing.usda@]\n)\ndef \"W\" {}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let count = |stage: &Stage| {
        stage
            .composition_errors()
            .into_iter()
            .filter(
                |e| matches!(e, pcp::CompositionDiagnostic::UnresolvedSublayer { asset_path, .. } if asset_path.contains("missing.usda")),
            )
            .count()
    };
    assert_eq!(count(&stage), 1, "one canonical failure, one diagnostic at open");

    // A retry clears and requeues the failure; it still fails and must still
    // report once.
    stage.retry_loads()?;
    assert_eq!(count(&stage), 1, "one diagnostic after the runtime retry");
    Ok(())
}

/// A search-path spelling (`missing.usda`) and a file-relative one
/// (`./missing.usda`) are different identifiers while the asset is missing —
/// the first may yet resolve through a search directory, the second only
/// beside its author (C++ `ArDefaultResolver`'s look-here-first rule) — so each
/// reports its own diagnostic. Once the file appears beside the root, both
/// anchor to it and load one layer.
#[test]
fn search_and_file_relative_spellings_differ() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@missing.usda@, @./missing.usda@]\n)\ndef \"W\" {}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        unresolved_sublayer_count(&stage, "missing.usda"),
        1,
        "the search path reports"
    );
    assert_eq!(
        unresolved_sublayer_count(&stage, "./missing.usda"),
        1,
        "the file-relative path reports"
    );

    fs::write(
        dir.path().join("missing.usda"),
        "#usda 1.0\ndef \"L\" {\n    custom double z = 5\n}\n",
    )?;
    stage.retry_loads()?;
    assert_eq!(
        stage.attribute("/L.z")?.get::<f64>()?,
        Some(5.0),
        "the appeared file loads"
    );
    assert!(
        !reports_unresolved_sublayer(&stage, "missing.usda"),
        "the search path heals"
    );
    assert!(
        !reports_unresolved_sublayer(&stage, "./missing.usda"),
        "the file-relative path heals"
    );
    let loaded = stage
        .layer_identifiers()
        .into_iter()
        .filter(|id| FsPath::new(id).ends_with("missing.usda"))
        .count();
    assert_eq!(loaded, 1, "both spellings anchor to the one file beside the root");
    Ok(())
}

/// A failing bare `${VAR}` sublayer expression is one failure and reports one
/// diagnostic — the loader's open-time copy and the graph's regenerable copy
/// are the same error — and authoring the variable clears it.
#[test]
fn expr_failure_reported_once() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@`${WHICH}`@]\n)\ndef \"W\" {}\n")?;
    fs::write(
        dir.path().join("fix.usda"),
        "#usda 1.0\ndef \"F\" {\n    custom double q = 3\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let errors = stage.composition_errors();
    assert_eq!(errors.len(), 1, "one failing expression, one diagnostic: {errors:?}");
    assert!(matches!(
        &errors[0],
        pcp::CompositionDiagnostic::InvalidExpression { .. }
    ));

    stage.set_expression_variables(HashMap::from([(
        "WHICH".to_string(),
        vt::Value::String("fix.usda".to_string()),
    )]))?;
    assert_eq!(
        stage.attribute("/F.q")?.get::<f64>()?,
        Some(3.0),
        "the fixed expression selects and loads"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "the healed expression stops reporting"
    );
    Ok(())
}

/// A reference authored inside a `.usdz` package targets a sibling layer in the
/// same archive: it resolves package-relative (not against the host
/// filesystem), so the sibling's opinion composes onto the prim and no
/// composition error is reported.
#[test]
fn lazy_ref_inside_usdz_resolves() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let package = dir.path().join("package.usdz");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @package.usdz@\n) {}\n")?;
    // The package's first (root) layer references a sibling layer inside the
    // same archive, which authors an opinion on the prim.
    {
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer(
            "scene.usda",
            b"#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" (\n    references = @other.usda@\n) {}\n",
        )?;
        writer.add_layer(
            "other.usda",
            b"#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom int probe = 7\n}\n",
        )?;
        writer.finish()?;
    }

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?, "/P composes from the package");
    assert!(
        stage.composition_errors().is_empty(),
        "the in-package reference should resolve cleanly, got {:?}",
        stage.composition_errors()
    );
    assert_eq!(
        stage
            .attribute("/P.probe")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Int(7)),
        "the sibling layer's opinion composes through the in-package reference"
    );
    Ok(())
}

/// A reference authored inside a `.usdz` package targets a sibling layer that
/// is not present in the archive: the search path falls through to the
/// resolver, as C++ `SdfComputeAssetPathRelativeToLayer` does, finds nothing,
/// and composition reports
/// [`UnresolvedLayer`](pcp::CompositionDiagnostic::UnresolvedLayer) while the
/// rest of the prim still composes.
#[test]
fn lazy_ref_inside_usdz_missing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let package = dir.path().join("package.usdz");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @package.usdz@\n) {}\n")?;
    // The package's first layer references a sibling that is never added.
    {
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer(
            "scene.usda",
            b"#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" (\n    references = @other.usda@\n) {}\n",
        )?;
        writer.finish()?;
    }

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(
        stage.prim("/P")?.is_valid()?,
        "/P still composes from the package layer"
    );
    assert!(
        stage.composition_errors().iter().any(|error| matches!(
            error,
            pcp::CompositionDiagnostic::UnresolvedLayer { asset_path, .. } if asset_path == "other.usda"
        )),
        "expected UnresolvedLayer for the missing in-package target, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A reference to a present-but-empty `.usdz` (no packaged USD layer) reports a
/// [`MalformedLayer`](pcp::CompositionDiagnostic::MalformedLayer) carrying the real reason —
/// the package resolved but could not be read — rather than being silently
/// dropped as a missing asset or surfacing a "failed to resolve" diagnostic.
#[test]
fn lazy_ref_empty_usdz_malformed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let package = dir.path().join("empty.usdz");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @empty.usdz@\n) {}\n")?;
    // A valid ZIP archive with no packaged USD layer.
    ArchiveWriter::create(&package)?.finish()?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/P")?.is_valid()?, "/P still composes from its own opinion");
    assert!(
        stage.composition_errors().iter().any(|error| matches!(
            error,
            pcp::CompositionDiagnostic::MalformedLayer { asset_path, reason, .. }
                if asset_path.ends_with("empty.usdz") && reason.contains("USDZ archive")
        )),
        "expected MalformedLayer with the package read reason, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A `.usdz` whose default (first) layer sits in a sub-directory references a
/// sibling by a relative path. The reference must anchor against the package's
/// real path (the package-relative default layer,
/// `pkg.usdz[Scenes/root.usda]`),
/// not the bare package identifier, so the sibling resolves at
/// `pkg.usdz[Scenes/other.usda]` and its opinion composes.
#[test]
fn usdz_subdir_first_layer_anchors() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let package = dir.path().join("package.usdz");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @package.usdz@\n) {}\n")?;
    // Both packaged layers live under `Scenes/`; the first is the default layer.
    {
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer(
            "Scenes/root.usda",
            b"#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" (\n    references = @other.usda@\n) {}\n",
        )?;
        writer.add_layer(
            "Scenes/other.usda",
            b"#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom int probe = 9\n}\n",
        )?;
        writer.finish()?;
    }

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(
        stage.composition_errors().is_empty(),
        "the sub-directory in-package reference should resolve cleanly, got {:?}",
        stage.composition_errors()
    );
    assert_eq!(
        stage
            .attribute("/P.probe")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Int(9)),
        "the sibling under Scenes/ composes through the in-package reference"
    );
    Ok(())
}

/// An `asset`-valued attribute pointing at a `.usdz` package resolves to the
/// package path itself, not a path anchored into the package's first layer:
/// the asset is the package, and consumers key on the package path.
#[test]
fn asset_value_usdz_is_package_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let package = dir.path().join("model.usdz");
    fs::write(&root, "#usda 1.0\ndef \"P\" {\n    custom asset a = @model.usdz@\n}\n")?;
    {
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer("root.usda", b"#usda 1.0\ndef \"M\" {}\n")?;
        writer.finish()?;
    }

    let stage = Stage::open(root.to_str().unwrap())?;
    let value = stage
        .attribute("/P.a")?
        .get_at::<vt::Value>(usd::TimeCode::new(0.0))?
        .expect("asset value resolves");
    let asset = value.try_as_asset_path().expect("attribute is asset-typed");
    let resolved = asset.resolved_path().expect("asset path is resolved");
    assert!(
        resolved.ends_with("model.usdz"),
        "asset value should resolve to the bare package path, got {resolved:?}",
    );
    assert!(
        !resolved.contains('['),
        "asset value must not be anchored into the package, got {resolved:?}",
    );
    Ok(())
}

/// A reference target's present-but-corrupt sublayer is dropped on its own —
/// reported [`MalformedSublayer`](pcp::CompositionDiagnostic::MalformedSublayer) — while the
/// target itself still composes (its own opinion resolves). The bad sublayer
/// must not fail the whole reference target.
#[test]
fn lazy_ref_corrupt_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    let broken = dir.path().join("broken.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @target.usda@\n) {}\n")?;
    fs::write(
        &target,
        "#usda 1.0\n(\n    subLayers = [@broken.usda@]\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;
    // Resolves (the file exists) but the parser rejects the body.
    fs::write(&broken, "#usda 1.0\ndef Broken {{{ not valid\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0)),
        "the target composes despite its corrupt sublayer"
    );
    assert!(
        stage.composition_errors().iter().any(|error| matches!(
            error,
            pcp::CompositionDiagnostic::MalformedSublayer { asset_path, introduced_by, reason }
                if asset_path == "broken.usda" && introduced_by.ends_with("target.usda") && !reason.is_empty()
        )),
        "expected MalformedSublayer carrying the parse error, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A not-yet-loaded reference target under a nested referrer is muted by the
/// path that resolves, from the stage root, to its canonical identifier (C++
/// `Pcp_MutedLayers`): the model under `sub/` is muted as `"sub/model.usda"` and
/// never opened.
#[test]
fn mute_nested_reference_target() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::create_dir(dir.path().join("sub"))?;
    let root = dir.path().join("root.usda");
    let mid = dir.path().join("sub").join("mid.usda");
    let model = dir.path().join("sub").join("model.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @sub/mid.usda@\n) {}\n")?;
    fs::write(
        &mid,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" (\n    references = @model.usda@\n) {}\n",
    )?;
    fs::write(
        &model,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;

    let opened = Arc::new(Mutex::new(Vec::new()));
    let stage = Stage::builder()
        .resolver(RecordingResolver::new(opened.clone()))
        .mute(["sub/model.usda"])
        .open(root.to_str().unwrap())?;

    // Compose /P, following the nested reference to mid.usda and reaching the
    // muted model reference; its identifier matches the muted one, so it is
    // recognized at the demand point and never read.
    assert!(stage.prim("/P")?.is_valid()?);
    let opened_has = |needle: &str| opened.lock().unwrap().iter().any(|p| p.contains(needle));
    assert!(opened_has("mid.usda"), "the nested referrer must load");
    assert!(
        !opened_has("model.usda"),
        "the muted nested target must never be opened, got {:?}",
        opened.lock().unwrap()
    );
    Ok(())
}

/// The arc's authoring layer is consulted, not only the root: a reference
/// authored in `detail/extra.usda` (a sublayer of the referenced `target.usda`)
/// resolves `@model.usda@` under `detail/`, so muting `"detail/model.usda"` — the
/// path resolving from the root to that target's canonical identifier — mutes it.
#[test]
fn mute_target_under_nested_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::create_dir(dir.path().join("detail"))?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    let extra = dir.path().join("detail").join("extra.usda");
    let model = dir.path().join("detail").join("model.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @target.usda@\n) {}\n")?;
    // target.usda sublayers a layer in detail/, which authors the relative model
    // reference — so the arc's authoring layer is not the stack's root layer.
    fs::write(
        &target,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    subLayers = [@detail/extra.usda@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(&extra, "#usda 1.0\ndef \"P\" (\n    references = @model.usda@\n) {}\n")?;
    fs::write(
        &model,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n)\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;

    let opened = Arc::new(Mutex::new(Vec::new()));
    let stage = Stage::builder()
        .resolver(RecordingResolver::new(opened.clone()))
        .mute(["detail/model.usda"])
        .open(root.to_str().unwrap())?;

    assert!(stage.prim("/P")?.is_valid()?);
    let opened_has = |needle: &str| opened.lock().unwrap().iter().any(|p| p.contains(needle));
    assert!(opened_has("extra.usda"), "the authoring sublayer must load");
    assert!(
        !opened_has("model.usda"),
        "the muted target under the nested sublayer must not be opened, got {:?}",
        opened.lock().unwrap()
    );
    Ok(())
}

/// Muting keys on the canonical identifier: a layer muted by a relative spelling
/// is the same entry as its absolute spelling, so re-muting the absolute is a
/// no-op, both spellings read as muted, and unmuting through either fully restores
/// it — and every notice carries the canonical identifier, whatever spelling was
/// passed, so a listener mirroring the muted set by identifier stays in sync.
#[test]
fn mute_alternate_spelling() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let weak = dir.path().join("weak.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@weak.usda@]\n)\ndef \"P\" {}\n")?;
    fs::write(&weak, "#usda 1.0\ndef \"P\" {\n    custom double x = 1\n}\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let abs = weak.to_str().unwrap();
    // The identifier both spellings resolve to (what muting stores and notifies).
    let canonical = ar::DefaultResolver::new().create_identifier(abs, None, ar::ResolverContext::empty());
    let read_x = || stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0));

    let muted = Rc::new(RefCell::new(Vec::<String>::new()));
    let unmuted = Rc::new(RefCell::new(Vec::<String>::new()));
    let _token = {
        let (muted, unmuted) = (muted.clone(), unmuted.clone());
        stage.add_sink(RecordingSink {
            muting: Some(Box::new(move |_stage, layer, is_muted| {
                if is_muted {
                    muted.borrow_mut().push(layer.to_string());
                } else {
                    unmuted.borrow_mut().push(layer.to_string());
                }
            })),
            ..Default::default()
        })?
    };

    assert_eq!(
        read_x()?,
        Some(vt::Value::Double(1.0)),
        "weak contributes x until muted"
    );

    // Mute by the relative spelling, then the absolute spelling names the same
    // canonical identifier, so re-muting it is a no-op.
    stage.mute_layer("weak.usda");
    assert!(
        stage.is_layer_muted(abs),
        "the absolute spelling reads the same muted layer"
    );
    stage.mute_layer(abs);
    assert_eq!(
        stage.muted_layers(),
        vec![canonical.clone()],
        "both spellings are one canonical entry"
    );
    assert_eq!(read_x()?, None, "the muted weak layer contributes nothing");

    // Unmute through the other spelling; the layer is fully restored.
    stage.unmute_layer(abs);
    assert!(
        !stage.is_layer_muted("weak.usda"),
        "unmuting any spelling unmutes the layer"
    );
    assert!(stage.muted_layers().is_empty());
    assert_eq!(
        read_x()?,
        Some(vt::Value::Double(1.0)),
        "the unmuted weak layer contributes again"
    );

    // One notice each, both carrying the canonical identifier (not the spelling
    // passed): the redundant mute fired nothing.
    assert_eq!(*muted.borrow(), vec![canonical.clone()]);
    assert_eq!(*unmuted.borrow(), vec![canonical]);
    Ok(())
}

/// Open-time muting dedups co-resolving spellings the same way the runtime path
/// does: seeding one loaded layer under both a relative and an absolute spelling
/// lists it once and mutes it.
#[test]
fn mute_open_dedup() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let weak = dir.path().join("weak.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@weak.usda@]\n)\ndef \"P\" {}\n")?;
    fs::write(&weak, "#usda 1.0\ndef \"P\" {\n    custom double x = 1\n}\n")?;
    let abs = weak.to_str().unwrap();

    let stage = Stage::builder().mute(["weak.usda", abs]).open(root.to_str().unwrap())?;
    assert_eq!(
        stage.muted_layers().len(),
        1,
        "two spellings of one loaded layer seed a single mute, got {:?}",
        stage.muted_layers()
    );
    assert!(stage.is_layer_muted("weak.usda") && stage.is_layer_muted(abs));
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        None,
        "the muted weak layer contributes nothing"
    );
    Ok(())
}

/// A nested sublayer is muted by the path that resolves, from the stage root, to
/// its canonical identifier: `sub/weak.usda` drops from the stack and unmutes
/// through its absolute spelling (the same identifier).
#[test]
fn mute_nested_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::create_dir(dir.path().join("sub"))?;
    let root = dir.path().join("root.usda");
    let mid = dir.path().join("sub").join("mid.usda");
    let weak = dir.path().join("sub").join("weak.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@sub/mid.usda@]\n)\ndef \"P\" {}\n",
    )?;
    fs::write(&mid, "#usda 1.0\n(\n    subLayers = [@weak.usda@]\n)\n")?;
    fs::write(&weak, "#usda 1.0\ndef \"P\" {\n    custom double x = 1\n}\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let abs = weak.to_str().unwrap();
    let read_x = || stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0));
    assert_eq!(
        read_x()?,
        Some(vt::Value::Double(1.0)),
        "the nested sublayer contributes x"
    );

    // Mute by the root-relative path; `weak.usda` lives under `sub/`.
    stage.mute_layer("sub/weak.usda");
    assert!(
        stage.is_layer_muted(abs),
        "the muted nested layer reads as muted by absolute path"
    );
    assert_eq!(read_x()?, None, "the muted nested sublayer drops from the stack");

    stage.unmute_layer(abs);
    assert!(
        !stage.is_layer_muted("sub/weak.usda"),
        "unmuting by an alternate spelling unmutes it"
    );
    assert_eq!(
        read_x()?,
        Some(vt::Value::Double(1.0)),
        "the unmuted nested sublayer contributes again"
    );
    Ok(())
}

/// An unevaluable expression `subLayers` entry drops only that sublayer: the
/// reference target still composes its own opinions and its valid sublayer,
/// rather than the bad expression failing the whole target load.
#[test]
fn bad_expr_sublayer_dropped() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    let over = dir.path().join("over.usda");
    fs::write(&root, "#usda 1.0\ndef \"P\" (\n    references = @target.usda@\n) {}\n")?;
    // The second sublayer uses an undefined expression variable; the first is valid.
    fs::write(
        &target,
        "#usda 1.0\n(\n    defaultPrim = \"P\"\n    subLayers = [@over.usda@, @`\"${UNDEFINED}.usda\"`@]\n)\ndef \"P\" {\n    custom double x = 1\n}\n",
    )?;
    fs::write(&over, "#usda 1.0\ndef \"P\" {\n    custom double y = 2\n}\n")?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0)),
        "the target's own opinion composes despite the bad expression sublayer"
    );
    assert_eq!(
        stage.attribute("/P.y")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(2.0)),
        "the valid sublayer still composes"
    );
    assert!(
        !stage.composition_errors().is_empty(),
        "the dropped expression sublayer is reported"
    );
    Ok(())
}

/// A single-layer .usda file should load with correct defaultPrim and
/// root prim list.
#[test]
fn open_single_layer() -> Result<()> {
    let path = composition_path("active.usda");
    let stage = Stage::open(&path)?;

    assert_eq!(stage.layer_count(), 1);
    assert_eq!(stage.default_prim().as_deref(), Some("World"));
    assert_eq!(
        stage.root_prims()?.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
        ["World"]
    );

    Ok(())
}

/// Default traversal should visit active, loaded, defined, non-abstract prims.
#[test]
fn traverse_uses_default_predicate() -> Result<()> {
    let path = composition_path("active.usda");
    let stage = Stage::open(&path)?;

    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT, |p| prims.push(p.as_str().to_string()))?;

    assert_eq!(prims, vec!["/World", "/World/CubeActive"]);

    Ok(())
}

/// Exhaustive traversal should preserve raw composed hierarchy traversal.
#[test]
fn traverse_all_visits_every_composed_prim() -> Result<()> {
    let path = composition_path("active.usda");
    let stage = Stage::open(&path)?;

    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::ALL, |p| prims.push(p.as_str().to_string()))?;

    assert_eq!(prims, vec!["/World", "/World/CubeInactive", "/World/CubeActive"]);

    Ok(())
}

/// A prim defined only in the stronger sublayer should appear in composed
/// children alongside prims from the weaker layer.
#[test]
fn sublayer_children_union() -> Result<()> {
    let path = fixture_path("sublayer_override.usda");
    let stage = Stage::open(&path)?;

    let children = child_names(&stage, "/World")?;
    // Override layer adds Sphere; base layer defines Cube.
    assert!(children.contains(&"Cube".to_string()), "Cube from base layer");
    assert!(children.contains(&"Sphere".to_string()), "Sphere from override layer");

    Ok(())
}

/// The `sublayer_same_folder` vendor test asset should open correctly with
/// 2 layers and expose the sublayer's prims through composition.
#[test]
fn sublayer_prims_from_weaker_layer() -> Result<()> {
    let path = composition_path("subLayer/sublayer_same_folder.usda");
    let stage = Stage::open(&path)?;

    assert_eq!(stage.layer_count(), 2);
    assert_eq!(stage.default_prim().as_deref(), Some("World"));

    // The weaker sublayer (_stage.usda) defines /World/Cube.
    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT, |p| prims.push(p.as_str().to_string()))?;
    assert!(prims.contains(&"/World/Cube".to_string()));

    Ok(())
}

/// Vendor test: `reference_same_folder.usda` references _stage.usda with
/// defaultPrim. The referenced layer's /World/Cube should appear under the
/// referencing prim.
#[test]
fn reference_default_prim_from_external_layer() -> Result<()> {
    let path = composition_path("references/reference_same_folder.usda");
    let stage = Stage::open(&path)?;

    // /World references _stage.usda's defaultPrim ("World"),
    // so /World/Cube should come from the referenced layer.
    let children = child_names(&stage, "/World")?;
    assert!(
        children.contains(&"Cube".to_string()),
        "Cube from referenced layer should appear under /World"
    );

    Ok(())
}

/// An external reference with an explicit prim path should remap the
/// target prim into the referencing prim's namespace.
/// `ref_prim.usda`: /World/RefPrim references @`ref_target.usda`@</Source>.
#[test]
fn reference_explicit_prim_path() -> Result<()> {
    let path = fixture_path("ref_prim.usda");
    let stage = Stage::open(&path)?;

    // /Source/Child in ref_target.usda should appear as /World/RefPrim/Child.
    let children = child_names(&stage, "/World/RefPrim")?;
    assert!(
        children.contains(&"Child".to_string()),
        "referenced children should be namespace-remapped"
    );

    Ok(())
}

// --- Inherit composition ---

/// `class_inherit.usda`: cubeWithoutSetColor inherits from /_myClass which
/// defines displayColor = green. The prim should pick up the class property.
#[test]
fn inherit_from_class() -> Result<()> {
    let path = composition_path("class_inherit.usda");
    let stage = Stage::open(&path)?;

    // The inherited property should be visible.
    let props = prop_names(&stage, "/World/cubeWithoutSetColor")?;
    assert!(
        props.contains(&"primvars:displayColor".to_string()),
        "inherited property should be visible"
    );

    Ok(())
}

// --- Property specs ---

fn attr_paths(stage: &Stage, path: impl sdf::IntoPath) -> Result<Vec<String>> {
    Ok(stage
        .prim(path)?
        .attributes()?
        .iter()
        .map(|attr| attr.path().as_str().to_owned())
        .collect())
}

/// A property authored in a layer that held no spec for its prim is listed
/// and read once the prim's spec stack gains that layer, and removing it falls
/// back to the sublayer's opinion.
#[test]
fn attr_in_new_layer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("weak.usda"), "#usda 1.0\ndef \"A\" { double x = 1 }\n")?;
    let stage = open_text(&dir, "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)\n")?;
    assert_eq!(attr_paths(&stage, "/A")?, ["/A.x"]);
    assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, Some(1.0));

    // The root layer gains `over "A"` with both opinions.
    stage.prim("/A")?.create_attribute("y", "double")?.set(2.0)?;
    stage.attribute("/A.x")?.set(3.0)?;
    assert_eq!(attr_paths(&stage, "/A")?, ["/A.x", "/A.y"]);
    assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, Some(3.0));
    assert_eq!(stage.attribute("/A.y")?.get::<f64>()?, Some(2.0));

    assert!(stage.remove_property("/A.y")?);
    assert!(stage.remove_property("/A.x")?);
    assert_eq!(attr_paths(&stage, "/A")?, ["/A.x"]);
    assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, Some(1.0));
    assert_eq!(stage.attribute("/A.y")?.get::<f64>()?, None);
    Ok(())
}

/// A name the weaker layer authors as an attribute and the stronger as a
/// relationship lists as a relationship only: the strongest spec decides the
/// kind.
#[test]
fn strongest_kind_wins() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0\ndef \"A\" {\n    double p = 1\n    double q = 1\n}\n",
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)\nover \"A\" {\n    rel p\n}\n",
    )?;
    assert_eq!(attr_paths(&stage, "/A")?, ["/A.q"]);
    let relationships: Vec<String> = stage
        .prim("/A")?
        .relationships()?
        .iter()
        .map(|rel| rel.path().as_str().to_owned())
        .collect();
    assert_eq!(relationships, ["/A.p"]);
    Ok(())
}

// --- Payload composition ---

/// Vendor test: `payload_same_folder.usda` has a payload to _stage.usda.
/// The payload's prim hierarchy should be composed into the stage.
#[test]
fn payload_pulls_children() -> Result<()> {
    let path = composition_path("payload/payload_same_folder.usda");
    let stage = Stage::open(&path)?;

    // The payload target layer has /World/Cube. Since /World is the payload
    // target, /World/Cube should appear.
    let children = child_names(&stage, "/World")?;
    assert!(
        children.contains(&"Cube".to_string()),
        "Cube from payload layer should appear under /World"
    );

    Ok(())
}

// --- Session layer ---

/// Opens a stage with `session_layer.usda` over `session_root.usda`.
fn open_with_session() -> Result<Stage> {
    let root = fixture_path("session_root.usda");
    let session = fixture_path("session_layer.usda");
    Stage::builder().session_layer(&session).open(&root)
}

/// A `${VAR}` sublayer in the root layer resolves against an expression variable
/// authored only on the session layer, and the named layer is loaded from disk:
/// the session is part of the root layer stack, so its variables seed the root's
/// sublayer collection, not just an already-interned lookup.
#[test]
fn session_var_loads_sublayer() -> Result<()> {
    let root = fixture_path("session_expr_sublayer/root.usda");
    let session = fixture_path("session_expr_sublayer/session.usda");
    let stage = Stage::builder().session_layer(&session).open(&root)?;
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(1.0),
        "the session WHICH variable loads and resolves the root's expression sublayer"
    );
    Ok(())
}

/// A stage's expression variables come from the session layer's *root*, not its
/// sublayers: a `${VAR}` authored on a session *sublayer* is ignored, while the
/// same variable on the session root applies. C++ `PcpExpressionVariables`
/// composes only the stage root and session root layers' own metadata.
#[test]
fn session_sublayer_var_ignored() -> Result<()> {
    let resolves = |session_body: &str| -> Result<Option<f64>> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        let session = dir.path().join("session.usda");
        fs::write(&root, "#usda 1.0\n(\n    subLayers = [@`\"${WHICH}.usda\"`@]\n)\n")?;
        fs::write(&session, session_body)?;
        fs::write(
            dir.path().join("sub.usda"),
            "#usda 1.0\n(\n    expressionVariables = { string WHICH = \"a\" }\n)\n",
        )?;
        fs::write(
            dir.path().join("a.usda"),
            "#usda 1.0\ndef \"A\" {\n    custom double x = 1\n}\n",
        )?;
        let stage = Stage::builder()
            .session_layer(session.to_str().expect("utf-8 temp path"))
            .open(root.to_str().expect("utf-8 temp path"))?;
        stage.attribute("/A.x")?.get::<f64>()
    };
    // WHICH authored on a session sublayer is ignored, so the root's expression
    // sublayer does not resolve and `/A` never composes.
    assert_eq!(
        resolves("#usda 1.0\n(\n    subLayers = [@sub.usda@]\n)\n")?,
        None,
        "a session sublayer's WHICH must not resolve the root's expression sublayer",
    );
    // WHICH authored on the session root applies, selecting a.usda.
    assert_eq!(
        resolves("#usda 1.0\n(\n    expressionVariables = { string WHICH = \"a\" }\n)\n")?,
        Some(1.0),
        "the session root's WHICH resolves the root's expression sublayer",
    );
    Ok(())
}

/// A session layer's `${VAR}` sublayer resolves against a variable authored on the
/// *stage root* layer: the root and session form one layer stack sharing a single
/// expression-variable context (C++ `PcpExpressionVariables`), so `strong.usda` — named
/// only through the stage root's `CHILD` — is loaded and composed.
#[test]
fn session_sublayer_root_var() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    expressionVariables = { string CHILD = \"strong\" }\n)\n",
    )?;
    fs::write(&session, "#usda 1.0\n(\n    subLayers = [@`\"${CHILD}.usda\"`@]\n)\n")?;
    fs::write(
        dir.path().join("strong.usda"),
        "#usda 1.0\ndef \"A\" {\n    custom double x = 1\n}\n",
    )?;

    let stage = Stage::builder()
        .session_layer(session.to_str().expect("utf-8 temp path"))
        .open(root.to_str().expect("utf-8 temp path"))?;
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(1.0),
        "the session sublayer resolves the stage root's CHILD to strong.usda",
    );
    Ok(())
}

/// Muting then unmuting the session root prunes and restores a session descendant its
/// `${VAR}` sublayer selects through a variable authored on the stage root. The subtree
/// walk and mute fanout resolve session sublayers against the combined root+session
/// context, so `strong.usda`'s `/A/Child` disappears while muted and returns on unmute.
#[test]
fn unmute_session_root_subtree() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    expressionVariables = { string CHILD = \"strong\" }\n)\ndef \"A\" {\n    custom double z = 0\n}\n",
    )?;
    fs::write(&session, "#usda 1.0\n(\n    subLayers = [@`\"${CHILD}.usda\"`@]\n)\n")?;
    fs::write(
        dir.path().join("strong.usda"),
        "#usda 1.0\ndef \"A\" {\n    def \"Child\" {\n        custom double y = 5\n    }\n}\n",
    )?;

    let stage = Stage::builder()
        .session_layer(session.to_str().expect("utf-8 temp path"))
        .open(root.to_str().expect("utf-8 temp path"))?;
    assert!(
        stage.prim("/A/Child")?.is_valid()?,
        "the stage root's CHILD selects strong.usda in the session"
    );

    stage.mute_layer(session.to_str().expect("utf-8 temp path"));
    assert!(
        !stage.prim("/A/Child")?.is_valid()?,
        "muting the session root prunes the selected strong.usda"
    );

    stage.unmute_layer(session.to_str().expect("utf-8 temp path"));
    assert!(
        stage.prim("/A/Child")?.is_valid()?,
        "unmuting restores the pruned session subtree"
    );
    Ok(())
}

/// Open-time muted session paths are anchored against the resolved root layer,
/// not the bare package path. A packaged root whose default layer is
/// `dir/root.usda` therefore mutes `dir/strong.usda` for a relative
/// `mute("strong.usda")` request, dropping its stronger `/A.x` opinion so the
/// weaker session sublayer wins.
#[test]
fn packaged_root_mute_anchor() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let package = dir.path().join("package.usdz");
    {
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer("dir/root.usda", b"#usda 1.0\n")?;
        writer.add_layer(
            "dir/session.usda",
            b"#usda 1.0\n(\n    subLayers = [@strong.usda@, @weak.usda@]\n)\n",
        )?;
        writer.add_layer(
            "dir/strong.usda",
            b"#usda 1.0\ndef \"A\" {\n    custom double x = 2\n}\n",
        )?;
        writer.add_layer("dir/weak.usda", b"#usda 1.0\ndef \"A\" {\n    custom double x = 1\n}\n")?;
        writer.finish()?;
    }

    let package = package.to_string_lossy();
    let session = format!("{package}[dir/session.usda]");
    let stage = Stage::builder()
        .session_layer(session)
        .mute(["strong.usda"])
        .open(&package)?;
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(1.0),
        "mute(\"strong.usda\") is anchored relative to the packaged root layer, dropping strong's opinion"
    );
    Ok(())
}

/// A mute keys the layer a search path names as composition anchors it: a
/// sublayer whose search path falls back beside the package's root layer is
/// the layer the root's mute of that path names.
#[test]
fn muted_search_path_in_package() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let package = dir.path().join("package.usdz");
    {
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer(
            "dir/root.usda",
            b"#usda 1.0\n(\n    subLayers = [@sub/a.usda@, @weak.usda@]\n)\n",
        )?;
        writer.add_layer("dir/sub/a.usda", b"#usda 1.0\n(\n    subLayers = [@x.usda@]\n)\n")?;
        writer.add_layer("dir/x.usda", b"#usda 1.0\ndef \"A\" {\n    custom double x = 2\n}\n")?;
        writer.add_layer("dir/weak.usda", b"#usda 1.0\ndef \"A\" {\n    custom double x = 1\n}\n")?;
        writer.finish()?;
    }
    let package = package.to_string_lossy();

    let stage = Stage::open(&package)?;
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(2.0),
        "x.usda falls back to dir/"
    );
    let stage = Stage::builder().mute(["x.usda"]).open(&package)?;
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(1.0),
        "the open-time mute drops x"
    );
    let stage = Stage::open(&package)?;
    stage.mute_layer("x.usda");
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        Some(1.0),
        "the runtime mute drops x"
    );
    Ok(())
}

/// An anonymous root has no location, so a sublayer it names relatively
/// loads from the working directory; a mute of that path, at open or later,
/// names the same layer.
#[test]
fn mute_unanchored_relative() -> Result<()> {
    let sublayer = "./fixtures/collections_weak.usda";
    let root = || -> Result<sdf::Layer> {
        let mut layer = sdf::Layer::new_anonymous("root.usda");
        layer.edit(|e| {
            e.pseudo_root_mut()?.set_sublayers([sublayer]);
            Ok(())
        })?;
        Ok(layer)
    };

    let stage = Stage::builder().open_layer(root()?)?;
    assert!(stage.prim("/Sets")?.is_valid()?, "the sublayer composes");
    stage.mute_layer(sublayer);
    assert!(stage.is_layer_muted(sublayer));
    assert!(!stage.prim("/Sets")?.is_valid()?, "the runtime mute drops the sublayer");
    stage.mute_layer(sublayer);
    assert_eq!(stage.muted_layers().len(), 1, "a second mute adds nothing");
    stage.unmute_layer(sublayer);
    assert!(!stage.is_layer_muted(sublayer));
    assert!(stage.prim("/Sets")?.is_valid()?, "one unmute restores the sublayer");

    let stage = Stage::builder().mute([sublayer]).open_layer(root()?)?;
    assert!(stage.is_layer_muted(sublayer));
    assert!(
        !stage.prim("/Sets")?.is_valid()?,
        "the open-time mute drops the sublayer"
    );
    Ok(())
}

/// `package.usdz` holding `root.usda`, `sub/a.usda` (whose `/P` references
/// the search path `x.usda`), and the `x.usda` entries `extra` names, each
/// defining `/X.probe` as its value. A package written over another is
/// dated after it, so a reload reads it however coarse the file times.
fn write_search_package(path: &FsPath, extra: &[(&str, i32)]) -> Result<()> {
    let before = fs::metadata(path).and_then(|meta| meta.modified()).ok();
    let mut writer = ArchiveWriter::create(path)?;
    writer.add_layer("root.usda", b"#usda 1.0\n")?;
    writer.add_layer(
        "sub/a.usda",
        b"#usda 1.0\ndef \"P\" (\n    references = @x.usda@</X>\n) {}\n",
    )?;
    for (name, probe) in extra {
        let layer = format!("#usda 1.0\ndef \"X\" {{\n    custom int probe = {probe}\n}}\n");
        writer.add_layer(name, layer.as_bytes())?;
    }
    writer.finish()?;
    if let Some(before) = before {
        fs::File::options()
            .write(true)
            .open(path)?
            .set_modified(before + Duration::from_secs(2))?;
    }
    Ok(())
}

/// A stage whose `/P` references `/P` of `sub/a.usda` in the package at
/// `package`.
fn search_stage(dir: &FsPath, package: &FsPath) -> Result<Stage> {
    let root = dir.join("root.usda");
    let reference = ar::join_package_relative_path(&package.to_string_lossy(), "sub/a.usda");
    fs::write(
        &root,
        format!("#usda 1.0\ndef \"P\" (\n    references = @{reference}@</P>\n) {{}}\n"),
    )?;
    Stage::open(root.to_str().unwrap())
}

/// A package that gains the entry a search path prefers retargets the
/// reference on a reload.
#[test]
fn package_entry_added() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let package = dir.path().join("package.usdz");
    write_search_package(&package, &[("x.usda", 1)])?;
    let stage = search_stage(dir.path(), &package)?;
    assert_eq!(
        stage.attribute("/P.probe")?.get::<i32>()?,
        Some(1),
        "beside the root layer"
    );

    write_search_package(&package, &[("x.usda", 1), ("sub/x.usda", 2)])?;
    stage.reload()?;
    assert_eq!(stage.attribute("/P.probe")?.get::<i32>()?, Some(2), "beside the layer");
    Ok(())
}

/// A search path no entry of its package answered resolves once a reload
/// finds the entry added.
#[test]
fn missing_candidate_appears() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let package = dir.path().join("package.usdz");
    write_search_package(&package, &[])?;
    let stage = search_stage(dir.path(), &package)?;
    assert_eq!(stage.attribute("/P.probe")?.get::<i32>()?, None, "x.usda is nowhere");

    write_search_package(&package, &[("sub/x.usda", 2)])?;
    stage.reload()?;
    assert_eq!(stage.attribute("/P.probe")?.get::<i32>()?, Some(2));
    Ok(())
}

/// A package that loses the entry a search path named falls back beside
/// its root layer on a reload.
#[test]
fn package_entry_removed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let package = dir.path().join("package.usdz");
    write_search_package(&package, &[("x.usda", 1), ("sub/x.usda", 2)])?;
    let stage = search_stage(dir.path(), &package)?;
    assert_eq!(stage.attribute("/P.probe")?.get::<i32>()?, Some(2));

    write_search_package(&package, &[("x.usda", 1)])?;
    // The layer the entry held no longer resolves, which the reload reports
    // once the rest have reloaded.
    let reloaded = stage.reload();
    assert!(
        matches!(reloaded, Err(openusd::Error::UnresolvedAsset(_))),
        "{reloaded:?}"
    );
    assert_eq!(stage.attribute("/P.probe")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A stage opened without a session layer should report no session layer.
#[test]
fn no_session_layer_by_default() -> Result<()> {
    let stage = Stage::open(fixture_path("session_root.usda"))?;

    assert!(!stage.has_session_layer());
    assert!(stage.session_layer().is_none());
    assert_eq!(stage.layer_count(), 1);

    Ok(())
}

/// `defaultPrim` should come from the root layer, not the session layer.
#[test]
fn session_layer_does_not_affect_default_prim() -> Result<()> {
    let stage = open_with_session()?;
    assert_eq!(stage.default_prim().as_deref(), Some("World"));
    Ok(())
}

/// Children defined only in the root layer should still be visible
/// when a session layer is present.
#[test]
fn session_layer_preserves_children() -> Result<()> {
    let stage = open_with_session()?;

    let children = child_names(&stage, "/World")?;
    assert!(
        children.contains(&"Child".to_string()),
        "root layer's children should be visible: got {children:?}"
    );

    Ok(())
}

#[test]
fn api_schemas_returns_applied_schemas() -> Result<()> {
    let stage = Stage::open("fixtures/api_schemas.usda")?;
    let geo = sdf::Path::new("/World/Geo")?;
    let schemas = stage.prim(geo.clone())?.api_schemas()?;
    assert!(schemas.contains(&tf::Token::from("MaterialBindingAPI")));
    assert!(schemas.contains(&tf::Token::from("SkelBindingAPI")));
    Ok(())
}

#[test]
fn api_schemas_compose_list_ops() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def Xform "World"
{
    def Mesh "Geo" (
        append apiSchemas = ["WeakAPI", "RemovedAPI"]
    )
    {
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("middle.usda"),
        r#"#usda 1.0
(
    subLayers = [
        @weak.usda@
    ]
)

over "World"
{
    over "Geo" (
        prepend apiSchemas = ["StrongAPI"]
    )
    {
    }
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    subLayers = [
        @middle.usda@
    ]
)

over "World"
{
    over "Geo" (
        delete apiSchemas = ["RemovedAPI"]
    )
    {
    }
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let schemas = stage.prim(sdf::Path::new("/World/Geo")?)?.api_schemas()?;
    assert_eq!(schemas, vec![tf::Token::from("StrongAPI"), tf::Token::from("WeakAPI")]);
    Ok(())
}

#[test]
fn api_schemas_compose_reorder_list_op() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def Xform "World"
{
    def Mesh "Geo" (
        apiSchemas = ["A", "B", "C"]
    )
    {
    }
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    subLayers = [
        @weak.usda@
    ]
)

over "World"
{
    over "Geo" (
        reorder apiSchemas = ["C", "A"]
    )
    {
    }
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let schemas = stage.prim(sdf::Path::new("/World/Geo")?)?.api_schemas()?;
    assert_eq!(
        schemas,
        vec![tf::Token::from("C"), tf::Token::from("A"), tf::Token::from("B")]
    );
    Ok(())
}

/// Inherit arc: a class authoring `apiSchemas` contributes to the
/// inheriting prim's composed list, with the local prim's edits applied
/// on top. `has_api_schema` (the surface physics / skel readers depend
/// on) sees both opinions.
#[test]
fn api_schemas_via_inherit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

class "_Base" (
    prepend apiSchemas = ["BaseAPI"]
)
{
}

def Xform "World"
{
    def Mesh "Geo" (
        inherits = </_Base>
        prepend apiSchemas = ["LocalAPI"]
    )
    {
    }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let geo = sdf::Path::new("/World/Geo")?;
    assert_eq!(
        stage.prim(geo.clone())?.api_schemas()?,
        vec![tf::Token::from("LocalAPI"), tf::Token::from("BaseAPI")],
    );
    assert!(stage.prim(geo.clone())?.has_api_schema("BaseAPI")?);
    assert!(stage.prim(geo.clone())?.has_api_schema("LocalAPI")?);
    Ok(())
}

/// Reference arc: a referenced asset's `apiSchemas` compose into the
/// referencing prim's list, with the local layer's edits applied on top.
#[test]
fn api_schemas_via_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Source"
)

def Mesh "Source" (
    prepend apiSchemas = ["AssetAPI"]
)
{
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

def Xform "World"
{
    def "Geo" (
        references = @asset.usda@
        prepend apiSchemas = ["LocalAPI"]
    )
    {
    }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let geo = sdf::Path::new("/World/Geo")?;
    assert_eq!(
        stage.prim(geo.clone())?.api_schemas()?,
        vec![tf::Token::from("LocalAPI"), tf::Token::from("AssetAPI")],
    );
    Ok(())
}

/// Variant arc: a selected variant authoring `apiSchemas` contributes to
/// the variant-set-owning prim's composed list.
#[test]
fn api_schemas_via_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

def Xform "World"
{
    def Mesh "Geo" (
        variants = {
            string mode = "full"
        }
        prepend variantSets = "mode"
        prepend apiSchemas = ["LocalAPI"]
    )
    {
        variantSet "mode" = {
            "full" (
                prepend apiSchemas = ["VariantAPI"]
            ) {
            }
            "empty" {
            }
        }
    }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let geo = sdf::Path::new("/World/Geo")?;
    let schemas = stage.prim(geo.clone())?.api_schemas()?;
    assert!(
        schemas.contains(&tf::Token::from("VariantAPI")),
        "variant contribution missing: {schemas:?}",
    );
    assert!(
        schemas.contains(&tf::Token::from("LocalAPI")),
        "local contribution missing: {schemas:?}",
    );
    Ok(())
}

/// A path that names no prim gives the invalid prim, as C++
/// `GetPrimAtPath` does, even where its owning prim is composed.
#[test]
fn prim_at_non_prim_path() -> Result<()> {
    let stage = Stage::open("fixtures/api_schemas.usda")?;
    assert!(stage.prim("/World/Geo")?.is_valid()?);
    for path in [
        "/World/Geo.points",
        "/World/Geo{v=a}",
        "/World{v=a}Geo",
        "World/Geo",
        ".",
    ] {
        let prim = stage.prim(path)?;
        assert!(prim.path().is_empty(), "{path}");
        assert!(!prim.is_valid()?, "{path}");
        assert!(prim.api_schemas()?.is_empty(), "{path}");
    }
    let root = stage.prim("/")?;
    assert!(root.path().is_abs_root());
    assert!(root.is_valid()?);
    assert_eq!(root.children()?.len(), 1);
    Ok(())
}

#[test]
fn connection_paths_compose_list_ops() -> Result<()> {
    // Stack: weak sublayer authors `append`; root layer authors
    // `prepend`. `connection_paths` must fold edits across both
    // layers, not return only the strongest layer's list op.
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def Shader "Mat"
{
    color3f outputs:out
    append color3f inputs:in.connect = [</Mat.outputs:out>]
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    subLayers = [
        @weak.usda@
    ]
)

over "Mat"
{
    prepend color3f inputs:in.connect = [</Mat.outputs:strong>]
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let conns = connections(&stage, &sdf::Path::new("/Mat.inputs:in")?)?;
    assert_eq!(
        conns,
        vec![
            sdf::Path::new("/Mat.outputs:strong")?,
            sdf::Path::new("/Mat.outputs:out")?
        ]
    );
    Ok(())
}

#[test]
fn relationship_targets_compose_list_ops() -> Result<()> {
    // Weak sublayer appends a target; root prepends one. Raw targets must
    // fold list-op edits across both layers (spec 12.2.6, 12.4).
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Set"
{
    def "A" {}
    def "B" {}
    append rel members = [</Set/B>]
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    subLayers = [
        @weak.usda@
    ]
)

over "Set"
{
    prepend rel members = [</Set/A>]
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let targets = rel_targets(&stage, &sdf::Path::new("/Set.members")?)?;
    assert_eq!(targets, vec![sdf::Path::new("/Set/A")?, sdf::Path::new("/Set/B")?]);
    Ok(())
}

#[test]
fn relationship_targets_remap_reference() -> Result<()> {
    // Targets authored in a referenced asset's namespace resolve into the
    // referencing prim's namespace (spec 12.4 raw targets across arcs).
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Source"
)

def "Source"
{
    def "Child" {}
    rel members = [</Source/Child>]
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

def "Inst" (
    references = @asset.usda@
)
{
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let targets = rel_targets(&stage, &sdf::Path::new("/Inst.members")?)?;
    assert_eq!(targets, vec![sdf::Path::new("/Inst/Child")?]);
    Ok(())
}

#[test]
fn forwarded_targets_honor_mask() -> Result<()> {
    // Forwarding must not read a relationship on a masked-out prim, so the
    // chain stops at /Hidden.rel, which is returned as authored (C++ follows
    // a relationship only through a valid prim); a direct prim target to the
    // masked prim is returned too (raw target value, not a query).
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

def "Vis"
{
    rel chain = [</Hidden.rel>]
    rel direct = [</Hidden>]
}

def "Hidden"
{
    rel rel = [</Hidden/Geom>]
    def "Geom" {}
}
"#,
    )?;

    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Vis"])?)
        .open(root.to_str().expect("utf-8 temp path"))?;

    // /Hidden is masked out: its relationship is not followed.
    assert_eq!(
        fwd_targets(&stage, &sdf::Path::new("/Vis.chain")?)?,
        paths(&["/Hidden.rel"])
    );
    // A direct prim target is still returned, matching raw targets.
    assert_eq!(
        fwd_targets(&stage, &sdf::Path::new("/Vis.direct")?)?,
        vec![sdf::Path::new("/Hidden")?]
    );
    Ok(())
}

#[test]
fn connection_paths_remap_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Source"
)

def Shader "Source"
{
    color3f outputs:out
    color3f inputs:in.connect = [</Source.outputs:out>]
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

def Shader "Mat" (
    references = @asset.usda@
)
{
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let input = sdf::Path::new("/Mat.inputs:in")?;
    let output = sdf::Path::new("/Mat.outputs:out")?;
    assert_eq!(connections(&stage, &input)?, vec![output.clone()]);

    let graph = usd::ConnectionGraph::from_stage(&stage)?;
    assert_eq!(graph.sources(&input), std::slice::from_ref(&output));
    assert_eq!(graph.sinks(&output), &[input]);
    Ok(())
}

#[test]
fn api_schemas_empty_for_prim_without_schemas() -> Result<()> {
    let stage = Stage::open("fixtures/api_schemas.usda")?;
    let props = sdf::Path::new("/World/Props")?;
    assert!(stage.prim(props)?.api_schemas()?.is_empty());
    Ok(())
}

#[test]
fn has_api_schema_matches_applied() -> Result<()> {
    let stage = Stage::open("fixtures/api_schemas.usda")?;
    let geo = sdf::Path::new("/World/Geo")?;
    assert!(stage.prim(geo.clone())?.has_api_schema("MaterialBindingAPI")?);
    assert!(!stage.prim(geo.clone())?.has_api_schema("SkelRootAPI")?);
    Ok(())
}

#[test]
fn type_name_returns_prim_type() -> Result<()> {
    let stage = Stage::open("fixtures/api_schemas.usda")?;
    assert_eq!(
        stage.prim(sdf::Path::new("/World/Geo")?)?.type_name()?.as_deref(),
        Some("Mesh")
    );
    assert_eq!(
        stage.prim(sdf::Path::new("/World")?)?.type_name()?.as_deref(),
        Some("Xform")
    );
    Ok(())
}

fn open_stage_queries_fixture() -> Result<Stage> {
    Stage::open("fixtures/stage_queries.usda")
}

#[test]
fn active_loaded() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    assert!(stage.prim("/World/ActiveParent/Child")?.is_active()?);
    assert!(stage.prim("/World/ActiveParent/Child")?.is_loaded()?);

    assert!(!stage.prim("/World/InactiveParent")?.is_active()?);
    assert!(!stage.prim("/World/InactiveParent/Child")?.is_active()?);
    assert!(!stage.prim("/World/InactiveParent/Child")?.is_loaded()?);

    assert!(!stage.prim("/World/Missing")?.is_active()?);
    Ok(())
}

/// Records every layer the wrapped resolver opens, to verify lazy loading: a
/// reference/payload target is read from disk only when composition reaches its
/// arc, never at stage-open time.
struct RecordingResolver {
    inner: ar::DefaultResolver,
    opened: Arc<Mutex<Vec<String>>>,
    /// Every path it was asked to resolve.
    resolved: Arc<Mutex<Vec<String>>>,
}

impl RecordingResolver {
    fn new(opened: Arc<Mutex<Vec<String>>>) -> Self {
        Self {
            inner: ar::DefaultResolver::new(),
            opened,
            resolved: Arc::default(),
        }
    }
}

impl ar::Resolver for RecordingResolver {
    fn create_identifier(
        &self,
        asset_path: &str,
        anchor: Option<&ar::ResolvedPath>,
        context: &ar::ResolverContext,
    ) -> String {
        self.inner.create_identifier(asset_path, anchor, context)
    }
    fn resolve(&self, asset_path: &str, context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        self.resolved.lock().unwrap().push(asset_path.to_owned());
        self.inner.resolve(asset_path, context)
    }
    fn create_default_context(&self) -> ar::ResolverContext {
        self.inner.create_default_context()
    }

    fn create_default_context_for_asset(&self, asset_path: &str) -> ar::ResolverContext {
        self.inner.create_default_context_for_asset(asset_path)
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
        self.inner.resolve_for_new_asset(asset_path)
    }
    fn open_asset(&self, resolved_path: &ar::ResolvedPath) -> std::io::Result<Box<dyn ar::Asset>> {
        self.opened.lock().unwrap().push(resolved_path.to_string());
        self.inner.open_asset(resolved_path)
    }
    fn identity(&self) -> String {
        self.inner.identity()
    }
    fn is_context_dependent_path(&self, asset_path: &str) -> bool {
        self.inner.is_context_dependent_path(asset_path)
    }
    fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        self.inner.in_memory_identifier(asset_path)
    }
    fn modification_timestamp(&self, asset_path: &str, resolved_path: &ar::ResolvedPath) -> Option<SystemTime> {
        self.inner.modification_timestamp(asset_path, resolved_path)
    }

    fn open_asset_for_write(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
        self.inner.open_asset_for_write(resolved_path)
    }
}

/// A reference target is opened only when composition reaches its arc, not at
/// stage-open time, and then exactly once.
#[test]
fn lazy_reference_loads_on_demand() -> Result<()> {
    let path = composition_path("references/reference_same_folder.usda");
    let opened = Arc::new(Mutex::new(Vec::new()));
    let stage = Stage::builder()
        .resolver(RecordingResolver::new(opened.clone()))
        .open(&path)?;

    let opened_has = |needle: &str| opened.lock().unwrap().iter().any(|p| p.contains(needle));

    // Opening the stage reads only the root layer; the reference target stays
    // closed until composition reaches the arc on `/World`.
    assert!(opened_has("reference_same_folder"));
    assert!(!opened_has("_stage.usda"), "reference target must not load at open");
    assert_eq!(stage.layer_count(), 1);

    // Composing `/World` follows its reference, opening the target exactly once.
    let _ = child_names(&stage, "/World")?;
    assert!(opened_has("_stage.usda"), "composing the prim must load its reference");
    assert_eq!(stage.layer_count(), 2);
    let target_opens = opened
        .lock()
        .unwrap()
        .iter()
        .filter(|p| p.contains("_stage.usda"))
        .count();
    assert_eq!(target_opens, 1, "the reference target loads exactly once");
    Ok(())
}

/// A prim below a reference whose target is not loaded yet is asked about
/// first: composing its parent demands the target, so the answers found
/// before the load lands are not kept, and the prim reads as it composes
/// once the target is in.
#[test]
fn deep_query_before_reference_load() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"P\" (\n    references = @./t.usda@</T>\n)\n{\n}\n",
    )?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"T\" {\n    def \"Child\" {\n        def \"Leaf\" {}\n    }\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.layer_count(), 1, "the reference target loads on demand");

    let leaf = stage.prim("/P/Child/Leaf")?;
    assert!(leaf.is_valid()?, "the leaf composes from the loaded target");
    assert!(leaf.is_defined()?);
    assert!(leaf.is_active()?);
    let mut visited = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT, |path| visited.push(path.clone()))?;
    assert!(visited.contains(&sdf::path("/P/Child/Leaf")?));
    Ok(())
}

/// Opening a stage reads its root and session layers once each: the read that
/// composes their expression variables is the one their stacks are built from.
#[test]
fn root_layers_read_once() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let session = dir.path().join("session.usda");
    fs::write(&root, "#usda 1.0\ndef \"World\" {}\n")?;
    fs::write(&session, "#usda 1.0\n")?;
    let opened = Arc::new(Mutex::new(Vec::new()));
    Stage::builder()
        .resolver(RecordingResolver::new(opened.clone()))
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;

    let opens = |name: &str| {
        opened
            .lock()
            .unwrap()
            .iter()
            .filter(|path| path.ends_with(name))
            .count()
    };
    assert_eq!(opens("root.usda"), 1);
    assert_eq!(opens("session.usda"), 1);
    Ok(())
}

/// A muted reference target contributes nothing and is never read from disk,
/// even once composition reaches its arc, and surfaces a `MutedAssetPath`
/// diagnostic.
#[test]
fn muted_reference_target_not_opened() -> Result<()> {
    let path = composition_path("references/reference_same_folder.usda");
    let target = composition_path("references/_stage.usda");
    let opened = Arc::new(Mutex::new(Vec::new()));
    // Mute the reference target by its canonical identifier.
    let muted_id = ar::DefaultResolver::new().create_identifier(&target, None, ar::ResolverContext::empty());
    let stage = Stage::builder()
        .resolver(RecordingResolver::new(opened.clone()))
        .mute([muted_id])
        .open(&path)?;

    // Composing `/World` reaches the muted reference; it is recognized as muted
    // before the loader would open it.
    let _ = child_names(&stage, "/World")?;
    assert!(
        !opened.lock().unwrap().iter().any(|p| p.contains("_stage.usda")),
        "a muted reference target must never be opened"
    );
    let errors = stage.composition_errors();
    let muted = errors
        .iter()
        .filter(|e| {
            matches!(
                e,
                pcp::CompositionDiagnostic::MutedAssetPath { arc: pcp::ArcType::Reference, asset_path, .. }
                    if asset_path.contains("_stage.usda")
            )
        })
        .count();
    assert_eq!(
        muted, 1,
        "a muted reference target must surface exactly one MutedAssetPath diagnostic, got {errors:?}"
    );
    Ok(())
}

/// Unmuting a reference target that was muted *before it ever loaded* recomposes
/// the referrer: the arc was skipped at the demand point (the target never
/// interned, so the layer-keyed mute fanout cannot find the referrer), and the
/// unmute fans out by the target's canonical identifier instead — dropping the
/// stale index so the load barrier finally opens the target on the next query.
#[test]
fn unmute_unloaded_reference_recomposes() -> Result<()> {
    let path = composition_path("references/reference_same_folder.usda");
    let target = composition_path("references/_stage.usda");
    let opened = Arc::new(Mutex::new(Vec::new()));
    let muted_id = ar::DefaultResolver::new().create_identifier(&target, None, ar::ResolverContext::empty());
    let stage = Stage::builder()
        .resolver(RecordingResolver::new(opened.clone()))
        .mute([muted_id.clone()])
        .open(&path)?;

    // While muted, the reference is skipped and its target is never opened, so
    // `/World` composes with no referenced children.
    assert_eq!(child_names(&stage, "/World")?, Vec::<String>::new());
    assert!(
        !opened.lock().unwrap().iter().any(|p| p.contains("_stage.usda")),
        "a muted reference target must never be opened"
    );

    // Unmuting the never-loaded target must recompose `/World`: the load barrier
    // opens the target on demand and the reference brings in its children.
    stage.unmute_layer(&muted_id);
    assert_eq!(
        child_names(&stage, "/World")?,
        vec!["Cube"],
        "unmuting a never-loaded reference target recomposes the referrer"
    );
    assert!(
        opened.lock().unwrap().iter().any(|p| p.contains("_stage.usda")),
        "unmuting must let the load barrier open the now-unmuted target"
    );
    Ok(())
}

#[test]
fn load_none() -> Result<()> {
    let path = composition_path("payload/payload_same_folder.usda");

    let loaded = Stage::open(&path)?;
    // Lazy loading: only the root layer is loaded until composition reaches the
    // payload arc on `/World`.
    assert_eq!(loaded.layer_count(), 1);
    assert!(loaded.prim("/World")?.is_loaded()?);
    assert_eq!(child_names(&loaded, "/World")?, vec!["Cube"]);
    // Composing `/World` pulled its payload target in, so it is now loaded.
    assert_eq!(loaded.layer_count(), 2);

    let unloaded = Stage::builder().load(InitialLoadSet::LoadNone).open(&path)?;
    assert_eq!(unloaded.initial_load_set(), InitialLoadSet::LoadNone);
    assert_eq!(unloaded.layer_count(), 1);
    assert!(!unloaded.prim("/World")?.is_loaded()?);
    assert_eq!(child_names(&unloaded, "/World")?, Vec::<String>::new());

    let mut prims = Vec::new();
    unloaded.traverse(PrimPredicate::DEFAULT, |p| prims.push(p.as_str().to_string()))?;
    assert!(prims.is_empty());
    Ok(())
}

/// Runtime `load`/`unload` mutate the effective load state incrementally,
/// independent of the stage's open-time `InitialLoadSet`.
#[test]
fn runtime_load_unload() -> Result<()> {
    let path = composition_path("payload/payload_same_folder.usda");
    let stage = Stage::builder().load(InitialLoadSet::LoadNone).open(&path)?;
    assert!(!stage.prim("/World")?.is_loaded()?);

    stage.load("/World", LoadPolicy::WithDescendants).unwrap();
    assert!(stage.prim("/World")?.is_loaded()?);
    assert_eq!(child_names(&stage, "/World")?, vec!["Cube"]);

    stage.unload("/World").unwrap();
    assert!(!stage.prim("/World")?.is_loaded()?);
    assert_eq!(child_names(&stage, "/World")?, Vec::<String>::new());
    Ok(())
}

/// `set_load_rules` installs a caller-built table wholesale, and `load_rules`
/// reads back exactly what was installed.
#[test]
fn set_load_rules_round_trips() -> Result<()> {
    let path = composition_path("payload/payload_same_folder.usda");
    let stage = Stage::open(&path)?;

    let mut rules = pcp::LoadRules::all();
    rules.unload(sdf::Path::new("/World")?);
    stage.set_load_rules(rules.clone());

    assert_eq!(stage.load_rules(), rules);
    assert!(!stage.prim("/World")?.is_loaded()?);
    Ok(())
}

/// A redundant `load`/`unload` call — one that resolves to the same load
/// rules already in effect — fires no [`usd::Cause::LoadRules`] notification,
/// since nothing was actually invalidated.
#[test]
fn load_noop_fires_no_notification() -> Result<()> {
    let path = composition_path("payload/payload_same_folder.usda");
    let stage = Stage::open(&path)?;
    let calls = Rc::new(RefCell::new(0));
    let _token = {
        let calls = calls.clone();
        stage.add_sink(RecordingSink {
            load_rules: Some(Box::new(move |_stage, _resynced| {
                *calls.borrow_mut() += 1;
            })),
            ..Default::default()
        })?
    };

    // Already loaded with the default (empty) rules -- a true no-op.
    stage.load("/World", LoadPolicy::WithDescendants).unwrap();
    assert_eq!(
        *calls.borrow(),
        0,
        "already-loaded path with default rules fires nothing"
    );

    stage.unload("/World").unwrap();
    assert_eq!(*calls.borrow(), 1);

    stage.unload("/World").unwrap();
    assert_eq!(*calls.borrow(), 1, "repeated unload is a no-op");
    Ok(())
}

/// Writes a three-layer payload chain (`root` -> `/World/A` payloads `a.usda`
/// -> `/World/A/Deep` payloads `deep.usda`) into a fresh temp directory, for
/// tests exercising nested load-rule interactions.
fn write_nested_payload_scene(dir: &std::path::Path) -> Result<std::path::PathBuf> {
    let root = dir.join("root.usda");
    let a = dir.join("a.usda");
    let deep = dir.join("deep.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"A\" (\n        payload = @a.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &a,
        "#usda 1.0\n(\n    defaultPrim = \"A\"\n)\ndef \"A\" {\n    def \"Deep\" (\n        payload = @deep.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &deep,
        "#usda 1.0\n(\n    defaultPrim = \"Deep\"\n)\ndef \"Deep\" {\n    custom double x = 42\n}\n",
    )?;
    Ok(root)
}

/// `find_loadable` lists the payload-carrying prims the stage composes under
/// `root`: a payload nested behind an unloaded one is found once that one
/// loads, and the rules stay as they were. `load_set` reports only what the
/// rules include.
#[test]
fn nested_payload_find_loadable_and_load_set() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_nested_payload_scene(dir.path())?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;

    assert_eq!(stage.find_loadable("/World")?, vec![sdf::path("/World/A")?]);
    assert!(stage.load_set()?.is_empty(), "load rules still say LoadNone");
    assert!(!stage.prim("/World/A")?.is_loaded()?);

    stage.load("/World/A", LoadPolicy::WithDescendants).unwrap();
    let both = vec![sdf::path("/World/A")?, sdf::path("/World/A/Deep")?];
    assert_eq!(stage.find_loadable("/World")?, both);
    assert_eq!(stage.load_set()?, both);
    Ok(())
}

/// `find_loadable` answers as C++ 26.08 `UsdStage::FindLoadable` does: over
/// the prims composed, instance proxies included, leaving out inactive
/// prims and a root that is no prim, with nothing loaded and with
/// everything loaded.
#[test]
fn find_loadable_cpp_parity() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_nested_payload_scene(dir.path())?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\
         def \"World\" {\n    def \"A\" (payload = @a.usda@) {}\n    def \"Off\" (\n        active = false\n        payload = @a.usda@\n    ) {}\n}\n\
         def \"Q\" {\n    def \"P\" (payload = @a.usda@) {}\n}\n\
         def \"I1\" (\n    instanceable = true\n    references = </Q>\n) {}\n\
         def \"I2\" (\n    instanceable = true\n    references = </Q>\n) {}\n",
    )?;
    let none = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    assert_eq!(none.find_loadable("/")?, paths(&["/I1/P", "/I2/P", "/Q/P", "/World/A"]));
    assert_eq!(none.find_loadable("/World")?, paths(&["/World/A"]));
    assert_eq!(none.find_loadable("/Missing")?, []);
    assert_eq!(none.find_loadable("/World/Off")?, []);
    assert_eq!(none.find_loadable("/I1")?, paths(&["/I1/P"]));
    let all = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        all.find_loadable("/")?,
        paths(&[
            "/I1/P",
            "/I1/P/Deep",
            "/I2/P",
            "/I2/P/Deep",
            "/Q/P",
            "/Q/P/Deep",
            "/World/A",
            "/World/A/Deep",
        ])
    );
    assert_eq!(all.find_loadable("/I1")?, paths(&["/I1/P", "/I1/P/Deep"]));
    assert_eq!(all.find_loadable("/I1/P")?, paths(&["/I1/P", "/I1/P/Deep"]));
    assert_eq!(all.find_loadable("/I1/P.x")?, []);
    let prototype = all.prim("/I1")?.prototype()?.expect("/I1 is an instance");
    assert_eq!(
        all.find_loadable(prototype.clone())?,
        [prototype.append_child("P")?, prototype.append_path("P/Deep")?]
    );
    Ok(())
}

/// A prim whose payload a reference brings in, though its own `payload`
/// field is empty, is loadable, as in C++ 26.08: its index composes the
/// arc. A path through a variant
/// selection names no prim on the stage.
#[test]
fn find_loadable_referenced_payload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_nested_payload_scene(dir.path())?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\
         def \"B\" (payload = @a.usda@) {}\n\
         def \"R\" (\n    payload = None\n    references = </B>\n) {}\n\
         def \"M\" (\n    variants = {\n        string v = \"x\"\n    }\n    prepend variantSets = \"v\"\n)\n{\n    variantSet \"v\" = {\n        \"x\" {\n            def \"Child\" (payload = @a.usda@) {}\n        }\n    }\n}\n",
    )?;
    let none = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    assert_eq!(none.find_loadable("/")?, paths(&["/B", "/M/Child", "/R"]));
    assert_eq!(none.find_loadable("/M{v=x}Child")?, []);
    let all = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        all.find_loadable("/")?,
        paths(&["/B", "/B/Deep", "/M/Child", "/M/Child/Deep", "/R", "/R/Deep",])
    );
    assert_eq!(all.find_loadable("/M{v=x}Child")?, []);
    Ok(())
}

/// `load_set` names a payload that instances share once, by a stage path,
/// though the instance holding it is nested in another prototype: C++ 26.08
/// names it at one instance's proxy path.
#[test]
fn load_set_nested_instances() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_nested_payload_scene(dir.path())?;
    fs::write(
        dir.path().join("lib.usda"),
        "#usda 1.0\ndef \"Q\" {\n    def \"P\" (payload = @deep.usda@) {}\n}\ndef \"Outer\" {\n    def \"N\" (\n        instanceable = true\n        references = </Q>\n    ) {}\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"I1\" (\n    instanceable = true\n    references = @lib.usda@</Outer>\n) {}\ndef \"I2\" (\n    instanceable = true\n    references = @lib.usda@</Outer>\n) {}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.find_loadable("/")?, paths(&["/I1/N/P", "/I2/N/P"]));
    let loaded = stage.load_set()?;
    assert!(
        loaded == paths(&["/I1/N/P"]) || loaded == paths(&["/I2/N/P"]),
        "{loaded:?}"
    );
    Ok(())
}

/// A crate file from before payload list ops stores `payload = None` as one
/// payload with no asset path, which composes no payload arc: the prim stays
/// loaded and is not loadable, as C++ 26.08 reads the C++
/// `testUsdCratePayloadConversionFromVersion07` asset.
#[test]
fn legacy_crate_payload_none() -> Result<()> {
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open("fixtures/crate07_single_payload.usdc")?;
    assert_eq!(stage.find_loadable("/")?, paths(&["/PayloadRef1", "/PayloadRef2"]));
    assert!(stage.prim("/PayloadRefNone")?.is_loaded()?);
    assert!(!stage.prim("/PayloadRef1")?.is_loaded()?);
    Ok(())
}

/// `load_and_unload` applies every unload before any load, so a path in both
/// sets ends up loaded.
#[test]
fn load_and_unload_same_path_prefers_load() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_nested_payload_scene(dir.path())?;
    let stage = Stage::open(root.to_str().unwrap())?;

    stage
        .load_and_unload(
            [(sdf::path("/World/A")?, LoadPolicy::WithDescendants)],
            [sdf::path("/World/A")?],
        )
        .unwrap();
    assert!(stage.prim("/World/A")?.is_loaded()?);
    Ok(())
}

/// Unloading an ancestor while loading one of its descendants in the same
/// `load_and_unload` call still leaves the descendant reachable: the
/// ancestor's own payload reopens just enough to expose it (`Rule::Only` via
/// `LoadRules::effective_rule`'s lookahead).
#[test]
fn load_and_unload_nested_ancestor_descendant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_nested_payload_scene(dir.path())?;
    let stage = Stage::open(root.to_str().unwrap())?;

    stage
        .load_and_unload(
            [(sdf::path("/World/A/Deep")?, LoadPolicy::WithDescendants)],
            [sdf::path("/World/A")?],
        )
        .unwrap();
    assert!(stage.prim("/World/A")?.is_loaded()?);
    assert!(stage.prim("/World/A/Deep")?.is_loaded()?);
    assert_eq!(
        stage
            .attribute("/World/A/Deep.x")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(42.0))
    );
    Ok(())
}

/// A `load_and_unload` naming both sets resyncs every path it names, one
/// already loaded among them: C++ `UsdStage::LoadAndUnload` checks for a no-op
/// only when one of the two sets is empty. A `load` of one of those paths
/// alone is still a no-op.
#[test]
fn load_and_unload_resyncs_both() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("p.usda"),
        "#usda 1.0\ndef \"X\" {\n    def \"C\" {}\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"A\" (payload = @p.usda@</X>) {}\n    def \"B\" (payload = @p.usda@</X>) {}\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let notices = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let notices = notices.clone();
        stage.add_sink(RecordingSink {
            load_rules: Some(Box::new(move |_stage, resynced| {
                notices.borrow_mut().push(resynced.subtrees.clone());
            })),
            ..Default::default()
        })?
    };

    stage.load("/World/A", LoadPolicy::WithDescendants).unwrap();
    assert!(notices.borrow().is_empty(), "/World/A is already loaded");

    stage
        .load_and_unload([("/World/A", LoadPolicy::WithDescendants)], ["/World/B"])
        .unwrap();
    assert_eq!(
        *notices.borrow(),
        vec![vec![sdf::path("/World/A")?, sdf::path("/World/B")?]]
    );
    Ok(())
}

/// `Prim::load` / `Prim::unload` act on the prim's own path, so a handle is
/// enough to change the stage's load state (C++ `UsdPrim::Load` / `Unload`),
/// and each `LoadPolicy` reaches a different depth.
#[test]
fn prim_load_unload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_nested_payload_scene(dir.path())?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;
    assert!(!stage.prim("/World/A")?.is_loaded()?);

    // The prim's own payload comes in; the one nested under it stays out.
    stage.prim("/World/A")?.load(LoadPolicy::WithoutDescendants);
    assert!(stage.prim("/World/A")?.is_loaded()?);
    assert!(!stage.prim("/World/A/Deep")?.is_loaded()?);
    assert!(
        stage
            .load_rules()
            .is_loaded_with_no_descendants(&sdf::path("/World/A")?)
    );

    stage.prim("/World/A")?.load(LoadPolicy::WithDescendants);
    assert!(stage.prim("/World/A/Deep")?.is_loaded()?);
    assert!(
        stage
            .load_rules()
            .is_loaded_with_all_descendants(&sdf::path("/World/A")?)
    );
    assert_eq!(stage.attribute("/World/A/Deep.x")?.get::<f64>()?, Some(42.0));

    stage.prim("/World/A")?.unload();
    assert!(!stage.prim("/World/A")?.is_loaded()?);
    assert_eq!(child_names(&stage, "/World/A")?, Vec::<String>::new());
    Ok(())
}

/// A path in a prototype's `/__Prototype_N` namespace is dropped before it
/// reaches the rule table, so `Prim::load` / `Prim::unload` on prim reached
/// through `Prim::prototype` author nothing — the leniency `Stage::load`
/// documents. The same call on the instance's own real-namespace path does
/// author a rule, so the gate is selective rather than inert.
#[test]
fn prototype_load_ignored() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let proto = dir.path().join("proto.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"Inst\" (\n        instanceable = true\n        references = @proto.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &proto,
        "#usda 1.0\n(\n    defaultPrim = \"Proto\"\n)\ndef \"Proto\" {\n    def \"Child\" {}\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let prototype = stage.prim("/World/Inst")?.prototype()?.expect("Inst is an instance");
    let before = stage.load_rules();

    stage.prim(&prototype)?.unload();
    assert_eq!(stage.load_rules(), before, "the prototype root authors no rule");

    stage.prim(&sdf::path(format!("{prototype}/Child"))?)?.unload();
    assert_eq!(stage.load_rules(), before, "nor does a prim inside the prototype");

    stage.prim("/World/Inst/Child")?.unload();
    assert_ne!(stage.load_rules(), before, "the real-namespace path does author one");
    Ok(())
}

/// Two instances sharing identical arcs mint one prototype by default; giving
/// one instance's descendant a different runtime load rule than the other's
/// splits them into separate prototypes (`InstanceKey` folds in each
/// instance's own load rules, re-rooted onto its path).
#[test]
fn instance_descendant_load_rule_splits_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let proto = dir.path().join("proto.usda");
    let heavy = dir.path().join("heavy.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"InstA\" (\n        instanceable = true\n        references = @proto.usda@\n    ) {}\n    def \"InstB\" (\n        instanceable = true\n        references = @proto.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &proto,
        "#usda 1.0\n(\n    defaultPrim = \"Proto\"\n)\ndef \"Proto\" {\n    def \"Heavy\" (\n        payload = @heavy.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &heavy,
        "#usda 1.0\n(\n    defaultPrim = \"Heavy\"\n)\ndef \"Heavy\" {\n    custom double x = 1\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let proto_a = stage.prim("/World/InstA")?.prototype()?.expect("InstA is an instance");
    let proto_b = stage.prim("/World/InstB")?.prototype()?.expect("InstB is an instance");
    assert_eq!(
        proto_a, proto_b,
        "identical composition and load state share a prototype"
    );

    stage.unload("/World/InstA/Heavy").unwrap();

    let proto_a = stage.prim("/World/InstA")?.prototype()?.expect("still an instance");
    let proto_b = stage.prim("/World/InstB")?.prototype()?.expect("still an instance");
    assert_ne!(
        proto_a, proto_b,
        "differing load rules on a descendant split the prototype"
    );
    Ok(())
}

/// A caller-supplied `set_load_rules` table naming a synthetic
/// `/__Prototype_N` path directly is stripped before it is stored: load rules
/// are only ever meaningful in real-instance-namespace terms (see
/// `instance_descendant_load_rule_splits_prototype`), and unlike `load`/
/// `unload`, a raw `set_load_rules` call has no other gate against it.
#[test]
fn set_load_rules_strips_prototype_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let proto = dir.path().join("proto.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"Inst\" (\n        instanceable = true\n        references = @proto.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &proto,
        "#usda 1.0\n(\n    defaultPrim = \"Proto\"\n)\ndef \"Proto\" {}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let prototype = stage.prim("/World/Inst")?.prototype()?.expect("Inst is an instance");

    let mut rules = pcp::LoadRules::all();
    rules.unload(prototype);
    stage.set_load_rules(rules);

    assert!(
        stage.load_rules().is_empty(),
        "the prototype-rooted rule must never be stored"
    );
    Ok(())
}

/// `Prim::is_loaded` gives the same answer whether reached through an
/// instance's own path or through the shared prototype's synthetic path —
/// both route through the prototype's stored relative load rules, not the
/// global table (which never carries prototype-rooted entries).
#[test]
fn is_loaded_through_prototype_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let proto = dir.path().join("proto.usda");
    let heavy = dir.path().join("heavy.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"World\" {\n    def \"Inst\" (\n        instanceable = true\n        references = @proto.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &proto,
        "#usda 1.0\n(\n    defaultPrim = \"Proto\"\n)\ndef \"Proto\" {\n    def \"Heavy\" (\n        payload = @heavy.usda@\n    ) {}\n}\n",
    )?;
    fs::write(
        &heavy,
        "#usda 1.0\n(\n    defaultPrim = \"Heavy\"\n)\ndef \"Heavy\" {\n    custom double x = 1\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let prototype = stage.prim("/World/Inst")?.prototype()?.expect("Inst is an instance");
    let proto_heavy = prototype.append_path("Heavy")?;

    assert!(
        stage.prim(&proto_heavy)?.is_loaded()?,
        "loaded by default before any unload"
    );

    stage.unload("/World/Inst/Heavy").unwrap();

    assert!(
        !stage.prim("/World/Inst/Heavy")?.is_loaded()?,
        "unloaded through the instance's own path"
    );
    assert!(
        !stage.prim(&proto_heavy)?.is_loaded()?,
        "the prototype's own path must report the same, not the previous unconditional loaded"
    );
    Ok(())
}

/// A prim spec that stores no `specifier` composes as `over`, as C++ reads a
/// required field's fallback, ahead of a weaker spec that blocks the field.
#[test]
fn specifier_unstored_over() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@sub.usda@]\n)\nover \"P\" {}\n")?;
    fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"P\" {}\n")?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let field = sdf::FieldKey::Specifier.as_str();
    let path = sdf::path("/P")?;
    stage.edit_layer(&identifier_by_leaf(&stage, "sub.usda"), |edit| {
        edit.data_mut().set_field(&path, field, vt::Value::ValueBlock);
        Ok(())
    })?;
    assert_eq!(stage.prim("/P")?.specifier()?, Some(sdf::Specifier::Over));
    stage.edit_layer(&identifier_by_leaf(&stage, "root.usda"), |edit| {
        edit.data_mut().erase_field(&path, field);
        Ok(())
    })?;
    assert_eq!(stage.prim("/P")?.specifier()?, Some(sdf::Specifier::Over));
    Ok(())
}

#[test]
fn defined_abstract() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    assert_eq!(stage.prim("/World/OverOnly")?.specifier()?, Some(sdf::Specifier::Over));
    assert!(stage.prim("/World/ActiveParent/Child")?.is_defined()?);
    assert!(!stage.prim("/World/OverOnly")?.is_defined()?);
    assert!(!stage.prim("/World/OverParent/Child")?.is_defined()?);

    assert!(stage.prim("/World/ClassParent/Child")?.is_defined()?);
    assert!(stage.prim("/World/ClassParent")?.is_abstract()?);
    assert!(stage.prim("/World/ClassParent/Child")?.is_abstract()?);
    assert!(!stage.prim("/World/ActiveParent/Child")?.is_abstract()?);
    Ok(())
}

#[test]
fn instance_flag() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    assert!(stage.prim("/World/Instance")?.has_composition_arc()?);
    assert!(stage.prim("/World/Instance")?.is_instance()?);

    assert!(!stage.prim("/World/InstanceableNoArc")?.has_composition_arc()?);
    assert!(!stage.prim("/World/InstanceableNoArc")?.is_instance()?);
    Ok(())
}

/// An instance prim's children come only from its composition arcs; a
/// local-only child is discarded (spec 11.3.3).
#[test]
fn instance_children_from_arcs_only() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing.usda"))?;

    assert_eq!(sorted_child_names(&stage, "/Instance")?, ["Child"]);
    // A plain (non-instance) reference still merges local and referenced
    // children.
    assert_eq!(sorted_child_names(&stage, "/NonInstance")?, ["Child", "LocalOnly"]);
    Ok(())
}

/// Instances sharing a prototype resolve descendant values identically and
/// expose the prototype's children (spec 11.3.3).
#[test]
fn shared_instances_resolve_identically() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;

    assert_eq!(
        stage
            .attribute("/A/Child.size")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );
    assert_eq!(
        stage
            .attribute("/B/Child.size")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );
    assert_eq!(
        stage
            .attribute("/C/Child.size")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(9.0))
    );

    assert_eq!(child_names(&stage, "/A")?, vec!["Child".to_string()]);
    assert_eq!(child_names(&stage, "/B")?, vec!["Child".to_string()]);
    Ok(())
}

/// Class arcs that add no shared opinions do not split instances, as in C++
/// `PcpInstanceKey`: `/Set`'s class implied down to `/Set/A` and `/Set/B` is
/// ancestral, so even its opinion on `A/Geo` neither keys nor reaches the
/// instance, and `/C` and `/D` inherit classes nothing defines. All four share
/// one prototype and resolve `Geo.radius` to the referenced asset's value.
#[test]
fn class_arcs_share_prototype() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_class_arcs.usda"))?;

    let prototype = first_prototype(&stage)?;
    for instance in ["/Set/A", "/Set/B", "/C", "/D"] {
        assert_eq!(
            stage.prim(instance)?.prototype()?.as_ref(),
            Some(&prototype),
            "{instance}"
        );
        assert_eq!(
            stage
                .attribute(format!("{instance}/Geo.radius"))?
                .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(1.0)),
            "{instance}"
        );
    }
    assert_eq!(stage.prototypes()?, vec![prototype]);
    Ok(())
}

/// Reads `Geo.radius` under `instance` at the default time.
fn geo_radius(stage: &Stage, instance: &str) -> Result<Option<vt::Value>> {
    stage
        .attribute(format!("{instance}/Geo.radius"))?
        .get_at::<vt::Value>(usd::TimeCode::new(0.0))
}

/// A class that gains its first spec joins the key of the instance inheriting
/// it (C++ `Pcp_ChildNodeInstanceableChanged`): `/C` leaves the prototype it
/// shared, and the opinion reaches `/C` alone, even though `/C` seeded that
/// prototype. Removing the class again brings `/C` back.
#[test]
fn class_spec_rekeys_instance() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_class_arcs.usda"))?;
    // `/C` registers first, so the shared prototype is seeded from its index.
    let shared = stage.prim("/C")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/D")?.prototype()?.as_ref(), Some(&shared));

    stage
        .override_prim("/__class__/C/Geo")?
        .create_attribute("radius", "double")?
        .set(vt::Value::Double(7.0))?;

    let own = stage.prim("/C")?.prototype()?.expect("an instance");
    assert_eq!(geo_radius(&stage, "/C")?, Some(vt::Value::Double(7.0)));
    for instance in ["/D", "/Set/A", "/Set/B"] {
        let prototype = stage.prim(instance)?.prototype()?.expect("an instance");
        assert_ne!(prototype, own, "{instance}");
        assert_eq!(
            geo_radius(&stage, instance)?,
            Some(vt::Value::Double(1.0)),
            "{instance}"
        );
    }
    assert_eq!(stage.prim(own.clone())?.instances()?, paths(&["/C"]));
    assert_eq!(stage.prototypes()?.len(), 2);

    assert!(stage.remove_prim("/__class__/C")?);
    let prototype = stage.prim("/D")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/C")?.prototype()?.as_ref(), Some(&prototype));
    assert_eq!(geo_radius(&stage, "/C")?, Some(vt::Value::Double(1.0)));
    assert_eq!(stage.prototypes()?, vec![prototype]);
    Ok(())
}

/// An `instanceable` prim whose only arc is its ancestor's is not an instance,
/// as in C++ `Pcp_PrimIndexIsInstanceable`: the inherited class's opinions are
/// the prim's own, so its children stay.
#[test]
fn ancestral_arc_not_instance() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_ancestral_arc.usda"))?;

    let prim = stage.prim("/Set/A")?;
    assert!(!prim.is_instance()?);
    assert_eq!(prim.prototype()?, None);
    assert!(stage.prim("/Set/A/Geo")?.is_valid()?);
    assert!(stage.prim("/Set/A/Local")?.is_valid()?);
    assert_eq!(geo_radius(&stage, "/Set/A")?, Some(vt::Value::Double(5.0)));
    assert!(stage.prototypes()?.is_empty());
    Ok(())
}

/// Whether an `instanceable` prim is an instance follows the specs its arcs
/// reach, answered again after each edit. A class with no spec gives the prim
/// nothing to share. Defining the class makes the prim an instance, and
/// removing it again ends that.
#[test]
fn instance_follows_class_spec() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\n\
         def Scope \"Inst\" (instanceable = true\n inherits = </Class>) {}\n",
    )?;
    assert!(!stage.prim("/Inst")?.is_instance()?);

    stage.override_prim("/Class")?;
    assert!(stage.prim("/Inst")?.is_instance()?);

    assert!(stage.remove_prim("/Class")?);
    assert!(!stage.prim("/Inst")?.is_instance()?);
    Ok(())
}

/// `get_prototype` / `get_instances` group instances by shared composition,
/// and the prototype namespace is addressable (spec 11.3.3).
#[test]
fn prototype_queries() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;

    let proto = stage.prim("/A")?.prototype()?;
    assert!(proto.is_some());
    assert_eq!(stage.prim("/B")?.prototype()?, proto); // same composition → shared
    assert_ne!(stage.prim("/C")?.prototype()?, proto); // different prototype
    assert_eq!(stage.prim("/Proto")?.prototype()?, None); // not an instance

    let proto = proto.unwrap();
    // Returned sorted by path, so callers need not sort themselves.
    let instances: Vec<String> = stage
        .prim(proto.clone())?
        .instances()?
        .iter()
        .map(|p| p.to_string())
        .collect();
    assert_eq!(instances, vec!["/A".to_string(), "/B".to_string()]);

    // The prototype namespace is addressable and resolves to the shared
    // (arc-only) subtree.
    assert!(stage.prim(proto.clone())?.is_prototype()?);
    let child = sdf::path(format!("{proto}/Child"))?;
    assert!(stage.prim(child.clone())?.is_in_prototype()?);
    assert_eq!(
        stage
            .attribute(child.append_property("size")?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );
    Ok(())
}

/// Prototype queries respect the population mask: a masked-out instance is
/// not instanced and never appears among a prototype's instances.
#[test]
fn prototype_queries_masked() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/A"])?)
        .open(fixture_path("instancing_shared.usda"))?;

    // /A is in the mask; /B (which shares /A's prototype) is not.
    assert!(stage.prim("/A")?.is_instance()?);
    assert!(!stage.prim("/B")?.is_instance()?);

    let proto = stage.prim("/A")?.prototype()?;
    assert!(proto.is_some());
    assert_eq!(stage.prim("/B")?.prototype()?, None);

    // The masked-out /B is excluded from the prototype's instance list.
    let proto = proto.unwrap();
    assert_eq!(stage.prim(proto.clone())?.instances()?, vec![sdf::path("/A")?]);
    assert_eq!(stage.prototypes()?, vec![proto]);
    Ok(())
}

/// The instance-relative population mask is part of the instancing key (C++
/// `Usd_InstanceKey`), so two otherwise-identical instances share a prototype
/// only when the mask reaches them the same way — and the prototype exposes
/// just the children that mask admits (spec 11.3.3).
///
/// Ported from OpenUSD `testUsdStagePopulationMasks.py::test_Bug152904`.
#[test]
fn mask_keys_prototype() -> Result<()> {
    let fixture = fixture_path("instancing_mask_split.usda");

    // Symmetric: both instances are reached through their `geom` child alone,
    // so one prototype serves both and `shading` is not populated.
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Instance_1/geom", "/Instance_2/geom"])?)
        .open(&fixture)?;
    let one = stage.prim("/Instance_1")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/Instance_2")?.prototype()?, Some(one.clone()));
    assert_eq!(child_names(&stage, one)?, vec!["geom".to_string()]);

    // Asymmetric: `/Instance_2` is included whole, `/Instance_1` only through
    // `geom`, so the two cannot share one composed subtree.
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Instance_1/geom", "/Instance_2"])?)
        .open(&fixture)?;
    let one = stage.prim("/Instance_1")?.prototype()?.expect("an instance");
    let two = stage.prim("/Instance_2")?.prototype()?.expect("an instance");
    assert_ne!(one, two, "instances the mask reaches differently split");
    assert_eq!(child_names(&stage, one)?, vec!["geom".to_string()]);
    assert_eq!(
        child_names(&stage, two)?,
        vec!["geom".to_string(), "shading".to_string()]
    );
    Ok(())
}

/// An instance the mask covers whole keys the same however it was reached, so
/// two fully-included instances still share; one the mask excludes is not
/// populated and registers nothing at all (spec 11.3.3).
#[test]
fn mask_relative_sharing() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Instance_1", "/Instance_2"])?)
        .open(fixture_path("instancing_mask_split.usda"))?;
    let one = stage.prim("/Instance_1")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/Instance_2")?.prototype()?, Some(one.clone()));
    assert_eq!(stage.prototypes()?, vec![one.clone()]);
    assert_eq!(
        stage.prim(one)?.instances()?,
        paths(&["/Instance_1", "/Instance_2"]),
        "both instances registered"
    );

    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Instance_1"])?)
        .open(fixture_path("instancing_mask_split.usda"))?;
    let one = stage.prim("/Instance_1")?.prototype()?.expect("an instance");
    assert!(!stage.prim("/Instance_2")?.is_instance()?, "excluded, so not populated");
    assert_eq!(stage.prim("/Instance_2")?.prototype()?, None);
    assert_eq!(stage.prim(one)?.instances()?, paths(&["/Instance_1"]));
    Ok(())
}

/// The prototype namespace is addressable on a masked stage without first
/// reaching it through an instance: the query completes stage population, and
/// the prototype then resolves the content the mask admits (spec 11.3.3).
#[test]
fn masked_cold_prototype_query() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Instance_1/geom"])?)
        .open(fixture_path("instancing_mask_split.usda"))?;

    // Nothing has touched an instance yet.
    let proto = first_prototype(&stage)?;
    assert_eq!(child_names(&stage, proto.clone())?, vec!["geom".to_string()]);
    assert_eq!(
        stage
            .attribute(proto.append_path("geom")?.append_property("size")?)?
            .get_at::<f64>(usd::TimeCode::new(0.0))?,
        Some(1.0)
    );
    assert_eq!(
        stage
            .attribute(proto.append_path("shading")?.append_property("size")?)?
            .get_at::<f64>(usd::TimeCode::new(0.0))?,
        None,
        "the mask does not name shading, so the prototype does not compose it"
    );
    Ok(())
}

/// A nested prototype resolves cold under a mask naming only the outer
/// instance: discovery walks each prototype namespace it registers, so the
/// inner one is reachable without any proxy query (spec 11.3.3).
#[test]
fn nested_prototype_cold_query() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/A"])?)
        .open(fixture_path("instancing_nested_in_prototype.usda"))?;

    let roots = stage.prototypes()?;
    assert_eq!(roots.len(), 2, "an outer and a nested prototype: {roots:?}");
    let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    let nested = roots
        .into_iter()
        .find(|root| *root != outer)
        .expect("a second prototype");
    assert_eq!(
        stage.prim(nested)?.instances()?,
        vec![outer.append_path("Nested")?],
        "the nested prototype's instance is the prim inside the enclosing one"
    );
    Ok(())
}

/// Population gates registration, not just the mask: an inactive instance — or
/// one under an inactive ancestor — is no instance at all, so it mints no
/// prototype, and reactivating restores both (C++ `_NameChildrenPred`).
#[test]
fn inactive_instance_not_populated() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;
    assert!(stage.prim("/A")?.is_instance()?);

    stage.prim("/A")?.set_active(false)?;
    assert!(!stage.prim("/A")?.is_instance()?, "an inactive prim is not populated");
    assert_eq!(stage.prim("/A")?.prototype()?, None);
    let a = sdf::path("/A")?;
    for root in stage.prototypes()? {
        assert!(
            !stage.prim(root.clone())?.instances()?.contains(&a),
            "{root} still lists the deactivated instance"
        );
    }

    stage.prim("/A")?.set_active(true)?;
    assert!(stage.prim("/A")?.is_instance()?, "reactivating restores the instance");
    assert!(stage.prim("/A")?.prototype()?.is_some());
    Ok(())
}

/// Deactivating the last instance of a prototype retires it: the `active` edit
/// is significant, so the registry drops the root its instance chain named.
#[test]
fn deactivating_retires_prototype() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;
    let solo = stage.prim("/C")?.prototype()?.expect("/C is an instance");
    assert!(stage.prototypes()?.contains(&solo));

    stage.prim("/C")?.set_active(false)?;
    assert!(
        !stage.prototypes()?.contains(&solo),
        "the prototype went with its only instance"
    );
    Ok(())
}

/// Discovery runs whenever the population epoch has moved, not only when the
/// queried root is unknown: an edit that adds an instance to a prototype that
/// already exists leaves the root looking registered while its instance list
/// is short one entry.
#[test]
fn rediscovery_on_known_root() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Proto/Child")?;
    let instance = |path: &str| -> Result<()> {
        stage.define_prim(path)?.set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Proto")?,
                ..Default::default()
            }])),
        )?;
        stage
            .prim(path)?
            .set_metadata(sdf::FieldKey::Instanceable.as_str(), vt::Value::Bool(true))?;
        Ok(())
    };

    instance("/A")?;
    let proto = first_prototype(&stage)?;
    assert_eq!(stage.prim(proto.clone())?.instances()?, paths(&["/A"]));

    // A second instance of the same composition joins the prototype that
    // already exists, so the root stays registered while its membership grows.
    instance("/B")?;
    assert_eq!(
        stage.prim(proto)?.instances()?,
        paths(&["/A", "/B"]),
        "the new instance is found without touching it"
    );
    Ok(())
}

/// `is_in_prototype` is namespace membership *and* existence: the registered
/// root answers `true` as C++ does, an existing descendant does too, a missing
/// one does not, and an ordinary instance proxy — which lives in its
/// instance's namespace — is outside it (spec 11.3.3).
#[test]
fn in_prototype_is_inclusive() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;
    let proto = stage.prim("/A")?.prototype()?.expect("/A is an instance");

    assert!(stage.prim(proto.clone())?.is_in_prototype()?, "the root itself");
    assert!(stage.prim(proto.append_path("Child")?)?.is_in_prototype()?);
    assert!(
        !stage.prim(proto.append_path("Missing")?)?.is_in_prototype()?,
        "a path that composes to no prim"
    );
    assert!(!stage.prim("/A/Child")?.is_in_prototype()?, "an instance proxy");
    Ok(())
}

/// A load target in the reserved prototype namespace is a silent no-op — the
/// test is syntactic, so it holds before any prototype is registered there.
#[test]
fn synthetic_load_target_ignored() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;
    let before = stage.load_rules();

    stage.unload("/__Prototype_99")?;
    stage.load("/__Prototype_99/Child", usd::LoadPolicy::WithDescendants)?;
    assert_eq!(stage.load_rules(), before, "no rule was recorded either way");
    Ok(())
}

/// A prototype path resolves its schema type without a prior instance query,
/// and the identity is remembered rather than re-derived: population completes
/// before the query is answered, so nothing composes into that namespace
/// afterwards.
#[test]
fn prototype_type_resolves_cold() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;
    let proto = first_prototype(&stage)?;

    let child = stage.prim(proto.append_path("Child")?)?;
    let scope = Some(tf::Token::from("Scope"));
    assert_eq!(child.type_name()?, scope);
    assert_eq!(child.type_name()?, scope, "the memoized identity agrees");
    Ok(())
}

/// A repaired target can reveal an instance the failed one hid, so dropping
/// the failed indices advances the population epoch: `Stage::prototypes` then
/// rediscovers without the repaired prim being touched first.
#[test]
fn epoch_covers_failure_recovery() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let target = dir.path().join("target.usda");
    fs::write(
        &root,
        "#usda 1.0
def \"P\" (
    references = @target.usda@
) {}
",
    )?;
    fs::write(
        &target,
        "#usda 1.0
def Broken {{{ not valid
",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(
        stage.prototypes()?.is_empty(),
        "the unreadable target hides the instance"
    );

    // The repaired target makes `/P` instanceable. A retry clears the recorded
    // failure; nothing queries `/P`.
    fs::write(
        &target,
        "#usda 1.0
(
    defaultPrim = \"P\"
)
def \"P\" (
    instanceable = true
)
{
    def \"Child\" {
        custom double x = 7
    }
}
",
    )?;
    stage.retry_loads()?;

    let roots = stage.prototypes()?;
    assert_eq!(roots.len(), 1, "the newly revealed prototype is found: {roots:?}");
    assert_eq!(stage.prim(roots[0].clone())?.instances()?, paths(&["/P"]));
    Ok(())
}

/// Discovery stops at an inactive prim rather than descending: its subtree is
/// not populated, so nothing under it composes — and a payload down there is
/// never demanded.
#[test]
fn discovery_skips_inactive_subtree() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
def \"Live\" (
    instanceable = true
    references = </Proto>
) {}
def \"Proto\" {
    def \"Child\" {}
}
def \"Off\" (
    active = false
)
{
    def \"Deep\" (
        payload = @missing.usda@
    ) {}
}
",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.prototypes()?.len(), 1, "only the live instance registers");
    assert!(
        stage.composition_errors().is_empty(),
        "the payload under an inactive prim was never demanded: {:?}",
        stage.composition_errors()
    );
    Ok(())
}

const INACTIVE_PARENT: &str = "#usda 1.0
def Xform \"P\" (
    active = false
)
{
    custom double x = 1
    def Sphere \"C\"
    {
        custom double y = 2
        def Scope \"D\" {}
    }
}
";

/// An inactive prim stays on the stage and answers its own reads, while its
/// descendants are off it: no child list or traversal names them and no handle
/// to one is valid (C++ `UsdStage::_ComposeChildren`). Their prim indices
/// still compose, the composition tier being outside the stage's population.
#[test]
fn inactive_prim_no_descendants() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, INACTIVE_PARENT)?;

    let p = stage.prim("/P")?;
    assert!(p.is_valid()?);
    assert!(!p.is_active()?);
    assert_eq!(stage.attribute("/P.x")?.get::<f64>()?, Some(1.0));
    assert!(p.child_names()?.is_empty());
    assert!(p.children()?.is_empty());

    for below in ["/P/C", "/P/C/D"] {
        let prim = stage.prim(below)?;
        assert!(!prim.is_valid()?, "{below}");
        assert!(prim.child_names()?.is_empty(), "{below}");
        assert!(prim.prim_stack()?.is_empty(), "{below}");
        assert_eq!(stage.prim_status(below)?, PrimStatus::empty(), "{below}");
    }
    assert_eq!(stage.attribute("/P/C.y")?.get::<f64>()?, None);

    let mut visited = Vec::new();
    stage.traverse(PrimPredicate::ALL, |path| visited.push(path.clone()))?;
    assert_eq!(visited, paths(&["/P"]));

    let (children, _) = stage.prim_index("/P")?.child_names()?;
    assert_eq!(children, vec![tf::Token::new("C")]);
    assert_eq!(stage.prim_index("/P/C")?.prim_stack()?.len(), 1);
    Ok(())
}

/// A direct read below an inactive prim composes nothing there and never
/// demands the payload authored below it. The same payload under an active
/// parent reports its missing target.
#[test]
fn inactive_subtree_never_loads() -> Result<()> {
    let scene = |active: bool| {
        format!(
            "#usda 1.0
def \"Parent\" (
    active = {active}
)
{{
    def \"Deep\" (
        payload = @missing.usda@
    ) {{
        def \"Leaf\" {{}}
    }}
}}
"
        )
    };

    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, &scene(false))?;
    assert!(!stage.prim("/Parent/Deep/Leaf")?.is_valid()?);
    assert!(child_names(&stage, "/Parent/Deep")?.is_empty());
    assert!(
        stage.composition_errors().is_empty(),
        "the payload under an inactive prim was never demanded: {:?}",
        stage.composition_errors()
    );

    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, &scene(true))?;
    assert!(stage.prim("/Parent/Deep/Leaf")?.is_valid()?);
    assert!(
        !stage.composition_errors().is_empty(),
        "the same payload under an active prim is demanded"
    );
    Ok(())
}

/// Forwarding keeps a target on a relationship below an inactive prim as it
/// is authored, without composing the prim that owns it (C++
/// `UsdRelationship::GetForwardedTargets`, which follows a relationship only
/// through a valid prim).
#[test]
fn forwarding_stops_at_inactive() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0
def \"A\" {
    rel r = </Off/Deep.r>
}
def \"X\" {}
def \"Off\" (
    active = false
)
{
    def \"Deep\" (
        payload = @missing.usda@
    ) {
        rel r = </X>
    }
}
",
    )?;

    assert_eq!(fwd_targets(&stage, &sdf::path("/A.r")?)?, paths(&["/Off/Deep.r"]));
    assert!(rel_targets(&stage, &sdf::path("/Off/Deep.r")?)?.is_empty());
    assert!(
        stage.composition_errors().is_empty(),
        "the payload under an inactive prim was never demanded: {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// Deactivating a prim takes its descendants off the stage and reactivating
/// it brings them back, with the answers cached in between retired.
#[test]
fn activation_toggles_descendants() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"P\" {\n    def \"C\" {\n        def \"D\" {}\n    }\n}\n",
    )?;

    let on_stage = |stage: &Stage| -> Result<(Vec<String>, bool, bool)> {
        Ok((
            child_names(stage, "/P")?,
            stage.prim("/P/C")?.is_valid()?,
            stage.prim("/P/C/D")?.is_valid()?,
        ))
    };
    assert_eq!(on_stage(&stage)?, (vec!["C".to_string()], true, true));

    stage.prim("/P")?.set_active(false)?;
    assert_eq!(on_stage(&stage)?, (Vec::new(), false, false));
    assert!(stage.prim("/P")?.is_valid()?);

    stage.prim("/P")?.set_active(true)?;
    assert_eq!(on_stage(&stage)?, (vec!["C".to_string()], true, true));
    Ok(())
}

/// Defining a prim below an inactive one authors its spec, but the stage does
/// not hold the prim: the returned handle is invalid and takes no write until
/// the parent is reactivated (C++ `UsdStage::DefinePrim`).
#[test]
fn define_below_inactive() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, INACTIVE_PARENT)?;

    let new = stage.define_prim("/P/New")?;
    assert!(!new.is_valid()?);
    assert_eq!(
        stage.prim_index("/P/New")?.prim_stack()?.len(),
        1,
        "the spec is authored"
    );
    assert!(matches!(
        new.set_kind("component"),
        Err(StageAuthoringError::PrimNotValid { .. })
    ));

    stage.prim("/P")?.set_active(true)?;
    assert!(new.is_valid()?);
    assert_eq!(child_names(&stage, "/P")?, ["C", "New"]);
    new.set_kind("component")?;
    Ok(())
}

/// Defining a prim defines the ancestors it is under (C++
/// `UsdStage::DefinePrim`): a missing or `over` ancestor becomes a `def` with
/// its type kept, and a `class` ancestor, defining already, stays one.
#[test]
fn define_defines_ancestors() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\n\
         over Scope \"Over\" {}\n\
         class \"Class\" {}\n",
    )?;
    stage.define_prim("/Over/New/Leaf")?;
    stage.define_prim("/Class/Leaf")?;
    for path in ["/Over", "/Over/New", "/Over/New/Leaf", "/Class/Leaf"] {
        let prim = stage.prim(path)?;
        assert_eq!(prim.specifier()?, Some(sdf::Specifier::Def), "{path}");
        assert!(prim.is_defined()?, "{path}");
    }
    assert_eq!(stage.prim("/Over")?.type_name()?.expect("a type").as_str(), "Scope");
    assert_eq!(stage.prim("/Class")?.specifier()?, Some(sdf::Specifier::Class));
    Ok(())
}

/// A prim the stage holds as defined takes no spec from a define: one a
/// weaker layer defines gets nothing on the edit target, and a `class` stays
/// one, unless the define names another type (C++ `UsdStage::DefinePrim`).
#[test]
fn define_leaves_defined() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0\ndef Scope \"A\" {}\nclass \"Rig\" {}\n",
    )?;
    let stage = open_text(&dir, "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)\n")?;

    stage.define_prim("/A/B")?;
    // The chain to `/A/B` holds `/A` as an `over`, as the layer tier creates
    // it; the weaker layer's def is left to define it.
    let specifier = stage.root_layer().prim("/A")?.expect("the chain to /A/B").specifier()?;
    assert_ne!(specifier, sdf::Specifier::Def);
    assert!(stage.prim("/A/B")?.is_defined()?);

    stage.define_prim("/Rig")?;
    assert!(stage.root_layer().prim("/Rig")?.is_none(), "a class is defined");
    assert_eq!(stage.prim("/Rig")?.specifier()?, Some(sdf::Specifier::Class));

    stage.define_typed_prim("/Rig", "Xform")?;
    assert_eq!(stage.prim("/Rig")?.specifier()?, Some(sdf::Specifier::Def));
    assert_eq!(stage.prim("/Rig")?.type_name()?.expect("a type").as_str(), "Xform");
    Ok(())
}

/// A property write needs a prim the stage holds: below an inactive prim every
/// creation and every write to an existing property is refused and authors
/// nothing (C++ authoring through an invalid `UsdPrim`). After reactivation
/// the write stamps the declaration the weaker layer gives the property.
#[test]
fn property_write_below_inactive() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0
def \"P\" {
    def \"C\" {
        double radius = 1
        rel proxy
    }
}
",
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0
(
    subLayers = [@weak.usda@]
)
over \"P\" (
    active = false
) {}
",
    )?;

    let not_valid = |result: Result<(), StageAuthoringError>| {
        assert!(
            matches!(result, Err(StageAuthoringError::PrimNotValid { .. })),
            "{result:?}"
        );
    };
    not_valid(stage.create_attribute("/P/C.radius", "float").map(drop));
    not_valid(stage.create_attribute("/P/C.fresh", "float").map(drop));
    not_valid(stage.create_relationship("/P/C.radius").map(drop));
    not_valid(stage.create_relationship("/P/C.proxy").map(drop));
    not_valid(stage.attribute("/P/C.radius")?.set(2.0).map(drop));
    not_valid(stage.attribute("/P/C.radius")?.clear().map(drop));
    not_valid(stage.relationship("/P/C.proxy")?.set_targets(["/P"]).map(drop));
    not_valid(stage.relationship("/P/C.proxy")?.clear_targets().map(drop));
    assert!(
        stage.root_layer().prim("/P/C")?.is_none(),
        "a refused write authors nothing"
    );

    stage.prim("/P")?.set_active(true)?;
    let radius = stage.create_attribute("/P/C.radius", "float")?;
    radius.set(2.0)?;
    assert_eq!(radius.get::<f64>()?, Some(2.0), "stamped as the weaker layer's double");
    assert!(matches!(
        stage.create_relationship("/P/C.radius"),
        Err(StageAuthoringError::SpecKindMismatch { .. })
    ));
    stage.relationship("/P/C.proxy")?.set_targets(["/P"])?;
    assert_eq!(rel_targets(&stage, &sdf::path("/P/C.proxy")?)?, paths(&["/P"]));
    Ok(())
}

/// A property write is refused on a prim the population mask excludes, as it
/// is below an inactive prim.
#[test]
fn property_write_masked_out() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Vis\" {}\ndef \"Hidden\" {\n    double x = 1\n}\n",
    )?;
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Vis"])?)
        .open(root.to_str().unwrap())?;

    assert!(matches!(
        stage.create_attribute("/Hidden.x", "double"),
        Err(StageAuthoringError::PrimNotValid { .. })
    ));
    assert!(matches!(
        stage.attribute("/Hidden.x")?.set(2.0),
        Err(StageAuthoringError::PrimNotValid { .. })
    ));
    stage.create_attribute("/Vis.x", "double")?.set(2.0)?;
    Ok(())
}

/// A prim that exists only inside a variant the stage has not selected takes
/// property writes through an edit target on that variant, at any depth: the
/// population does not exclude it though nothing composes there.
#[test]
fn property_write_unselected_variant() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/World")?;
    let root = stage.edit_target().layer_identifier().to_string();
    stage.set_edit_target(EditTarget::for_local_direct_variant(root, "/World{set=sel}")?)?;

    let only = stage.define_prim("/World/Only")?;
    assert!(!only.is_valid()?, "the variant is not selected");
    stage.create_attribute("/World/Only.x", "double")?;
    stage.create_relationship("/World/Only.r")?.set_targets(["/World"])?;

    stage.define_prim("/World/Only/Child")?;
    stage.create_attribute("/World/Only/Child.x", "double")?;
    stage
        .create_relationship("/World/Only/Child.r")?
        .set_targets(["/World"])?;

    let layer = stage.root_layer();
    assert!(layer.attribute("/World{set=sel}Only.x")?.is_some());
    assert!(layer.relationship("/World{set=sel}Only.r")?.is_some());
    assert!(layer.attribute("/World{set=sel}Only/Child.x")?.is_some());
    assert!(layer.relationship("/World{set=sel}Only/Child.r")?.is_some());
    Ok(())
}

/// A prim write under a variant edit target authors inside the variant.
#[test]
fn edit_under_variant_target() -> Result<()> {
    let stage = in_memory_stage()?;
    let mat = stage.define_prim("/Mat")?;
    let root = stage.edit_target().layer_identifier().to_string();
    stage.set_edit_target(EditTarget::for_local_direct_variant(root, "/Mat{v=a}")?)?;
    mat.set_kind("component")?;

    let layer = stage.root_layer();
    let variant = layer.prim("/Mat{v=a}")?.expect("the variant spec");
    assert_eq!(variant.kind()?.as_deref(), Some("component"));
    assert_eq!(layer.prim("/Mat")?.expect("the prim spec").kind()?, None);
    Ok(())
}

/// Over a weaker layer's selection, a cleared selection lets it compose and
/// a blocked one hides it.
#[test]
fn variant_selection_states() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0\ndef \"Mat\" (\n    variants = {\n        string v = \"a\"\n    }\n    prepend variantSets = \"v\"\n) {\n    \
         variantSet \"v\" = {\n        \"a\" {}\n        \"b\" {}\n    }\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let selection = || selections(&stage, "/Mat");
    let author = |f: fn(&mut sdf::PrimSpecMut<'_>) -> Result<(), sdf::AuthoringError>| -> Result<()> {
        stage.root_layer().edit(|e| {
            f(&mut sdf::PrimSpec::over(e.data_mut(), "/Mat")?)?;
            Ok(())
        })?;
        Ok(())
    };

    author(|spec| spec.set_variant_selection("v", "b"))?;
    assert_eq!(selection()?, [("v".to_string(), "b".to_string())]);
    author(|spec| spec.clear_variant_selection("v"))?;
    assert_eq!(selection()?, [("v".to_string(), "a".to_string())]);
    author(|spec| spec.block_variant_selection("v"))?;
    assert!(selection()?.is_empty());
    Ok(())
}

/// A prim relocated onto a site replaces what an ancestor's reference brings
/// there, the arcs authored at that site included (C++ 26.08: `/A/New` holds
/// `C` and `O`, and instances that differ only in the replaced arcs share a
/// prototype).
#[test]
fn relocation_replaces_arcs() -> Result<()> {
    let asset = r#"#usda 1.0
def "Base" {
    def "Old" {
        def "O" {}
    }
}
def "Common" {
    def "C" {}
}
def "One" {
    def "New" (
        ARC = </First>
    ) {}
}
def "First" {
    def "F" {}
}
def "Two" {
    def "New" (
        ARC = </Second>
    ) {}
}
def "Second" {
    def "S" {}
}
"#;
    let root = r#"#usda 1.0
(
    relocates = {
        </A/Old>: </A/New>,
        </B/Old>: </B/New>
    }
)
def "A" (
    references = [@./asset.usda@</Base>, @./asset.usda@</One>]
)
{
    over "New" (
        instanceable = true
        references = @./asset.usda@</Common>
    ) {}
}
def "B" (
    references = [@./asset.usda@</Base>, @./asset.usda@</Two>]
)
{
    over "New" (
        instanceable = true
        references = @./asset.usda@</Common>
    ) {}
}
"#;
    for arc in ["references", "payload", "inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("asset.usda"), asset.replace("ARC", arc))?;
        let stage = open_text(&dir, root)?;
        for path in ["/A/New", "/B/New"] {
            assert_eq!(sorted_child_names(&stage, path)?, ["C", "O"], "{arc} {path}");
        }
        let prototype = stage.prim("/A/New")?.prototype()?;
        assert!(prototype.is_some(), "{arc}");
        assert_eq!(prototype, stage.prim("/B/New")?.prototype()?, "{arc}");
    }
    Ok(())
}

/// A referenced prim holds what its own relocation left there: the arcs and
/// variants authored directly on the relocation target, and those of its
/// children (C++ 26.08).
#[test]
fn relocation_target_referenced() -> Result<()> {
    let one = relocates("</A/Old>: </A/New>");
    let two = relocates("</A/Old>: </A/New>, </B/Old>: </B/New>");
    let base = r#"
def "Base" {
    def "Old" {
        def "O" {}
    }
}
def "A" (references = </Base>) {
    over "New" (references = </Common>) {}
}
"#;
    let common = r#"
def "Common" {
    int p = 1
    def "C" {}
}
"#;
    // The referencing prim's selection reaches a variant set of the direct arc.
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        &format!(
            "{one}{base}{}",
            r#"
def "Common" (prepend variantSets = "v") {
    int p = 1
    variantSet "v" = {
        "x" {
            def "C" {}
        }
    }
}
def "View" (
    references = </A/New>
    variants = { string v = "x" }
) {}
"#
        ),
    )?;
    assert_eq!(sorted_child_names(&stage, "/View")?, ["C", "O"]);
    assert_eq!(sorted_child_names(&stage, "/A/New")?, ["O"]);
    assert_eq!(prop_names(&stage, "/View")?, ["p"]);

    // An arc a child of the direct arc's target authors.
    for arc in ["references", "payload", "inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(
            &dir,
            &format!(
                "{one}{}{}",
                base.replace("\"O\"", "\"C\""),
                r#"
def "Common" {
    over "C" (ARC = </Extra>) {}
}
def "Extra" {
    def "Leaf" {}
}
def "View" (references = </A/New>) {}
"#
                .replace("ARC", arc)
            ),
        )?;
        assert_eq!(sorted_child_names(&stage, "/View/C")?, ["Leaf"], "{arc}");
        assert_eq!(sorted_child_names(&stage, "/A/New/C")?, ["Leaf"], "{arc}");
    }

    // A second relocation behind the direct arc, with a variant above its
    // source.
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        &format!(
            "{two}{}{}",
            base.replace("</Common>", "</B/New>"),
            r#"
def "B" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "Old" {
                def "C" {}
            }
        }
    }
}
def "View" (references = </A/New>) {}
"#
        ),
    )?;
    assert_eq!(sorted_child_names(&stage, "/View")?, ["C", "O"]);
    assert_eq!(sorted_child_names(&stage, "/B/New")?, ["C"]);

    // Further arcs above the referencing prim.
    for (view, up) in [
        (r#"def "View" (references = </A/New>) {}"#, "/View"),
        (r#"def "View" (inherits = </A/New>) {}"#, "/View"),
        (r#"def "View" (references = </A>) {}"#, "/View/New"),
    ] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(
            &dir,
            &format!("{one}{base}{common}{view}\ndef \"Up\" (references = <{up}>) {{}}\n"),
        )?;
        for path in [up, "/Up"] {
            assert_eq!(sorted_child_names(&stage, path)?, ["C", "O"], "{view} {path}");
            assert_eq!(prop_names(&stage, path)?, ["p"], "{view} {path}");
        }
    }
    Ok(())
}

/// Relocations of unrelated arcs keep a class both bring under the stronger
/// one, beneath a relocation that replaces one of them as well. `/View`, which
/// references `/Main/C`, builds the prim anew and can read the other arc's
/// value. The values are those C++ 26.08 reads.
#[test]
fn relocated_class_owner() -> Result<()> {
    let both = "</Base/Src>: </Base/C>, </Cls/Old>: </Cls/C>";
    let nested = format!("</A/Init>: </A/C>, {both}");
    let scenes = [
        (
            "inherits",
            2,
            both,
            r#"
def "Main" (
    references = </Base>
    inherits = </Cls>
) {}
def "One" {
    def "Src" (inherits = </Shared>) {
        int val = 2
    }
}
def "Two" {
    def "Old" (inherits = </Shared>) {}
}
def "Shared" {
    int val = 1
}
"#,
        ),
        (
            "variant selection",
            2,
            both,
            r#"
def "Main" (
    references = </Base>
    inherits = </Cls>
) {}
def "One" {
    def "Src" (
        inherits = </Shared>
        variants = { string v = "b" }
    ) {}
}
def "Two" {
    def "Old" (inherits = </Shared>) {}
}
def "Shared" (
    prepend variantSets = "v"
    variants = { string v = "a" }
) {
    variantSet "v" = {
        "a" (references = </ValueA>) {}
        "b" (references = </ValueB>) {}
    }
}
def "ValueA" {
    int val = 1
}
def "ValueB" {
    int val = 2
}
"#,
        ),
        (
            "specializes",
            1,
            both,
            r#"
def "Main" (references = [</Cls>, </Base>]) {}
def "One" {
    def "Src" (specializes = </Shared>) {}
}
def "Two" {
    def "Old" (specializes = [</Shared>, </Other>]) {}
}
def "Shared" {
    int val = 1
}
def "Other" {
    int val = 2
}
"#,
        ),
        (
            "kept beneath a variant",
            2,
            nested.as_str(),
            r#"
def "Main" (references = [</A>, </Base>]) {}
def "A" (
    references = </Extra>
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" (references = </Cls>) {}
    }
}
def "Extra" {
    def "Init" {}
}
def "One" {
    def "Src" (inherits = </Shared>) {
        int val = 2
    }
}
def "Two" {
    def "Old" (inherits = </Shared>) {}
}
def "Shared" {
    int val = 1
}
"#,
        ),
        (
            "kept beneath a reference",
            1,
            nested.as_str(),
            r#"
def "Main" (references = [</A>, </Base>]) {}
def "A" (references = </Cls>) {}
def "One" {
    def "Src" (inherits = </Shared>) {
        int val = 2
    }
}
def "Two" {
    def "Init" (inherits = </Shared>) {}
    def "Old" (references = </Shared>) {}
}
def "Shared" {
    int val = 1
}
"#,
        ),
        (
            "replaced",
            1,
            nested.as_str(),
            r#"
def "Main" (references = [</A>, </Base>]) {}
def "A" (references = </Cls>) {}
def "One" {
    def "Src" (inherits = </Two/C>) {}
}
def "Two" {
    def "Init" {}
    def "Old" {}
    def "C" {
        int val = 1
    }
}
"#,
        ),
    ];
    let bases = r#"def "Base" (references = </One>) {}
def "Cls" (references = </Two>) {}
def "View" (references = </Main/C>) {}
"#;
    for (name, view, pairs, body) in scenes {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &format!("{}{bases}{body}", relocates(pairs)))?;
        assert_eq!(stage.attribute("/Main/C.val")?.get::<i32>()?, Some(1), "{name}");
        assert_eq!(stage.attribute("/View.val")?.get::<i32>()?, Some(view), "{name}");
    }
    Ok(())
}

/// A variant beneath a relocation's target keeps its opinions, and those the
/// target has across an inherit are ignored, a variant's included (C++ 26.08).
#[test]
fn relocation_target_variants() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    relocates = { </A/Old>: </A/C/New> }
)
over "A" (inherits = </Base>) {
    def "C" (
        prepend variantSets = "v"
        variants = { string v = "x" }
    ) {
        variantSet "v" = {
            "x" {
                int val = 2
                def "New" (specializes = </Base>) {}
            }
        }
    }
}
def "Base" (
    variants = { string v = "x" }
) {
    def "C" {
        def "New" (prepend variantSets = "v") {
            variantSet "v" = {
                "x" {
                    int val = 11
                }
            }
        }
    }
}
"#,
    )?;
    assert_eq!(stage.attribute("/A/C.val")?.get::<i32>()?, Some(2));
    assert_eq!(stage.attribute("/A/C/New.val")?.get::<i32>()?, None);
    assert_eq!(child_names(&stage, "/A/C/New")?, ["C"]);
    Ok(())
}

/// A relocation beneath another's target reads the references of both levels,
/// from outside the layer stack too, and an edit through either reaches the
/// reading prim (C++ 26.08).
#[test]
fn nested_relocation_references() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("lib.usda"),
        r#"#usda 1.0
def "Base" {
    def "Old" {
        def "Orig" {
            int fromBase = 1
            def "B" {}
        }
    }
}
def "Extra" {
    def "Orig" {
        int fromExtra = 2
        def "E" {}
    }
}
"#,
    )?;
    let head = relocates("</A/Old>: </A/New>, </A/New/Orig>: </A/New/Child>");
    fs::write(
        dir.path().join("model.usda"),
        format!(
            r#"{head}def "A" (references = @./lib.usda@</Base>) {{
    over "New" (references = @./lib.usda@</Extra>) {{
        over "Child" {{}}
    }}
}}
"#
        ),
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"View\" (references = @./model.usda@</A/New/Child>) {}\n",
    )?;
    assert_eq!(sorted_child_names(&stage, "/View")?, ["B", "E"]);
    assert_eq!(stage.attribute("/View.fromBase")?.get::<i32>()?, Some(1));
    assert_eq!(stage.attribute("/View.fromExtra")?.get::<i32>()?, Some(2));

    let lib = identifier_by_leaf(&stage, "lib.usda");
    stage.set_edit_target(EditTarget::for_layer(lib))?;
    stage.define_prim("/Extra/Orig/E2")?;
    assert_eq!(sorted_child_names(&stage, "/View")?, ["B", "E", "E2"]);
    stage.define_prim("/Base/Old/Orig/B2")?;
    assert_eq!(sorted_child_names(&stage, "/View")?, ["B", "B2", "E", "E2"]);
    Ok(())
}

/// A target or an expression authored inside a variant above a relocation's
/// source keeps the source's path (C++ 26.08).
#[test]
fn relocated_variant_targets() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    relocates = { </A/Old>: </A/New> }
)
def "A" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            def "Old" {
                rel r = </A/Old/Mat>
                pathExpression e = "/A/Old/Mat"
                int in.connect = </A/Old/Mat.out>
                def "Mat" {
                    int out = 1
                }
            }
        }
    }
}
def "View" (references = </A>) {}
"#,
    )?;
    for (prim, source) in [("/A/New", "/A/Old/Mat"), ("/View/New", "/View/Old/Mat")] {
        let prim = sdf::path(prim)?;
        assert_eq!(child_names(&stage, &prim)?, ["Mat"]);
        let targets = stage.relationship(prim.append_property("r")?)?.targets()?;
        assert_eq!(targets, [sdf::path(source)?]);
        let connections = stage.attribute(prim.append_property("in")?)?.connections()?;
        assert_eq!(connections, [sdf::path(source)?.append_property("out")?]);
        let e = stage.attribute(prim.append_property("e")?)?;
        assert_eq!(e.get::<sdf::PathExpression>()?.expect("a value").to_string(), source);
    }
    Ok(())
}

/// An edit inside a variant above a relocation's source reaches the prims
/// beneath its target, through a reference or specialize inside the variant
/// too (C++ 26.08 leaves their children stale).
#[test]
fn relocated_variant_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0
def "A" {
    variantSet "v" = {
        "x" {
            def "Old" {
                def "C" {}
                def "Mount" (references = </Lib>) {}
                def "Kind" (specializes = </Base>) {}
            }
        }
    }
}
def "Lib" {
    variantSet "w" = {
        "y" {
            def "C" {}
        }
    }
}
def "Base" {
    def "C" {}
}
"#,
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
    relocates = { </A/Old>: </A/New> }
)
def "A" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            over "Old" {}
        }
    }
    over "New" {}
}
def "Lib" (
    prepend variantSets = "w"
    variants = { string w = "y" }
) {
    variantSet "w" = {
        "y" {}
    }
}
def "Base" {}
"#,
    )?;
    fs::write(
        dir.path().join("view.usda"),
        "#usda 1.0\ndef \"View\" (references = @./root.usda@</A/New>) {}\n",
    )?;
    for (file, parent) in [("root.usda", "/A/New"), ("view.usda", "/View")] {
        let stage = Stage::open(dir.path().join(file).to_str().expect("utf-8 temp path"))?;
        let author = |path: &str| {
            stage.edit_layer(&identifier_by_leaf(&stage, "root.usda"), |edit| {
                sdf::PrimSpec::new(edit.data_mut(), path, sdf::Specifier::Over, "")?;
                Ok(())
            })
        };
        for (child, site) in [("C", "/A{v=x}Old/C"), ("Mount/C", "/Lib{w=y}C"), ("Kind/C", "/Base/C")] {
            let prim = format!("{parent}/{child}");
            assert_eq!(stage.prim(prim.as_str())?.prim_stack()?.len(), 1, "{prim}");
            assert_eq!(child_names(&stage, prim.as_str())?, [""; 0], "{prim}");
            author(site)?;
            assert_eq!(stage.prim(prim.as_str())?.prim_stack()?.len(), 2, "{prim}");
            author(&format!("{site}/G"))?;
            assert_eq!(child_names(&stage, prim.as_str())?, ["G"], "{prim}");
        }
    }
    Ok(())
}

/// An edit beneath a reference the relocated prim takes, at an ancestor, at
/// its source or inside a variant, reaches the prims at its target, and a
/// stage that references the target.
#[test]
fn relocated_reference_edit() -> Result<()> {
    const WEAK: &str = "over \"Base\" {\n    over \"Old\" {\n        def \"C\" {}\n    }\n}\n\
        over \"Lib\" {\n    def \"D\" {}\n}\n";
    const LIB: &str = "(\n    subLayers = [@./weak.usda@]\n)\n\
        def \"Base\" {\n    def \"Old\" (references = </Lib>) {}\n}\ndef \"Lib\" {}\n";
    const MODEL: &str = r#"(
    subLayers = [@./weak.usda@]
    relocates = { </A/Old>: </A/New>, </V/Old>: </V/New> }
)
def "A" (references = @./lib.usda@</Base>) {
    over "New" {}
}
def "V" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    over "New" {}
    variantSet "v" = {
        "x" {
            def "Old" (references = </Lib>) {}
        }
    }
}
def "Lib" {}
"#;
    const VIEW: &str = "def \"A\" (references = @./model.usda@</A/New>) {}\n\
        def \"V\" (references = @./model.usda@</V/New>) {}\n";
    let dir = tempfile::tempdir()?;
    for (file, text) in [
        ("weak.usda", WEAK),
        ("lib.usda", LIB),
        ("model.usda", MODEL),
        ("view.usda", VIEW),
    ] {
        fs::write(dir.path().join(file), format!("#usda 1.0\n{text}"))?;
    }
    for (file, under) in [("model.usda", "/New"), ("view.usda", "")] {
        let stage = Stage::open(dir.path().join(file).to_str().expect("utf-8 temp path"))?;
        for (prim, layer, site) in [
            (format!("/A{under}/C"), "lib.usda", "/Base/Old/C"),
            (format!("/A{under}/D"), "lib.usda", "/Lib/D"),
            (format!("/V{under}/D"), "model.usda", "/Lib/D"),
        ] {
            assert_eq!(stage.prim(prim.as_str())?.prim_stack()?.len(), 1, "{prim} in {file}");
            stage.edit_layer(&identifier_by_leaf(&stage, layer), |edit| {
                sdf::PrimSpec::new(edit.data_mut(), site, sdf::Specifier::Over, "")?;
                Ok(())
            })?;
            assert_eq!(stage.prim(prim.as_str())?.prim_stack()?.len(), 2, "{prim} in {file}");
        }
    }
    Ok(())
}

/// A prototype whose instance takes its arcs through a variant or a relocation
/// reads the selection its child authors, and hears an edit there.
#[test]
fn prototype_child_selection() -> Result<()> {
    const BASE: &str = r#"def "Base" {
    def "Old" {
        def "X" (
            prepend variantSets = "v"
            variants = { string v = "x" }
        ) {
            variantSet "v" = {
                "x" {
                    def "In" {}
                }
            }
        }
    }
}
"#;
    const RELOCATED: &str = r#"#usda 1.0
(
    relocates = { </A/Old>: </A/New> }
)
def "A" (references = </Base>) {
    over "New" (instanceable = true) {}
}
"#;
    const VARIANT: &str = r#"#usda 1.0
def "A" {
    def "New" (
        instanceable = true
        prepend variantSets = "s"
        variants = { string s = "on" }
    ) {
        variantSet "s" = {
            "on" (references = </Base/Old>) {}
        }
    }
}
"#;
    for (kind, text) in [("relocated", RELOCATED), ("variant", VARIANT)] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &format!("{text}{BASE}"))?;
        let prototype = stage.prim("/A/New")?.prototype()?.expect("an instance has a prototype");
        let child = format!("{prototype}/X");
        assert_eq!(child_names(&stage, child.as_str())?, ["In"], "{kind}");
        stage.root_layer().edit(|edit| {
            sdf::PrimSpec::new(edit.data_mut(), "/Base/Old/X/More", sdf::Specifier::Def, "")?;
            Ok::<_, sdf::AuthoringError>(())
        })?;
        assert_eq!(sorted_child_names(&stage, child.as_str())?, ["In", "More"], "{kind}");
    }
    Ok(())
}

/// Each layer with an opinion at a relocation's source is reported, below an
/// ancestor's relocation as well (C++ 26.08).
#[test]
fn relocation_source_opinions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let over = "over \"A\" {\n    over \"New\" {\n        over \"Orig\" {}\n    }\n}\n";
    fs::write(dir.path().join("sub.usda"), format!("#usda 1.0\n{over}"))?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    subLayers = [@./sub.usda@]
    relocates = {
        </A/Old>: </A/New>,
        </A/New/Orig>: </A/New/Child>
    }
)
def "Base" {
    def "Old" {
        def "Orig" {
            def "O" {}
        }
    }
}
over "A" (references = </Base>) {
    over "New" {
        over "Orig" {}
    }
}
"#,
    )?;
    assert_eq!(child_names(&stage, "/A/New/Child")?, ["O"]);
    let errors = stage.composition_errors();
    let mut layers: Vec<&str> = errors
        .iter()
        .filter_map(|error| match error {
            pcp::CompositionDiagnostic::OpinionAtRelocationSource { source_path, layer, .. }
                if source_path.as_str() == "/A/New/Orig" =>
            {
                Some(layer.as_str())
            }
            _ => None,
        })
        .collect();
    layers.sort_unstable();
    assert!(
        matches!(layers[..], [root, sub] if root.ends_with("root.usda") && sub.ends_with("sub.usda")),
        "{errors:?}"
    );
    Ok(())
}

/// An arc whose target layer names no usable `defaultPrim` lands on the
/// target's pseudo-root, and a variant selection the target authors at a
/// child's site still selects for that child alone (C++ 26.08: the inert
/// placeholder contributes ancestral opinions and survives into the child's
/// build, whose culling then drops it, value clips on the introducing prim or
/// not). A sub-root arc into such a prim composes its target unculled, so the
/// selection reaches every depth there.
#[test]
fn default_placeholder_selects() -> Result<()> {
    for (arc, meta, default) in [
        ("references", "", ""),
        ("payload", "", ""),
        ("references", "clips = {}", ""),
        ("references", "", r#"(defaultPrim = ".")"#),
        ("references", "", r#"(defaultPrim = "..")"#),
    ] {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("target.usda"),
            format!(
                r#"#usda 1.0
{default}
over "Child" (variants = {{ string v = "x" }}) {{
    int a = 1
    over "Grand" (variants = {{ string w = "p" }}) {{}}
}}
"#
            ),
        )?;
        let root = r#"#usda 1.0
def "Prim" (
    ARC = @./target.usda@
    META
) {
    def "Child" (variantSets = "v") {
        variantSet "v" = { "x" { def "X" {} } }
        def "Grand" (variantSets = "w") {
            variantSet "w" = { "p" { def "P" {} } }
        }
    }
}
"#;
        let stage = open_text(&dir, &root.replace("ARC", arc).replace("META", meta))?;
        let case = format!("{arc} {meta} {default}");
        assert_eq!(selections(&stage, "/Prim/Child")?, [selection("v", "x")], "{case}");
        assert_eq!(child_names(&stage, "/Prim/Child")?, ["X", "Grand"], "{case}");
        assert!(prop_names(&stage, "/Prim/Child")?.is_empty(), "{case}");
        assert!(selections(&stage, "/Prim/Child/Grand")?.is_empty(), "{case}");
        assert!(child_names(&stage, "/Prim/Child/Grand")?.is_empty(), "{case}");

        let outer = dir.path().join("outer.usda");
        fs::write(
            &outer,
            r#"#usda 1.0
def "OC" (references = @./root.usda@</Prim/Child>) {}
def "OG" (references = @./root.usda@</Prim/Child/Grand>) {}
"#,
        )?;
        let outer = Stage::open(outer.to_str().unwrap())?;
        assert_eq!(selections(&outer, "/OC")?, [selection("v", "x")], "{case}");
        assert!(selections(&outer, "/OC/Grand")?.is_empty(), "{case}");
        assert_eq!(selections(&outer, "/OG")?, [selection("w", "p")], "{case}");
        assert_eq!(child_names(&outer, "/OG")?, ["P"], "{case}");
    }
    Ok(())
}

/// A class a placeholder's variant inherits or specializes is implied to the
/// class of the same path in each referencing layer, so `/OG` reads the
/// overrides of `/Class` there and none of `/Prim/Class` (C++ 26.08).
#[test]
fn default_placeholder_implied_class() -> Result<()> {
    for arc in ["inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        let target = r#"#usda 1.0
class "Class" { int fromTarget }
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    variantSet "v" = { "x" { over "Grand" (ARC = </Class>) {} } }
}
"#;
        fs::write(dir.path().join("target.usda"), target.replace("ARC", arc))?;
        fs::write(
            dir.path().join("mid.usda"),
            r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" { def "Grand" {} }
    class "Class" { int wrongMid }
}
class "Class" { int fromMid }
"#,
        )?;
        let stage = open_text(
            &dir,
            r#"#usda 1.0
def "OG" (references = @./mid.usda@</Prim/Child/Grand>) {}
class "Class" { int fromRoot }
def "Prim" { class "Class" { int wrongRoot } }
"#,
        )?;
        let mut names = prop_names(&stage, "/OG")?;
        names.sort();
        assert_eq!(names, ["fromMid", "fromRoot", "fromTarget"], "{arc}");
    }
    Ok(())
}

/// An edit at a child's site in a placeholder's target resyncs the child, so
/// a selection authored there after the stage opens selects (C++ 26.08
/// resyncs `/Prim/Child` for each edit there, and `/Prim` for one of the
/// target's `defaultPrim`).
#[test]
fn default_placeholder_edits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("target.usda"), "#usda 1.0\ndef \"Foo\" {}\n")?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" (variantSets = "v") {
        variantSet "v" = {
            "x" { def "X" {} }
            "y" { def "Y" {} }
        }
    }
}
"#,
    )?;
    let state = || -> Result<_> { Ok((selections(&stage, "/Prim/Child")?, child_names(&stage, "/Prim/Child")?)) };
    let selecting = |sel: &str, child: &str| (vec![selection("v", sel)], vec![child.to_string()]);
    assert_eq!(state()?, (Vec::new(), Vec::new()));

    let target = identifier_by_leaf(&stage, "target.usda");
    let root = stage.root_layer().identifier().to_owned();
    let (notices, _sink) = capture_notices(&stage);
    let resynced = || notices.take().resynced;
    edit_over(&stage, &target, "/Child", |_| Ok(()))?;
    assert_eq!(state()?, (Vec::new(), Vec::new()));
    assert_eq!(resynced(), [sdf::path("/Prim/Child")?]);

    edit_over(&stage, &target, "/Child", |spec| spec.set_variant_selection("v", "x"))?;
    assert_eq!(state()?, selecting("x", "X"));
    assert_eq!(resynced(), [sdf::path("/Prim/Child")?]);

    edit_over(&stage, &target, "/Child", |spec| spec.clear_variant_selection("v"))?;
    assert_eq!(state()?, (Vec::new(), Vec::new()));
    assert_eq!(resynced(), [sdf::path("/Prim/Child")?]);

    // The prim's own selection is stronger than the placeholder's.
    edit_over(&stage, &target, "/Child", |spec| spec.set_variant_selection("v", "x"))?;
    edit_over(&stage, &root, "/Prim/Child", |spec| {
        spec.set_variant_selection("v", "y")
    })?;
    assert_eq!(state()?, selecting("y", "Y"));
    edit_over(&stage, &root, "/Prim/Child", |spec| spec.clear_variant_selection("v"))?;
    assert_eq!(state()?, selecting("x", "X"));
    resynced();

    // A usable default takes the placeholder away.
    stage.edit_layer(&target, |e| e.set_default_prim("Foo"))?;
    assert_eq!(state()?, (Vec::new(), Vec::new()));
    assert_eq!(resynced(), [sdf::path("/Prim")?]);
    stage.edit_layer(&target, |e| e.clear_default_prim())?;
    assert_eq!(state()?, selecting("x", "X"));
    assert_eq!(resynced(), [sdf::path("/Prim")?]);

    let child = sdf::path("/Child")?;
    stage.edit_layer(&target, |e| {
        e.remove_spec(&child)?;
        Ok(())
    })?;
    assert_eq!(state()?, (Vec::new(), Vec::new()));
    assert_eq!(resynced(), [sdf::path("/Prim/Child")?]);
    Ok(())
}

/// A placeholder adds no instanceable arc, so an instanceable prim whose
/// only arc lands on one is not an instance (C++ 26.08).
#[test]
fn default_placeholder_not_instance() -> Result<()> {
    for arc in ["references", "payload"] {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("target.usda"), "#usda 1.0\n")?;
        let root = r#"#usda 1.0
def "A" (
    instanceable = true
    ARC = @./target.usda@
) {}
"#;
        let stage = open_text(&dir, &root.replace("ARC", arc))?;
        assert!(!stage.prim("/A")?.is_instance()?, "{arc}");
    }
    Ok(())
}

/// Instances whose content comes from a variant under a placeholder share a
/// prototype only when that content is the same (C++ 26.08).
#[test]
fn default_placeholder_instance_key() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("target.usda"),
        r#"#usda 1.0
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            over "Grand" { def "G" {} }
            over "Other" { def "O" {} }
        }
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("mid.usda"),
        "#usda 1.0\ndef \"Prim\" (references = @./target.usda@) {}\n",
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" (
    instanceable = true
    references = @./mid.usda@</Prim/Child/Grand>
) {}
def "B" (
    instanceable = true
    references = @./mid.usda@</Prim/Child/Other>
) {}
def "C" (
    instanceable = true
    references = @./mid.usda@</Prim/Child/Grand>
) {}
"#,
    )?;
    assert_eq!(prototype_of(&stage, "/A")?, prototype_of(&stage, "/C")?);
    assert_ne!(prototype_of(&stage, "/A")?, prototype_of(&stage, "/B")?);
    assert_eq!(child_names(&stage, "/A")?, ["G"]);
    assert_eq!(child_names(&stage, "/B")?, ["O"]);
    Ok(())
}

/// A placeholder does not distinguish instances, so the ones that share a
/// prototype read the selections of the instance it composes from (C++ 26.08
/// shares it whichever placeholder either has).
#[test]
fn default_placeholder_shared_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("valid.usda"),
        r#"#usda 1.0
def "M" {
    def "Child" (variantSets = "v") {
        variantSet "v" = {
            "x" { def "X" {} }
            "y" { def "Y" {} }
        }
    }
}
"#,
    )?;
    for (name, sel) in [("t1.usda", "x"), ("t2.usda", "y")] {
        let target = r#"#usda 1.0
over "Child" (variants = { string v = "SEL" }) {}
def "Foo" { def "Own" {} }
"#;
        fs::write(dir.path().join(name), target.replace("SEL", sel))?;
    }
    let open = |a: &str, b: &str| {
        let instance = |name: &str, target: &str| {
            format!(
                "def \"{name}\" (\n    instanceable = true\n    references = [@./valid.usda@</M>{target}]\n) {{}}\n"
            )
        };
        open_text(&dir, &format!("#usda 1.0\n{}{}", instance("A", a), instance("B", b)))
    };
    let shared = |stage: &Stage| -> Result<bool> { Ok(prototype_of(stage, "/A")? == prototype_of(stage, "/B")?) };
    let assert_both = |stage: &Stage, expected: &[&str]| -> Result<()> {
        assert!(shared(stage)?);
        for path in ["/A/Child", "/B/Child"] {
            assert_eq!(child_names(stage, path)?, expected, "{path}");
        }
        Ok(())
    };

    let (t1, t2) = (", @./t1.usda@", ", @./t2.usda@");
    for (a, b, expected) in [(t1, t2, &["X"][..]), (t2, t1, &["Y"]), ("", t2, &[]), (t1, "", &["X"])] {
        assert_both(&open(a, b)?, expected)?;
    }

    let stage = open(t1, t2)?;
    assert_both(&stage, &["X"])?;
    let canonical = identifier_by_leaf(&stage, "t1.usda");
    let other = identifier_by_leaf(&stage, "t2.usda");
    edit_over(&stage, &canonical, "/Child", |spec| {
        spec.set_variant_selection("v", "y")
    })?;
    assert_both(&stage, &["Y"])?;
    edit_over(&stage, &other, "/Child", |spec| spec.set_variant_selection("v", "x"))?;
    assert_both(&stage, &["Y"])?;

    // A usable default gives `/A` content of its own to share.
    stage.edit_layer(&canonical, |e| e.set_default_prim("Foo"))?;
    assert!(!shared(&stage)?);
    assert!(child_names(&stage, "/A/Child")?.is_empty());
    assert_eq!(child_names(&stage, "/B/Child")?, ["X"]);
    stage.edit_layer(&canonical, |e| e.clear_default_prim())?;
    assert!(shared(&stage)?);
    assert_eq!(child_names(&stage, "/A/Child")?, child_names(&stage, "/B/Child")?);

    // `/B` reads its own selection once the canonical `/A` is gone.
    let stage = open(t1, t2)?;
    assert_both(&stage, &["X"])?;
    let root = stage.root_layer().identifier().to_owned();
    let gone = sdf::path("/A")?;
    stage.edit_layer(&root, |e| {
        e.remove_spec(&gone)?;
        Ok(())
    })?;
    assert_eq!(child_names(&stage, "/B/Child")?, ["Y"]);
    Ok(())
}

/// A variant a placeholder's target selects above a sub-root arc's target
/// keeps the placeholder for the prims below only when it holds a spec there:
/// `/World/OG/Deep` takes `w=p` from `/Child/Grand/Deep` with one and selects
/// nothing without (C++ 26.08), value clips above it or not.
#[test]
fn default_placeholder_specless_variant() -> Result<()> {
    for (spec, clips, instanceable, deep) in [
        ("", "", false, &[][..]),
        ("", "clips = {}", false, &[]),
        ("", "", true, &[]),
        ("over \"Grand\" {}", "", false, &["P"]),
        ("over \"Grand\" {}", "clips = {}", false, &["P"]),
        ("over \"Grand\" {}", "", true, &["P"]),
    ] {
        let dir = tempfile::tempdir()?;
        let target = r#"#usda 1.0
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    over "Grand" { over "Deep" (variants = { string w = "p" }) {} }
    variantSet "v" = { "x" { SPEC } }
}
"#;
        fs::write(dir.path().join("target.usda"), target.replace("SPEC", spec))?;
        fs::write(
            dir.path().join("mid.usda"),
            r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" {
        def "Grand" {
            def "Deep" (variantSets = "w") {
                int a
                variantSet "w" = { "p" { def "P" {} } }
            }
        }
    }
}
"#,
        )?;
        let stage = open_text(
            &dir,
            &format!(
                r#"#usda 1.0
def "World" ({clips}) {{
    def "OG" (
        instanceable = {instanceable}
        references = @./mid.usda@</Prim/Child/Grand>
    ) {{}}
}}
"#
            ),
        )?;
        let case = format!("{spec:?} {clips} {instanceable}");
        assert_eq!(stage.prim("/World/OG")?.is_instance()?, instanceable, "{case}");
        assert_eq!(child_names(&stage, "/World/OG/Deep")?, deep, "{case}");
    }
    Ok(())
}

/// A spec that keeps a placeholder for the prims below, or stops keeping it,
/// recomposes them. C++ 26.08 leaves `/World/OG/Deep` as it was until the
/// stage is opened again.
#[test]
fn default_placeholder_kept_by_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("target.usda"),
        r#"#usda 1.0
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    over "Grand" { over "Deep" (variants = { string w = "p" }) {} }
    variantSet "v" = { "x" {} }
}
"#,
    )?;
    fs::write(
        dir.path().join("mid.usda"),
        r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" {
        def "Grand" {
            def "Deep" (variantSets = "w") { variantSet "w" = { "p" { def "P" {} } } }
        }
    }
}
"#,
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"World\" { def \"OG\" (references = @./mid.usda@</Prim/Child/Grand>) {} }\n",
    )?;
    assert!(child_names(&stage, "/World/OG/Deep")?.is_empty());
    let target = identifier_by_leaf(&stage, "target.usda");
    let subtrees = Rc::new(RefCell::new(Vec::new()));
    let seen = subtrees.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage: &Stage, change: &ObjectsChanged<'_>| {
            seen.borrow_mut().extend(Resynced::of(change).subtrees);
        })),
        ..Default::default()
    });

    let kept = "/Child{v=x}Grand";
    edit_over(&stage, &target, kept, |_| Ok(()))?;
    assert_eq!(child_names(&stage, "/World/OG/Deep")?, ["P"]);
    assert_eq!(subtrees.take(), [sdf::path("/World/OG/Deep")?]);

    let kept = sdf::path(kept)?;
    stage.edit_layer(&target, |e| {
        e.remove_spec(&kept)?;
        Ok(())
    })?;
    assert!(child_names(&stage, "/World/OG/Deep")?.is_empty());
    assert_eq!(subtrees.take(), [sdf::path("/World/OG/Deep")?]);

    // One edit adds that spec and another to a prim beneath.
    let root = stage.root_layer().identifier().to_string();
    let deep = sdf::path("/World/OG/Deep")?;
    stage.batch_edit(&[&target, &root], |edits| {
        for (edit, path) in edits.iter_mut().zip([&kept, &deep]) {
            sdf::PrimSpec::new(edit.data_mut(), path.clone(), sdf::Specifier::Over, "")?;
        }
        Ok(())
    })?;
    assert_eq!(child_names(&stage, "/World/OG/Deep")?, ["P"]);
    assert_eq!(subtrees.take(), [sdf::path("/World/OG/Deep")?]);
    Ok(())
}

/// The prototype of an instance beneath a placeholder's variant goes with the
/// spec that kept the placeholder for the instance. A spec of the target that
/// only shares the prim's path leaves it.
#[test]
fn default_placeholder_kept_retires() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("target.usda"),
        r#"#usda 1.0
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    over "Grand" { over "Deep" (variants = { string w = "p" }) {} }
    variantSet "v" = { "x" { over "Grand" {} } }
}
"#,
    )?;
    fs::write(
        dir.path().join("mid.usda"),
        r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" {
        def "Grand" {
            def "Deep" (
                instanceable = true
                references = </Shared>
            ) {}
        }
    }
}
def "Shared" (variantSets = "w") {
    def "Kid" (variantSets = "w") { variantSet "w" = { "p" { def "Q" {} } } }
    variantSet "w" = { "p" { def "P" {} } }
}
"#,
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"World\" { def \"OG\" (references = @./mid.usda@</Prim/Child/Grand>) {} }\n",
    )?;
    let deep = "/World/OG/Deep";
    let selected = prototype_of(&stage, deep)?;
    assert_eq!(child_names(&stage, selected.as_str())?, ["P", "Kid"]);
    let target = identifier_by_leaf(&stage, "target.usda");
    let subtrees = Rc::new(RefCell::new(Vec::new()));
    let seen = subtrees.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage: &Stage, change: &ObjectsChanged<'_>| {
            seen.borrow_mut().extend(Resynced::of(change).subtrees);
        })),
        ..Default::default()
    });
    edit_over(&stage, &target, "/World/OG", |_| Ok(()))?;
    assert_eq!(prototype_of(&stage, deep)?, selected);
    assert!(subtrees.take().is_empty());

    let kept = sdf::path("/Child{v=x}Grand")?;
    stage.edit_layer(&target, |e| {
        e.remove_spec(&kept)?;
        Ok(())
    })?;
    let unselected = prototype_of(&stage, deep)?;
    assert_eq!(child_names(&stage, unselected.as_str())?, ["Kid"]);
    assert_eq!(stage.prototypes()?, [unselected]);
    Ok(())
}

/// A prim a relocation in one arc's target prohibits composes nothing through
/// a placeholder beside that arc either (C++ 26.08).
#[test]
fn default_placeholder_prohibited() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("inner.usda"),
        r#"#usda 1.0
(
    relocates = { </R/Child>: </R/Moved> }
)
def "R" (references = </Src>) {}
def "Src" { def "Child" { def "Grand" {} } }
"#,
    )?;
    fs::write(
        dir.path().join("target.usda"),
        r#"#usda 1.0
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "Grand" {
                int z = 1
                def "Q" {}
            }
        }
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("mid.usda"),
        "#usda 1.0\ndef \"Prim\" (references = [@./inner.usda@</R>, @./target.usda@]) {}\n",
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"OG\" (references = @./mid.usda@</Prim/Child/Grand>) {}\n",
    )?;
    assert!(child_names(&stage, "/OG")?.is_empty());
    assert!(prop_names(&stage, "/OG")?.is_empty());
    Ok(())
}

/// A site only a placeholder's selection beneath the child would reach is
/// outside the prim's composition, so an opinion there is never the strongest.
#[test]
fn default_placeholder_standing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("target.usda"),
        "#usda 1.0\nover \"Child\" { over \"Grand\" (variants = { string w = \"p\" }) {} }\n",
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" {
        def "Grand" (variantSets = "w") {
            int a
            variantSet "w" = { "p" {} }
        }
    }
}
"#,
    )?;
    assert!(selections(&stage, "/Prim/Child/Grand")?.is_empty());
    let root = stage.root_layer().identifier().to_owned();
    stage.set_edit_target(EditTarget::for_local_direct_variant(root, "/Prim/Child/Grand{w=p}")?)?;
    assert!(matches!(
        stage.attribute("/Prim/Child/Grand.a")?.shadowing_opinion(),
        Err(openusd::Error::Authoring(StageAuthoringError::OutsideEditTarget { .. }))
    ));
    Ok(())
}

/// The variant sets the target authors above a placeholder's site expand
/// through it in a sub-root arc's unculled target, and the variant node they
/// add contributes (C++ 26.08: `/OG` takes `b` and `FromVariant` from
/// `/Child{v=x}Grand`). The stage's own prims compose none of it.
#[test]
fn default_placeholder_ancestral_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("target.usda"),
        r#"#usda 1.0
over "Child" (
    variants = { string v = "x" }
    variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            over "Grand" {
                int b = 2
                def "FromVariant" {}
            }
        }
    }
}
"#,
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Prim" (references = @./target.usda@) {
    def "Child" { def "Grand" {} }
}
"#,
    )?;
    assert!(selections(&stage, "/Prim/Child")?.is_empty());
    assert!(child_names(&stage, "/Prim/Child/Grand")?.is_empty());
    assert!(prop_names(&stage, "/Prim/Child/Grand")?.is_empty());

    let outer = dir.path().join("outer.usda");
    fs::write(
        &outer,
        "#usda 1.0\ndef \"OG\" (references = @./root.usda@</Prim/Child/Grand>) {}\n",
    )?;
    let outer = Stage::open(outer.to_str().unwrap())?;
    assert_eq!(child_names(&outer, "/OG")?, ["FromVariant"]);
    assert_eq!(prop_names(&outer, "/OG")?, ["b"]);
    Ok(())
}

/// A stage over `fixture` with an empty session layer, whose identifier it
/// answers too.
fn with_session(fixture: &str) -> Result<(tempfile::TempDir, Stage, String)> {
    let dir = tempfile::tempdir()?;
    let session = dir.path().join("session.usda");
    fs::write(&session, "#usda 1.0\n")?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(fixture)?;
    let session = stage.session_layer().expect("a session layer").identifier().to_string();
    Ok((dir, stage, session))
}

/// C++ `testUsdVariants.py`'s `test_VariantSetAPI`.
#[test]
fn variant_set_api() -> Result<()> {
    let (_dir, stage, session) = with_session("fixtures/variants_milk_carton.usda")?;
    let prim = stage.prim("/MilkCartonA")?;
    let sets = prim.variant_sets();
    assert!(sets.contains("modelingVariant")?);
    let modeling = prim.variant_set("modelingVariant");
    assert_eq!(modeling.name(), "modelingVariant");
    assert_eq!(modeling.selection()?.as_deref(), Some("Carton_Opened"));
    assert_eq!(modeling.names()?, ["ALL_VARIANTS", "Carton_Opened", "Carton_Sealed"]);
    assert!(sets.contains("shadingComplexity")?);
    assert!(!sets.contains("localDanglingVariant")?);
    assert!(!sets.contains("referencedDanglingVariant")?);

    stage.set_edit_target(EditTarget::for_layer(session))?;
    modeling.set_selection("Carton_Sealed")?;
    assert_eq!(modeling.selection()?.as_deref(), Some("Carton_Sealed"));
    modeling.clear_selection()?;
    assert_eq!(modeling.selection()?.as_deref(), Some("Carton_Opened"));
    modeling.block_selection()?;
    assert_eq!(modeling.selection()?, None);
    Ok(())
}

/// The variants of a set are gathered from every node of the prim's index,
/// a referenced site and one under a variant selection included.
#[test]
fn variant_names_composed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Lib" {
    def "Mat" (
        prepend variantSets = "materialVariant"
    ) {
        variantSet "materialVariant" = {
            "b" {}
            "c" {}
        }
    }
}
def "Mat" (
    prepend references = </Lib/Mat>
    prepend variantSets = "materialVariant"
) {
    variantSet "materialVariant" = {
        "a" {}
        "b" {}
    }
}
def "Shapes" (
    variants = {
        string shape = "round"
    }
    prepend variantSets = "shape"
) {
    variantSet "shape" = {
        "round" {
            def "Mat" (
                prepend variantSets = "materialVariant"
            ) {
                variantSet "materialVariant" = {
                    "d" {}
                }
            }
        }
    }
}
def "Round" (
    prepend references = </Shapes/Mat>
) {}
"#,
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let names = |path: &str| stage.prim(path)?.variant_set("materialVariant").names();
    assert_eq!(names("/Mat")?, ["a", "b", "c"]);
    assert_eq!(names("/Round")?, ["d"]);
    assert_eq!(stage.prim("/Mat")?.variant_sets().names()?, ["materialVariant"]);
    Ok(())
}

/// A prim authored through a variant's edit target composes at its scene
/// path, and the variant-selection path names no prim (C++
/// `testUsdVariants.py`'s `test_VariantSelectionPathAbstraction`).
#[test]
fn variant_selection_paths() -> Result<()> {
    let stage = in_memory_stage()?;
    let foo = stage.override_prim("/Foo")?;
    let sets = foo.variant_sets();
    assert!(sets.names()?.is_empty());
    let lod = sets.add("LOD")?;
    assert_eq!(sets.names()?, ["LOD"]);
    lod.add_variant("High")?;
    lod.set_selection("High")?;
    {
        let _context = stage.edit_context(lod.edit_target(None)?)?;
        stage.define_prim("/Foo/Foobar")?.set_type_name("Scope")?;
    }
    assert!(stage.prim("/Foo/Foobar")?.is_valid()?);
    assert!(!stage.prim("/Foo{LOD=High}Foobar")?.is_valid()?);
    Ok(())
}

/// Variant sets nest inside a variant's edit context (C++
/// `testUsdVariants.py`'s `test_NestedVariantSets`).
#[test]
fn nested_variant_sets() -> Result<()> {
    let stage = in_memory_stage()?;
    let foo = stage.define_typed_prim("/Foo", "Scope")?;
    let sets = foo.variant_sets();
    let lod = sets.add("LOD")?;
    lod.add_variant("High")?;
    lod.set_selection("High")?;
    {
        let _lod = stage.edit_context(lod.edit_target(None)?)?;
        let costume = sets.add("Costume")?;
        costume.add_variant("Spooky")?;
        costume.set_selection("Spooky")?;
        {
            let _costume = stage.edit_context(costume.edit_target(None)?)?;
            stage.define_prim("/Foo/SpookyHat")?.set_type_name("Cone")?;
        }
        let stuff = stage.define_typed_prim("/Foo/DetailedStuff", "Scope")?;
        let variant = stuff.variant_sets().add("StuffVariant")?;
        variant.add_variant("A")?;
        variant.set_selection("A")?;
        let _stuff = stage.edit_context(variant.edit_target(None)?)?;
        stage
            .define_prim("/Foo/DetailedStuff/StuffA")?
            .set_type_name("Sphere")?;
    }
    assert_eq!(sets.names()?, ["LOD", "Costume"]);
    assert!(stage.prim("/Foo/SpookyHat")?.is_valid()?);
    assert!(stage.prim("/Foo/DetailedStuff/StuffA")?.is_valid()?);
    assert!(
        stage
            .root_layer()
            .prim("/Foo{LOD=High}{Costume=Spooky}SpookyHat")?
            .is_some()
    );
    Ok(())
}

/// The edit target maps the prim through the current edit target, and uses
/// the composed selection, a stronger layer's over the target layer's.
#[test]
fn variant_edit_target() -> Result<()> {
    let (_dir, stage, session) = with_session("fixtures/variants_milk_carton.usda")?;
    let root = stage.root_layer().identifier().to_string();
    let modeling = stage.prim("/MilkCartonA")?.variant_set("modelingVariant");
    stage.set_edit_target(EditTarget::for_layer(session))?;
    modeling.set_selection("Carton_Sealed")?;

    let target = modeling.edit_target(Some(&root))?;
    assert_eq!(target.layer_identifier(), root);
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/MilkCartonA/Child")?),
        Some(sdf::path("/MilkCartonA{modelingVariant=Carton_Sealed}Child")?)
    );

    // Under a variant target the prim maps into that variant first.
    stage.set_edit_target(EditTarget::for_local_direct_variant(root.clone(), "/MilkCartonA{v=x}")?)?;
    let target = modeling.edit_target(None)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/MilkCartonA")?),
        Some(sdf::path("/MilkCartonA{v=x}{modelingVariant=Carton_Sealed}")?)
    );
    Ok(())
}

/// A set a stronger layer deletes from `variantSetNames` is neither named nor
/// evaluated, its spec and selection notwithstanding.
#[test]
fn variant_set_deleted() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0\ndef \"Mat\" (\n    variants = {\n        string v = \"a\"\n    }\n    prepend variantSets = \"v\"\n) {\n    \
         variantSet \"v\" = {\n        \"a\" {\n            def \"FromA\" {}\n        }\n    }\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)\nover \"Mat\" (\n    delete variantSets = \"v\"\n) {}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let mat = stage.prim("/Mat")?;
    assert!(!mat.variant_sets().contains("v")?);
    assert_eq!(mat.variant_set("v").selection()?, None);
    assert!(!stage.prim("/Mat/FromA")?.is_valid()?);
    Ok(())
}

/// A set selecting no variant has no edit target, and neither has a layer
/// that is not local.
#[test]
fn edit_target_no_selection() -> Result<()> {
    let stage = in_memory_stage()?;
    let foo = stage.define_prim("/Foo")?;
    assert!(matches!(
        foo.variant_set("none").edit_target(None),
        Err(StageAuthoringError::NoVariantSelection { .. })
    ));
    let lod = foo.variant_sets().add("LOD")?;
    lod.add_variant("High")?;
    lod.set_selection("High")?;
    assert!(matches!(
        lod.edit_target(Some("missing.usda")),
        Err(StageAuthoringError::LayerNotFound { .. })
    ));
    Ok(())
}

/// A move onto a path below an inactive prim sees the stage, where nothing
/// occupies the destination, though a reference composes a prim there. The
/// move is authored, and reactivating the parent composes the moved spec over
/// the referenced prim.
#[test]
fn move_below_inactive_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0\ndef \"M\" {\n    def \"C\" {\n        double fromRef = 1\n    }\n}\n",
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0
def \"A\" {
    double local = 2
}
def \"P\" (
    active = false
    references = @ref.usda@</M>
) {}
",
    )?;
    assert_eq!(
        stage.prim_index("/P/C")?.prim_stack()?.len(),
        1,
        "the reference composes /P/C"
    );

    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/A", "/P/C").unwrap();
    editor.apply()?;
    assert!(!stage.prim("/A")?.is_valid()?);
    assert!(!stage.prim("/P/C")?.is_valid()?, "/P is still inactive");

    stage.prim("/P")?.set_active(true)?;
    assert_eq!(stage.attribute("/P/C.local")?.get::<f64>()?, Some(2.0));
    assert_eq!(stage.attribute("/P/C.fromRef")?.get::<f64>()?, Some(1.0));
    Ok(())
}

/// An ancestor whose `active` is not a bool cannot say whether its descendants
/// are on the stage, so reads below it fail. Repairing the field restores
/// them, with no failure left cached.
#[test]
fn malformed_active_fails_reads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"P\" {\n    def \"C\" {\n        double y = 2\n    }\n}\n",
    )?;
    let set_active = |value: vt::Value| -> Result<()> {
        stage.root_layer().edit(|e| {
            e.data_mut()
                .set_field(&sdf::path("/P")?, sdf::FieldKey::Active.as_str(), value);
            Ok(())
        })?;
        Ok(())
    };
    assert_eq!(stage.attribute("/P/C.y")?.get::<f64>()?, Some(2.0));

    set_active(vt::Value::Int(5))?;
    assert!(stage.prim("/P/C")?.is_valid().is_err());
    assert!(stage.attribute("/P/C.y")?.get::<f64>().is_err());
    assert!(stage.prim("/P")?.child_names().is_err());

    set_active(vt::Value::Bool(true))?;
    assert!(stage.prim("/P/C")?.is_valid()?);
    assert_eq!(stage.attribute("/P/C.y")?.get::<f64>()?, Some(2.0));
    assert_eq!(child_names(&stage, "/P")?, ["C"]);
    Ok(())
}

/// Discovery spans branches that pull in different layers, each settling its
/// own loading, and must still stamp one coherent population: `/A`'s prototype
/// survives `/B` demanding a target of its own, whose `${VAR}` sublayer
/// resolves later still.
#[test]
fn discovery_spans_branches() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
(
    expressionVariables = {
        string WHICH = \"pick\"
    }
)
def \"A\" (
    instanceable = true
    references = @early.usda@
) {}
def \"B\" (
    references = @holder.usda@
) {}
",
    )?;
    fs::write(
        dir.path().join("early.usda"),
        "#usda 1.0
(
    defaultPrim = \"Early\"
)
def \"Early\" {
    def \"Child\" {}
}
",
    )?;
    fs::write(
        dir.path().join("holder.usda"),
        "#usda 1.0
(
    defaultPrim = \"Holder\"
    subLayers = [@`\"${WHICH}.usda\"`@]
)
def \"Holder\" {}
",
    )?;
    fs::write(
        dir.path().join("pick.usda"),
        "#usda 1.0

over \"Holder\" {}
",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let roots = stage.prototypes()?;
    assert_eq!(roots.len(), 1, "the earlier branch's prototype survives: {roots:?}");
    assert_eq!(stage.prim(roots[0].clone())?.instances()?, paths(&["/A"]));
    assert_eq!(child_names(&stage, roots[0].clone())?, vec!["Child".to_string()]);
    Ok(())
}

/// A mask naming a path *inside* an instance populates the prototype through
/// it, and does so across nesting and deferred payload loading: the mask reads
/// the same before and after `load`, because it is anchored on the instance
/// namespace its author wrote rather than the synthetic prototype path.
///
/// Ported from OpenUSD `testUsdBugs.py::test_USD_5709`.
#[test]
fn masked_instance_payload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
def \"Outer\" (
    instanceable = true
    references = @model.usda@
) {}
",
    )?;
    fs::write(
        dir.path().join("model.usda"),
        "#usda 1.0
(
    defaultPrim = \"Model\"
)
def \"Model\" {
    def \"geom\" {
        custom double size = 1
    }
    def \"shading\" {}
    def \"Inner\" (
        instanceable = true
        payload = @inner.usda@
    ) {}
}
",
    )?;
    fs::write(
        dir.path().join("inner.usda"),
        "#usda 1.0
(
    defaultPrim = \"Inner\"
)
def \"Inner\" {
    def \"Leaf\" {
        custom double size = 2
    }
}
",
    )?;

    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/Outer/geom", "/Outer/Inner"])?)
        .load(usd::InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())?;

    // Cold, with the payload unloaded: the outer prototype exposes the masked
    // children and nothing else.
    let outer = first_prototype(&stage)?;
    assert_eq!(
        child_names(&stage, outer.clone())?,
        vec!["geom".to_string(), "Inner".to_string()],
        "shading is outside the mask"
    );
    assert_eq!(
        stage
            .attribute(outer.append_path("geom")?.append_property("size")?)?
            .get_at::<f64>(usd::TimeCode::new(0.0))?,
        Some(1.0)
    );

    // Loading the payload exposes the nested instance's own prototype, still
    // resolved against the same mask. The load state is part of the instancing
    // key, so `/Outer` re-keys onto a fresh prototype rather than mutating the
    // one composed without the payload.
    stage.load("/Outer/Inner", usd::LoadPolicy::WithDescendants)?;
    let outer = stage.prim("/Outer")?.prototype()?.expect("/Outer is still an instance");
    let nested = stage
        .prim(outer.append_path("Inner")?)?
        .prototype()?
        .expect("the nested prim is an instance");
    assert_eq!(
        stage
            .attribute(nested.append_path("Leaf")?.append_property("size")?)?
            .get_at::<f64>(usd::TimeCode::new(0.0))?,
        Some(2.0),
        "the nested prototype composes the loaded payload"
    );
    assert!(
        stage.prototypes()?.contains(&nested),
        "the nested prototype joins the stage's set"
    );
    Ok(())
}

/// A prim whose index was cached while it had no spec must recompose when one
/// is first authored beneath it on a layer its graph never touched — the
/// self-registration that keeps an empty index findable.
#[test]
fn empty_index_sees_child() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let extra = dir.path().join("extra.usda");
    fs::write(
        &root,
        "#usda 1.0
(
    subLayers = [@extra.usda@]
)
def \"A\" {}
",
    )?;
    fs::write(
        &extra,
        "#usda 1.0
",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(child_names(&stage, "/A")?.is_empty(), "nothing below /A yet");

    let extra_id = identifier_by_leaf(&stage, "extra.usda");
    stage.layer(&extra_id)?.expect("the sublayer is live").edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/A", sdf::Specifier::Over, "")?;
        sdf::PrimSpec::new(e.data_mut(), "/A/B", sdf::Specifier::Def, "")?;
        Ok(())
    })?;

    assert_eq!(
        child_names(&stage, "/A")?,
        vec!["B".to_string()],
        "the first spec authored below /A reaches its cached index"
    );
    Ok(())
}

/// A demanded layer that introduces relocates invalidates the stacks that read
/// it, so a branch discovery visited *earlier* is dropped mid-walk. The pass
/// restarts until the population epoch holds still, and the stamped result is
/// one coherent population rather than a mixture of two.
#[test]
fn discovery_restarts_on_late_load() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    // `/A` is walked first and registers its prototype; `/B` is walked after and
    // only then demands `late.usda`, whose relocates restale the graph.
    fs::write(
        &root,
        "#usda 1.0
def \"A\" (
    instanceable = true
    references = @early.usda@
) {}
def \"B\" (
    references = @late.usda@
) {}
",
    )?;
    fs::write(
        dir.path().join("early.usda"),
        "#usda 1.0
(
    defaultPrim = \"Early\"
)
def \"Early\" {
    def \"Child\" {}
}
",
    )?;
    fs::write(
        dir.path().join("late.usda"),
        "#usda 1.0
(
    defaultPrim = \"Late\"
    relocates = {
        </Late/Old>: </Late/New>
    }
)
def \"Late\" {
    def \"Old\" {}
}
",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let roots = stage.prototypes()?;
    assert_eq!(roots.len(), 1, "the earlier branch's prototype survives: {roots:?}");
    assert_eq!(stage.prim(roots[0].clone())?.instances()?, paths(&["/A"]));
    assert_eq!(child_names(&stage, roots[0].clone())?, vec!["Child".to_string()]);
    // The late layer really did compose, relocates and all.
    assert!(stage.prim("/B")?.is_valid()?, "the late branch composed");
    Ok(())
}

/// A prototype root is not an instance, whatever its composed `instanceable`
/// opinion says (spec 11.3.3): the opinion describes the prims that share the
/// prototype, not the prototype itself.
#[test]
fn prototype_root_not_instance() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_prototype_root_instanceable.usda"))?;
    let proto = stage
        .prim("/World/Place")?
        .prototype()?
        .expect("/World/Place is an instance");

    assert!(stage.prim(proto.clone())?.is_prototype()?);
    assert!(!stage.prim(proto.clone())?.is_instance()?);
    assert_eq!(stage.prim(proto)?.prototype()?, None);
    Ok(())
}

/// A nested prototype survives a mask naming only the outer instance: it is
/// reported among the stage's prototypes, its instance is the prim in the
/// enclosing prototype, and its content stays readable (spec 11.3.3).
#[test]
fn nested_prototype_masked() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/A"])?)
        .open(fixture_path("instancing_nested_in_prototype.usda"))?;

    let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    let nested_instance = outer.append_path("Nested")?;
    let nested = stage
        .prim(nested_instance.clone())?
        .prototype()?
        .expect("the nested prim is an instance");

    assert!(
        stage.prototypes()?.contains(&nested),
        "the nested prototype is populated"
    );
    assert_eq!(stage.prim(nested.clone())?.instances()?, vec![nested_instance]);
    assert_eq!(
        stage
            .attribute(nested.append_path("Leaf")?.append_property("v")?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(3.0))
    );
    Ok(())
}

/// A nested instance (an instance inside a prototype's subtree) is
/// recognized, resolves values within the queried instance, and shares its
/// own prototype across the outer instances (spec 11.3.3).
#[test]
fn nested_instances() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_nested.usda"))?;

    assert_eq!(
        stage
            .attribute("/A/Sub/L.v")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(7.0))
    );
    assert_eq!(
        stage
            .attribute("/B/Sub/L.v")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(7.0))
    );

    // The nested prims are instances and share one prototype.
    assert!(stage.prim("/A/Sub")?.is_instance()?);
    assert!(stage.prim("/B/Sub")?.is_instance()?);
    let nested = stage.prim("/A/Sub")?.prototype()?;
    assert!(nested.is_some());
    assert_eq!(stage.prim("/B/Sub")?.prototype()?, nested);

    // The outer instances share a distinct prototype.
    let outer = stage.prim("/A")?.prototype()?;
    assert_eq!(stage.prim("/B")?.prototype()?, outer);
    assert_ne!(outer, nested);

    // The nested subtree is also reachable through the outer prototype.
    let outer = outer.unwrap();
    assert_eq!(
        stage
            .attribute(sdf::path(format!("{outer}/Sub/L.v"))?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(7.0))
    );
    Ok(())
}

/// A connection inside an instance subtree resolves within the queried
/// instance, not the shared canonical instance (spec 11.3.3 + 11.3.4).
#[test]
fn instance_connection_remaps_to_instance() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_connections.usda"))?;

    // Query /I1 first so it becomes canonical.
    assert_eq!(
        connections(&stage, &sdf::path("/I1/Dst.inputs:in")?)?,
        vec![sdf::path("/I1/Src.outputs:out")?]
    );
    // /I2 shares the prototype; its connection must point into /I2.
    assert_eq!(
        connections(&stage, &sdf::path("/I2/Dst.inputs:in")?)?,
        vec![sdf::path("/I2/Src.outputs:out")?]
    );
    Ok(())
}

/// A connection on a prototype *descendant* resolves in the prototype
/// namespace when queried directly on the prototype, and remaps to the
/// queried instance when reached through a proxy (spec 11.3.3 + 12.4).
#[test]
fn prototype_descendant_target_remap() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_connections.usda"))?;

    // Query an instance proxy first to register the prototype; the target
    // remaps into that instance's namespace.
    assert_eq!(
        connections(&stage, &sdf::path("/I1/Dst.inputs:in")?)?,
        vec![sdf::path("/I1/Src.outputs:out")?]
    );

    // The same connection queried directly on the prototype descendant stays
    // in the prototype namespace (no instance to remap to).
    let proto = stage.prim("/I1")?.prototype()?.expect("I1 is an instance");
    let dst_in = proto.append_path("Dst")?.append_property("inputs:in")?;
    assert_eq!(
        connections(&stage, &dst_in)?,
        vec![proto.append_path("Src")?.append_property("outputs:out")?]
    );
    Ok(())
}

/// Forwarding through a relationship that lives inside an instance
/// prototype resolves within the queried instance: the prototype rel is
/// classified correctly (not mistaken for a terminal) and its targets
/// remap into the instance namespace (spec 11.3.3 + 12.4).
#[test]
fn forwarded_targets_through_instance() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Proto"
)

def "Proto"
{
    def "Target" {}
    rel direct = [</Proto/Target>]
    rel chain = [</Proto.direct>]
}
"#,
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0

def "I1" (
    instanceable = true
    references = @asset.usda@
)
{
}

def "I2" (
    instanceable = true
    references = @asset.usda@
)
{
}
"#,
    )?;

    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    // chain -> direct (a prototype relationship) -> Target. Each hop stays
    // in the queried instance's namespace.
    assert_eq!(
        fwd_targets(&stage, &sdf::path("/I1.chain")?)?,
        vec![sdf::path("/I1/Target")?]
    );
    assert_eq!(
        fwd_targets(&stage, &sdf::path("/I2.chain")?)?,
        vec![sdf::path("/I2/Target")?]
    );
    Ok(())
}

/// Connection and schema readers descend into instance subtrees, so
/// content inside an instance is not silently skipped. Public traversal
/// stops at instances, but these readers need the full composed namespace.
#[test]
fn readers_index_instanced_content() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_connections.usda"))?;

    let graph = usd::ConnectionGraph::from_stage(&stage)?;
    // The connection lives inside the instance /I1; the reader must descend
    // into the instance proxy to index it.
    assert_eq!(
        graph.sources(&sdf::path("/I1/Dst.inputs:in")?),
        &[sdf::path("/I1/Src.outputs:out")?]
    );
    Ok(())
}

/// Default traversal stops at instance prims; `with_instance_proxies`
/// descends into their subtrees (spec 11.3.3).
#[test]
fn traversal_instance_proxies() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;

    let mut default = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT, |p| default.push(p.to_string()))?;
    assert!(default.contains(&"/A".to_string()));
    assert!(!default.contains(&"/A/Child".to_string()));

    let mut proxies = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT.with_instance_proxies(true), |p| {
        proxies.push(p.to_string());
    })?;
    assert!(proxies.contains(&"/A/Child".to_string()));
    Ok(())
}

/// A property authored at an instance root is local to the instance (spec
/// 11.3.3). The instance keeps it, and the prototype root reads no opinions
/// at all, since C++ reads a prototype root through an empty prim index. That
/// the shared index drops the override is checked at the cache
/// (`root_inerts_instance_overrides`).
#[test]
fn prototype_root_drops_instance_overrides() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_root_override.usda"))?;

    // The instance root keeps its local overrides.
    assert_eq!(
        stage
            .attribute("/A.shared")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(7.0))
    );
    assert_eq!(
        stage
            .attribute("/A.rootOnly")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(42.0))
    );

    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
    for name in ["shared", "rootOnly"] {
        assert_eq!(
            stage
                .attribute(proto.append_property(name)?)?
                .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
            None,
            "{name}"
        );
    }
    Ok(())
}

/// The prototype namespace is addressable without ever touching an instance:
/// stage population registers every prototype the first time a
/// `/__Prototype_N` path is queried (spec 11.3.3).
#[test]
fn prototype_survives_early_query() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_root_override.usda"))?;

    // Discovery, not an instance query, is what makes this resolve — the
    // prototype path comes from the stage, since its number depends on nothing
    // a caller can predict.
    let proto = first_prototype(&stage)?;
    let root = stage.prim(proto.clone())?;
    assert!(root.is_valid()?);
    assert!(root.is_prototype()?);

    // Reaching the same prototype through its instance agrees.
    assert_eq!(stage.prim("/A")?.prototype()?, Some(proto));
    Ok(())
}

/// A prototype *descendant* resolves on the same terms as its root: the shared
/// content, not the empty composition the synthetic path would have in its own
/// right (spec 11.3.3).
#[test]
fn descendant_survives_early_query() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;

    let proto = first_prototype(&stage)?;
    let child = proto.append_path("Child")?;
    assert_eq!(
        stage
            .attribute(child.append_property("size")?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );
    assert!(stage.prim(child)?.is_in_prototype()?);
    Ok(())
}

/// A path in the reserved prototype namespace that names no registered
/// prototype composes to nothing, as C++ hands back an invalid prim — and
/// says so without claiming to be prototype content.
#[test]
fn unknown_prototype_is_empty() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;
    let unknown = sdf::path("/__Prototype_99")?;

    assert!(!stage.prim(unknown.clone())?.is_valid()?);
    assert!(!stage.prim(unknown.clone())?.is_prototype()?);
    assert!(!stage.prim(unknown.clone())?.is_in_prototype()?);
    assert_eq!(
        stage
            .attribute(unknown.append_path("Child")?.append_property("size")?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        None
    );
    Ok(())
}

/// An `AttributeQuery` built on a prototype descendant resolves on its first
/// read and stays resolved: the prototype is registered before the query is
/// answered, so there is no empty source to heal from (spec 11.3.3).
#[test]
fn query_heals_materialization() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;

    let proto = first_prototype(&stage)?;
    let q = stage.attribute_query(proto.append_path("Child")?.append_property("size")?)?;
    assert_eq!(q.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(5.0));

    // Composing the instance changes nothing: it resolves to the prototype the
    // query already read.
    assert_eq!(stage.prim("/A")?.prototype()?, Some(proto));
    assert_eq!(q.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(5.0));
    Ok(())
}

/// A property authored inside a variant selected on an instance is shared
/// content (the selection defines the prototype), so the instance resolves
/// it (spec 11.3.3). The prototype root reads no opinions; that the shared
/// index keeps the variant opinion is checked at the cache
/// (`root_keeps_variant_opinions`).
#[test]
fn prototype_root_keeps_variant_opinions() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_variant_root.usda"))?;

    assert_eq!(
        stage
            .attribute("/A.picked")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );

    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
    assert_eq!(
        stage
            .attribute(proto.append_property("picked")?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        None
    );
    Ok(())
}

/// A relationship/connection target authored at a prototype's root resolves
/// into each instance's namespace on the instances (spec 11.3.3 + 12.4). The
/// prototype root reads no opinions, so it has no targets; how a target is
/// named in the prototype is checked at the cache (`root_target_remap`).
#[test]
fn prototype_root_target_remap() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_root_target.usda"))?;

    // On the instances the targets stay in each instance's own namespace.
    assert_eq!(
        rel_targets(&stage, &sdf::path("/A.myrel")?)?,
        vec![sdf::path("/A/Target")?]
    );
    assert_eq!(
        connections(&stage, &sdf::path("/A.inputs:in")?)?,
        vec![sdf::path("/A.outputs:out")?]
    );
    assert_eq!(
        rel_targets(&stage, &sdf::path("/B.myrel")?)?,
        vec![sdf::path("/B/Target")?]
    );

    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
    assert!(rel_targets(&stage, &proto.append_property("myrel")?)?.is_empty());
    assert!(connections(&stage, &proto.append_property("inputs:in")?)?.is_empty());
    Ok(())
}

/// A prototype root is valid and keeps its children, but reads no opinions
/// (spec 11.3.3): C++ gives it the empty prim type info and reads it through
/// an empty prim index, and hard-codes it as a defined model group. Every
/// opinion in the fixture is authored on the referenced source, so each one
/// is shared content the source index composes and the root still drops.
#[test]
fn prototype_root_empty() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_root_empty.usda"))?;
    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
    let root = stage.prim(proto.clone())?;

    assert!(root.is_valid()?);
    assert_eq!(root.type_name()?, None);
    assert!(root.api_schemas()?.is_empty());
    assert!(root.property_names()?.is_empty());
    assert_eq!(root.specifier()?, Some(sdf::Specifier::Def));
    assert!(root.is_defined()?);
    assert!(root.is_model()?);
    assert!(root.is_group()?);
    assert!(!root.is_component()?);

    // Its properties: no declaration, value, samples, spec or target.
    let animated = root.attribute("animated");
    assert_eq!(animated.type_name()?, None);
    assert!(!animated.has_authored_value()?);
    assert!(!animated.resolve_info()?.has_authored_value());
    assert_eq!(animated.get::<vt::Value>()?, None);
    assert_eq!(animated.time_samples()?, None);
    assert!(!animated.might_be_time_varying()?);
    assert!(animated.property_stack()?.is_empty());
    let myrel = root.relationship("myrel");
    assert!(!myrel.has_authored_targets()?);
    assert!(myrel.targets()?.is_empty());
    assert!(myrel.property_stack()?.is_empty());
    let input = root.attribute("inputs:in");
    assert!(!input.has_authored_connections()?);
    assert!(input.connections()?.is_empty());

    // The prim itself: no stack, selection, arc or index.
    assert!(root.prim_stack()?.is_empty());
    assert!(root.variant_sets().selections()?.is_empty());
    assert!(!root.has_composition_arc()?);
    assert!(root.prim_index().graph()?.is_empty());
    assert_eq!(root.prim_index().child_names()?, (Vec::new(), Vec::new()));

    // The children still come from the source index, and compose normally.
    assert_eq!(child_names(&stage, proto.clone())?, vec!["Child".to_string()]);
    let child_path = proto.append_path("Child")?;
    let child = stage.prim(child_path.clone())?;
    assert_eq!(child.type_name()?.as_deref(), Some("Scope"));
    assert_eq!(child.attribute("size").get::<f64>()?, Some(3.0));
    assert!(child.is_defined()?);

    // Forwarding does not follow the root's hidden relationship: C++ finds no
    // relationship there, so the target stays as the path it names. Through
    // the instance, the same chain forwards to the root's target.
    let to_root = child_path.append_property("toRoot")?;
    assert_eq!(fwd_targets(&stage, &to_root)?, vec![proto.append_property("myrel")?]);
    assert_eq!(
        fwd_targets(&stage, &sdf::path("/A/Child.toRoot")?)?,
        vec![sdf::path("/A/Child")?]
    );
    Ok(())
}

/// A prototype root is active and loaded whatever its source index says, as
/// C++ `Usd_PrimData` sets it (spec 11.3.3). The instance overrides a
/// referenced `active = false`, and that override is instance-local, so the
/// source index reads `false`; the prototype and its child are still there.
#[test]
fn prototype_root_active() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_inactive_source.usda"))?;
    assert!(stage.prim("/A")?.is_active()?);
    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
    let root = stage.prim(proto.clone())?;

    assert!(root.is_active()?);
    assert!(root.is_loaded()?);
    assert_eq!(child_names(&stage, proto.clone())?, vec!["Child".to_string()]);
    let child = stage.prim(proto.append_path("Child")?)?;
    assert!(child.is_active()?);
    assert_eq!(child.attribute("size").get::<f64>()?, Some(3.0));
    Ok(())
}

/// Traversal reads a prim's inherited status from its parent's, and visits
/// exactly the prims whose own full status matches, in the same order: over
/// inactive, `over` and `class` branches, an instance, deep nesting, and
/// payloads with and without load rules, under the default predicates and
/// ones consulting a single inherited bit.
#[test]
fn traversal_matches_prim_status() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("payload.usda"),
        "#usda 1.0\ndef \"P\"\n{\n    def \"Inside\"\n    {\n        def \"More\"\n        {\n        }\n    }\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "World"
{
    def "Active"
    {
        def "Leaf"
        {
        }
    }
    def "Off" (
        active = false
    )
    {
        def "Leaf"
        {
        }
    }
    over "Over"
    {
        def "Leaf"
        {
        }
    }
    class "Class"
    {
        def "Leaf"
        {
        }
    }
    def "Loaded" (
        payload = @./payload.usda@</P>
    )
    {
    }
    def "Unloaded" (
        payload = @./payload.usda@</P>
    )
    {
    }
    def "Inst" (
        instanceable = true
        references = </World/Active>
    )
    {
    }
    def "Deep"
    {
        over "A"
        {
            def "B"
            {
            }
        }
        def "C"
        {
            class "D"
            {
                def "E"
                {
                }
            }
        }
    }
}
"#,
    )?;
    let root = root.to_str().expect("utf-8 temp path");
    for load in [InitialLoadSet::LoadAll, InitialLoadSet::LoadNone] {
        let stage = Stage::builder().load(load).open(root)?;
        stage.prim("/World/Loaded")?.load(LoadPolicy::WithDescendants);
        let mut all = Vec::new();
        stage.traverse(PrimPredicate::ALL, |path| all.push(path.clone()))?;
        let predicates = [
            PrimPredicate::DEFAULT,
            PrimPredicate::DEFAULT_PROXIES,
            PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::empty()),
            PrimPredicate::new(PrimStatus::LOADED, PrimStatus::empty()),
            PrimPredicate::new(PrimStatus::DEFINED, PrimStatus::empty()),
            PrimPredicate::new(PrimStatus::empty(), PrimStatus::ABSTRACT),
        ];
        for predicate in predicates {
            let mut expected = Vec::new();
            let mut instances: Vec<sdf::Path> = Vec::new();
            for path in &all {
                let below_instance = instances
                    .iter()
                    .any(|instance| path.has_prefix(instance) && path != instance);
                let status = stage.prim_status(path.clone())?;
                if status.contains(PrimStatus::INSTANCE) {
                    instances.push(path.clone());
                }
                if predicate.matches(status) && (predicate == PrimPredicate::DEFAULT_PROXIES || !below_instance) {
                    expected.push(path.clone());
                }
            }
            let mut visited = Vec::new();
            stage.traverse(predicate, |path| visited.push(path.clone()))?;
            assert_eq!(visited, expected, "{load:?} {predicate:?}");
            assert!(visited.len() > 5);
        }
    }
    Ok(())
}

/// A prim sorts its properties into attributes and relationships by their
/// composed spec, and a prototype root, which reads no opinions, has neither.
#[test]
fn properties_by_spec_type() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Source"
{
    double size = 1
    rel target = </Source>
}

def "A" (
    instanceable = true
    references = </Source>
)
{
}
"#,
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let source = stage.prim("/Source")?;
    let attributes: Vec<String> = source
        .attributes()?
        .iter()
        .map(|attribute| attribute.name().to_owned())
        .collect();
    assert_eq!(attributes, ["size"]);
    let relationships: Vec<String> = source
        .relationships()?
        .iter()
        .map(|rel| rel.name().to_owned())
        .collect();
    assert_eq!(relationships, ["target"]);

    let prototype = stage.prim(stage.prim("/A")?.prototype()?.expect("A is an instance"))?;
    assert!(prototype.attributes()?.is_empty());
    assert!(prototype.relationships()?.is_empty());
    Ok(())
}

/// The defined and abstract bits a prim status reads from one ancestor walk
/// agree with `is_defined` and `is_abstract` asked one at a time, across
/// `def`, `over` and `class` chains and an instance's prototype.
#[test]
fn status_bits_match_queries() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
class "Class"
{
    def "Child"
    {
        over "Over"
        {
        }
    }
}

over "Over"
{
    def "Child"
    {
    }
}

def "World"
{
    class "Nested"
    {
        def "Leaf"
        {
        }
    }
}

def "A" (
    instanceable = true
    references = </Class>
)
{
}
"#,
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let mut paths = Vec::new();
    stage.traverse(PrimPredicate::ALL, |path| paths.push(path.clone()))?;
    for prototype in stage.prototypes()? {
        paths.push(prototype.append_path("Child")?);
        paths.push(prototype);
    }
    assert!(paths.len() > 10);
    for path in paths {
        let prim = stage.prim(path.clone())?;
        let status = stage.prim_status(path.clone())?;
        assert_eq!(status.contains(PrimStatus::DEFINED), prim.is_defined()?, "{path}");
        assert_eq!(status.contains(PrimStatus::ABSTRACT), prim.is_abstract()?, "{path}");
    }
    Ok(())
}

/// A prototype root is defined and not abstract whatever its source authors,
/// as C++ `Usd_PrimData` sets it, and its children inherit that (spec
/// 11.3.3).
#[test]
fn prototype_root_defined() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for specifier in ["over", "class"] {
        let root = dir.path().join(format!("{specifier}.usda"));
        fs::write(
            &root,
            format!(
                r#"#usda 1.0
{specifier} "Source"
{{
    def Scope "Child"
    {{
    }}
}}

def "A" (
    instanceable = true
    references = </Source>
)
{{
}}
"#
            ),
        )?;
        let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
        let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
        let root = stage.prim(proto.clone())?;

        assert_eq!(root.specifier()?, Some(sdf::Specifier::Def), "{specifier}");
        assert!(root.is_defined()?, "{specifier}");
        assert!(!root.is_abstract()?, "{specifier}");
        let child = stage.prim(proto.append_path("Child")?)?;
        assert!(child.is_defined()?, "{specifier}");
        assert!(!child.is_abstract()?, "{specifier}");
    }
    Ok(())
}

/// A prototype root is a model group, so a `component` under it is a model
/// whatever the root's source authors (C++ `Usd_PrimData` consults a prim's
/// kind only under a group parent).
#[test]
fn prototype_child_model() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def Scope "Source"
{
    def Scope "Child" (
        kind = "component"
    )
    {
    }
}

def Scope "A" (
    instanceable = true
    references = </Source>
)
{
}
"#,
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");

    let child = stage.prim(proto.append_path("Child")?)?;
    assert!(child.is_model()?);
    assert!(child.is_component()?);
    // The proxy answers as that prim does, though the instance above it
    // authors no kind and is no model itself.
    let proxy = stage.prim("/A/Child")?;
    assert!(proxy.is_instance_proxy()?);
    assert!(proxy.is_model()? && proxy.is_component()?);
    assert_eq!(model_flags(&stage, "/A")?, NOT_MODEL);
    Ok(())
}

/// A proxy under a nested instance answers as the prim in the nested
/// prototype, whose root is a group, whatever the instances above it author.
/// `ModelAPI::is_kind` and the `model` status bit follow.
#[test]
fn proxy_model_from_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def Scope "Inner"
{
    def Scope "Leaf" (
        kind = "prop"
    )
    {
        def Scope "Part" (
            kind = "prop"
        )
        {
        }
    }
}

def Scope "Source"
{
    def Scope "Squad" (
        kind = "chargroup"
    )
    {
    }

    def Scope "Nest" (
        instanceable = true
        references = </Inner>
    )
    {
    }
}

def Scope "A" (
    instanceable = true
    kind = "site_root"
    references = </Source>
)
{
}
"#,
    )?;
    let stage = Stage::builder()
        .schema_registry(custom_kinds_registry()?)
        .open(root.to_str().expect("utf-8 temp path"))?;

    // The instance is classified as any prim is: by its own kind and place.
    assert_eq!(model_flags(&stage, "/A")?, NOT_MODEL);
    // Its proxies are classified in the prototype, under a root that is a
    // group.
    assert_eq!(model_flags(&stage, "/A/Squad")?, GROUP);
    // The nested instance authors no kind, so it is no model, and its own
    // proxies answer from the nested prototype.
    assert!(stage.prim("/A/Nest")?.is_instance_proxy()?);
    assert_eq!(model_flags(&stage, "/A/Nest")?, NOT_MODEL);
    assert_eq!(model_flags(&stage, "/A/Nest/Leaf")?, COMPONENT);
    // A component holds no model, in a prototype as anywhere.
    assert_eq!(model_flags(&stage, "/A/Nest/Leaf/Part")?, NOT_MODEL);
    // The source the instances reference is ordinary namespace.
    assert_eq!(model_flags(&stage, "/Inner/Leaf")?, NOT_MODEL);

    let leaf = usd::ModelAPI::from_prim_unchecked(stage.prim("/A/Nest/Leaf")?);
    assert!(leaf.is_kind("component", usd::KindValidation::ModelHierarchy)?);
    assert!(leaf.is_kind("prop", usd::KindValidation::ModelHierarchy)?);
    let part = usd::ModelAPI::from_prim_unchecked(stage.prim("/A/Nest/Leaf/Part")?);
    assert!(!part.is_kind("prop", usd::KindValidation::ModelHierarchy)?);
    assert!(part.is_kind("prop", usd::KindValidation::None)?);

    assert!(stage.prim_status("/A/Nest/Leaf")?.contains(PrimStatus::MODEL));
    assert!(!stage.prim_status("/A/Nest")?.contains(PrimStatus::MODEL));
    Ok(())
}

/// A prim the population mask excludes answers no composition arcs, without
/// composing it or loading the layer it references.
#[test]
fn masked_arc_unloaded() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let referenced = dir.path().join("ref.usda");
    fs::write(&referenced, "#usda 1.0\ndef Scope \"Ref\"\n{\n}\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def Scope "Masked" (
    references = @./ref.usda@</Ref>
)
{
}

def Scope "Kept"
{
}
"#,
    )?;
    let root = root.to_str().expect("utf-8 temp path");
    let loads_ref = |stage: &Stage| {
        stage
            .layer_identifiers()
            .iter()
            .any(|id| FsPath::new(id).ends_with("ref.usda"))
    };

    let stage = Stage::builder().mask(StagePopulationMask::new(["/Kept"])?).open(root)?;
    assert!(!stage.prim("/Masked")?.has_composition_arc()?);
    assert!(!loads_ref(&stage), "ref.usda is not loaded");

    // Unmasked, the same prim reports its reference.
    let stage = Stage::open(root)?;
    assert!(stage.prim("/Masked")?.has_composition_arc()?);
    assert!(loads_ref(&stage), "ref.usda is loaded");
    Ok(())
}

/// The resolved variant selection is part of the instancing key: instances
/// of one reference share a prototype iff their selections match (spec
/// 11.3.3). /A and /C select `x` and share; /B selects `y` and is distinct.
#[test]
fn variant_selection_keys_prototype() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_variant_distinct.usda"))?;

    let proto = |p: &str| -> Result<sdf::Path> {
        Ok(stage
            .prim(p)?
            .prototype()?
            .unwrap_or_else(|| panic!("{p} is not an instance")))
    };

    // Same selection (`x`) shares one prototype; the other selection (`y`)
    // gets a distinct one.
    assert_eq!(proto("/A")?, proto("/C")?);
    assert_ne!(proto("/A")?, proto("/B")?);

    // Each prototype resolves its own variant content.
    assert_eq!(
        stage
            .attribute("/A.picked")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0))
    );
    assert_eq!(
        stage
            .attribute("/B.picked")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(2.0))
    );
    assert_eq!(
        stage
            .attribute("/C.picked")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0))
    );
    Ok(())
}

/// A relationship authored inside an instance's variant translates into the
/// shared prototype namespace (spec 11.3.3): the relative target anchors at
/// the variant-qualified site (`/A{v=x}Geom`), and translation strips the
/// selection and re-anchors onto `/__Prototype_N`.
#[test]
fn variant_rel_in_prototype() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_variant_rel.usda"))?;
    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");

    let rig = proto.append_path("Rig")?;
    assert_eq!(
        stage.relationship(rig.append_property("wires")?)?.targets()?,
        vec![proto.append_path("Geom")?],
        "the variant-authored target lands in the prototype namespace"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "no target drops: {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// The #129 matrix: a `prototypes` relationship inside content reached
/// through a payload keeps its target when a variant selection wraps that
/// payload — with and without instancing.
#[test]
fn rel_through_variant_payload() -> Result<()> {
    for variant in [false, true] {
        for instanceable in [false, true] {
            let dir = tempfile::tempdir()?;
            fs::write(
                dir.path().join("bundle.usda"),
                r#"#usda 1.0
( defaultPrim = "bundle" )
def Xform "bundle"
{
    def PointInstancer "instancer"
    {
        rel prototypes = [ </bundle/instancer/Proto1> ]

        def Xform "Proto1"
        {
        }
    }
}
"#,
            )?;
            let geometry = r#"def Xform "geometry" (
                prepend payload = @./bundle.usda@</bundle>
            )
            {
            }"#;
            let content = if variant {
                format!(
                    r#"#usda 1.0
( defaultPrim = "C" )
def Xform "C" (
    variants = {{
        string element = "v1"
    }}
    prepend variantSets = "element"
)
{{
    variantSet "element" = {{
        "v1" {{
            {geometry}
        }}
    }}
}}
"#
                )
            } else {
                format!(
                    r#"#usda 1.0
( defaultPrim = "C" )
def Xform "C"
{{
    {geometry}
}}
"#
                )
            };
            fs::write(dir.path().join("content.usda"), content)?;
            let inst = if instanceable {
                "instanceable = true\n        "
            } else {
                ""
            };
            fs::write(
                dir.path().join("outer.usda"),
                format!(
                    r#"#usda 1.0
( defaultPrim = "Root" )
def Xform "Root"
{{
    def Xform "Inst" (
        {inst}payload = @./content.usda@</C>
    )
    {{
    }}
}}
"#
                ),
            )?;

            let stage = Stage::builder()
                .load(InitialLoadSet::LoadAll)
                .open(dir.path().join("outer.usda").to_str().unwrap())?;
            let base = if instanceable {
                stage
                    .prim("/Root/Inst")?
                    .prototype()?
                    .expect("instance resolves a prototype")
            } else {
                sdf::path("/Root/Inst")?
            };
            let instancer = base.append_path("geometry")?.append_path("instancer")?;
            assert_eq!(
                stage
                    .relationship(instancer.append_property("prototypes")?)?
                    .targets()?,
                vec![instancer.append_path("Proto1")?],
                "variant={variant} instanceable={instanceable}"
            );
            assert!(
                stage.composition_errors().is_empty(),
                "variant={variant} instanceable={instanceable}: {:?}",
                stage.composition_errors()
            );
        }
    }
    Ok(())
}

/// A prototype is populated when at least one of its instances is in the
/// population mask (spec 11.3.3): the synthetic `/__Prototype_N` namespace is
/// never named in a user mask, yet its shared content stays readable through
/// the masked instance.
#[test]
fn prototype_visible_under_mask() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/A"])?)
        .open(fixture_path("instancing_shared.usda"))?;

    // /A is in the mask and is an instance; its prototype is reachable.
    assert!(stage.prim("/A")?.is_instance()?);
    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");

    // The prototype's shared content is readable even though /__Prototype_N
    // is never named in the mask, because instance /A is.
    let child = proto.append_path("Child")?;
    assert!(stage.prim(child.clone())?.is_valid()?);
    assert_eq!(
        stage
            .attribute(child.append_property("size")?)?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );

    // A prototype with no masked instance stays hidden: /B (and so the
    // prototype it would otherwise expose) is outside the mask.
    assert!(!stage.mask().includes(&sdf::path("/B")?));
    Ok(())
}

/// A prototype's namespace can contain a nested instance: that nested prim
/// is itself an instance and mints its own prototype, and a prim beneath it
/// is an instance proxy of the nested prototype rather than plain prototype
/// content (spec 11.3.3).
#[test]
fn nested_instance_in_prototype() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_nested_in_prototype.usda"))?;

    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");

    // The proxy chain through the instance namespace resolves the nested
    // value (/A/Nested is itself an instance).
    assert!(stage.prim("/A/Nested")?.is_instance()?);
    assert_eq!(
        stage
            .attribute("/A/Nested/Leaf.v")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(3.0))
    );

    // Inside the prototype namespace, the nested prim is an instance and
    // mints its own, distinct prototype.
    let nested = stage.prim(proto.append_path("Nested")?)?;
    assert!(nested.is_instance()?);
    let nested_proto = nested.prototype()?.expect("nested prim is an instance");
    assert_ne!(nested_proto, proto);

    // A prim beneath the nested instance (inside the prototype namespace) is
    // an instance proxy of the nested prototype — previously this was
    // reported as plain prototype content.
    let leaf = stage.prim(proto.append_path("Nested")?.append_path("Leaf")?)?;
    assert!(leaf.is_instance_proxy()?);
    let in_proto = leaf.prim_in_prototype()?.expect("Leaf is an instance proxy");
    assert_eq!(in_proto.path(), &nested_proto.append_path("Leaf")?);
    Ok(())
}

/// An instance's descendant is an instance proxy that maps to a prim in the
/// shared prototype; the instance root and non-instanced prims are not
/// proxies (spec 11.3.3).
#[test]
fn instance_proxy_api() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_shared.usda"))?;

    assert!(!stage.prim("/A")?.is_instance_proxy()?);
    assert!(stage.prim("/A/Child")?.is_instance_proxy()?);

    let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");
    let in_proto = stage
        .prim("/A/Child")?
        .prim_in_prototype()?
        .expect("Child is an instance proxy");
    assert_eq!(in_proto.path(), &proto.append_path("Child")?);
    assert!(in_proto.is_in_prototype()?);

    // A prim in the prototype namespace is in a prototype, not a proxy.
    assert!(!in_proto.is_instance_proxy()?);

    // A nonexistent path under an instance is not a proxy, and has no prim in
    // the prototype.
    assert!(!stage.prim("/A/Missing")?.is_instance_proxy()?);
    assert!(stage.prim("/A/Missing")?.prim_in_prototype()?.is_none());
    Ok(())
}

/// Local opinions on an instance's descendants are discarded; values come
/// from the arc (spec 11.3.3).
#[test]
fn instance_descendant_ignores_local_override() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing.usda"))?;

    // Instance: the local `over Child { size = 999 }` is ignored.
    assert_eq!(
        stage
            .attribute("/Instance/Child.size")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0))
    );

    // Non-instance: the local override wins as usual.
    assert_eq!(
        stage
            .attribute("/NonInstance/Child.size")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(999.0))
    );
    Ok(())
}

#[test]
fn instance_descendant_ignores_local_arc() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_local_arc.usda"))?;

    // The local `over Child (references = </Other/Child>)` carries its own
    // arc; both the local opinion and the node that arc spawns are
    // discarded, so the value comes from the prototype, not /Other/Child.
    assert_eq!(
        stage
            .attribute("/A/Child.v")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(1.0))
    );
    Ok(())
}

#[test]
fn model_hierarchy() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    assert_eq!(stage.prim("/World")?.kind()?.as_deref(), Some("assembly"));
    assert!(stage.prim("/World")?.is_model()?);
    assert!(stage.prim("/World")?.is_group()?);

    assert!(stage.prim("/World/Group")?.is_model()?);
    assert!(stage.prim("/World/Group")?.is_group()?);
    assert!(stage.prim("/World/Group/Component")?.is_model()?);
    assert!(stage.prim("/World/Group/Component")?.is_component()?);

    assert!(!stage.prim("/World/Group/Subcomponent")?.is_model()?);
    assert!(stage.prim("/World/Group/Subcomponent")?.is_subcomponent()?);

    assert_eq!(
        stage
            .prim("/World/InvalidComponentParent/Component")?
            .kind()?
            .as_deref(),
        Some("component")
    );
    assert!(!stage.prim("/World/InvalidComponentParent/Component")?.is_model()?);
    assert!(!stage.prim("/World/InvalidComponentParent/Component")?.is_component()?);
    Ok(())
}

/// The three model-hierarchy answers for the prim at `path`.
fn model_flags(stage: &Stage, path: &str) -> Result<(bool, bool, bool)> {
    let prim = stage.prim(path)?;
    Ok((prim.is_model()?, prim.is_group()?, prim.is_component()?))
}

/// A registry declaring the kinds `fixtures/custom_kinds.usda` authors.
fn custom_kinds_registry() -> Result<Arc<usd::SchemaRegistry>> {
    static SITE: &usd::SchemaFamily<'_> = &usd::SchemaFamily::new("site", &[]).kinds(&[
        kind::Decl::new("chargroup").base("assembly"),
        kind::Decl::new("prop").base("component"),
        kind::Decl::new("rig").base("model"),
        kind::Decl::new("rivet").base("subcomponent"),
        kind::Decl::new("site_root"),
    ]);
    Ok(usd::SchemaRegistry::builder().register(SITE).build()?)
}

fn open_custom_kinds() -> Result<Stage> {
    Stage::builder()
        .schema_registry(custom_kinds_registry()?)
        .open("fixtures/custom_kinds.usda")
}

const MODEL: (bool, bool, bool) = (true, false, false);
const GROUP: (bool, bool, bool) = (true, true, false);
const COMPONENT: (bool, bool, bool) = (true, false, true);
const NOT_MODEL: (bool, bool, bool) = (false, false, false);

/// The pseudo-root is a model group, and `kind = "model"` under a group is a
/// model that is neither a group nor a component (C++
/// `Usd_PrimData::_ComposeAndCacheFlags`).
#[test]
fn model_root_and_base() -> Result<()> {
    let stage = Stage::open("fixtures/custom_kinds.usda")?;
    assert_eq!(model_flags(&stage, "/")?, GROUP);
    assert_eq!(model_flags(&stage, "/BuiltIn")?, GROUP);
    assert_eq!(model_flags(&stage, "/BuiltIn/Leaf")?, COMPONENT);
    assert_eq!(model_flags(&stage, "/BuiltIn/Abstract")?, MODEL);
    Ok(())
}

#[test]
fn model_custom_kinds() -> Result<()> {
    let stage = open_custom_kinds()?;

    // A kind derived from `assembly` is a group, so its children are models.
    assert_eq!(model_flags(&stage, "/Show")?, GROUP);
    assert_eq!(model_flags(&stage, "/Show/Hero")?, COMPONENT);
    assert_eq!(model_flags(&stage, "/Show/Squad")?, GROUP);
    assert_eq!(model_flags(&stage, "/Show/Squad/Unit")?, COMPONENT);
    // One derived from `model` itself is a model and nothing more.
    assert_eq!(model_flags(&stage, "/Show/Rig")?, MODEL);

    // A root kind is no model, and nothing under it is one.
    assert_eq!(model_flags(&stage, "/Show/Marker")?, NOT_MODEL);
    assert_eq!(model_flags(&stage, "/Show/Marker/Prop")?, NOT_MODEL);

    // A kind derived from `subcomponent` is one wherever it sits.
    let rivet = stage.prim("/Show/Hero/Rivet")?;
    assert!(rivet.is_subcomponent()? && !rivet.is_model()?);
    assert!(!stage.prim("/Show/Hero")?.is_subcomponent()?);
    Ok(())
}

#[test]
fn model_custom_kind_instance() -> Result<()> {
    let stage = open_custom_kinds()?;
    let proto = stage.prim("/Show/Crowd")?.prototype()?.expect("Crowd is an instance");
    assert_eq!(model_flags(&stage, proto.as_str())?, GROUP);

    let member = proto.append_path("Member")?;
    assert_eq!(model_flags(&stage, member.as_str())?, COMPONENT);
    // The instance is a group by its own kind, the referenced `chargroup`,
    // and the proxy answers as the prototype's prim.
    assert_eq!(model_flags(&stage, "/Show/Crowd")?, GROUP);
    assert_eq!(model_flags(&stage, "/Show/Crowd/Member")?, COMPONENT);
    Ok(())
}

/// Without the declarations, every answer that rests on one is `false`. What
/// rests on none keeps its answer: the pseudo-root, a prototype root, and the
/// built-in kinds under a built-in group.
#[test]
fn model_kinds_undeclared() -> Result<()> {
    let stage = Stage::open("fixtures/custom_kinds.usda")?;
    for path in [
        "/Show",
        "/Show/Hero",
        "/Show/Rig",
        "/Show/Marker",
        "/Show/Marker/Prop",
        "/Show/Squad",
        "/Show/Squad/Unit",
        "/Show/Crowd",
        "/Show/Crowd/Member",
    ] {
        assert_eq!(model_flags(&stage, path)?, NOT_MODEL, "{path}");
    }
    assert!(!stage.prim("/Show/Hero/Rivet")?.is_subcomponent()?);

    assert_eq!(model_flags(&stage, "/")?, GROUP);
    assert_eq!(model_flags(&stage, "/BuiltIn/Leaf")?, COMPONENT);
    let proto = stage.prim("/Show/Crowd")?.prototype()?.expect("Crowd is an instance");
    assert_eq!(model_flags(&stage, proto.as_str())?, GROUP);
    let member = proto.append_path("Member")?;
    assert_eq!(model_flags(&stage, member.as_str())?, NOT_MODEL);
    Ok(())
}

/// An ancestor's `kind` is read live: a descendant leaves the model hierarchy
/// when the ancestor stops being a group and rejoins it when it is one again.
#[test]
fn model_follows_kind_edit() -> Result<()> {
    let stage = open_custom_kinds()?;
    assert_eq!(model_flags(&stage, "/Show/Hero")?, COMPONENT);
    assert_eq!(model_flags(&stage, "/Show/Squad")?, GROUP);

    stage.prim("/Show")?.set_kind("site_root")?;
    assert_eq!(model_flags(&stage, "/Show")?, NOT_MODEL);
    assert_eq!(model_flags(&stage, "/Show/Hero")?, NOT_MODEL);
    assert_eq!(model_flags(&stage, "/Show/Squad")?, NOT_MODEL);
    assert_eq!(model_flags(&stage, "/Show/Squad/Unit")?, NOT_MODEL);

    stage.prim("/Show")?.set_kind("chargroup")?;
    assert_eq!(model_flags(&stage, "/Show")?, GROUP);
    assert_eq!(model_flags(&stage, "/Show/Hero")?, COMPONENT);
    assert_eq!(model_flags(&stage, "/Show/Squad")?, GROUP);
    assert_eq!(model_flags(&stage, "/Show/Squad/Unit")?, COMPONENT);
    Ok(())
}

/// Two stages over one file, open together, each answer by their own
/// registry.
#[test]
fn model_kinds_per_stage() -> Result<()> {
    let declared = open_custom_kinds()?;
    let plain = Stage::open("fixtures/custom_kinds.usda")?;
    for _ in 0..2 {
        assert_eq!(model_flags(&declared, "/Show/Hero")?, COMPONENT);
        assert_eq!(model_flags(&plain, "/Show/Hero")?, NOT_MODEL);
        assert_eq!(model_flags(&declared, "/Show")?, GROUP);
        assert_eq!(model_flags(&plain, "/Show")?, NOT_MODEL);
    }
    Ok(())
}

#[test]
fn prim_status_bits() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    assert_eq!(
        stage.prim_status("/World/ClassParent/Child")?,
        PrimStatus::ACTIVE | PrimStatus::LOADED | PrimStatus::DEFINED | PrimStatus::ABSTRACT
    );

    assert_eq!(
        stage.prim_status("/World/Instance")?,
        PrimStatus::ACTIVE | PrimStatus::LOADED | PrimStatus::DEFINED | PrimStatus::INSTANCE
    );
    Ok(())
}

#[test]
fn traverse_default() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::DEFAULT, |p| prims.push(p.as_str().to_string()))?;

    assert!(prims.contains(&"/World".to_string()));
    assert!(prims.contains(&"/World/ActiveParent".to_string()));
    assert!(prims.contains(&"/World/ActiveParent/Child".to_string()));
    assert!(prims.contains(&"/World/Instance".to_string()));

    assert!(!prims.contains(&"/World/InactiveParent".to_string()));
    assert!(!prims.contains(&"/World/InactiveParent/Child".to_string()));
    assert!(!prims.contains(&"/World/OverOnly".to_string()));
    assert!(!prims.contains(&"/World/OverParent".to_string()));
    assert!(!prims.contains(&"/World/OverParent/Child".to_string()));
    assert!(!prims.contains(&"/World/ClassParent".to_string()));
    assert!(!prims.contains(&"/World/ClassParent/Child".to_string()));
    Ok(())
}

#[test]
fn traverse_all_predicate() -> Result<()> {
    let stage = open_stage_queries_fixture()?;

    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::ALL, |p| prims.push(p.as_str().to_string()))?;

    assert!(prims.contains(&"/World/InactiveParent".to_string()));
    assert!(!prims.contains(&"/World/InactiveParent/Child".to_string()));
    assert!(prims.contains(&"/World/OverOnly".to_string()));
    assert!(prims.contains(&"/World/OverParent/Child".to_string()));
    assert!(prims.contains(&"/World/ClassParent".to_string()));
    assert!(prims.contains(&"/World/ClassParent/Child".to_string()));
    Ok(())
}

#[test]
fn custom_predicate() -> Result<()> {
    let stage = open_stage_queries_fixture()?;
    let predicate = PrimPredicate::new(PrimStatus::ACTIVE | PrimStatus::DEFINED, PrimStatus::empty());

    let mut prims = Vec::new();
    stage.traverse(predicate, |p| prims.push(p.as_str().to_string()))?;

    assert!(prims.contains(&"/World/ClassParent".to_string()));
    assert!(prims.contains(&"/World/ClassParent/Child".to_string()));
    assert!(!prims.contains(&"/World/InactiveParent".to_string()));
    assert!(!prims.contains(&"/World/OverOnly".to_string()));
    Ok(())
}

// --- Stage-tier authoring ---

/// Author `value` as the raw `field` of `attr`'s spec on the root layer, the
/// edit target of every stage here. The attribute setters refuse the value
/// fields, so a whole-field `timeSamples` block, an empty sample map, or a
/// malformed field is authored the way a text layer would carry it.
fn author_raw_field(attr: &usd::Attribute, field: &str, value: vt::Value) -> Result<()> {
    let stage = attr.stage();
    stage.root_layer().edit(|e| {
        e.attribute_mut(attr.path())?
            .expect("the attribute spec is on the root layer")
            .set(field, value);
        Ok(())
    })?;
    Ok(())
}

fn in_memory_stage() -> Result<Stage> {
    Stage::builder().in_memory("anon.usda")
}

/// A created stage anchors the arcs it authors at its root layer's file and
/// saves the scene back there (C++ `UsdStage::CreateNew`).
#[test]
fn create_and_save() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("sphere.usda"), "#usda 1.0\ndef Sphere \"Ball\" {}\n")?;
    let path = dir.path().join("scene.usda");
    let path = path.to_str().expect("utf-8 path");

    let stage = Stage::create(path)?;
    let prim = stage.define_prim("/World")?;
    prim.references().add(sdf::Reference {
        asset_path: "./sphere.usda".to_owned(),
        prim_path: sdf::path("/Ball")?,
        ..Default::default()
    })?;
    assert_eq!(
        prim.type_name()?.as_deref(),
        Some("Sphere"),
        "the reference composes before a save"
    );
    stage.root_layer().save()?;

    let reopened = Stage::open(path)?;
    assert_eq!(reopened.prim("/World")?.type_name()?.as_deref(), Some("Sphere"));
    Ok(())
}

#[test]
fn author_default_prim() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.set_default_prim("World")?;
    stage.define_prim("/World")?.set_type_name("Xform")?;
    assert_eq!(stage.default_prim().as_deref(), Some("World"));
    Ok(())
}

#[test]
fn default_prim_rejects_non_prim() -> Result<()> {
    let stage = in_memory_stage()?;
    for name in ["World.attr", "/", ""] {
        let err = stage.set_default_prim(name).unwrap_err();
        assert!(
            matches!(err, StageAuthoringError::Layer(sdf::AuthoringError::InvalidPath { .. })),
            "{name} names no prim"
        );
    }
    // An absolute spelling is accepted: it is how C++ writes a nested default
    // prim, so rejecting it would make a C++-authored value unwritable here.
    stage.set_default_prim("/World/Char")?;
    assert_eq!(stage.default_prim().as_deref(), Some("/World/Char"));
    Ok(())
}

/// Modern OpenUSD allows nested `defaultPrim` values like `"World/Char"`.
/// The write contract must match what the read path will accept.
#[test]
fn default_prim_accepts_nested() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.set_default_prim("World/Mesh")?;
    assert_eq!(stage.default_prim().as_deref(), Some("World/Mesh"));
    Ok(())
}

/// A stage opened from a file is editable — every backend implements the
/// field-level write API — so authoring into its root layer succeeds.
#[test]
fn file_loaded_stage_is_editable() -> Result<()> {
    let stage = Stage::open(composition_path("subLayer/sublayer_same_folder.usda"))?;
    stage.define_prim("/X")?;
    stage.set_default_prim("World")?;
    assert_eq!(stage.default_prim().as_deref(), Some("World"));
    Ok(())
}

#[test]
fn edit_target_out_of_range() -> Result<()> {
    let stage = in_memory_stage()?;
    let err = stage
        .set_edit_target(EditTarget::for_layer("missing-layer"))
        .unwrap_err();
    assert!(matches!(err, StageAuthoringError::LayerNotFound { .. }));
    Ok(())
}

/// A local edit target maps scene paths to themselves, so authoring is
/// unchanged from the bare-`layer_index` behavior.
#[test]
fn edit_target_local_is_identity() -> Result<()> {
    let target = EditTarget::for_layer("test");
    let path = sdf::path("/A/B")?;
    assert_eq!(target.map_to_spec_path(&path), Some(path));
    Ok(())
}

/// A variant edit target rewrites scene paths into the `{set=sel}`
/// namespace; paths outside the variant prim map to themselves.
#[test]
fn variant_target_maps_selection() -> Result<()> {
    let target = EditTarget::for_local_direct_variant("test", sdf::path("/Prim{set=sel}")?)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/Prim/child")?),
        Some(sdf::path("/Prim{set=sel}child")?)
    );
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/Prim.attr")?),
        Some(sdf::path("/Prim{set=sel}.attr")?)
    );
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/Other")?),
        Some(sdf::path("/Other")?)
    );
    Ok(())
}

/// A bad target is rejected at `edit_context`, leaving the current target
/// unchanged.
#[test]
fn edit_context_rejects_bad_target() -> Result<()> {
    let stage = in_memory_stage()?;
    let before = stage.edit_target().layer_identifier().to_string();
    let result = stage.edit_context(EditTarget::for_layer("missing-layer"));
    assert!(matches!(result, Err(StageAuthoringError::LayerNotFound { .. })));
    assert_eq!(stage.edit_target().layer_identifier(), before);
    Ok(())
}

/// Defining the variant-owning prim itself through a variant target writes
/// the variant spec `/Prim{set=sel}` its path maps to, as C++ `DefinePrim`
/// does through `SdfCreatePrimInLayer`.
#[test]
fn define_prim_at_variant_leaf() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.edit_target().layer_identifier().to_string();
    stage.define_prim("/Prim")?;
    stage.set_edit_target(EditTarget::for_local_direct_variant(
        root,
        sdf::path("/Prim{set=sel}")?,
    )?)?;
    // `/Prim` is defined already; a new type makes the define write.
    stage.define_typed_prim("/Prim", "Scope")?;
    let layer = stage.root_layer();
    let variant = layer.prim("/Prim{set=sel}")?.expect("the variant spec");
    assert_eq!(variant.type_name()?.as_deref(), Some("Scope"));
    assert_eq!(variant.specifier()?, sdf::Specifier::Def);
    Ok(())
}

/// In-memory stage with `/Prim` inheriting a local class `/_Class`, so the
/// inherit arc's source layer is the writable root.
fn inherit_stage() -> Result<Stage> {
    let stage = in_memory_stage()?;
    stage.define_prim("/_Class")?;
    stage.define_prim("/Prim")?.set_metadata(
        sdf::FieldKey::InheritPaths.as_str(),
        vt::Value::PathListOp(sdf::PathListOp::prepended([sdf::path("/_Class")?])),
    )?;
    Ok(stage)
}

/// An arc target on a reference captures the referenced layer and maps composed
/// paths down into its namespace.
#[test]
fn edit_target_for_reference_node() -> Result<()> {
    let stage = Stage::open(fixture_path("ref_external.usda"))?;
    let target = stage.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
    assert!(target.layer_identifier().ends_with("ref_target.usda"));
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/World/MyPrim/Child")?),
        Some(sdf::path("/Source/Child")?)
    );
    Ok(())
}

/// An inherit arc target captures the class-owning layer and maps the composed
/// path to the class path.
#[test]
fn edit_target_for_inherit_node() -> Result<()> {
    let stage = inherit_stage()?;
    let target = stage.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Inherit)?;
    assert_eq!(target.layer_identifier(), stage.root_layer().identifier());
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/Prim/Child")?),
        Some(sdf::path("/_Class/Child")?)
    );
    Ok(())
}

/// A prim with no arc of the requested kind has no arc target.
#[test]
fn edit_target_no_matching_arc() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Prim")?;
    assert!(matches!(
        stage.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference),
        Err(StageAuthoringError::NoArcNode { .. })
    ));
    Ok(())
}

/// An arc target for a node whose site sits inside a variant maps composed
/// paths to the variant-qualified spec path (C++ `_ComposeMappingForNode`
/// composes the node-path qualifier onto the arc mapping), so authoring lands
/// where it composes.
#[test]
fn arc_target_in_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def Scope "P" (
    variants = {
        string v = "x"
    }
    prepend variantSets = "v"
)
{
    variantSet "v" = {
        "x" {
            def Scope "_C"
            {
                double val = 1
            }
            def Scope "Child" (
                inherits = </P/_C>
            )
            {
            }
        }
    }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P/Child.val")?.get::<f64>()?,
        Some(1.0),
        "the in-variant class composes onto the inheritor"
    );

    let target = stage.edit_target_for_node(&sdf::path("/P/Child")?, EditTargetArc::Inherit)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/P/Child")?),
        Some(sdf::path("/P{v=x}_C")?),
        "the class spec lives inside the variant, so the target maps there"
    );
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/Unrelated")?),
        Some(sdf::path("/Unrelated")?),
        "the class map's root identity survives the qualifier composition"
    );
    {
        let _ctx = stage.edit_context(target)?;
        stage
            .create_attribute("/P/Child.extra", "double")?
            .set(vt::Value::Double(4.0))?;
    }
    assert_eq!(
        stage.attribute("/P/Child.extra")?.get::<f64>()?,
        Some(4.0),
        "the opinion authored at the variant-qualified class path composes back"
    );
    Ok(())
}

/// A class defined inside a variant and inherited through a RELATIVE path
/// behaves exactly like the absolute form: the class-arc map is selection-free
/// (both endpoints stripped), so a within-class relationship target translates
/// to the inheritor's image and the arc edit target maps to the qualified
/// class spec.
#[test]
fn variant_class_rel() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def Scope "P" (
    variants = {
        string v = "x"
    }
    prepend variantSets = "v"
)
{
    variantSet "v" = {
        "x" {
            def Scope "_C"
            {
                double val = 1
                rel self_rel = </P/_C>
            }
            def Scope "Child" (
                inherits = <../_C>
            )
            {
            }
        }
    }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P/Child.val")?.get::<f64>()?,
        Some(1.0),
        "the relatively-inherited in-variant class composes"
    );
    assert_eq!(
        stage.relationship("/P/Child.self_rel")?.targets()?,
        vec![sdf::path("/P/Child")?],
        "the within-class target translates to the inheritor's image"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "no spurious target diagnostics: {:?}",
        stage.composition_errors()
    );

    let target = stage.edit_target_for_node(&sdf::path("/P/Child")?, EditTargetArc::Inherit)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/P/Child")?),
        Some(sdf::path("/P{v=x}_C")?),
        "the relative form maps like the absolute one"
    );
    Ok(())
}

/// A reference prim path carrying a variant selection is invalid (C++
/// `PcpErrorInvalidPrimPath`): the text parser rejects it at read time, but
/// binary input reaches composition unchecked, so composition drops the arc
/// and reports it.
#[test]
fn variant_ref_path_error() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Target")?;
    stage.define_prim("/P")?.set_metadata(
        sdf::FieldKey::References.as_str(),
        vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
            asset_path: String::new(),
            prim_path: sdf::path("/Target{v=a}")?,
            ..Default::default()
        }])),
    )?;
    assert!(stage.prim("/P")?.is_valid()?);
    assert!(
        stage
            .composition_errors()
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::InvalidPrimPath { .. })),
        "the selection-bearing prim path is rejected, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// Authoring through an inherit arc target lands the opinion at the class path
/// in the source layer, not at the composed path, and it composes back.
#[test]
fn edit_target_authors_into_class() -> Result<()> {
    let stage = inherit_stage()?;
    let target = stage.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Inherit)?;
    {
        let _ctx = stage.edit_context(target)?;
        stage.define_prim("/Prim/Child")?;
    }
    assert!(stage.prim("/Prim/Child")?.is_valid()?);
    let root = stage.root_layer();
    assert!(root.prim("/_Class/Child")?.is_some());
    assert!(root.prim("/Prim/Child")?.is_none());
    Ok(())
}

/// `map_to_spec_path` re-maps an embedded relationship target through the same
/// arc mapping (C++ `MapToSpecPath` step 2).
#[test]
fn map_spec_path_remaps_embedded_target() -> Result<()> {
    let stage = Stage::open(fixture_path("ref_external.usda"))?;
    let target = stage.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/World/MyPrim.rel[/World/MyPrim/Child]")?),
        Some(sdf::path("/Source.rel[/Source/Child]")?)
    );
    Ok(())
}

/// An embedded target outside the arc's co-domain rejects the whole path.
#[test]
fn map_spec_path_rejects_outside_target() -> Result<()> {
    let stage = Stage::open(fixture_path("ref_external.usda"))?;
    let target = stage.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/World/MyPrim.rel[/Elsewhere]")?),
        None
    );
    Ok(())
}

/// A local target's identity mapping leaves an embedded target untouched.
#[test]
fn map_spec_path_local_keeps_target() -> Result<()> {
    let target = EditTarget::for_layer("test");
    let path = sdf::path("/A.rel[/B].attr")?;
    assert_eq!(target.map_to_spec_path(&path), Some(path));
    Ok(())
}

/// A variant target maps an embedded target without leaving a variant
/// selection on the target path (target paths never carry selections).
#[test]
fn map_spec_path_variant_strips_target() -> Result<()> {
    let target = EditTarget::for_local_direct_variant("test", sdf::path("/Prim{set=sel}")?)?;
    assert_eq!(
        target.map_to_spec_path(&sdf::path("/Prim.rel[/Prim/T]")?),
        Some(sdf::path("/Prim{set=sel}.rel[/Prim/T]")?)
    );
    Ok(())
}

/// `edit_target_root` names the root layer with an identity mapping and equals
/// the default target installed at open.
#[test]
fn edit_target_root_matches_default() -> Result<()> {
    let stage = in_memory_stage()?;
    let target = stage.edit_target_root();
    assert_eq!(target.layer_identifier(), stage.root_layer().identifier());
    assert_eq!(target.map_to_spec_path(&sdf::path("/A/B")?), Some(sdf::path("/A/B")?));
    assert_eq!(stage.edit_target(), target);
    Ok(())
}

/// `edit_target_session` names the strongest session layer, or is `None` when
/// the stage has no session layer.
#[test]
fn edit_target_session() -> Result<()> {
    let stage = open_with_session()?;
    let target = stage.edit_target_session().expect("session layer");
    assert_eq!(
        target.layer_identifier(),
        stage.session_layer().expect("session layer").identifier()
    );

    assert!(in_memory_stage()?.edit_target_session().is_none());
    Ok(())
}

/// A stage-bound target is rejected by a stage with a different root layer
/// stack identity; a stage-agnostic `for_layer` target is still accepted, and a
/// cloned handle to the same stage accepts its sibling's bound target.
#[test]
fn layer_stack_id_distinguishes_stages() -> Result<()> {
    let stage_a = Stage::builder().in_memory("anon_a.usda")?;
    let stage_b = Stage::builder().in_memory("anon_b.usda")?;
    let bound = stage_a.edit_target_root();
    assert!(matches!(
        stage_b.set_edit_target(bound.clone()),
        Err(StageAuthoringError::EditTargetWrongStage)
    ));
    let root_b = stage_b.root_layer().identifier().to_string();
    assert!(stage_b.set_edit_target(EditTarget::for_layer(root_b)).is_ok());

    // A cloned handle shares the same `StageInner`, so it has the same root
    // layer stack identity and accepts the target built against its sibling.
    let stage_a_clone = stage_a.clone();
    assert!(stage_a_clone.set_edit_target(bound).is_ok());
    Ok(())
}

/// Anonymous root layers are unique per stage even when opened with the same
/// tag, so two such stages have distinct layer stack identities and reject each
/// other's edit targets.
#[test]
fn anonymous_stages_are_distinct() -> Result<()> {
    let stage_a = Stage::builder().in_memory("same.usda")?;
    let stage_b = Stage::builder().in_memory("same.usda")?;
    assert_ne!(stage_a.root_layer().identifier(), stage_b.root_layer().identifier());
    assert!(matches!(
        stage_b.set_edit_target(stage_a.edit_target_root()),
        Err(StageAuthoringError::EditTargetWrongStage)
    ));
    Ok(())
}

/// A target naming a layer is valid; one naming no layer is null and invalid.
#[test]
fn edit_target_null_and_valid() -> Result<()> {
    let valid = EditTarget::for_layer("layer");
    assert!(!valid.is_null());
    assert!(valid.is_valid());

    let null = EditTarget::for_layer("");
    assert!(null.is_null());
    assert!(!null.is_valid());
    Ok(())
}

/// `compose_over` layers a variant refinement onto a reference target, so a
/// stage write resolves through both into the nested spec path; a null target
/// composes to the other.
#[test]
fn edit_target_compose_over() -> Result<()> {
    let stage = Stage::open(fixture_path("ref_external.usda"))?;
    let weaker = stage.edit_target_for_node(&sdf::path("/World/MyPrim")?, EditTargetArc::Reference)?;
    let stronger = EditTarget::for_local_direct_variant(weaker.layer_identifier(), sdf::path("/Source{set=sel}")?)?;

    let composed = stronger.compose_over(&weaker);
    assert_eq!(composed.layer_identifier(), weaker.layer_identifier());
    assert_eq!(
        composed.map_to_spec_path(&sdf::path("/World/MyPrim/Child")?),
        Some(sdf::path("/Source{set=sel}Child")?)
    );

    assert_eq!(EditTarget::for_layer("").compose_over(&weaker), weaker);
    Ok(())
}

/// Composing targets bound to stages with different layer stack identities
/// yields a null target, keeping the cross-stage guard intact.
#[test]
fn compose_over_cross_stack_null() -> Result<()> {
    let stage_a = Stage::builder().in_memory("anon_a.usda")?;
    let stage_b = Stage::builder().in_memory("anon_b.usda")?;
    let composed = stage_a.edit_target_root().compose_over(&stage_b.edit_target_root());
    assert!(composed.is_null());
    Ok(())
}

/// A stage-bound target is accepted by a freshly opened stage with the same
/// root layer, session, and resolver context: layer-stack identity is by
/// composition input, not by stage instance.
#[test]
fn layer_stack_id_same_inputs() -> Result<()> {
    let path = fixture_path("ref_external.usda");
    let stage_a = Stage::open(&path)?;
    let stage_b = Stage::open(&path)?;
    assert!(stage_b.set_edit_target(stage_a.edit_target_root()).is_ok());
    Ok(())
}

/// Adds `/Prim`, referencing `/Source` through `offset`.
fn reference_with_offset(stage: &Stage, offset: sdf::LayerOffset) -> Result<()> {
    stage.define_prim("/Prim")?.set_metadata(
        sdf::FieldKey::References.as_str(),
        vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
            prim_path: sdf::path("/Source")?,
            layer_offset: offset,
            ..Default::default()
        }])),
    )?;
    Ok(())
}

/// Authoring a time sample through an arc target with a non-identity layer
/// offset keys the sample at the inverse-mapped source time, so it reads back
/// at the original stage time once composition re-applies the offset.
#[test]
fn arc_target_retimes_time_sample() -> Result<()> {
    let stage = in_memory_stage()?;
    // `/Prim` references `/Source` with a (offset = 10) layer offset, so a
    // source-layer time `t` composes to stage time `t + 10`.
    stage.define_prim("/Source")?.create_attribute("x", "double")?;
    reference_with_offset(&stage, sdf::LayerOffset::new(10.0, 1.0))?;

    let target = stage.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference)?;
    // Stage time 15 inverse-maps to source time 5.
    assert_eq!(target.map_to_spec_time(15.0), 5.0);
    {
        let _ctx = stage.edit_context(target)?;
        stage
            .attribute("/Prim.x")?
            .set_at(vt::Value::Double(42.0), usd::TimeCode::new(15.0))?;
    }

    // The sample landed at source time 5 in the root layer...
    let samples = stage.attribute("/Source.x")?.time_samples()?.expect("samples");
    assert_eq!(samples, vec![(5.0, vt::Value::Double(42.0))]);
    // ...and reads back at stage time 15 through the offset reference.
    assert_eq!(
        stage.attribute("/Prim.x")?.get_at::<f64>(usd::TimeCode::new(15.0))?,
        Some(42.0)
    );
    Ok(())
}

#[test]
fn retimed_cube_interpolation() -> Result<()> {
    let dir = concat!(
        env!("CARGO_WORKSPACE_DIR"),
        "vendor/usd-wg-assets/test_assets/foundation/stage_configuration/timeCodesPerSecond"
    );
    let time = usd::TimeCode::new(2.0);
    for (rate, x) in [(1, 48.00000000000001), (101, 0.4752475247524752)] {
        let stage = Stage::open(format!("{dir}/timeCodesPerSecond_{rate}.usda"))?;
        let attr = stage.attribute("/World/animatedCube.xformOp:translate")?;
        let expected = Some(gf::vec3d(x, 0.0, 0.0));
        assert_eq!(attr.get_at::<gf::Vec3d>(time)?, expected);
        assert_eq!(attr.query().get_at::<gf::Vec3d>(time)?, expected);
    }
    Ok(())
}

#[test]
fn float3_scale_interpolation() -> Result<()> {
    let stage = Stage::open(concat!(
        env!("CARGO_WORKSPACE_DIR"),
        "vendor/usd-wg-assets/test_assets/USDZ/InterpolationTest/InterpolationTest.usdz"
    ))?;
    let scale = stage.attribute("/InterpolationTest/Geom/Cube_001.xformOp:scale")?;
    assert_eq!(
        scale.get_at::<gf::Vec3f>(usd::TimeCode::new(2.0))?,
        Some([0.9444445; 3].into())
    );
    Ok(())
}

/// `time_sample_times` retimes samples brought in through a non-identity arc
/// offset identically to the full `time_samples()` map and to `value_at`.
#[test]
fn time_sample_times_retimed() -> Result<()> {
    let stage = in_memory_stage()?;
    // `/Prim` references `/Source` with offset 10, scale 1: a source time `t`
    // composes to stage time `t + 10`.
    let attr = stage.define_prim("/Source")?.create_attribute("x", "double")?;
    attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
    attr.set_at(vt::Value::Double(3.0), usd::TimeCode::new(10.0))?;
    reference_with_offset(&stage, sdf::LayerOffset::new(10.0, 1.0))?;

    let attr = stage.attribute("/Prim.x")?;
    let map = attr.time_samples()?.expect("samples");
    let retimed_keys: Vec<f64> = map.iter().map(|(t, _)| *t).collect();
    assert_eq!(retimed_keys, vec![10.0, 20.0]);
    assert_eq!(attr.time_sample_times()?, retimed_keys);
    assert_eq!(attr.num_time_samples()?, 2);
    // The retimed times read back as live samples through the offset arc.
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(10.0))?, Some(1.0));
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(20.0))?, Some(3.0));
    Ok(())
}

/// A `timecode` value is a time coordinate, so an arc's layer offset retimes
/// the value itself — not only the times a sample map is keyed by (C++
/// `Usd_ApplyLayerOffsetToValue`).
#[test]
fn timecode_values_retimed() -> Result<()> {
    let stage = in_memory_stage()?;
    let source = stage.define_prim("/Source")?;
    source
        .create_attribute("t", "timecode")?
        .set(vt::Value::TimeCode(sdf::TimeCode(5.0)))?;
    source
        .create_attribute("many", "timecode[]")?
        .set(vt::Value::TimeCodeVec(
            vec![sdf::TimeCode(5.0), sdf::TimeCode(10.0)].into(),
        ))?;
    // A sampled timecode is retimed twice over: the sample's key moves, and so
    // does the time the sample holds.
    source
        .create_attribute("animated", "timecode")?
        .set_at(vt::Value::TimeCode(sdf::TimeCode(5.0)), usd::TimeCode::new(0.0))?;
    // Source time `t` composes to stage time `10 + 2t`.
    reference_with_offset(&stage, sdf::LayerOffset::new(10.0, 2.0))?;

    let scalar = Some(vt::Value::TimeCode(sdf::TimeCode(20.0)));
    let array = Some(vt::Value::TimeCodeVec(
        vec![sdf::TimeCode(20.0), sdf::TimeCode(30.0)].into(),
    ));
    assert_eq!(stage.attribute("/Prim.t")?.get::<vt::Value>()?, scalar);
    assert_eq!(stage.attribute("/Prim.many")?.get::<vt::Value>()?, array);
    // A default resolves the same whether or not the read names a time: the
    // timed read takes the local-default shortcut, the untimed one full
    // composition, and the two must not disagree about the time frame.
    let at = usd::TimeCode::new(0.0);
    assert_eq!(stage.attribute("/Prim.t")?.get_at::<vt::Value>(at)?, scalar);
    assert_eq!(stage.attribute("/Prim.many")?.get_at::<vt::Value>(at)?, array);
    assert_eq!(stage.attribute_query("/Prim.t")?.get_at::<vt::Value>(at)?, scalar);

    let animated = stage.attribute("/Prim.animated")?;
    let sampled = Some(vt::Value::TimeCode(sdf::TimeCode(20.0)));
    assert_eq!(animated.time_sample_times()?, vec![10.0]);
    assert_eq!(animated.get_at::<vt::Value>(usd::TimeCode::new(10.0))?, sampled);
    // The whole-map read and the cached query replay agree with the direct one.
    assert_eq!(
        animated.time_samples()?,
        Some(vec![(10.0, vt::Value::TimeCode(sdf::TimeCode(20.0)))])
    );
    assert_eq!(
        stage
            .attribute_query("/Prim.animated")?
            .get_at::<vt::Value>(usd::TimeCode::new(10.0))?,
        sampled
    );
    Ok(())
}

/// Authoring a `timecode` through an arc target with a layer offset writes the
/// inverse-mapped value, so it reads back as authored (C++
/// `_StageValueToFieldXf`).
#[test]
fn timecode_authoring_retimed() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Source")?.create_attribute("t", "timecode")?;
    reference_with_offset(&stage, sdf::LayerOffset::new(10.0, 2.0))?;

    let target = stage.edit_target_for_node(&sdf::path("/Prim")?, EditTargetArc::Reference)?;
    {
        let _ctx = stage.edit_context(target)?;
        stage
            .attribute("/Prim.t")?
            .set(vt::Value::TimeCode(sdf::TimeCode(20.0)))?;
    }

    // Stage time 20 inverse-maps to source time 5...
    assert_eq!(
        stage.attribute("/Source.t")?.get::<vt::Value>()?,
        Some(vt::Value::TimeCode(sdf::TimeCode(5.0)))
    );
    // ...and composition maps it back through the arc.
    assert_eq!(
        stage.attribute("/Prim.t")?.get::<vt::Value>()?,
        Some(vt::Value::TimeCode(sdf::TimeCode(20.0)))
    );
    Ok(())
}

// Value resolution walks sites strongest-first and probes `timeSamples` then
// `default` at each site (C++ `Usd_Resolver`), so a stronger layer's `default`
// hides a weaker layer's `timeSamples`.

/// One time sample of a type that composes over weaker values might vary with
/// what it composes over, as C++ `UsdAttribute::ValueMightBeTimeVarying`
/// answers; one sample of any other type is constant.
#[test]
fn single_sample_composing_varies() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\"\n{\n    pathExpression p.timeSamples = { 0: \"/A\" }\n    double x.timeSamples = { 0: 2.0 }\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.attribute("/A.p")?.might_be_time_varying()?);
    assert!(!stage.attribute("/A.x")?.might_be_time_varying()?);
    Ok(())
}

/// Whether a value may vary reads the same from a text layer and from a
/// crate, which answers it from its sample times and kinds: several samples
/// vary, one varies only if it composes, and a map of blocks supplies no
/// value.
#[test]
fn vary_from_sample_counts() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let text = dir.path().join("root.usda");
    fs::write(
        &text,
        "#usda 1.0\ndef \"A\"\n{\n    double many.timeSamples = { 0: 1.0, 1: 2.0, 2: 3.0 }\n    \
         double one.timeSamples = { 0: 2.0 }\n    pathExpression path.timeSamples = { 0: \"/A\" }\n    \
         double blocks.timeSamples = { 0: None, 1: None }\n    double late.timeSamples = { 0: None, 1: 2.0 }\n}\n",
    )?;
    let crate_file = dir.path().join("root.usdc");
    sdf::Layer::open(text.to_str().unwrap())?.export(crate_file.to_str().unwrap())?;
    let expected = [
        ("many", true),
        ("one", false),
        ("path", true),
        ("blocks", false),
        ("late", true),
    ];
    for file in [&text, &crate_file] {
        let stage = Stage::open(file.to_str().unwrap())?;
        for (name, varies) in expected {
            let attr = stage.attribute(format!("/A.{name}").as_str())?;
            assert_eq!(attr.might_be_time_varying()?, varies, "{name} in {}", file.display());
        }
    }
    Ok(())
}

/// Writes each `(name, text)` layer under `dir` as `name.usda` and again as
/// `name.usdc`, then a root layer for each format from `root`, in which
/// `{ext}` stands for the format's extension. Returns a stage over the text
/// layers and one over the crates.
fn text_and_crate_stages(dir: &FsPath, layers: &[(&str, impl AsRef<str>)], root: &str) -> Result<[Stage; 2]> {
    for (name, text) in layers {
        let file = dir.join(format!("{name}.usda"));
        fs::write(&file, text.as_ref())?;
        let crate_file = dir.join(format!("{name}.usdc"));
        sdf::Layer::open(file.to_str().unwrap())?.export(crate_file.to_str().unwrap())?;
    }
    let open = |ext: &str| {
        let file = dir.join(format!("root_{ext}.usda"));
        fs::write(&file, root.replace("{ext}", ext))?;
        Stage::open(file.to_str().unwrap())
    };
    Ok([open("usda")?, open("usdc")?])
}

/// A read at a time answers alike from a text layer and from a crate, which
/// decodes only the samples bracketing the time: under a layer offset, beside
/// a block, outside the sampled range, and under held interpolation.
#[test]
fn timed_read_crate_parity() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let anim = "#usda 1.0\ndef \"A\"\n{\n    \
        double x.timeSamples = { 0: 1.0, 10: 3.0, 20: None, 30: 7.0, 40: 9.0 }\n    \
        float[] pts.timeSamples = { 0: [0, 0], 10: [10, 20] }\n    \
        double blocks.timeSamples = { 0: None, 10: None }\n}\n";
    // A stage time is `5 + 2 * layer time`.
    let root = "#usda 1.0\ndef \"A\" (\n    references = @./anim.{ext}@</A> (offset = 5; scale = 2)\n)\n{\n}\n";
    let stages = text_and_crate_stages(dir.path(), &[("anim", anim)], root)?;
    let times = [-10.0, 5.0, 15.0, 25.0, 35.0, 45.0, 55.0, 65.0, 75.0, 85.0, 100.0];
    let read = |stage: &Stage, name: &str, time: f64| {
        stage
            .attribute(format!("/A.{name}").as_str())?
            .get_at::<vt::Value>(usd::TimeCode::new(time))
    };
    for mode in [usd::InterpolationType::Linear, usd::InterpolationType::Held] {
        for stage in &stages {
            stage.set_interpolation(mode);
        }
        for name in ["x", "pts", "blocks"] {
            // One query for every time, so each read after the first replays
            // the source the query cached.
            let path = format!("/A.{name}");
            let queries = [
                stages[0].attribute_query(path.as_str())?,
                stages[1].attribute_query(path.as_str())?,
            ];
            for time in times {
                assert_eq!(
                    read(&stages[1], name, time)?,
                    read(&stages[0], name, time)?,
                    "{name} at {time}, {mode:?}"
                );
                for (stage, query) in stages.iter().zip(&queries) {
                    assert_eq!(
                        query.get_at::<vt::Value>(usd::TimeCode::new(time))?,
                        read(stage, name, time)?,
                        "query of {name} at {time}, {mode:?}"
                    );
                }
                let info = |stage: &Stage| -> Result<_> {
                    let attr = stage.attribute(format!("/A.{name}").as_str())?;
                    Ok(attr.resolve_info_at(usd::TimeCode::new(time))?.source())
                };
                assert_eq!(info(&stages[1])?, info(&stages[0])?, "{name} at {time}, {mode:?}");
            }
        }
    }
    let [_, crate_stage] = &stages;
    // Held is the mode the loop left set.
    assert_eq!(read(crate_stage, "x", 15.0)?, Some(vt::Value::Double(1.0)));
    assert_eq!(read(crate_stage, "x", 75.0)?, Some(vt::Value::Double(7.0)));
    crate_stage.set_interpolation(usd::InterpolationType::Linear);
    assert_eq!(read(crate_stage, "x", -10.0)?, Some(vt::Value::Double(1.0)));
    assert_eq!(read(crate_stage, "x", 15.0)?, Some(vt::Value::Double(2.0)));
    // A block as the later sample holds the earlier value, and as the earlier
    // one withholds it.
    assert_eq!(read(crate_stage, "x", 35.0)?, Some(vt::Value::Double(3.0)));
    assert_eq!(read(crate_stage, "x", 55.0)?, None);
    assert_eq!(read(crate_stage, "x", 75.0)?, Some(vt::Value::Double(8.0)));
    assert_eq!(read(crate_stage, "x", 100.0)?, Some(vt::Value::Double(9.0)));
    assert_eq!(
        read(crate_stage, "pts", 15.0)?,
        Some(vt::Value::FloatVec(vec![5.0, 10.0].into()))
    );
    Ok(())
}

/// A change of interpolation mode resyncs the absolute root alone, as C++
/// `UsdStage::SetInterpolationType` does, though sinks were told of a
/// prototype. Setting the current mode tells sinks nothing.
#[test]
fn interpolation_resyncs_root() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"A\" {\n    def \"C\" {}\n}\n\
         def \"I\" (\n    instanceable = true\n    references = </A>\n) {}\n",
    )?;
    /// The cause and the resyncs of a composed report.
    type Told = (usd::Cause, Vec<sdf::Path>);
    /// Records each composed report.
    struct Causes(Rc<RefCell<Vec<Told>>>);
    impl StageSink for Causes {
        fn objects_changed(&self, _: &Stage, change: &ObjectsChanged<'_>) {
            self.0
                .borrow_mut()
                .push((change.cause.clone(), change.resynced.to_vec()));
        }
    }
    let heard = Rc::new(RefCell::new(Vec::new()));
    let _sink = stage.add_sink(Causes(Rc::clone(&heard)))?;

    let prototype = stage.prim("/I")?.prototype()?.expect("an instance");
    assert!(stage.prim(&prototype)?.is_prototype()?, "{prototype}");
    stage.flush()?;
    heard.borrow_mut().clear();

    stage.set_interpolation(usd::InterpolationType::Linear);
    assert!(heard.borrow().is_empty(), "the current mode notifies nothing");

    stage.set_interpolation(usd::InterpolationType::Held);
    assert_eq!(
        *heard.borrow(),
        [(usd::Cause::Interpolation, vec![sdf::Path::abs_root()])]
    );
    assert_eq!(stage.interpolation(), usd::InterpolationType::Held);

    stage.set_interpolation(usd::InterpolationType::Held);
    assert_eq!(heard.borrow().len(), 1, "the same mode again notifies nothing");
    Ok(())
}

/// A prototype a read discovered and no delivery told yet is named
/// discovered ahead of the interpolation change.
#[test]
fn interpolation_after_discovery() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"A\" {\n    def \"C\" {}\n}\n\
         def \"I\" (\n    instanceable = true\n    references = </A>\n) {}\n",
    )?;
    let heard: Heard = Rc::new(RefCell::new(Vec::new()));
    let (discovered, recomposed) = (Rc::clone(&heard), Rc::clone(&heard));
    let _sink = stage.add_sink(RecordingSink {
        discovered: Some(Box::new(move |_, roots| {
            discovered.borrow_mut().push(("discovered", roots.to_vec()));
        })),
        recomposed: Some(Box::new(move |_, resynced| {
            recomposed.borrow_mut().push(("recomposed", resynced.subtrees.clone()));
        })),
        ..Default::default()
    })?;

    let prototype = stage.prim("/I")?.prototype()?.expect("an instance");
    stage.set_interpolation(usd::InterpolationType::Held);
    assert_eq!(
        *heard.borrow(),
        [
            ("discovered", vec![prototype]),
            ("recomposed", vec![sdf::Path::abs_root()]),
        ]
    );
    Ok(())
}

/// A prototype the settling of an edit mints is named by the edit's notice,
/// ahead of an interpolation change drained with it, which the root layer's
/// own sink makes before the stage hears the edit.
#[test]
fn interpolation_after_mint() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = two_referrers(&dir, false, "")?;
    let (notices, _sink) = capture_complete(&stage);
    assert!(stage.prim("/W/B")?.is_valid()?);
    stage.flush()?;
    notices.borrow_mut().deliveries.clear();
    let interpolate = stage.clone();
    let _layer_sink = stage.root_layer().add_sink(RecordingLayerSink {
        after: Some(Box::new(move |_, _| {
            interpolate.set_interpolation(usd::InterpolationType::Held);
        })),
        ..Default::default()
    })?;

    stage.root_layer().edit(|e| {
        let b = sdf::path("/W/B")?;
        e.data_mut()
            .set_field(&b, sdf::FieldKey::Instanceable.as_str(), vt::Value::Bool(true));
        Ok(())
    })?;
    let prototype = first_prototype(&stage)?;
    let notices = notices.borrow();
    assert_eq!(
        notices.deliveries,
        [
            ("after_commit", Vec::new()),
            ("objects", vec![sdf::path("/W/B")?, prototype]),
            ("recomposed", vec![sdf::Path::abs_root()]),
        ]
    );
    Ok(())
}

/// Value clips answer alike from text clips and from crates, whose samples
/// are read by time, count and kind: the value at a time, across a clip the
/// manifest blocks and a gap filled from its neighbours, the sample times,
/// and whether the value may vary.
#[test]
fn clip_read_crate_parity() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let clip = |samples: &str| format!("#usda 1.0\ndef \"Model\"\n{{\n{samples}}}\n");
    let layers = [
        (
            "clipA",
            clip(
                "    float size.timeSamples = { 0: 1.0, 5: 2.0, 8: None }\n    float extra.timeSamples = { 0: 4.0 }\n",
            ),
        ),
        ("clipB", clip("    float extra.timeSamples = { 10: 6.0, 15: 8.0 }\n")),
        (
            "clipC",
            clip("    float size.timeSamples = { 20: 10.0, 25: 20.0 }\n    float extra.timeSamples = { 20: 9.0 }\n"),
        ),
        (
            "manifest",
            clip("    float size.timeSamples = { 10: None }\n    float extra\n"),
        ),
    ];
    let root = "#usda 1.0\ndef \"Model\" (\n    clips = {\n        dictionary default = {\n            \
        asset[] assetPaths = [@./clipA.{ext}@, @./clipB.{ext}@, @./clipC.{ext}@]\n            \
        string primPath = \"/Model\"\n            asset manifestAssetPath = @./manifest.{ext}@\n            \
        double2[] active = [(0, 0), (10, 1), (20, 2)]\n            \
        bool interpolateMissingClipValues = true\n        }\n    }\n)\n{\n    float size\n    float extra\n}\n";
    let [text, crate_stage] = text_and_crate_stages(dir.path(), &layers, root)?;
    for mode in [usd::InterpolationType::Linear, usd::InterpolationType::Held] {
        for name in ["size", "extra"] {
            let path = format!("/Model.{name}");
            let (in_text, in_crate) = (text.attribute(path.as_str())?, crate_stage.attribute(path.as_str())?);
            text.set_interpolation(mode);
            crate_stage.set_interpolation(mode);
            for step in -2..=14 {
                let time = usd::TimeCode::new(f64::from(step) * 2.5);
                assert_eq!(
                    in_crate.get_at::<vt::Value>(time)?,
                    in_text.get_at::<vt::Value>(time)?,
                    "{name} at {time:?}, {mode:?}"
                );
            }
            assert_eq!(in_crate.time_sample_times()?, in_text.time_sample_times()?, "{name}");
            assert_eq!(
                in_crate.might_be_time_varying()?,
                in_text.might_be_time_varying()?,
                "{name}"
            );
        }
    }
    text.set_interpolation(usd::InterpolationType::Linear);
    crate_stage.set_interpolation(usd::InterpolationType::Linear);
    let size = crate_stage.attribute("/Model.size")?;
    assert_eq!(size.get_at::<f32>(usd::TimeCode::new(2.5))?, Some(1.5));
    assert_eq!(size.get_at::<f32>(usd::TimeCode::new(22.5))?, Some(15.0));
    assert!(!size.time_sample_times()?.is_empty());
    Ok(())
}

/// A stronger layer's `default` hides a weaker sublayer's `timeSamples`.
#[test]
fn default_hides_weaker_samples() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        dir.path().join("sub.usda"),
        "#usda 1.0\ndef \"A\"\n{\n    double x.timeSamples = { 0: 2.0 }\n}\n",
    )?;
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\ndef \"A\"\n{\n    double x = 1.0\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let attr = stage.attribute("/A.x")?;
    // The default answers at every time, so the attribute is not time-varying
    // and reports no samples — every query must agree, the composed map with
    // them.
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(1.0));
    assert_eq!(attr.get::<f64>()?, Some(1.0));
    assert!(!attr.might_be_time_varying()?);
    assert_eq!(attr.num_time_samples()?, 0);
    assert_eq!(attr.time_samples()?, None, "the hidden samples are not the source");
    Ok(())
}

/// The same ordering one arc down: a referenced stack's root layer authors the
/// `default`, its own sublayer the `timeSamples`.
#[test]
fn default_hides_across_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        dir.path().join("refsub.usda"),
        "#usda 1.0\ndef \"S\"\n{\n    double x.timeSamples = { 0: 2.0 }\n}\n",
    )?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0\n(\n    subLayers = [@./refsub.usda@]\n)\ndef \"S\"\n{\n    double x = 1.0\n}\n",
    )?;
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" (\n    references = @./ref.usda@</S>\n)\n{\n}\n",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/A.x")?.get_at::<f64>(usd::TimeCode::new(0.0))?,
        Some(1.0)
    );
    Ok(())
}

/// A `Root` node's `default` outranks a weaker `Inherit` node's `timeSamples`,
/// even though both sit in the stage's local layers.
#[test]
fn default_hides_inherited_samples() -> Result<()> {
    let stage = in_memory_stage()?;
    stage
        .override_prim("/C")?
        .create_attribute("x", "double")?
        .set_at(vt::Value::Double(2.0), usd::TimeCode::new(0.0))?;
    let prim = stage.define_prim("/A")?;
    prim.set_metadata(
        sdf::FieldKey::InheritPaths.as_str(),
        vt::Value::PathListOp(sdf::PathListOp::prepended([sdf::path("/C")?])),
    )?;
    prim.create_attribute("x", "double")?.set(vt::Value::Double(1.0))?;

    assert_eq!(
        stage.attribute("/A.x")?.get_at::<f64>(usd::TimeCode::new(0.0))?,
        Some(1.0)
    );
    Ok(())
}

/// `resolve_info` reports the proximal source, `resolve_info_at(None)` the one
/// that answers at the default time. They differ on an attribute holding both.
#[test]
fn proximal_differs_from_default() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    attr.set(vt::Value::Double(1.0))?;
    attr.set_at(vt::Value::Double(2.0), usd::TimeCode::new(0.0))?;

    let attr = stage.attribute("/A.x")?;
    // Without a time, the time-varying source is the proximal one; asking about
    // the default time skips it and names the `default`.
    assert_eq!(attr.resolve_info()?.source(), usd::ResolveInfoSource::TimeSamples);
    assert_eq!(attr.resolve_info_at(None)?.source(), usd::ResolveInfoSource::Default);
    assert!(attr.resolve_info()?.value_source_might_be_time_varying());
    assert!(!attr.resolve_info_at(None)?.value_source_might_be_time_varying());
    Ok(())
}

/// A block is an authored opinion that withholds a value: the attribute still
/// reads back its schema fallback (spec 12.3.6), and only
/// `has_authored_value_opinion` counts the block.
#[test]
fn resolve_info_reports_block() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    attr.set(vt::Value::Double(1.0))?;
    assert!(stage.attribute("/A.x")?.resolve_info()?.has_authored_value());

    attr.block()?;
    let info = stage.attribute("/A.x")?.resolve_info()?;
    assert!(info.value_is_blocked());
    assert!(!info.has_authored_value());
    assert!(info.has_authored_value_opinion());
    // No schema declares the attribute here, so nothing answers below the block.
    assert_eq!(info.source(), usd::ResolveInfoSource::None);
    assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, None);
    Ok(())
}

/// A spec site carries the cumulative offset that reaches its layer, composing
/// the arc's offset with the layer's own sublayer offset.
#[test]
fn spec_site_carries_offset() -> Result<()> {
    let stage = in_memory_stage()?;
    stage
        .define_prim("/Source")?
        .create_attribute("x", "double")?
        .set(vt::Value::Double(1.0))?;
    reference_with_offset(&stage, sdf::LayerOffset::new(10.0, 2.0))?;

    let attr = stage.attribute("/Prim.x")?;
    let stack = attr.property_stack()?;
    let site = stack.first().expect("one contributing spec");
    assert_eq!(site.path, sdf::path("/Source.x")?);
    assert_eq!(site.offset, sdf::LayerOffset::new(10.0, 2.0));
    // The resolve info answers with that same site, so the two queries cannot
    // disagree about where an opinion lives.
    assert_eq!(attr.resolve_info()?.spec_site(), Some(site));
    Ok(())
}

/// The node a resolve info names is the site that answered, described by value
/// so it outlives the composition index it came from.
#[test]
fn resolve_info_names_node() -> Result<()> {
    let stage = in_memory_stage()?;
    stage
        .define_prim("/Source")?
        .create_attribute("x", "double")?
        .set(vt::Value::Double(1.0))?;
    reference_with_offset(&stage, sdf::LayerOffset::IDENTITY)?;

    let info = stage.attribute("/Prim.x")?.resolve_info()?;
    let node = info.node().expect("an authored opinion names its node");
    assert_eq!(node.arc(), pcp::ArcType::Reference);
    assert_eq!(node.path(), &sdf::path("/Source")?);
    Ok(())
}

/// Two sublayers of one layer stack share a composition node, so the node
/// alone cannot say which of them answered; the spec can.
#[test]
fn sublayer_contributors_differ() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for (name, value) in [("strong.usda", 1.0), ("weak.usda", 2.0)] {
        fs::write(
            dir.path().join(name),
            format!("#usda 1.0\ndef \"A\"\n{{\n    double x = {value}\n}}\n"),
        )?;
    }
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [\n        @./strong.usda@,\n        @./weak.usda@\n    ]\n)\n",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;

    let attr = stage.attribute("/A.x")?;
    let info = attr.resolve_info()?;
    let site = info.spec_site().expect("an authored opinion names its spec");
    assert!(
        site.layer.identifier().ends_with("strong.usda"),
        "the stronger sublayer answered: {site:?}"
    );
    // Both sublayers contribute under one node, which is why the spec is what
    // tells them apart.
    let stack = attr.property_stack()?;
    assert_eq!(stack.len(), 2);
    assert_eq!(site, &stack[0]);
    assert_eq!(attr.get::<f64>()?, Some(1.0));
    Ok(())
}

/// A value clip names the layer a property stack lists for it, which for an
/// active clip holding the samples is the clip itself.
#[test]
fn clip_names_its_layer() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_basic"))?;
    let attr = stage.attribute("/Model.size")?;
    let at = usd::TimeCode::new(10.0);

    let info = attr.resolve_info_at(at)?;
    assert_eq!(info.source(), usd::ResolveInfoSource::ValueClips);
    let site = info.spec_site().expect("a clip names the layer it was read from");
    assert!(
        site.layer.identifier().ends_with("clip.usd"),
        "the clip layer answered: {site:?}"
    );
    assert_eq!(site, attr.property_stack_at(at)?.first().expect("a clip site"));

    // Without a time no clip is selected, so there is no layer to name.
    assert!(attr.resolve_info()?.spec_site().is_none());
    // A clip value is read whole rather than composed, so it answers alone.
    assert!(info.weaker_sources().is_empty());
    Ok(())
}

/// A gap `interpolateMissingClipValues` fills is the case where the spec a
/// resolve info names is *not* where the value came from: the stack lists the
/// manifest, while the samples were interpolated across the clips surrounding
/// the gap. The accessor promises the stack's site, and this pins that.
#[test]
fn clip_interpolated_gap_site() -> Result<()> {
    let stage = Stage::open(fixture_path("clip_missing_interp/root.usda"))?;
    let attr = stage.attribute("/Model.size")?;
    let at = usd::TimeCode::new(15.0);

    // The value is interpolated between clipA's 0 and clipC's 100, so it came
    // from neither the empty middle clip nor the manifest.
    assert_eq!(value_f64(&stage, "/Model.size", 15.0), Some(75.0));
    let info = attr.resolve_info_at(at)?;
    let site = info.spec_site().expect("the stack's site");
    assert!(
        site.layer.identifier().ends_with("manifest.usda"),
        "the stack names the manifest, not the clips the samples came from: {site:?}"
    );
    assert!(attr.property_stack_at(at)?.contains(site), "the stack lists it too");
    Ok(())
}

/// At a gap in a clip set that authors no manifest, the value interpolates
/// from the surrounding clips and the stack would name the manifest, which
/// the stage synthesized and no registry holds: neither the resolve info nor
/// the stack names a site for it.
#[test]
fn synthesized_manifest_gap() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let fixture = FsPath::new(&fixture_path("clip_missing_interp/root.usda"))
        .parent()
        .expect("a fixture directory")
        .to_path_buf();
    for clip in ["clipA.usda", "clipB.usda", "clipC.usda"] {
        fs::copy(fixture.join(clip), dir.path().join(clip))?;
    }
    let root_path = dir.path().join("root.usda");
    fs::write(
        &root_path,
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clipA.usda@, @./clipB.usda@, @./clipC.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1), (20, 2)]
            bool interpolateMissingClipValues = true
        }
    }
)
{
    float size
}
"#,
    )?;
    let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.size")?;
    let at = usd::TimeCode::new(15.0);

    assert_eq!(value_f64(&stage, "/Model.size", 15.0), Some(75.0));
    let info = attr.resolve_info_at(at)?;
    assert_eq!(info.source(), usd::ResolveInfoSource::ValueClips);
    assert!(info.spec_site().is_none(), "{:?}", info.spec_site());
    let stack = attr.property_stack_at(at)?;
    assert_eq!(stack.len(), 1, "{stack:?}");
    assert!(stack[0].layer.identifier().ends_with("root.usda"), "{stack:?}");

    // Where the active clip authors samples, it is the site.
    let clip = attr.resolve_info_at(usd::TimeCode::new(5.0))?;
    let site = clip.spec_site().expect("the clip names its layer");
    assert!(site.layer.identifier().ends_with("clipA.usda"), "{site:?}");
    Ok(())
}

/// Authors `opinions[i]` as `/A.expr` on sublayer `i` of a fresh stage,
/// strongest first, and opens it. Each opinion is its declared type and its
/// literal, so a text-valued opinion and a block author through it too.
fn expression_stack(dir: &FsPath, opinions: &[(&str, &str)]) -> Result<Stage> {
    let bodies: Vec<_> = opinions
        .iter()
        .map(|(kind, literal)| format!("    uniform {kind} expr = {literal}\n"))
        .collect();
    sublayer_stack(dir, &bodies)
}

/// Authors `bodies[i]` as the body of `/A` on sublayer `i` of a fresh stage,
/// strongest first, and opens it.
fn sublayer_stack(dir: &FsPath, bodies: &[impl AsRef<str>]) -> Result<Stage> {
    for (i, body) in bodies.iter().enumerate() {
        let prim = format!("def \"A\"\n{{\n{}}}\n", body.as_ref());
        let text = match i + 1 < bodies.len() {
            true => format!("#usda 1.0\n(\n    subLayers = [@./layer{}.usda@]\n)\n{prim}", i + 1),
            false => format!("#usda 1.0\n{prim}"),
        };
        fs::write(dir.join(format!("layer{i}.usda")), text)?;
    }
    Stage::open(dir.join("layer0.usda").to_str().expect("utf-8 path"))
}

/// A relative expression a `string` spells in a variant anchors at the prim
/// that holds the variant set, as one authored on the prim itself does.
#[test]
fn variant_expression_anchored() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let layer = dir.path().join("layer.usda");
    fs::write(
        &layer,
        r#"#usda 1.0
def "P" (
    variants = {
        string v = "a"
    }
    prepend variantSets = "v"
)
{
    uniform pathExpression m = "/x// %_"
    variantSet "v" = {
        "a" {
            uniform string m = ".//"
        }
    }
}
"#,
    )?;
    let stage = Stage::open(layer.to_str().expect("utf-8 path"))?;

    assert_eq!(
        stage
            .attribute("/P.m")?
            .get::<sdf::PathExpression>()?
            .map(|expr| expr.to_string()),
        Some("/x// /P//".to_string())
    );
    Ok(())
}

/// A path expression composed from weaker opinions names every one it drew
/// on, strongest first, each with the node and spec it came from.
#[test]
fn chain_names_contributors() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = expression_stack(
        dir.path(),
        &[("pathExpression", "\"/a// %_\""), ("pathExpression", "\"/b//\"")],
    )?;
    let attr = stage.attribute("/A.expr")?;

    assert_eq!(
        attr.get::<sdf::PathExpression>()?,
        Some(sdf::PathExpression::parse("/a// /b//"))
    );
    let info = attr.resolve_info_at(None)?;
    let links = info.weaker_sources();
    assert_eq!(links.len(), 1);
    let site = links[0].spec_site().expect("a link names its spec");
    assert!(site.layer.identifier().ends_with("layer1.usda"), "{site:?}");
    // A link names its node as the head does, and here both are the root.
    assert_eq!(
        links[0].node().expect("a link names its node").arc(),
        pcp::ArcType::Root
    );
    Ok(())
}

/// The chain stops where composition does: the opinion after the one that
/// consumed the last `%_` never contributed and is not named.
#[test]
fn chain_stops_unreferenced() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = expression_stack(
        dir.path(),
        &[
            ("pathExpression", "\"/a// %_\""),
            ("pathExpression", "\"/b// %_\""),
            ("pathExpression", "\"/c//\""),
            ("pathExpression", "\"/d//\""),
        ],
    )?;
    let attr = stage.attribute("/A.expr")?;

    // Compared as text: composing left-to-right nests the tree differently
    // from parsing the same expression in one go.
    assert_eq!(
        attr.get::<sdf::PathExpression>()?.map(|expr| expr.to_string()),
        Some("/a// (/b// /c//)".to_string())
    );
    let info = attr.resolve_info_at(None)?;
    let layers = stack_layers(
        info.weaker_sources()
            .iter()
            .map(|link| link.spec_site().expect("a link names its spec").clone())
            .collect(),
    );
    assert_eq!(layers.len(), 2, "the opinion after the last `%_` is not a contributor");
    assert!(layers[0].ends_with("layer1.usda"), "{layers:?}");
    assert!(layers[1].ends_with("layer2.usda"), "{layers:?}");
    Ok(())
}

/// A composed value changes wherever any source it draws on does, so the
/// sample times it reports are every contributing source's.
#[test]
fn chain_unions_sample_times() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e.timeSamples = {
        0: \"/s// %_\",
    }
",
            "    pathExpression e.timeSamples = {
        1: \"/w//\",
        2: \"/x//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;

    assert_eq!(attr.time_sample_times()?, vec![0.0, 1.0, 2.0]);
    assert!(attr.might_be_time_varying()?);
    // The composed samples are held by no one authored map, so there is none
    // to report — and no `%_` reaches a reader through one.
    assert_eq!(attr.time_samples()?, None);
    // What the times promise: the value really does change at each of them.
    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/s// /x//"))
    );
    Ok(())
}

/// A clip supplies a value like any other source: an expression that fills a
/// stronger `%_` closes the composition, so the sources under it are masked
/// and name no times — the same answer the read gives.
#[test]
fn closed_clip_expression_masks_weaker() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        0: "/clip//",
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        1: "/y//",
        2: "/z//",
    }
}
"#,
    )?;
    let strong = dir.path().join("strong.usda");
    fs::write(
        &strong,
        r#"#usda 1.0
(
    subLayers = [@./root.usda@]
)

over "Model"
{
    pathExpression e = "/s// %_"
}
"#,
    )?;
    let stage = Stage::open(strong.to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.e")?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/s// /clip//"))
    );
    assert_eq!(attr.time_sample_times()?, vec![0.0]);
    Ok(())
}

/// A sample time is reported as authored, whatever its value: an infinite key
/// is a sample like any other, and the count and the times agree about it.
#[test]
fn non_finite_sample_time_survives() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    attr.set_at(1.0_f64, usd::TimeCode::new(f64::INFINITY))?;

    let attr = stage.attribute("/A.x")?;
    assert_eq!(attr.time_sample_times()?, vec![f64::INFINITY]);
    assert_eq!(attr.num_time_samples()?, 1);
    Ok(())
}

/// An ordinary text-valued clip answers on its own: a stronger composition
/// could have read what it holds, but nothing here draws on anything weaker,
/// so the sources under it are masked and name no times.
#[test]
fn text_clip_masks_weaker_times() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    string s
}
"#,
        r#"#usda 1.0

def "Model"
{
    string s
}
"#,
        r#"#usda 1.0

def "Model"
{
    string s.timeSamples = {
        0: "fixed",
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Model"
{
    string s.timeSamples = {
        1: "one",
        2: "two",
    }
}
"#,
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.s")?;

    for time in [0.0, 1.0, 2.0] {
        assert_eq!(
            attr.get_at::<String>(usd::TimeCode::new(time))?,
            Some("fixed".into()),
            "at {time}"
        );
    }
    assert_eq!(attr.time_sample_times()?, vec![0.0]);
    Ok(())
}

/// A `string` or `token` attribute is an ordinary sampled attribute: a
/// composition could read one, but that is a question about a *stronger*
/// value, and it does not stop this map from being the answer.
#[test]
fn text_samples_keep_their_map() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("s", "string")?;
    attr.set_at("first", usd::TimeCode::new(0.0))?;
    attr.set_at("second", usd::TimeCode::new(1.0))?;

    let samples = stage.attribute("/A.s")?.time_samples()?.expect("an authored map");
    assert_eq!(samples.len(), 2);
    assert_eq!(
        stage.attribute("/A.s")?.get_at::<String>(usd::TimeCode::new(1.0))?,
        Some("second".into())
    );
    Ok(())
}

/// A source that withholds the value ends the composition that reaches it,
/// where one it merely passes over does not: the times a still-weaker source
/// names are behind the block, and the count and the read agree on that.
#[test]
fn blocked_sample_closes_chain() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/s// %_\"
",
            "    pathExpression e.timeSamples = {
        0: None,
        1: \"/w//\",
    }
",
            "    pathExpression e.timeSamples = {
        5: \"/never//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;

    // The block leaves nothing to draw on, so the weakest map never answers.
    let read = attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(5.0))?;
    assert_eq!(read, Some(sdf::PathExpression::parse("/s// /w//")));
    let times = attr.time_sample_times()?;
    assert!(!times.contains(&5.0), "the block ended the composition: {times:?}");
    assert_eq!(attr.num_time_samples()?, times.len());
    Ok(())
}

/// A source is not one thing over all time: a map can withhold a value at one
/// time and be passed over at another, and neither ends what the sources under
/// it contribute.
#[test]
fn blocked_sample_keeps_chain_open() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/s// %_\"
",
            "    int e.timeSamples = {
        0: None,
        1: 7,
    }
",
            "    pathExpression e.timeSamples = {
        2: \"/y//\",
        3: \"/z//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(3.0))?,
        Some(sdf::PathExpression::parse("/s// /z//"))
    );
    let times = attr.time_sample_times()?;
    assert!(times.contains(&2.0) && times.contains(&3.0), "{times:?}");
    assert_eq!(attr.num_time_samples()?, times.len());
    Ok(())
}

/// A clip holding nothing a composition reads is passed over the same way, so
/// the sources under it still reach the times.
#[test]
fn ignored_clip_keeps_chain_open() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    int e
}
"#,
        r#"#usda 1.0

def "Model"
{
    int e.timeSamples = {
        0: 7,
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        1: "/y//",
        2: "/z//",
    }
}
"#,
    )?;
    let strong = dir.path().join("strong.usda");
    fs::write(
        &strong,
        r#"#usda 1.0
(
    subLayers = [@./root.usda@]
)

over "Model"
{
    pathExpression e = "/s// %_"
}
"#,
    )?;
    let stage = Stage::open(strong.to_str().expect("utf-8 path"))?;
    let times = stage.attribute("/Model.e")?.time_sample_times()?;
    assert!(times.contains(&1.0) && times.contains(&2.0), "{times:?}");
    Ok(())
}

/// Counting samples follows the composition as the times do: a map the
/// composition passes over ends nothing, so what it draws on afterwards is
/// still counted.
#[test]
fn sample_count_reads_past_ignored() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/s// %_\"
",
            "    int e.timeSamples = {
        0: 3,
    }
",
            "    pathExpression e.timeSamples = {
        1: \"/y//\",
        2: \"/z//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/s// /z//"))
    );
    let times = attr.time_sample_times()?;
    assert_eq!(attr.num_time_samples()?, times.len(), "{times:?}");
    assert!(attr.might_be_time_varying()?);
    Ok(())
}

/// A clip sample authored as text is an expression where it composes into one,
/// so what it spells decides how far clip discovery reads — the same question
/// the ordinary sample path asks, asked of the same composition.
#[test]
fn text_clip_samples_keep_chain_open() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    token e.timeSamples = {
        0: "/clip// %_",
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        1: "/y//",
        2: "/z//",
    }
}
"#,
    )?;
    let strong = dir.path().join("strong.usda");
    fs::write(
        &strong,
        r#"#usda 1.0
(
    subLayers = [@./root.usda@]
)

over "Model"
{
    pathExpression e = "/s// %_"
}
"#,
    )?;
    let stage = Stage::open(strong.to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.e")?;

    // The set stays active from 0, so the clip's own `%_` draws on the weaker
    // sample and the stronger expression draws on both.
    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/s// (/clip// /z//)"))
    );
    assert_eq!(attr.time_sample_times()?, vec![0.0, 1.0, 2.0]);
    Ok(())
}

/// A clip that authors no samples for the attribute is filled from the
/// manifest's default, so a composition that default leaves open draws on the
/// sources weaker than the set, and reports their times.
#[test]
fn manifest_default_chains_sample_times() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e = "/manifest// %_"
}
"#,
        r#"#usda 1.0

def "Model"
{
}
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        1: "/y//",
        2: "/z//",
    }
}
"#,
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.e")?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/manifest// /z//"))
    );
    assert_eq!(attr.time_sample_times()?, vec![0.0, 1.0, 2.0]);
    Ok(())
}

/// A sample authored as text is an expression where it composes into one, so
/// what it spells decides how far discovery reads — including a `%_` of its
/// own, and one a closed sample before it does not speak for.
#[test]
fn text_samples_keep_chain_open() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/s// %_\"
",
            "    token e.timeSamples = {
        0: \"/t// %_\",
    }
",
            "    pathExpression e.timeSamples = {
        1: \"/y//\",
        2: \"/z//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    assert_eq!(attr.time_sample_times()?, vec![0.0, 1.0, 2.0]);
    assert_eq!(attr.num_time_samples()?, 3);

    // A closed sample does not speak for the map: a later one still composing
    // keeps the sources under it in reach.
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/s// %_\"
",
            "    token e.timeSamples = {
        0: \"/a//\",
        5: \"/b// %_\",
    }
",
            "    pathExpression e.timeSamples = {
        7: \"/y//\",
    }
",
        ],
    )?;
    assert_eq!(stage.attribute("/A.e")?.time_sample_times()?, vec![0.0, 5.0, 7.0]);
    Ok(())
}

/// A clip whose samples compose draws on the sources weaker than it, so the
/// times it reports are theirs too.
#[test]
fn clip_chain_unions_sample_times() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        0: "/clip// %_",
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        1: "/y//",
        2: "/z//",
    }
}
"#,
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.e")?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/clip// /z//"))
    );
    assert_eq!(attr.time_sample_times()?, vec![0.0, 1.0, 2.0]);
    Ok(())
}

/// Sample times follow the composition past an opinion it ignores, whichever
/// tier the composing value came from.
#[test]
fn sampled_chain_reads_past_ignored() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e.timeSamples = {
        0: \"/s// %_\",
    }
",
            "    int e = 3
",
            "    pathExpression e.timeSamples = {
        1: \"/y//\",
        2: \"/z//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(2.0))?,
        Some(sdf::PathExpression::parse("/s// /z//"))
    );
    assert_eq!(attr.time_sample_times()?, vec![0.0, 1.0, 2.0]);
    Ok(())
}

/// A cached query reports an expression in the stage's namespace, as a direct
/// read does: a sample authored across a reference names paths in the
/// referenced prim's namespace, not the stage's.
#[test]
fn query_maps_sampled_expression() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0
def \"Original\"
{
    pathExpression e.timeSamples = {
        0: \"/Original/child//\",
    }
}
",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
def \"A\" (
    references = @./ref.usda@</Original>
)
{
}
",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/A.e")?;
    let at = usd::TimeCode::new(0.0);

    assert_eq!(
        usd::AttributeQuery::new(&attr).get_at::<sdf::PathExpression>(at)?,
        attr.get_at::<sdf::PathExpression>(at)?
    );
    assert_eq!(
        attr.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/A/child//"))
    );
    Ok(())
}

/// An expression read across an arc drops each path the arc brings elsewhere:
/// through a reference from `/I` to `/B`, `/I/C` names nothing of `/B`'s. The
/// default, a sample, the whole sample map and an array element agree, and the
/// expected text is what C++ 26.08 reads.
#[test]
fn expression_drops_displaced_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "B"
{
    pathExpression e = "/I/C /B/D /Z //x"
    pathExpression e.timeSamples = {
        1: "/I/C /B/D",
        2: "/B/D /Z",
    }
    pathExpression[] v = ["/I/C /B/D", "/I/C"]
    pathExpression n = "/B/D - /I/C"
    pathExpression w = "%/I:e %/B:e %:e /B/D"
}
def "I" (
    references = </B>
)
{
}
"#,
    )?;
    let text = |name: &str| -> Result<String> {
        let value = stage.attribute(format!("/I.{name}"))?.get::<sdf::PathExpression>()?;
        Ok(value.expect("an expression").to_string())
    };
    let mut rows = vec![
        ("e", text("e")?, "/I/D /Z //x"),
        ("n", text("n")?, "/I/D"),
        ("w", text("w")?, "%/I:e %:e /I/D"),
    ];
    let e = stage.attribute("/I.e")?;
    let map = e.time_samples()?.expect("samples");
    let metadata = e.metadata::<sdf::TimeSampleMap>("timeSamples")?.expect("samples");
    let flattened = stage.flatten()?;
    let flattened = flattened.attribute("/I.e")?.expect("the flattened attribute");
    let flattened = flattened.get::<sdf::TimeSampleMap>("timeSamples").expect("samples");
    for (index, expected) in ["/I/D", "/I/D /Z"].into_iter().enumerate() {
        let at = usd::TimeCode::new(index as f64 + 1.0);
        let sample = e.get_at::<sdf::PathExpression>(at)?.expect("a sample").to_string();
        rows.push(("sample", sample, expected));
        for (name, samples) in [("map", &map), ("metadata", &metadata), ("flattened", &flattened)] {
            let value = samples[index].1.clone();
            let value = value.try_as_path_expression().expect("an expression");
            rows.push((name, value.to_string(), expected));
        }
    }
    let v = stage.attribute("/I.v")?.get::<vt::Value>()?;
    let v = v.and_then(vt::Value::try_as_path_expression_vec).expect("expressions");
    rows.push(("v[0]", v[0].to_string(), "/I/D"));
    rows.push(("v[1]", v[1].to_string(), ""));
    let wrong: Vec<_> = rows.iter().filter(|(_, read, expected)| read != expected).collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
    Ok(())
}

/// The reader anchors a `default`. An expression in a sample or a dictionary of
/// this layer crosses the arc as written: a relative path stays relative, and
/// drops where the arc maps no path outside its source. A dictionary's entries
/// are mapped before a weaker dictionary merges in. The expected text is what
/// C++ 26.08 reads.
#[test]
fn expression_relative_path() -> Result<()> {
    const B: &str = r#"#usda 1.0
def "B" (
    customData = {
        dictionary d = {
            pathExpression e = "/I/C /B/D"
            pathExpression relative = "D"
        }
        pathExpression top = "/B/D"
    }
)
{
    pathExpression e = "D"
    pathExpression e.timeSamples = {
        1: "D",
        2: "/B/D",
    }
    pathExpression[] v.timeSamples = {
        1: ["D", "/I/C /B/D"],
    }
}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("b.usda"), B)?;
    let refs = r#"def "I" (
    references = </B>
    customData = {
        dictionary d = {
            pathExpression strong = "/B/D"
        }
    }
) {}
def "X" (references = @./b.usda@</B>) {}
"#;
    let stage = open_text(&dir, &format!("{B}{refs}"))?;
    let text = |value: vt::Value| value.try_as_path_expression().expect("an expression").to_string();
    // Of each prim: the default, the relative and the absolute sample, the
    // elements of the array sample, and the entries of the dictionary.
    for (prim, default, samples, array, entries) in [
        (
            "/B",
            "/B/D",
            ["D", "/B/D"],
            ["D", "/I/C /B/D"],
            ["/I/C /B/D", "D", "/B/D"],
        ),
        ("/I", "/I/D", ["D", "/I/D"], ["D", "/I/D"], ["/I/D", "D", "/I/D"]),
        ("/X", "/X/D", ["", "/X/D"], ["", "/X/D"], ["/X/D", "", "/X/D"]),
    ] {
        let e = stage.attribute(format!("{prim}.e").as_str())?;
        let read = e.get::<sdf::PathExpression>()?.expect("a default");
        assert_eq!(read.to_string(), default, "{prim}");
        let map = e.time_samples()?.expect("samples");
        let times: Vec<_> = map.iter().map(|(time, _)| *time).collect();
        assert_eq!(times, [1.0, 2.0], "{prim}");
        for ((time, value), expected) in map.into_iter().zip(samples) {
            assert_eq!(text(value), expected, "{prim} at {time}");
            let read = e.get_at::<sdf::PathExpression>(usd::TimeCode::new(time))?;
            assert_eq!(read.expect("a sample").to_string(), expected, "{prim} at {time}");
        }

        let v = stage.attribute(format!("{prim}.v").as_str())?;
        let map = v.time_samples()?.expect("samples");
        let read = v.get_at::<vt::Value>(usd::TimeCode::new(1.0))?.expect("a sample");
        for value in [map[0].1.clone(), read] {
            let read = value.try_as_path_expression_vec().expect("expressions");
            let read: Vec<_> = read.iter().map(ToString::to_string).collect();
            assert_eq!(read, array, "{prim}");
        }

        let data = stage
            .prim(prim)?
            .metadata::<vt::Value>("customData")?
            .and_then(vt::Value::try_as_dictionary)
            .expect("a dictionary");
        let inner = data["d"].clone().try_as_dictionary().expect("a dictionary");
        let read = [&inner["e"], &inner["relative"], &data["top"]].map(|value| text(value.clone()));
        let strong = inner.get("strong").map(|value| text(value.clone()));
        assert_eq!(strong.as_deref(), (prim == "/I").then_some("/B/D"), "{prim}");
        assert_eq!(read, entries, "{prim}");
    }
    Ok(())
}

/// An opinion the composition ignores does not end it: the sources it goes on
/// to draw on still reach the cached query and the sample times.
#[test]
fn chain_reads_past_ignored_opinion() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/s// %_\"
",
            "    int e = 3
",
            "    pathExpression e.timeSamples = {
        1: \"/y//\",
        2: \"/z//\",
    }
",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let at = usd::TimeCode::new(2.0);

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/s// /z//"))
    );
    assert_eq!(
        usd::AttributeQuery::new(&attr).get_at::<sdf::PathExpression>(at)?,
        attr.get_at::<sdf::PathExpression>(at)?
    );
    assert_eq!(attr.time_sample_times()?, vec![1.0, 2.0]);
    Ok(())
}

/// A weaker opinion authored as text is an expression like any other, so it
/// reaches the value in the root namespace: its patterns are anchored at the
/// prim that authored it and mapped across the arc that brought it in.
#[test]
fn text_opinion_maps_across_arc() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0
def \"Original\"
{
    token e = \"child//\"
}
",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
def \"A\" (
    references = @./ref.usda@</Original>
)
{
    pathExpression e = \"/A/strong// %_\"
}
",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;

    assert_eq!(
        stage.attribute("/A.e")?.get::<sdf::PathExpression>()?,
        Some(sdf::PathExpression::parse("/A/strong// /A/child//"))
    );
    Ok(())
}

/// A weaker opinion authored as text composes as an expression, so it is a
/// contributor; one of a kind that composes nothing is skipped without ending
/// the chain.
#[test]
fn chain_parses_text() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = expression_stack(
        dir.path(),
        &[
            ("pathExpression", "\"/a// %_\""),
            ("token", "\"/b//\""),
            ("pathExpression", "\"/c//\""),
        ],
    )?;
    let attr = stage.attribute("/A.expr")?;

    // The token parses into the `%_`, so it is what the value composed over.
    assert_eq!(
        attr.get::<sdf::PathExpression>()?,
        Some(sdf::PathExpression::parse("/a// /b//"))
    );
    let info = attr.resolve_info_at(None)?;
    assert_eq!(info.weaker_sources().len(), 1);
    assert!(
        info.weaker_sources()[0]
            .spec_site()
            .expect("a link names its spec")
            .layer
            .identifier()
            .ends_with("layer1.usda"),
        "the text opinion is the contributor"
    );
    Ok(())
}

/// A block ends the chain: it composes nothing itself, and nothing weaker is
/// reached.
#[test]
fn chain_ends_at_block() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = expression_stack(
        dir.path(),
        &[
            ("pathExpression", "\"/a// %_\""),
            ("pathExpression", "None"),
            ("pathExpression", "\"/c//\""),
        ],
    )?;
    let attr = stage.attribute("/A.expr")?;

    assert_eq!(
        attr.get::<sdf::PathExpression>()?,
        Some(sdf::PathExpression::parse("/a//")),
        "the surviving `%_` resolves to nothing"
    );
    assert!(attr.resolve_info_at(None)?.weaker_sources().is_empty());
    Ok(())
}

/// The chain follows the tier that answered rather than the time asked for: a
/// numeric-time query over a composing `default` chains, while a proximal one
/// — which answers which source would answer, not what went into a value —
/// reports none.
#[test]
fn chain_follows_tier() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = expression_stack(
        dir.path(),
        &[("pathExpression", "\"/a// %_\""), ("pathExpression", "\"/b//\"")],
    )?;
    let attr = stage.attribute("/A.expr")?;

    let info = attr.resolve_info_at(usd::TimeCode::new(5.0))?;
    assert_eq!(info.source(), usd::ResolveInfoSource::Default);
    assert_eq!(info.weaker_sources().len(), 1);
    assert!(attr.resolve_info()?.weaker_sources().is_empty());
    Ok(())
}

/// The head and its links are specs the property stack lists, in the same
/// relative order. The stack lists more — sites with no `default`, and the
/// opinions composition skipped — so this is containment, not equality.
#[test]
fn chain_matches_property_stack() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = expression_stack(
        dir.path(),
        &[
            ("pathExpression", "\"/a// %_\""),
            ("pathExpression", "\"/b// %_\""),
            ("pathExpression", "\"/c//\""),
        ],
    )?;
    let attr = stage.attribute("/A.expr")?;
    let info = attr.resolve_info_at(None)?;

    let stack = attr.property_stack()?;
    let mut composed = vec![info.spec_site().expect("the head names its spec").clone()];
    composed.extend(
        info.weaker_sources()
            .iter()
            .map(|link| link.spec_site().expect("a link names its spec").clone()),
    );

    let positions: Vec<usize> = composed
        .iter()
        .map(|site| {
            stack
                .iter()
                .position(|listed| listed == site)
                .expect("listed in the stack")
        })
        .collect();
    assert!(positions.windows(2).all(|pair| pair[0] < pair[1]), "{positions:?}");
    Ok(())
}

/// Samples are read whole rather than composed, so that tier answers alone.
#[test]
fn samples_have_no_chain() -> Result<()> {
    let stage = in_memory_stage()?;
    let samples = stage.define_prim("/S")?.create_attribute("x", "double")?;
    samples.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;

    let info = stage.attribute("/S.x")?.resolve_info_at(usd::TimeCode::new(0.0))?;
    assert_eq!(info.source(), usd::ResolveInfoSource::TimeSamples);
    assert!(info.weaker_sources().is_empty());
    Ok(())
}

/// A sample that composes nothing still closes: a weaker reference is a
/// composition token, and a read never hands one back.
#[test]
fn sampled_expression_closes() -> Result<()> {
    let stage = in_memory_stage()?;
    let expr = stage.define_prim("/S")?.create_attribute("e", "pathExpression")?;
    expr.set_at(sdf::PathExpression::parse("/s// %_"), usd::TimeCode::new(0.0))?;

    assert_eq!(
        stage
            .attribute("/S.e")?
            .get_at::<sdf::PathExpression>(usd::TimeCode::new(0.0))?,
        Some(sdf::PathExpression::parse("/s//"))
    );
    Ok(())
}

/// Composition crosses the tiers: a `default` whose `%_` outlives the layers
/// that hold `default`s draws on a weaker layer's time samples, and names that
/// tier as the link.
#[test]
fn chain_reaches_samples() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/strong// %_\"\n",
            "    pathExpression e.timeSamples = {\n        0: \"/sampled//\",\n    }\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let at = usd::TimeCode::new(0.0);

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/strong// /sampled//"))
    );
    let info = attr.resolve_info_at(at)?;
    assert_eq!(info.source(), usd::ResolveInfoSource::Default);
    let links = info.weaker_sources();
    assert_eq!(links.len(), 1);
    assert_eq!(links[0].source(), usd::ResolveInfoSource::TimeSamples);
    assert!(
        links[0]
            .spec_site()
            .is_some_and(|site| site.layer.identifier().ends_with("layer1.usda")),
        "{links:?}"
    );
    Ok(())
}

/// A value clip is a source like any other, so a composing `default` stronger
/// than the set draws on what the clip holds and names the clip as its link.
#[test]
fn chain_reaches_clip() -> Result<()> {
    let dir = tempfile::tempdir()?;
    // The clips are authored a layer below the composing opinion: a set is
    // consulted only at the layer that declared it, and a site that answers
    // never consults its own.
    write_clip_scene(
        dir.path(),
        r#"#usda 1.0

def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            asset manifestAssetPath = @./manifest.usda@
            double2[] active = [(0, 0)]
        }
    }
)
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e
}
"#,
        r#"#usda 1.0

def "Model"
{
    pathExpression e.timeSamples = {
        0: "/clipped//",
    }
}
"#,
    )?;
    let strong = dir.path().join("strong.usda");
    fs::write(
        &strong,
        r#"#usda 1.0
(
    subLayers = [@./root.usda@]
)

over "Model"
{
    pathExpression e = "/strong// %_"
}
"#,
    )?;
    let stage = Stage::open(strong.to_str().expect("utf-8 path"))?;
    let attr = stage.attribute("/Model.e")?;
    let at = usd::TimeCode::new(0.0);

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/strong// /clipped//"))
    );
    let info = attr.resolve_info_at(at)?;
    assert_eq!(info.source(), usd::ResolveInfoSource::Default);
    let links = info.weaker_sources();
    assert_eq!(links.len(), 1);
    assert_eq!(links[0].source(), usd::ResolveInfoSource::ValueClips);
    assert!(
        links[0]
            .spec_site()
            .is_some_and(|site| site.layer.identifier().ends_with("clip.usda")),
        "the link names the clip the value came from: {links:?}"
    );
    Ok(())
}

/// A site supplies one source: samples that answer there hide that site's own
/// `default`, so a composing sample draws on the next site rather than on the
/// opinion beside it (C++ moves to the next layer once a tier has answered).
#[test]
fn chain_skips_answered_site() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/beside//\"\n    pathExpression e.timeSamples = {\n        0: \"/sampled// %_\",\n    }\n",
            "    pathExpression e = \"/weak//\"\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let at = usd::TimeCode::new(0.0);

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/sampled// /weak//"))
    );
    let links = attr.resolve_info_at(at)?.weaker_sources().to_vec();
    assert_eq!(links.len(), 1);
    assert!(
        links[0]
            .spec_site()
            .is_some_and(|site| site.layer.identifier().ends_with("layer1.usda")),
        "the `default` beside the samples is not a source: {links:?}"
    );
    Ok(())
}

/// A cached query answers a composing value exactly as a direct read does: its
/// source is not one snapshot, because what the value draws on changes with
/// time.
#[test]
fn query_matches_composed_read() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/strong// %_\"\n",
            "    pathExpression e.timeSamples = {\n        0: \"/sampled//\",\n    }\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let at = usd::TimeCode::new(0.0);
    let query = usd::AttributeQuery::new(&attr);

    assert_eq!(
        query.get_at::<sdf::PathExpression>(at)?,
        attr.get_at::<sdf::PathExpression>(at)?
    );
    assert_eq!(
        query.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/strong// /sampled//"))
    );
    Ok(())
}

/// The same for a composing value a clip answers: the set is reached only
/// because the stronger value composes, and it still rules out a snapshot.
#[test]
fn sampled_expression_query_varies() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e.timeSamples = {\n        0: \"/a// %_\",\n        10: \"/b// %_\",\n    }\n",
            "    pathExpression e = \"/weak//\"\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let query = usd::AttributeQuery::new(&attr);

    for time in [0.0, 10.0] {
        let at = usd::TimeCode::new(time);
        assert_eq!(
            query.get_at::<sdf::PathExpression>(at)?,
            attr.get_at::<sdf::PathExpression>(at)?,
            "at {time}"
        );
    }
    assert_eq!(
        attr.get_at::<sdf::PathExpression>(usd::TimeCode::new(10.0))?,
        Some(sdf::PathExpression::parse("/b// /weak//"))
    );
    Ok(())
}

/// A value that composes over time samples is not constant, and a query that
/// names no time says so too — it reads past the composing source to find out,
/// without reporting the chain a timed query would.
#[test]
fn proximal_reports_varying() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/strong// %_\"\n",
            "    pathExpression e.timeSamples = {\n        0: \"/sampled//\",\n    }\n",
        ],
    )?;
    let info = stage.attribute("/A.e")?.resolve_info()?;

    assert_eq!(info.source(), usd::ResolveInfoSource::Default);
    assert!(info.value_source_might_be_time_varying());
    assert!(info.weaker_sources().is_empty(), "a proximal query builds no chain");
    Ok(())
}

/// A source that answers under a composing value but composes nothing into it
/// is no link: the chain names what the value is made of.
#[test]
fn chain_omits_foreign_kind() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/strong// %_\"\n",
            "    int e = 3\n",
            "    pathExpression e = \"/weak//\"\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;

    assert_eq!(
        attr.get::<sdf::PathExpression>()?,
        Some(sdf::PathExpression::parse("/strong// /weak//"))
    );
    let links = attr.resolve_info_at(None)?.weaker_sources().to_vec();
    assert_eq!(links.len(), 1, "the int composed nothing: {links:?}");
    assert!(
        links[0]
            .spec_site()
            .is_some_and(|site| site.layer.identifier().ends_with("layer2.usda")),
        "{links:?}"
    );
    Ok(())
}

/// A weaker source that supplies no value blocks nothing it never answered
/// for: the composing value that reached it is still the answer.
#[test]
fn chain_keeps_value_past_block() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = sublayer_stack(
        dir.path(),
        &[
            "    pathExpression e = \"/strong// %_\"\n",
            "    pathExpression e = None\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let info = attr.resolve_info_at(None)?;

    assert_eq!(
        attr.get::<sdf::PathExpression>()?,
        Some(sdf::PathExpression::parse("/strong//"))
    );
    assert_eq!(info.source(), usd::ResolveInfoSource::Default);
    assert!(!info.value_is_blocked(), "the block answered nothing");

    let sampled = tempfile::tempdir()?;
    let stage = sublayer_stack(
        sampled.path(),
        &[
            "    pathExpression e = \"/strong// %_\"\n",
            "    pathExpression e.timeSamples = {\n        0: None,\n    }\n",
        ],
    )?;
    let attr = stage.attribute("/A.e")?;
    let at = usd::TimeCode::new(0.0);
    let info = attr.resolve_info_at(at)?;

    assert_eq!(
        attr.get_at::<sdf::PathExpression>(at)?,
        Some(sdf::PathExpression::parse("/strong//"))
    );
    assert_eq!(info.source(), usd::ResolveInfoSource::Default);
    assert!(!info.value_is_blocked(), "the blocked samples answered nothing");
    Ok(())
}

/// Sites are visited in strength order, not partitioned by which layer stack
/// holds them: a weaker `specializes` authored in the root layer must not
/// outrank a stronger reference just because its layer is the root's.
#[test]
fn resolve_info_strength_order() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0
def \"S\"
{
    double x = 111.0
}
",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        concat!(
            "#usda 1.0
",
            "class \"C\"
{
    double x = 999.0
}
",
            "def \"A\" (
    references = @./ref.usda@</S>
    specializes = </C>
)
{
}
",
        ),
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let attr = stage.attribute("/A.x")?;
    // The reference supplies the value, so it must also be the site reported.
    assert_eq!(attr.get::<f64>()?, Some(111.0));
    assert_eq!(
        attr.resolve_info()?.node().map(pcp::ResolveNode::arc),
        Some(pcp::ArcType::Reference)
    );
    let stack: Vec<_> = attr.property_stack()?.into_iter().map(|site| site.path).collect();
    assert_eq!(stack, vec![sdf::path("/S.x")?, sdf::path("/C.x")?]);
    Ok(())
}

/// A blocked `timeSamples` field is an authored opinion. It blocks no value,
/// so `value_is_blocked` does not report it.
#[test]
fn blocked_field_is_authored() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    author_raw_field(&attr, sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock)?;

    let info = stage.attribute("/A.x")?.resolve_info()?;
    assert!(info.has_authored_value_opinion());
    assert!(!info.has_authored_value());
    assert!(!info.value_is_blocked());
    Ok(())
}

/// A blocked `timeSamples` field withholds samples, not the value: resolution
/// carries on to the `default` at the same site, as C++ does for a layer with
/// no samples.
#[test]
fn blocked_samples_fall_through() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    attr.set(vt::Value::Double(5.0))?;
    author_raw_field(&attr, sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock)?;

    let attr = stage.attribute("/A.x")?;
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(5.0));
    assert_eq!(attr.get::<f64>()?, Some(5.0));
    Ok(())
}

/// A clip set the walk never reaches is never composed, so a malformed
/// expression inside it raises no diagnostic on a locally-sourced read.
#[test]
fn shadowed_clip_stays_uncomposed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        concat!(
            "#usda 1.0
",
            "def \"Model\" (
",
            "    clips = {
",
            "        dictionary default = {
",
            "            asset[] assetPaths = [@`bad(`@]
",
            "            string primPath = \"/Model\"
",
            "            double2[] active = [(0, 0)]
",
            "        }
",
            "    }
",
            ")
{
    double size = 42.0
}
",
        ),
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    // The local `default` answers, so the clip set below it never composes.
    assert_eq!(
        stage.attribute("/Model.size")?.get_at::<f64>(usd::TimeCode::new(0.0))?,
        Some(42.0)
    );
    assert!(stage.composition_errors().is_empty());
    Ok(())
}

/// A default-time query resolves from `default` alone, but authored samples
/// are still an authored opinion and are reported as one.
#[test]
fn default_time_sees_samples() -> Result<()> {
    let stage = in_memory_stage()?;
    stage
        .define_prim("/A")?
        .create_attribute("x", "double")?
        .set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;

    let info = stage.attribute("/A.x")?.resolve_info_at(None)?;
    assert_eq!(info.source(), usd::ResolveInfoSource::None);
    assert!(!info.has_authored_value(), "no default answers at the default time");
    assert!(info.has_authored_value_opinion(), "the samples are authored");
    Ok(())
}

/// A map mixing real and blocked samples supplies a value at some times and
/// not others, so a timed resolve info has to interpolate rather than judge the
/// map as a whole — and it must agree with the value read at that same time.
#[test]
fn mixed_blocks_track_time() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
    attr.set_at(vt::Value::ValueBlock, usd::TimeCode::new(10.0))?;

    let attr = stage.attribute("/A.x")?;
    let live = attr.resolve_info_at(usd::TimeCode::new(0.0))?;
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(1.0));
    assert_eq!(live.source(), usd::ResolveInfoSource::TimeSamples);
    assert!(live.has_authored_value());
    assert!(!live.value_is_blocked());

    // Before the block the earlier sample holds, and the resolve info agrees.
    let held = attr.resolve_info_at(usd::TimeCode::new(5.0))?;
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(5.0))?, Some(1.0));
    assert_eq!(held.source(), usd::ResolveInfoSource::TimeSamples);
    assert!(!held.value_is_blocked());

    let blocked = attr.resolve_info_at(usd::TimeCode::new(10.0))?;
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(10.0))?, None);
    assert_eq!(blocked.source(), usd::ResolveInfoSource::None);
    assert!(!blocked.has_authored_value());
    assert!(blocked.value_is_blocked());

    // Without a time the map is a potential source: it does supply a value.
    assert_eq!(attr.resolve_info()?.source(), usd::ResolveInfoSource::TimeSamples);
    Ok(())
}

/// `Attribute::block` blocks the `default` and each authored sample in place,
/// so a sample map survives holding only blocks. It supplies no value at any
/// time, and the resolve info must say so rather than report a value source.
#[test]
fn blocked_values_report_block() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
    attr.set_at(vt::Value::Double(3.0), usd::TimeCode::new(10.0))?;
    attr.block()?;

    let attr = stage.attribute("/A.x")?;
    let at = usd::TimeCode::new(5.0);
    assert_eq!(attr.get_at::<f64>(at)?, None);

    let info = attr.resolve_info_at(at)?;
    assert_eq!(info.source(), usd::ResolveInfoSource::None);
    assert!(!info.has_authored_value(), "no value survives, matching get_at");
    assert!(info.value_is_blocked());
    assert!(info.has_authored_value_opinion());
    Ok(())
}

/// A blocked `timeSamples` field withholds samples from every weaker opinion
/// too, so the introspection queries agree with the composed sample map.
#[test]
fn blocked_samples_hide_weaker() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("sub.usda"),
        "#usda 1.0
def \"A\"
{
    double x.timeSamples = { 0: 9.0 }
}
",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
(
    subLayers = [@./sub.usda@]
)
def \"A\"
{
}
",
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let attr = stage.create_attribute("/A.x", "double")?;
    author_raw_field(&attr, sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock)?;

    let attr = stage.attribute("/A.x")?;
    assert_eq!(attr.time_samples()?, None);
    assert!(attr.time_sample_times()?.is_empty());
    assert_eq!(attr.num_time_samples()?, 0);
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(0.0))?, None);
    Ok(())
}

/// An empty sample map is no more a source than an absent field, so a weaker
/// `default` still answers and the reported source agrees with the count.
#[test]
fn empty_samples_no_source() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/B")?.create_attribute("y", "double")?;
    attr.set(vt::Value::Double(7.0))?;
    author_raw_field(
        &attr,
        sdf::FieldKey::TimeSamples.as_str(),
        vt::Value::TimeSamples(vec![]),
    )?;

    let attr = stage.attribute("/B.y")?;
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(7.0));
    assert_eq!(attr.num_time_samples()?, 0);
    assert_eq!(attr.resolve_info()?.source(), usd::ResolveInfoSource::Default);
    Ok(())
}

/// A prim outside the population mask reports no sample times and a zero count,
/// matching the masked behavior of value resolution.
#[test]
fn time_sample_times_masked() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/B"])?)
        .in_memory("anon.usda")?;
    // The stage composes nothing at `/A`, so a stage-tier write there has no
    // declaration to validate against; the samples go onto the layer.
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/A", sdf::Specifier::Def, "")?;
        let mut x = sdf::AttributeSpec::new(e.data_mut(), "/A.x", "double", sdf::Variability::Varying, true)?;
        x.set_time_sample(0.0, vt::Value::Double(1.0))?;
        x.set_time_sample(10.0, vt::Value::Double(3.0))?;
        Ok(())
    })?;
    stage.define_prim("/B")?.create_attribute("y", "double")?;

    let masked = stage.attribute("/A.x")?;
    assert!(masked.time_sample_times()?.is_empty());
    assert_eq!(masked.num_time_samples()?, 0);
    Ok(())
}

/// An arc target on an instance-proxy path redirects to the shared prototype:
/// it finds the arc authored inside the prototype and maps in the namespace of
/// the instance the prototype composes as.
#[test]
fn edit_target_for_instance_proxy() -> Result<()> {
    let stage = Stage::open(fixture_path("instancing_nested_reference.usda"))?;
    let proxy = sdf::path("/World/Inst/OtherChild")?;
    let target = stage.edit_target_for_node(&proxy, EditTargetArc::Reference)?;
    assert!(target.layer_identifier().ends_with("instancing_nested_reference.usda"));

    // The prototype composes as the instance, whose paths alone reach the arc's
    // source, as in C++.
    let proto = stage
        .prim("/World/Inst")?
        .prototype()?
        .expect("instance has a prototype");
    let proto_child = proto.append_path(sdf::path("OtherChild")?)?;
    assert_eq!(target.map_to_spec_path(&proxy), Some(sdf::path("/Other/OtherChild")?));
    assert_eq!(target.map_to_spec_path(&proto_child), Some(proto_child));
    Ok(())
}

// --- Value clips (spec 12.3.4) ---

fn clip_asset(name: &str) -> String {
    format!(
        "{}vendor/core-spec-supplemental-release_dec2025/value_resolution/tests/assets/{name}/entry.usd",
        env!("CARGO_WORKSPACE_DIR")
    )
}

/// A clip read opens only the clips it needs: an unparseable clip that is
/// never active, or that activates past the queried times, leaves the value
/// read from the other clip intact.
#[test]
fn clip_reads_needed_assets() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("manifest.usda"),
        "#usda 1.0\ndef \"Model\" {\n float size\n}\n",
    )?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\ndef \"Model\" {\n float size.timeSamples = {0: 1, 20: 3}\n}\n",
    )?;
    fs::write(dir.path().join("bad.usda"), "#usda 1.0\ndef !!!")?;
    for active in ["[(0, 0), (10, 0)]", "[(0, 0), (100, 1)]"] {
        fs::write(
            dir.path().join("root.usda"),
            format!(
                r#"#usda 1.0
def "Model" (
    clips = {{
        dictionary default = {{
            asset[] assetPaths = [@a.usda@, @bad.usda@]
            asset manifestAssetPath = @manifest.usda@
            string primPath = "/Model"
            double2[] active = {active}
        }}
    }}
) {{
    float size
}}
"#
            ),
        )?;
        let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
        for (time, expected) in [(0.0, 1.0), (5.0, 1.5), (10.0, 2.0)] {
            assert_eq!(value_f64(&stage, "/Model.size", time), Some(expected), "{active}");
        }
    }
    Ok(())
}

fn value_f64(stage: &Stage, attr: &str, time: f64) -> Option<f64> {
    match stage
        .attribute(attr)
        .unwrap()
        .get_at::<vt::Value>(usd::TimeCode::new(time))
        .expect("value_at")
    {
        Some(vt::Value::Float(v)) => Some(v as f64),
        Some(vt::Value::Double(v)) => Some(v),
        Some(vt::Value::Int64(v)) => Some(v as f64),
        _ => None,
    }
}

fn write_clip_scene(dir: &std::path::Path, root_body: &str, manifest_body: &str, clip_body: &str) -> Result<String> {
    fs::write(dir.join("root.usda"), root_body)?;
    fs::write(dir.join("manifest.usda"), manifest_body)?;
    fs::write(dir.join("clip.usda"), clip_body)?;
    Ok(dir.join("root.usda").to_string_lossy().into_owned())
}

/// A clip that cannot be opened contributes nothing rather than failing the
/// read: the set still resolves from the clips that did open, at every time, and
/// the unreadable clip is reported as a composition error rather than silently
/// dropping what it carried.
///
/// Because a manifest synthesized while a clip was missing is never reused, the
/// clip is picked up as soon as it can be opened — a sequence still being
/// written does not poison the stage for its lifetime. `extra` is what pins
/// that: only the late clip declares it, so it can resolve only if the manifest
/// was regenerated.
#[test]
fn clip_missing_asset_recovers() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("clip0.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 1 }\n}\n",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip0.usda@, @./clip1.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1)]
        }
    }
)
{
    float size
    float extra
}
"#,
    )?;

    let root = dir.path().join("root.usda").to_string_lossy().into_owned();
    let stage = Stage::open(&root)?;
    // clip1.usda does not exist yet: the read succeeds on clip0's window.
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(1.0));
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), None);
    assert_eq!(value_f64(&stage, "/Model.extra", 10.0), None);
    assert!(stage.composition_errors().iter().any(
        |error| matches!(error, openusd::pcp::CompositionDiagnostic::UnreadableClip { asset_path, .. }
                                  if asset_path.contains("clip1.usda"))
    ));

    fs::write(
        dir.path().join("clip1.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 10: 2 }\n    float extra.timeSamples = { 10: 7 }\n}\n",
    )?;
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), Some(2.0));
    // Only the late clip declares `extra`, so this resolves only because the
    // incomplete manifest was regenerated rather than reused.
    assert_eq!(value_f64(&stage, "/Model.extra", 10.0), Some(7.0));
    Ok(())
}

/// A manifest value block at a clip's activation time is the author's statement
/// that the clip carries no samples for the attribute, and the gap search under
/// `interpolateMissingClipValues` honours it without opening that clip — which
/// is the whole point of authoring blocks. The empty clip at stage 10 leaves a
/// gap at `t = 15`; the forward bracket is normally clipC at stage 20, but a
/// block there sends the search on to clipD at stage 30 instead. The manifest
/// wins over what clipC actually holds, so the two answers differ.
#[test]
fn clip_manifest_block_skips_clip() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for (name, body) in [
        ("clipA.usda", "float size.timeSamples = { 0: 0.0 }"),
        ("clipB.usda", ""),
        ("clipC.usda", "float size.timeSamples = { 20: 100.0 }"),
        ("clipD.usda", "float size.timeSamples = { 30: 300.0 }"),
    ] {
        fs::write(
            dir.path().join(name),
            format!("#usda 1.0\ndef \"Model\"\n{{\n    {body}\n}}\n"),
        )?;
    }
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clipA.usda@, @./clipB.usda@, @./clipC.usda@, @./clipD.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1), (20, 2), (30, 3)]
            bool interpolateMissingClipValues = true
        }
    }
)
{
    float size
}
"#,
    )?;
    let root = dir.path().join("root.usda").to_string_lossy().into_owned();

    // Unblocked: the gap at 15 brackets clipA's 0 at stage 0 and clipC's 100 at
    // stage 20, and reading clipC's own window returns what it holds.
    fs::write(
        dir.path().join("manifest.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
    )?;
    let stage = Stage::open(&root)?;
    assert_eq!(value_f64(&stage, "/Model.size", 15.0), Some(75.0));
    assert_eq!(value_f64(&stage, "/Model.size", 20.0), Some(100.0));
    // The value comes from clipC, so the stack names it.
    let stack = stack_layers(
        stage
            .attribute("/Model.size")?
            .property_stack_at(usd::TimeCode::new(20.0))?,
    );
    assert!(stack.iter().any(|layer| layer.ends_with("clipC.usda")), "{stack:?}");

    // Blocked at clipC's activation time, the forward bracket becomes clipD's
    // 300 at stage 30 — and reading inside clipC's own window honours the same
    // block instead of returning the 100 the clip holds, so the two paths agree
    // on what clipC contributes.
    fs::write(
        dir.path().join("manifest.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 20: None }\n}\n",
    )?;
    // The manifest excludes clipC even when opening that asset would fail.
    fs::write(dir.path().join("clipC.usda"), "#usda 1.0\ndef !!!")?;
    let stage = Stage::open(&root)?;
    assert_eq!(value_f64(&stage, "/Model.size", 15.0), Some(150.0));
    assert_eq!(value_f64(&stage, "/Model.size", 20.0), Some(200.0));
    // The block excludes clipC from sourcing the attribute, so the stack has to
    // exclude it too rather than name a clip the value never came from.
    let stack = stack_layers(
        stage
            .attribute("/Model.size")?
            .property_stack_at(usd::TimeCode::new(20.0))?,
    );
    assert!(stack.iter().any(|layer| layer.ends_with("manifest.usda")), "{stack:?}");
    assert!(!stack.iter().any(|layer| layer.ends_with("clipC.usda")), "{stack:?}");
    Ok(())
}

/// Value-clip sample times surface through the introspection accessors (spec
/// 12.3.4): the template set schedules clip.1 at stage 1 and clip.2 at stage 2,
/// so `/Model.size` — which authors no local `timeSamples` — reports those.
#[test]
fn clip_time_samples_gathered() -> Result<()> {
    let stage = Stage::open(fixture_path("clip_template/root.usda"))?;
    let size = stage.attribute("/Model.size")?;
    assert_eq!(size.time_sample_times()?, vec![1.0, 2.0]);
    assert_eq!(size.num_time_samples()?, 2);
    assert!(size.might_be_time_varying()?);
    assert_eq!(size.time_samples_in(1.5..=3.0)?, vec![2.0]);
    Ok(())
}

/// A clip set that sources an attribute and schedules more than one clip
/// might vary whatever its clips hold, so `might_be_time_varying` answers from
/// the manifest and the schedule: clips that would fail to open are never
/// read.
#[test]
fn clip_varying_skips_clips() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_two_clip_scene(dir.path(), UNREADABLE_CLIP, "[(0, 0), (10, 1)]")?;
    let stage = Stage::open(&root)?;
    assert!(stage.attribute("/Model.size")?.might_be_time_varying()?);
    Ok(())
}

/// A clip listed in `assetPaths` but never scheduled by `active` is never
/// read, as C++ builds a set's clips from its schedule: an unreadable one does
/// not fail a query that reads the set's samples.
#[test]
fn clip_unscheduled_never_read() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let clip = "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 5.0, 1: 6.0 }\n}\n";
    let root = write_two_clip_scene(dir.path(), clip, "[(0, 0)]")?;
    let stage = Stage::open(&root)?;
    let size = stage.attribute("/Model.size")?;
    assert_eq!(size.num_time_samples()?, 2);
    assert!(size.might_be_time_varying()?);
    Ok(())
}

/// A clip layer that fails to parse, so a test fails if it is ever read.
const UNREADABLE_CLIP: &str = "#usda 1.0\ndef !!!";

/// Writes a root whose `/Model` sources `size` from a clip set over
/// `clipA.usda` (holding `clip_a`) and an unreadable `clipB.usda`, scheduled
/// by `active`, with an authored manifest. Returns the root's path.
fn write_two_clip_scene(dir: &FsPath, clip_a: &str, active: &str) -> Result<String> {
    fs::write(dir.join("clipA.usda"), clip_a)?;
    fs::write(dir.join("clipB.usda"), UNREADABLE_CLIP)?;
    fs::write(
        dir.join("manifest.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
    )?;
    let root = format!(
        r#"#usda 1.0
def "Model" (
    clips = {{
        dictionary default = {{
            asset[] assetPaths = [@./clipA.usda@, @./clipB.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = {active}
        }}
    }}
)
{{
    float size
}}
"#
    );
    fs::write(dir.join("root.usda"), root)?;
    Ok(dir.join("root.usda").to_string_lossy().into_owned())
}

/// With `interpolateMissingClipValues`, `time_sample_times` reports the
/// activation boundary of a declared but empty middle clip, and values
/// interpolate across it (spec 12.3.4.7).
#[test]
fn clip_interpolate_missing_boundary_is_a_sample() -> Result<()> {
    let stage = Stage::open(fixture_path("clip_missing_interp/root.usda"))?;
    let size = stage.attribute("/Model.size")?;
    // clipA@0, the empty-clip boundary at 10, and clipC@20.
    assert_eq!(size.time_sample_times()?, vec![0.0, 10.0, 20.0]);
    // Values interpolate across the switch at 10, as C++ resolves them.
    let before = value_f64(&stage, "/Model.size", 9.999).unwrap();
    assert!((before - 49.995).abs() < 1e-4, "{before}");
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), Some(50.0));
    Ok(())
}

/// A clip overrides a referenced attribute that has no local opinion: the
/// clip's samples win over the reference's (spec 12.3.4.5).
#[test]
fn clip_basic_overrides_reference() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_basic"))?;
    // clip.usd authors size = stage time; the reference authors negatives.
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), Some(10.0));
    assert_eq!(value_f64(&stage, "/Model.size", 7.0), Some(7.0)); // interpolated
    Ok(())
}

/// An attribute resolved through value clips routes the query through the full
/// resolution path (clips are time-dependent), so the query reproduces `get_at`
/// at every time code.
#[test]
fn query_clip_fallback() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_basic"))?;
    let attr = stage.attribute("/Model.size")?;
    let q = attr.query();
    for t in [0.0, 7.0, 10.0, 15.0] {
        assert_eq!(
            q.get_at::<vt::Value>(usd::TimeCode::new(t))?,
            attr.get_at(usd::TimeCode::new(t))?
        );
    }
    assert_eq!(q.get_at::<f32>(usd::TimeCode::new(7.0))?, Some(7.0));
    Ok(())
}

/// A query over clips opens only the clip active at the time it reads: one
/// that would fail to open, scheduled at another time, is never read.
#[test]
fn query_clip_opens_active() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let clip = "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 5.0 }\n}\n";
    let root = write_two_clip_scene(dir.path(), clip, "[(0, 0), (10, 1)]")?;
    let stage = Stage::open(&root)?;
    let q = stage.attribute("/Model.size")?.query();
    assert_eq!(q.get_at::<f32>(usd::TimeCode::new(0.0))?, Some(5.0));
    Ok(())
}

/// Local time samples beat clips; a clip beats a referenced attribute that
/// has no local opinion (spec 12.3.4.5).
#[test]
fn clip_strength_local_vs_reference() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_advanced"))?;
    // `local` has a local opinion → local wins (10, not the clip's -10).
    assert_eq!(value_f64(&stage, "/Model.local", 10.0), Some(10.0));
    // `ref` has no local opinion → the clip wins (-10, not the reference's 10).
    assert_eq!(value_f64(&stage, "/Model.ref", 10.0), Some(-10.0));
    Ok(())
}

#[test]
fn clip_local_default_wins() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float localDefault = 3
}
"#,
        r#"#usda 1.0
def "Model"
{
    float localDefault
}
"#,
        r#"#usda 1.0
def "Model"
{
    float localDefault.timeSamples = {
        0: 7
    }
}
"#,
    )?;

    let stage = Stage::open(&root)?;
    assert_eq!(value_f64(&stage, "/Model.localDefault", 0.0), Some(3.0));
    Ok(())
}

/// A local `default` shadows a value clip in introspection just as it does in
/// value resolution (spec 12.3.4.5): the value is the constant default, so the
/// attribute reports no sample times and is not time-varying — the clip's
/// schedule must not leak through.
#[test]
fn clip_local_default_no_time_samples() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float localDefault = 3
}
"#,
        r#"#usda 1.0
def "Model"
{
    float localDefault
}
"#,
        r#"#usda 1.0
def "Model"
{
    float localDefault.timeSamples = {
        0: 7,
        5: 9,
    }
}
"#,
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.localDefault")?;
    assert_eq!(value_f64(&stage, "/Model.localDefault", 0.0), Some(3.0));
    assert!(attr.time_sample_times()?.is_empty());
    assert_eq!(attr.num_time_samples()?, 0);
    assert!(!attr.might_be_time_varying()?);
    Ok(())
}

/// A constant local `default` shadows a multi-clip set: `value_at` is the
/// constant default at every time, so `value_might_be_time_varying` must be
/// false even though the shadowed clip set switches active clips. The clip
/// schedule is only consulted once clips are the winning source.
#[test]
fn clip_shadowed_default_not_varying() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@, @./clip.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1)]
        }
    }
)
{
    float size = 3
}
"#,
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 7, 5: 9 }\n}\n",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(3.0));
    assert_eq!(value_f64(&stage, "/Model.size", 12.0), Some(3.0));
    assert!(attr.time_sample_times()?.is_empty());
    assert!(!attr.might_be_time_varying()?);
    Ok(())
}

/// A manifest-less clip set sources only attributes its clips actually author.
/// `size` (authored by the clip) reports the clip sample times, while `other`
/// (not authored) reports none rather than the clip's activation schedule —
/// matching the fall-through in value resolution.
#[test]
fn clip_manifestless_unauthored_no_times() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("clip.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 10, 4: 20 }\n}\n",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float size
    float other
}
"#,
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    // The clip authors `size`, so its sample times surface.
    assert_eq!(stage.attribute("/Model.size")?.time_sample_times()?, vec![0.0, 4.0]);
    // The clip never authors `other`: no spurious clip-boundary sample times.
    let other = stage.attribute("/Model.other")?;
    assert!(other.time_sample_times()?.is_empty());
    assert_eq!(other.num_time_samples()?, 0);
    Ok(())
}

/// A manifest-less set participates only via the clips its `active` schedule
/// names. Here `active` selects only the empty clip while an unscheduled clip
/// authors samples, so `value_at` falls through to the referenced `timeSamples`
/// — and introspection must surface those arc times, not the empty clip's none.
#[test]
fn clip_manifestless_unscheduled_clip() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("sampled.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 1, 4: 2 }\n}\n",
    )?;
    fs::write(dir.path().join("empty.usda"), "#usda 1.0\ndef \"Model\"\n{\n}\n")?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0\n(\n    defaultPrim = \"Model\"\n)\ndef \"Model\"\n{\n    float size.timeSamples = { 5: 50, 8: 80 }\n}\n",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    references = @./ref.usda@
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./sampled.usda@, @./empty.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 1)]
        }
    }
)
{
    float size
}
"#,
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    let size = stage.attribute("/Model.size")?;
    // The scheduled clip (index 1) is empty, so the set does not source `size`;
    // introspection reports the reference arc's times, agreeing with value_at.
    assert_eq!(size.time_sample_times()?, vec![5.0, 8.0]);
    assert_eq!(value_f64(&stage, "/Model.size", 5.0), Some(50.0));
    assert_eq!(value_f64(&stage, "/Model.size", 8.0), Some(80.0));
    Ok(())
}

/// A clip set that authors no manifest gets one synthesized from its clips, so
/// clip0's `size` samples make the set own the attribute. Each clip reports the
/// stage time it activates at — 0 and 10 — while clip0's lone sample maps to
/// stage 50, outside its `[0, 10)` window, and clip1 authors none.
///
/// clip0 holds its sample back over its window, and from the switch at 10 the
/// empty clip1 is active: the set answers authoritatively that there is no
/// value, rather than deferring to the reference's `999`.
#[test]
fn clip_manifestless_held_boundary() -> Result<()> {
    let stage = Stage::open(fixture_path("clip_manifestless_held/root.usda"))?;
    let size = stage.attribute("/Model.size")?;
    assert_eq!(size.time_sample_times()?, vec![0.0, 10.0]);
    assert_eq!(size.num_time_samples()?, 2);
    assert!(size.might_be_time_varying()?);
    assert_eq!(value_f64(&stage, "/Model.size", 5.0), Some(50.0));
    assert_eq!(value_f64(&stage, "/Model.size", 9.999), Some(50.0));
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), None);
    Ok(())
}

/// A manifest-less clip set with an empty interior window reports that window's
/// boundary too: clip0 and clip2 author samples, the middle clip authors
/// nothing, and `value_at` changes at each boundary, so all are reported.
#[test]
fn clip_manifestless_interior_empty() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("clip0.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 0: 0, 2: 2 }\n}\n",
    )?;
    fs::write(dir.path().join("clip1.usda"), "#usda 1.0\ndef \"Model\"\n{\n}\n")?;
    fs::write(
        dir.path().join("clip2.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 20: 20, 22: 22 }\n}\n",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    defaultPrim = "Model"
)
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip0.usda@, @./clip1.usda@, @./clip2.usda@]
            string primPath = "/Model"
            double2[] active = [(0, 0), (10, 1), (20, 2)]
        }
    }
)
{
    float size
}
"#,
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    let size = stage.attribute("/Model.size")?;
    // clip0's samples, the empty middle window's boundary at 10, clip2's samples.
    assert_eq!(size.time_sample_times()?, vec![0.0, 2.0, 10.0, 20.0, 22.0]);
    // value_at changes at every reported time: held 2 up to the empty window,
    // None across it, clip2's samples from 20.
    assert_eq!(value_f64(&stage, "/Model.size", 5.0), Some(2.0));
    assert_eq!(value_f64(&stage, "/Model.size", 9.999), Some(2.0));
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), None);
    assert_eq!(value_f64(&stage, "/Model.size", 20.0), Some(20.0));
    Ok(())
}

/// Local `timeSamples` shadow a value clip in introspection just as in value
/// resolution (spec 12.3.4.5): `time_sample_times` reports the local sample
/// times, not the clip's, and `value_at` reads the local samples — the two
/// agree on which source wins.
#[test]
fn clip_local_timesamples_shadow_clips() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float size.timeSamples = {
        0: 1,
        10: 3,
    }
}
"#,
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = { 1: 100, 5: 500 }\n}\n",
    )?;

    let stage = Stage::open(&root)?;
    let size = stage.attribute("/Model.size")?;
    // Local timeSamples win: their times are reported, not the clip's {1, 5}.
    assert_eq!(size.time_sample_times()?, vec![0.0, 10.0]);
    assert_eq!(size.num_time_samples()?, 2);
    // value_at agrees: the local samples drive the value (1 and 3 at their
    // times), not the clip's 100 / 500 — so introspection and resolution pick
    // the same source.
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(1.0));
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), Some(3.0));
    Ok(())
}

#[test]
fn clip_anchor_sublayer() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::create_dir(dir.path().join("sub"))?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    subLayers = [@./sub/weak.usda@]
)

over "Model" (
    clips = {
        dictionary default = {
            double2[] times = [(0, 0)]
        }
    }
)
{
}
"#,
    )?;
    fs::write(
        dir.path().join("sub").join("weak.usda"),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float size
}
"#,
    )?;
    fs::write(
        dir.path().join("sub").join("manifest.usda"),
        r#"#usda 1.0
def "Model"
{
    float size
}
"#,
    )?;
    fs::write(
        dir.path().join("sub").join("clip.usda"),
        r#"#usda 1.0
def "Model"
{
    float size.timeSamples = {
        0: 7
    }
}
"#,
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(7.0));
    Ok(())
}

#[test]
fn clip_anchor_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::create_dir(dir.path().join("asset"))?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
def "ShotModel" (
    references = @./asset/model.usda@</Model>
)
{
}
"#,
    )?;
    fs::write(
        dir.path().join("asset").join("model.usda"),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float size
}
"#,
    )?;
    fs::write(
        dir.path().join("asset").join("manifest.usda"),
        r#"#usda 1.0
def "Model"
{
    float size
}
"#,
    )?;
    fs::write(
        dir.path().join("asset").join("clip.usda"),
        r#"#usda 1.0
def "Model"
{
    float size.timeSamples = {
        0: 7
    }
}
"#,
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    assert_eq!(value_f64(&stage, "/ShotModel.size", 0.0), Some(7.0));
    Ok(())
}

/// A clip set is consulted where it is introduced, so a `default` at a stronger
/// reference node outranks it (C++ `_ClipsApplyToNode`, checked as the walk
/// reaches each site).
#[test]
fn clip_loses_to_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_split_clip_scene(dir.path(), STRONG_PLAIN, WEAK_CLIPPED)?;

    let stage = Stage::open(&root)?;
    assert_eq!(value_f64(&stage, "/A.size", 0.0), Some(3.0));
    Ok(())
}

/// The same pairing the other way up: the clip is introduced at the stronger
/// reference, so it outranks the weaker node's `default`.
#[test]
fn clip_beats_weaker_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_split_clip_scene(dir.path(), STRONG_CLIPPED, WEAK_PLAIN)?;

    let stage = Stage::open(&root)?;
    assert_eq!(value_f64(&stage, "/A.size", 0.0), Some(7.0));

    // The winning site is the node the clip set was introduced at.
    let info = stage.attribute("/A.size")?.resolve_info_at(usd::TimeCode::new(0.0))?;
    assert_eq!(info.source(), usd::ResolveInfoSource::ValueClips);
    assert_eq!(
        info.node().map(pcp::ResolveNode::arc),
        Some(pcp::ArcType::Reference),
        "a clip-sourced value names the node that introduced the set"
    );
    Ok(())
}

/// The value queries are five views of one strength-ordered walk, so for any
/// attribute at any time they have to agree about which source answered.
///
/// Every regression this file pins was one view drifting from another — a
/// blocked map the read fell through but the sample count still reported, a
/// clip that outranked a stronger opinion in the value alone. Checking the
/// invariants across a table of shapes catches the next one without needing to
/// have predicted it.
#[test]
fn value_queries_agree() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let clipped = write_clip_scene(
        dir.path(),
        &clipped_model_body("    float size\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = {\n        0: 7.0\n    }\n}\n",
    )?;
    let layered = tempfile::tempdir()?;
    fs::write(
        layered.path().join("sub.usda"),
        "#usda 1.0\ndef \"A\"\n{\n    double x.timeSamples = { 0: 2.0 }\n}\n",
    )?;
    fs::write(
        layered.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\ndef \"A\"\n{\n    double x = 1.0\n}\n",
    )?;

    let cases: Vec<(&str, Stage, &str)> = vec![
        ("declared but unauthored", authored_shape(|_| Ok(()))?, "/A.x"),
        (
            "plain default",
            authored_shape(|attr| {
                attr.set(vt::Value::Double(1.0))?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            "plain samples",
            authored_shape(|attr| {
                attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
                attr.set_at(vt::Value::Double(3.0), usd::TimeCode::new(10.0))?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            "blocked default",
            authored_shape(|attr| {
                attr.set(vt::Value::Double(1.0))?;
                attr.set(vt::Value::ValueBlock)?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            "blocked timeSamples field",
            authored_shape(|attr| {
                attr.set(vt::Value::Double(5.0))?;
                author_raw_field(&attr, sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock)?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            "every sample blocked",
            authored_shape(|attr| {
                attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
                attr.set_at(vt::Value::Double(3.0), usd::TimeCode::new(10.0))?;
                attr.block()?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            "mixed blocked samples",
            authored_shape(|attr| {
                attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
                attr.set_at(vt::Value::ValueBlock, usd::TimeCode::new(10.0))?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            "empty sample map",
            authored_shape(|attr| {
                attr.set(vt::Value::Double(1.0))?;
                author_raw_field(
                    &attr,
                    sdf::FieldKey::TimeSamples.as_str(),
                    vt::Value::TimeSamples(Vec::new()),
                )?;
                Ok(())
            })?,
            "/A.x",
        ),
        ("clip sourced", Stage::open(&clipped)?, "/Model.size"),
        (
            "default hides weaker samples",
            Stage::open(layered.path().join("root.usda").to_str().unwrap())?,
            "/A.x",
        ),
    ];

    for (name, stage, path) in cases {
        for time in [-5.0, 0.0, 5.0, 10.0, 20.0] {
            assert_queries_agree(&stage, path, time, name);
        }
    }
    Ok(())
}

/// A stage holding one `double /A.x` shaped by `author`.
fn authored_shape(author: impl FnOnce(usd::Attribute) -> Result<()>) -> Result<Stage> {
    let stage = in_memory_stage()?;
    author(stage.define_prim("/A")?.create_attribute("x", "double")?)?;
    Ok(stage)
}

/// Asserts the invariants tying the value queries to one another at `time`.
///
/// The introspection queries (`num_time_samples`, `time_sample_times`,
/// `value_might_be_time_varying`) name no time, so they are checked against the
/// timeless `resolve_info`; the per-time queries against `resolve_info_at`.
fn assert_queries_agree(stage: &Stage, path: &str, time: f64, case: &str) {
    let at = usd::TimeCode::new(time);
    let attr = stage.attribute(path).expect("attribute");
    let where_ = format!("{case} at t={time}");

    let proximal = attr.resolve_info().expect("resolve_info");
    let count = attr.num_time_samples().expect("num_time_samples");
    let times = attr.time_sample_times().expect("time_sample_times");
    assert_eq!(times.len(), count, "{where_}: sample times and count disagree");
    // A clip set that owns the attribute and blocks it is reported as the
    // block, while it lists its times as one that supplies values does (C++
    // names the set the source either way).
    let clips_block = proximal.blocked_by() == Some(usd::ResolveInfoSource::ValueClips);
    if count > 0 {
        assert!(
            matches!(
                proximal.source(),
                usd::ResolveInfoSource::TimeSamples | usd::ResolveInfoSource::ValueClips
            ) || clips_block,
            "{where_}: {count} samples reported but the source is {:?}",
            proximal.source()
        );
    }
    if attr.might_be_time_varying().expect("time varying") {
        assert!(
            proximal.value_source_might_be_time_varying(),
            "{where_}: the attribute varies but its source cannot"
        );
    }

    let info = attr.resolve_info_at(at).expect("resolve_info_at");
    let value = attr.get_at::<vt::Value>(at).expect("get_at");
    assert_eq!(
        value.is_some(),
        info.source() != usd::ResolveInfoSource::None,
        "{where_}: the read and the reported source disagree ({:?})",
        info.source()
    );
    if info.has_authored_value() {
        assert!(value.is_some(), "{where_}: an authored value that reads back as none");
        assert!(
            !info.value_is_blocked(),
            "{where_}: an authored value cannot be blocked"
        );
    }
    if info.has_authored_value_opinion() {
        assert!(
            !attr.property_stack_at(at).expect("property_stack_at").is_empty(),
            "{where_}: an authored opinion with no spec in the stack"
        );
    }
}

/// A `timeSamples` field that holds no usable sample map is no opinion at all,
/// and every query mode has to agree about that.
///
/// An empty map is not a source (C++ requires a layer to hold at least one
/// sample), and a field holding some other type is not a sample opinion either.
/// Reporting one as authored at the default time alone would make
/// `has_authored_value_opinion` depend on how the caller asked rather than on
/// what the layers hold.
#[test]
fn unusable_samples_unauthored() -> Result<()> {
    for field in [
        vt::Value::TimeSamples(Vec::new()),
        vt::Value::String("not a sample map".into()),
    ] {
        let stage = in_memory_stage()?;
        let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
        author_raw_field(&attr, sdf::FieldKey::TimeSamples.as_str(), field.clone())?;

        let attr = stage.attribute("/A.x")?;
        let modes = [
            ("proximal", attr.resolve_info()?),
            ("default time", attr.resolve_info_at(None)?),
            ("numeric time", attr.resolve_info_at(usd::TimeCode::new(0.0))?),
        ];
        for (mode, info) in modes {
            assert!(
                !info.has_authored_value_opinion(),
                "{field:?} reported as authored by the {mode} query"
            );
            assert_eq!(info.source(), usd::ResolveInfoSource::None, "{field:?} at {mode}");
            assert!(!info.value_is_blocked(), "{field:?} at {mode}");
        }
        assert_eq!(attr.get_at::<vt::Value>(usd::TimeCode::new(0.0))?, None, "{field:?}");
        assert_eq!(attr.num_time_samples()?, 0, "{field:?}");
    }
    Ok(())
}

/// A blocked `timeSamples` field is an authored opinion, and stays one whatever
/// time the query names — the counterpart to [`unusable_samples_unauthored`],
/// which pins the fields that are not.
#[test]
fn blocked_samples_every_mode() -> Result<()> {
    let stage = in_memory_stage()?;
    let attr = stage.define_prim("/A")?.create_attribute("x", "double")?;
    author_raw_field(&attr, sdf::FieldKey::TimeSamples.as_str(), vt::Value::ValueBlock)?;

    let attr = stage.attribute("/A.x")?;
    for (mode, info) in [
        ("proximal", attr.resolve_info()?),
        ("default time", attr.resolve_info_at(None)?),
        ("numeric time", attr.resolve_info_at(usd::TimeCode::new(0.0))?),
    ] {
        assert!(info.has_authored_value_opinion(), "the block is authored at {mode}");
        assert!(!info.has_authored_value(), "a block is not a value at {mode}");
    }
    Ok(())
}

/// A clip set is one source, so it contributes one site however many nodes of
/// its layer stack the walk passes through.
///
/// A prim carrying both a variant set and a clip set has a `Root` node and a
/// variant node in the same layer stack, both at a path the anchor prefixes —
/// the shape that offers one set twice if the walk keys clips on the site alone.
#[test]
fn clip_contributes_one_site() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    variantSets = "v"
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
    variants = {
        string v = "a"
    }
)
{
    float size
    variantSet "v" = {
        "a" {
        }
    }
}
"#,
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = {\n        0: 7.0\n    }\n}\n",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(7.0));

    let stack = stack_layers(attr.property_stack_at(usd::TimeCode::new(0.0))?);
    let clips = stack.iter().filter(|layer| layer.ends_with("clip.usda")).count();
    assert_eq!(clips, 1, "the set contributes one site: {stack:?}");
    Ok(())
}

/// A clip set that owns the property but carries no value for it anywhere is
/// not a value source, and the query that names no time has to say so too.
///
/// Its manifest declares the attribute — so the set owns it and nothing weaker
/// contributes — while no clip authors a sample and no manifest default fills
/// the gap. The read returns nothing at every time, and a source reported here
/// would contradict that.
#[test]
fn untimed_clip_reports_no_value() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        &clipped_model_body(
            "    float size
",
        ),
        "#usda 1.0
def \"Model\"
{
    float size
}
",
        "#usda 1.0
def \"Model\"
{
    float other.timeSamples = {
        0: 1.0
    }
}
",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(attr.get_at::<vt::Value>(usd::TimeCode::new(5.0))?, None);

    let info = attr.resolve_info()?;
    assert_eq!(info.source(), usd::ResolveInfoSource::None);
    assert!(!info.has_authored_value());
    assert!(info.value_is_blocked(), "the set owns the property and blocks it");
    // And the timed query agrees, as it did before.
    assert_eq!(attr.resolve_info_at(usd::TimeCode::new(5.0))?.source(), info.source());
    Ok(())
}

/// A clip set whose clips author only blocks for the property supplies no
/// value at any time, so it reports the block whether or not the query names
/// a time.
#[test]
fn clip_of_blocks_blocks() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        &clipped_model_body(
            "    float size
",
        ),
        "#usda 1.0
def \"Model\"
{
    float size
}
",
        "#usda 1.0
def \"Model\"
{
    float size.timeSamples = {
        0: None,
        4: None,
    }
}
",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(attr.get_at::<vt::Value>(usd::TimeCode::new(2.0))?, None);
    for info in [attr.resolve_info()?, attr.resolve_info_at(usd::TimeCode::new(2.0))?] {
        assert_eq!(info.source(), usd::ResolveInfoSource::None);
        assert_eq!(info.blocked_by(), Some(usd::ResolveInfoSource::ValueClips));
        assert!(!info.has_authored_value());
    }
    // The default-time read goes past the clips (C++ `HasValue` is true).
    assert!(attr.has_value()?);
    assert_queries_agree(&stage, "/Model.size", 2.0, "clip_of_blocks_blocks");
    Ok(())
}

/// Under `interpolateMissingClipValues`, a clip still contributes where the
/// manifest blocks the attribute at its activation if the manifest authors a
/// default, and a block the clip authors then answers over that default, with
/// or without a time (C++ `_ClipContributesValue` and `QueryTimeSample`).
#[test]
fn clip_block_over_default() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
            bool interpolateMissingClipValues = 1
        }
    }
)
{
    float size
}
"#,
        "#usda 1.0
def \"Model\"
{
    float size = 3
    float size.timeSamples = {
        0: None,
    }
}
",
        "#usda 1.0
def \"Model\"
{
    float size.timeSamples = {
        0: None,
    }
}
",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(attr.get_at::<vt::Value>(usd::TimeCode::new(2.0))?, None);
    for info in [attr.resolve_info()?, attr.resolve_info_at(usd::TimeCode::new(2.0))?] {
        assert_eq!(info.blocked_by(), Some(usd::ResolveInfoSource::ValueClips));
    }
    assert_queries_agree(&stage, "/Model.size", 2.0, "clip_block_over_default");
    Ok(())
}

/// What one source candidate answers with, across every shape value resolution
/// can reach — the conformance matrix behind [`source_answers_conform`].
struct Conformance {
    /// The shape under test.
    case: &'static str,
    /// Whether the read yields a value at the queried time.
    reads: bool,
    /// The source the read came from.
    source: usd::ResolveInfoSource,
    /// The kind of opinion that blocked the value, if one did.
    blocked_by: Option<usd::ResolveInfoSource>,
    /// Whether any opinion was authored, blocked or not.
    authored: bool,
}

/// Every source candidate must answer the four queries the same way, whatever
/// withholds the value.
///
/// The blocked rows are the ones that drift: each has a real opinion answering
/// the walk and no value surviving it, so a source reported there would
/// contradict the read while a missing `value_is_blocked` would hide the
/// opinion. A clip block is the same shape as a `default` block and has to
/// report the same way.
#[test]
fn source_answers_conform() -> Result<()> {
    let inactive = tempfile::tempdir()?;
    let sourced = tempfile::tempdir()?;
    let blocked = tempfile::tempdir()?;
    // The three clip rows differ only in what the manifest declares and what the
    // clip carries: a set that does not own `size` lets weaker sources through,
    // one that owns and supplies it answers with a value, and one that owns it
    // but carries nothing answers with a block (spec 12.3.4.6).
    write_clip_scene(
        inactive.path(),
        &clipped_model_body("    float size\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float other\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float other.timeSamples = {\n        0: 1.0\n    }\n}\n",
    )?;
    write_clip_scene(
        sourced.path(),
        &clipped_model_body("    float size\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = {\n        0: 7.0\n    }\n}\n",
    )?;
    write_clip_scene(
        blocked.path(),
        &clipped_model_body("    float size\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float other.timeSamples = {\n        0: 1.0\n    }\n}\n",
    )?;

    let rows: Vec<(Conformance, Stage, &str)> = vec![
        (
            Conformance {
                case: "missing",
                reads: false,
                source: usd::ResolveInfoSource::None,
                blocked_by: None,
                authored: false,
            },
            authored_shape(|_| Ok(()))?,
            "/A.x",
        ),
        (
            Conformance {
                case: "default value",
                reads: true,
                source: usd::ResolveInfoSource::Default,
                blocked_by: None,
                authored: true,
            },
            authored_shape(|attr| {
                attr.set(vt::Value::Double(1.0))?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            Conformance {
                case: "default block",
                reads: false,
                source: usd::ResolveInfoSource::None,
                blocked_by: Some(usd::ResolveInfoSource::Default),
                authored: true,
            },
            authored_shape(|attr| {
                attr.set(vt::Value::Double(1.0))?;
                attr.set(vt::Value::ValueBlock)?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            Conformance {
                case: "sample value",
                reads: true,
                source: usd::ResolveInfoSource::TimeSamples,
                blocked_by: None,
                authored: true,
            },
            authored_shape(|attr| {
                attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
                attr.set_at(vt::Value::Double(3.0), usd::TimeCode::new(10.0))?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            Conformance {
                case: "sample block",
                reads: false,
                source: usd::ResolveInfoSource::None,
                // `block` erases the samples and blocks the `default`.
                blocked_by: Some(usd::ResolveInfoSource::Default),
                authored: true,
            },
            authored_shape(|attr| {
                attr.set_at(vt::Value::Double(1.0), usd::TimeCode::new(0.0))?;
                attr.set_at(vt::Value::Double(3.0), usd::TimeCode::new(10.0))?;
                attr.block()?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            Conformance {
                case: "all-block samples",
                reads: false,
                source: usd::ResolveInfoSource::None,
                blocked_by: Some(usd::ResolveInfoSource::TimeSamples),
                authored: true,
            },
            authored_shape(|attr| {
                attr.set_at(vt::Value::ValueBlock, usd::TimeCode::new(0.0))?;
                attr.set_at(vt::Value::ValueBlock, usd::TimeCode::new(10.0))?;
                Ok(())
            })?,
            "/A.x",
        ),
        (
            Conformance {
                case: "clip does not own the property",
                reads: false,
                source: usd::ResolveInfoSource::None,
                blocked_by: None,
                authored: false,
            },
            Stage::open(inactive.path().join("root.usda").to_str().unwrap())?,
            "/Model.size",
        ),
        (
            Conformance {
                case: "clip value",
                reads: true,
                source: usd::ResolveInfoSource::ValueClips,
                blocked_by: None,
                authored: true,
            },
            Stage::open(sourced.path().join("root.usda").to_str().unwrap())?,
            "/Model.size",
        ),
        (
            Conformance {
                case: "clip block",
                reads: false,
                source: usd::ResolveInfoSource::None,
                blocked_by: Some(usd::ResolveInfoSource::ValueClips),
                authored: true,
            },
            Stage::open(blocked.path().join("root.usda").to_str().unwrap())?,
            "/Model.size",
        ),
    ];

    let at = usd::TimeCode::new(5.0);
    for (row, stage, path) in rows {
        let attr = stage.attribute(path)?;
        let info = attr.resolve_info_at(at)?;
        assert_eq!(
            attr.get_at::<vt::Value>(at)?.is_some(),
            row.reads,
            "{}: the value read",
            row.case
        );
        assert_eq!(info.source(), row.source, "{}: the reported source", row.case);
        assert_eq!(info.blocked_by(), row.blocked_by, "{}: blocked_by", row.case);
        assert_eq!(
            info.has_authored_value_opinion(),
            row.authored,
            "{}: has_authored_value_opinion",
            row.case
        );
        // The two derived predicates follow from the row rather than needing
        // their own column: a value is authored exactly when a source answered
        // with one, and nothing can be both authored and blocked.
        assert_eq!(
            info.has_authored_value(),
            row.reads && row.source != usd::ResolveInfoSource::Fallback,
            "{}: has_authored_value",
            row.case
        );
        assert!(!(info.has_authored_value() && info.value_is_blocked()), "{}", row.case);
    }
    Ok(())
}

/// A numeric property stack lists the clip layer the value comes from on top of
/// the graph specs, while the default-time stack lists the graph specs alone —
/// value clips contribute no `default` (spec 12.3.4).
#[test]
fn clip_joins_timed_stack() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        &clipped_model_body("    float size\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = {\n        0: 7.0\n    }\n}\n",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(7.0));

    let timed = stack_layers(attr.property_stack_at(usd::TimeCode::new(0.0))?);
    assert!(
        timed.iter().any(|layer| layer.ends_with("clip.usda")),
        "the clip supplying the value joins the stack: {timed:?}"
    );
    let plain = stack_layers(attr.property_stack()?);
    assert!(
        !plain.iter().any(|layer| layer.ends_with("clip.usda")),
        "no clip contributes at the default time: {plain:?}"
    );
    Ok(())
}

/// When the active clip authors no samples for the property, the value comes
/// from the manifest — so the manifest is the spec the stack reports, as in C++.
#[test]
fn manifest_joins_timed_stack() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        &clipped_model_body("    float size\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size = 3\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float other.timeSamples = {\n        0: 1\n    }\n}\n",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(3.0));

    let timed = stack_layers(attr.property_stack_at(usd::TimeCode::new(0.0))?);
    assert!(
        timed.iter().any(|layer| layer.ends_with("manifest.usda")),
        "the manifest fills the gap, so it is the reported spec: {timed:?}"
    );
    assert!(!timed.iter().any(|layer| layer.ends_with("clip.usda")), "{timed:?}");
    // The resolve info names the same spec: here the manifest is both what the
    // stack lists and where the value came from.
    let info = attr.resolve_info_at(usd::TimeCode::new(0.0))?;
    assert_eq!(info.source(), usd::ResolveInfoSource::ValueClips);
    assert!(
        info.spec_site()
            .expect("the manifest answered")
            .layer
            .identifier()
            .ends_with("manifest.usda"),
        "{:?}",
        info.spec_site()
    );
    Ok(())
}

/// One layer authoring a `default` *and* introducing a clip set: value
/// resolution takes the `default` and never consults the clip at that site, but
/// the stack collects every contributor, so it lists both (C++'s property-stack
/// resolver never sets `foundOpinion`).
#[test]
fn timed_stack_keeps_clip() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        &clipped_model_body("    float size = 5\n"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        "#usda 1.0\ndef \"Model\"\n{\n    float size.timeSamples = {\n        0: 7.0\n    }\n}\n",
    )?;

    let stage = Stage::open(&root)?;
    let attr = stage.attribute("/Model.size")?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(5.0));
    assert_eq!(
        attr.resolve_info_at(usd::TimeCode::new(0.0))?.source(),
        usd::ResolveInfoSource::Default
    );

    let timed = stack_layers(attr.property_stack_at(usd::TimeCode::new(0.0))?);
    assert!(timed.iter().any(|layer| layer.ends_with("root.usda")), "{timed:?}");
    assert!(timed.iter().any(|layer| layer.ends_with("clip.usda")), "{timed:?}");
    Ok(())
}

/// Every participating clip set contributes one site, while value resolution
/// stops at the first that answers (spec 12.3.4.5).
#[test]
fn timed_stack_lists_sets() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for name in ["a", "b"] {
        fs::write(
            dir.path().join(format!("manifest_{name}.usda")),
            "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
        )?;
        fs::write(
            dir.path().join(format!("clip_{name}.usda")),
            "#usda 1.0
def \"Model\"
{
    float size.timeSamples = {
        0: 1.0
    }
}
",
        )?;
    }
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary a = {
            asset[] assetPaths = [@./clip_a.usda@]
            asset manifestAssetPath = @./manifest_a.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
        dictionary b = {
            asset[] assetPaths = [@./clip_b.usda@]
            asset manifestAssetPath = @./manifest_b.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float size
}
"#,
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    let attr = stage.attribute("/Model.size")?;
    let timed = stack_layers(attr.property_stack_at(usd::TimeCode::new(0.0))?);
    assert!(timed.iter().any(|layer| layer.ends_with("clip_a.usda")), "{timed:?}");
    assert!(timed.iter().any(|layer| layer.ends_with("clip_b.usda")), "{timed:?}");
    Ok(())
}

/// A `def "Model"` introducing the one clip set [`write_clip_scene`] writes,
/// with `body` as the prim's own contents.
fn clipped_model_body(body: &str) -> String {
    format!(
        r#"#usda 1.0
def "Model" (
    clips = {{
        dictionary default = {{
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }}
    }}
)
{{
{body}}}
"#
    )
}

/// The layer identifiers of a property stack, in strength order.
fn stack_layers(stack: Vec<usd::SpecSite>) -> Vec<String> {
    stack
        .into_iter()
        .map(|site| site.layer.identifier().to_owned())
        .collect()
}

/// A `def "S"` with a plain `default`, the strong half of the split scene.
const STRONG_PLAIN: &str = r#"#usda 1.0
def "S"
{
    float size = 3
}
"#;

/// The same prim as the weak half, so a stronger clip has something to outrank.
const WEAK_PLAIN: &str = r#"#usda 1.0
def "S"
{
    float size = 3
}
"#;

/// A `def "S"` introducing a clip set, as the weak half of the split scene.
const WEAK_CLIPPED: &str = r#"#usda 1.0
def "S" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/S"
            double2[] active = [(0, 0)]
        }
    }
)
{
    float size
}
"#;

/// The same clip set as the strong half.
const STRONG_CLIPPED: &str = WEAK_CLIPPED;

/// Writes a stage whose root prim references two layers in strength order, plus
/// the manifest and clip either half can point at.
fn write_split_clip_scene(dir: &FsPath, strong: &str, weak: &str) -> Result<String> {
    fs::write(
        dir.join("root.usda"),
        "#usda 1.0\ndef \"A\" (\n    references = [@./strong.usda@</S>, @./weak.usda@</S>]\n)\n{\n}\n",
    )?;
    fs::write(dir.join("strong.usda"), strong)?;
    fs::write(dir.join("weak.usda"), weak)?;
    fs::write(
        dir.join("manifest.usda"),
        "#usda 1.0\ndef \"S\"\n{\n    float size\n}\n",
    )?;
    fs::write(
        dir.join("clip.usda"),
        "#usda 1.0\ndef \"S\"\n{\n    float size.timeSamples = {\n        0: 7\n    }\n}\n",
    )?;
    Ok(dir.join("root.usda").to_string_lossy().into_owned())
}

/// A clip set anchored on an ancestor applies at the layer that introduced it
/// even where that layer authors no spec for the descendant prim being read —
/// the sites a spec stack alone would never reach (C++ resolves with
/// `skipEmptyNodes = false` once a prim may have clips).
#[test]
fn clip_applies_without_spec() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("sub.usda"),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
}
"#,
    )?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\ndef \"Model\"\n{\n    def \"Child\"\n    {\n        float size\n    }\n}\n",
    )?;
    fs::write(
        dir.path().join("manifest.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    def \"Child\"\n    {\n        float size\n    }\n}\n",
    )?;
    fs::write(
        dir.path().join("clip.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    def \"Child\"\n    {\n        float size.timeSamples = {\n            0: 7\n        }\n    }\n}\n",
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    assert_eq!(value_f64(&stage, "/Model/Child.size", 0.0), Some(7.0));
    Ok(())
}

/// Value clips are consulted only where a prim's composition says they can
/// exist, so authoring the first `clips` opinion on an ancestor of an
/// already-cached prim has to reach that prim (C++
/// `Usd_PrimData::MayHaveOpinionsInClips` plus the resync a clip add triggers).
/// Removing the opinion again has to take it back.
#[test]
fn clip_added_after_read() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_child_clip_files(dir.path(), "Model")?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    def \"Child\"\n    {\n        float size\n    }\n}\n",
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    // Caches the prim index with no clips in sight.
    assert_eq!(value_f64(&stage, "/Model/Child.size", 0.0), None);

    stage
        .prim("/Model")?
        .set_metadata(sdf::FieldKey::Clips.as_str(), clip_metadata("/Model"))?;
    assert_eq!(value_f64(&stage, "/Model/Child.size", 0.0), Some(7.0));

    stage.prim("/Model")?.clear_metadata(sdf::FieldKey::Clips.as_str())?;
    assert_eq!(value_f64(&stage, "/Model/Child.size", 0.0), None);
    Ok(())
}

/// The same edit reaching across a namespace boundary: the descendant's stage
/// path lies outside the subtree the `clips` opinion was authored in, so it can
/// only be reached through the dependency mappings.
#[test]
fn clip_added_across_reference() -> Result<()> {
    let dir = tempfile::tempdir()?;
    write_child_clip_files(dir.path(), "Src")?;
    fs::write(
        dir.path().join("root.usda"),
        concat!(
            "#usda 1.0\n",
            "def \"Src\"\n{\n    def \"Child\"\n    {\n        float size\n    }\n}\n",
            "def \"Model\" (\n    references = </Src>\n)\n{\n}\n",
        ),
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    assert_eq!(value_f64(&stage, "/Model/Child.size", 0.0), None);

    // Authored on `/Src`, read at `/Model/Child`.
    stage
        .prim("/Src")?
        .set_metadata(sdf::FieldKey::Clips.as_str(), clip_metadata("/Src"))?;
    assert_eq!(value_f64(&stage, "/Model/Child.size", 0.0), Some(7.0));
    Ok(())
}

/// A `clips` dictionary naming a single set whose clip carries `Child.size`,
/// anchored at `prim_path`.
fn clip_metadata(prim_path: &str) -> vt::Value {
    let set = HashMap::from([
        (
            "assetPaths".to_string(),
            vt::Value::AssetPathVec(vec!["./clip.usda".into()].into()),
        ),
        (
            "manifestAssetPath".to_string(),
            vt::Value::AssetPath("./manifest.usda".into()),
        ),
        ("primPath".to_string(), vt::Value::String(prim_path.to_string())),
        (
            "active".to_string(),
            vt::Value::Vec2dVec(vec![openusd::gf::vec2d(0.0, 0.0)].into()),
        ),
    ]);
    vt::Value::Dictionary(vt::Dictionary::from([(
        "default".to_string(),
        vt::Value::Dictionary(set.into()),
    )]))
}

/// The manifest and clip [`clip_metadata`] points at, declaring `Child.size`
/// under `anchor` — the prim the set's `primPath` selects inside them.
fn write_child_clip_files(dir: &FsPath, anchor: &str) -> Result<()> {
    fs::write(
        dir.join("manifest.usda"),
        format!("#usda 1.0\ndef \"{anchor}\"\n{{\n    def \"Child\"\n    {{\n        float size\n    }}\n}}\n"),
    )?;
    fs::write(
        dir.join("clip.usda"),
        format!(
            "#usda 1.0\ndef \"{anchor}\"\n{{\n    def \"Child\"\n    {{\n        float size.timeSamples = {{\n            0: 7\n        }}\n    }}\n}}\n"
        ),
    )?;
    Ok(())
}

#[test]
fn clip_metadata_retimed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@ (offset = 10)]
)
"#,
    )?;
    fs::write(
        dir.path().join("weak.usda"),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
            double2[] times = [(0, 0), (5, 5)]
        }
    }
)
{
    float size
}
"#,
    )?;
    fs::write(
        dir.path().join("manifest.usda"),
        r#"#usda 1.0
def "Model"
{
    float size
}
"#,
    )?;
    fs::write(
        dir.path().join("clip.usda"),
        r#"#usda 1.0
def "Model"
{
    float size.timeSamples = {
        0: 0,
        5: 5
    }
}
"#,
    )?;

    let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), Some(0.0));
    assert_eq!(value_f64(&stage, "/Model.size", 15.0), Some(5.0));
    Ok(())
}

#[test]
fn clip_initial_jump() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
            double2[] times = [(0, 0), (0, 25), (10, 35)]
        }
    }
)
{
    float size
}
"#,
        r#"#usda 1.0
def "Model"
{
    float size
}
"#,
        r#"#usda 1.0
def "Model"
{
    float size.timeSamples = {
        0: 0.0,
        25: 25.0,
        35: 35.0
    }
}
"#,
    )?;

    let stage = Stage::open(&root)?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(25.0));
    assert_eq!(value_f64(&stage, "/Model.size", 5.0), Some(30.0));
    Ok(())
}

/// Active-clip selection switches clips by stage time and maps stage time
/// to clip time through the timing curve (spec 12.3.4.3, 12.3.4.4).
#[test]
fn clip_multi_active_switch() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_multi"))?;
    // Stage 10 → clip1 at clip time 10 → -10.
    assert_eq!(value_f64(&stage, "/Model_1.size", 10.0), Some(-10.0));
    // Stage 22 → clip2 active, clip time 6 → -26.
    assert_eq!(value_f64(&stage, "/Model_1.size", 22.0), Some(-26.0));
    Ok(())
}

/// Clip set strength falls back to name order when `clipSets` is unauthored
/// (spec 12.3.4.1): `clip_a` outranks `clip_b` regardless of text order.
#[test]
fn clip_sets_default_order() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_sets"))?;
    // clip_a (primPath /ClipA) wins: attr at stage 0 → 10, not 100.
    assert_eq!(value_f64(&stage, "/DefaultOrderTest.attr", 0.0), Some(10.0));
    assert_eq!(value_f64(&stage, "/DefaultOrderTest.attr", 1.0), Some(20.0));
    Ok(())
}

/// The timing curve maps stage time to clip time, including a jump
/// discontinuity at stage 20 (spec 12.3.4.4, 12.3.4.8).
#[test]
fn clip_timings_curve() -> Result<()> {
    let stage = Stage::open(clip_asset("clip_timings"))?;
    assert_eq!(value_f64(&stage, "/Model.size", 0.0), Some(10.0));
    assert_eq!(value_f64(&stage, "/Model.size", 10.0), Some(15.0));
    assert_eq!(value_f64(&stage, "/Model.size", 20.0), Some(10.0)); // jump → "at and after"
    assert_eq!(value_f64(&stage, "/Model.size", 30.0), Some(15.0));
    Ok(())
}

// --- Sublayer mutation / layer-graph construction ---

/// A weak sublayer carrying one opinion, for the sublayer-mutation tests.
fn opinion_layer(identifier: &str, value: f64) -> Result<sdf::Layer> {
    let mut layer = sdf::Layer::new_anonymous(identifier);
    layer.edit(|e| {
        sdf::AttributeSpec::new(e.data_mut(), "/A.x", "double", sdf::Variability::Varying, true)?
            .set_default(vt::Value::Double(value))?;
        Ok(())
    })?;
    Ok(layer)
}

/// The parent layer's authored `subLayers` asset paths.
fn authored_sublayers(stage: &Stage) -> Vec<String> {
    stage
        .root_layer()
        .borrow()
        .pseudo_root()
        .and_then(|pr| pr.sublayers())
        .unwrap_or_default()
}

/// `insert_layer` both composes the new layer's opinion and authors the
/// parent's `subLayers` metadata, so the edit persists on save.
#[test]
fn insert_layer_authors_metadata() -> Result<()> {
    let stage = Stage::builder().in_memory("root.usda")?;
    let root_id = stage.root_layer().identifier().to_string();

    let weak = opinion_layer("weak.usda", 5.0)?;
    let weak_id = weak.identifier().to_string();
    stage.insert_layer(&root_id, 0, weak, sdf::LayerOffset::IDENTITY)?;

    assert_eq!(
        stage.attribute("/A.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );
    assert_eq!(authored_sublayers(&stage), vec![weak_id]);
    Ok(())
}

/// `remove_layer` drops both the composed opinion and the parent's
/// authored `subLayers` entry.
#[test]
fn remove_layer_clears_metadata() -> Result<()> {
    let stage = Stage::builder().in_memory("root.usda")?;
    let root_id = stage.root_layer().identifier().to_string();
    let weak = opinion_layer("weak.usda", 5.0)?;
    let weak_id = weak.identifier().to_string();
    stage.insert_layer(&root_id, 0, weak, sdf::LayerOffset::IDENTITY)?;
    assert_eq!(
        stage.attribute("/A.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        Some(vt::Value::Double(5.0))
    );

    assert!(stage.remove_layer(&root_id, &weak_id)?, "a sublayer was removed");

    assert_eq!(
        stage.attribute("/A.x")?.get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        None,
        "the removed sublayer's opinion is gone"
    );
    assert!(
        authored_sublayers(&stage).is_empty(),
        "the removed sublayer's subLayers entry is gone"
    );
    Ok(())
}

/// Inserting a sublayer under a file-loaded (and thus editable) parent
/// succeeds and adds exactly one node to the graph.
#[test]
fn insert_layer_into_file_loaded_parent() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n")?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let root_id = stage.root_layer().identifier().to_string();
    let before = stage.layer_count();

    stage.insert_layer(
        &root_id,
        0,
        opinion_layer("weak.usda", 5.0)?,
        sdf::LayerOffset::IDENTITY,
    )?;

    assert_eq!(
        stage.layer_count(),
        before + 1,
        "the inserted sublayer adds exactly one node"
    );
    Ok(())
}

/// Inserting under a parent that is not in the stage fails with
/// `LayerNotFound` and adds no node.
#[test]
fn insert_layer_missing_parent() -> Result<()> {
    let stage = Stage::builder().in_memory("root.usda")?;

    let err = stage
        .insert_layer(
            "nope.usda",
            0,
            opinion_layer("weak.usda", 5.0)?,
            sdf::LayerOffset::IDENTITY,
        )
        .unwrap_err();

    assert!(matches!(err, StageAuthoringError::LayerNotFound { .. }));
    assert_eq!(stage.layer_count(), 1, "no node added for a missing parent");
    Ok(())
}

/// Inserting under a parent a guard borrows fails with `Busy`, leaving the
/// parent's sublayers and the stage's layers as they were.
#[test]
fn insert_layer_borrowed_parent() -> Result<()> {
    let stage = Stage::builder().in_memory("root.usda")?;
    let root = stage.root_layer();
    let guard = root.try_borrow()?;

    let err = stage
        .insert_layer(
            root.identifier(),
            0,
            opinion_layer("weak.usda", 5.0)?,
            sdf::LayerOffset::IDENTITY,
        )
        .unwrap_err();

    assert!(
        matches!(err, StageAuthoringError::Registry(sdf::LayerError::Busy)),
        "{err:?}"
    );
    drop(guard);
    assert_eq!(stage.layer_count(), 1, "no node added for a borrowed parent");
    assert_eq!(root.pseudo_root()?.expect("root").sublayers()?, None);
    Ok(())
}

/// A layer reached through both the session and the root collections is
/// collapsed to one node, keeping the layer count, id set, and root/session
/// split consistent. The session sublayers `shared.usda` and the root
/// sublayers it too, so the four collected layers fold to three nodes.
#[test]
fn from_layers_dedups_order() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("shared.usda"), "#usda 1.0\n")?;
    fs::write(
        dir.path().join("session.usda"),
        "#usda 1.0\n(\n    subLayers = [@shared.usda@]\n)\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@shared.usda@]\n)\n")?;

    let stage = Stage::builder()
        .session_layer(dir.path().join("session.usda").to_string_lossy().into_owned())
        .open(root.to_str().expect("utf-8 temp path"))?;

    assert_eq!(
        stage.layer_count(),
        3,
        "the duplicate shared layer collapses to one node"
    );
    let ids = stage.layer_identifiers();
    let unique: std::collections::HashSet<_> = ids.iter().collect();
    assert_eq!(ids.len(), unique.len(), "no duplicate id survives");
    assert!(
        stage.root_layer().identifier().ends_with("root.usda"),
        "the root stays the first non-session layer after dedup"
    );
    Ok(())
}

/// When the stage root is itself reached as a session sublayer, the root slot
/// collapses onto that shared node — but the root must still resolve to the
/// shared layer, not slip to its own dependency or vanish.
#[test]
fn from_layers_root_shared_with_session() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("dep.usda"), "#usda 1.0\n")?;
    fs::write(
        dir.path().join("shared.usda"),
        "#usda 1.0\n(\n    subLayers = [@dep.usda@]\n)\n",
    )?;
    fs::write(
        dir.path().join("session.usda"),
        "#usda 1.0\n(\n    subLayers = [@shared.usda@]\n)\n",
    )?;
    // Open the shared layer itself as the stage root: it is also reached as a
    // session sublayer, so the root slot collapses onto that node.
    let shared = dir.path().join("shared.usda");
    let stage = Stage::builder()
        .session_layer(dir.path().join("session.usda").to_string_lossy().into_owned())
        .open(shared.to_str().expect("utf-8 temp path"))?;

    assert_eq!(stage.layer_count(), 3, "the shared root/session layer is one node");
    assert!(
        stage.root_layer().identifier().ends_with("shared.usda"),
        "the root resolves to the shared layer, not the next dependency"
    );
    Ok(())
}

// --- Stage-tier authoring verified through composed handles ---

#[test]
fn define_prim() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/World")?.set_type_name("Xform")?;
    stage.define_prim("/World/Mesh")?.set_type_name("Mesh")?;
    assert!(stage.prim("/World")?.is_defined()?);
    assert!(stage.prim("/World/Mesh")?.is_defined()?);
    assert_eq!(stage.prim("/World")?.type_name()?.as_deref(), Some("Xform"));
    assert_eq!(stage.prim("/World/Mesh")?.type_name()?.as_deref(), Some("Mesh"));
    Ok(())
}

/// A typed define authors the specifier and the type in one write, so a prim
/// the stage will not compose — here one outside the population mask —
/// still gets its type; an existing `over` is upgraded and retyped.
#[test]
fn define_typed_prim() -> Result<()> {
    let stage = Stage::builder()
        .mask(usd::StagePopulationMask::new(["/Keep"])?)
        .in_memory("anon.usda")?;
    stage.override_prim("/Keep")?;
    assert_eq!(
        stage.define_typed_prim("/Keep", "Xform")?.type_name()?.as_deref(),
        Some("Xform")
    );
    assert!(!stage.define_typed_prim("/Drop", "Scope")?.is_valid()?);
    let layer = stage.root_layer();
    assert_eq!(
        layer.prim("/Keep")?.expect("upgraded").specifier()?,
        sdf::Specifier::Def
    );
    let drop = layer.prim("/Drop")?.expect("authored outside the mask");
    assert_eq!(drop.specifier()?, sdf::Specifier::Def);
    assert_eq!(drop.type_name()?.as_deref(), Some("Scope"));
    Ok(())
}

/// A query that misses (the prim is not yet authored) caches the miss; authoring
/// the prim must invalidate that cache so the next query sees it.
#[test]
fn authoring_invalidates_cached_miss() -> Result<()> {
    let stage = in_memory_stage()?;
    assert!(!stage.prim("/World")?.is_valid()?);

    stage.define_prim("/World")?.set_type_name("Xform")?;

    assert!(stage.prim("/World")?.is_valid()?);
    assert_eq!(stage.prim("/World")?.type_name()?.as_deref(), Some("Xform"));
    Ok(())
}

#[test]
fn override_prim() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.override_prim("/A/B")?;
    assert_eq!(stage.prim("/A")?.specifier()?, Some(sdf::Specifier::Over));
    assert_eq!(stage.prim("/A/B")?.specifier()?, Some(sdf::Specifier::Over));
    Ok(())
}

// --- Incremental invalidation: per-field change classification ---

/// Authoring `permission = private` on an inherited class is inert metadata:
/// composition never enforces it (C++'s counterpart is compiled out for
/// `Usd`-mode caches), so the inherited opinion keeps resolving unchanged and no
/// recompose is needed.
#[test]
fn permission_edit_does_not_inert_opinion() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\ndef \"Class\"\n{\n    custom double attr = 5\n}\n\ndef \"Inst\" (\n    inherits = </Class>\n)\n{\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/Inst.attr")?.get::<vt::Value>()?,
        Some(vt::Value::Double(5.0)),
        "the inherited opinion contributes before the permission edit",
    );

    stage.prim("/Class")?.set_metadata(
        sdf::FieldKey::Permission.as_str(),
        vt::Value::Permission(sdf::Permission::Private),
    )?;

    assert_eq!(
        stage.attribute("/Inst.attr")?.get::<vt::Value>()?,
        Some(vt::Value::Double(5.0)),
        "permission is inert metadata; the inherited opinion still resolves",
    );
    Ok(())
}

/// Authoring `clips` on a prim that had none is read live through the cached
/// index's spec sites — clips need no classifier entry, since every value view
/// rebuilds against the revision bump. The authored clip set overrides the
/// reference's time samples once present (spec 12.3.4.5).
#[test]
fn clips_edit_resolves_live() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let clip = dir.path().join("clip.usda");
    let manifest = dir.path().join("manifest.usda");
    let referenced = dir.path().join("ref.usda");
    fs::write(
        &clip,
        "#usda 1.0\n\ndef \"Model\"\n{\n    double size.timeSamples = {\n        0: 0,\n        10: 10,\n    }\n}\n",
    )?;
    fs::write(&manifest, "#usda 1.0\n\ndef \"Model\"\n{\n    double size\n}\n")?;
    fs::write(
        &referenced,
        "#usda 1.0\n\ndef \"Model\"\n{\n    double size.timeSamples = {\n        0: -1,\n        10: -10,\n    }\n}\n",
    )?;
    fs::write(
        &root,
        format!(
            "#usda 1.0\n\ndef \"Model\" (\n    references = @{}@</Model>\n)\n{{\n}}\n",
            referenced.display()
        ),
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        value_f64(&stage, "/Model.size", 10.0),
        Some(-10.0),
        "the reference time sample resolves before any clips are authored",
    );

    let api = usd::ClipsAPI::from_prim_unchecked(stage.prim("/Model")?);
    api.set_clip_asset_paths("default", vec![clip.display().to_string()])?;
    api.set_clip_prim_path("default", "/Model")?;
    api.set_clip_manifest_asset_path("default", manifest.display().to_string())?;
    api.set_clip_active("default", vec![gf::vec2d(0.0, 0.0)])?;

    assert_eq!(
        value_f64(&stage, "/Model.size", 10.0),
        Some(10.0),
        "the authored clip set overrides the reference time sample",
    );
    Ok(())
}

/// The cache memoizes a relationship's resolved targets on first query; editing
/// its `targetPaths` must drop that memo so the next query recomposes them.
/// Regression guard for the property-tier (`did_change_targets`) consumer.
#[test]
fn target_edit_drops_memo() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    stage.define_prim("/B")?;
    stage.define_prim("/C")?;
    stage.prim("/A")?.create_relationship("r")?.set_targets(["/B"])?;

    // First query populates the memo.
    assert_eq!(stage.relationship("/A.r")?.targets()?, vec![sdf::path("/B")?]);

    stage.relationship("/A.r")?.set_targets(["/C"])?;
    assert_eq!(
        stage.relationship("/A.r")?.targets()?,
        vec![sdf::path("/C")?],
        "the re-authored targets must be visible, not the memoized list",
    );
    Ok(())
}

/// A relationship inherited from a class translates the class's targets into the
/// inheriting prim's namespace. Editing the class relationship must fan out to
/// the inheriting prim's memo (a referenced site's edit restales the translated
/// targets), not just the class's own.
#[test]
fn target_edit_fans_out_to_dependent() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Class")?;
    stage.define_prim("/Class/Local")?;
    stage.define_prim("/Class/Other")?;
    stage
        .prim("/Class")?
        .create_relationship("r")?
        .set_targets(["/Class/Local"])?;
    stage.define_prim("/Inst")?.set_metadata(
        sdf::FieldKey::InheritPaths.as_str(),
        vt::Value::PathListOp(sdf::PathListOp::prepended([sdf::path("/Class")?])),
    )?;
    stage.define_prim("/Inst/Local")?;
    stage.define_prim("/Inst/Other")?;

    // First query memoizes the inherited relationship's translated targets.
    assert_eq!(
        stage.relationship("/Inst.r")?.targets()?,
        vec![sdf::path("/Inst/Local")?],
        "the inherited target translates into the instance namespace",
    );

    stage.relationship("/Class.r")?.set_targets(["/Class/Other"])?;
    assert_eq!(
        stage.relationship("/Inst.r")?.targets()?,
        vec![sdf::path("/Inst/Other")?],
        "editing the class relationship restales the inheriting prim's memo",
    );
    Ok(())
}

/// A prim that inherits a class composes the class's site without the class
/// getting an index of its own. A reference authored on the class recomposes
/// the inheriting prim all the same.
#[test]
fn unindexed_class_edit_reaches_inheritor() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Lib" {
    def "FromRef" {}
}
class "_Class" {
    def "Child" {}
}
def "Inst" (
    inherits = </_Class>
)
{
}
"#,
    )?;
    assert_eq!(child_names(&stage, "/Inst")?, vec!["Child".to_string()]);
    assert!(!stage.is_indexed(&sdf::path("/_Class")?), "nothing asked for the class");

    let reference = vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
        prim_path: sdf::path("/Lib")?,
        ..Default::default()
    }]));
    stage.root_layer().edit(|e| {
        e.data_mut()
            .set_field(&sdf::path("/_Class")?, sdf::FieldKey::References.as_str(), reference);
        Ok(())
    })?;

    let names = child_names(&stage, "/Inst")?;
    assert!(
        names.contains(&"FromRef".to_string()),
        "the class's new reference reaches the prim inheriting it: {names:?}"
    );
    Ok(())
}

/// Removing the relationship spec that authored the memoized targets must drop
/// the memo so the next query recomposes. The removal carries only
/// `REMOVE_PROPERTY`, so the producer surfaces the removed `targetPaths` to route
/// it through `did_change_targets`; without that the stale `[/B]` would persist.
#[test]
fn target_spec_removal_drops_memo() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    stage.define_prim("/B")?;
    stage.prim("/A")?.create_relationship("r")?.set_targets(["/B"])?;

    // Populate the memo.
    assert_eq!(stage.relationship("/A.r")?.targets()?, vec![sdf::path("/B")?]);

    assert!(stage.remove_property("/A.r")?);
    assert_eq!(
        stage.relationship("/A.r")?.targets()?,
        Vec::<sdf::Path>::new(),
        "the removed relationship's memoized targets must not persist",
    );
    Ok(())
}

/// A relationship-target value edit is a changed-info edit on the property, not a
/// whole-prim resync: the change notice's `resynced` must not name the owning
/// prim, while `changed_info_only` names the edited relationship.
#[test]
fn target_edit_is_info_only_not_resync() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    stage.define_prim("/B")?;
    stage.define_prim("/C")?;
    stage.prim("/A")?.create_relationship("r")?.set_targets(["/B"])?;

    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let info: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let (resynced, info) = (resynced.clone(), info.clone());
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
            info.borrow_mut().extend(oc.changed_info_only.iter().cloned());
        }))?
    };
    stage.relationship("/A.r")?.set_targets(["/C"])?;

    assert!(
        !resynced.borrow().contains(&sdf::path("/A")?),
        "a target value edit must not resync the owning prim"
    );
    assert!(
        info.borrow().contains(&sdf::path("/A.r")?),
        "the edited relationship is reported as changed-info"
    );
    Ok(())
}

/// Removing an attribute is a structural removal, not a changed-info edit: the
/// removed property must not appear in `changed_info_only`, where a consumer
/// reading its value would find it gone. It is reported as a resync of the
/// property instead (C++ `otherResyncChanges`).
#[test]
fn attr_removal_not_info_only() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.create_attribute("/P.size", "double")?;

    let info: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let (info, resynced) = (info.clone(), resynced.clone());
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            info.borrow_mut().extend(oc.changed_info_only.iter().cloned());
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
        }))?
    };
    assert!(stage.remove_property("/P.size")?);

    assert!(
        !info.borrow().contains(&sdf::path("/P.size")?),
        "a removed attribute must not be reported as a changed-info edit"
    );
    assert!(
        resynced.borrow().contains(&sdf::path("/P.size")?),
        "the removed attribute is reported as a resync, got {:?}",
        resynced.borrow()
    );
    Ok(())
}

/// Removing a relationship that had authored targets surfaces its `targetPaths`
/// for memo invalidation, but that internal signal must not surface the gone
/// property as a changed-info edit — the removal is structural, not info-only.
#[test]
fn rel_removal_not_info_only() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    stage.define_prim("/B")?;
    stage.prim("/A")?.create_relationship("r")?.set_targets(["/B"])?;

    let info: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let info = info.clone();
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            info.borrow_mut().extend(oc.changed_info_only.iter().cloned());
        }))?
    };
    assert!(stage.remove_property("/A.r")?);

    assert!(
        !info.borrow().contains(&sdf::path("/A.r")?),
        "a removed relationship with targets must not be reported as a changed-info edit"
    );
    Ok(())
}

/// A connection authored in a class that targets an instance of that class is
/// dropped per `_TargetInClassAndTargetsInstance` — a decision that composes the
/// target prim to read its instance status. The resolved list must not be served
/// from a stale memo after the target prim's instance status changes. `Owner` and
/// `Target` are top-level siblings, so editing `Target` does not fan out to drop
/// `Owner`'s index (their only common ancestor is the pseudo-root); the memo
/// itself must recognize it read cross-prim instance state and resolve live.
#[test]
fn instance_target_memo_not_stale() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\nclass \"Class\"\n{\n    double x\n    add double x.connect = [</Target.y>]\n    double y\n}\n\n\
         def \"Owner\" (\n    inherits = </Class>\n)\n{\n}\n\ndef \"Target\" (\n    inherits = </Class>\n)\n{\n}\n",
    )?;
    let attr = "/Owner.x";
    let target = sdf::path("/Target")?;
    let drop_inherit = || vt::Value::PathListOp(sdf::PathListOp::explicit(Vec::<sdf::Path>::new()));

    // Stage A: query first (populating any memo). `Target` is an instance of
    // `Class`, so the class connection to it is dropped. Then drop `Target`'s
    // inherit so it is no longer an instance, and re-query.
    let a = Stage::open(root.to_str().unwrap())?;
    let before = a.attribute(attr)?.connections()?;
    a.prim(target.clone())?
        .set_metadata(sdf::FieldKey::InheritPaths.as_str(), drop_inherit())?;
    let after_cached = a.attribute(attr)?.connections()?;

    // Stage B: apply the same edit before any query, so its result is composed
    // from scratch with no memo in play.
    let b = Stage::open(root.to_str().unwrap())?;
    b.prim(target)?
        .set_metadata(sdf::FieldKey::InheritPaths.as_str(), drop_inherit())?;
    let fresh = b.attribute(attr)?.connections()?;

    assert_eq!(after_cached, fresh, "the cached path must agree with a fresh compose");
    assert_ne!(
        before, after_cached,
        "the edit must change the result (guards against a vacuous test)"
    );
    Ok(())
}

// --- Adapted from in-module tests: value resolution, existence, authoring ---

/// A direct arc to a `permission = private` site composes normally:
/// `permission` is inert metadata for composition (spec 10.3.3), matching C++'s
/// own arc/target permission enforcement, which is compiled out for `Usd`-mode
/// caches and therefore never runs for a `UsdStage`.
#[test]
fn permission_private_inherit_composes_normally() -> Result<()> {
    let path = format!(
        "{}vendor/core-spec-supplemental-release_dec2025/composition/tests/assets/\
             ErrorPermissionDenied_root/usda/root.usd",
        env!("CARGO_WORKSPACE_DIR")
    );
    let stage = Stage::builder().open(&path)?;

    // /Model inherits the private /_PrivateClass; the inherited opinion stays
    // visible and composing it raises no error.
    assert!(
        stage
            .prim("/Model")?
            .property_names()?
            .iter()
            .any(|n| n.as_str() == "attr"),
        "private inherit must stay visible"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "permission = private must not raise a composition error"
    );

    Ok(())
}

// --- Sublayer composition ---

/// `sublayer_override.usda` sublayers `sublayer_base.usda`. Both layers define
/// /World/Cube but with different displayColor values. The stronger (override)
/// layer's opinion should win (first-opinion-wins rule).
#[test]
fn sublayer_stronger_opinion_wins() -> Result<()> {
    let path = fixture_path("sublayer_override.usda");
    let stage = Stage::open(&path)?;

    assert_eq!(stage.layer_count(), 2);

    let color = stage
        .attribute("/World/Cube.primvars:displayColor")?
        .get::<vt::Value>()?;
    let blue = vt::Value::Vec3fVec(vec![gf::vec3f(0.0, 0.0, 1.0)].into());
    assert_eq!(color, Some(blue));
    Ok(())
}

/// The active.usda vendor test has prims with active=true/false metadata.
/// Verify field resolution returns the correct authored values.
#[test]
fn field_active_metadata() -> Result<()> {
    let path = composition_path("active.usda");
    let stage = Stage::open(&path)?;

    assert!(!stage.prim("/World/CubeInactive")?.is_active()?);
    assert!(stage.prim("/World/CubeActive")?.is_active()?);

    Ok(())
}

// --- Reference composition ---

/// An external reference with defaultPrim should pull the referenced prim's
/// children into the referencing prim's namespace.
/// `ref_external.usda`: /World/MyPrim references `ref_target.usda` (defaultPrim="Source").
/// `ref_target.usda` defines /Source/Child with displayColor.
#[test]
fn reference_external_default_prim() -> Result<()> {
    let path = fixture_path("ref_external.usda");
    let stage = Stage::open(&path)?;

    // /World/MyPrim should exist via the reference.
    assert!(stage.prim("/World/MyPrim")?.is_valid()?);

    // /World/MyPrim/Child should be reachable via namespace remapping.
    let children = child_names(&stage, "/World/MyPrim")?;
    assert!(
        children.contains(&"Child".to_string()),
        "referenced children should be visible"
    );

    Ok(())
}

/// `class_inherit.usda`: cubeWithSetColor inherits from /_myClass but
/// overrides displayColor locally. Local opinion (red) should win
/// over the inherited opinion (green).
#[test]
fn inherit_local_opinion_wins() -> Result<()> {
    let path = composition_path("class_inherit.usda");
    let stage = Stage::open(&path)?;

    // The local displayColor (red) should win over inherited (green).
    let prop = sdf::Path::new("/World/cubeWithSetColor")?.append_property("primvars:displayColor")?;
    let value = stage.attribute(&prop)?.get::<vt::Value>()?;
    assert!(value.is_some());

    // Verify it's the local red, not the inherited green.
    let green = vt::Value::Vec3fVec(vec![gf::vec3f(0.0, 0.8, 0.0)].into());
    assert_ne!(value.unwrap(), green, "local opinion should win over inherited");

    Ok(())
}

// --- Variant selection ---

/// The local opinion on radius (1) should be stronger than the variant's (2).
#[test]
fn variant_local_opinion_wins() -> Result<()> {
    let path = format!(
        "{}vendor/usd-wg-assets/docs/CompositionPuzzles/VariantSetAndLocal1/puzzle_1.usda",
        env!("CARGO_WORKSPACE_DIR")
    );
    let stage = Stage::open(&path)?;

    // The local radius=1 should win over variant radius=2.
    let prop = sdf::Path::new("/World/Sphere")?.append_property("radius")?;
    let value = stage.attribute(&prop)?.get::<f64>()?;
    assert_eq!(value, Some(1.0), "local opinion (1) should win over variant (2)");

    Ok(())
}

// --- Specialize composition ---

/// The local opinion on displayColor (yellow) should win over the
/// specialized source's displayColor (red).
#[test]
fn specialize_local_opinion_wins() -> Result<()> {
    let path = composition_path("inherit_and_specialize.usda");
    let stage = Stage::open(&path)?;

    let prop = sdf::Path::new("/World/cubeScene/specializes")?.append_property("primvars:displayColor")?;
    let value = stage.attribute(&prop)?.get::<vt::Value>()?;
    assert!(value.is_some());

    // Local is yellow (0.8, 0.8, 0), source is red (0.8, 0, 0).
    let red = vt::Value::Vec3fVec(vec![gf::vec3f(0.8, 0.0, 0.0)].into());
    assert_ne!(value.unwrap(), red, "local opinion should win over specialized");

    Ok(())
}

/// A prim with `instanceable = true` composes as instanceable.
#[test]
fn instanceable_true_parses_and_is_readable() -> Result<()> {
    let path = fixture_path("instanceable_metadata.usda");
    let stage = Stage::open(&path)?;

    assert!(stage.prim("/Root/InstancePrototype")?.is_instanceable()?);

    Ok(())
}

/// A prim with `instanceable = false` composes as not instanceable.
#[test]
fn instanceable_false_parses_and_is_readable() -> Result<()> {
    let path = fixture_path("instanceable_metadata.usda");
    let stage = Stage::open(&path)?;

    assert!(!stage.prim("/Root/NotInstanceable")?.is_instanceable()?);

    Ok(())
}

/// A prim without `instanceable` metadata defaults to not instanceable.
#[test]
fn instanceable_absent_defaults_false() -> Result<()> {
    let path = fixture_path("instanceable_metadata.usda");
    let stage = Stage::open(&path)?;

    assert!(!stage.prim("/Root")?.is_instanceable()?);

    Ok(())
}

// --- Variant fallback selection ---

/// A variant fallback should select the specified variant when no authored
/// selection exists. The prim should expose opinions from the fallback variant.
#[test]
fn variant_fallback_selects_preferred() -> Result<()> {
    let path = fixture_path("variant_fallback.usda");
    let fallbacks = pcp::VariantFallbackMap::new().add("shadingComplexity", ["simple"]);
    let stage = Stage::builder().variant_fallbacks(fallbacks).open(&path)?;

    // /NoSelection has no authored selection. With fallback "simple",
    // the complexity field should be 0.5 (not 1.0 from "full").
    let prop = sdf::Path::new("/NoSelection")?.append_property("complexity")?;
    let value = stage.attribute(&prop)?.get::<f64>()?;
    assert_eq!(value, Some(0.5), "fallback 'simple' should give complexity=0.5");

    Ok(())
}

/// An authored selection should take priority over a variant fallback at the
/// stage level.
#[test]
fn variant_fallback_does_not_override_authored() -> Result<()> {
    let path = fixture_path("variant_fallback.usda");
    let fallbacks = pcp::VariantFallbackMap::new().add("shadingComplexity", ["none"]);
    let stage = Stage::builder().variant_fallbacks(fallbacks).open(&path)?;

    // /Root has authored selection "full". Even with fallback "none",
    // the authored selection should win.
    let prop = sdf::Path::new("/Root")?.append_property("complexity")?;
    let value = stage.attribute(&prop)?.get::<f64>()?;
    assert_eq!(value, Some(1.0), "authored 'full' should win over fallback 'none'");

    Ok(())
}

/// `/A`, whose variant set `w` holds `b` with child `Old`.
const FALLBACK_SET: &str = r#"#usda 1.0
def "A" (
    prepend variantSets = "w"
) {
    variantSet "w" = {
        "b" {
            def "Old" {
            }
        }
    }
}
"#;

/// Writes `text` as the root layer of a stage in `dir` and opens it with
/// `fallbacks`.
fn open_fallbacks(dir: &tempfile::TempDir, text: &str, fallbacks: pcp::VariantFallbackMap) -> Result<Stage> {
    let root = dir.path().join("root.usda");
    fs::write(&root, text)?;
    Stage::builder()
        .variant_fallbacks(fallbacks)
        .open(root.to_str().unwrap())
}

/// Defines `child` inside variant `{w=a}` of `prim` on the layer `layer`.
fn add_fallback_variant(stage: &Stage, layer: &str, prim: &str, child: &str) -> Result<()> {
    let path = format!("{prim}{{w=a}}{child}");
    stage.edit_layer(layer, |e| {
        sdf::PrimSpec::new(e.data_mut(), path.as_str(), sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    Ok(())
}

/// A variant added ahead of the one a fallback chose selects it instead, and
/// resyncs the prim. C++ 26.08 keeps the cached selection until the stage is
/// reopened; this stage composes as a fresh one does.
#[test]
fn fallback_preferred_added() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_fallbacks(&dir, FALLBACK_SET, pcp::VariantFallbackMap::new().add("w", ["a", "b"]))?;
    assert_eq!(child_names(&stage, "/A")?, ["Old"]);
    let (notices, _sink) = capture_notices(&stage);
    let root = stage.root_layer().identifier().to_string();
    add_fallback_variant(&stage, &root, "/A", "New")?;
    assert_eq!(child_names(&stage, "/A")?, ["New"]);
    assert!(notices.borrow().resynced.contains(&sdf::path("/A")?));
    Ok(())
}

/// The preferred variant appears on a stage no sink observes: the fallback
/// is a dependency of the prim's composition, not of its notice.
#[test]
fn fallback_added_unobserved() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_fallbacks(&dir, FALLBACK_SET, pcp::VariantFallbackMap::new().add("w", ["a", "b"]))?;
    assert_eq!(child_names(&stage, "/A")?, ["Old"]);
    let root = stage.root_layer().identifier().to_string();
    add_fallback_variant(&stage, &root, "/A", "New")?;
    assert_eq!(child_names(&stage, "/A")?, ["New"]);
    Ok(())
}

/// A variant the fallback prefers less than the one it chose leaves the
/// selection, and the prim, as they were.
#[test]
fn fallback_weaker_added() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_fallbacks(&dir, FALLBACK_SET, pcp::VariantFallbackMap::new().add("w", ["b", "a"]))?;
    assert_eq!(child_names(&stage, "/A")?, ["Old"]);
    let (notices, _sink) = capture_notices(&stage);
    let root = stage.root_layer().identifier().to_string();
    add_fallback_variant(&stage, &root, "/A", "New")?;
    assert_eq!(child_names(&stage, "/A")?, ["Old"]);
    assert!(notices.borrow().resynced.is_empty());
    Ok(())
}

/// A variant set a prim names but no layer authors gains the variant its
/// fallback prefers.
#[test]
fn fallback_set_created() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let text = "#usda 1.0\ndef \"A\" (\n    prepend variantSets = \"w\"\n) {\n}\n";
    let stage = open_fallbacks(&dir, text, pcp::VariantFallbackMap::new().add("w", ["a"]))?;
    assert!(child_names(&stage, "/A")?.is_empty());
    let root = stage.root_layer().identifier().to_string();
    add_fallback_variant(&stage, &root, "/A", "New")?;
    assert_eq!(child_names(&stage, "/A")?, ["New"]);
    Ok(())
}

/// Of two prims referencing one asset, the one selecting by fallback takes
/// the preferred variant added to the asset; the one authoring its selection
/// keeps it and is not resynced.
#[test]
fn fallback_added_referenced() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let asset = dir.path().join("asset.usda");
    fs::write(&asset, FALLBACK_SET)?;
    let text = r#"#usda 1.0
def "R" (
    references = @./asset.usda@</A>
) {
}
def "S" (
    references = @./asset.usda@</A>
    variants = {
        string w = "b"
    }
) {
}
"#;
    let stage = open_fallbacks(&dir, text, pcp::VariantFallbackMap::new().add("w", ["a", "b"]))?;
    assert_eq!(child_names(&stage, "/R")?, ["Old"]);
    assert_eq!(child_names(&stage, "/S")?, ["Old"]);
    let (notices, _sink) = capture_notices(&stage);
    let layer = identifier_by_leaf(&stage, "asset.usda");
    add_fallback_variant(&stage, &layer, "/A", "New")?;
    assert_eq!(child_names(&stage, "/R")?, ["New"]);
    assert_eq!(child_names(&stage, "/S")?, ["Old"]);
    let resynced = notices.borrow().resynced.clone();
    assert!(resynced.contains(&sdf::path("/R")?), "{resynced:?}");
    assert!(
        !resynced.iter().any(|p| p.has_prefix(&sdf::path("/S").unwrap())),
        "{resynced:?}"
    );
    Ok(())
}

/// A variant set nested in a selected variant gains the variant its fallback
/// prefers.
#[test]
fn fallback_nested_added() -> Result<()> {
    let text = r#"#usda 1.0
def "A" (
    variants = {
        string v = "x"
    }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" (
            prepend variantSets = "w"
        ) {
            variantSet "w" = {
                "b" {
                    def "Old" {
                    }
                }
            }
        }
    }
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_fallbacks(&dir, text, pcp::VariantFallbackMap::new().add("w", ["a", "b"]))?;
    assert_eq!(child_names(&stage, "/A")?, ["Old"]);
    let root = stage.root_layer().identifier().to_string();
    add_fallback_variant(&stage, &root, "/A{v=x}", "New")?;
    assert_eq!(child_names(&stage, "/A")?, ["New"]);
    Ok(())
}

/// Instances of an asset whose fallback gains a preferred variant compose
/// it through their prototype.
#[test]
fn fallback_added_instanced() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("asset.usda"), FALLBACK_SET)?;
    let text = r#"#usda 1.0
def "I1" (
    instanceable = true
    references = @./asset.usda@</A>
) {
}
def "I2" (
    instanceable = true
    references = @./asset.usda@</A>
) {
}
"#;
    let stage = open_fallbacks(&dir, text, pcp::VariantFallbackMap::new().add("w", ["a", "b"]))?;
    assert_eq!(child_names(&stage, "/I1")?, ["Old"]);
    assert_eq!(child_names(&stage, "/I2")?, ["Old"]);
    let layer = identifier_by_leaf(&stage, "asset.usda");
    add_fallback_variant(&stage, &layer, "/A", "New")?;
    assert_eq!(child_names(&stage, "/I1")?, ["New"]);
    assert_eq!(child_names(&stage, "/I2")?, ["New"]);
    Ok(())
}

/// A fallback lookup that missed before a later variant selection authored
/// the set's selection still decides the prim: the preferred variant added
/// later wins, as a fresh composition chooses it. With the sets declared the
/// other way round the authored selection is found first and stays.
#[test]
fn fallback_retried() -> Result<()> {
    for (sets, expected) in [(r#"["w", "t"]"#, "New"), (r#"["t", "w"]"#, "Old")] {
        let text = format!(
            r#"#usda 1.0
def "A" (
    prepend variantSets = {sets}
) {{
    variantSet "w" = {{
        "b" {{
            def "Old" {{
            }}
        }}
    }}
    variantSet "t" = {{
        "show" (
            variants = {{
                string w = "b"
            }}
        ) {{
        }}
    }}
}}
"#
        );
        let dir = tempfile::tempdir()?;
        let fallbacks = pcp::VariantFallbackMap::new().add("w", ["a"]).add("t", ["show"]);
        let stage = open_fallbacks(&dir, &text, fallbacks)?;
        assert_eq!(child_names(&stage, "/A")?, ["Old"], "{sets}");
        let root = stage.root_layer().identifier().to_string();
        add_fallback_variant(&stage, &root, "/A", "New")?;
        assert_eq!(child_names(&stage, "/A")?, [expected], "{sets}");
    }
    Ok(())
}

/// Removing the variant a fallback chose selects the next one, whose
/// opinions reach a child of the prim already composed.
#[test]
fn fallback_winner_removed() -> Result<()> {
    let text = r#"#usda 1.0
def "A" (
    prepend variantSets = "w"
) {
    variantSet "w" = {
        "b" {
        }
        "c" {
            over "Shared" {
                int x = 2
            }
        }
    }
    def "Shared" {
    }
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_fallbacks(&dir, text, pcp::VariantFallbackMap::new().add("w", ["b", "c"]))?;
    let x = sdf::path("/A/Shared.x")?;
    assert_eq!(stage.attribute(&x)?.get::<i32>()?, None);
    let root = stage.root_layer().identifier().to_string();
    stage.edit_layer(&root, |e| {
        e.remove_spec(&sdf::path("/A{w=b}")?)?;
        Ok(())
    })?;
    assert_eq!(stage.attribute(&x)?.get::<i32>()?, Some(2));
    Ok(())
}

// --- Inherit child propagation ---

/// A prim that inherits a class should expose the class's children even
/// when the inheriting prim has no local override for them.
#[test]
fn inherit_child_exists_without_local_override() -> Result<()> {
    let path = fixture_path("inherit_child_propagation.usda");
    let stage = Stage::open(&path)?;

    // /Instance inherits /BaseClass which has child /BaseClass/Child.
    // /Instance/Child should exist even though Instance has no local "Child".
    let children = child_names(&stage, "/Instance")?;
    assert!(
        children.contains(&"Child".to_string()),
        "inherited child should appear: got {children:?}"
    );

    // The inherited property should be accessible.
    assert!(
        stage
            .prim("/Instance/Child")?
            .property_names()?
            .iter()
            .any(|n| n.as_str() == "name"),
        "property from inherited child should be visible"
    );

    Ok(())
}

/// Nested children from an inherited class should propagate through
/// multiple levels even without local overrides at any level.
#[test]
fn inherit_nested_child_propagation() -> Result<()> {
    let path = fixture_path("inherit_nested_child.usda");
    let stage = Stage::open(&path)?;

    // /Prim inherits /Base. /Base/A/B exists with val=1.0.
    // /Prim/A should exist, /Prim/A/B should exist.
    let a_children = child_names(&stage, "/Prim")?;
    assert!(
        a_children.contains(&"A".to_string()),
        "first-level child: got {a_children:?}"
    );

    let b_children = child_names(&stage, "/Prim/A")?;
    assert!(
        b_children.contains(&"B".to_string()),
        "second-level child: got {b_children:?}"
    );

    assert!(
        stage
            .prim("/Prim/A/B")?
            .property_names()?
            .iter()
            .any(|n| n.as_str() == "val"),
        "deeply nested inherited property should be visible"
    );

    Ok(())
}

/// Children should propagate through an inherit chain (Leaf → Middle → `GrandBase`).
#[test]
fn inherit_chain_child_propagation() -> Result<()> {
    let path = fixture_path("inherit_chain_child.usda");
    let stage = Stage::open(&path)?;

    // /Leaf inherits /Middle which inherits /GrandBase.
    // /GrandBase/Deep exists with x=42. /Leaf/Deep should exist.
    let children = child_names(&stage, "/Leaf")?;
    assert!(
        children.contains(&"Deep".to_string()),
        "chain-inherited child: got {children:?}"
    );

    assert!(
        stage
            .prim("/Leaf/Deep")?
            .property_names()?
            .iter()
            .any(|n| n.as_str() == "x"),
        "property from chain-inherited child should be visible"
    );

    Ok(())
}

/// A session layer's opinions should be stronger than the root layer's.
#[test]
fn session_layer_opinion_wins() -> Result<()> {
    let stage = open_with_session()?;

    assert!(stage.has_session_layer());
    assert_eq!(stage.layer_count(), 2);
    assert!(
        stage
            .session_layer()
            .expect("configured session layer")
            .identifier()
            .ends_with("session_layer.usda")
    );

    let prop = sdf::Path::new("/World")?.append_property("radius")?;
    let value = stage.attribute(&prop)?.get::<f64>()?;
    assert_eq!(value, Some(99.0), "session layer opinion should win");

    Ok(())
}

/// The session layer can add properties not present in the root layer.
#[test]
fn session_layer_adds_properties() -> Result<()> {
    let stage = open_with_session()?;

    let prop = sdf::Path::new("/World")?.append_property("visibility")?;
    let value = stage.attribute(&prop)?.get::<String>()?;
    assert_eq!(value, Some("hidden".to_string()));

    Ok(())
}

/// The root layer's properties not overridden by the session layer
/// should still be accessible.
#[test]
fn session_layer_preserves_root_opinions() -> Result<()> {
    let stage = open_with_session()?;

    let prop = sdf::Path::new("/World")?.append_property("name")?;
    let value = stage.attribute(&prop)?.get::<String>()?;
    assert_eq!(value, Some("root".to_string()));

    Ok(())
}

#[test]
fn mask_traverse() -> Result<()> {
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/World/ActiveParent/Child"])?)
        .open("fixtures/stage_queries.usda")?;

    assert_eq!(
        stage.root_prims()?.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
        ["World"]
    );
    assert_eq!(child_names(&stage, "/World")?, vec!["ActiveParent"]);
    assert_eq!(child_names(&stage, "/World/ActiveParent")?, vec!["Child"]);

    assert!(stage.prim("/World")?.is_valid()?);
    assert!(stage.prim("/World/ActiveParent/Child")?.is_valid()?);
    assert!(!stage.prim("/World/Group")?.is_valid()?);
    assert_eq!(stage.prim("/World/Group")?.kind()?, None);

    let mut prims = Vec::new();
    stage.traverse(PrimPredicate::ALL, |p| prims.push(p.as_str().to_string()))?;
    assert_eq!(
        prims,
        vec!["/World", "/World/ActiveParent", "/World/ActiveParent/Child"]
    );
    Ok(())
}

#[test]
fn mask_skips_dependency() -> Result<()> {
    let path = composition_path("references/reference_invalid.usda");
    let stage = Stage::builder()
        .mask(StagePopulationMask::new(["/World/cube"])?)
        .open(&path)?;

    assert_eq!(
        stage.root_prims()?.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
        ["World"]
    );
    assert_eq!(child_names(&stage, "/World")?, vec!["cube"]);
    assert!(!stage.prim("/World/invalid_reference")?.is_valid()?);
    Ok(())
}

/// `Stage::custom_layer_data` reads the root layer's `customLayerData`
/// dictionary (C++ `UsdStage::GetRootLayer()->GetCustomLayerData`).
#[test]
fn custom_layer_data() -> Result<()> {
    let stage = in_memory_stage()?;
    assert!(stage.custom_layer_data()?.is_none());

    let dict = vt::Value::Dictionary([("tool".to_string(), vt::Value::String("rs".into()))].into());
    stage.set_custom_layer_data(dict)?;

    let Some(vt::Value::Dictionary(read)) = stage.custom_layer_data()? else {
        panic!("customLayerData should resolve to a dictionary");
    };
    assert_eq!(read.get("tool"), Some(&vt::Value::String("rs".into())));
    Ok(())
}

#[test]
fn create_attribute() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Sphere")?.set_type_name("Sphere")?;
    stage.create_attribute("/Sphere.radius", "double")?;

    let attr = stage.attribute("/Sphere.radius")?;
    assert_eq!(attr.type_name()?, Some(sdf::ValueTypeName::DOUBLE));
    assert!(attr.is_custom()?, "generic attributes are authored custom");
    // The property composes as an attribute (not a relationship).
    let radius = sdf::Path::new("/Sphere.radius")?;
    let attrs = stage.prim("/Sphere")?.attributes()?;
    assert!(attrs.iter().any(|a| a.path() == &radius));
    Ok(())
}

#[test]
fn create_relationship() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Mesh")?.set_type_name("Mesh")?;
    let rel = stage.create_relationship("/Mesh.material:binding")?;

    assert!(rel.is_custom()?, "generic relationships are authored custom");
    // The property composes as a relationship (not an attribute).
    let binding = sdf::Path::new("/Mesh.material:binding")?;
    let rels = stage.prim("/Mesh")?.relationships()?;
    assert!(rels.iter().any(|r| r.path() == &binding));
    Ok(())
}

/// `defaultPrim` writes target the root layer regardless of `EditTarget`
/// (mirrors C++ `UsdStage::SetDefaultPrim` going through `GetRootLayer`).
/// In-memory root with a file-loaded session layer; setting the edit
/// target to the read-only session layer must not block the write.
#[test]
fn default_prim_targets_root() -> Result<()> {
    let session = fixture_path("session_layer.usda");
    let stage = Stage::builder().session_layer(&session).in_memory("anon.usda")?;
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    stage.set_edit_target(EditTarget::for_layer(session_id))?;
    stage.set_default_prim("World")?;
    assert_eq!(stage.default_prim().as_deref(), Some("World"));
    Ok(())
}

/// Exercises `StageBuilder::in_memory`'s session-layer branch: the
/// anonymous root must end up at `session_layer_count`, the edit target
/// must point there, and authoring on the in-memory root must work
/// (with the session layer remaining read-only).
#[test]
fn in_memory_session_layer() -> Result<()> {
    let session = fixture_path("session_layer.usda");
    let stage = Stage::builder().session_layer(&session).in_memory("anon.usda")?;
    assert!(stage.has_session_layer());
    assert_eq!(stage.layer_count(), 2);
    assert_eq!(stage.edit_target().layer_identifier(), stage.root_layer().identifier());
    stage.define_prim("/World")?.set_type_name("Xform")?;
    assert!(stage.prim("/World")?.is_defined()?);
    Ok(())
}

/// `edit_context` restores the previous edit target when the guard drops.
#[test]
fn edit_context_restores_on_drop() -> Result<()> {
    let session = fixture_path("session_layer.usda");
    let stage = Stage::builder().session_layer(&session).in_memory("anon.usda")?;
    let root_id = stage.root_layer().identifier().to_string();
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    assert_eq!(stage.edit_target().layer_identifier(), root_id);
    {
        let _ctx = stage.edit_context(EditTarget::for_layer(session_id.clone()))?;
        assert_eq!(stage.edit_target().layer_identifier(), session_id);
    }
    assert_eq!(stage.edit_target().layer_identifier(), root_id);
    Ok(())
}

/// The guard restores the target even when the scope exits early via `?`.
#[test]
fn edit_context_restores_on_error() -> Result<()> {
    let session = fixture_path("session_layer.usda");
    let stage = Stage::builder().session_layer(&session).in_memory("anon.usda")?;
    let root_id = stage.root_layer().identifier().to_string();
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    assert_eq!(stage.edit_target().layer_identifier(), root_id);
    let authored: std::result::Result<(), StageAuthoringError> = (|| {
        let _ctx = stage.edit_context(EditTarget::for_layer(session_id))?;
        // Authoring a prim at a property path is invalid; the write fails and
        // `?` returns from this closure with the guard still in scope.
        stage.define_prim("/A.x")?;
        Ok(())
    })();
    assert!(authored.is_err());
    assert_eq!(stage.edit_target().layer_identifier(), root_id);
    Ok(())
}

/// A significant edit inside a variant must invalidate the composed
/// (variant-stripped) prim, whose cache key is not on the variant path's
/// ancestor chain.
#[test]
fn variant_edit_invalidates_stripped_path() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.edit_target().layer_identifier().to_string();
    stage.define_prim("/Prim")?;

    // Cache a composed miss at the scene path.
    assert!(!stage.prim("/Prim/child")?.is_valid()?);
    assert!(stage.is_indexed(&sdf::path("/Prim/child")?));

    // Author the child inside the variant: `/Prim/child` -> `/Prim{set=sel}child`.
    stage.set_edit_target(EditTarget::for_local_direct_variant(
        root,
        sdf::path("/Prim{set=sel}")?,
    )?)?;
    stage.define_prim("/Prim/child")?;

    // The stripped composed key is dropped, and settlement retires it, since
    // nothing composes there yet.
    assert!(!stage.is_indexed(&sdf::path("/Prim/child")?));
    Ok(())
}

#[test]
fn clip_skips_missing_attr() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
}
"#,
        r#"#usda 1.0
def "Model"
{
    float ghost
}
"#,
        r#"#usda 1.0
def "Model"
{
    float ghost.timeSamples = {
        0: 7
    }
}
"#,
    )?;

    let stage = Stage::open(&root)?;
    assert!(
        !stage
            .prim("/Model")?
            .property_names()?
            .iter()
            .any(|n| n.as_str() == "ghost"),
        "the clip must not fabricate an attribute"
    );
    assert_eq!(
        stage
            .attribute("/Model.ghost")?
            .get_at::<vt::Value>(usd::TimeCode::new(0.0))?,
        None
    );
    Ok(())
}

/// An attribute a schema declares and no layer authors takes its value from a
/// clip that authors one: the stage holds the attribute, so the clip answers
/// for it as for an authored one, at every query that resolves a value.
#[test]
fn clip_answers_declared_attr() -> Result<()> {
    static SITE: &usd::SchemaFamily<'_> = &usd::SchemaFamily::new(
        "site",
        &[usd::SchemaDecl::new("Widget", usd::SchemaKind::ConcreteTyped)
            .bases(&["Typed"])
            .properties(&[usd::PropertyDecl::attribute("size", "float")])],
    );
    let dir = tempfile::tempdir()?;
    let root = write_clip_scene(
        dir.path(),
        r#"#usda 1.0
def Widget "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Model"
            double2[] active = [(0, 0)]
        }
    }
)
{
}
"#,
        r#"#usda 1.0
def "Model"
{
    float size
}
"#,
        r#"#usda 1.0
def "Model"
{
    float size.timeSamples = {
        0: 7,
        2: 9,
    }
}
"#,
    )?;

    let stage = Stage::builder()
        .schema_registry(usd::SchemaRegistry::builder().register(SITE).build()?)
        .open(&root)?;
    let size = stage.attribute("/Model.size")?;
    assert_eq!(size.get_at::<f32>(usd::TimeCode::new(2.0))?, Some(9.0));
    assert_eq!(size.query().get_at::<f32>(usd::TimeCode::new(0.0))?, Some(7.0));
    assert_eq!(size.resolve_info()?.source(), usd::ResolveInfoSource::ValueClips);
    assert_eq!(stage.time_sample_times("/Model.size")?, Some(vec![0.0, 2.0]));
    assert_eq!(stage.num_time_samples("/Model.size")?, 2);
    assert!(stage.value_might_be_time_varying("/Model.size")?);
    Ok(())
}

// Stage change listeners (C++ `UsdNotice`), exercised through the public API.

/// A listener installed with `set_listener` fires once per edit, and the
/// notice's `resynced` paths name the prim whose composition changed.
#[test]
fn listener_fires_on_define() -> Result<()> {
    let stage = in_memory_stage()?;
    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let count = Rc::new(Cell::new(0u32));
    let _token = {
        let (resynced, count) = (resynced.clone(), count.clone());
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            count.set(count.get() + 1);
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
        }))?
    };
    stage.define_prim("/World")?;
    assert_eq!(count.get(), 1);
    assert!(resynced.borrow().contains(&sdf::Path::new("/World")?));
    Ok(())
}

/// A pure value edit reports its path under `changed_info_only` (not
/// `resynced`), and `changed_fields` names the authored field.
#[test]
fn listener_info_only() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/World")?;
    let attr = stage.create_attribute("/World.size", "double")?;
    let info: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let has_default = Rc::new(Cell::new(false));
    let _token = {
        let (info, resynced, has_default) = (info.clone(), resynced.clone(), has_default.clone());
        let size = sdf::Path::new("/World.size")?;
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            info.borrow_mut().extend(oc.changed_info_only.iter().cloned());
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
            if oc.changed_fields(&size).any(|t| t.as_str() == "default") {
                has_default.set(true);
            }
        }))?
    };
    attr.set(2.0_f64)?;
    assert!(info.borrow().contains(&sdf::Path::new("/World.size")?));
    assert!(resynced.borrow().is_empty());
    assert!(has_default.get());
    Ok(())
}

/// An info-only edit authored through a variant edit target reports its path
/// in stage namespace (`/Prim.size`), translated from the `{set=sel}` layer
/// namespace through the target's mapping, not the raw spec path. The
/// stage-namespace path round-trips through `changed_fields`, which translates
/// it back to the `{set=sel}` change-list key.
#[test]
fn listener_info_under_variant_target() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.edit_target().layer_identifier().to_string();
    stage.define_prim("/Prim")?;
    stage.set_edit_target(EditTarget::for_local_direct_variant(
        root.clone(),
        sdf::path("/Prim{set=sel}")?,
    )?)?;
    // Create the attribute inside the variant and select that variant before
    // installing the listener, so the listener only observes the info-only
    // `set` below, and so the attribute composes: the value write validates
    // against its declaration.
    let attr = stage.create_attribute("/Prim.size", "double")?;
    stage.layer(&root)?.expect("root layer is live").edit(|e| {
        let mut prim = e.prim_mut("/Prim")?.expect("the prim spec is on the root layer");
        prim.set(
            sdf::FieldKey::VariantSetNames.as_str(),
            vt::Value::StringListOp(sdf::StringListOp::prepended(["set".to_owned()])),
        );
        prim.set_variant_selection("set", "sel")?;
        Ok(())
    })?;

    let info: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let has_default = Rc::new(Cell::new(false));
    let _token = {
        let (info, has_default) = (info.clone(), has_default.clone());
        let size = sdf::path("/Prim.size")?;
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            info.borrow_mut().extend(oc.changed_info_only.iter().cloned());
            // `changed_fields` takes the stage-namespace path from
            // `changed_info_only` and finds the field under the layer key.
            if oc.changed_fields(&size).any(|t| t.as_str() == "default") {
                has_default.set(true);
            }
        }))?
    };
    attr.set(2.0_f64)?;

    assert!(info.borrow().contains(&sdf::path("/Prim.size")?));
    assert!(!info.borrow().contains(&sdf::path("/Prim{set=sel}.size")?));
    assert!(has_default.get());
    Ok(())
}

/// A structural edit through a variant edit target reports its resynced path in
/// stage namespace. The first child adds the variant set to `/Prim`, which
/// resyncs it (C++ `DidChangePrimVariantSets`). The literal authored path the
/// change pipeline fans out (`/Prim{set=sel}child`) must not leak into
/// `resynced`.
#[test]
fn listener_resync_under_variant_target() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.edit_target().layer_identifier().to_string();
    stage.define_prim("/Prim")?;
    stage.set_edit_target(EditTarget::for_local_direct_variant(
        root,
        sdf::path("/Prim{set=sel}")?,
    )?)?;

    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let resynced = resynced.clone();
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
        }))?
    };
    stage.define_prim("/Prim/child")?;

    assert!(resynced.borrow().contains(&sdf::path("/Prim")?));
    assert!(!resynced.borrow().contains(&sdf::path("/Prim{set=sel}child")?));
    Ok(())
}

/// A child authored inside a variant the prim already selects resyncs that
/// child alone: the variant set stays as it was.
#[test]
fn selected_variant_child_narrow() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Prim" (
    variants = { string set = "sel" }
    prepend variantSets = "set"
)
{
    variantSet "set" = {
        "sel" {
        }
    }
}
"#,
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/Prim")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Prim{set=sel}child", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    assert!(stage.prim("/Prim/child")?.is_valid()?);
    assert_eq!(notices.borrow().resynced, paths(&["/Prim/child"]));
    Ok(())
}

/// A variant edit target composed over a reference authors into the *referenced*
/// layer's namespace, so the literal `/Source{set=sel}New` and its
/// variant-stripped form `/Source/New` are both layer paths, not stage paths.
/// Only the mapped `/MyPrim/New` may reach `resynced`.
#[test]
fn listener_referenced_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src.usda");
    fs::write(
        &src,
        "#usda 1.0

def \"Source\" (
    variants = { string set = \"sel\" }
    prepend variantSets = \"set\"
)
{
    variantSet \"set\" = {
        \"sel\" {
            def \"Kid\" {}
        }
    }
}
",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0

def \"MyPrim\" (
    references = @src.usda@</Source>
)
{
}
",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(
        stage.prim("/MyPrim/Kid")?.is_valid()?,
        "the variant composes through the reference"
    );

    let arc = stage.edit_target_for_node(&sdf::path("/MyPrim")?, EditTargetArc::Reference)?;
    let variant = EditTarget::for_local_direct_variant(arc.layer_identifier(), sdf::path("/Source{set=sel}")?)?;
    stage.set_edit_target(variant.compose_over(&arc))?;

    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let resynced = resynced.clone();
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
        }))?
    };
    stage.define_prim("/MyPrim/New")?;

    // Both authored spellings — `/Source{set=sel}New` through the variant node
    // and `/Source` through the reference — translate onto the one composed
    // path the new prim occupies.
    assert_eq!(*resynced.borrow(), vec![sdf::path("/MyPrim/New")?]);
    Ok(())
}

/// A local layer shares the stage's namespace only after variant selections are
/// stripped: a spec authored straight into `/Prim{set=sel}child` is reported
/// in stage namespace. The edit adds the variant set to `/Prim`, which
/// resyncs it (C++ `DidChangePrimVariantSets`).
#[test]
fn local_variant_resync_stripped() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Prim")?;
    let (notices, _sink) = capture_notices(&stage);
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(
            e.data_mut(),
            sdf::path("/Prim{set=sel}child").expect("valid path"),
            sdf::Specifier::Def,
            "",
        )?;
        Ok(())
    })?;
    stage.prim("/Prim")?.is_valid()?;

    assert_eq!(notices.borrow().resynced, paths(&["/Prim"]));
    Ok(())
}

/// Switching the edit target delivers `EditTargetChanged`; re-setting the same
/// target is a no-op and fires nothing.
#[test]
fn listener_edit_target_changed() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.root_layer().identifier().to_string();
    let sub = sdf::Layer::new_anonymous("sub.usda");
    let sub_id = sub.identifier().to_string();
    stage.insert_layer(&root, 0, sub, sdf::LayerOffset::IDENTITY)?;
    let count = Rc::new(Cell::new(0u32));
    let _token = {
        let count = count.clone();
        stage.add_sink(RecordingSink {
            edit_target: Some(Box::new(move |_stage| count.set(count.get() + 1))),
            ..Default::default()
        })?
    };
    stage.set_edit_target(EditTarget::for_layer(sub_id.clone()))?;
    assert_eq!(count.get(), 1);
    stage.set_edit_target(EditTarget::for_layer(sub_id))?;
    assert_eq!(count.get(), 1);
    Ok(())
}

/// An `EditContext` fires `EditTargetChanged` on both entry and restore, so a
/// listener tracking the edit target stays consistent across the scope.
#[test]
fn listener_edit_context_restore() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.root_layer().identifier().to_string();
    let sub = sdf::Layer::new_anonymous("sub.usda");
    let sub_id = sub.identifier().to_string();
    stage.insert_layer(&root, 0, sub, sdf::LayerOffset::IDENTITY)?;
    let count = Rc::new(Cell::new(0u32));
    let _token = {
        let count = count.clone();
        stage.add_sink(RecordingSink {
            edit_target: Some(Box::new(move |_stage| count.set(count.get() + 1))),
            ..Default::default()
        })?
    };
    {
        let _ctx = stage.edit_context(EditTarget::for_layer(sub_id))?;
        assert_eq!(count.get(), 1); // entry fired
    } // drop restores the previous target → fires again
    assert_eq!(count.get(), 2);
    Ok(())
}

/// Muting and unmuting a layer deliver `LayerMutingChanged` with the changed
/// identifiers; a redundant mute/unmute fires nothing.
#[test]
fn listener_layer_muting() -> Result<()> {
    let stage = in_memory_stage()?;
    let muted = Rc::new(RefCell::new(Vec::<String>::new()));
    let unmuted = Rc::new(RefCell::new(Vec::<String>::new()));
    let _token = {
        let (muted, unmuted) = (muted.clone(), unmuted.clone());
        stage.add_sink(RecordingSink {
            // No such layer is loaded, so the toggle recomposes nothing: it
            // is reported, unlike a no-op load-rules edit, and no composed
            // change follows it.
            mute_objects: Some(Box::new(|_, resynced| {
                panic!("nothing was cached against the layer: {resynced:?}");
            })),
            muting: Some(Box::new(move |_stage, layer, is_muted| {
                if is_muted {
                    muted.borrow_mut().push(layer.to_string());
                } else {
                    unmuted.borrow_mut().push(layer.to_string());
                }
            })),
            ..Default::default()
        })?
    };
    stage.mute_layer("weak.usda");
    stage.mute_layer("weak.usda"); // already muted — no notice
    stage.unmute_layer("weak.usda");
    stage.unmute_layer("weak.usda"); // already unmuted — no notice
    assert_eq!(*muted.borrow(), vec!["weak.usda".to_string()]);
    assert_eq!(*unmuted.borrow(), vec!["weak.usda".to_string()]);
    Ok(())
}

/// Opens a two-level nested-instancing stage, returning it with both prototype
/// roots composed (and the temp dir that must outlive it).
///
/// `/A` instances `Model` from `model.usda`, whose own child instances `Inner`
/// from `inner.usda`; `model.usda` sublayers `detail.usda`. Every `instanceable`
/// opinion sits in the layer that introduces the prim, so it is instance-local
/// to the prototype it produces and a prototype registers only the stack its
/// shared content composes — never its referrer's. That keeps the nested
/// prototype off the victim lists below, so a test that sees its root saw the
/// cascade report it rather than a victim covering it.
fn nested_instancing_stage() -> Result<(tempfile::TempDir, Stage, sdf::Path, sdf::Path)> {
    let dir = tempfile::tempdir()?;
    let root = write_nested_instancing_scene(dir.path())?;
    let stage = Stage::open(&root)?;
    let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
    let nested = stage
        .prim(outer.append_path("Nested")?)?
        .prototype()?
        .expect("the nested prim is an instance");
    Ok((dir, stage, outer, nested))
}

/// Writes the scene [`nested_instancing_stage`] opens, returning the root
/// layer's path.
fn write_nested_instancing_scene(dir: &FsPath) -> Result<String> {
    fs::write(
        dir.join("inner.usda"),
        "#usda 1.0\n\ndef \"Inner\"\n{\n    def \"Leaf\"\n    {\n        custom double v = 1\n    }\n}\n",
    )?;
    fs::write(
        dir.join("detail.usda"),
        "#usda 1.0\n\nover \"Model\"\n{\n    custom double d = 2\n}\n",
    )?;
    fs::write(
        dir.join("model.usda"),
        "#usda 1.0\n(\n    subLayers = [@detail.usda@]\n)\n\ndef \"Model\"\n{\n    def \"Nested\" (\n        instanceable = true\n        references = @inner.usda@</Inner>\n    )\n    {\n    }\n}\n",
    )?;
    let root = dir.join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\ndef \"A\" (\n    instanceable = true\n    references = @model.usda@</Model>\n)\n{\n}\n",
    )?;
    Ok(root.to_str().expect("utf-8 path").to_string())
}

/// A mute reports what it invalidated, prototypes included. `detail.usda`
/// reaches only the outer prototype's stack, so the nested root is on no
/// victim's ancestor chain and appears solely because the cascade named it.
#[test]
fn mute_reports_prototypes() -> Result<()> {
    let (_dir, stage, outer, nested) = nested_instancing_stage()?;
    let (notices, _sink) = capture_notices(&stage);
    stage.mute_layer(identifier_by_leaf(&stage, "detail.usda"));

    let reported = &notices.borrow().muting;
    assert!(reported.contains(&sdf::path("/A")?), "the instance: {reported:?}");
    assert!(reported.contains(&outer), "the outer prototype: {reported:?}");
    assert!(reported.contains(&nested), "the nested prototype: {reported:?}");
    Ok(())
}

/// An unload reports the prototypes it retired. Its victim list is `/A` alone —
/// the ancestor walk stops at the root's `Rule::All` — so neither root can
/// arrive any other way.
#[test]
fn unload_reports_prototypes() -> Result<()> {
    let (_dir, stage, outer, nested) = nested_instancing_stage()?;
    let (notices, _sink) = capture_notices(&stage);
    stage.unload("/A")?;

    let reported = &notices.borrow().load_rules;
    assert!(reported.contains(&outer), "the outer prototype: {reported:?}");
    assert!(reported.contains(&nested), "the nested prototype: {reported:?}");
    Ok(())
}

/// An `expressionVariables` edit on a *referenced* layer flips that stack's
/// variable source, resyncing its users. The stack is not the root's, so the
/// resync is the affected prims rather than a blanket `/`, and the nested
/// prototype — whose shared content composes `inner.usda`, not this stack — is
/// named only by the cascade.
#[test]
fn vars_edit_reports_prototypes() -> Result<()> {
    let (_dir, stage, outer, nested) = nested_instancing_stage()?;
    let (notices, _sink) = capture_notices(&stage);
    let model = identifier_by_leaf(&stage, "model.usda");
    stage
        .layer(&model)?
        .expect("the referenced layer is live")
        .edit(|e| e.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("x".into()))])))?;
    // A direct layer edit is queued; the composed notice lands on the next drain.
    stage.prim("/A")?.is_valid()?;

    let reported = &notices.borrow().resynced;
    assert!(
        !reported.contains(&sdf::path("/")?),
        "a non-root stack resyncs no blanket"
    );
    assert!(reported.contains(&outer), "the outer prototype: {reported:?}");
    assert!(reported.contains(&nested), "the nested prototype: {reported:?}");
    Ok(())
}

/// An ordinary significant edit retires the prototypes its prim shared, and
/// those roots reach the notice only through the apply phase: the tiers naming
/// `/A` were classified before it ran.
#[test]
fn significant_edit_reports_prototypes() -> Result<()> {
    let (_dir, stage, outer, nested) = nested_instancing_stage()?;
    let (notices, _sink) = capture_notices(&stage);
    stage
        .prim("/A")?
        .set_metadata(sdf::FieldKey::Instanceable.as_str(), vt::Value::Bool(false))?;

    let reported = &notices.borrow().resynced;
    assert!(reported.contains(&sdf::path("/A")?), "the edited prim: {reported:?}");
    assert!(reported.contains(&outer), "the outer prototype: {reported:?}");
    assert!(reported.contains(&nested), "the nested prototype: {reported:?}");
    Ok(())
}

/// Once its subscription detaches, a sink hears no further changes.
#[test]
fn unset_stops_delivery() -> Result<()> {
    let stage = in_memory_stage()?;
    let count = Rc::new(Cell::new(0u32));
    let sink = {
        let count = count.clone();
        stage.add_sink(move |_: &Stage, _: &CommittedChange<'_>| count.set(count.get() + 1))?
    };
    stage.define_prim("/A")?;
    assert_eq!(count.get(), 1);
    sink.detach().map_err(|(_, error)| error)?;
    stage.define_prim("/B")?;
    assert_eq!(count.get(), 1);
    Ok(())
}

/// A layer sink's `before_commit` sees the staged edit — the edited layer, its
/// non-empty overlay, and the derived change record — before the overlay
/// commits, fired by an edit routed through the stage.
#[test]
fn layer_sink_sees_staged() -> Result<()> {
    let stage = in_memory_stage()?;
    let root = stage.root_layer().identifier().to_string();
    let seen = Rc::new(RefCell::new(String::new()));
    let staged = Rc::new(Cell::new(false));
    {
        let (seen, staged) = (seen.clone(), staged.clone());
        stage.root_layer().add_sink(RecordingLayerSink {
            before: Some(Box::new(move |change| {
                seen.replace(change.layer_identifier.to_string());
                if !change.overlay.is_empty() && !change.change_list.is_empty() {
                    staged.set(true);
                }
                Ok(())
            })),
            ..Default::default()
        })?;
    }
    stage.define_prim("/World")?;
    assert_eq!(*seen.borrow(), root, "before_commit saw the edited layer");
    assert!(
        staged.get(),
        "the staged overlay and change list are populated pre-commit"
    );
    Ok(())
}

/// A layer sink's `before_commit` rejection aborts the edit: the error surfaces
/// as [`StageAuthoringError::Rejected`] and the staged change rolls back,
/// leaving the prim uncreated.
#[test]
fn layer_sink_veto_rolls_back() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.root_layer().add_sink(RecordingLayerSink {
        before: Some(Box::new(|_change| {
            Err(sdf::sink::Error::new("policy forbids this edit"))
        })),
        ..Default::default()
    })?;
    let result = stage.define_prim("/World");
    assert!(matches!(result, Err(StageAuthoringError::Rejected(_))));
    assert!(!stage.prim("/World")?.is_valid()?, "the rejected edit rolled back");
    Ok(())
}

/// A batched namespace edit delivers one composed `after_commit` for the whole
/// batch, and a dry run fires nothing.
#[test]
fn namespace_edit_fires_sink() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A/B")?;
    let after = Rc::new(Cell::new(0u32));
    let _sink = {
        let after = after.clone();
        stage.add_sink(move |_: &Stage, _: &CommittedChange<'_>| after.set(after.get() + 1))?
    };
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.delete_prim("/A/B").unwrap();
    // A dry run proves the batch applies but commits nothing — no sink fires.
    editor.can_apply().unwrap();
    assert_eq!(after.get(), 0, "a dry run does not reach after_commit");
    editor.apply()?;
    assert_eq!(after.get(), 1, "the namespace edit delivered after_commit once");
    assert!(!stage.prim("/A/B")?.is_valid()?);
    Ok(())
}

/// Planning composes an edit still sitting in the pending queue, so a dry run
/// validates against it: deleting `/Queued` resolves rather than failing as a
/// missing source. The dry run itself stages nothing, so the prim survives.
#[test]
fn can_apply_queued_edit() -> Result<()> {
    let stage = in_memory_stage()?;
    // Author directly and take no composed read, so the edit is still queued.
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Queued", sdf::Specifier::Def, "")?;
        Ok(())
    })?;

    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.delete_prim("/Queued").unwrap();
    editor.can_apply().expect("planning drains, so /Queued composes");

    assert!(
        stage.prim("/Queued")?.is_valid()?,
        "the dry run staged nothing, so the queued prim survives"
    );
    Ok(())
}

/// A layer sink's veto on any layer aborts a multi-layer namespace edit
/// wholesale: every layer rolls back, leaving the composed scene untouched.
#[test]
fn namespace_edit_veto_atomic() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A/B")?;
    stage.root_layer().add_sink(RecordingLayerSink {
        before: Some(Box::new(|_| Err(sdf::sink::Error::new("locked")))),
        ..Default::default()
    })?;
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.delete_prim("/A/B").unwrap();
    assert!(matches!(
        editor.apply(),
        Err(usd::NamespaceEditError::Stage(StageAuthoringError::Rejected(_)))
    ));
    assert!(stage.prim("/A/B")?.is_valid()?, "the vetoed batch left the prim intact");
    Ok(())
}

/// An edit authored through a `Prim` handle (not a `Stage` method) still fires
/// the sink — capture is stage-level, not method-level.
#[test]
fn sink_handle_edit_fires() -> Result<()> {
    let stage = in_memory_stage()?;
    let prim = stage.define_prim("/World")?;
    let count = Rc::new(Cell::new(0u32));
    let _sink = {
        let count = count.clone();
        stage.add_sink(move |_: &Stage, _: &CommittedChange<'_>| count.set(count.get() + 1))?
    };
    prim.set_type_name("Xform")?;
    assert_eq!(count.get(), 1, "a handle edit reaches the stage's sink");
    Ok(())
}

/// A sink observes only edits committed after it was installed; a prior edit is
/// not replayed to it.
#[test]
fn sink_only_sees_edits_after_install() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/Before")?;
    let count = Rc::new(Cell::new(0u32));
    let _sink = {
        let count = count.clone();
        stage.add_sink(move |_: &Stage, _: &CommittedChange<'_>| count.set(count.get() + 1))?
    };
    stage.define_prim("/After")?;
    assert_eq!(count.get(), 1, "only the post-install edit is observed");
    Ok(())
}

/// A layer-stack-significant edit (here `timeCodesPerSecond`) drops every
/// cached index, so the notice reports a stage-wide resync at the pseudo-root
/// rather than an empty `resynced`.
#[test]
fn listener_layer_stack_resync() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/World")?;
    let resynced: Rc<RefCell<Vec<sdf::Path>>> = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let resynced = resynced.clone();
        stage.add_sink(usd::ObjectsSink(move |_stage: &Stage, oc: &ObjectsChanged<'_>| {
            resynced.borrow_mut().extend(oc.resynced.iter().cloned());
        }))?
    };
    stage.set_time_codes_per_second(48.0)?;
    assert!(resynced.borrow().contains(&sdf::Path::abs_root()));
    Ok(())
}

/// A sink may author another edit from within `after_commit`: the re-entrant
/// authoring tail takes only a snapshot of the sink list (and the other cells
/// are released before the fire), so it does not panic.
#[test]
fn listener_reentrant_author() -> Result<()> {
    let stage = in_memory_stage()?;
    let done = Rc::new(Cell::new(false));
    let _token = {
        let done = done.clone();
        stage.add_sink(move |stage: &Stage, _change: &CommittedChange<'_>| {
            if !done.replace(true) {
                stage.define_prim("/Nested").unwrap();
            }
        })?
    };
    stage.define_prim("/World")?;
    assert!(stage.prim("/Nested")?.is_valid()?);
    Ok(())
}

/// Each transaction's record reaches every sink before what it changed does,
/// and an edit a sink makes from either callback is heard after both. A
/// transaction that changes nothing composed is heard as a record alone.
#[test]
fn commit_before_objects() -> Result<()> {
    /// Logs each callback under its tag, authoring the prim it names once,
    /// from `after_commit` for `s1` and from `objects_changed` for `s2`.
    struct Log(&'static str, Rc<RefCell<Vec<String>>>, Cell<bool>);
    impl StageSink for Log {
        fn after_commit(&self, stage: &Stage, _: &CommittedChange<'_>) {
            self.1.borrow_mut().push(format!("{} commit", self.0));
            if self.0 == "s1" && !self.2.replace(true) {
                stage.define_prim("/FromCommit").expect("the nested edit");
            }
        }
        fn objects_changed(&self, stage: &Stage, change: &ObjectsChanged<'_>) {
            let paths: Vec<&str> = change.resynced.iter().map(sdf::Path::as_str).collect();
            self.1
                .borrow_mut()
                .push(format!("{} objects {}", self.0, paths.join(",")));
            if self.0 == "s2" && !self.2.replace(true) {
                stage.define_prim("/FromObjects").expect("the nested edit");
            }
        }
    }
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("ref.usda"),
        "#usda 1.0\ndef \"A\" {}\ndef \"Unused\" {}\n",
    )?;
    let stage = open_text(&dir, "#usda 1.0\ndef \"R\" (references = @./ref.usda@</A>) {}\n")?;
    assert!(stage.prim("/R")?.is_valid()?);
    let log = Rc::new(RefCell::new(Vec::new()));
    let _s1 = stage.add_sink(Log("s1", Rc::clone(&log), Cell::new(false)))?;
    let _s2 = stage.add_sink(Log("s2", Rc::clone(&log), Cell::new(false)))?;
    stage.define_prim("/World")?;
    assert_eq!(
        log.take(),
        [
            "s1 commit",
            "s2 commit",
            "s1 objects /World",
            "s2 objects /World",
            "s1 commit",
            "s2 commit",
            "s1 objects /FromCommit",
            "s2 objects /FromCommit",
            "s1 commit",
            "s2 commit",
            "s1 objects /FromObjects",
            "s2 objects /FromObjects",
        ]
    );

    // Nothing on the stage composes `ref.usda`'s `/Unused`.
    let layer = identifier_by_leaf(&stage, "ref.usda");
    stage.edit_layer(&layer, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/Unused/New", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    assert_eq!(log.take(), ["s1 commit", "s2 commit"]);
    Ok(())
}

/// Two sinks, the first authoring once from `after_commit`, see the outer
/// event before the nested one whichever route the nested edit takes: a
/// stage-routed edit reconciles inside the fan-out but is delivered after it,
/// and a direct layer edit is picked up by the quiescence loop.
#[test]
fn two_sink_reentrant_order() -> Result<()> {
    fn record(tag: &'static str, log: &Rc<RefCell<Vec<String>>>, change: &ObjectsChanged<'_>) {
        let prim = change
            .resynced
            .iter()
            .map(|p| p.as_str().to_string())
            .collect::<Vec<_>>()
            .join(",");
        log.borrow_mut().push(format!("{tag}:{prim}"));
    }

    // Stage-routed: the nested `define_prim` is delivered after the fan-out.
    let stage = in_memory_stage()?;
    let log: Rc<RefCell<Vec<String>>> = Rc::new(RefCell::new(Vec::new()));
    let _first = {
        let log = log.clone();
        let done = Cell::new(false);
        stage.add_sink(usd::ObjectsSink(move |stage: &Stage, change: &ObjectsChanged<'_>| {
            record("s1", &log, change);
            if !done.replace(true) {
                stage.define_prim("/Nested").unwrap();
            }
        }))?
    };
    let _second = {
        let log = log.clone();
        stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
            record("s2", &log, change);
        }))?
    };
    stage.define_prim("/World")?;
    assert_eq!(
        log.borrow().clone(),
        vec!["s1:/World", "s2:/World", "s1:/Nested", "s2:/Nested"],
        "a stage-routed re-entrant edit is delivered after the outer fan-out"
    );

    // Direct: the nested edit waits for the quiescence loop.
    let stage = in_memory_stage()?;
    let log: Rc<RefCell<Vec<String>>> = Rc::new(RefCell::new(Vec::new()));
    let _first = {
        let log = log.clone();
        let done = Cell::new(false);
        stage.add_sink(usd::ObjectsSink(move |stage: &Stage, change: &ObjectsChanged<'_>| {
            record("s1", &log, change);
            if !done.replace(true) {
                stage
                    .root_layer()
                    .edit(|e| {
                        sdf::PrimSpec::new(e.data_mut(), "/Nested", sdf::Specifier::Def, "")?;
                        Ok(())
                    })
                    .unwrap();
            }
        }))?
    };
    let _second = {
        let log = log.clone();
        stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
            record("s2", &log, change);
        }))?
    };
    stage.define_prim("/World")?;
    assert_eq!(
        log.borrow().clone(),
        vec!["s1:/World", "s2:/World", "s1:/Nested", "s2:/Nested"],
        "a direct layer edit is picked up by the quiescence loop"
    );
    assert!(stage.prim("/Nested")?.is_valid()?, "the nested edit composed");
    Ok(())
}

/// A layer that joins through the load barrier gets the stage's recorder, so
/// editing it directly invalidates composition: the recorder reaches the load
/// path, not only construction.
#[test]
fn lazy_layer_aggregated() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
def \"A\" (
    payload = @payload.usda@</P>
)
{
}
",
    )?;
    fs::write(
        dir.path().join("payload.usda"),
        "#usda 1.0
def \"P\" {
    custom double v = 1
}
",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;

    // Composing the payload arc is what loads the layer.
    assert_eq!(stage.attribute("/A.v")?.get::<f64>()?, Some(1.0));

    let payload_id = stage
        .layer_identifiers()
        .into_iter()
        .find(|id| FsPath::new(id).ends_with("payload.usda"))
        .expect("the payload layer loaded");
    stage.layer(&payload_id)?.expect("payload layer is live").edit(|e| {
        e.attribute_mut("/P.v")?
            .expect("authored attribute")
            .set_default(vt::Value::Double(7.0))?;
        Ok(())
    })?;
    assert_eq!(
        stage.attribute("/A.v")?.get::<f64>()?,
        Some(7.0),
        "the demand-loaded layer's recorder drove a recompose"
    );
    Ok(())
}

/// A composed query runs while handles to the root, a named and the session
/// layer are held: a handle borrows nothing.
#[test]
fn query_under_layer_handle() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;

    let root = stage.root_layer();
    assert!(
        stage.prim("/A")?.is_valid()?,
        "composed query under a root_layer handle"
    );
    let named = stage.layer(root.identifier())?.expect("layer by identifier");
    assert!(stage.prim("/A")?.is_valid()?, "composed query under a layer handle");
    drop(named);
    drop(root);

    let dir = tempfile::tempdir()?;
    let session = dir.path().join("session.usda");
    fs::write(
        &session,
        "#usda 1.0
",
    )?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
def \"B\" {}
",
    )?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(dir.path().join("root.usda").to_str().unwrap())?;
    let session = stage.session_layer().expect("session layer");
    assert!(
        stage.prim("/B")?.is_valid()?,
        "composed query under a session_layer handle"
    );
    drop(session);
    Ok(())
}

/// An idempotent author records no change, so the sink does not fire.
#[test]
fn empty_edit_no_fire() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    let count = Rc::new(Cell::new(0u32));
    let _token = {
        let count = count.clone();
        stage.add_sink(move |_: &Stage, _: &CommittedChange<'_>| count.set(count.get() + 1))?
    };
    stage.define_prim("/A")?;
    assert_eq!(count.get(), 0);
    Ok(())
}

/// `remove_prim` erases the prim spec, drops it from the parent's children, and
/// resyncs its path; a second removal is a no-op.
#[test]
fn remove_prim_drops_spec() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A/B")?;
    assert!(stage.prim("/A/B")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    assert!(stage.remove_prim("/A/B")?);
    assert!(!stage.prim("/A/B")?.is_valid()?);
    assert!(!child_names(&stage, "/A")?.contains(&"B".to_string()));
    // `/A`'s own composition is untouched by its child's removal, so the notice
    // names the prim that went away rather than the surviving parent.
    assert_eq!(notices.borrow().resynced, paths(&["/A/B"]));
    // Nothing left to remove.
    assert!(!stage.remove_prim("/A/B")?);
    Ok(())
}

/// `remove_property` erases the attribute spec and drops it from the owning
/// prim's properties; a second removal is a no-op.
#[test]
fn remove_property_drops_spec() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    stage.create_attribute("/A.size", "double")?;
    assert!(stage.prim("/A")?.property_names()?.iter().any(|t| t == "size"));

    assert!(stage.remove_property("/A.size")?);
    assert!(!stage.prim("/A")?.property_names()?.iter().any(|t| t == "size"));
    assert!(stage.prim("/A")?.is_valid()?);
    assert!(!stage.remove_property("/A.size")?);
    Ok(())
}

/// Each removal API rejects the wrong path kind rather than crossing into the
/// other: a property path on `remove_prim`, a prim path on `remove_property`.
#[test]
fn remove_rejects_wrong_path_kind() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/A")?;
    stage.create_attribute("/A.size", "double")?;

    assert!(matches!(
        stage.remove_prim("/A.size"),
        Err(StageAuthoringError::Layer(sdf::AuthoringError::InvalidPath { .. }))
    ));
    assert!(matches!(
        stage.remove_property("/A"),
        Err(StageAuthoringError::Layer(sdf::AuthoringError::InvalidPath { .. }))
    ));

    // The rejected calls left both specs intact.
    assert!(stage.prim("/A")?.is_valid()?);
    assert!(stage.prim("/A")?.property_names()?.iter().any(|t| t == "size"));
    Ok(())
}

/// Creating an attribute over a sublayer-defined prim adds inert `over` specs
/// on the way down, which land on the spec tier: a `has_specs` refresh of
/// prims that compose as they did, reported as changed info, as C++
/// `UsdStage` reports a `didChangeSpecs` path. The property spec appearing is
/// a resync of that property, not a value change on it (C++
/// `otherResyncChanges`).
#[test]
fn spec_tier_reports_info() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    subLayers = [@sub.usda@]
)
"#,
    )?;
    fs::write(
        dir.path().join("sub.usda"),
        r#"#usda 1.0
def "A" {
    def "B" {
        custom double x = 1
    }
}
"#,
    )?;

    let stage = Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/A/B.x")?.get::<f64>()?, Some(1.0));

    let (notices, _sink) = capture_notices(&stage);
    stage.create_attribute("/A/B.x", "double")?;
    assert!(stage.prim("/A")?.is_valid()?);

    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/A/B.x"]));
    assert_eq!(notices.changed_info_only, paths(&["/A", "/A/B"]));
    Ok(())
}

/// Authoring through a reference adds an `over` for a prim the reference
/// already composes: an opinion appears at a site the prim's index holds, so
/// the prim is changed info, not a resync (C++ `PcpChanges::DidChangeSpecs`
/// finding the node providing the spec).
#[test]
fn over_through_reference_info() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/Asset/Geo")?;
    stage.define_prim("/World/Inst")?.references().add(sdf::Reference {
        prim_path: sdf::path("/Asset")?,
        ..Default::default()
    })?;
    assert!(stage.prim("/World/Inst/Geo")?.is_valid()?);

    let (notices, _sink) = capture_notices(&stage);
    stage.create_attribute("/World/Inst/Geo.x", "double")?;

    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/World/Inst/Geo.x"]));
    assert_eq!(notices.changed_info_only, paths(&["/World/Inst/Geo"]));
    Ok(())
}

/// A value set on an attribute the edit target holds no spec for is two
/// notices, as C++ `UsdStage::_CreatePropertySpecForEditing` commits the new
/// spec before the value: the attribute resynced, then its value changed.
#[test]
fn set_stamps_then_writes() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/Asset")?;
    stage.create_attribute("/Asset.x", "double")?;
    stage.define_prim("/World")?.references().add(sdf::Reference {
        prim_path: sdf::path("/Asset")?,
        ..Default::default()
    })?;
    let heard = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let heard = heard.clone();
        stage.add_sink(RecordingSink {
            objects: Some(Box::new(move |_stage, change| {
                heard
                    .borrow_mut()
                    .push((change.resynced.to_vec(), change.changed_info_only.to_vec()));
            })),
            ..Default::default()
        })?
    };

    stage.attribute("/World.x")?.set(1.0)?;

    assert_eq!(
        *heard.borrow(),
        [(paths(&["/World.x"]), Vec::new()), (Vec::new(), paths(&["/World.x"]))]
    );
    Ok(())
}

/// The resyncs and changed info of each `after_commit` a sink heard.
type Notified = Rc<RefCell<Vec<(Vec<sdf::Path>, Vec<sdf::Path>)>>>;

/// A stage with `/world.r` targeting `/asset` and `/world.c` connected to
/// `/asset.out`, with a sink recording what each `after_commit` reports and
/// its subscription.
fn listed_properties() -> Result<(Stage, Notified, usd::Subscription)> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/asset")?;
    stage.create_attribute("/asset.out", "float")?;
    stage.define_prim("/world")?;
    stage.create_relationship("/world.r")?.set_targets(["/asset"])?;
    stage
        .create_attribute("/world.c", "float")?
        .set_connections(["/asset.out"])?;
    let heard = Rc::new(RefCell::new(Vec::new()));
    let recorder = heard.clone();
    let sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            recorder
                .borrow_mut()
                .push((change.resynced.to_vec(), change.changed_info_only.to_vec()));
        })),
        ..Default::default()
    })?;
    Ok((stage, heard, sink))
}

/// Setting a relationship's targets, or an attribute's connections, to the
/// list it holds sends one info-only notice for the property, as C++
/// `SetTargets` and `SetConnections` clear the list before writing it. It
/// records no undo step, and a replay of what it records sends a mirror the
/// same notices and leaves its lists as they are.
#[test]
fn same_list_notified() -> Result<()> {
    let (stage, heard, _sink) = listed_properties()?;
    let replay = usd::ReplayStage::from(stage.clone());
    let undo = usd::UndoStage::from(stage.clone());

    stage.relationship("/world.r")?.set_targets(["/asset"])?;
    stage.attribute("/world.c")?.set_connections(["/asset.out"])?;
    stage.relationship_builder("/world.r").set_targets(["/asset"]).build()?;

    let rows = [
        (Vec::new(), paths(&["/world.r"])),
        (Vec::new(), paths(&["/world.c"])),
        (Vec::new(), paths(&["/world.r"])),
    ];
    assert_eq!(*heard.borrow(), rows);
    assert_eq!(stage.relationship("/world.r")?.targets()?, paths(&["/asset"]));
    assert_eq!(stage.attribute("/world.c")?.connections()?, paths(&["/asset.out"]));
    assert_eq!(undo.undo_depth(), 0);

    let diffs = replay.diff();
    assert_eq!(diffs.len(), 3);
    for exact in [true, false] {
        let (mirror, mirror_heard, _mirror_sink) = listed_properties()?;
        mirror_heard.borrow_mut().clear();
        let root = mirror.root_layer().identifier().to_string();
        let mode = match exact {
            true => usd::ApplyMode::ExactLayer(&root),
            false => usd::ApplyMode::CurrentEditTarget,
        };
        for diff in &diffs {
            mirror.apply_diff(diff, mode)?;
        }
        assert_eq!(*mirror_heard.borrow(), rows, "exact: {exact}");
        assert_eq!(mirror.relationship("/world.r")?.targets()?, paths(&["/asset"]));
        assert_eq!(mirror.attribute("/world.c")?.connections()?, paths(&["/asset.out"]));
    }
    Ok(())
}

/// An explicit empty target list set again sends nothing: neither write
/// changes it.
#[test]
fn same_empty_list_quiet() -> Result<()> {
    let (stage, heard, _sink) = listed_properties()?;
    stage.relationship("/world.r")?.set_targets(Vec::<sdf::Path>::new())?;
    heard.borrow_mut().clear();
    stage.relationship("/world.r")?.set_targets(Vec::<sdf::Path>::new())?;
    stage.relationship("/world.r")?.block_targets()?;
    assert!(heard.borrow().is_empty());
    Ok(())
}

/// A target list with a path it refuses leaves the list as it was and
/// sends nothing.
#[test]
fn refused_list_kept() -> Result<()> {
    let (stage, heard, _sink) = listed_properties()?;
    assert!(stage.relationship("/world.r")?.set_targets(["/asset", ""]).is_err());
    assert!(stage.attribute("/world.c")?.set_connections([""]).is_err());
    assert_eq!(stage.relationship("/world.r")?.targets()?, paths(&["/asset"]));
    assert_eq!(stage.attribute("/world.c")?.connections()?, paths(&["/asset.out"]));
    assert!(heard.borrow().is_empty());
    Ok(())
}

/// A root-layer edit that sets `timeCodesPerSecond` from 24 to 48 and back
/// reports the pseudo-root as changed info and resyncs nothing, as C++ finds
/// the stack's rate unchanged.
#[test]
fn restored_rate_info_only() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    timeCodesPerSecond = 24\n)\ndef \"World\"\n{\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/World")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    let layer = stage.root_layer().identifier().to_string();
    let rate = sdf::FieldKey::TimeCodesPerSecond.as_str();
    stage.edit_layer(&layer, |edit| {
        let data = edit.data_mut();
        data.set_field(&sdf::Path::abs_root(), rate, vt::Value::Double(48.0));
        data.set_field(&sdf::Path::abs_root(), rate, vt::Value::Double(24.0));
        Ok(())
    })?;
    let notices = notices.borrow();
    assert!(notices.resynced.is_empty(), "{:?}", notices.resynced);
    assert_eq!(notices.changed_info_only, paths(&["/"]));
    Ok(())
}

/// A root-layer edit that changes `framesPerSecond` and puts it back, on a
/// layer that authors no `timeCodesPerSecond`, names both fields at `/`, as
/// C++ reports the rate that falls back on it.
#[test]
fn restored_fps_names_rate() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    framesPerSecond = 24\n)\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let fields = Rc::new(RefCell::new(Vec::new()));
    let recorder = fields.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            let root = sdf::Path::abs_root();
            let mut names: Vec<String> = change.changed_fields(&root).map(|f| f.to_string()).collect();
            names.sort();
            recorder.borrow_mut().push((change.resynced.to_vec(), names));
        })),
        ..Default::default()
    })?;
    let layer = stage.root_layer().identifier().to_string();
    let fps = sdf::FieldKey::FramesPerSecond.as_str();
    stage.edit_layer(&layer, |edit| {
        let data = edit.data_mut();
        data.set_field(&sdf::Path::abs_root(), fps, vt::Value::Double(48.0));
        data.set_field(&sdf::Path::abs_root(), fps, vt::Value::Double(24.0));
        Ok(())
    })?;
    assert_eq!(
        *fields.borrow(),
        [(
            Vec::new(),
            vec!["framesPerSecond".to_owned(), "timeCodesPerSecond".to_owned()]
        )]
    );
    Ok(())
}

/// A root-layer edit that authors `layerRelocates` and clears it again
/// reports the pseudo-root as changed info and resyncs nothing, as C++ finds
/// the relocations unchanged.
#[test]
fn restored_relocates_info_only() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/A")?;
    let (notices, _sink) = capture_notices(&stage);
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        edit.set_relocates(vec![(sdf::path("/A")?, sdf::path("/B")?)])?;
        edit.clear_relocates()
    })?;
    let notices = notices.borrow();
    assert!(notices.resynced.is_empty(), "{:?}", notices.resynced);
    assert_eq!(notices.changed_info_only, paths(&["/"]));
    Ok(())
}

/// Expression variables set and cleared in one edit leave a sublayer that
/// failed to load unloaded, though its file now exists, as C++ composes the
/// stack's variables unchanged.
#[test]
fn restored_vars_skip_retry() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@./late.usda@]\n)\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    fs::write(dir.path().join("late.usda"), "#usda 1.0\ndef \"Late\"\n{\n}\n")?;
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        edit.set_expression_variables(HashMap::from([("X".to_owned(), vt::Value::String("x".into()))]))?;
        edit.clear_expression_variables()
    })?;
    assert!(!stage.prim("/Late")?.is_valid()?);
    Ok(())
}

/// A variant set added and removed in one edit resyncs its owner, which
/// names `variantSetChildren` among its changed fields (C++
/// `DidChangePrimVariantSets`), and `variantChildren` for the set that
/// came and went.
#[test]
fn restored_variant_set_resyncs() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/P")?;
    assert!(stage.prim("/P")?.is_valid()?);
    let heard = Rc::new(RefCell::new(Vec::new()));
    let recorder = heard.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            let p = sdf::Path::new("/P").expect("path");
            let fields: Vec<String> = change.changed_fields(&p).map(|f| f.to_string()).collect();
            recorder.borrow_mut().push((change.resynced.to_vec(), fields));
        })),
        ..Default::default()
    })?;
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        edit.prim_mut("/P")?.expect("/P").add_variant_set("v")?;
        let data = edit.data_mut();
        data.erase_spec(&sdf::path("/P{v=}")?);
        data.erase_field(&sdf::path("/P")?, sdf::ChildrenKey::VariantSetChildren.as_str());
        Ok(())
    })?;
    assert_eq!(
        *heard.borrow(),
        [(
            paths(&["/P"]),
            vec!["variantChildren".to_owned(), "variantSetChildren".to_owned()]
        )]
    );
    Ok(())
}

/// A prim's first variant set resyncs it, and a set appended beside one it
/// holds does not, as C++ reports only the write that creates the
/// `variantSetChildren` list.
#[test]
fn variant_set_append() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/A")?;
    stage.define_prim("/N")?;
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        edit.prim_mut("/A")?.expect("/A").add_variant("v", "x")?;
        Ok(())
    })?;
    assert!(stage.prim("/N")?.is_valid()?);
    let heard = Rc::new(RefCell::new(Vec::new()));
    let recorder = heard.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            recorder
                .borrow_mut()
                .push((change.resynced.to_vec(), change.changed_info_only.to_vec()));
        })),
        ..Default::default()
    })?;
    // The documentation written beside the append is reported as info, so
    // the edit is heard whatever the append reports.
    stage.edit_layer(&layer, |edit| {
        let mut prim = edit.prim_mut("/A")?.expect("/A");
        prim.add_variant("w", "a")?;
        prim.set("documentation", "doc");
        Ok(())
    })?;
    let appended = heard.take();
    assert!(!appended.is_empty(), "the edit is heard");
    assert!(appended.iter().all(|(resynced, _)| resynced.is_empty()), "{appended:?}");
    let a = sdf::path("/A")?;
    assert!(appended.iter().any(|(_, info)| info.contains(&a)), "{appended:?}");
    stage.edit_layer(&layer, |edit| {
        edit.prim_mut("/N")?.expect("/N").add_variant("w", "a")?;
        Ok(())
    })?;
    assert_eq!(
        heard.borrow().last().map(|(resynced, _)| resynced),
        Some(&paths(&["/N"]))
    );
    Ok(())
}

/// Renaming `/B` to `/B2` among `/A`, `/B` and `/C` resyncs the two names
/// alone, as C++ does: the renamed child keeps its place without the parent
/// reporting its children reordered.
#[test]
fn rename_resyncs_names() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    for path in ["/A", "/B", "/C"] {
        stage.define_prim(path)?;
    }
    assert!(stage.prim("/B")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/B", "/B2")?;
    editor.apply()?;
    let mut resynced = notices.borrow().resynced.clone();
    resynced.sort();
    assert_eq!(resynced, paths(&["/B", "/B2"]));
    Ok(())
}

/// A variant set added to a prim and kept resyncs the prim (C++
/// `DidChangePrimVariantSets`), though its new, empty spec reports nothing.
#[test]
fn variant_set_added_resyncs() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/P")?;
    assert!(stage.prim("/P")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        edit.prim_mut("/P")?.expect("/P").add_variant_set("v")?;
        Ok(())
    })?;
    assert_eq!(notices.borrow().resynced, paths(&["/P"]));
    Ok(())
}

/// A property whose documentation an edit sets, or sets and clears, before
/// removing it names the field among its changed fields, and one removed and
/// created again names each field the new spec authors, as C++ reports each
/// write. A write of the value the field held names nothing.
#[test]
fn removed_property_history() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/P")?;
    stage.create_attribute("/P.x", "double")?.set(1.0)?;
    stage.create_attribute("/P.y", "double")?.set(1.0)?;
    stage.create_attribute("/P.z", "double")?;
    stage.create_attribute("/P.w", "double")?;
    let layer = stage.root_layer().identifier().to_string();
    let doc = sdf::FieldKey::Documentation.as_str();
    stage.edit_layer(&layer, |edit| {
        let w = sdf::path("/P.w")?;
        edit.data_mut().set_field(&w, doc, vt::Value::String("kept".into()));
        Ok(())
    })?;
    let fields = Rc::new(RefCell::new(Vec::new()));
    let recorder = fields.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            let named = |path: &str| {
                let path = sdf::Path::new(path).expect("path");
                let mut names: Vec<String> = change.changed_fields(&path).map(|f| f.to_string()).collect();
                names.sort();
                names
            };
            recorder
                .borrow_mut()
                .push([named("/P.x"), named("/P.y"), named("/P.z"), named("/P.w")]);
        })),
        ..Default::default()
    })?;
    stage.edit_layer(&layer, |edit| {
        let z = sdf::path("/P.z")?;
        edit.data_mut().set_field(&z, doc, vt::Value::String("draft".into()));
        edit.remove_spec(&z)?;
        let w = sdf::path("/P.w")?;
        edit.data_mut().set_field(&w, doc, vt::Value::String("kept".into()));
        edit.remove_spec(&w)?;
        let x = sdf::path("/P.x")?;
        edit.data_mut().set_field(&x, doc, vt::Value::String("draft".into()));
        edit.data_mut().erase_field(&x, doc);
        edit.remove_spec(&x)?;
        let y = sdf::path("/P.y")?;
        edit.remove_spec(&y)?;
        sdf::AttributeSpec::new(edit.data_mut(), "/P.y", "double", sdf::Variability::Varying, false)?;
        edit.data_mut()
            .set_field(&y, sdf::FieldKey::Default.as_str(), vt::Value::Double(1.0));
        Ok(())
    })?;
    let fields = fields.borrow();
    let [[x, y, z, w]] = fields.as_slice() else {
        panic!("one notice: {fields:?}");
    };
    assert!(x.iter().any(|field| field == doc), "{x:?}");
    for field in ["default", "typeName"] {
        assert!(y.iter().any(|named| named == field), "{field} in {y:?}");
    }
    assert!(z.iter().any(|field| field == doc), "{z:?}");
    assert!(!w.iter().any(|field| field == doc), "{w:?}");
    Ok(())
}

/// A root-layer edit that adds an empty sublayer and removes it again,
/// after another sublayer that failed to load was repaired, leaves the
/// repaired layer unloaded and reports `/` as changed info, as C++ finds the
/// empty layer has no effect on composed results.
#[test]
fn restored_sublayers_info_only() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\n(\n    subLayers = [@./late.usda@]\n)\n")?;
    fs::write(dir.path().join("empty.usda"), "#usda 1.0\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    fs::write(dir.path().join("late.usda"), "#usda 1.0\ndef \"Late\"\n{\n}\n")?;
    let (notices, _sink) = capture_notices(&stage);
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        edit.pseudo_root_mut()?.set_sublayers(["./late.usda", "./empty.usda"]);
        edit.pseudo_root_mut()?.set_sublayers(["./late.usda"]);
        Ok(())
    })?;
    assert!(!stage.prim("/Late")?.is_valid()?);
    {
        let notices = notices.borrow();
        assert!(notices.resynced.is_empty(), "{:?}", notices.resynced);
        assert_eq!(notices.changed_info_only, paths(&["/"]));
    }

    // Inserted and removed, which resizes the offsets list and puts it back.
    let fields = Rc::new(RefCell::new(Vec::new()));
    let recorder = fields.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            let mut names: Vec<String> = change
                .changed_fields(&sdf::Path::abs_root())
                .map(|f| f.to_string())
                .collect();
            names.sort();
            recorder.borrow_mut().push((change.resynced.to_vec(), names));
        })),
        ..Default::default()
    })?;
    stage.edit_layer(&layer, |edit| {
        let mut root = edit.pseudo_root_mut()?;
        root.insert_sublayer(1, "./empty.usda", sdf::LayerOffset::IDENTITY);
        root.remove_sublayer("./empty.usda");
        Ok(())
    })?;
    assert!(!stage.prim("/Late")?.is_valid()?);
    assert_eq!(
        *fields.borrow(),
        [(Vec::new(), vec!["subLayerOffsets".to_owned(), "subLayers".to_owned()])]
    );
    Ok(())
}

/// A sublayer inserted into a root layer with none and removed in the same
/// edit leaves `subLayers` unauthored and `subLayerOffsets` an empty list,
/// and reports `/` as changed info, as C++ does.
#[test]
fn first_sublayer_round_trip() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"World\"\n{\n}\n")?;
    fs::write(dir.path().join("empty.usda"), "#usda 1.0\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    assert!(stage.prim("/World")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);
    let layer = stage.root_layer().identifier().to_string();
    stage.edit_layer(&layer, |edit| {
        let mut root = edit.pseudo_root_mut()?;
        root.insert_sublayer(0, "./empty.usda", sdf::LayerOffset::IDENTITY);
        root.remove_sublayer("./empty.usda");
        Ok(())
    })?;
    {
        let notices = notices.borrow();
        assert!(notices.resynced.is_empty(), "{:?}", notices.resynced);
        assert_eq!(notices.changed_info_only, paths(&["/"]));
    }
    let guard = stage.root_layer().borrow();
    let abs_root = sdf::Path::abs_root();
    assert!(!guard.data().has_field(&abs_root, sdf::FieldKey::SubLayers.as_str()));
    let offsets = guard
        .data()
        .try_field(&abs_root, sdf::FieldKey::SubLayerOffsets.as_str())?
        .map(|value| value.into_owned());
    assert_eq!(offsets, Some(vt::Value::LayerOffsetVec(Vec::new())));
    Ok(())
}

/// A prim created with documentation that the same edit clears names the
/// field among its changed fields, as C++ reports each write.
#[test]
fn created_restored_named() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    let fields = Rc::new(RefCell::new(Vec::new()));
    let recorder = fields.clone();
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |_stage, change| {
            let p = sdf::Path::new("/P").expect("path");
            recorder
                .borrow_mut()
                .extend(change.changed_fields(&p).map(|f| f.to_string()));
        })),
        ..Default::default()
    })?;
    let layer = stage.root_layer().identifier().to_string();
    let doc = sdf::FieldKey::Documentation.as_str();
    stage.edit_layer(&layer, |edit| {
        sdf::PrimSpec::new(edit.data_mut(), "/P", sdf::Specifier::Def, "")?;
        let p = sdf::path("/P")?;
        edit.data_mut().set_field(&p, doc, vt::Value::String("draft".into()));
        edit.data_mut().erase_field(&p, doc);
        Ok(())
    })?;
    assert!(
        fields.borrow().iter().any(|field| field == doc),
        "{:?}",
        fields.borrow()
    );
    Ok(())
}

/// An edit that changes a prim's documentation and puts it back sends one
/// info-only notice for the prim and leaves the layer dirty, as C++
/// `SdfChangeList` records the change; a write of the value the field holds
/// sends nothing and leaves the layer clean.
#[test]
fn restored_field_notified() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"World\" (\n    doc = \"kept\"\n)\n{\n}\n")?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let layer = stage.root_layer().identifier().to_string();
    let heard = Rc::new(RefCell::new(Vec::new()));
    let _token = {
        let heard = heard.clone();
        stage.add_sink(RecordingSink {
            objects: Some(Box::new(move |_stage, change| {
                heard
                    .borrow_mut()
                    .push((change.resynced.to_vec(), change.changed_info_only.to_vec()));
            })),
            ..Default::default()
        })?
    };
    let world = sdf::path("/World")?;
    let doc = sdf::FieldKey::Documentation.as_str();
    let write = |values: &[Option<&str>]| {
        stage.edit_layer(&layer, |edit| {
            for value in values {
                match value {
                    Some(text) => edit
                        .data_mut()
                        .set_field(&world, doc, vt::Value::String(text.to_string())),
                    None => edit.data_mut().erase_field(&world, doc),
                }
            }
            Ok(())
        })
    };

    write(&[Some("kept")])?;
    assert!(heard.borrow().is_empty());
    assert!(!stage.root_layer().is_dirty()?);

    write(&[None, Some("kept")])?;
    assert_eq!(*heard.borrow(), [(Vec::new(), paths(&["/World"]))]);
    assert!(stage.root_layer().is_dirty()?);
    Ok(())
}

/// An inert `over` beneath the source of instanced content is changed info
/// for the prototype prim it reaches, not a resync of it: the prototype's own
/// index refreshes in place (C++ `PcpChanges::DidChangeSpecs`).
#[test]
fn over_under_instance_info() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        "#usda 1.0\ndef \"Asset\"\n{\n    def \"Geo\" {}\n}\n",
    )?;
    let session = dir.path().join("session.usda");
    fs::write(&session, "#usda 1.0\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@asset.usda@]\n)\ndef \"World\"\n{\n    def \"I0\" (\n        instanceable = true\n        references = </Asset>\n    ) {}\n    def \"I1\" (\n        instanceable = true\n        references = </Asset>\n    ) {}\n}\n",
    )?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    let prototype = stage.prim("/World/I0")?.prototype()?.expect("an instance");
    assert!(stage.prim(&prototype.append_child("Geo")?)?.is_valid()?);
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    stage.set_edit_target(EditTarget::for_layer(session_id))?;
    let (notices, _sink) = capture_notices(&stage);
    stage.create_attribute("/Asset/Geo.x", sdf::ValueTypeName::DOUBLE)?;
    let geo = prototype.append_child("Geo")?;
    let resynced = notices.borrow().resynced.clone();
    assert!(!resynced.contains(&geo), "{resynced:?}");
    let info = notices.borrow().changed_info_only.clone();
    assert!(info.contains(&geo), "{info:?}");
    assert_eq!(stage.prim("/World/I0")?.prototype()?, Some(prototype));
    Ok(())
}

/// A first property override on one instance, which adds an inert `over` at
/// the instance, leaves its key and its prototype alone: the notice names the
/// property, and neither the other instances nor the prototype (C++
/// `PcpChanges::DidChangeSpecs` retires only a key the spec moved).
#[test]
fn instance_override_keeps_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let session = dir.path().join("session.usda");
    fs::write(&session, "#usda 1.0\n")?;
    let root = dir.path().join("root.usda");
    let mut text = String::from("#usda 1.0\ndef \"Asset\"\n{\n    double size = 1\n    def \"Geo\" {}\n}\n");
    for i in 0..4 {
        text.push_str(&format!(
            "def \"I{i}\" (\n    instanceable = true\n    references = </Asset>\n) {{}}\n"
        ));
    }
    fs::write(&root, text)?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    let prototype = stage.prim("/I0")?.prototype()?.expect("an instance");
    for i in 1..4 {
        assert_eq!(stage.prim(format!("/I{i}"))?.prototype()?.as_ref(), Some(&prototype));
    }
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    stage.set_edit_target(EditTarget::for_layer(session_id))?;
    let (notices, _sink) = capture_notices(&stage);
    stage.attribute("/I0.size")?.set(2.0)?;
    assert_eq!(notices.borrow().resynced, paths(&["/I0.size"]));
    assert_eq!(stage.prim("/I0")?.prototype()?, Some(prototype));
    Ok(())
}

/// A sink that makes an ancestor an instance as the spec appears turns the
/// value write into an edit of an instance proxy, which is refused: the
/// write checks the stage again as it stands.
#[test]
fn set_rechecks_proxy() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/Lib/A")?;
    stage.create_attribute("/Lib/A.x", sdf::ValueTypeName::DOUBLE)?;
    stage.define_prim("/World")?.references().add(sdf::Reference {
        prim_path: sdf::path("/Lib")?,
        ..Default::default()
    })?;
    let once = Rc::new(Cell::new(false));
    let fired = once.clone();
    let _sink = stage.add_sink(RecordingSink {
        after: Some(Box::new(move |stage: &Stage, _: &CommittedChange<'_>| {
            if !fired.replace(true) {
                let world = stage.prim("/World").expect("a prim path");
                world.set_instanceable(true).expect("the stage is free");
            }
        })),
        ..Default::default()
    })?;
    let written = stage.attribute("/World/A.x")?.set(1.0);
    assert!(once.get(), "the sink ran");
    assert!(written.is_err(), "{written:?}");
    Ok(())
}

/// A sink that retargets the stage when the spec appears does not move the
/// value: both of an attribute write's transactions author on the target as
/// the write began.
#[test]
fn set_keeps_its_target() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let session = dir.path().join("session.usda");
    fs::write(
        &session,
        "#usda 1.0
",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
def \"World\" {}
",
    )?;
    let stage = Stage::builder()
        .session_layer(session.to_str().unwrap())
        .open(root.to_str().unwrap())?;
    let root_id = stage.root_layer().identifier().to_string();
    let session_id = stage.session_layer().expect("session layer").identifier().to_string();
    // The attribute is declared on the session layer, so a write on the
    // root layer stamps a spec there first.
    stage.set_edit_target(EditTarget::for_layer(session_id.clone()))?;
    stage.create_attribute("/World.x", sdf::ValueTypeName::DOUBLE)?;
    stage.set_edit_target(EditTarget::for_layer(root_id))?;
    let retargeted = Rc::new(Cell::new(false));
    let once = retargeted.clone();
    let _sink = stage.add_sink(RecordingSink {
        after: Some(Box::new(move |stage: &Stage, _: &CommittedChange<'_>| {
            if !once.replace(true) {
                stage
                    .set_edit_target(EditTarget::for_layer(session_id.clone()))
                    .expect("the session layer is on the stage");
            }
        })),
        ..Default::default()
    })?;
    stage.attribute("/World.x")?.set(1.0)?;
    assert!(retargeted.get(), "the sink retargeted the stage");
    let x = sdf::path("/World.x")?;
    let root_layer = stage.root_layer();
    assert!(root_layer.try_borrow()?.data().has_field(&x, "default"));
    let session_layer = stage.session_layer().expect("session layer");
    assert!(!session_layer.try_borrow()?.data().has_field(&x, "default"));
    Ok(())
}

/// A property of an instance itself is the instance's own, and a notice
/// names it as it is (C++ `UsdStage::_IsObjectDescendantOfInstance`): a
/// property the instances' source gains is named on each instance. A prim
/// beneath an instance the prototype was not composed from is no
/// prototype's (C++ `GetPrimsInPrototypesUsingPrimIndexPath`).
#[test]
fn instance_paths_named() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/Asset/Geo")?;
    for instance in ["/World/I0", "/World/I1"] {
        let prim = stage.define_prim(instance)?;
        prim.references().add(sdf::Reference {
            prim_path: sdf::path("/Asset")?,
            ..Default::default()
        })?;
        prim.set_instanceable(true)?;
    }
    let prototype = stage.prim("/World/I0")?.prototype()?.expect("an instance");
    let (notices, _sink) = capture_notices(&stage);
    stage.create_attribute("/Asset.size", sdf::ValueTypeName::DOUBLE)?;
    let resynced = notices.borrow().resynced.clone();
    for instance in ["/World/I0.size", "/World/I1.size"] {
        assert!(resynced.contains(&sdf::path(instance)?), "{resynced:?}");
    }

    notices.borrow_mut().resynced.clear();
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/World/I1/Local", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    stage.flush()?;
    let local = prototype.append_child("Local")?;
    let resynced = notices.borrow().resynced.clone();
    assert!(!resynced.contains(&local), "{resynced:?}");
    Ok(())
}

/// A prim defined under a prototype's source leaves the prototype and its
/// instances standing: the new child resyncs in the prototype's namespace,
/// and a path beneath an instance is named there too (C++ `UsdStage`
/// remapping its changes to prototypes).
#[test]
fn prototype_source_child() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/Asset/Geo")?;
    for instance in ["/World/I0", "/World/I1"] {
        let prim = stage.define_prim(instance)?;
        prim.references().add(sdf::Reference {
            prim_path: sdf::path("/Asset")?,
            ..Default::default()
        })?;
        prim.set_instanceable(true)?;
    }
    let prototype = stage.prim("/World/I0")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/World/I1")?.prototype()?.as_ref(), Some(&prototype));

    let (notices, _sink) = capture_notices(&stage);
    stage.define_prim("/Asset/Extra")?;

    let extra = prototype.append_child("Extra")?;
    assert_eq!(
        notices.borrow().resynced,
        vec![sdf::path("/Asset/Extra")?, extra.clone()]
    );
    assert_eq!(stage.prim("/World/I0")?.prototype()?.as_ref(), Some(&prototype));
    assert!(stage.prim(&extra)?.is_valid()?);
    assert!(stage.prim("/World/I1/Extra")?.is_valid()?);
    Ok(())
}

/// An `over` whose prim nothing composed before is a resync of that prim: it
/// appeared, though the authoring query left an empty index cached for it.
#[test]
fn over_new_prim_resyncs() -> Result<()> {
    let stage = Stage::builder().in_memory("anon.usda")?;
    stage.define_prim("/World")?;
    assert!(stage.prim("/World")?.is_valid()?);

    let (notices, _sink) = capture_notices(&stage);
    stage.override_prim("/World/New")?;

    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/World/New"]));
    assert!(notices.changed_info_only.is_empty());
    Ok(())
}

/// Diagnostics from different owners fold into one list in precedence order:
/// the graph's first, since it regenerates them on every rebuild, then the
/// cache's. Each reads once, and a distinct diagnostic keeps its place behind
/// the one it followed.
///
/// The two halves have separate lifetimes — the graph replaces its buckets per
/// rebuild, the cache drops per-prim entries with their indices — so the order
/// is a property of the aggregation, not of when each was discovered.
#[test]
fn diagnostics_owner_order() -> Result<()> {
    let dir = tempfile::tempdir()?;
    // A sublayer cycle (graph) and a reference to a missing layer (per-prim
    // build), so both owners contribute.
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0
(
    subLayers = [@loop.usda@]
)

def \"P\" (
    references = @missing.usda@
)
{
}
",
    )?;
    fs::write(
        dir.path().join("loop.usda"),
        "#usda 1.0
(
    subLayers = [@root.usda@]
)
",
    )?;
    let stage = Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    // Compose the prim so its build diagnostic is discovered.
    let _ = stage.prim("/P")?.is_valid()?;

    let held = stage.composition_errors();
    let cycle = held
        .iter()
        .position(|e| matches!(e, pcp::CompositionDiagnostic::SublayerCycle { .. }))
        .expect("the sublayer cycle is reported");
    let unresolved = held
        .iter()
        .position(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedLayer { .. }))
        .expect("the missing reference target is reported");
    assert!(
        cycle < unresolved,
        "the graph's diagnostics precede the cache's, got {held:?}"
    );

    let cycles = held
        .iter()
        .filter(|e| matches!(e, pcp::CompositionDiagnostic::SublayerCycle { .. }))
        .count();
    let unresolved_count = held
        .iter()
        .filter(|e| matches!(e, pcp::CompositionDiagnostic::UnresolvedLayer { .. }))
        .count();
    assert_eq!((cycles, unresolved_count), (1, 1), "each reads once, got {held:?}");
    Ok(())
}

/// A text layer may list its samples in any order and repeat a time; the
/// reader sorts them and keeps the last value of a repeated time, so reads
/// and writes see the ordered map they rely on.
#[test]
fn unsorted_samples_normalized() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" {\n    double x.timeSamples = { 10: 1.0, 0: 2.0, 10: 5.0 }\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let attr = stage.attribute("/A.x")?;
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(0.0))?, Some(2.0));
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(5.0))?, Some(3.5));

    attr.set_at(3.0_f64, usd::TimeCode::new(10.0))?;
    assert_eq!(attr.num_time_samples()?, 2, "the write replaces the sample at its time");
    assert_eq!(attr.get_at::<f64>(usd::TimeCode::new(10.0))?, Some(3.0));
    Ok(())
}

/// Authoring through an instance proxy or into a prototype composes nowhere
/// it can be seen, so the prim-handle and define seams refuse it (C++
/// `_ValidateEditPrim`); the instance itself and the source stay editable,
/// removal strips a stale opinion wherever it sits, and a target that maps the
/// prim elsewhere is trusted.
#[test]
fn instancing_edits_refused() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Source\"\n{\n    def \"Child\" {}\n}\ndef \"Inst\" (\n    instanceable = true\n    references = </Source>\n) {\n    def \"Stale\" {}\n}\n",
    )?;
    let stage = Stage::open(root.to_str().unwrap())?;
    let proxy = stage.prim("/Inst/Child")?;
    assert!(proxy.is_instance_proxy()?);
    assert!(matches!(
        proxy.apply_api("SomeAPI"),
        Err(StageAuthoringError::InstanceProxyEdit { .. })
    ));
    assert!(matches!(
        proxy.set_kind("component"),
        Err(StageAuthoringError::InstanceProxyEdit { .. })
    ));
    assert!(matches!(
        stage.define_prim("/Inst/Child/New"),
        Err(StageAuthoringError::InstanceProxyEdit { .. })
    ));
    // Beneath an instance is refused on the path alone, where no prim composes.
    assert!(matches!(
        stage.define_prim("/Inst/Missing/New"),
        Err(StageAuthoringError::InstanceProxyEdit { .. })
    ));
    let prototype = proxy
        .prim_in_prototype()?
        .expect("the proxy stands in for a prototype prim");
    // A define with nothing to write, the prim being defined already, is
    // refused all the same.
    assert!(matches!(
        stage.define_prim("/Inst/Child"),
        Err(StageAuthoringError::InstanceProxyEdit { .. })
    ));
    assert!(matches!(
        stage.define_prim(prototype.path().clone()),
        Err(StageAuthoringError::PrototypeEdit { .. })
    ));
    assert!(matches!(
        prototype.apply_api("SomeAPI"),
        Err(StageAuthoringError::PrototypeEdit { .. })
    ));
    // The prototype namespace is refused on its spelling alone.
    assert!(matches!(
        stage.define_prim("/__Prototype_7/Stray"),
        Err(StageAuthoringError::PrototypeEdit { .. })
    ));

    stage.prim("/Inst")?.set_kind("component")?;
    stage.prim("/Source/Child")?.apply_api("SomeAPI")?;
    assert!(stage.remove_prim("/Inst/Stale")?, "the stale local spec is removable");
    let layer = stage.root_layer();
    assert!(
        layer.prim("/Inst/Child")?.is_none() && layer.prim("/Inst/Stale")?.is_none(),
        "nothing was authored under the instance"
    );

    // A target that maps the prim elsewhere — here onto the reference's
    // source — authors the site it names.
    stage.set_edit_target(
        stage
            .prim("/Inst")?
            .edit_target_for_arc(usd::EditTargetArc::Reference)?,
    )?;
    proxy.set_kind("component")?;
    let kind = stage
        .root_layer()
        .prim("/Source/Child")?
        .expect("the source prim")
        .kind()?;
    assert_eq!(kind.as_deref(), Some("component"));
    Ok(())
}

/// Saving a layer rebinds it to the file it wrote without an edit: no stage
/// or layer sink fires, and the composed values and status are as before.
#[test]
fn save_quiet() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = quiet_save_root(dir.path())?;
    quiet_save(Stage::open(&root)?, &root)
}

/// The same through a resolver that maps files: the save moves the layer
/// from its view of the old file to a mapping of the one it wrote.
#[cfg(feature = "mmap")]
#[test]
// The mapping opt-in is `unsafe` by contract, and this test, the only writer
// of its directory, can make the promise.
#[allow(unsafe_code)]
fn save_quiet_mapped() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = quiet_save_root(dir.path())?;
    // SAFETY: only the save under test writes the files in this directory,
    // and a save never writes into a file it holds a view of.
    let resolver = unsafe { ar::DefaultResolver::new().map_files() };
    quiet_save(Stage::builder().resolver(resolver).open(&root)?, &root)
}

/// Writes the crate root layer the quiet-save tests open, returning its path.
fn quiet_save_root(dir: &FsPath) -> Result<String> {
    let root = dir.join("scene.usdc");
    sdf::Layer::from_bytes(
        "scene",
        b"#usda 1.0\ndef \"World\"\n{\n    float[] sizes = [1, 2, 3]\n}\n".as_slice(),
    )?
    .export(root.to_string_lossy())?;
    Ok(root.to_str().expect("utf-8 temp path").to_owned())
}

/// Authors an attribute on `stage`, saves its root layer, and checks that no
/// sink fired and nothing composed changed.
fn quiet_save(stage: Stage, root: &str) -> Result<()> {
    stage.edit(|edit| edit.attribute_builder("/World.answer", "int").set(42).build())?;
    let sizes = stage.attribute("/World.sizes")?.get::<Vec<f32>>()?;
    let answer = stage.attribute("/World.answer")?.get::<i32>()?;
    let status = stage.prim_status("/World")?;

    let stage_fired = Rc::new(Cell::new(0));
    let _sink = stage.add_sink(RecordingSink {
        after: Some(Box::new({
            let fired = stage_fired.clone();
            move |_, _| fired.set(fired.get() + 1)
        })),
        ..Default::default()
    })?;
    let layer_fired = Rc::new(Cell::new(0));
    {
        let layer = stage.root_layer();
        let fired = layer_fired.clone();
        layer.add_sink(move |_: &str, _: &sdf::ChangeList| fired.set(fired.get() + 1))?;
        layer.save()?;
    }

    assert_eq!(stage_fired.get(), 0, "a save is not a stage change");
    assert_eq!(layer_fired.get(), 0, "a save is not a layer change");
    assert_eq!(stage.attribute("/World.sizes")?.get::<Vec<f32>>()?, sizes);
    assert_eq!(stage.attribute("/World.answer")?.get::<i32>()?, answer);
    assert_eq!(stage.prim_status("/World")?, status);
    let reopened = Stage::open(root)?;
    assert_eq!(reopened.attribute("/World.answer")?.get::<i32>()?, Some(42));
    assert_eq!(reopened.attribute("/World.sizes")?.get::<Vec<f32>>()?, sizes);
    Ok(())
}

/// A reference to a file that is not there is reported unresolved and its
/// prim composes without it. Once the file appears, the next prim composed
/// against it finds it, and the prim that reported it missing recomposes
/// with it too.
#[test]
fn missing_target_found_later() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" (references = @./late.usda@</Model>) {}\ndef \"Other\" { def \"B\" (references = @./late.usda@</Model>) {} }\n",
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;

    assert!(!stage.prim("/A/Child")?.is_valid()?);
    assert!(
        stage
            .composition_errors()
            .iter()
            .any(|error| matches!(error, pcp::CompositionDiagnostic::UnresolvedLayer { .. })),
        "the missing target is reported"
    );

    fs::write(
        dir.path().join("late.usda"),
        "#usda 1.0\ndef \"Model\" { def \"Child\" {} }\n",
    )?;
    assert!(
        stage.prim("/Other/B/Child")?.is_valid()?,
        "a prim composed now finds the file"
    );
    assert!(
        stage.prim("/A/Child")?.is_valid()?,
        "and the prim that missed it recomposes"
    );
    Ok(())
}

/// A missing target that appears with contents that cannot be read is
/// reported as malformed from then on, by the prim composed after it
/// appeared and by the one that had reported it missing.
#[test]
fn missing_target_found_malformed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" (references = @./late.usda@</Model>) {}\ndef \"Other\" { def \"B\" (references = @./late.usda@</Model>) {} }\n",
    )?;
    let stage = Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert!(!stage.prim("/A/Child")?.is_valid()?);
    let count = |stage: &Stage, malformed: bool| {
        stage
            .composition_errors()
            .iter()
            .filter(|error| match error {
                pcp::CompositionDiagnostic::MalformedLayer { .. } => malformed,
                pcp::CompositionDiagnostic::UnresolvedLayer { .. } => !malformed,
                _ => false,
            })
            .count()
    };
    assert_eq!((count(&stage, false), count(&stage, true)), (1, 0));

    fs::write(dir.path().join("late.usda"), "not a layer")?;
    assert!(!stage.prim("/Other/B/Child")?.is_valid()?);
    assert!(!stage.prim("/A/Child")?.is_valid()?);
    assert_eq!(
        (count(&stage, false), count(&stage, true)),
        (0, 2),
        "both prims report the read failure"
    );
    Ok(())
}

/// An edit that recomposes nested prims, each naming a target of its own that
/// cannot be read, leaves the error of each reported.
#[test]
fn nested_failures_stay_reported() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for name in ["one.usda", "two.usda", "three.usda"] {
        fs::write(dir.path().join(name), "not a layer")?;
    }
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "F" {}
def "P" (references = [</F>, @./one.usda@</M>])
{
    def "C" (references = @./two.usda@</M>)
    {
        def "D" (references = @./three.usda@</M>) {}
    }
}
"#,
    )?;
    let failed = |stage: &Stage| -> Vec<String> {
        let mut failed: Vec<String> = stage
            .composition_errors()
            .iter()
            .filter_map(|error| match error {
                pcp::CompositionDiagnostic::MalformedLayer { site_path, .. } => Some(site_path.to_string()),
                _ => None,
            })
            .collect();
        failed.sort();
        failed
    };
    let prims = ["/P", "/P/C", "/P/C/D"];
    assert!(!stage.prim("/P/C/D/X")?.is_valid()?);
    assert_eq!(failed(&stage), prims);
    stage.edit(|edit| -> Result<()> {
        edit.override_prim("/F/C/D")?;
        edit.define_prim("/F/C/D/New")?;
        Ok(())
    })?;
    assert_eq!(failed(&stage), prims);
    assert!(stage.prim("/P/C/D/New")?.is_valid()?);
    Ok(())
}

/// The children that match a predicate are told from the parent's status
/// alone: an inactive, an undefined and an abstract sibling drop out, an
/// instance lists its proxies only when asked to, and an instance proxy
/// lists its own either way.
#[test]
fn filtered_children_predicates() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0

def "Root"
{
    def "Kept" {}
    def "Inactive" (active = false) {}
    over "Undefined" {}
    class "Abstract" {}
}

def "Proto"
{
    def "Child"
    {
        def "Leaf" {}
    }
}

def "A" (instanceable = true references = </Proto>) {}
"#,
    )?;
    let names = |prim: &usd::Prim, predicate| -> Result<Vec<String>> {
        let children = prim.filtered_children(predicate)?;
        Ok(children.iter().map(|child| child.path().to_string()).collect())
    };

    let root = stage.prim("/Root")?;
    assert_eq!(names(&root, PrimPredicate::DEFAULT)?, ["/Root/Kept"]);
    assert_eq!(names(&root, PrimPredicate::ALL)?.len(), root.children()?.len());
    let defined = PrimPredicate::new(PrimStatus::DEFINED, PrimStatus::empty());
    assert_eq!(
        names(&root, defined)?,
        ["/Root/Kept", "/Root/Inactive", "/Root/Abstract"]
    );
    assert_eq!(
        names(&stage.prim("/")?, PrimPredicate::DEFAULT)?,
        ["/Root", "/Proto", "/A"]
    );

    let instance = stage.prim("/A")?;
    assert!(instance.is_instance()?);
    assert!(names(&instance, PrimPredicate::DEFAULT)?.is_empty());
    assert_eq!(names(&instance, PrimPredicate::DEFAULT_PROXIES)?, ["/A/Child"]);

    let proxy = stage.prim("/A/Child")?;
    assert!(proxy.is_instance_proxy()?);
    assert_eq!(names(&proxy, PrimPredicate::DEFAULT)?, ["/A/Child/Leaf"]);

    // The prototype's own children are plain prims.
    let prototype = stage.prim(instance.prototype()?.expect("an instance"))?;
    let children = prototype.filtered_children(PrimPredicate::DEFAULT)?;
    assert_eq!(children.len(), 1);
    assert_eq!(children[0].path(), &prototype.path().append_path("Child")?);
    Ok(())
}

/// A walk that hands each prim's composed status to the listing of its
/// children lists what a listing with no status does, and a status read
/// before an edit is passed over after it.
#[test]
fn filtered_children_from_status() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0

def "Root"
{
    def "Kept"
    {
        def "Leaf" {}
        class "Abstract"
        {
            def "Below" {}
        }
    }
    def "Inactive" (active = false) {}
}

def "Proto"
{
    def "Child"
    {
        def "Leaf" {}
    }
}

def "A" (instanceable = true references = </Proto>) {}
"#,
    )?;
    let paths = |prims: Vec<usd::Prim>| -> Vec<String> { prims.iter().map(|prim| prim.path().to_string()).collect() };

    for predicate in [
        PrimPredicate::DEFAULT,
        PrimPredicate::DEFAULT_PROXIES,
        PrimPredicate::ALL,
        PrimPredicate::new(PrimStatus::DEFINED, PrimStatus::empty()),
    ] {
        let mut visited = 0;
        let mut stack = vec![(stage.prim("/")?, None)];
        while let Some((prim, composed)) = stack.pop() {
            let children = prim.filtered_children_from(predicate, composed)?;
            let listed = children.iter().map(|(child, _)| child.clone()).collect();
            assert_eq!(
                paths(listed),
                paths(prim.filtered_children(predicate)?),
                "{}",
                prim.path()
            );
            visited += children.len();
            stack.extend(children.into_iter().map(|(child, composed)| (child, Some(composed))));
        }
        assert!(visited >= 5, "{predicate:?} visited {visited}");
    }

    // The prims beneath a prim, each before its own, with a prim that does
    // not match left out along with what is beneath it.
    let beneath = |path: &str, predicate| -> Result<Vec<String>> {
        let beneath = stage.prim(path)?.filtered_descendants(predicate)?;
        Ok(paths(beneath.collect::<Result<_>>()?))
    };
    assert_eq!(
        beneath("/Root", PrimPredicate::DEFAULT)?,
        ["/Root/Kept", "/Root/Kept/Leaf"]
    );
    assert_eq!(
        beneath("/", PrimPredicate::DEFAULT)?,
        [
            "/Root",
            "/Root/Kept",
            "/Root/Kept/Leaf",
            "/Proto",
            "/Proto/Child",
            "/Proto/Child/Leaf",
            "/A"
        ]
    );
    assert!(beneath("/A", PrimPredicate::DEFAULT)?.is_empty());
    assert_eq!(
        beneath("/A", PrimPredicate::DEFAULT_PROXIES)?,
        ["/A/Child", "/A/Child/Leaf"]
    );
    assert!(beneath("/Root/Kept/Leaf", PrimPredicate::ALL)?.is_empty());

    // A status handed to another prim than the one it was read for is
    // passed over: an active prim's does not make an inactive prim's
    // children active.
    let listed = stage
        .prim("/Root")?
        .filtered_children_from(PrimPredicate::new(PrimStatus::DEFINED, PrimStatus::empty()), None)?;
    let (kept, of_kept) = listed[0].clone();
    let (inactive, _) = listed[1].clone();
    assert_eq!(
        (kept.path().as_str(), inactive.path().as_str()),
        ("/Root/Kept", "/Root/Inactive")
    );
    assert!(
        inactive
            .filtered_children_from(PrimPredicate::ALL, Some(of_kept.clone()))?
            .is_empty()
    );
    assert_eq!(
        paths(
            (stage.prim("/Proto")?)
                .filtered_children_from(PrimPredicate::DEFAULT, Some(of_kept))?
                .into_iter()
                .map(|(child, _)| child)
                .collect()
        ),
        ["/Proto/Child"]
    );

    // Nor is the status of a prim at the same path on another stage taken:
    // on a stage where `/Root` is inactive, `/Root/Kept` has no active
    // children whatever its namesake's status says.
    let other_dir = tempfile::tempdir()?;
    let other = open_text(
        &other_dir,
        "#usda 1.0\n\ndef \"Root\" (active = false)\n{\n    def \"Kept\"\n    {\n        def \"Leaf\" {}\n    }\n}\n",
    )?;
    let listed = stage
        .prim("/Root")?
        .filtered_children_from(PrimPredicate::DEFAULT, None)?;
    let (_, of_kept) = listed[0].clone();
    assert_eq!(of_kept.is_instance(), Some(false));
    let namesake = other.prim("/Root/Kept")?;
    assert!(
        namesake
            .filtered_children_from(PrimPredicate::DEFAULT, Some(of_kept))?
            .is_empty()
    );

    // The status of a prim read while it was active does not outlive the
    // edit that deactivates the prim above it.
    let root = stage.prim("/Root")?;
    let listed = root.filtered_children_from(PrimPredicate::DEFAULT, None)?;
    let (kept, composed) = listed.into_iter().next().expect("/Root/Kept");
    assert_eq!(
        paths(kept.filtered_children(PrimPredicate::DEFAULT)?),
        ["/Root/Kept/Leaf"]
    );
    root.set_active(false)?;
    assert!(kept.filtered_children(PrimPredicate::DEFAULT)?.is_empty());
    assert!(
        kept.filtered_children_from(PrimPredicate::DEFAULT, Some(composed))?
            .is_empty()
    );
    Ok(())
}

/// Loading one element of a group on a stage that loads nothing resyncs that
/// element alone and names its parent by its load rule alone. The parent has
/// no payload and is loaded before and after. The sibling composes as it did
/// and is in neither set (#174). Unloading reports the same.
#[test]
fn load_reports_element_alone() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"world\" {\n    def \"element_0\" (payload = @e.usda@</E>) {}\n    def \"element_1\" \
         (payload = @e.usda@</E>) {}\n}\n",
    )?;
    fs::write(
        dir.path().join("e.usda"),
        "#usda 1.0\ndef \"E\" {\n    def \"Child\" {}\n}\n",
    )?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(dir.path().join("root.usda").to_string_lossy())?;
    let (notices, _sink) = capture_notices(&stage);
    let element = sdf::path("/world/element_0")?;
    assert!(stage.prim("/world")?.is_loaded()?);

    stage.load(element.clone(), LoadPolicy::WithDescendants)?;
    {
        let notices = notices.borrow();
        assert_eq!(notices.load_rules, slice::from_ref(&element));
        assert_eq!(notices.load_rules_ruled, [sdf::path("/world")?]);
        // C++ `UsdStage::LoadAndUnload` names only the paths it recomposes
        // (stage.cpp:2671-2680), so `/world` is in neither flat set.
        assert_eq!(notices.load_rules_resynced, slice::from_ref(&element));
        assert!(notices.load_rules_info.is_empty());
    }
    notices.take();
    assert!(stage.prim("/world")?.is_loaded()?);
    assert!(stage.prim(element.clone())?.is_loaded()?);

    stage.unload(element.clone())?;
    assert!(stage.prim("/world")?.is_loaded()?);
    let notices = notices.borrow();
    assert_eq!(notices.load_rules, slice::from_ref(&element));
    assert_eq!(notices.load_rules_ruled, [sdf::path("/world")?]);
    assert_eq!(notices.load_rules_resynced, [element]);
    assert!(notices.load_rules_info.is_empty());
    Ok(())
}

/// Loading an element whose parent has a payload of its own includes the
/// parent's payload too, which changes the parent's subtree: the parent is
/// reported as a subtree resync, covering the element.
#[test]
fn load_reports_parent_payload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"world\" (payload = @w.usda@</W>) {\n    def \"element_0\" (payload = @e.usda@</E>) \
         {}\n}\n",
    )?;
    fs::write(
        dir.path().join("w.usda"),
        "#usda 1.0\ndef \"W\" {\n    def \"Extra\" {}\n}\n",
    )?;
    fs::write(dir.path().join("e.usda"), "#usda 1.0\ndef \"E\" {}\n")?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(dir.path().join("root.usda").to_string_lossy())?;
    let (notices, _sink) = capture_notices(&stage);

    stage.load("/world/element_0", LoadPolicy::WithDescendants)?;
    let notices = notices.borrow();
    assert_eq!(notices.load_rules, [sdf::path("/world")?]);
    assert!(notices.load_rules_ruled.is_empty());
    Ok(())
}

/// Loading an element beside an instanced sibling leaves the sibling's
/// prototype in place, and reports nothing for it.
#[test]
fn load_keeps_instanced_sibling() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"world\" {\n    def \"element_0\" (payload = @e.usda@</E>) {}\n    def \"element_1\" \
         (instanceable = true\n        references = @m.usda@</M>) {}\n}\n",
    )?;
    fs::write(dir.path().join("e.usda"), "#usda 1.0\ndef \"E\" {}\n")?;
    fs::write(
        dir.path().join("m.usda"),
        "#usda 1.0\ndef \"M\" {\n    def \"Part\" {}\n}\n",
    )?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(dir.path().join("root.usda").to_string_lossy())?;
    let sibling = sdf::path("/world/element_1")?;
    let before = stage.prim(sibling.clone())?.prototype()?.expect("an instance");
    let (notices, _sink) = capture_notices(&stage);

    stage.load("/world/element_0", LoadPolicy::WithDescendants)?;
    let after = stage.prim(sibling.clone())?.prototype()?.expect("an instance");
    let notices = notices.borrow();
    assert_eq!(after, before, "the sibling keeps its prototype");
    assert!(!notices.load_rules.contains(&sibling), "{:?}", notices.load_rules);
    assert_eq!(notices.load_rules_ruled, [sdf::path("/world")?]);
    Ok(())
}

/// Loading a child whose parent composes a payload through a reference, an
/// ancestral payload of the referenced prim, includes that payload: the
/// parent is reported as a subtree resync, covering what it brings.
#[test]
fn load_reports_ancestral_payload() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("root.usda"),
        "#usda 1.0\ndef \"world\" (references = @r.usda@</R/Inner>) {\n    def \"Child\" {}\n}\n",
    )?;
    fs::write(
        dir.path().join("r.usda"),
        "#usda 1.0\ndef \"R\" (payload = @p.usda@</P>) {\n    def \"Inner\" {}\n}\n",
    )?;
    fs::write(
        dir.path().join("p.usda"),
        "#usda 1.0\ndef \"P\" {\n    def \"Inner\" {\n        def \"Extra\" {}\n    }\n}\n",
    )?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(dir.path().join("root.usda").to_string_lossy())?;
    assert!(!stage.prim("/world/Extra")?.is_valid()?);
    let (notices, _sink) = capture_notices(&stage);

    stage.load("/world/Child", LoadPolicy::WithDescendants)?;
    assert!(stage.prim("/world/Extra")?.is_valid()?, "the payload is included");
    let notices = notices.borrow();
    assert_eq!(notices.load_rules, [sdf::path("/world")?]);
    assert!(notices.load_rules_ruled.is_empty());
    Ok(())
}

/// Loading one element of a group rebuilds none of its siblings: the parent
/// has no payload of its own, so it and they compose as they did.
#[test]
fn load_skips_siblings() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let elements: String = (0..20)
        .map(|i| format!("    def \"element_{i}\" (payload = @e.usda@</E>) {{}}\n"))
        .collect();
    fs::write(
        dir.path().join("root.usda"),
        format!("#usda 1.0\ndef \"world\" {{\n{elements}}}\n"),
    )?;
    fs::write(
        dir.path().join("e.usda"),
        "#usda 1.0\ndef \"E\" {\n    def \"Child\" {}\n}\n",
    )?;
    let stage = Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(dir.path().join("root.usda").to_string_lossy())?;
    for i in 0..20 {
        assert!(stage.prim(format!("/world/element_{i}").as_str())?.is_valid()?);
    }
    let before = stage.tally().builds;

    stage.load("/world/element_0", LoadPolicy::WithDescendants)?;
    let builds = stage.tally().builds - before;
    assert!(builds <= 2, "the load rebuilt {builds} indices");
    assert!(stage.prim("/world/element_0/Child")?.is_valid()?);

    Ok(())
}

/// Sets each `(path, field, value)` in `stage`'s root layer in one edit.
fn set_root_fields(stage: &Stage, fields: &[(&str, &str, vt::Value)]) -> Result<()> {
    stage.root_layer().edit(|e| {
        for (path, field, value) in fields {
            e.data_mut().set_field(&sdf::path(*path)?, field, value.clone());
        }
        Ok(())
    })?;
    Ok(())
}

/// A token list value holding `names`.
fn tokens(names: &[&str]) -> vt::Value {
    vt::Value::TokenVec(names.iter().map(|name| (*name).into()).collect())
}

/// A layer listing a prim's children in another order, or authoring its
/// `primOrder`, reorders the composed children and resyncs the prim, as C++
/// `UsdStage` does for `didReorderChildren`: no other entry names the change,
/// so a consumer that holds the children (a scene index) must hear of it.
#[test]
fn reorder_children_resync() -> Result<()> {
    for field in ["primChildren", "primOrder"] {
        let stage = in_memory_stage()?;
        stage.define_prim("/W/a")?;
        stage.define_prim("/W/b")?;
        let (notices, _sink) = capture_notices(&stage);
        set_root_fields(&stage, &[("/W", field, tokens(&["b", "a"]))])?;
        assert_eq!(child_names(&stage, "/W")?, ["b", "a"], "{field}");
        let resynced = &notices.borrow().resynced;
        assert!(resynced.contains(&sdf::path("/W")?), "{field}: {resynced:?}");
    }
    Ok(())
}

/// A children reorder stands for the prim's whole subtree, as C++ recomposes
/// it: a value set below it in the same edit is absorbed into the prim's
/// resync.
#[test]
fn reorder_subsumes_descendants() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/W/a")?;
    stage.define_prim("/W/b")?;
    stage.create_attribute("/W/a.x", "double")?;
    let (notices, _sink) = capture_notices(&stage);
    set_root_fields(
        &stage,
        &[
            ("/W", "primChildren", tokens(&["b", "a"])),
            ("/W/a.x", "default", vt::Value::Double(1.0)),
        ],
    )?;
    let notices = notices.borrow();
    assert!(notices.resynced.contains(&sdf::path("/W")?), "{:?}", notices.resynced);
    assert!(notices.changed_info_only.is_empty(), "{:?}", notices.changed_info_only);
    Ok(())
}

/// A layer listing a prim's properties in another order reports the prim as
/// an info change. C++ `UsdStage` resyncs only for `didReorderChildren`, and
/// a `didReorderProperties` entry lands with the other info changes.
#[test]
fn reorder_properties_info() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.create_attribute("/W.x", "double")?;
    stage.create_attribute("/W.y", "double")?;
    let (notices, _sink) = capture_notices(&stage);
    set_root_fields(&stage, &[("/W", "propertyChildren", tokens(&["y", "x"]))])?;
    let notices = notices.borrow();
    let w = sdf::path("/W")?;
    assert!(
        notices.changed_info_only.contains(&w),
        "{:?}",
        notices.changed_info_only
    );
    assert!(!notices.resynced.contains(&w), "{:?}", notices.resynced);
    Ok(())
}

/// A specializes copied to the root is placed ahead of its first sibling where
/// it beats that one, although it loses to a later one it originates beneath
/// (C++ `PcpPrimIndex_Graph::_InsertChildInStrengthOrder`).
#[test]
fn specializes_beats_first() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Main" (
    specializes = [</A>, </B>]
)
{
}
def "A"
{
    def "C"
    {
        int val = 1
    }
}
def "B"
{
    def "C" (
        specializes = </Y>
    )
    {
    }
}
def "Y"
{
    int val = 2
}
"#,
    )?;
    assert_eq!(stage.attribute("/Main/C.val")?.get::<i32>()?, Some(2));
    Ok(())
}

/// Two specializes of different arcs rank as their origins are linked, also
/// where the comparison ranks those origins the other way at the deeper path
/// (C++ `_OriginIsStronger`).
#[test]
fn specializes_origin_links() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Main" (
    references = </E>
    specializes = [</A>, </B>]
)
{
}
def "E"
{
    def "C"
    {
    }
}
def "A"
{
    def "C" (
        variants = {
            string v = "x"
        }
        variantSets = "v"
    )
    {
        variantSet "v" = {
            "x" (
                specializes = </X>
            ) {
            }
        }
    }
}
def "B"
{
    def "C" (
        specializes = </Y>
    )
    {
    }
}
def "X"
{
    int val = 1
}
def "Y" (
    specializes = </Z>
)
{
}
def "Z"
{
    int val = 2
}
"#,
    )?;
    assert_eq!(stage.attribute("/Main/C.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A variant selection comes from the first node, in the order the nodes are
/// linked, that authors one, also where the comparison ranks a later specializes
/// ahead of it (C++ `_ComposeVariantSelectionAcrossNodes`).
#[test]
fn specializes_selects_linked() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Main" (
    specializes = [</A>, </B>]
)
{
    def "C" (
        prepend variantSets = "v"
    )
    {
        variantSet "v" = {
            "y" {
                int val = 1
            }
            "b" {
                int val = 2
            }
        }
    }
}
def "A" {
    def "C" {}
}
def "B" {
    def "C" (
        specializes = </Y>
        variants = {
            string v = "b"
        }
    ) {}
}
def "Y" (
    variants = {
        string v = "y"
    }
) {}
"#,
    )?;
    assert_eq!(stage.attribute("/Main/C.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A variant set selected once keeps its selection where another node declares
/// it, also when the selected variant authors a different one (C++
/// `_FindPriorVariantSelection`). That opinion is not evaluated, so an
/// expression there reports no error.
#[test]
fn variant_selection_kept() -> Result<()> {
    let scene = r#"#usda 1.0
def "Main" (
    specializes = [</A>, </B>]
)
{
    def "C" (
        prepend variantSets = "v"
    )
    {
        variantSet "v" = {
            "y" (
                variants = {
                    string v = "INNER"
                }
            ) {
                int val = 1
            }
            "b" {
                int val = 2
            }
        }
    }
}
def "A" {
    def "C" {
    }
}
def "B" {
    def "C" (
        specializes = </Y>
        variants = {
            string v = "b"
        }
        prepend variantSets = "v"
    )
    {
        variantSet "v" = {
            "y" {
                int other = 1
            }
            "b" {
                int other = 2
            }
        }
    }
}
def "Y" (
    variants = {
        string v = "y"
    }
)
{
}
"#;
    for inner in ["b", "`${MISSING}`"] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &scene.replace("INNER", inner))?;
        assert_eq!(stage.attribute("/Main/C.val")?.get::<i32>()?, Some(1), "{inner}");
        assert_eq!(stage.attribute("/Main/C.other")?.get::<i32>()?, Some(1), "{inner}");
        assert!(stage.composition_errors().is_empty(), "{inner}");
    }
    Ok(())
}

/// A variant set declared inside a variant keeps its selection where another
/// node declares it too (C++ `_FindPriorVariantSelection`).
#[test]
fn nested_selection_kept() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Main" (
    references = [</A>, </B>]
)
{
}
def "A" (
    prepend variantSets = "v1"
    variants = {
        string v1 = "a"
    }
)
{
    variantSet "v1" = {
        "a" (
            prepend variantSets = "v2"
        ) {
            variantSet "v2" = {
                "x" (
                    variants = {
                        string v2 = "y"
                    }
                ) {
                    int inner = 1
                }
                "y" {
                    int inner = 2
                }
            }
        }
    }
}
def "B" (
    prepend variantSets = "v2"
    variants = {
        string v2 = "x"
    }
)
{
    variantSet "v2" = {
        "x" {
            int val = 1
        }
        "y" {
            int val = 2
        }
    }
}
"#,
    )?;
    assert_eq!(stage.attribute("/Main.inner")?.get::<i32>()?, Some(1));
    assert_eq!(stage.attribute("/Main.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// Two nodes that declare one variant set each take the fallback they hold,
/// where the variant the first takes brings in no selection. One that has an
/// arc might, so the second node takes the same variant (C++
/// `_SiteMightIntroducePendingVariantSelections`).
#[test]
fn fallback_retry_needs_selection() -> Result<()> {
    let open = |scene: &str| {
        let fallbacks = pcp::VariantFallbackMap::new().add("v", ["a", "b"]);
        open_fallbacks(&tempfile::tempdir()?, scene, fallbacks)
    };
    let plain = r#"#usda 1.0
def "Main" (
    references = [</A>, </B>]
)
{
}
def "A" (
    prepend variantSets = "v"
)
{
    variantSet "v" = {
        "b" {
            int other = 1
        }
    }
}
def "B" (
    prepend variantSets = "v"
)
{
    variantSet "v" = {
        "a" {
            int val = 1
        }
    }
}
def "Empty"
{
}
"#;
    let stage = open(plain)?;
    assert_eq!(stage.attribute("/Main.other")?.get::<i32>()?, Some(1));
    assert_eq!(stage.attribute("/Main.val")?.get::<i32>()?, Some(1));

    let stage = open(&plain.replace("\"b\" {", "\"b\" (inherits = </Empty>) {"))?;
    assert_eq!(stage.attribute("/Main.other")?.get::<i32>()?, Some(1));
    assert_eq!(stage.attribute("/Main.val")?.get::<i32>()?, None);

    let stage = open(
        r#"#usda 1.0
def "Main" (
    references = [</A/C>, </B/C>]
)
{
}
def "A" (
    prepend variantSets = "v"
)
{
    def "C"
    {
    }
    variantSet "v" = {
        "b" {
            over "C"
            {
                int other = 1
            }
        }
    }
}
def "B" (
    prepend variantSets = "v"
)
{
    def "C"
    {
    }
    variantSet "v" = {
        "a" {
            over "C"
            {
                int val = 1
            }
        }
    }
}
"#,
    )?;
    assert_eq!(stage.attribute("/Main.other")?.get::<i32>()?, Some(1));
    assert_eq!(stage.attribute("/Main.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A selection a fallback variant of an ancestor brings in reaches the sets
/// still waiting there, though nothing is authored at the deeper site the prim
/// composes.
#[test]
fn ancestral_fallback_selects() -> Result<()> {
    let fallbacks = pcp::VariantFallbackMap::new().add("v", ["b"]).add("w", ["a"]);
    let stage = open_fallbacks(
        &tempfile::tempdir()?,
        r#"#usda 1.0
def "Main" (
    references = </A/C>
)
{
}
def "A" (
    prepend variantSets = ["v", "w"]
)
{
    def "C"
    {
    }
    variantSet "v" = {
        "b" (
            variants = {
                string w = "x"
            }
        ) {
            over "C"
            {
            }
        }
    }
    variantSet "w" = {
        "a" {
            over "C"
            {
                int val = 1
            }
        }
        "x" {
            over "C"
            {
                int val = 2
            }
        }
    }
}
"#,
        fallbacks,
    )?;
    assert_eq!(stage.attribute("/Main.val")?.get::<i32>()?, Some(2));
    Ok(())
}

/// A specializes authored on a class ranks after one already implied into it
/// (C++ `_OriginIsStronger`), so the implied one is the first to bring in the
/// class both inherit.
#[test]
fn implied_specializes_kept_first() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
def "Asset" (
    inherits = </Class>
)
{
}
def "Class" (
    specializes = </First>
)
{
}
"#,
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "World"
{
    def "Main" (
        references = @./asset.usda@</Asset>
    )
    {
    }
}
def "Class" (
    specializes = </Second>
)
{
}
def "First" (
    inherits = </Common>
)
{
    int val = 1
}
def "Second" (
    inherits = </Common>
)
{
}
def "Common"
{
    int val = 2
}
def "View" (
    references = </World/Main>
)
{
}
"#,
    )?;
    assert_eq!(stage.attribute("/World/Main.val")?.get::<i32>()?, Some(1));
    assert_eq!(stage.attribute("/View.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A specializes implied to the root from a stronger origin replaces the one a
/// weaker origin implied there: `/Shared`, from the variant of the first
/// reference, beats `/Other`, from the second (C++ `_AddClassBasedArc`).
#[test]
fn implied_specializes_replaced() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("a.usda"),
        r#"#usda 1.0
def "A" (
    prepend variantSets = "v"
    variants = {
        string v = "x"
    }
)
{
    variantSet "v" = {
        "x" (
            specializes = </Shared>
        ) {}
    }
}
def "Shared" {}
"#,
    )?;
    fs::write(
        dir.path().join("b.usda"),
        r#"#usda 1.0
def "B" (specializes = [</Other>, </Shared>]) {}
def "Other" {}
def "Shared" {}
"#,
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Main" (references = [@./a.usda@</A>, @./b.usda@</B>]) {}
def "Shared" {
    int val = 1
}
def "Other" {
    int val = 2
}
"#,
    )?;
    assert_eq!(stage.attribute("/Main.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// Composition ends where a specializes implied to the root replaces the one a
/// weaker origin implied there. C++ 26.08 does not finish this scene: it adds
/// nodes until the stack overflows. Without the inner variant it finishes, and
/// `/P0/C/S/S` holds no value there either.
#[test]
fn implied_specializes_replacement_ends() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"#usda 1.0
(
    relocates = { </P2/S>: </P2/C> }
)
def "P0" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" (specializes = </P2>) {
            over "C" (
                variants = { string v = "x" }
                prepend variantSets = "v"
            ) {
                variantSet "v" = {
                    "x" (specializes = </P1/C>) {}
                }
            }
        }
    }
}
def "P2" (specializes = </P3/C/S>) {
    over "C" {
        over "S" (specializes = </P3>) {}
    }
}
def "P3" {
    def "S" (inherits = </P3/T>) {
        int val = 7
    }
}
"#;
    let stage = open_text(&dir, body)?;
    assert_eq!(stage.attribute("/P0/C/S/S.val")?.get::<i32>()?, None);
    assert_eq!(stage.attribute("/P3/S.val")?.get::<i32>()?, Some(7));
    Ok(())
}

/// A class reached through two arcs of a prim composes under the arc read first:
/// the stronger one for `/Main/C`, whose parent index is cached, and the one
/// added first for `/View`, which builds the parent again (values of C++ 26.08).
#[test]
fn shared_class_owner() -> Result<()> {
    let scene = |base: &str, cls: &str| {
        format!(
            r#"#usda 1.0
def "Main" (
    references = </Base>
    inherits = </Cls>
) {{}}
def "Base" {{
    def "C" {base}
}}
def "Cls" {{
    def "C" ({cls}) {{}}
}}
def "Lib" {{
    def "L" (inherits = </Shared>) {{}}
    def "R" (inherits = </Shared>) {{}}
}}
def "Shared" {{
    int val = 1
}}
def "Other" {{
    int val = 2
}}
def "View" (references = </Main/C>) {{}}
"#
        )
    };
    for (base, cls, view) in [
        ("(inherits = </Shared>) { int val = 2; }", "inherits = </Shared>", 2),
        ("(references = </Lib/R>) { int val = 2; }", "references = </Lib/L>", 2),
        ("(payload = </Lib/R>) { int val = 2; }", "payload = </Lib/L>", 2),
        ("(specializes = </Shared>) {}", "specializes = [</Shared>, </Other>]", 1),
    ] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &scene(base, cls))?;
        for (path, value) in [("/Main/C.val", 1), ("/View.val", view)] {
            assert_eq!(stage.attribute(path)?.get::<i32>()?, Some(value), "{cls} {path}");
        }
    }
    Ok(())
}

/// A child added is reported at the child: the parent's `primChildren`
/// growing is bookkeeping, not a reorder, and does not resync the parent.
#[test]
fn child_add_parent_unsynced() -> Result<()> {
    let stage = in_memory_stage()?;
    stage.define_prim("/W/a")?;
    let (notices, _sink) = capture_notices(&stage);
    stage.define_prim("/W/b")?;
    let resynced = &notices.borrow().resynced;
    assert!(resynced.contains(&sdf::path("/W/b")?), "{resynced:?}");
    assert!(!resynced.contains(&sdf::path("/W")?), "{resynced:?}");
    Ok(())
}

/// The site paths of the cycle reported in composing `prim`, in chain order.
fn cycle_paths(stage: &Stage, prim: &str) -> Vec<sdf::Path> {
    let chain = stage.composition_errors().into_iter().find_map(|error| match error {
        pcp::CompositionDiagnostic::ArcCycle(chain) if chain.composing.as_str() == prim => Some(chain),
        _ => None,
    });
    chain
        .expect("a cycle at the prim")
        .hops
        .iter()
        .map(|hop| hop.path.clone())
        .collect()
}

/// The paths of the specs `prim` composes, strongest first, and its `v`.
fn stack_and_v(stage: &usd::Stage, prim: &str) -> Result<(Vec<sdf::Path>, Option<i32>)> {
    let stack = stage.prim(prim)?.prim_stack()?;
    let stack = stack.iter().map(|site| site.path.clone()).collect();
    let v = stage.attribute(format!("{prim}.v"))?.get_at(usd::TimeCode::new(0.0))?;
    Ok((stack, v))
}

/// An override beneath an instance stays out of the prims composed through the
/// instance, whether a class implied to it or a reference from outside reaches
/// them. The rows are C++ 26.08's.
#[test]
fn instance_local_through_arcs() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    class "C" {
        int v = 1
        def "X" {
            int v = 1
        }
    }
    def "W" (ARC = </A/C>) {
        def "Y" (ARC = </A/C>) {}
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" {
        int v = 100
        over "X" {
            int v = 100
        }
    }
    over "W" {
        int w = 1
    }
}
def "Out" (references = </I/W>) {}
def "OutC" (references = </I/C>) {}
def "J" (references = </A>) {
    over "C" {
        int v = 100
    }
}
def "OutJ" (references = </J/W>) {}
"#;
    // The recomposed `/I` holds no reference of its own beneath `/Out`, which
    // already holds the one the class came through, so it is no instance there.
    let rows: [(&str, &[&str], i32); 7] = [
        ("/I/W", &["/A/W", "/A/C"], 1),
        ("/I/W/X", &["/A/C/X"], 1),
        ("/I/W/Y", &["/A/W/Y", "/A/C"], 1),
        ("/I/C", &["/A/C"], 1),
        ("/Out", &["/Out", "/I/C", "/A/W", "/A/C"], 100),
        ("/OutC", &["/OutC", "/A/C"], 1),
        ("/OutJ", &["/OutJ", "/J/C", "/A/W", "/A/C"], 100),
    ];
    for arc in ["inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        for (prim, stack, v) in rows {
            let mut stack = paths(stack);
            // A specialized class is weaker than the prim.
            if arc == "specializes" && stack.len() == 4 {
                stack.swap(1, 2);
            }
            let stage = open_text(&dir, &TEXT.replace("ARC", arc))?;
            assert_eq!(stack_and_v(&stage, prim)?, (stack, Some(v)), "{arc} {prim}");
        }
    }
    Ok(())
}

/// Through instances inside instances, the prototype of `/A/N` takes none of the
/// overrides, and `/I/N` shares it. Composed from `/I/N`, where no other
/// instance is populated, the prototype holds those of `/A/N`: the recomposed
/// `/A/N` lacks the reference `/I` already holds. The rows are C++ 26.08's.
#[test]
fn nested_instance_local() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "B" {
    class "C" {
        int v = 1
    }
    def "W" (ARC = </B/C>) {}
    def "M" (
        instanceable = true
        references = </D>
    ) {}
}
def "D" {
    def "X" (ARC = </B/C>) {}
    class "K" {
        int v = 7
    }
    def "Y" (ARC = </D/K>) {}
}
def "A" {
    def "N" (
        instanceable = true
        references = </B>
    ) {
        over "C" {
            int v = 50
        }
        over "M" {
            over "K" {
                int v = 60
            }
        }
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "N" {
        over "C" {
            int v = 100
        }
        over "M" {
            over "K" {
                int v = 200
            }
        }
    }
}
"#;
    let shared: [(&str, &[&str], i32); 4] = [
        ("/A/N/W", &["/B/W", "/B/C"], 1),
        ("/I/N/W", &["/B/W", "/B/C"], 1),
        ("/I/N/M/X", &["/D/X", "/B/C"], 1),
        ("/I/N/M/Y", &["/D/Y", "/D/K"], 7),
    ];
    let alone: [(&str, &[&str], i32); 3] = [
        ("/I/N/W", &["/A/N/C", "/B/W", "/B/C"], 50),
        ("/I/N/M/X", &["/A/N/C", "/D/X", "/B/C"], 50),
        ("/I/N/M/Y", &["/A/N/M/K", "/D/Y", "/D/K"], 60),
    ];
    for arc in ["inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &TEXT.replace("ARC", arc))?;
        for (prim, stack, v) in shared {
            assert_eq!(stack_and_v(&stage, prim)?, (paths(stack), Some(v)), "{arc} {prim}");
        }
        for (prim, stack, v) in alone {
            let stage = open_text(&dir, &TEXT.replace("ARC", arc))?;
            let mut stack = paths(stack);
            if arc == "specializes" {
                stack.swap(0, 1);
            }
            assert_eq!(stack_and_v(&stage, prim)?, (stack, Some(v)), "{arc} {prim} alone");
        }
    }
    Ok(())
}

/// A variant set above an instance still selects for a prim that references a
/// child of the instance, while the instance's own override stays out. The rows
/// are C++ 26.08's.
#[test]
fn instance_local_variant_above() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "B"
{
    def "W"
    {
        int v = 1
    }
}
def "Far"
{
    int v = 9
}
def "A" (
    variants = {
        string s = "x"
    }
    prepend variantSets = "s"
)
{
    def "N" (
        instanceable = true
        inherits = </B>
    )
    {
        over "W"
        {
            int v = 2
        }
    }
    variantSet "s" = {
        "x" {
            over "N"
            {
                over "W" (
                    prepend references = </Far>
                )
                {
                }
            }
        }
    }
}
def "Ext" (
    references = </A/N/W>
)
{
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    for (prim, stack, v) in [
        ("/A/N/W", &["/B/W"][..], 1),
        ("/Ext", &["/Ext", "/B/W", "/A{s=x}N/W", "/Far"], 1),
    ] {
        assert_eq!(stack_and_v(&stage, prim)?, (paths(stack), Some(v)), "{prim}");
    }
    Ok(())
}

/// A class arc that names a prim beneath the enclosing instance takes none of
/// the instance's overrides, though the recomposed instance lacks the reference
/// that makes it one. The rows are C++ 26.08's.
#[test]
fn instance_local_named_class() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    class "C" {}
    def "W" (inherits = [</A/C>, </I/C>]) {}
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" {
        int v = 100
    }
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/I/W")?, (paths(&["/A/W", "/A/C"]), None));
    Ok(())
}

/// An override of a class stays out of an instance's children when the class
/// that inherits it has no spec in the referencing layer, beneath another
/// instance too. The rows are C++ 26.08's.
#[test]
fn instance_local_beneath_empty_class() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
class "Base" {}
class "Class" (inherits = </Base>) {}
def "Model" (inherits = </Class>) {
    def "I" (
        instanceable = true
        references = </Geo>
    ) {}
}
def "Geo" {
    def "C" {
        int v = 1
    }
}
"#,
    )?;
    for instanceable in ["", "instanceable = true"] {
        let text = r#"#usda 1.0
over "Base" {
    over "I" {
        over "C" {
            int v = 100
        }
    }
}
def "X" (
    INSTANCEABLE
    references = @./asset.usda@</Model>
) {}
def "Out" (references = </X/I/C>) {}
"#;
        let stage = open_text(&dir, &text.replace("INSTANCEABLE", instanceable))?;
        assert_eq!(
            stack_and_v(&stage, "/Out")?,
            (paths(&["/Out", "/Geo/C"]), Some(1)),
            "{instanceable}"
        );
    }
    Ok(())
}

/// A prim relocated out of an instance takes nothing from the instance's own
/// variant. The rows are C++ 26.08's.
#[test]
fn instance_local_relocated_out() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
(
    relocates = { </I/Old>: </B/New> }
)
def "Base" {
    def "Old" {
        int v = 1
    }
}
def "I" (
    instanceable = true
    references = </Base>
    variants = { string s = "x" }
    prepend variantSets = "s"
) {
    variantSet "s" = {
        "x" {
            def "Old" {
                int v = 100
            }
        }
    }
}
def "B" {
    over "New" {}
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(
        stack_and_v(&stage, "/B/New")?,
        (paths(&["/B/New", "/Base/Old"]), Some(1))
    );
    Ok(())
}

/// A child reads the variant sets a specialized opinion local to an instance
/// declares only where the instance shares a prim there (C++ 26.08).
#[test]
fn instance_local_child_sets() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "C" {SHARED}
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" (prepend clipSets = ["foo"]) {
        over "K" (
            prepend variantSets = "hidden"
        ) {
            variantSet "hidden" = {
                "x" {}
            }
        }
    }
}
def "Q" (
    variants = { string s = "x" }
    prepend variantSets = "s"
) {
    variantSet "s" = {
        "x" (specializes = </I/C>) {}
    }
    def "K" {}
}
"#;
    let rows: [(&str, &[&str]); 2] = [("", &[]), ("\n        def \"K\" {}\n    ", &["hidden"])];
    for (shared, names) in rows {
        let stage = open_text(&tempfile::tempdir()?, &TEXT.replace("SHARED", shared))?;
        assert_eq!(stage.prim("/Q/K")?.variant_sets().names()?, names, "{shared}");
    }
    Ok(())
}

/// An opinion written beneath an instance is no opinion of a prim that
/// references it, whether or not a spec stands at the site.
#[test]
fn instance_local_edit_target() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    int a = 1
}
def "I" (references = </A>) {
    over "Only" {}
}
def "Out" (references = </I/Only>) {
    def "K" {
        int v = 1
    }
}
"#;
    let stage = open_text(&tempfile::tempdir()?, TEXT)?;
    let target = stage.edit_target_for_node(&sdf::path("/Out")?, usd::EditTargetArc::Reference)?;
    stage.prim("/I")?.set_instanceable(true)?;
    stage.set_edit_target(target)?;
    let standing = || stage.attribute("/Out/K.v")?.shadowing_opinion();
    let outside = |result: Result<Option<_>>| {
        matches!(
            result,
            Err(openusd::Error::Authoring(
                usd::StageAuthoringError::OutsideEditTarget { .. }
            ))
        )
    };
    assert!(outside(standing()), "no spec at the site");
    stage
        .root_layer()
        .edit(|e| sdf::PrimSpec::new(e.data_mut(), "/I/Only/K", sdf::Specifier::Over, "").map(drop))?;
    assert!(outside(standing()), "a spec at the site");
    Ok(())
}

/// Content a relocation masks stays out of the children of an instance
/// relocated over it, though a variant authored above the masked prim holds
/// some. The rows are C++ 26.08's.
#[test]
fn instance_local_masked_variant() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
(
    relocates = { </B/Old>: </B/New> }
)
def "Geo" {
    def "W"
    {
        int v = 1
    }
}
def "RefB" (
    variants = { string s = "x" }
    prepend variantSets = "s"
) {
    def "Old" (
        instanceable = true
        references = </Geo>
    ) {}
    variantSet "s" = {
        "x" {
            def "New" {
                def "W"
                {
                    int v = 100
                }
            }
        }
    }
}
def "B" (references = </RefB>) {}
def "Out" (references = </B/New/W>) {}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/Out")?, (paths(&["/Out", "/Geo/W"]), Some(1)));
    Ok(())
}

/// A cycle of references between the children of two instances ends where it
/// closes, though each instance's own site is inert. The row is C++ 26.08's.
#[test]
fn instance_children_cycle() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "C" (references = </J/C>) {}
}
def "B" {
    def "C" (references = </I/C>) {}
}
def "I" (
    instanceable = true
    references = </A>
) {}
def "J" (
    instanceable = true
    references = </B>
) {}
def "Out" (references = </I/C>) {}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/Out")?.0, paths(&["/Out", "/A/C", "/B/C"]));
    assert_eq!(
        cycle_paths(&stage, "/Out"),
        paths(&["/I/C", "/A/C", "/J/C", "/B/C", "/I/C"])
    );
    Ok(())
}

/// A cycle in an asset ends where it closes when the prim that references the
/// asset has the name of the asset's prim. The rows are C++ 26.08's.
#[test]
fn asset_cycle_same_name() -> Result<()> {
    for arc in ["references", "inherits"] {
        let dir = tempfile::tempdir()?;
        let asset = r#"#usda 1.0
def "Model" (references = </Other/Child>) {}
def "Other" {
    def "Child" (ARC = </Model>) {}
}
"#;
        fs::write(dir.path().join("asset.usda"), asset.replace("ARC", arc))?;
        let stage = open_text(
            &dir,
            "#usda 1.0\ndef \"Model\" (references = @./asset.usda@</Model>) {}\n",
        )?;
        assert_eq!(
            stack_and_v(&stage, "/Model")?.0,
            paths(&["/Model", "/Model", "/Other/Child"]),
            "{arc}"
        );
        assert_eq!(
            cycle_paths(&stage, "/Model"),
            paths(&["/Model", "/Other/Child", "/Model"]),
            "{arc}"
        );
    }
    Ok(())
}

/// A cycle of a class and a reference is reported, though the reference that
/// closes it names a site the class arc already composed. The rows are C++
/// 26.08's.
#[test]
fn class_reference_cycle() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "Model" (inherits = </Other/Child>) {}
def "Other" {
    def "Child" (references = </Model>) {}
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/Model")?.0, paths(&["/Model", "/Other/Child"]));
    assert_eq!(cycle_paths(&stage, "/Model"), paths(&["/Other/Child", "/Model"]));
    Ok(())
}

/// An `instanceable` opinion that reaches a prim through the ancestors of its
/// arc's target makes the prim an instance to one that references its child, and
/// a stronger `false` stops it (C++ 26.08).
#[test]
fn instance_local_grafted_opinion() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "Lib" {
    def "Model" (instanceable = true) {
        def "C" {
            int v = 1
        }
    }
}
def "I" (references = </Lib/Model>) {
    over "C" {
        int v = 100
    }
}
def "Out" (references = </I/C>) {}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/Out")?.1, Some(1));
    stage.prim("/I")?.set_instanceable(false)?;
    assert_eq!(stack_and_v(&stage, "/Out")?.1, Some(100));
    stage.root_layer().edit(|e| {
        e.data_mut()
            .erase_field(&sdf::path("/I").expect("a path"), sdf::FieldKey::Instanceable.as_str());
        Ok(())
    })?;
    assert_eq!(stack_and_v(&stage, "/Out")?.1, Some(1));
    Ok(())
}

/// A reference on an ancestor of an arc's target is no cycle where it leads
/// beside the composed prim: the site it reaches is `/A/B`, not `/A` (C++
/// `_CheckForCycle`).
#[test]
fn ancestral_target_beside_prim() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "C" (references = </D/B>) {}
    def "B" {
        int v = 1
    }
}
def "D" (references = </A>) {}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/A/C")?.1, Some(1));
    Ok(())
}

/// An edit that makes a prim an instance, or stops it being one, reaches a prim
/// that references a child of it.
#[test]
fn instanceable_edit_reaches_reference() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "C"
    {
        int v = 1
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C"
    {
        int v = 100
    }
}
def "OutC" (references = </I/C>) {}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    assert_eq!(stack_and_v(&stage, "/OutC")?.1, Some(1));
    stage.prim("/I")?.set_instanceable(false)?;
    assert_eq!(stack_and_v(&stage, "/OutC")?.1, Some(100));
    stage.prim("/I")?.set_instanceable(true)?;
    assert_eq!(stack_and_v(&stage, "/OutC")?.1, Some(1));
    stage.prim("/I")?.references().clear()?;
    assert_eq!(stack_and_v(&stage, "/OutC")?.1, Some(100));
    Ok(())
}

/// A prim of an instance's asset selects a variant of the class it specializes,
/// in a prototype too.
#[test]
fn prototype_child_specialize() -> Result<()> {
    const LIB: &str = r#"#usda 1.0
def "Base" (
    prepend variantSets = "v"
    variants = { string v = "y" }
) {
    variantSet "v" = {
        "x" {
            def "X" {}
        }
        "y" {
            def "Y" {}
        }
    }
}
def "Asset" {
    def "Child" (
        specializes = </Base>
        variants = { string v = "x" }
    ) {}
}
"#;
    const ROOT: &str = r#"#usda 1.0
def "Inst" (
    instanceable = true
    references = @./lib.usda@</Asset>
) {}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("lib.usda"), LIB)?;
    let stage = open_text(&dir, ROOT)?;
    assert_eq!(child_names(&stage, "/Inst/Child")?, ["X"]);
    Ok(())
}

/// A target reads the same beneath an instance as beneath a plain prim: one an
/// arc's namespace does not reach is dropped, one under the instance's own path
/// included.
#[test]
fn prototype_child_targets() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
class "Base" {
    rel r = [</I/Child>, </I>, </I/Other>, </A/Other>, </Base/K>, </Far>]
}
def "Far" {}
def "A" {
    def "Child" (ARC = </Base>) {
        rel own = [</I/Child>, </I/Other>, </A/Other>, </Far>]
    }
    def "Other" {}
}
def "I" (
    instanceable = true
    references = </A>
) {}
"#;
    for arc in ["inherits", "specializes", "references"] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &TEXT.replace("ARC", arc))?;
        let targets = |rel: &str| target_names(&stage, rel);
        assert_eq!(targets("/I/Child.own")?, ["/I/Other", "/Far"], "{arc}");
        assert_eq!(targets("/I/Child.r")?, ["/I/Other", "/I/Child/K", "/Far"], "{arc}");
        let prototype = stage.prim("/I")?.prototype()?.expect("an instance has a prototype");
        let own = targets(&format!("{prototype}/Child.own"))?;
        assert_eq!(own, [format!("{prototype}/Other"), "/Far".to_owned()], "{arc}");
    }
    Ok(())
}

/// The time offsets above a class a prototype's child specializes add up as
/// they do outside a prototype, to the last bit.
#[test]
fn prototype_specialize_offset() -> Result<()> {
    const INNER: &str = r#"#usda 1.0
class "Base" {
    int p.timeSamples = { -1: 1, 0: 2 }
}
def "Asset" {
    def "Child" (specializes = </Base>) {}
}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("c.usda"), INNER)?;
    let refer = |file: &str, offset: &str, meta: &str| {
        format!("#usda 1.0\ndef \"Asset\" (\n{meta}    references = @./{file}@</Asset> (offset = {offset})\n) {{}}\n")
    };
    fs::write(dir.path().join("b.usda"), refer("c.usda", "-1", ""))?;
    fs::write(dir.path().join("a.usda"), refer("b.usda", "0.8", ""))?;
    let stage = open_text(&dir, &refer("a.usda", "0.2", "    instanceable = true\n"))?;
    let value = stage
        .attribute("/Asset/Child.p")?
        .get_at::<i32>(usd::TimeCode::new(0.0))?;
    assert_eq!(value, Some(2));
    Ok(())
}

/// A class a prim of an instance's asset inherits takes the opinions of the
/// instance's own layers, in a prototype too.
#[test]
fn prototype_child_class() -> Result<()> {
    const LIB: &str = r#"#usda 1.0
class "Class" {
    int p = 1
}
def "Asset" {
    def "Child" (inherits = </Class>) {}
}
"#;
    const ROOT: &str = r#"#usda 1.0
class "Class" {
    int p = 2
    def "Extra" {}
}
def "Inst" (
    instanceable = true
    references = @./lib.usda@</Asset>
) {}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("lib.usda"), LIB)?;
    let stage = open_text(&dir, ROOT)?;
    let prototype = stage.prim("/Inst")?.prototype()?.expect("an instance has a prototype");
    for prim in [format!("{prototype}/Child"), "/Inst/Child".to_owned()] {
        assert_eq!(
            stage.attribute(format!("{prim}.p").as_str())?.get::<i32>()?,
            Some(2),
            "{prim}"
        );
        assert_eq!(child_names(&stage, prim.as_str())?, ["Extra"], "{prim}");
    }
    Ok(())
}

/// A path composed beneath an instance is named where the prim is read: the
/// longest canonical instance it lies beneath is replaced, once, and two
/// targets that become equal both stay. The inner prototype composes as
/// `/A/N` and the outer as `/I`. The rows are what C++ 26.08 reads for those
/// sources, whatever the order of the reads.
#[test]
fn nested_prototype_paths() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "Leaf" {
    def "C" {
        rel r = [</Leaf/T>, </I/S>, </J/S>, </A/S>, </A/N/T>, </Other>]
        int v = 1
        int v.connect = [</Leaf/T.o>, </I/S.o>, </A/N/T.o>]
        pathExpression e = "/Leaf/T /I/S /J/S /A/S /A/N/T //x"
        pathExpression e.timeSamples = {
            1: "/Leaf/T /I/S /J/S",
        }
        pathExpression held = "/Leaf/T /I/S" (
            customData = {
                pathExpression p = "/Leaf/T"
            }
        )
    }
    def "T" {}
}
def "A" {
    def "S" {}
    def "N" (
        instanceable = true
        references = </Leaf>
    ) {}
}
def "I" (
    instanceable = true
    references = </A>
) {}
def "J" (
    instanceable = true
    references = </A>
) {}
"#;
    for reversed in [false, true] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, TEXT)?;
        let prototype =
            |path: &str| -> Result<String> { Ok(stage.prim(path)?.prototype()?.expect("an instance").to_string()) };
        let (inner, outer) = (prototype("/A/N")?, prototype("/I")?);
        let mut rows = [
            ("/I/N".to_owned(), ["/I/N/T", "/I/S", "/J/S", "/A/S"].map(str::to_owned)),
            ("/J/N".to_owned(), ["/J/N/T", "/J/S", "/J/S", "/A/S"].map(str::to_owned)),
            (
                format!("{outer}/N"),
                [
                    format!("{outer}/N/T"),
                    format!("{outer}/S"),
                    "/J/S".to_owned(),
                    "/A/S".to_owned(),
                ],
            ),
            (
                inner.clone(),
                [
                    format!("{inner}/T"),
                    "/I/S".to_owned(),
                    "/J/S".to_owned(),
                    "/A/S".to_owned(),
                ],
            ),
            ("/A/N".to_owned(), ["/A/N/T", "/I/S", "/J/S", "/A/S"].map(str::to_owned)),
        ];
        if reversed {
            rows.reverse();
        }
        for (prim, [t, i, j, a]) in rows.iter().chain(rows.iter().rev()) {
            let targets = target_names(&stage, &format!("{prim}/C.r"))?;
            assert_eq!(targets, [t, i, j, a, "/Other"], "{prim}");

            let connections = stage.attribute(format!("{prim}/C.v").as_str())?.connections()?;
            let connections: Vec<_> = connections.iter().map(ToString::to_string).collect();
            assert_eq!(connections, [format!("{t}.o"), format!("{i}.o")], "{prim}");

            let held = stage.attribute(format!("{prim}/C.held").as_str())?;
            let queried = usd::AttributeQuery::new(&held).get_at::<sdf::PathExpression>(usd::TimeCode::from(1.0))?;
            assert_eq!(queried.expect("a default").to_string(), format!("{t} {i}"), "{prim}");
            let data = held.metadata::<vt::Value>("customData")?;
            let data = data.and_then(vt::Value::try_as_dictionary).expect("a dictionary");
            let entry = data["p"].clone().try_as_path_expression().expect("an expression");
            assert_eq!(entry.to_string(), *t, "{prim}");

            let e = stage.attribute(format!("{prim}/C.e").as_str())?;
            let default = e.get::<sdf::PathExpression>()?.expect("a default");
            assert_eq!(default.to_string(), format!("{t} {i} {j} {a} //x"), "{prim}");
            let sampled = format!("{t} {i} {j}");
            let read = e
                .get_at::<sdf::PathExpression>(usd::TimeCode::new(1.0))?
                .expect("a sample");
            assert_eq!(read.to_string(), sampled, "{prim}");
            let metadata = e.metadata::<sdf::TimeSampleMap>("timeSamples")?.expect("samples");
            for samples in [e.time_samples()?.expect("samples"), metadata] {
                let sample = samples[0].1.clone().try_as_path_expression().expect("an expression");
                assert_eq!(sample.to_string(), sampled, "{prim}");
            }
        }
    }
    Ok(())
}

/// The implied class of a prim beneath an instance reaches no override authored
/// beneath the instance: each prim composes its two referenced specs alone (the
/// `ImpliedArcsAndInstancing` museum case).
#[test]
fn prototype_implied_arcs() -> Result<()> {
    let (mut library, mut root) = ("#usda 1.0\n".to_owned(), "#usda 1.0\n".to_owned());
    for arc in ["inherits", "specializes", "references"] {
        library += &format!(
            "def \"Ref_{arc}\" {{\n    class \"class_widget\" {{ double radius = 1 }}\n    \
             def \"widget\" ({arc} = </Ref_{arc}/class_widget>) {{ double radius = 5 }}\n}}\n"
        );
        let local = match arc {
            "references" => "(append references = </references/class_widget>) ",
            _ => "",
        };
        root += &format!(
            "def \"{arc}\" (\n    instanceable = true\n    references = @./ref.usda@</Ref_{arc}>\n) {{\n    \
             over \"class_widget\" {{ double radius = 100 }}\n    \
             over \"widget\" {local}{{ double radius = 10 }}\n}}\n"
        );
    }
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("ref.usda"), library)?;
    let stage = open_text(&dir, &root)?;
    for arc in ["inherits", "specializes", "references"] {
        let widget = format!("/{arc}/widget");
        let radius = stage.attribute(format!("{widget}.radius").as_str())?.get::<f64>()?;
        assert_eq!(radius, Some(5.0), "{arc}");
        let stack = stage.prim(widget.as_str())?.prim_stack()?;
        let stack: Vec<_> = stack.iter().map(|spec| spec.path.to_string()).collect();
        assert_eq!(
            stack,
            [format!("/Ref_{arc}/widget"), format!("/Ref_{arc}/class_widget")]
        );
    }
    Ok(())
}

/// A class target that names the class's own image beneath the source instance
/// does not translate, whether it is read there, through another instance or in
/// the prototype.
#[test]
fn nested_class_target() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "Base" {
    rel r = </A/N/Child>
}
def "B" {
    def "Child" (specializes = </Base>) {}
}
def "A" {
    def "N" (
        instanceable = true
        references = </B>
    ) {}
}
def "I" (
    instanceable = true
    references = </A>
) {}
"#,
    )?;
    let prototype = stage.prim("/A/N")?.prototype()?.expect("an instance");
    for prim in ["/A/N".to_owned(), "/I/N".to_owned(), prototype.to_string()] {
        let targets = stage.relationship(format!("{prim}/Child.r").as_str())?.targets()?;
        assert!(targets.is_empty(), "{prim}: {targets:?}");
    }
    Ok(())
}

/// A prototype composes as its first instance. An edit target made in it, and a
/// target that names an instance, map by that instance alone. Deactivating it
/// hands the prototype to the next one, whose paths then map. An edit target
/// made before keeps its map.
#[test]
fn prototype_source_change() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" {
    def "C" {
        rel r = [</A/D>, </I/D>, </J/D>]
        pathExpression e = "/A/D /I/D /J/D"
    }
    def "D" {}
}
def "I" (
    instanceable = true
    references = </A>
) {}
def "J" (
    instanceable = true
    references = </A>
) {}
"#,
    )?;
    let prototype = stage.prim("/I")?.prototype()?.expect("an instance");
    let child = prototype.append_child("C")?;
    let map = |target: &EditTarget| -> Result<Vec<String>> {
        let paths = [sdf::path("/I/C")?, sdf::path("/J/C")?, child.clone()];
        let mapped = paths.iter().map(|path| target.map_to_spec_path(path));
        Ok(mapped.map(|path| path.expect("a spec path").to_string()).collect())
    };
    // The targets and the expression of `prim`, which name the same paths.
    let read = |prim: &str| -> Result<Vec<String>> {
        let targets = target_names(&stage, &format!("{prim}/C.r"))?;
        let e = stage.attribute(format!("{prim}/C.e").as_str())?;
        assert_eq!(
            e.get::<sdf::PathExpression>()?.expect("a value").to_string(),
            targets.join(" ")
        );
        Ok(targets)
    };
    let root = prototype.to_string();

    let before = stage.edit_target_for_node(&sdf::path("/J/C")?, EditTargetArc::Reference)?;
    assert_eq!(map(&before)?, ["/A/C", "/J/C", child.as_str()]);
    assert_eq!(read("/I")?, ["/I/D", "/J/D"]);
    assert_eq!(read("/J")?, ["/J/D", "/J/D"]);
    assert_eq!(read(&root)?, [format!("{root}/D"), "/J/D".to_owned()]);

    stage.prim("/I")?.set_active(false)?;
    assert_eq!(stage.prim("/J")?.prototype()?, Some(prototype.clone()));
    let after = stage.edit_target_for_node(&sdf::path("/J/C")?, EditTargetArc::Reference)?;
    assert_eq!(map(&after)?, ["/I/C", "/A/C", child.as_str()]);
    assert_eq!(read("/J")?, ["/J/D", "/I/D"]);
    assert_eq!(read(&root)?, [format!("{root}/D"), "/I/D".to_owned()]);
    assert_eq!(map(&before)?, ["/A/C", "/J/C", child.as_str()]);
    Ok(())
}

/// An edit of a spec a nested prototype composes is reported at the spec's
/// own path and in the prototype, as C++ 26.08 reports it, and the reads made
/// before it follow.
#[test]
fn nested_prototype_notices() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "Leaf" {
    def "C" {
        int v = 1
        rel r = </Leaf/T>
    }
    def "T" {}
}
def "A" {
    def "N" (
        instanceable = true
        references = </Leaf>
    ) {}
}
def "I" (
    instanceable = true
    references = </A>
) {}
def "J" (
    instanceable = true
    references = </A>
) {}
"#,
    )?;
    let inner = stage.prim("/A/N")?.prototype()?.expect("an instance");
    let outer = stage.prim("/I")?.prototype()?.expect("an instance");
    let readers = [
        inner.to_string(),
        format!("{outer}/N"),
        "/I/N".to_owned(),
        "/J/N".to_owned(),
    ];
    for reader in &readers {
        assert_eq!(target_names(&stage, &format!("{reader}/C.r"))?, [format!("{reader}/T")]);
        assert_eq!(
            stage.attribute(format!("{reader}/C.v").as_str())?.get::<i32>()?,
            Some(1)
        );
    }

    let (notices, _sink) = capture_notices(&stage);
    let paths = |paths: &[sdf::Path]| {
        let mut paths: Vec<_> = paths.iter().map(ToString::to_string).collect();
        paths.sort();
        paths
    };
    let at = |tail: &str| {
        let mut paths = vec![format!("/Leaf/{tail}"), format!("{inner}/{tail}")];
        paths.sort();
        paths
    };

    stage.attribute("/Leaf/C.v")?.set(2)?;
    let seen = notices.take();
    assert_eq!(
        (paths(&seen.resynced), paths(&seen.changed_info_only)),
        (vec![], at("C.v"))
    );

    stage.relationship("/Leaf/C.r")?.set_targets(["/Leaf/C"])?;
    let seen = notices.take();
    assert_eq!(
        (paths(&seen.resynced), paths(&seen.changed_info_only)),
        (vec![], at("C.r"))
    );

    stage.define_prim("/Leaf/C/E")?;
    let seen = notices.take();
    assert_eq!(
        (paths(&seen.resynced), paths(&seen.changed_info_only)),
        (at("C/E"), vec![])
    );

    for reader in &readers {
        assert_eq!(target_names(&stage, &format!("{reader}/C.r"))?, [format!("{reader}/C")]);
        assert_eq!(
            stage.attribute(format!("{reader}/C.v").as_str())?.get::<i32>()?,
            Some(2)
        );
        assert!(stage.prim(format!("{reader}/C/E").as_str())?.is_valid()?, "{reader}");
    }
    Ok(())
}

/// A flattened prototype keeps the live prototype's name in its expressions,
/// where its targets take the flattened one's, as C++ 26.08 writes them.
#[test]
fn flatten_prototype_expressions() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" {
    def "C" {
        rel r = [</A/T>, </S>]
        pathExpression e = "/A/T /S"
        pathExpression e.timeSamples = {
            1: "/A/T",
        }
        int m = 1 (
            customData = {
                pathExpression p = "/A/T"
            }
        )
    }
    def "T" {}
}
def "S" {}
def "I" (
    instanceable = true
    references = </A>
) {}
"#,
    )?;
    let live = stage.prim("/I")?.prototype()?.expect("an instance");
    let flattened = stage.flatten()?;
    let field = |path: &str, field: &str| -> Result<vt::Value> {
        let attribute = flattened.attribute(path)?.expect("the flattened attribute");
        Ok(attribute.get::<vt::Value>(field).expect("the field"))
    };
    let text = |value: vt::Value| value.try_as_path_expression().expect("an expression").to_string();

    assert_eq!(
        text(field("/Flattened_Prototype_1/C.e", "default")?),
        format!("{live}/T /S")
    );
    let samples = field("/Flattened_Prototype_1/C.e", "timeSamples")?;
    let samples = samples.try_as_time_samples().expect("samples");
    assert_eq!(text(samples[0].1.clone()), format!("{live}/T"));
    let data = field("/Flattened_Prototype_1/C.m", "customData")?;
    let data = data.try_as_dictionary().expect("a dictionary");
    assert_eq!(text(data["p"].clone()), format!("{live}/T"));
    Ok(())
}

/// Where relocations nest, a target maps from the path its content was authored
/// at. A path that spells a relocation half way names nothing in the referenced
/// prim. The rows are what C++ 26.08 reads.
#[test]
fn nested_relocate_targets() -> Result<()> {
    let cases = [
        // Each relocation, then each target and what it reads as.
        (
            vec![("/K/Old", "/K/Deep/New"), ("/K/Deep/New/Child", "/K/Deep/New/R")],
            vec![
                ("/B/Old/Child", "/K/Deep/New/R"),
                ("/B/Deep/New/Child", ""),
                ("/B/Old", "/K/Deep/New"),
                ("/B/Old/Child/G", "/K/Deep/New/R/G"),
                ("/B/Deep/New/R", ""),
            ],
        ),
        (
            vec![("/K/Deep/Old", "/K/New"), ("/K/New/Child", "/K/New/R")],
            vec![
                ("/B/Deep/Old/Child", "/K/New/R"),
                ("/B/New/Child", ""),
                ("/B/Deep/Old", "/K/New"),
            ],
        ),
        (
            vec![
                ("/K/Old", "/K/P/A"),
                ("/K/P/A/C", "/K/P/A/D"),
                ("/K/P/A/D/E", "/K/P/A/D/F"),
            ],
            vec![
                ("/B/Old/C/E", "/K/P/A/D/F"),
                ("/B/P/A/D/E", ""),
                ("/B/Old/C", "/K/P/A/D"),
                ("/B/P/A/C", ""),
            ],
        ),
        (
            vec![("/K/Old", "/K/T"), ("/K/Else", "/K/T/X"), ("/K/T/X/Y", "/K/T/X/Z")],
            vec![
                ("/B/Else/Y", "/K/T/X/Z"),
                ("/B/Old/X/Y", ""),
                ("/B/T/X/Y", ""),
                ("/B/Else", "/K/T/X"),
            ],
        ),
        (
            vec![("/K/Old", "/K/New"), ("/K/New/Child", "/K/Out")],
            vec![
                ("/B/Old/Child/G", "/K/Out/G"),
                ("/B/New/Child", ""),
                ("/B/Old", "/K/New"),
            ],
        ),
        // Two that move each other's content, alone and beside one that has no
        // part in it.
        (
            vec![("/K/A/B", "/K/C"), ("/K/C/D", "/K/A")],
            vec![("/B/A/B/D/B", "/K/C")],
        ),
        (
            vec![("/K/A/B", "/K/C"), ("/K/C/D", "/K/A"), ("/U/Q", "/U/R")],
            vec![("/B/A/B/D/B", "/K/C")],
        ),
    ];
    for (relocates, targets) in cases {
        let relocates: Vec<_> = relocates.iter().map(|(from, to)| format!("<{from}>: <{to}>")).collect();
        let authored: Vec<_> = targets.iter().map(|(target, _)| format!("<{target}>")).collect();
        let text = format!(
            r#"#usda 1.0
(
    relocates = {{ {} }}
)
def "B" {{
    rel r = [{}]
    def "Deep" {{
        def "Old" {{
            def "Child" {{
            }}
        }}
    }}
    def "P" {{
    }}
    def "Else" {{
        def "Y" {{
        }}
    }}
    def "Old" {{
        def "Child" {{
        }}
        def "C" {{
            def "E" {{
            }}
        }}
    }}
}}
def "K" (
    references = </B>
) {{
}}
"#,
            relocates.join(", "),
            authored.join(", "),
        );
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &text)?;
        let read = stage.relationship("/K.r")?.targets()?;
        let read: Vec<_> = read.iter().map(ToString::to_string).collect();
        let expected: Vec<_> = targets
            .iter()
            .map(|(_, read)| *read)
            .filter(|read| !read.is_empty())
            .collect();
        assert_eq!(read, expected, "{relocates:?}");
    }
    Ok(())
}

/// A relocate that names no prim, or moves a root prim, is reported and
/// ignored, and the ones beside it apply. A relative path is one of the layer's
/// root, and the empty path where it climbs above it. The rows are what C++
/// 26.08 reads.
#[test]
fn malformed_relocates_ignored() -> Result<()> {
    let moved = ("/K/Good", "/K/Moved");
    let cases = [
        (vec![("", "/K/T"), ("/K/T/C", "/K/R"), moved], "/K/Moved", 1),
        (vec![("K/Good", "K/Moved")], "/K/Moved", 0),
        (vec![("/Gone", "")], "/K/Good", 1),
        (vec![("/K/Good.x", "/K/Moved"), moved], "/K/Moved", 1),
        (vec![("/K{a=b}Good", "/K/Moved"), moved], "/K/Moved", 1),
        (vec![("/K/Good", "/K{a=b}Moved")], "/K/Good", 1),
        (vec![("/", "/K/Moved"), moved], "/K/Moved", 1),
        (vec![("/K/Good", "/")], "/K/Good", 1),
        (vec![("/K/Good", ".foo")], "/K/Good", 1),
        (vec![("/K/Good", "/K.r[../.x]")], "/K/Good", 1),
        (vec![("../K/Good", "/K/Moved")], "/K/Good", 1),
        (vec![("../K/Good.x", "/K/Moved")], "/K/Good", 1),
        (vec![("/K/Good", "/Moved")], "/Moved", 0),
    ];
    for (relocates, target, errors) in cases {
        let dir = tempfile::tempdir()?;
        let stage = open_text(
            &dir,
            r#"#usda 1.0
def "B" {
    rel r = </B/Good>
    def "Good" {
    }
}
def "K" (
    references = </B>
) {
}
def "Gone" {
}
"#,
        )?;
        let path = |path: &str| match path {
            "" => sdf::Path::default(),
            path => sdf::path(path).expect("a path"),
        };
        let pairs = relocates.iter().map(|(from, to)| (path(from), path(to))).collect();
        stage.root_layer().edit(|e| e.set_relocates(pairs))?;
        assert_eq!(stage.relationship("/K.r")?.targets()?, [path(target)], "{relocates:?}");
        assert!(stage.prim("/Gone")?.is_valid()?, "{relocates:?}");
        assert_eq!(stage.prim("/K/Good")?.is_valid()?, target == "/K/Good", "{relocates:?}");
        let invalid =
            |error: &pcp::CompositionDiagnostic| matches!(error, pcp::CompositionDiagnostic::InvalidRelocate { .. });
        let reported = stage.composition_errors().into_iter().filter(invalid).count();
        assert_eq!(reported, errors, "{relocates:?}");
    }
    Ok(())
}

/// `/K` references `/B`, whose child `Good` has no spec of its own under `/K`.
const REFERENCED_CHILD: &str = r#"#usda 1.0
def "B" {
    def "Good" {
    }
}
def "K" (
    references = </B>
) {
}
"#;

/// A move of a prim that a relocate with relative paths brought to its place
/// moves the relocate's target. A relocate the move does not change stays as
/// authored.
#[test]
fn relative_relocate_moved() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, REFERENCED_CHILD)?;
    let ignored = (sdf::path("../K/Good")?, sdf::path("K/Other")?);
    let relocates = vec![ignored.clone(), (sdf::path("K/Good")?, sdf::path("K/Moved")?)];
    stage.root_layer().edit(|e| e.set_relocates(relocates))?;
    assert_eq!(child_names(&stage, "/K")?, ["Moved"]);

    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/K/Moved", "/K/Next")?;
    editor.apply()?;
    assert_eq!(child_names(&stage, "/K")?, ["Next"]);
    let expected = vec![ignored, (sdf::path("/K/Good")?, sdf::path("/K/Next")?)];
    assert_eq!(stage.root_layer().relocates()?, expected);
    Ok(())
}

/// A relocate target that climbs above the root is empty, which deletes the
/// source, as C++ 26.08 reads it.
#[test]
fn climbing_relocate_deletes() -> Result<()> {
    for target in ["../K/Moved", "../K/Good.x", "../K{v=s}"] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, REFERENCED_CHILD)?;
        let relocates = vec![(sdf::path("/K/Good")?, sdf::path(target)?)];
        stage.root_layer().edit(|e| e.set_relocates(relocates))?;
        assert!(child_names(&stage, "/K")?.is_empty(), "{target}");
        assert!(stage.composition_errors().is_empty(), "{target}");
    }
    Ok(())
}

/// A membership expression that climbs above the root of the class authoring it
/// stays as written, and matches nothing where the class is inherited.
#[test]
fn climbing_membership_unmatched() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
class "C" (
    prepend apiSchemas = ["CollectionAPI:c"]
) {
    pathExpression collection:c:membershipExpression = "../../X"
}
def "World" {
    def "X" {
    }
    def "A" {
        def "B" (
            inherits = </C>
        ) {
        }
    }
}
def "X" {
}
"#,
    )?;
    let collection = usd::CollectionAPI::from_prim_unchecked(stage.prim("/World/A/B")?, "c");
    assert_eq!(usd::complete_membership_expression(&collection)?.to_string(), "../../X");
    let query = collection.membership_query()?;
    for path in ["/X", "/World/X", "/World/A/B"] {
        assert!(!query.is_included(&sdf::path(path)?), "{path}");
    }
    Ok(())
}

/// An absolute target maps across an arc and matches a delete with its
/// bracketed path as authored, one with no absolute form included. The rows are
/// what C++ 26.08 reads.
#[test]
fn bracketed_target_composed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" {
    rel r = [</A.r[../../B].w>, </A.r[../.x].w>, </A/C>]
}
def "J" (
    references = </A>
) {
}
def "I" (
    references = </A>
) {
    delete rel r = </I.r[../.x].w>
}
"#,
    )?;
    let cases = [
        ("/A.r", vec!["/A.r[../../B].w", "/A.r[../.x].w", "/A/C"]),
        ("/J.r", vec!["/J.r[../../B].w", "/J.r[../.x].w", "/J/C"]),
        ("/I.r", vec!["/I.r[../../B].w", "/I/C"]),
    ];
    for (rel, expected) in cases {
        let targets = stage.relationship(rel)?.targets()?;
        let targets: Vec<_> = targets.iter().map(sdf::Path::as_str).collect();
        assert_eq!(targets, expected, "{rel}");
    }
    let (_, deleted) = stage.relationship("/I.r")?.compute_targets()?;
    assert_eq!(deleted, [sdf::path("/I.r[../.x].w")?]);
    Ok(())
}

/// An arc to a relocation's target reaches the prim the relocation brings
/// there, with no spec at the target itself (C++ `_EvalNodeRelocations`).
#[test]
fn relocation_target_specless() -> Result<()> {
    for arc in ["references", "payload", "inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        let body = format!(
            r#"
def "Base" {{
    def "Old" {{
        int v = 8
        def "K" {{}}
    }}
}}
def "A" (references = </Base>) {{}}
def "View" ({arc} = </Moved>) {{}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates("</A/Old>: </Moved>")))?;
        assert_eq!(stage.attribute("/View.v")?.get::<i32>()?, Some(8), "{arc}");
        assert_eq!(child_names(&stage, "/View")?, ["K"], "{arc}");
        assert!(stage.composition_errors().is_empty(), "{arc}");
    }
    Ok(())
}

/// An arc to a site that holds no spec still reaches a prim a relocation brings
/// beneath it. A reference or payload reports its target as unresolved, as in
/// C++ 26.08.
#[test]
fn relocation_beneath_specless() -> Result<()> {
    for (arc, errors) in [("references", 1), ("payload", 1), ("inherits", 0), ("specializes", 0)] {
        let dir = tempfile::tempdir()?;
        let body = format!(
            r#"
def "Base" {{
    def "Old" {{
        int v = 8
    }}
}}
def "A" (references = </Base>) {{}}
def "View" ({arc} = </Moved>) {{}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates("</A/Old>: </Moved/K>")))?;
        assert_eq!(child_names(&stage, "/View")?, ["K"], "{arc}");
        assert_eq!(stage.attribute("/View/K.v")?.get::<i32>()?, Some(8), "{arc}");
        assert_eq!(stage.composition_errors().len(), errors, "{arc}");
    }
    Ok(())
}

/// A prim that a relocation names and no layer has a spec for is a prim of the
/// stage with no opinions, by direct lookup and by traversal, and gives an arc
/// to its parent the same child (C++ 26.08).
#[test]
fn relocation_named_prims() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "A" {}
def "B" {}
def "View" (references = </B>) {}
def "Base" {
    def "Y" {
        int v = 1
    }
}
def "Shadow" (references = </Base>) {}
"#;
    let pairs = [
        "</A/X>: </B/K>",
        "</A/Y>: </A/W>",
        "</A/Q>: </B/Deep/Q>",
        "</Shadow/X>: </Shadow/Y>",
    ];
    let text = format!("{}{body}", relocates(&pairs.join(", ")));

    let looked_up = open_text(&dir, &text)?;
    for path in ["/B/K", "/View/K", "/Shadow/Y"] {
        let prim = looked_up.prim(path)?;
        assert!(prim.is_valid()?, "{path}");
        assert!(prim.is_active()?, "{path}");
        assert!(prim.is_loaded()?, "{path}");
        assert!(!prim.is_defined()?, "{path}");
        assert_eq!(prim.specifier()?, Some(sdf::Specifier::Over), "{path}");
        assert!(prim.prim_stack()?.is_empty(), "{path}");
        assert!(prim.child_names()?.is_empty(), "{path}");
    }
    assert_eq!(looked_up.attribute("/Shadow/Y.v")?.get::<i32>()?, None);
    for path in ["/A/X", "/A/W", "/B/Deep", "/B/Deep/Q", "/Shadow/X", "/B/K/None"] {
        let prim = looked_up.prim(path)?;
        assert!(!prim.is_valid()?, "{path}");
        assert_eq!(prim.specifier()?, None, "{path}");
    }

    let traversed = open_text(&dir, &text)?;
    let mut all = Vec::new();
    traversed.traverse(PrimPredicate::ALL, |path| all.push(path.to_string()))?;
    let expected = [
        "/A",
        "/B",
        "/B/K",
        "/View",
        "/View/K",
        "/Base",
        "/Base/Y",
        "/Shadow",
        "/Shadow/Y",
    ];
    assert_eq!(all, expected);
    let mut defined = Vec::new();
    traversed.traverse(PrimPredicate::DEFAULT, |path| defined.push(path.to_string()))?;
    assert_eq!(defined, ["/A", "/B", "/View", "/Base", "/Base/Y", "/Shadow"]);

    let mask = StagePopulationMask::new(["/View/K"])?;
    let root = dir.path().join("root.usda");
    let masked = Stage::builder().mask(mask).open(root.to_str().unwrap())?;
    assert!(masked.prim("/View/K")?.is_valid()?);
    assert!(!masked.prim("/B/K")?.is_valid()?);
    Ok(())
}

/// A relocation beneath an arc target that holds no spec makes the prim beneath
/// it an instance, before a spec stands at the target and after (C++ 26.08).
#[test]
fn relocated_instance_specless() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "D" {}
def "Lib" {
    def "X" (references = </D>) {}
}
def "Src" (references = </Lib>) {}
def "P" (references = </A>) {
    def "I" (instanceable = true) {
        over "C" {
            int v = 100
        }
    }
}
def "B" {
    int v = 1
}
def "Out" (references = [</P/I/C>, </B>]) {}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</Src/X>: </A/I>")))?;
    assert_eq!(stage.attribute("/Out.v")?.get::<i32>()?, Some(1));
    stage.override_prim("/A")?;
    assert_eq!(stage.attribute("/Out.v")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A relocation or deletion of a child of an arc target that holds no spec
/// takes the child of a weaker target too (C++ 26.08). Without the relocates
/// the child is back.
#[test]
fn relocation_out_of_specless() -> Result<()> {
    for arc in ["references", "payload"] {
        for pairs in ["</Missing/K>: </Else/K>", "</Missing/K>: <>"] {
            let dir = tempfile::tempdir()?;
            let body = format!(
                r#"
def "Else" {{}}
def "Weak" {{
    def "K" {{
        int v = 9
    }}
}}
def "View" ({arc} = [</Missing>, </Weak>]) {{}}
"#
            );
            let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
            let read = || -> Result<_> {
                Ok((
                    child_names(&stage, "/View")?,
                    stage.attribute("/View/K.v")?.get::<i32>()?,
                    stage.composition_errors().len(),
                ))
            };
            assert_eq!(read()?, (vec![], None, 1), "{arc} {pairs}");
            let root = sdf::Path::abs_root();
            let field = sdf::FieldKey::LayerRelocates.as_str();
            let mut authored = None;
            stage.root_layer().edit(|edit| {
                authored = edit.data().try_field(&root, field)?.map(Cow::into_owned);
                edit.data_mut().erase_field(&root, field);
                Ok(())
            })?;
            assert_eq!(read()?, (vec!["K".to_owned()], Some(9), 1), "{arc} {pairs}");
            stage.root_layer().edit(|edit| {
                edit.data_mut()
                    .set_field(&root, field, authored.expect("the relocates"));
                Ok(())
            })?;
            assert_eq!(read()?, (vec![], None, 1), "{arc} {pairs}");
        }
    }
    Ok(())
}

/// Instances that share a prototype read the same content whichever of them the
/// prototype comes from. A relocation out of an arc target that holds no spec
/// takes no child from an instance, as the target brings it nothing to share
/// (C++ 26.08).
#[test]
fn specless_relocation_shares() -> Result<()> {
    for arc in ["inherits", "specializes", "references", "payload"] {
        for pairs in ["</Missing/K>: </Else/K>", "</Missing/K>: <>"] {
            let dir = tempfile::tempdir()?;
            let body = format!(
                r#"
def "Else" {{}}
def "Weak" {{
    def "K" {{
        int v = 9
    }}
}}
def "A" (
    instanceable = true
    {arc} = [</Missing>, </Weak>]
) {{}}
def "B" (
    instanceable = true
    {arc} = </Weak>
) {{}}
"#
            );
            let text = format!("{}{body}", relocates(pairs));
            for order in [["/A", "/B"], ["/B", "/A"]] {
                let stage = open_text(&dir, &text)?;
                for prim in order {
                    assert_eq!(child_names(&stage, prim)?, ["K"], "{arc} {pairs} {prim}");
                    let v = stage.attribute(format!("{prim}/K.v"))?.get::<i32>()?;
                    assert_eq!(v, Some(9), "{arc} {pairs} {prim}");
                }
                let prototype = |prim| stage.prim(prim)?.prototype();
                assert_eq!(prototype("/A")?, prototype("/B")?);

                // A spec at the target makes it content of `/A` alone, and
                // resolves the arc.
                let unresolved = usize::from(matches!(arc, "references" | "payload"));
                assert_eq!(stage.composition_errors().len(), unresolved, "{arc} {pairs}");
                let (notices, _sink) = capture_notices(&stage);
                stage.override_prim("/Missing")?;
                assert!(child_names(&stage, "/A")?.is_empty(), "{arc} {pairs}");
                assert_eq!(stage.attribute("/A/K.v")?.get::<i32>()?, None, "{arc} {pairs}");
                assert_eq!(child_names(&stage, "/B")?, ["K"], "{arc} {pairs}");
                assert_eq!(stage.attribute("/B/K.v")?.get::<i32>()?, Some(9), "{arc} {pairs}");
                assert_ne!(prototype("/A")?, prototype("/B")?, "{arc} {pairs}");
                assert_eq!(stage.composition_errors().len(), 0, "{arc} {pairs}");
                let resynced = notices.borrow().resynced.clone();
                assert!(resynced.contains(&sdf::path("/A")?), "{arc} {pairs}: {resynced:?}");

                stage.root_layer().edit(|edit| {
                    edit.remove_spec(&sdf::path("/Missing")?)?;
                    Ok(())
                })?;
                for prim in order {
                    assert_eq!(child_names(&stage, prim)?, ["K"], "{arc} {pairs} {prim}");
                    let v = stage.attribute(format!("{prim}/K.v"))?.get::<i32>()?;
                    assert_eq!(v, Some(9), "{arc} {pairs} {prim}");
                }
                assert_eq!(prototype("/A")?, prototype("/B")?, "{arc} {pairs}");
                assert_eq!(stage.composition_errors().len(), unresolved, "{arc} {pairs}");
            }
        }
    }
    Ok(())
}

/// An instance is resynced by the first spec at an empty target, and by the
/// loss of the last, where only its child names were read (C++ 26.08).
#[test]
fn specless_target_resyncs_names() -> Result<()> {
    for arc in ["inherits", "specializes", "references", "payload"] {
        let dir = tempfile::tempdir()?;
        let body = format!(
            r#"
def "Weak" {{
    def "K" {{}}
}}
def "A" (
    instanceable = true
    {arc} = [</Missing>, </Weak>]
) {{}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates("</Missing/K>: <>")))?;
        assert_eq!(child_names(&stage, "/A")?, ["K"], "{arc}");
        let (notices, _sink) = capture_notices(&stage);
        stage.override_prim("/Missing")?;
        let resynced = notices.borrow().resynced.clone();
        assert!(resynced.contains(&sdf::path("/A")?), "{arc}: {resynced:?}");
        assert!(child_names(&stage, "/A")?.is_empty(), "{arc}");
        stage.root_layer().edit(|edit| {
            edit.remove_spec(&sdf::path("/Missing")?)?;
            Ok(())
        })?;
        let resynced = notices.borrow().resynced.clone();
        assert!(resynced.contains(&sdf::path("/A")?), "{arc}: {resynced:?}");
        assert_eq!(child_names(&stage, "/A")?, ["K"], "{arc}");
    }
    Ok(())
}

/// The selection of a variant set at a relocated prim comes from the paths that
/// stand for it across each arc. `/P2/T` does not stand for `/P1/T`, which the
/// relocation of `/P1/C/S` owns (C++ 26.08).
#[test]
fn variant_selection_owned_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("b.usda"),
        r#"#usda 1.0
def "P2" {
    over "C" (
        variants = { string v = "x" }
        prepend variantSets = "v"
    ) {
        variantSet "v" = {
            "x" {
                int val = 7
                def "K" {}
            }
        }
    }
    def "T" (inherits = </P2/C>) {}
}
"#,
    )?;
    let body = r#"
def "P0" (specializes = </P1>) {}
over "P1" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    def "C" (variants = { string v = "x" }) {}
    variantSet "v" = {
        "x" (references = @./b.usda@</P2>) {}
    }
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</P1/C/S>: </P1/T>")))?;
    for prim in ["/P1/T", "/P0/T"] {
        assert_eq!(child_names(&stage, prim)?, ["K"], "{prim}");
        assert_eq!(stage.attribute(format!("{prim}.val"))?.get::<i32>()?, Some(7), "{prim}");
    }
    Ok(())
}

/// A prim whose arc leads to a relocation's source takes nothing across it, the
/// ancestral variants of the source included (C++ 26.08).
#[test]
fn prohibited_source_variants() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "P0" (inherits = </P1>) {}
over "P1" (specializes = </P3/S>) {
    over "T" {
        over "S" (inherits = </P1/C/T>) {}
    }
}
def "P3" {
    def "S" {
        over "C" (
            variants = { string v = "x" }
            prepend variantSets = "v"
        ) {
            variantSet "v" = {
                "x" (inherits = </P3/T>) {}
            }
        }
    }
    def "T" {
        def "T" {
            int val = 7
            def "K" {}
        }
    }
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</P3/S/C>: </P3/T>")))?;
    for prim in ["/P1/T/S", "/P0/T/S"] {
        assert!(child_names(&stage, prim)?.is_empty(), "{prim}");
        assert_eq!(stage.attribute(format!("{prim}.val"))?.get::<i32>()?, None, "{prim}");
    }
    Ok(())
}

/// An arc to a relocated prim leaves an inert node, and what that prim
/// specializes is weaker than what a stronger arc specializes (C++ 26.08).
#[test]
fn prohibited_target_specializes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("a_b.usda"),
        r#"#usda 1.0
(
    relocates = {
        </P4/S>: </P4/T>
    }
)
def "P4" (
    specializes = </G>
)
{
    over "C" (
        specializes = </P4/S>
    )
    {
    }
}
class "G"
{
    def "S"
    {
        int val = 2
    }
}
"#,
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    relocates = {
        </P1/S>: </P1/C>
    }
)
over "P1" (
    variants = {
        string v = "x"
    }
    prepend variantSets = "v"
)
{
    variantSet "v" = {
        "x" (
            references = @./a_b.usda@</P4>
            specializes = </G>
        ) {
            def "C" (
                payload = @./a_b.usda@</P4>
            )
            {
            }
        }
    }
}
class "G"
{
    def "S"
    {
        int val = 1
    }
}
"#,
    )?;
    for prim in ["/P1/C", "/P1/C/C"] {
        assert_eq!(stage.attribute(format!("{prim}.val"))?.get::<i32>()?, Some(1), "{prim}");
    }
    Ok(())
}

/// A prim whose arc target is relocated away still depends on that target: what
/// a prim above it specializes comes through, and goes with that arc (C++
/// 26.08).
#[test]
fn prohibited_target_follows_edits() -> Result<()> {
    for arc in ["references", "payload", "inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        let body = format!(
            r#"
def "B" (specializes = </G>) {{}}
class "G" {{
    def "S" {{
        int v = 7
        def "K" {{}}
    }}
}}
def "View" ({arc} = </B/S>) {{}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates("</B/S>: </B/T>")))?;
        let read = || -> Result<(Option<i32>, Vec<String>)> {
            Ok((stage.attribute("/View.v")?.get::<i32>()?, child_names(&stage, "/View")?))
        };
        let there = (Some(7), vec!["K".to_owned()]);
        assert_eq!(read()?, there, "{arc}");
        let (notices, _sink) = capture_notices(&stage);
        for (target, expected) in [(None, (None, Vec::new())), (Some("/G"), there)] {
            stage.root_layer().edit(|edit| {
                let mut prim = edit.prim_mut("/B")?.expect("a spec at /B");
                let targets: Vec<sdf::Path> = target.into_iter().map(sdf::path).collect::<Result<_, _>>()?;
                prim.set(sdf::FieldKey::Specializes, sdf::PathListOp::explicit(targets));
                Ok(())
            })?;
            assert_eq!(read()?, expected, "{arc}: {target:?}");
            let resynced = notices.borrow().resynced.clone();
            assert!(resynced.contains(&sdf::path("/View")?), "{arc}: {resynced:?}");
        }
    }
    Ok(())
}

/// A reference or payload to a relocated-away prim that composes nothing is
/// reported as prohibited and as unresolved (C++ 26.08).
#[test]
fn prohibited_target_unresolved() -> Result<()> {
    for arc in ["references", "payload"] {
        let dir = tempfile::tempdir()?;
        let body = format!("\ndef \"B\" {{}}\ndef \"View\" ({arc} = </B/S>) {{}}\n");
        let stage = open_text(&dir, &format!("{}{body}", relocates("</B/S>: </B/T>")))?;
        assert!(child_names(&stage, "/View")?.is_empty());
        let errors = stage.composition_errors();
        assert_eq!((prohibited_sources(&stage), errors.len()), (1, 2), "{arc}: {errors:?}");
        let unresolved =
            |e: &pcp::CompositionDiagnostic| matches!(e, pcp::CompositionDiagnostic::UnresolvedPrimPath { .. });
        assert!(errors.iter().any(unresolved), "{arc}: {errors:?}");
    }
    Ok(())
}

/// A relocation from a prim that is itself relocated away is reported, and
/// still brings in what a variant above it holds there (C++ 26.08).
#[test]
fn prohibited_source_keeps_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let asset = format!("{}\ndef \"P2\" {{}}\n", relocates("</P2/T>: </P2/S/C>"));
    fs::write(dir.path().join("a_b.usda"), asset)?;
    let body = r#"
def "P0" (
    payload = @./a_b.usda@</P2>
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "T" {
                int val = 7
            }
        }
    }
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</P0/T>: </P0/C>")))?;
    assert_eq!(stage.attribute("/P0/C.val")?.get::<i32>()?, Some(7));
    assert_eq!(prohibited_sources(&stage), 1);
    Ok(())
}

/// A relocation source that an instance above keeps out of the target does not
/// prohibit the relocation (C++ 26.08).
#[test]
fn unshared_source_not_prohibited() -> Result<()> {
    for (instanceable, value, count) in [(true, Some(7), 0), (false, None, 1)] {
        let dir = tempfile::tempdir()?;
        let body = format!(
            r#"
def "Lib" {{
    def "S" {{
        int v = 7
        def "K" {{}}
    }}
}}
def "Nested" {{
    def "A" {{}}
}}
def "Parent" (references = </Nested>) {{
    def "A" (
        instanceable = {instanceable}
        references = </Lib>
    ) {{}}
}}
def "Dst" {{
    def "T" {{}}
}}
"#
        );
        let pairs = relocates("</Nested/A/S>: </Nested/A/X>, </Parent/A/S>: </Dst/T>");
        let stage = open_text(&dir, &format!("{pairs}{body}"))?;
        assert_eq!(stage.attribute("/Dst/T.v")?.get::<i32>()?, value, "{instanceable}");
        assert_eq!(prohibited_sources(&stage), count, "{instanceable}");
    }
    Ok(())
}

/// A prim that reads a relocation's source keeps what a variant above the
/// source holds there (C++ `_ElidePrimIndexIfProhibited`).
#[test]
fn relocated_source_keeps_variant() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Reader" (
    inherits = </Host/C>
) {}
def "Host" (
    prepend variantSets = "v"
    variants = {
        string v = "x"
    }
)
{
    variantSet "v" = {
        "x" {
            def "C"
            {
                int val = 1
            }
        }
    }
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</Host/C>: </Host/S>")))?;
    assert_eq!(stage.attribute("/Reader.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A prim that reads a relocation's source keeps what a prim above it
/// specializes there.
#[test]
fn relocated_source_keeps_specialize() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Reader"
{
    def "T" (
        references = </Mid>
    ) {}
}
over "Mid" (
    inherits = </Gone/T>
    specializes = </Weak>
) {}
over "Weak"
{
    over "S" {}
}
"#;
    let pairs = "</Mid/C/S>: </Mid/S/C>, </Gone/T>: </Gone/S/C>";
    let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
    assert_eq!(child_names(&stage, "/Reader/T/S")?, ["C"]);
    Ok(())
}

/// The selection a relocated prim's descendant authors for its own set is found
/// where an instance in a variant above it reads the same set's path.
#[test]
fn relocated_ancestor_selection() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
def "Asset" (
    prepend variantSets = "v"
    variants = {
        string v = "x"
    }
)
{
    def "S"
    {
        over "T" (
            prepend variantSets = "v"
            variants = {
                string v = "x"
            }
        )
        {
            variantSet "v" = {
                "x" {
                    int val = 1
                }
            }
        }
    }
    variantSet "v" = {
        "x" (
            references = </Shared/S>
        ) {}
    }
}
def "Shared"
{
    def "S" (
        instanceable = true
    ) {}
}
"#,
    )?;
    let body = "def \"Prim\" (payload = @./asset.usda@</Asset>) {}\n";
    let stage = open_text(&dir, &format!("{}{body}", relocates("</Prim/C/S>: </Prim/S>")))?;
    assert_eq!(stage.attribute("/Prim/S/T.val")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A variant selection is searched only at the paths that stand for the prim
/// across each arc (C++ `PcpMapFunction::MapTargetToSource`): a path another
/// part of an arc's map claims leads to no selection.
#[test]
fn selection_skips_owned_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let selects = r#"variants = { string v = "x" }"#;
    for (at_prim, at_class) in [(selects, ""), ("", selects)] {
        let stage = open_text(
            &dir,
            &format!(
                r#"#usda 1.0
def "P1" (
    prepend variantSets = "v"
    variants = {{ string v = "x" }}
)
{{
    variantSet "v" = {{
        "x" {{
            def "T" (
                specializes = </P3/C>
                {at_prim}
            ) {{}}
        }}
    }}
}}
over "P3" (
    prepend variantSets = "v"
    variants = {{ string v = "x" }}
)
{{
    over "S"
    {{
        def "T" (
            prepend variantSets = "v"
            variants = {{ string v = "x" }}
        )
        {{
            variantSet "v" = {{
                "x" (
                    inherits = </P3/C/T>
                ) {{}}
            }}
        }}
    }}
    def "T" (
        prepend variantSets = "v"
    )
    {{
        variantSet "v" = {{
            "x" {{
                def "T" (
                    specializes = </P3/S>
                ) {{}}
            }}
        }}
    }}
    variantSet "v" = {{
        "x" {{
            over "C" (
                prepend variantSets = "v"
                {at_class}
            )
            {{
                variantSet "v" = {{
                    "x" (
                        inherits = </P3/T>
                    ) {{}}
                }}
            }}
        }}
    }}
}}
"#
            ),
        )?;
        assert!(child_names(&stage, "/P1/T/T/T")?.is_empty(), "{at_prim:?} {at_class:?}");
    }
    Ok(())
}

/// An edit of what a relocation's source brings in through a variant above it
/// reaches the prims that read the source by an arc of their own, as well as
/// the relocated prim.
#[test]
fn relocated_source_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Host" (
    prepend variantSets = "v"
    variants = {
        string v = "x"
    }
)
{
    def "T" (
        inherits = </Host/S>
    ) {}
    variantSet "v" = {
        "x" {
            def "S" (
                references = </Lib>
            ) {}
        }
    }
}
def "Reader" (
    references = </Host/S>
) {}
def "Lib"
{
    def "K"
    {
        int val = 1
    }
    def "Q" {}
}
"#;
    for (nested, moved) in [
        ("", "/Host/C/K"),
        (", </Host/C/K>: </Host/C/J>", "/Host/C/J"),
        (", </Host/C/K>: </Host/J>", "/Host/J"),
        (", </Host/C/K>: </Host/C/R>, </Host/C/Q>: </Host/C/J>", "/Host/C/R"),
    ] {
        let pairs = format!("</Host/S>: </Host/C>{nested}");
        let stage = open_text(&dir, &format!("{}{body}", relocates(&pairs)))?;
        let prims = ["/Reader/K", "/Host/T/K", moved];
        for prim in prims {
            assert_eq!(
                stage.attribute(format!("{prim}.val"))?.get::<i32>()?,
                Some(1),
                "{prim} {nested}"
            );
        }
        let (notices, _sink) = capture_notices(&stage);
        stage.remove_prim("/Lib/K")?;
        let resynced = notices.borrow().resynced.clone();
        assert_eq!(
            resynced,
            paths(&[moved, "/Host/T/K", "/Lib/K", "/Reader/K"]),
            "{nested}"
        );
        for prim in prims {
            assert!(stage.prim(prim)?.prim_stack()?.is_empty(), "{prim} {nested}");
        }
    }
    Ok(())
}

/// An edit of what a prim above a relocation's source brings to it reaches the
/// prim that reads the source by an arc of its own.
#[test]
fn relocated_source_ancestor_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let variant = r#"def "Host" (
    prepend variantSets = "v"
    variants = {
        string v = "x"
    }
)
{
    variantSet "v" = {
        "x" (
            references = </Lib>
        ) {}
    }
}
"#;
    let scenes = [variant, "def \"Host\" (specializes = </Lib>) {}\n"];
    for host in scenes {
        let body = format!(
            r#"
{host}
def "Reader" (
    references = </Host/S>
) {{}}
def "Lib"
{{
    def "S"
    {{
        def "K"
        {{
            int val = 1
        }}
    }}
}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates("</Host/S>: </Host/C>")))?;
        let prims = ["/Host/C/K", "/Reader/K"];
        for prim in prims {
            assert_eq!(
                stage.attribute(format!("{prim}.val"))?.get::<i32>()?,
                Some(1),
                "{prim} {host}"
            );
        }
        let (notices, _sink) = capture_notices(&stage);
        stage.remove_prim("/Lib/S/K")?;
        let resynced = notices.borrow().resynced.clone();
        assert_eq!(resynced, paths(&["/Host/C/K", "/Lib/S/K", "/Reader/K"]), "{host}");
        for prim in prims {
            assert!(stage.prim(prim)?.prim_stack()?.is_empty(), "{prim} {host}");
        }
    }
    Ok(())
}

/// A child added to a class reaches the prim that specializes it through other
/// prims, whatever the relocations of those do with the child's name.
#[test]
fn relocated_class_child_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for (pairs, arc) in [
        ("</Host/S>: </Host/N>, </Lib/S/C>: </Lib/T>", "specializes = </Host/S>"),
        ("</Lib/S/T>: </Lib/S/C>", "references = </Lib/S>"),
    ] {
        let body = format!(
            r#"
def "Reader" (
    {arc}
) {{}}
def "Host" (
    references = </Lib>
) {{}}
def "Lib" (
    specializes = </Class>
) {{}}
class "Class"
{{
    def "S" {{}}
}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
        assert!(child_names(&stage, "/Reader")?.is_empty(), "{pairs}");
        let (notices, _sink) = capture_notices(&stage);
        stage.define_prim("/Class/S/C")?;
        assert_eq!(child_names(&stage, "/Reader")?, ["C"], "{pairs}");
        let resynced = notices.borrow().resynced.clone();
        assert!(resynced.contains(&sdf::path("/Reader/C")?), "{pairs}: {resynced:?}");
    }
    Ok(())
}

/// An instance's relocations move nothing that an arc in its variant brings, so
/// an edit there reaches the child at its own name.
#[test]
fn instance_variant_relocation_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for arc in ["references", "inherits", "specializes"] {
        let scene = format!(
            r#"{}def "Inst" (
    instanceable = true
    prepend variantSets = "v"
    variants = {{
        string v = "x"
    }}
)
{{
    variantSet "v" = {{
        "x" (
            {arc} = </Lib>
        ) {{
        }}
    }}
}}
def "Lib"
{{
    def "S"
    {{
    }}
    def "T"
    {{
    }}
}}
"#,
            relocates("</Inst/S>: </Inst/N>")
        );
        let stage = open_text(&dir, &scene)?;
        assert_eq!(child_names(&stage, "/Inst")?, ["S", "T"], "{arc}");
        assert!(child_names(&stage, "/Inst/S")?.is_empty(), "{arc}");
        stage.override_prim("/Lib/S/C")?;
        assert_eq!(child_names(&stage, "/Inst/S")?, ["C"], "{arc}");
        stage.remove_prim("/Lib/S")?;
        assert_eq!(child_names(&stage, "/Inst")?, ["T"], "{arc}");
        assert!(stage.prim("/Inst/S")?.prim_stack()?.is_empty(), "{arc}");
    }
    Ok(())
}

/// A prim that takes a class which specializes another, in a variant or through
/// another arc, depends on the first class's site even where the graph holds
/// only inert nodes there. C++ 26.08 keeps the value.
#[test]
fn inert_specialize_source_removed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let in_variant = |name: &str| {
        format!(
            r#"def "{name}" (
    prepend variantSets = "v"
    variants = {{
        string v = "x"
    }}
)
{{
    variantSet "v" = {{
        "x" (
            specializes = </Mid/T>
        ) {{
        }}
    }}
}}
"#
        )
    };
    let host = r#"def "Host" (
    specializes = </Mid/T>
) {}
"#;
    let through = |arc: &str, host: &str| format!("def \"Reader\" (\n    {arc} = </Host>\n) {{}}\n{host}");
    let readers = [
        in_variant("Reader"),
        through("references", host),
        through("inherits", host),
        through("specializes", host),
        through("references", &in_variant("Host")),
    ];
    for reader in readers {
        let scene = format!(
            r#"{}{reader}over "Mid" (
    specializes = </Lib>
)
{{
}}
def "Lib"
{{
    def "T"
    {{
        int val = 4
    }}
}}
"#,
            relocates("</Mid/T>: </Mid/S>")
        );
        let stage = open_text(&dir, &scene)?;
        assert_eq!(stage.attribute("/Reader.val")?.get::<i32>()?, Some(4), "{reader}");
        let (notices, _sink) = capture_notices(&stage);
        stage.remove_prim("/Mid")?;
        assert!(notices.borrow().resynced.contains(&sdf::path("/Reader")?), "{reader}");
        assert_eq!(stage.attribute("/Reader.val")?.get::<i32>()?, None, "{reader}");
    }
    Ok(())
}

/// An instance of `/Host/S`, which holds no spec and takes its content, the
/// `instanceable` opinion included, from `/Lib/S`.
const INSTANCE_OF_HOST: &str = r#"
def "Inst" (
    references = </Host/S>
) {}
over "Host" (
    references = </Lib>
) {}
over "Lib"
{
    over "S" (
        instanceable = true
    )
    {
        def "C"
        {
            int val = 1
        }
    }
}
"#;

/// The relocations of a prim that brings an instance nothing to share do not
/// apply to the instance's children, and an edit reaches those where they
/// stand.
#[test]
fn instance_relocation_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for pairs in [
        "</Host/A/B>: </Host/S/C>",
        "</Host/S/C>: </Host/S/D>",
        "</Host/S/C>: </Host/D>",
        "</Inst/A>: </Inst/C>",
        "</Inst/C>: </Inst/D>",
    ] {
        let stage = open_text(&dir, &format!("{}{INSTANCE_OF_HOST}", relocates(pairs)))?;
        assert!(stage.prim("/Inst")?.is_instance()?, "{pairs}");
        assert_eq!(stage.attribute("/Inst/C.val")?.get::<i32>()?, Some(1), "{pairs}");
        stage.remove_prim("/Lib/S/C")?;
        assert_eq!(stage.attribute("/Inst/C.val")?.get::<i32>()?, None, "{pairs}");
        assert!(child_names(&stage, "/Inst")?.is_empty(), "{pairs}");
    }
    Ok(())
}

/// A spec added at the prim an instance references, or one that makes the prim
/// no instance, makes the relocations apply to its children, and a later edit
/// reaches those where they moved.
#[test]
fn instance_relocation_takes_effect() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for (pairs, instanceable) in [
        ("</Host/S/C>: </Host/S/D>", true),
        ("</Host/S/C>: </Host/S/D>", false),
        ("</Inst/C>: </Inst/D>", false),
    ] {
        let stage = open_text(&dir, &format!("{}{INSTANCE_OF_HOST}", relocates(pairs)))?;
        assert_eq!(child_names(&stage, "/Inst")?, ["C"], "{pairs}");
        stage.root_layer().edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Host/S", sdf::Specifier::Over, "")?;
            Ok(())
        })?;
        if !instanceable {
            stage.prim("/Host/S")?.set_instanceable(false)?;
        }
        assert_eq!(child_names(&stage, "/Inst")?, ["D"], "{pairs} {instanceable}");
        assert_eq!(
            stage.attribute("/Inst/D.val")?.get::<i32>()?,
            Some(1),
            "{pairs} {instanceable}"
        );
        stage.remove_prim("/Lib/S/C")?;
        assert_eq!(
            stage.attribute("/Inst/D.val")?.get::<i32>()?,
            None,
            "{pairs} {instanceable}"
        );
        assert!(child_names(&stage, "/Inst")?.is_empty(), "{pairs} {instanceable}");
    }
    Ok(())
}

/// An inert node, or one an instance silences, evaluates no relocation for the
/// prim's children. An edit reaches a child those would move at its own name.
#[test]
fn silenced_relocation_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let instance = r#"
over "Reader" (
    specializes = </Class>
) {}
def "Class" (
    instanceable = true
) {}
"#;
    let inert = r#"
over "Reader" (
    inherits = </Mid>
    instanceable = true
) {}
over "Mid" (
    instanceable = true
)
{
    over "S" (
        specializes = </Class>
    ) {}
}
over "Class"
{
    over "C" {}
}
"#;
    let moved = r#"
def "World" (
    references = </Asset>
) {}
def "Asset"
{
    def "X" (
        instanceable = true
    )
    {
        def "C" {}
    }
}
"#;
    for (body, pairs, class, reader, resynced) in [
        (instance, "</Reader/S>: </Reader/C>", "/Class", "/Reader", "/Reader/C"),
        (
            inert,
            "</Reader/S/C>: </Reader/S/T>",
            "/Class/C",
            "/Reader/S/C",
            "/__Prototype_1/S/C/C",
        ),
        (
            moved,
            "</World/X>: </World/Y>, </World/Y/C>: </World/Y/T>",
            "/Asset/X/C",
            "/World/Y/C",
            "/__Prototype_1/C/C",
        ),
    ] {
        let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
        assert!(child_names(&stage, reader)?.is_empty(), "{pairs}");
        let (notices, _sink) = capture_notices(&stage);
        stage.override_prim(format!("{class}/C"))?;
        assert!(notices.borrow().resynced.contains(&sdf::path(resynced)?), "{pairs}");
        assert_eq!(child_names(&stage, reader)?, ["C"], "{pairs}");
    }
    Ok(())
}

/// An edit reaches a prim an arc within an instance brings, at the path a
/// relocation of what the instance shares moved it to.
#[test]
fn shared_relocation_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Reader" (
    references = </Mid>
    instanceable = true
) {}
def "Mid" (
    references = </Class>
) {}
def "Class"
{
    def "S" (
        references = </Other>
    ) {}
}
def "Other" {}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</Mid/S/C>: </Mid/S/L>")))?;
    assert!(child_names(&stage, "/Reader/S")?.is_empty());
    let (notices, _sink) = capture_notices(&stage);
    stage.define_prim("/Other/C")?;
    assert!(notices.borrow().resynced.contains(&sdf::path("/__Prototype_1/S/L")?));
    assert_eq!(child_names(&stage, "/Reader/S")?, ["L"]);
    Ok(())
}

/// An edit reaches a prim that reads the target of a relocation through an
/// implied class.
#[test]
fn implied_relocation_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Reader" (
    specializes = </Class>
) {}
over "Class"
{
    over "S" (
        inherits = </Class/C>
    ) {}
    over "T" (
        references = </Class/S>
    ) {}
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</Reader/T>: </Reader/C/S>")))?;
    assert!(child_names(&stage, "/Reader/S/S")?.is_empty());
    let (notices, _sink) = capture_notices(&stage);
    stage.override_prim("/Class/S/N")?;
    assert!(notices.borrow().resynced.contains(&sdf::path("/Reader/S/S/N")?));
    assert_eq!(child_names(&stage, "/Reader/S/S")?, ["N"]);
    Ok(())
}

/// An edit reaches a prim through a specialize implied to the source a
/// relocation moved it from.
#[test]
fn relocated_specialize_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Reader" (
    references = </Mid>
)
{
    over "T"
    {
        def "K" {}
    }
}
def "Mid" (
    specializes = </Base>
) {}
def "Base" (
    inherits = </Class>
) {}
over "Class"
{
    def "C"
    {
        def "S" (
            specializes = </Class/T>
        ) {}
    }
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</Mid/S>: </Mid/C/S>")))?;
    assert_eq!(child_names(&stage, "/Reader/C/S")?, ["K"]);
    let (notices, _sink) = capture_notices(&stage);
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/Reader/T/N", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    assert!(notices.borrow().resynced.contains(&sdf::path("/Reader/C/S/N")?));
    assert_eq!(child_names(&stage, "/Reader/C/S")?, ["K", "N"]);
    stage.remove_prim("/Reader/T/K")?;
    assert!(notices.borrow().resynced.contains(&sdf::path("/Reader/C/S/K")?));
    assert_eq!(child_names(&stage, "/Reader/C/S")?, ["N"]);
    assert!(stage.prim("/Reader/C/S/K")?.prim_stack()?.is_empty());
    Ok(())
}

/// An edit reaches a prim that reads a path between two relocations, moved
/// there by the first and away by the second.
#[test]
fn relocated_middle_edit() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "Host" (
    specializes = </Lib>
) {}
def "Reader" (
    references = </Host/C/K>
) {}
def "Lib"
{
    def "S"
    {
        def "K"
        {
            def "X"
            {
                int val = 1
            }
        }
    }
}
"#;
    let pairs = "</Host/S>: </Host/C>, </Host/C/K>: </Host/C/J>";
    let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
    let prims = ["/Host/C/J/X", "/Reader/X"];
    for prim in prims {
        assert_eq!(stage.attribute(format!("{prim}.val"))?.get::<i32>()?, Some(1), "{prim}");
    }
    let (notices, _sink) = capture_notices(&stage);
    stage.remove_prim("/Lib/S/K/X")?;
    let resynced = notices.borrow().resynced.clone();
    assert_eq!(resynced, paths(&["/Host/C/J/X", "/Lib/S/K/X", "/Reader/X"]));
    for prim in prims {
        assert!(stage.prim(prim)?.prim_stack()?.is_empty(), "{prim}");
    }
    Ok(())
}

/// The last spec a reference resolves through can belong to an arc beneath its
/// target. Its removal reports the reference as unresolved, and its return
/// clears the error.
#[test]
fn nested_loss_unresolves() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for arc in ["references", "payload"] {
        let stage = open_text(
            &dir,
            &format!(
                "#usda 1.0\ndef \"A\" ({arc} = </B/C>) {{}}\ndef \"B\" (inherits = </M>) {{}}\n\
                 class \"M\" {{\n    over \"C\" {{}}\n}}\n"
            ),
        )?;
        let errors = || -> Result<usize> {
            stage.prim("/A")?.has_composition_arc()?;
            Ok(stage.composition_errors().len())
        };
        assert_eq!(errors()?, 0, "{arc}");
        stage.remove_prim("/M/C")?;
        assert_eq!(errors()?, 1, "{arc}: {:?}", stage.composition_errors());
        stage.override_prim("/M/C")?;
        assert_eq!(errors()?, 0, "{arc}");
    }
    Ok(())
}

/// A prim first read after an edit empties a node of its cached parent composes
/// as on a stage opened on the edited layers. C++ 26.08 reads nothing there on
/// the stage the edit reached.
#[test]
fn ancestral_loss_reaches_children() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
def "B"
{
    over "X" {}
}
def "A" (
    references = </B>
)
{
    def "X"
    {
        def "P" (
            inherits = </B/X/P>
        ) {}
    }
}
"#,
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "View" (
    references = @./asset.usda@</A>
) {}
class "B"
{
    class "X"
    {
        class "P"
        {
            int v = 7
        }
    }
}
"#,
    )?;
    assert!(stage.prim("/View/X")?.has_composition_arc()?);
    stage.edit_layer(&identifier_by_leaf(&stage, "asset.usda"), |e| {
        e.remove_spec(&sdf::path("/B/X")?)?;
        Ok(())
    })?;
    let v = stage.prim("/View/X/P")?.attribute("v").get::<i32>()?;
    assert_eq!(v, Some(7));
    Ok(())
}

/// A parent spec authored again restores what its unlisted child contributes to
/// a cached prim.
#[test]
fn unlisted_child_reaches_cached() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("s.usda"),
        "#usda 1.0\ndef \"S\" { over \"P\" { over \"C\" { custom int x = 1 } } }\n",
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"W\" (references = @./s.usda@</S>) { def \"P\" { def \"C\" {} } }\n",
    )?;
    assert_eq!(stage.attribute("/W/P/C.x")?.get::<i32>()?, Some(1));
    let (layer, parent) = (identifier_by_leaf(&stage, "s.usda"), sdf::path("/S/P")?);
    stage.edit_layer(&layer, |edit| {
        edit.data_mut().erase_spec(&parent);
        Ok(())
    })?;
    assert_eq!(stage.attribute("/W/P/C.x")?.get::<i32>()?, None);
    stage.edit_layer(&layer, |edit| {
        sdf::PrimSpec::new(edit.data_mut(), parent.clone(), sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    assert_eq!(stage.attribute("/W/P/C.x")?.get::<i32>()?, Some(1));
    Ok(())
}

/// A `/P` that specializes its class beneath `D`, where the variant that fills
/// the class is selected by the first of `/E` and `/B` to hold a `D`.
const SELECTED_BENEATH: &str = r#"#usda 1.0
def "P" (
    references = [@./e.usda@</E>, @./b.usda@</B>]
    prepend variantSets = "v"
)
{
    def "C" {}
    def "D"
    {
        def "X" (
            specializes = </P/C>
        )
        {
            def "G" {}
        }
    }
    variantSet "v" = {
        "x" { over "C" { def "KX" {} } }
        "y" { over "C" { def "KY" {} } }
    }
}
"#;

/// The layers [`SELECTED_BENEATH`] references, `/E` holding a `D` where
/// `filled`.
fn selecting_layers(filled: bool) -> [(&'static str, String); 2] {
    let e = if filled { "over \"D\" {}" } else { "" };
    [
        (
            "e.usda",
            format!("#usda 1.0\ndef \"E\" (variants = {{ string v = \"x\" }}) {{ {e} }}\n"),
        ),
        (
            "b.usda",
            "#usda 1.0\ndef \"B\" (variants = { string v = \"y\" }) { over \"D\" {} }\n".to_owned(),
        ),
    ]
}

/// A spec that comes or goes above cached prims recomposes those it changes,
/// and names them. Each scene reads as one opened on the edited layers.
#[test]
fn parent_nodes_reach_cached() -> Result<()> {
    /// One edit: the specs it adds, or removes, as `(layer, path)`.
    type Step = (bool, &'static [(&'static str, &'static str)]);
    struct Case {
        name: &'static str,
        root: &'static str,
        layers: Vec<(&'static str, String)>,
        steps: &'static [Step],
        /// The prim that changes.
        prim: &'static str,
        /// The subtrees the last edit resyncs.
        subtrees: &'static [&'static str],
    }
    let text = |body: &str| format!("#usda 1.0\n{body}\n");
    let shared = |filled: &str| {
        let own = "(\n    subLayers = [@./s.usda@]\n)\n";
        vec![
            ("a.usda", text(&format!("{own}def \"M\" {{}}"))),
            (
                "b.usda",
                text(&format!("{own}def \"M\" {{ over \"P\" {{ {filled} }} }}")),
            ),
            ("s.usda", text("over \"M\" {}")),
        ]
    };
    let two_references =
        "#usda 1.0\ndef \"W\" (references = [@./a.usda@</M>, @./b.usda@</M>]) { def \"P\" { def \"C\" {} } }\n";
    let cases = [
        Case {
            name: "a class beneath a lost node",
            root: "#usda 1.0\ndef \"View\" (references = @./asset.usda@</A>) {}\nclass \"B\" { class \"X\" { class \"P\" { int v = 7 } } }\n",
            layers: vec![(
                "asset.usda",
                text(
                    "def \"B\" { over \"X\" {} }\ndef \"A\" (references = </B>) { def \"X\" { def \"P\" (inherits = </B/X/P>) {} } }",
                ),
            )],
            steps: &[(false, &[("asset.usda", "/B/X")])],
            prim: "/View/X/P",
            subtrees: &["/View/X/P"],
        },
        Case {
            name: "a selection gained",
            root: SELECTED_BENEATH,
            layers: selecting_layers(false).into(),
            steps: &[(true, &[("e.usda", "/E/D")])],
            prim: "/P/D/X",
            subtrees: &["/P/D/X"],
        },
        Case {
            name: "a selection lost",
            root: SELECTED_BENEATH,
            layers: selecting_layers(true).into(),
            steps: &[(false, &[("e.usda", "/E/D")])],
            prim: "/P/D/X",
            subtrees: &["/P/D/X"],
        },
        Case {
            name: "a selection gained with an edit beneath",
            root: SELECTED_BENEATH,
            layers: selecting_layers(false).into(),
            steps: &[(
                true,
                &[("e.usda", "/E/D"), ("b.usda", "/B/D/X"), ("b.usda", "/B/D/X/G")],
            )],
            prim: "/P/D/X",
            subtrees: &["/P/D/X"],
        },
        Case {
            name: "a selection gained with an edit of the last prim",
            root: SELECTED_BENEATH,
            layers: selecting_layers(false).into(),
            steps: &[(true, &[("e.usda", "/E/D"), ("b.usda", "/B/D/X/G")])],
            prim: "/P/D/X",
            subtrees: &["/P/D/X"],
        },
        Case {
            name: "a selection lost with an edit beneath",
            root: SELECTED_BENEATH,
            layers: {
                let [e, (leaf, b)] = selecting_layers(true);
                vec![
                    e,
                    (
                        leaf,
                        b.replace("over \"D\" {}", "over \"D\" { over \"X\" { over \"G\" {} } }"),
                    ),
                ]
            },
            steps: &[(false, &[("e.usda", "/E/D"), ("b.usda", "/B/D/X")])],
            prim: "/P/D/X",
            subtrees: &["/P/D/X"],
        },
        Case {
            name: "a sublayer of two references",
            root: two_references,
            layers: shared("over \"C\" { def \"K\" {} }"),
            steps: &[(true, &[("s.usda", "/M/P")]), (true, &[("s.usda", "/M/P/C")])],
            prim: "/W/P/C",
            subtrees: &[],
        },
        Case {
            name: "a specialized source filled beneath",
            root: "#usda 1.0\n(\n    subLayers = [@./s.usda@]\n)\n",
            layers: vec![
                (
                    "s.usda",
                    text("def \"O\" (payload = @./m.usda@</P2>) {}\ndef \"P0\" { class \"K\" { def \"C\" {} } }"),
                ),
                (
                    "m.usda",
                    text(
                        r#"def "P0" { def "C" { def "C" {} } }
def "P1" (specializes = </P0>) {}
def "P2" (inherits = </P1>) { over "C" { def "C" { over "C" (specializes = </P0>) {} } } }"#,
                    ),
                ),
            ],
            steps: &[(true, &[("s.usda", "/P0/C/C/C/K/C")])],
            prim: "/O/C/C/C/K/C",
            subtrees: &[],
        },
        Case {
            name: "a relocated child gained",
            root: "#usda 1.0\ndef \"P\" (references = @./e.usda@</E>) { def \"D\" { def \"X\" { def \"G\" {} } } }\n",
            layers: vec![
                (
                    "e.usda",
                    text("(\n    relocates = { </E/S>: </E/D/X/K> }\n)\ndef \"E\" (references = @./w.usda@</W>) {}"),
                ),
                ("w.usda", text("def \"W\" { def \"S\" {} }")),
            ],
            steps: &[(true, &[("e.usda", "/E/D"), ("e.usda", "/E/D/X")])],
            prim: "/P/D/X",
            subtrees: &["/P/D/X"],
        },
    ];
    let read = |stage: &Stage, path: &str| -> Result<(Vec<String>, Vec<String>)> {
        stage.traverse(PrimPredicate::ALL, |_| {})?;
        let specs = stage.prim(path)?.prim_stack()?;
        let specs = specs.iter().map(|spec| spec.path.to_string()).collect();
        Ok((child_names(stage, path)?, specs))
    };
    for case in cases {
        let name = case.name;
        let dir = tempfile::tempdir()?;
        for (leaf, text) in &case.layers {
            fs::write(dir.path().join(leaf), text)?;
        }
        let stage = open_text(&dir, case.root)?;
        let before = read(&stage, case.prim)?;
        let mut named = Default::default();
        for (added, specs) in case.steps {
            let heard: Rc<RefCell<(Vec<sdf::Path>, Vec<sdf::Path>)>> = Rc::default();
            let seen = heard.clone();
            let _sink = stage.add_sink(RecordingSink {
                objects: Some(Box::new(move |_stage: &Stage, change: &ObjectsChanged<'_>| {
                    let mut seen = seen.borrow_mut();
                    seen.0.extend(Resynced::of(change).subtrees);
                    seen.1.extend(change.resynced.iter().cloned());
                })),
                ..Default::default()
            })?;
            let ids: Vec<String> = specs.iter().map(|(leaf, _)| identifier_by_leaf(&stage, leaf)).collect();
            let mut layers: Vec<&str> = ids.iter().map(String::as_str).collect();
            layers.dedup();
            stage.batch_edit(&layers, |edits| {
                for (id, (_, path)) in ids.iter().zip(specs.iter()) {
                    let at = layers.iter().position(|layer| layer == id).expect("an edited layer");
                    if *added {
                        sdf::PrimSpec::new(edits[at].data_mut(), *path, sdf::Specifier::Over, "")?;
                    } else {
                        edits[at].remove_spec(&sdf::path(path)?)?;
                    }
                }
                Ok(())
            })?;
            named = heard.take();
        }
        let after = read(&stage, case.prim)?;
        assert_ne!(after, before, "{name}: the edit changes the prim");
        for (leaf, _) in &case.layers {
            let layer = stage.layer(&identifier_by_leaf(&stage, leaf)).expect("a loaded layer");
            layer.expect("a live layer").save()?;
        }
        let reopened = open_text(&dir, case.root)?;
        assert_eq!(after, read(&reopened, case.prim)?, "{name}: as opened afresh");
        let (subtrees, resynced) = named;
        assert_eq!(subtrees, paths(case.subtrees), "{name}");
        assert!(resynced.contains(&sdf::path(case.prim)?), "{name}: {resynced:?}");
    }
    Ok(())
}

/// A child that changes with its parent is named by the notice of the edit
/// that changed the parent, though the next edit is made while the first is
/// heard.
#[test]
fn parent_nodes_attributed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for (leaf, text) in selecting_layers(false) {
        let twice = text
            .replace("\"E\"", "\"E2\"")
            .replace("\"B\"", "\"B2\"")
            .replace("#usda 1.0", "");
        fs::write(dir.path().join(leaf), format!("{text}{twice}"))?;
    }
    let second = SELECTED_BENEATH
        .replace("#usda 1.0", "")
        .replace("\"P\"", "\"Q\"")
        .replace("</P/", "</Q/")
        .replace("</E>", "</E2>")
        .replace("</B>", "</B2>");
    let stage = open_text(&dir, &format!("{SELECTED_BENEATH}{second}"))?;
    stage.traverse(PrimPredicate::ALL, |_| {})?;
    let e = identifier_by_leaf(&stage, "e.usda");
    let commits: Rc<RefCell<Vec<Vec<sdf::Path>>>> = Rc::default();
    let fired = Rc::new(Cell::new(false));
    let (log, once, layer) = (commits.clone(), fired.clone(), e.clone());
    let _sink = stage.add_sink(RecordingSink {
        objects: Some(Box::new(move |stage: &Stage, change: &ObjectsChanged<'_>| {
            log.borrow_mut().push(change.resynced.to_vec());
            if !once.replace(true) {
                edit_over(stage, &layer, "/E/D", |_| Ok(())).unwrap();
                edit_over(stage, &layer, "/E2/D", |_| Ok(())).unwrap();
            }
        })),
        ..Default::default()
    })?;
    stage.define_prim("/Trigger")?;
    assert_eq!(
        *commits.borrow(),
        [
            paths(&["/Trigger"]),
            paths(&["/P/D", "/P/D/X"]),
            paths(&["/Q/D", "/Q/D/X"])
        ]
    );
    assert_eq!(child_names(&stage, "/P/D/X")?, ["KX", "G"]);
    assert_eq!(child_names(&stage, "/Q/D/X")?, ["KX", "G"]);
    Ok(())
}

/// Instances that share a prototype read the child their arcs change, though
/// the same edit takes away the one the prototype composed from.
#[test]
fn parent_nodes_reach_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let model = SELECTED_BENEATH;
    let instances = r#"def "I1" (instanceable = true references = </P>) {}
def "I2" (instanceable = true references = </P>) {}
"#;
    fs::write(dir.path().join("m.usda"), format!("{model}{instances}"))?;
    for (leaf, text) in selecting_layers(false) {
        fs::write(dir.path().join(leaf), text)?;
    }
    let root = "#usda 1.0\n(\n    subLayers = [@./m.usda@]\n)\n";
    for lost in ["/I1", "/I2"] {
        let kept = if lost == "/I1" { "/I2" } else { "/I1" };
        let stage = open_text(&dir, root)?;
        stage.traverse(PrimPredicate::ALL, |_| {})?;
        let part = |stage: &Stage| -> Result<Vec<String>> {
            let prototype = stage.prim(kept)?.prototype()?.expect("an instance");
            child_names(stage, format!("{prototype}/D/X"))
        };
        assert_eq!(part(&stage)?, ["KY", "G"]);
        let ids = [
            identifier_by_leaf(&stage, "m.usda"),
            identifier_by_leaf(&stage, "e.usda"),
        ];
        stage.batch_edit(&[&ids[0], &ids[1]], |edits| {
            edits[0].remove_spec(&sdf::path(lost)?)?;
            sdf::PrimSpec::new(edits[1].data_mut(), "/E/D", sdf::Specifier::Over, "")?;
            Ok(())
        })?;
        assert_eq!(part(&stage)?, ["KX", "G"], "without {lost}");
    }
    Ok(())
}

/// An arc target that holds no spec still keeps a second arc to its site out
/// (C++ 26.08).
#[test]
fn empty_target_duplicate() -> Result<()> {
    let scenes = [
        (
            r#"#usda 1.0
(
    relocates = {
        </P1/C>: </P1/S>
    }
)
def "P1" (
    payload = @./a_b.usda@</P2>
)
{
}
class "G"
{
    def "T"
    {
        int val = 1
    }
}
"#,
            r#"#usda 1.0
def "P2" (
    specializes = </P3>
)
{
    over "S"
    {
        def "C" (
            payload = </P3>
        )
        {
        }
    }
    def "T"
    {
        def "C" (
            variants = {
                string v = "x"
            }
            prepend variantSets = "v"
        )
        {
            variantSet "v" = {
                "x" (
                    inherits = </G>
                ) {
                }
            }
        }
    }
}
def "P3" (
    specializes = </G>
)
{
    def "T" (
        inherits = </P3/S>
    )
    {
        int val = 2
    }
}
"#,
            "/P1/T/C/T",
        ),
        (
            r#"#usda 1.0
def "P0"
{
    over "T" (
        references = @./a_b.usda@</P3/C>
    )
    {
    }
}
class "G"
{
    int val = 7
    def "K"
    {
    }
}
"#,
            r#"#usda 1.0
over "P3" (
    variants = {
        string v = "x"
    }
    prepend variantSets = "v"
)
{
    over "C"
    {
        def "C" (
            payload = </P4>
        )
        {
        }
    }
    variantSet "v" = {
        "x" {
            int val = 13
            def "C" (
                instanceable = true
                references = </P4>
            )
            {
            }
        }
    }
}
over "P4" (
    inherits = </G>
)
{
    def "S" (
        inherits = </P4/C>
    )
    {
        int val = 2
    }
}
"#,
            "/P0/T/S",
        ),
    ];
    for (root, other, prim) in scenes {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("a_b.usda"), other)?;
        let stage = open_text(&dir, root)?;
        assert_eq!(stage.attribute(format!("{prim}.val"))?.get::<i32>()?, Some(2), "{prim}");
    }
    Ok(())
}

/// A prim follows its target layer through edits that take its last spec there
/// and bring it back.
#[test]
fn culled_target_edited_again() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("target.usda"),
        "#usda 1.0\ndef \"Target\" { over \"Child\" {} }\n",
    )?;
    fs::write(
        dir.path().join("mid.usda"),
        "#usda 1.0\ndef \"Prim\" (references = @./target.usda@</Target>) { def \"Child\" {} }\n",
    )?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"World\" { def \"Ref\" (references = @./mid.usda@</Prim/Child>) {} }\n",
    )?;
    let stack = || -> Result<Vec<String>> {
        let sites = stage.prim("/World/Ref")?.prim_stack()?;
        Ok(sites.iter().map(|site| site.path.to_string()).collect())
    };
    let child = sdf::path("/Target/Child")?;
    let with_child = ["/World/Ref", "/Prim/Child", "/Target/Child"];
    assert_eq!(stack()?, with_child);
    let target = identifier_by_leaf(&stage, "target.usda");
    for _ in 0..2 {
        stage.edit_layer(&target, |e| {
            e.remove_spec(&child)?;
            Ok(())
        })?;
        assert_eq!(stack()?, with_child[..2]);
        stage.edit_layer(&target, |e| {
            sdf::PrimSpec::new(e.data_mut(), child.clone(), sdf::Specifier::Over, "")?;
            Ok(())
        })?;
        assert_eq!(stack()?, with_child);
    }
    Ok(())
}

/// A spec that keeps a node from being culled decides whether a relocation of
/// its layer reaches the prims beneath. They recompose as the spec comes and
/// goes, also when an unrelated edit dropped their parent's index before (C++
/// 26.08 leaves them stale when it goes).
#[test]
fn relocation_beneath_respecs() -> Result<()> {
    const MOVES_L: &str = "</E/D/L>: </E/Moved>";
    const FILLED: &str = "{ over \"D\" {} }";
    const TO_A: &str = "(references = @./a.usda@</A>) {}";
    // Each step adds (`true`) or removes an `over` at a path of a layer, and
    // the prims are read after the last one alone.
    type Step = (&'static str, &'static str, bool);
    let rows: &[(&str, &str, &str, &str, &[Step])] = &[
        ("added", MOVES_L, "{}", "", &[("e", "/E/D", true)]),
        ("removed", MOVES_L, FILLED, "", &[("e", "/E/D", false)]),
        (
            "added after its parent dropped",
            MOVES_L,
            "{}",
            "over \"D\" {}",
            &[("a", "/A/D", false), ("e", "/E/D", true)],
        ),
        (
            "removed after its parent dropped",
            MOVES_L,
            FILLED,
            "over \"D\" {}",
            &[("a", "/A/D", false), ("e", "/E/D", false)],
        ),
        ("added below", MOVES_L, TO_A, "", &[("a", "/A/D", true)]),
        ("removed below", MOVES_L, TO_A, "over \"D\" {}", &[("a", "/A/D", false)]),
        (
            "added over a target",
            "</E/S>: </E/D/L>",
            TO_A,
            "def \"S\" { def \"New\" {} }",
            &[("e", "/E/D", true)],
        ),
        (
            "removed over a target",
            "</E/S>: </E/D/L>",
            "(references = @./a.usda@</A>) { over \"D\" {} }",
            "def \"S\" { def \"New\" {} }",
            &[("e", "/E/D", false)],
        ),
    ];
    for (case, moves, e, a, steps) in rows {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: String| fs::write(dir.path().join(name), text);
        write(
            "f.usda",
            "#usda 1.0\ndef \"F\" { def \"D\" { def \"L\" { def \"K\" {} } } }\n".to_owned(),
        )?;
        write("e.usda", format!("{}def \"E\" {e}\n", relocates(moves)))?;
        write("a.usda", format!("#usda 1.0\ndef \"A\" {{ {a} }}\n"))?;
        let open = || {
            open_text(
                &dir,
                "#usda 1.0\ndef \"P\" (references = [@./f.usda@</F>, @./e.usda@</E>, @./a.usda@</A>]) {}\n",
            )
        };
        let read = |stage: &Stage| -> Result<(Vec<String>, Vec<sdf::Path>, bool)> {
            Ok((
                child_names(stage, "/P/D/L")?,
                stage
                    .prim("/P/D/L")?
                    .prim_stack()?
                    .into_iter()
                    .map(|s| s.path)
                    .collect(),
                stage.prim("/P/D/L/K")?.is_valid()?,
            ))
        };
        let stage = open()?;
        let before = read(&stage)?;
        for (layer, path, added) in *steps {
            child_names(&stage, "/P")?;
            let layer = identifier_by_leaf(&stage, &format!("{layer}.usda"));
            if *added {
                edit_over(&stage, &layer, path, |_| Ok(()))?;
            } else {
                let path = sdf::path(*path)?;
                stage.edit_layer(&layer, |edit| {
                    edit.remove_spec(&path)?;
                    Ok(())
                })?;
            }
            stage.layer(&layer)?.expect("loaded").save()?;
        }
        let after = read(&stage)?;
        assert_ne!(after, before, "{case}");
        assert_eq!(after, read(&open()?)?, "{case}");
    }
    Ok(())
}

/// The local node, and a node an arc of the prim itself introduced, stay in the
/// index without a spec. A relocation of their layer stack resyncs nothing when
/// another node loses its spec.
#[test]
fn relocation_beneath_pinned() -> Result<()> {
    let plain = "#usda 1.0\n".to_owned();
    for (case, root_head, e_head, e) in [
        (
            "an arc of the prim",
            &plain,
            &relocates("</E/D/L>: </E/Moved>"),
            "def \"E\" { def \"D\" (references = @./a.usda@</A>) {} }",
        ),
        (
            "the local root",
            &relocates("</P/D/L>: </P/Moved>"),
            &plain,
            "def \"E\" {}",
        ),
    ] {
        let dir = tempfile::tempdir()?;
        for (name, head, text) in [
            ("e", e_head, e),
            ("a", &plain, "def \"A\" {}"),
            ("g", &plain, "def \"G\" { over \"D\" {} }"),
        ] {
            fs::write(dir.path().join(format!("{name}.usda")), format!("{head}{text}\n"))?;
        }
        let stage = open_text(
            &dir,
            &format!(
                "{root_head}def \"P\" (references = [@./e.usda@</E>, @./g.usda@</G>]) {{ def \"D\" {{ def \"Other\" {{}} }} }}\n"
            ),
        )?;
        assert_eq!(child_names(&stage, "/P/D")?, ["Other"]);
        assert_eq!(removal_resyncs(&stage, "g.usda", "/G/D")?, [], "{case}");
    }
    Ok(())
}

/// A relocation never acts beneath a node that another relocation elides, or
/// one an instance silences. Another node losing its spec resyncs nothing
/// there.
#[test]
fn relocation_beneath_silenced() -> Result<()> {
    let plain = "#usda 1.0\n".to_owned();
    for (case, files, read, child, removed) in [
        (
            "elided",
            [
                (
                    "e",
                    &relocates("</E/Old>: </E/Moved>"),
                    "def \"E\" (references = @./a.usda@</A>) {}",
                ),
                (
                    "a",
                    &relocates("</A/Moved/X>: </A/Y>"),
                    "def \"A\" { def \"Moved\" { def \"X\" {} } def \"Old\" { def \"K\" {} } }",
                ),
                ("g", &plain, "def \"G\" { over \"Moved\" {} }"),
            ],
            "/P/Moved",
            "K",
            "/G/Moved",
        ),
        (
            "local to an instance",
            [
                (
                    "e",
                    &relocates("</E/I/D/L>: </E/Z>"),
                    "def \"E\" { def \"I\" (instanceable = true\nreferences = [@./a.usda@</A>, @./g.usda@</S>]) {} }",
                ),
                ("a", &plain, "def \"A\" { def \"D\" { def \"L\" {} } }"),
                ("g", &plain, "def \"G\" {}\ndef \"S\" { over \"D\" {} }"),
            ],
            "/P/I/D",
            "L",
            "/S/D",
        ),
    ] {
        let dir = tempfile::tempdir()?;
        for (name, head, text) in files {
            fs::write(dir.path().join(format!("{name}.usda")), format!("{head}{text}\n"))?;
        }
        let stage = open_text(
            &dir,
            "#usda 1.0\ndef \"P\" (references = [@./e.usda@</E>, @./g.usda@</G>]) {}\n",
        )?;
        assert_eq!(child_names(&stage, read)?, [child], "{case}");
        assert_eq!(removal_resyncs(&stage, "g.usda", removed)?, [], "{case}");
        assert_eq!(child_names(&stage, read)?, [child], "{case}");
    }
    Ok(())
}

/// A relocation in an instance's sites reaches the prims of the prototype
/// alone, whose own index tells when it acts there. A node of one instance
/// losing its spec resyncs neither the prototype nor the instances sharing it.
#[test]
fn relocation_instance_shared() -> Result<()> {
    let instance = |target: &str| {
        format!("def \"H\" {{ def \"I\" (instanceable = true\nreferences = @./a.usda@<{target}>) {{}} }}")
    };
    let plain = "#usda 1.0\n".to_owned();
    let content = "def \"A\" { def \"D\" { def \"L\" {} } }";
    for (case, moves, e, a, target, read, names) in [
        ("local", "</E/I/D/L>: </E/Z>", "{}", content, "/A", "/P/I/D", &["L"][..]),
        (
            "local with a spec",
            "</E/I/D/L>: </E/Z>",
            "{ over \"I\" {} }",
            content,
            "/A",
            "/P/I/D",
            &["L"],
        ),
        (
            "shared",
            "</E/D/L>: </E/Z>",
            "{}",
            "def \"A\" (references = @./e.usda@</E>) { def \"D\" { def \"L\" {} } }",
            "/A/D",
            "/P/I",
            &["L"],
        ),
        (
            "shared with a spec",
            "</E/D/L>: </E/Z>",
            "{ over \"D\" {} }",
            "def \"A\" (references = @./e.usda@</E>) { def \"D\" { def \"L\" {} } }",
            "/A/D",
            "/P/I",
            &[],
        ),
    ] {
        let dir = tempfile::tempdir()?;
        for (name, head, text) in [
            ("a", &plain, a),
            ("e", &relocates(moves), &format!("def \"E\" {e}")),
            ("h", &plain, &instance(target)),
            ("g", &plain, "def \"G\" { over \"I\" {} }"),
        ] {
            fs::write(dir.path().join(format!("{name}.usda")), format!("{head}{text}\n"))?;
        }
        let stage = open_text(
            &dir,
            "#usda 1.0\ndef \"P\" (references = [@./e.usda@</E>, @./h.usda@</H>, @./g.usda@</G>]) {}\n\
             def \"Q\" (references = @./h.usda@</H>) {}\n",
        )?;
        assert_eq!(prototype_of(&stage, "/P/I")?, prototype_of(&stage, "/Q/I")?, "{case}");
        assert_eq!(child_names(&stage, read)?, names, "{case}");
        assert_eq!(removal_resyncs(&stage, "g.usda", "/G/I")?, [], "{case}");
        assert_eq!(child_names(&stage, read)?, names, "{case}");
    }
    Ok(())
}

/// The opinions an arc brings to a relocation's target are elided and in no
/// instance key. A spec of theirs that comes or goes keeps the prototype of an
/// instance, makes no other prim one, and touches nothing beneath either.
#[test]
fn elided_spec_keys_nothing() -> Result<()> {
    let old = "over \"Old\" { def \"K\" {} }";
    let new = "over \"New\" {}";
    for (case, content, adds) in [
        ("instance, removed", format!("{old}\n{new}"), false),
        ("instance, added", old.to_owned(), true),
        ("no instance, removed", new.to_owned(), false),
        ("no instance, added", String::new(), true),
    ] {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write("e.usda", &format!("#usda 1.0\ndef \"E\" {{ {content} }}\n"))?;
        write(
            "g.usda",
            &format!(
                "{}def \"G\" (references = @./e.usda@</E>) {{}}\n",
                relocates("</G/Old>: </G/New>")
            ),
        )?;
        let instance = "(instanceable = true\nreferences = @./g.usda@</G/New>) { def \"Local\" {} }";
        let stage = open_text(
            &dir,
            &format!("#usda 1.0\ndef \"P\" {instance}\ndef \"Q\" {instance}\n"),
        )?;
        let state = || -> Result<_> {
            let mut state = Vec::new();
            for prim in ["/P", "/Q"] {
                state.push((stage.prim(prim)?.prototype()?, child_names(&stage, prim)?));
            }
            Ok(state)
        };
        let before = state()?;
        assert_eq!(before[0], before[1], "{case}");
        assert_eq!(before[0].0.is_some(), case.starts_with("instance"), "{case}");
        let e = identifier_by_leaf(&stage, "e.usda");
        let widest = Rc::new(Cell::new(None));
        let heard = widest.clone();
        let _sink = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
            heard.set(
                change
                    .objects
                    .iter()
                    .filter_map(|row| row.coverage())
                    .max()
                    .max(heard.get()),
            );
        }));
        let site = sdf::path("/E/New")?;
        stage.edit_layer(&e, |edit| {
            match adds {
                true => drop(sdf::PrimSpec::over(edit.data_mut(), site)?),
                false => assert!(edit.remove_spec(&site)?),
            }
            Ok(())
        })?;
        let widest = widest.get();
        assert!(widest < Some(usd::ObjectCoverage::SubtreeResync), "{case}: {widest:?}");
        assert_eq!(state()?, before, "{case}");
    }
    Ok(())
}

/// A reference whose target is an elided node alone starts or stops resolving
/// without touching the instance's key. The prototype root keeps its index,
/// which no build at its own path gives.
#[test]
fn elided_target_keeps_prototype() -> Result<()> {
    for (case, content, gone, added) in [
        ("removed", "over \"New1\" {}", Some("/E/New1"), None),
        ("added", "", None, Some("/E/New1")),
        ("exchanged", "over \"New1\" {}", Some("/E/New1"), Some("/E/New2")),
        ("exchanged back", "over \"New2\" {}", Some("/E/New2"), Some("/E/New1")),
    ] {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write("b.usda", "#usda 1.0\ndef \"B\" { def \"K\" {} }\n")?;
        write("e.usda", &format!("#usda 1.0\ndef \"E\" {{ {content} }}\n"))?;
        write(
            "g.usda",
            &format!(
                "{}def \"G\" (references = @./e.usda@</E>) {{}}\n",
                relocates("</G/Old1>: </G/New1>, </G/Old2>: </G/New2>")
            ),
        )?;
        let instance =
            "(instanceable = true\nreferences = [@./g.usda@</G/New1>, @./g.usda@</G/New2>, @./b.usda@</B>]) {}";
        let stage = open_text(
            &dir,
            &format!("#usda 1.0\ndef \"P\" {instance}\ndef \"Q\" {instance}\n"),
        )?;
        let prototype = prototype_of(&stage, "/P")?;
        let kept = || -> Result<()> {
            for prim in ["/P", "/Q"] {
                assert_eq!(prototype_of(&stage, prim)?, prototype, "{case}");
                assert_eq!(child_names(&stage, prim)?, ["K"], "{case}");
            }
            assert_eq!(child_names(&stage, prototype.as_str())?, ["K"], "{case}");
            Ok(())
        };
        kept()?;
        let (gone, added) = (gone.map(sdf::path).transpose()?, added.map(sdf::path).transpose()?);
        stage.edit_layer(&identifier_by_leaf(&stage, "e.usda"), |edit| {
            if let Some(gone) = &gone {
                assert!(edit.remove_spec(gone)?);
            }
            if let Some(added) = added {
                sdf::PrimSpec::over(edit.data_mut(), added)?;
            }
            Ok(())
        })?;
        kept()?;
    }
    Ok(())
}

/// A prim that becomes an instance retires the prototypes of the instances
/// cached beneath its own path. One that another instance shares composes
/// again, under the name it had.
#[test]
fn instance_beneath_new_instance() -> Result<()> {
    for other in [false, true] {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("a.usda"), "#usda 1.0\n")?;
        fs::write(dir.path().join("b.usda"), "#usda 1.0\ndef \"B\" { def \"K\" {} }\n")?;
        let nested = "(instanceable = true\nreferences = @./b.usda@</B>) {}";
        let rest = if other {
            format!("def \"Z\" {nested}\n")
        } else {
            String::new()
        };
        let stage = open_text(
            &dir,
            &format!(
                "#usda 1.0\ndef \"P\" (instanceable = true\nreferences = @./a.usda@</A>) {{ def \"D\" {nested} }}\n{rest}"
            ),
        )?;
        let gone = prototype_of(&stage, "/P/D")?;
        assert_eq!(child_names(&stage, "/P/D")?, ["K"]);
        if other {
            assert_eq!(prototype_of(&stage, "/Z")?, gone);
        }
        let (notices, _sink) = capture_complete(&stage);
        edit_over(&stage, &identifier_by_leaf(&stage, "a.usda"), "/A", |_| Ok(()))?;
        assert!(stage.prim("/P")?.is_instance()?);
        assert!(!stage.prim("/P/D")?.is_valid()?);
        assert!(
            notices.borrow().resynced.contains(&gone),
            "{:?}",
            notices.borrow().resynced
        );
        let left = stage.prototypes()?;
        assert_eq!(left.contains(&gone), other, "{left:?}");
        assert_eq!(left.len(), 1 + usize::from(other), "{left:?}");
        if other {
            assert_eq!(child_names(&stage, "/Z")?, ["K"]);
        }
    }
    Ok(())
}

/// A prim that becomes an instance leaves nothing composed beneath its own
/// path. Once it stops being one, the prims there compose with what changed
/// meanwhile.
#[test]
fn relocation_beneath_former_instance() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
    write("a.usda", "#usda 1.0\n")?;
    write("e.usda", &format!("{}def \"E\" {{}}\n", relocates("</E/I/D>: </E/Z>")))?;
    write(
        "h.usda",
        "#usda 1.0\ndef \"H\" { def \"I\" (instanceable = true\nreferences = @./a.usda@</A>) { def \"D\" {} } }\n",
    )?;
    let open = || {
        open_text(
            &dir,
            "#usda 1.0\ndef \"P\" (references = [@./e.usda@</E>, @./h.usda@</H>]) {}\n",
        )
    };
    let read =
        |stage: &Stage| -> Result<_> { Ok((child_names(stage, "/P/I")?, stage.prim("/P/I/D")?.prim_stack()?.len())) };
    let stage = open()?;
    assert!(!stage.prim("/P/I")?.is_instance()?);
    let before = read(&stage)?;
    let (a, e) = (
        identifier_by_leaf(&stage, "a.usda"),
        identifier_by_leaf(&stage, "e.usda"),
    );
    edit_over(&stage, &a, "/A", |_| Ok(()))?;
    assert!(stage.prim("/P/I")?.is_instance()?);
    let (gone, over) = (sdf::path("/A")?, sdf::path("/E/I")?);
    stage.batch_edit(&[&e, &a], |edits| {
        sdf::PrimSpec::over(edits[0].data_mut(), over)?;
        edits[1].remove_spec(&gone)?;
        Ok(())
    })?;
    assert!(!stage.prim("/P/I")?.is_instance()?);
    let after = read(&stage)?;
    for layer in [&a, &e] {
        stage.layer(layer)?.expect("loaded").save()?;
    }
    assert_ne!(after, before);
    assert_eq!(after, read(&open()?)?);
    Ok(())
}

/// Where an opinion written through a stage's edit target would stand to a read
/// at the default time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stands<'a> {
    /// It would be the one read.
    Read,
    /// The opinion at this path, a 5, would be read over it.
    Under(&'a str),
    /// The attribute would not compose from its site.
    Outside,
}

/// Checks that an opinion for `attr` stands as `expected`, both as
/// `shadowing_opinion_at` predicts and as a read answers once 7 is written.
fn check_standing(stage: &Stage, attr: &str, time: Option<f64>, expected: Stands<'_>, case: &str) -> Result<()> {
    let time = time.map(usd::TimeCode::new);
    let found = stage.attribute(attr)?.shadowing_opinion_at(time);
    let predicted = match &found {
        Ok(None) => Stands::Read,
        Ok(Some(site)) => Stands::Under(site.path.as_str()),
        Err(openusd::Error::Authoring(StageAuthoringError::OutsideEditTarget { .. })) => Stands::Outside,
        Err(error) => panic!("{case}: {error}"),
    };
    assert_eq!(predicted, expected, "{case}");
    let written = stage
        .create_attribute(attr, "int")
        .and_then(|attr| attr.set_at(7, time));
    assert_eq!(written.is_ok(), expected != Stands::Outside, "{case}");
    let read = stage.attribute(attr)?.get_at::<i32>(time)?;
    match expected {
        Stands::Read => assert_eq!(read, Some(7), "{case}"),
        Stands::Under(_) => assert_eq!(read, Some(5), "{case}"),
        Stands::Outside => assert_ne!(read, Some(7), "{case}"),
    }
    Ok(())
}

/// Whether an opinion written through an edit target would be read, where a
/// relocation of a referenced layer takes the prim away once its layer holds a
/// spec above the source.
#[test]
fn relocation_source_standing() -> Result<()> {
    let (both, only_e) = (
        "references = [@./f.usda@</F>, @./e.usda@</E>]",
        "references = @./e.usda@</E>",
    );
    let weaker = format!("{both}\npayload = @./a.usda@</A>");
    let (reference, payload) = (EditTargetArc::Reference, EditTargetArc::Payload);
    let nested = "(payload = @./a.usda@</A>) {}";
    let filled = "{ over \"D\" {} }";
    let authored = "{ def \"D\" { def \"L\" {} } }";
    let content = "def \"D\" { def \"L\" { int x = 5\n def \"K\" {} } }";
    let rows = [
        (
            "another reference",
            both,
            "{}",
            "",
            "",
            reference,
            "/P/D/L.x",
            Stands::Read,
        ),
        (
            "beneath, another reference",
            both,
            "{}",
            "",
            "",
            reference,
            "/P/D/L/K.x",
            Stands::Read,
        ),
        (
            "the source",
            only_e,
            "{}",
            "",
            "",
            reference,
            "/P/D/L.x",
            Stands::Outside,
        ),
        (
            "beneath the source",
            only_e,
            "{}",
            "",
            "",
            reference,
            "/P/D/L/K.x",
            Stands::Outside,
        ),
        (
            "above the source",
            only_e,
            "{}",
            "",
            "",
            reference,
            "/P/D.x",
            Stands::Read,
        ),
        (
            "the source, prohibited",
            only_e,
            filled,
            "",
            "",
            reference,
            "/P/D/L.x",
            Stands::Outside,
        ),
        (
            "another reference, prohibited",
            both,
            filled,
            "",
            "",
            reference,
            "/P/D/L.x",
            Stands::Outside,
        ),
        (
            "the source, authored",
            only_e,
            authored,
            "",
            "",
            reference,
            "/P/D/L.x",
            Stands::Outside,
        ),
        (
            "nested, prohibited",
            only_e,
            nested,
            "",
            "over \"D\" {}",
            payload,
            "/P/D/L.x",
            Stands::Outside,
        ),
        (
            "through a nested arc",
            only_e,
            nested,
            "",
            "",
            payload,
            "/P/D/L.x",
            Stands::Outside,
        ),
        (
            "above, through a nested arc",
            only_e,
            nested,
            "",
            "",
            payload,
            "/P/D.x",
            Stands::Read,
        ),
        (
            "the moved content",
            only_e,
            nested,
            "",
            content,
            payload,
            "/P/Moved.x",
            Stands::Read,
        ),
        (
            "a weaker payload",
            &weaker,
            "{}",
            content,
            "",
            payload,
            "/P/D/L.x",
            Stands::Under("/F/D/L.x"),
        ),
    ];
    for (case, arcs, e, f, a, arc, attr, expected) in rows {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("e.usda"),
            format!("{}def \"E\" {e}\n", relocates("</E/D/L>: </E/Moved>")),
        )?;
        fs::write(dir.path().join("f.usda"), format!("#usda 1.0\ndef \"F\" {{ {f} }}\n"))?;
        fs::write(dir.path().join("a.usda"), format!("#usda 1.0\ndef \"A\" {{ {a} }}\n"))?;
        let stage = open_text(
            &dir,
            &format!("#usda 1.0\ndef \"P\" (\n{arcs}\n) {{ def \"D\" {{ def \"L\" {{ def \"K\" {{}} }} }} }}\n"),
        )?;
        stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, arc)?)?;
        check_standing(&stage, attr, None, expected, case)?;
    }
    Ok(())
}

/// A write creates the prims above it in every layer stack that holds the
/// layer. The nodes those specs bring back can take the prim away, or supply an
/// opinion over the one written.
#[test]
fn restored_node_standing() -> Result<()> {
    const F: &str = "#usda 1.0\ndef \"F\" { def \"D\" { def \"L\" { int x = 5 } } }\n";
    const A: &str = "#usda 1.0\ndef \"A\" { def \"S\" { int x = 5 } }\n";
    let rows = [
        (
            "a layer two stacks share",
            "(\nsubLayers = [@./edit.usda@]\n)\ndef \"P\" (references = [@./f.usda@</F>, @./e.usda@</P>]) {}",
            "(\nsubLayers = [@./edit.usda@]\nrelocates = { </P/D/L>: </P/Moved> }\n)\ndef \"P\" {}",
            None,
            Stands::Outside,
        ),
        (
            "a stronger relocation target",
            "def \"P\" (\nreferences = @./e.usda@</E>\npayload = @./a.usda@</A>\n) { def \"D\" { def \"L\" {} } }",
            "(\nrelocates = { </E/S>: </E/D/L> }\n)\ndef \"E\" (references = @./a.usda@</A>) {}",
            Some(EditTargetArc::Payload),
            Stands::Under("/A/S.x"),
        ),
        (
            "beside an asset that is missing",
            "def \"P\" (\nreferences = @./missing.usda@\npayload = @./a.usda@</A>\n) { def \"D\" { def \"L\" {} } }",
            "",
            Some(EditTargetArc::Payload),
            Stands::Read,
        ),
    ];
    // The edit target is the payload's, or `edit.usda` in the root stack.
    for (case, root, e, arc, expected) in rows {
        let dir = tempfile::tempdir()?;
        for (name, text) in [
            ("f", F),
            ("a", A),
            ("edit", "#usda 1.0\n"),
            ("e", &format!("#usda 1.0\n{e}\n")),
        ] {
            fs::write(dir.path().join(format!("{name}.usda")), text)?;
        }
        let stage = open_text(&dir, &format!("#usda 1.0\n{root}\n"))?;
        let target = match arc {
            None => EditTarget::for_layer(identifier_by_leaf(&stage, "edit.usda")),
            Some(arc) => stage.edit_target_for_node(&sdf::path("/P")?, arc)?,
        };
        stage.set_edit_target(target)?;
        check_standing(&stage, "/P/D/L.x", None, expected, case)?;
    }
    Ok(())
}

/// The nodes a write brings back count on the prims above the one written too:
/// one can give an ancestor value clips, which answer over the opinion, or make
/// it an instance, which takes no local opinion beneath it.
#[test]
fn restored_ancestor_standing() -> Result<()> {
    const CLIPS: &str = r#"clips = {
    dictionary default = {
        asset[] assetPaths = [@./clip.usda@]
        double2[] active = [(0, 0)]
        string primPath = "/Clip"
    }
}"#;
    const INSTANCE: &str = "instanceable = true\nreferences = @./model.usda@</Model>";
    let rows = [
        ("clips", CLIPS, true, Some(1.0), Stands::Under("/A/S/K.x")),
        ("an instance", INSTANCE, false, None, Stands::Outside),
        ("an inactive prim", "active = false", false, None, Stands::Outside),
    ];
    for (case, meta, weaker, time, expected) in rows {
        let dir = tempfile::tempdir()?;
        for (name, text) in [
            ("edit", String::new()),
            (
                "e",
                "(\nsubLayers = [@./edit.usda@]\nrelocates = { </P/S>: </P/D/L> }\n)\ndef \"P\" (references = @./a.usda@</A>) {}".to_owned(),
            ),
            ("a", format!("def \"A\" {{ def \"S\" (\n{meta}\n) {{ def \"K\" {{ int x }} }} }}")),
            ("model", "def \"Model\" { def \"K\" { int x = 5 } }".to_owned()),
            ("clip", "def \"Clip\" { def \"K\" { int x.timeSamples = { 1: 5, 2: 5 } } }".to_owned()),
        ] {
            fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
        }
        // The clips stand over an opinion of a weaker payload.
        let payload = if weaker { "payload = @./a.usda@</A>" } else { "" };
        let stage = open_text(
            &dir,
            &format!(
                "#usda 1.0\n(\nsubLayers = [@./edit.usda@]\n)\ndef \"P\" (\nreferences = @./e.usda@</P>\n{payload}\n) {{ def \"D\" {{ def \"L\" {{ def \"K\" {{}} }} }} }}\n"
            ),
        )?;
        stage.set_edit_target(match weaker {
            true => stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Payload)?,
            false => EditTarget::for_layer(identifier_by_leaf(&stage, "edit.usda")),
        })?;
        check_standing(&stage, "/P/D/L/K.x", time, expected, case)?;
    }
    Ok(())
}

/// A file that only the write asked about would bring in, and that does not
/// exist, ends the question and is no error of the stage.
#[test]
fn missing_file_standing() -> Result<()> {
    let clips = |manifest: &str| {
        format!(
            "clips = {{\ndictionary default = {{\nasset[] assetPaths = [@./gone.usda@]\n{manifest}\n\
             double2[] active = [(0, 0)]\nstring primPath = \"/Clip\"\n}}\n}}"
        )
    };
    for (case, meta) in [
        ("reference", "references = @./gone.usda@</M>".to_owned()),
        ("clip", clips("")),
        ("manifest", clips("asset manifestAssetPath = @./no_manifest.usda@")),
    ] {
        let dir = tempfile::tempdir()?;
        for (name, text) in [
            (
                "e",
                "(\nrelocates = { </P/S>: </P/D/L> }\n)\ndef \"P\" (references = @./a.usda@</A>) {}".to_owned(),
            ),
            (
                "a",
                format!("def \"A\" {{ def \"S\" (\n{meta}\n) {{ def \"K\" {{ int x }} }} }}"),
            ),
            ("b", "def \"B\" {}".to_owned()),
        ] {
            fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
        }
        let stage = open_text(
            &dir,
            "#usda 1.0\ndef \"P\" (\nreferences = @./e.usda@</P>\npayload = @./b.usda@</B>\n) { def \"D\" { def \"L\" { def \"K\" {} } } }\n",
        )?;
        stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Reference)?)?;
        stage.traverse(PrimPredicate::ALL, |_| {})?;
        let attr = stage.attribute("/P/D/L/K.x")?;
        let state = || (stage.composition_errors(), stage.used_layers().len());
        let before = state();
        for time in [None, Some(usd::TimeCode::new(1.0))] {
            let first = format!("{:?}", attr.shadowing_opinion_at(time));
            assert_eq!(format!("{:?}", attr.shadowing_opinion_at(time)), first, "{case}");
            assert_eq!(state(), before, "{case} {time:?}");
        }
    }
    Ok(())
}

/// A file missing at one question is looked for again at the next, where only
/// the write would bring it in.
#[test]
fn appearing_file_standing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for (name, text) in [
        (
            "e",
            "(\nrelocates = { </E/S>: </E/D/L> }\n)\ndef \"E\" (references = @./a.usda@</A>) {}",
        ),
        ("a", "def \"A\" { def \"S\" (references = @./late.usda@</R>) {} }"),
    ] {
        fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
    }
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"P\" (\nreferences = @./e.usda@</E>\npayload = @./a.usda@</A>\n) { def \"D\" { def \"L\" {} } }\n",
    )?;
    stage.traverse(PrimPredicate::ALL, |_| {})?;
    stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Payload)?)?;
    assert!(stage.attribute("/P/D/L.x")?.shadowing_opinion()?.is_none());
    fs::write(dir.path().join("late.usda"), "#usda 1.0\ndef \"R\" { int x = 5 }\n")?;
    check_standing(&stage, "/P/D/L.x", None, Stands::Under("/R.x"), "")
}

/// A prim cached before a spec brought a node back into its parent's index has
/// no node of its own there, and a write reaches it all the same.
#[test]
fn outdated_prim_standing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("e.usda"), "#usda 1.0\ndef \"E\" {}\n")?;
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"P\" (references = @./e.usda@</E>) { def \"D\" { def \"L\" {} } }\n",
    )?;
    assert_eq!(stage.prim("/P/D/L")?.prim_stack()?.len(), 1);
    stage.edit_layer(&identifier_by_leaf(&stage, "e.usda"), |edit| {
        sdf::PrimSpec::new(edit.data_mut(), sdf::path("/E/D")?, sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    assert_eq!(stage.prim("/P/D")?.prim_stack()?.len(), 2);
    stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Reference)?)?;
    check_standing(&stage, "/P/D/L.x", None, Stands::Read, "")
}

/// An opinion that restores a class beneath an instance is read through that
/// instance, also where the instance shares its prototype with one that has no
/// such class, or an arc reaches the instance's child.
#[test]
fn instance_class_standing() -> Result<()> {
    let base = "def \"Base\" { def \"K\" { int x = 5 } }";
    for (root, class, arc_of, attr) in [
        (
            format!(
                "{base}\nclass \"Extra\" {{ class \"K\" {{}} }}\n\
                 def \"I1\" (instanceable = true\nreferences = </Base>) {{}}\n\
                 def \"I2\" (instanceable = true\nreferences = </Base>\ninherits = </Extra>) {{}}\n"
            ),
            "/Extra",
            "/I2",
            "/I2/K.x",
        ),
        (
            "class \"Model\" { class \"K\" {} }\n\
             def \"World\" { def \"I\" (instanceable = true\ninherits = </Model>) { def \"K\" { int x = 5 } } }\n\
             def \"Q\" (references = </World/I/K>) {}\n"
                .to_owned(),
            "/Model",
            "/Q",
            "/Q.x",
        ),
    ] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &format!("#usda 1.0\n{root}"))?;
        let layer = stage.root_layer().identifier().to_string();
        let target = stage.edit_target_for_node(&sdf::path(arc_of)?, EditTargetArc::Inherit)?;
        removal_resyncs(&stage, "root.usda", class)?;
        stage.set_edit_target(target)?;
        assert_eq!(stage.attribute(attr)?.get::<i32>()?, Some(5), "{attr}");
        assert_eq!(stage.attribute(attr)?.shadowing_opinion()?, None, "{attr}");
        let site = sdf::path(class)?.append_path("K")?;
        stage.edit_layer(&layer, |edit| {
            sdf::PrimSpec::over(edit.data_mut(), site.clone())?;
            let attr = site.append_property("x")?;
            sdf::AttributeSpec::new(edit.data_mut(), attr, "int", sdf::Variability::Varying, false)?.set_default(7)?;
            Ok(())
        })?;
        assert_eq!(stage.attribute(attr)?.get::<i32>()?, Some(7), "{attr}");
    }
    Ok(())
}

/// An opinion asked about through an instance stands where the prototype it
/// shares puts it: the variant beneath is the one the canonical instance
/// selects, whether or not the opinion's layer holds the prim yet.
#[test]
fn shared_prototype_standing() -> Result<()> {
    for held in ["", "over \"K\" {}"] {
        for (first, second, expected) in [
            ("red", "blue", Stands::Under("/Model/K{look=red}.x")),
            ("blue", "red", Stands::Read),
        ] {
            let dir = tempfile::tempdir()?;
            let write = |name: &str, text: &str| {
                fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))
            };
            write("weak", &format!("def \"W\" {{ {held} }}"))?;
            write(
                "model",
                "def \"Model\" (payload = @./weak.usda@</W>) { def \"K\" (prepend variantSets = \"look\") {\n\
                 variantSet \"look\" = {\n\"red\" { int x = 5 }\n\"blue\" { int x }\n}\n} }",
            )?;
            for look in ["red", "blue"] {
                write(
                    look,
                    &format!("over \"K\" (variants = {{ string look = \"{look}\" }}) {{}}"),
                )?;
            }
            let instance = |name: &str, look: &str| {
                format!(
                    "def \"{name}\" (instanceable = true\nreferences = [@./model.usda@</Model>, @./{look}.usda@]) {{}}\n"
                )
            };
            let stage = open_text(
                &dir,
                &format!(
                    "#usda 1.0\ndef \"Set\" {{\n{}}}\n{}",
                    instance("I1", first),
                    instance("I2", second)
                ),
            )?;
            assert_eq!(prototype_of(&stage, "/Set/I1")?, prototype_of(&stage, "/I2")?);
            stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/I2")?, EditTargetArc::Payload)?)?;
            check_standing(&stage, "/I2/K.x", None, expected, &format!("{first}, {held:?}"))?;
        }
    }
    Ok(())
}

/// The clips of a prim above an instance do not reach the prims beneath it, so
/// they stand over no opinion there.
#[test]
fn clips_above_instance_standing() -> Result<()> {
    let clips = |prim: &str| {
        format!(
            "clips = {{\ndictionary default = {{\nasset[] assetPaths = [@./clip.usda@]\n\
             double2[] active = [(0, 0)]\nstring primPath = \"{prim}\"\n}}\n}}"
        )
    };
    let dir = tempfile::tempdir()?;
    for (name, text) in [
        (
            "clip",
            "def \"Clip\" { def \"I\" { def \"K\" { int x.timeSamples = { 1: 5, 2: 5 } } } }\ndef \"Empty\" {}",
        ),
        ("edit", "def \"E\" {}"),
    ] {
        fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
    }
    let stage = open_text(
        &dir,
        &format!(
            "#usda 1.0\ndef \"World\" (\n{}\n) {{\n\
             def \"Proto\" (\npayload = @./edit.usda@</E>\n{}\n) {{ def \"K\" {{ int x }} }}\n\
             def \"I\" (instanceable = true\nreferences = </World/Proto>) {{}}\n}}\n",
            clips("/Clip"),
            clips("/Empty")
        ),
    )?;
    stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/World/I")?, EditTargetArc::Payload)?)?;
    check_standing(&stage, "/World/I/K.x", Some(1.0), Stands::Read, "")
}

/// A question reads a clip set through the manifest the stage's reads opened,
/// also once that file is gone and a search path leads to another.
#[test]
fn kept_manifest_standing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let library = dir.path().join("library");
    fs::create_dir(&library)?;
    fs::write(library.join("manifest.usda"), "#usda 1.0\ndef \"Clip\" {}\n")?;
    let beside = dir.path().join("manifest.usda");
    fs::write(&beside, "#usda 1.0\ndef \"Clip\" { def \"K\" { int x } }\n")?;
    for (name, text) in [
        (
            "clip",
            "def \"Clip\" { def \"K\" { int x.timeSamples = { 1: 5, 2: 5 } } }",
        ),
        ("edit", "over \"P\" {}"),
        (
            "root",
            "(\nsubLayers = [@./edit.usda@]\n)\ndef \"P\" (\nclips = {\ndictionary default = {\n\
             asset[] assetPaths = [@./clip.usda@]\nasset manifestAssetPath = @manifest.usda@\n\
             double2[] active = [(0, 0)]\nstring primPath = \"/Clip\"\n}\n}\n) { def \"K\" { int x } }",
        ),
    ] {
        fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
    }
    let stage = Stage::builder()
        .resolver(ar::DefaultResolver::with_search_paths([&library]))
        .open(dir.path().join("root.usda").to_str().expect("a UTF-8 path"))?;
    let at = usd::TimeCode::new(1.0);
    assert_eq!(stage.attribute("/P/K.x")?.get_at::<i32>(at)?, Some(5));
    fs::remove_file(&beside)?;
    stage.set_edit_target(EditTarget::for_layer(identifier_by_leaf(&stage, "edit.usda")))?;
    check_standing(&stage, "/P/K.x", Some(1.0), Stands::Under("/P/K.x"), "")
}

/// A clip layer the walk still needs is opened though a weaker clip set cannot
/// be read, so the stronger set is found to stand over the opinion.
#[test]
fn unread_clips_standing() -> Result<()> {
    let clips = |set: &str, extra: &str| {
        format!(
            "clips = {{\ndictionary {set} = {{\nasset[] assetPaths = [@./clip.usda@]\n{extra}\n\
             double2[] active = [(0, 0)]\nstring primPath = \"/Clip\"\n}}\n}}"
        )
    };
    let dir = tempfile::tempdir()?;
    for (name, text) in [
        (
            "clip",
            "#usda 1.0\ndef \"Clip\" { def \"K\" { int x.timeSamples = { 1: 5, 2: 5 } } }\n".to_owned(),
        ),
        (
            "strong",
            format!(
                "#usda 1.0\ndef \"S\" (\n{}\n) {{ def \"K\" {{ int x }} }}\n",
                clips("a", "")
            ),
        ),
        (
            "weak",
            format!(
                "#usda 1.0\ndef \"W\" (\n{}\n) {{ def \"K\" {{ int x }} }}\n",
                clips("b", "asset manifestAssetPath = @./broken.usda@")
            ),
        ),
        ("broken", "not a layer".to_owned()),
        ("edit", "#usda 1.0\ndef \"E\" {}\n".to_owned()),
    ] {
        fs::write(dir.path().join(format!("{name}.usda")), text)?;
    }
    let stage = open_text(
        &dir,
        "#usda 1.0\ndef \"P\" (\nreferences = [@./strong.usda@</S>, @./weak.usda@</W>]\npayload = @./edit.usda@</E>\n) {}\n\
         def \"Q\" (references = @./weak.usda@</W>) {}\n",
    )?;
    // The weaker set's failure is on record before the stronger clip is open.
    assert!(
        stage
            .attribute("/Q/K.x")?
            .get_at::<i32>(usd::TimeCode::new(1.0))
            .is_err()
    );
    stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Payload)?)?;
    let found = stage
        .attribute("/P/K.x")?
        .shadowing_opinion_at(usd::TimeCode::new(1.0))?;
    assert_eq!(found.map(|site| site.path.to_string()).as_deref(), Some("/S/K.x"));
    Ok(())
}

/// A question about a prim with a reference that does not resolve, an instance
/// among them, looks for the file no further. A read stays as it was when the
/// file appears.
#[test]
fn unresolved_reference_standing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(dir.path().join("edit.usda"), "#usda 1.0\n")?;
    fs::write(
        dir.path().join("model.usda"),
        "#usda 1.0\ndef \"Model\" { int x\ndef \"K\" { int x } }\n",
    )?;
    fs::write(
        &root,
        "#usda 1.0\n(\nsubLayers = [@./edit.usda@]\n)\n\
         def \"Set\" (references = @./gone.usda@</M>) { def \"K\" { int x } }\n\
         def \"I\" (\ninstanceable = true\nreferences = [@./model.usda@</Model>, @./gone.usda@</M>]\n) {}\n",
    )?;
    let resolver = RecordingResolver::new(Arc::default());
    let resolved = resolver.resolved.clone();
    let stage = Stage::builder()
        .resolver(resolver)
        .open(root.to_str().expect("a UTF-8 path"))?;
    stage.traverse(PrimPredicate::ALL, |_| {})?;
    stage.set_edit_target(EditTarget::for_layer(identifier_by_leaf(&stage, "edit.usda")))?;
    let attrs = ["/Set/K.x", "/I.x"]
        .into_iter()
        .map(|path| stage.attribute(path))
        .collect::<Result<Vec<_>, _>>()?;
    for attr in &attrs {
        assert_eq!(attr.get::<i32>()?, None);
    }
    let lookups = || {
        resolved
            .lock()
            .unwrap()
            .iter()
            .filter(|path| path.contains("gone"))
            .count()
    };
    let before = lookups();
    assert!(before > 0);
    for attr in attrs.iter().cycle().take(6) {
        assert!(attr.shadowing_opinion()?.is_none());
    }
    assert_eq!(lookups(), before);
    fs::write(
        dir.path().join("gone.usda"),
        "#usda 1.0\ndef \"M\" { int x = 5\ndef \"K\" { int x = 5 } }\n",
    )?;
    for attr in &attrs {
        attr.shadowing_opinion()?;
        assert_eq!(attr.get::<i32>()?, None, "{}", attr.path());
    }
    Ok(())
}

/// Writes a `/Model` whose `K` has a `look` variant set, of which only `red`
/// gives `x` a value, a layer selecting each variant, and an empty `/W`.
fn write_looks(dir: &FsPath) -> Result<()> {
    for (name, text) in [
        ("weak", "def \"W\" {}"),
        ("red", "over \"K\" (variants = { string look = \"red\" }) {}"),
        ("blue", "over \"K\" (variants = { string look = \"blue\" }) {}"),
        (
            "model",
            "def \"Model\" { def \"K\" (prepend variantSets = \"look\") {\n\
             variantSet \"look\" = {\n\"red\" { int x = 5 }\n\"blue\" { int x }\n}\n} }",
        ),
    ] {
        fs::write(dir.join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
    }
    Ok(())
}

/// Instances whose key the write changes alike share a prototype again, and
/// the one that was canonical still is: an opinion stands where that one's
/// variant puts it.
#[test]
fn regrouped_instances_standing() -> Result<()> {
    let cases = ["red", "blue"]
        .into_iter()
        .flat_map(|look| ["/I1", "/I2"].map(|canonical| (look, canonical)))
        .flat_map(|(look, canonical)| ["/I1", "/I2"].map(|asked| (look, canonical, asked)));
    // Alone or in a prim that is an instance itself, and with each instance
    // read before the question or the canonical one alone.
    let cases = cases.flat_map(|case| ["", "/Outer"].map(|outer| (case, outer)));
    for (((look, canonical, asked), outer), all_read) in cases.flat_map(|case| [(case, true), (case, false)]) {
        let other = if look == "red" { "blue" } else { "red" };
        let dir = tempfile::tempdir()?;
        write_looks(dir.path())?;
        let instance = |name: &str, look: &str| {
            format!(
                "def \"{name}\" (instanceable = true\nreferences = [@./model.usda@</Model>, @./{look}.usda@]\n\
                 payload = @./weak.usda@</W>) {{}}\n"
            )
        };
        let instances = format!("{}{}", instance("I1", look), instance("I2", other));
        let root = if outer.is_empty() {
            instances
        } else {
            fs::write(
                dir.path().join("group.usda"),
                format!("#usda 1.0\ndef \"Group\" {{\n{instances}}}\n"),
            )?;
            "def \"Outer\" (instanceable = true\nreferences = @./group.usda@</Group>) {}\n".to_owned()
        };
        let stage = open_text(&dir, &format!("#usda 1.0\n{root}"))?;
        let canonical_at = format!("{outer}{canonical}");
        let asked_at = format!("{outer}{asked}");
        prototype_of(&stage, &canonical_at)?;
        // The target outlives the prim it maps to.
        let target = stage.edit_target_for_node(&sdf::path(asked_at.as_str())?, EditTargetArc::Payload)?;
        let weak = identifier_by_leaf(&stage, "weak.usda");
        let site = sdf::path("/W")?;
        stage.edit_layer(&weak, |edit| {
            edit.remove_spec(&site)?;
            Ok(())
        })?;
        prototype_of(&stage, &canonical_at)?;
        if all_read {
            stage.traverse(PrimPredicate::ALL, |_| {})?;
        }
        stage.set_edit_target(target)?;

        let case = format!("/I1 {look}, canonical {canonical_at}, asked {asked_at}, all read {all_read}");
        let attr = format!("{asked_at}/K.x");
        let shadow = stage.attribute(attr.as_str())?.shadowing_opinion()?;
        let selects_red = (canonical == "/I1") == (look == "red");
        assert_eq!(shadow.is_some(), selects_red, "{case}");
        let site = site.append_path("K")?;
        stage.edit_layer(&weak, |edit| {
            sdf::PrimSpec::over(edit.data_mut(), site.clone())?;
            let attr = site.append_property("x")?;
            sdf::AttributeSpec::new(edit.data_mut(), attr, "int", sdf::Variability::Varying, false)?.set_default(7)?;
            Ok(())
        })?;
        let expected = if selects_red { 5 } else { 7 };
        assert_eq!(stage.attribute(attr.as_str())?.get::<i32>()?, Some(expected), "{case}");
    }
    Ok(())
}

/// Where a write tells apart instances that share a prototype, an opinion
/// stands where the first of those that still share one with the instance
/// asked about puts it.
#[test]
fn split_instances_standing() -> Result<()> {
    // The write gives the later instances a payload the first has no arc to, or
    // gives the first one a reference of its own.
    let joins = ("payload = @./weak.usda@</W>", "", false);
    let leaves = ("payload = @./weak.usda@</W>", ", @./weak.usda@</W/K>", true);
    let cases = [("later ones join", joins), ("first one leaves", leaves)]
        .into_iter()
        .flat_map(|case| ["red", "blue"].map(|look| (case, look)))
        .flat_map(|(case, look)| ["/I2", "/I3"].map(|asked| (case, look, asked)));
    for ((name, (payload, extra, held)), look, asked) in cases {
        let other = if look == "red" { "blue" } else { "red" };
        let dir = tempfile::tempdir()?;
        write_looks(dir.path())?;
        let instance = |name: &str, look: &str, extra: &str, payload: &str| {
            format!(
                "def \"{name}\" (instanceable = true\n\
                 references = [@./model.usda@</Model>, @./{look}.usda@{extra}]\n{payload}) {{}}\n"
            )
        };
        let stage = open_text(
            &dir,
            &format!(
                "#usda 1.0\n{}{}{}",
                instance("I1", other, extra, if held { payload } else { "" }),
                instance("I2", look, "", payload),
                instance("I3", other, "", payload)
            ),
        )?;
        let target = stage.edit_target_for_node(&sdf::path(asked)?, EditTargetArc::Payload)?;
        let weak = identifier_by_leaf(&stage, "weak.usda");
        let site = sdf::path("/W")?;
        if !held {
            stage.edit_layer(&weak, |edit| {
                edit.remove_spec(&site)?;
                Ok(())
            })?;
        }
        let case = format!("{name}, /I2 {look}, asked {asked}");
        let shared = prototype_of(&stage, "/I1")?;
        for later in ["/I2", "/I3"] {
            assert_eq!(prototype_of(&stage, later)?, shared, "{case}");
        }
        stage.traverse(PrimPredicate::ALL, |_| {})?;
        stage.set_edit_target(target)?;

        let attr = format!("{asked}/K.x");
        let shadow = stage.attribute(attr.as_str())?.shadowing_opinion()?;
        assert_eq!(shadow.is_some(), look == "red", "{case}");
        let site = site.append_path("K")?;
        stage.edit_layer(&weak, |edit| {
            sdf::PrimSpec::over(edit.data_mut(), site.clone())?;
            let attr = site.append_property("x")?;
            sdf::AttributeSpec::new(edit.data_mut(), attr, "int", sdf::Variability::Varying, false)?.set_default(7)?;
            Ok(())
        })?;
        assert_ne!(prototype_of(&stage, "/I1")?, prototype_of(&stage, asked)?, "{case}");
        let expected = if look == "red" { 5 } else { 7 };
        assert_eq!(stage.attribute(attr.as_str())?.get::<i32>()?, Some(expected), "{case}");
    }
    Ok(())
}

/// A stage over files in `dir` where `/P/D/L` reads the value clips of
/// `real.usda`, and a write at the edit target would bring in the stronger ones
/// of `clip.usda`, whose text is `clip`.
fn clips_behind_write(dir: &tempfile::TempDir, clip: &str) -> Result<Stage> {
    let clips = |file: &str| {
        format!(
            "clips = {{\ndictionary default = {{\nasset[] assetPaths = [@./{file}.usda@]\n\
             double2[] active = [(0, 0)]\nstring primPath = \"/Clip\"\n}}\n}}"
        )
    };
    for (name, text) in [
        (
            "e",
            "(\nrelocates = { </P/S>: </P/D/L> }\n)\ndef \"P\" (references = @./a.usda@</A>) {}".to_owned(),
        ),
        (
            "a",
            format!(
                "def \"A\" {{ def \"S\" (\n{}\n) {{ def \"K\" {{ int x }} }} }}",
                clips("clip")
            ),
        ),
        (
            "b",
            format!(
                "def \"B\" {{ def \"D\" {{ def \"L\" (\n{}\n) {{ def \"K\" {{ int x }} }} }} }}",
                clips("real")
            ),
        ),
        ("clip", clip.to_owned()),
        (
            "real",
            "def \"Clip\" { def \"K\" { int x.timeSamples = { 1: 3, 2: 3 } } }".to_owned(),
        ),
    ] {
        fs::write(dir.path().join(format!("{name}.usda")), format!("#usda 1.0\n{text}\n"))?;
    }
    let stage = open_text(
        dir,
        "#usda 1.0\ndef \"P\" (\nreferences = @./e.usda@</P>\npayload = [@./a.usda@</A>, @./b.usda@</B>]\n) \
         { def \"D\" { def \"L\" { def \"K\" {} } } }\n",
    )?;
    stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Payload)?)?;
    Ok(stage)
}

/// The text of a clip layer whose `/Clip/K.x` is 5.
const CLIP_OF_FIVE: &str = "def \"Clip\" { def \"K\" { int x.timeSamples = { 1: 5, 2: 5 } } }";

/// Asking where an opinion would stand leaves the stage depending on the clips
/// it reads: an edit of the clip layer is still noticed, where the write asked
/// about would bring in the clips of another layer.
#[test]
fn standing_keeps_clips() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = clips_behind_write(&dir, CLIP_OF_FIVE)?;
    let time = usd::TimeCode::new(1.0);
    let attr = stage.attribute("/P/D/L/K.x")?;
    assert_eq!(attr.get_at::<i32>(time)?, Some(3));
    let above = attr.shadowing_opinion_at(time)?.expect("the clips of the source");
    assert_eq!(above.path.as_str(), "/A/S/K.x");
    let (notices, _sink) = capture_complete(&stage);
    stage.edit_layer(&identifier_by_leaf(&stage, "real.usda"), |edit| {
        let samples = vec![(1.0, vt::Value::Int(9)), (2.0, vt::Value::Int(9))];
        edit.data_mut()
            .set_field(&sdf::path("/Clip/K.x")?, "timeSamples", vt::Value::TimeSamples(samples));
        Ok(())
    })?;
    assert_eq!(attr.get_at::<i32>(time)?, Some(9));
    assert_eq!(
        notices.borrow().resynced.len() + notices.borrow().changed_info_only.len(),
        1
    );
    Ok(())
}

/// A question about a write reads a clip that only the write would bring in,
/// and that failed to load before, once the clip is repaired and the stage
/// changes.
#[test]
fn standing_retries_clip() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = clips_behind_write(&dir, "not a prim")?;
    let time = usd::TimeCode::new(1.0);
    let attr = stage.attribute("/P/D/L/K.x")?;
    assert_eq!(attr.get_at::<i32>(time)?, Some(3));
    assert!(!matches!(attr.shadowing_opinion_at(time), Ok(Some(_))));
    fs::write(dir.path().join("clip.usda"), format!("#usda 1.0\n{CLIP_OF_FIVE}\n"))?;
    stage.root_layer().edit(|edit| {
        sdf::PrimSpec::new(edit.data_mut(), "/Other", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    let above = attr.shadowing_opinion_at(time)?.expect("the clips of the source");
    assert_eq!(above.path.as_str(), "/A/S/K.x");
    attr.set_at(7, time)?;
    assert_eq!(attr.get_at::<i32>(time)?, Some(5));
    Ok(())
}

/// An opinion written at a site that holds no spec is read, where the prim's
/// index keeps the culled node for the class that came through it.
#[test]
fn culled_origin_standing() -> Result<()> {
    for (arc, expected) in [("inherits", Stands::Under("/Cls/D.x")), ("specializes", Stands::Read)] {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("e.usda"),
            format!("#usda 1.0\nclass \"Cls\" {{}}\ndef \"E\" ({arc} = </Cls>) {{}}\n"),
        )?;
        let stage = open_text(
            &dir,
            r#"#usda 1.0
def "P" (references = @./e.usda@</E>) { def "D" {} }
class "Cls" { def "D" { int x = 5 } }
"#,
        )?;
        stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/P")?, EditTargetArc::Reference)?)?;
        check_standing(&stage, "/P/D.x", None, expected, arc)?;
    }
    Ok(())
}

/// A target or expression that lands on a path a relocation owns is dropped
/// where the content itself, kept through a variant, composes there (C++
/// 26.08). One authored through an arc beneath a relocation's source inside a
/// variant keeps the source's path.
#[test]
fn relocation_owned_targets() -> Result<()> {
    let lib = r#"
def "Lib" {
    int v = 8
    rel r = </Lib/K>
    pathExpression e = "/Lib/K"
    def "K" {}
}
"#;
    let owned = r#"
def "View" (
    prepend variantSets = "w"
    variants = { string w = "y" }
) {
    variantSet "w" = {
        "y" (references = </A>) {}
    }
}
def "A" {
    def "New" (references = ARC) {}
}
"#;
    let beneath = r#"
def "A" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            def "Old" {
                def "Mount" (references = </Lib>) {}
            }
        }
    }
}
"#;
    let spare = "</View/Spare>: </View/New>";
    let cases = [
        (spare, owned.replace("ARC", "</Lib>"), "/View/New", None),
        (spare, owned.replace("ARC", "@./lib.usda@</Lib>"), "/View/New", None),
        (
            "</A/Old>: </A/New>",
            beneath.to_owned(),
            "/A/New/Mount",
            Some("/A/Old/Mount/K"),
        ),
    ];
    for (pairs, body, prim, target) in cases {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("lib.usda"), format!("#usda 1.0{lib}"))?;
        let stage = open_text(&dir, &format!("{}{body}{lib}", relocates(pairs)))?;
        assert_eq!(stage.attribute(format!("{prim}.v"))?.get::<i32>()?, Some(8), "{prim}");
        assert_eq!(child_names(&stage, prim)?, ["K"], "{prim}");
        assert_eq!(
            target_names(&stage, &format!("{prim}.r"))?,
            Vec::from_iter(target),
            "{prim}"
        );
        let e = stage.attribute(format!("{prim}.e"))?.get::<sdf::PathExpression>()?;
        assert_eq!(e.expect("a value").to_string(), target.unwrap_or_default(), "{prim}");
    }
    Ok(())
}

/// A child an arc brings to a path that a relocation owns is deleted by a
/// relocate, as C++ 26.08 deletes it, whether or not the relocation brings the
/// child too. The arc's layer keeps its spec.
#[test]
fn relocation_owned_delete() -> Result<()> {
    let body = r#"
def "View" (
    prepend variantSets = "w"
    variants = { string w = "y" }
) {
    variantSet "w" = {
        "y" (references = </A>) {}
    }
}
def "A" {
    SPARE
    def "New" (references = @./lib.usda@</Lib>) {}
}
"#;
    for spare in ["", r#"def "Spare" { def "K" {} }"#] {
        let dir = tempfile::tempdir()?;
        let lib = dir.path().join("lib.usda");
        fs::write(&lib, "#usda 1.0\ndef \"Lib\" {\n    def \"K\" {}\n}\n")?;
        let text = format!("{}{body}", relocates("</View/Spare>: </View/New>"));
        let stage = open_text(&dir, &text.replace("SPARE", spare))?;
        assert_eq!(child_names(&stage, "/View/New")?, ["K"], "{spare}");
        let mut editor = usd::NamespaceEditor::new(&stage);
        editor.delete_prim("/View/New/K")?;
        editor.apply()?;
        assert!(child_names(&stage, "/View/New")?.is_empty(), "{spare}");
        assert_eq!(authored_relocates(&stage), ["/View/Spare: /View/New", "/View/New/K: "]);
        let lib = Stage::open(lib.to_str().unwrap())?;
        assert_eq!(child_names(&lib, "/Lib")?, ["K"]);
    }
    Ok(())
}

/// A prim that holds an arc to a child of another prim, or to a prim another
/// layer relocates, is renamed and deleted by its own specs, with no relocate,
/// as in C++ 26.08. The arcs above that child bring content too.
#[test]
fn subroot_arc_edits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), format!("#usda 1.0\n{text}\n"));
    write("model.usda", r#"def "Model" (references = @./base.usda@</Base>) {}"#)?;
    write("base.usda", r#"def "Base" { def "Geom" { def "M" {} } }"#)?;
    write(
        "moved.usda",
        r#"(relocates = { </Model/Old>: </Model/Geom> })
def "Model" (references = </Base>) {}
def "Base" { def "Old" { def "M" {} } }"#,
    )?;
    for lib in ["model.usda", "moved.usda"] {
        let arc = format!("(references = @./{lib}@</Model/Geom>) {{}}");
        let stage = open_text(
            &dir,
            &format!("#usda 1.0\ndef \"Ref\" {arc}\ndef \"W\" {{ def \"Ref\" {arc} }}\n"),
        )?;
        assert_eq!(child_names(&stage, "/W/Ref")?, ["M"], "{lib}");
        let mut editor = usd::NamespaceEditor::new(&stage);
        editor.move_prim("/Ref", "/Ref2")?;
        editor.delete_prim("/W/Ref")?;
        editor.apply()?;
        assert_eq!(child_names(&stage, "/Ref2")?, ["M"], "{lib}");
        assert!(!stage.prim("/Ref")?.is_valid()?, "{lib}");
        assert!(child_names(&stage, "/W")?.is_empty(), "{lib}");
        assert!(authored_relocates(&stage).is_empty(), "{lib}");
    }
    Ok(())
}

/// An edit through a reference renames a prim of the referenced layer that
/// holds an arc to a child of another prim by moving its spec there, with no
/// relocate. C++ 26.08 takes no such edit target.
#[test]
fn subroot_arc_mapped() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), format!("#usda 1.0\n{text}\n"));
    write(
        "asset.usda",
        r#"def "A" { def "Ref" (references = @./model.usda@</Model/Geom>) {} }"#,
    )?;
    write("model.usda", r#"def "Model" (references = @./base.usda@</Base>) {}"#)?;
    write("base.usda", r#"def "Base" { def "Geom" { def "M" {} } }"#)?;
    let stage = open_text(&dir, "#usda 1.0\ndef \"W\" (references = @./asset.usda@</A>) {}\n")?;
    stage.set_edit_target(stage.edit_target_for_node(&sdf::path("/W")?, usd::EditTargetArc::Reference)?)?;
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/W/Ref", "/W/Ref2")?;
    editor.apply()?;
    assert_eq!(child_names(&stage, "/W")?, ["Ref2"]);
    assert_eq!(child_names(&stage, "/W/Ref2")?, ["M"]);
    let asset = Stage::open(dir.path().join("asset.usda").to_str().unwrap())?;
    assert!(authored_relocates(&asset).is_empty());
    Ok(())
}

/// A batch that moves a relocated prim back to its first path drops the
/// relocate. A later edit of the prim authors another only where an arc brings
/// content to that path, as C++ 26.08 applies the edits in turn.
#[test]
fn relocate_back_then_edit() -> Result<()> {
    let cases = [
        ("", None, vec![]),
        ("", Some("/P/X"), vec![]),
        (r#"def "Old" { def "M" {} }"#, None, vec!["/P/Old: "]),
        (r#"def "Old" { def "M" {} }"#, Some("/P/X"), vec!["/P/Old: /P/X"]),
    ];
    for (source, dst, expected) in cases {
        let dir = tempfile::tempdir()?;
        let head = relocates("</P/Old>: </P/New>");
        let text = format!("{head}\ndef \"P\" (references = </S>) {{ def \"New\" {{}} }}\ndef \"S\" {{ {source} }}\n");
        let stage = open_text(&dir, &text)?;
        let mut editor = usd::NamespaceEditor::new(&stage);
        editor.move_prim("/P/New", "/P/Old")?;
        match dst {
            Some(dst) => editor.move_prim("/P/Old", dst)?,
            None => editor.delete_prim("/P/Old")?,
        };
        editor.apply()?;
        assert_eq!(authored_relocates(&stage), expected, "{source} {dst:?}");
        let names: &[&str] = if dst.is_some() { &["X"] } else { &[] };
        assert_eq!(child_names(&stage, "/P")?, names, "{source} {dst:?}");
    }
    Ok(())
}

/// A relocate's target is moved, as in C++ 26.08, where an ancestor's arc
/// brings content to the same path but the relocate brings none, or where that
/// content crosses another relocate. The content stays at the old path.
#[test]
fn shadowed_relocate_target_moves() -> Result<()> {
    let cases = [
        (
            relocates("</P/Old>: </P/New>"),
            r#"over "New" {}"#,
            r#"def "New" {}"#,
            ("/P/New", "/P/X"),
            vec!["/P/Old: /P/X"],
            ("/P", ["New", "X"]),
        ),
        (
            relocates("</P/Old>: </P/New>, </P/New/A>: </P/New/B>"),
            "",
            r#"def "Old" { def "A" {} def "B" {} }"#,
            ("/P/New/B", "/P/New/X"),
            vec!["/P/Old: /P/New", "/P/New/A: /P/New/X"],
            ("/P/New", ["B", "X"]),
        ),
    ];
    for (head, local, source, (src, dst), expected, (parent, names)) in cases {
        let dir = tempfile::tempdir()?;
        let text = format!("{head}\ndef \"P\" (references = </S>) {{ {local} }}\ndef \"S\" {{ {source} }}\n");
        let stage = open_text(&dir, &text)?;
        let mut editor = usd::NamespaceEditor::new(&stage);
        editor.move_prim(src, dst)?;
        editor.apply()?;
        assert_eq!(authored_relocates(&stage), expected, "{src}");
        let mut found = child_names(&stage, parent)?;
        found.sort();
        assert_eq!(found, names, "{src}");
    }
    Ok(())
}

/// A batch deletes a prim whose relocate an earlier move of its parent folded
/// away, by a relocate of its own.
#[test]
fn relocate_folded_by_parent() -> Result<()> {
    let head = relocates("</P/Old/K>: </P/New/K>");
    let text = format!(
        r#"{head}
def "P" (references = </S>) {{ def "New" (references = </R>) {{}} }}
def "S" {{}}
def "R" {{ def "K" {{}} }}
"#
    );
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, &text)?;
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/P/New", "/P/Old")?;
    editor.delete_prim("/P/Old/K")?;
    editor.apply()?;
    assert_eq!(authored_relocates(&stage), ["/P/Old/K: "]);
    assert_eq!(child_names(&stage, "/P")?, ["Old"]);
    assert!(child_names(&stage, "/P/Old")?.is_empty());
    Ok(())
}

/// A relocate's target that holds only specs of its own is moved and deleted by
/// changing the relocate with them, as in C++ 26.08. One that holds nothing is
/// no prim to delete.
#[test]
fn empty_relocate_target_edits() -> Result<()> {
    let text = |new: &str| {
        let head = relocates("</P/Old>: </P/New>");
        format!("{head}\ndef \"P\" (references = </S>) {{ {new} }}\ndef \"S\" {{}}\n")
    };
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, &text(r#"def "New" {}"#))?;
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/P/New", "/P/Other")?;
    editor.apply()?;
    assert_eq!(child_names(&stage, "/P")?, ["Other"]);
    assert_eq!(authored_relocates(&stage), ["/P/Old: /P/Other"]);
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.delete_prim("/P/Other")?;
    editor.apply()?;
    assert!(child_names(&stage, "/P")?.is_empty());
    assert_eq!(authored_relocates(&stage), ["/P/Old: "]);

    let stage = open_text(&dir, &text(""))?;
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.delete_prim("/P/New")?;
    assert!(matches!(
        editor.apply(),
        Err(usd::NamespaceEditError::SourceNotFound(_))
    ));

    // The first edit takes the only prim beneath the `over`, which goes too.
    let head = relocates("</P/Old>: </P/New>");
    let stage = open_text(
        &dir,
        &format!("{head}\ndef \"P\" {{ over \"New\" {{ def \"C\" {{}} }} }}\n"),
    )?;
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_prim("/P/New/C", "/P/C")?;
    editor.delete_prim("/P/New")?;
    assert!(matches!(
        editor.apply(),
        Err(usd::NamespaceEditError::SourceNotFound(_))
    ));
    Ok(())
}

/// A class arc implied across a relocation, a payload or a variant targets the
/// path its class maps to there (C++ `_DetermineInheritPath`). The names and
/// values are those C++ 26.08 composes.
#[test]
fn implied_class_paths() -> Result<()> {
    let scenes = [
        (
            "a specialize whose target inherits what it reaches",
            "</P0/C>: </P0/T>",
            r#"
over "P0" (
    references = </P4>
    specializes = </P4>
) {
}
def "P4" {
    def "C" (
        inherits = </P5>
        instanceable = true
        prepend variantSets = "v"
        variants = { string v = "x" }
    ) {
        variantSet "v" = {
            "x" {
                def "T" (inherits = </P5>) {
                }
            }
        }
    }
}
over "P5" {
    def "T" {
        int val = 15
    }
}
def "Ext2" (references = </P0/T/T/T>) {
}"#,
            "/Ext2",
            &[] as &[&str],
            Some(15),
        ),
        (
            "a relocated prim specializes beneath a variant",
            "</A/Old>: </A/New>",
            r#"
def "A" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            over "Old" (specializes = </B>) {}
        }
    }
}
def "B" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            int val = 6
        }
    }
}
"#,
            "/A/New",
            &[] as &[&str],
            Some(6),
        ),
        (
            "a class of a payload to a child",
            "</A/S>: </A/C>, </Cls/C/S>: </Cls/S>",
            r#"
def "A" (
    inherits = </B>
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" (payload = </B/C>) {}
    }
}
def "B" (
    inherits = </Cls>
    payload = </Cls/C>
) {}
over "Cls" {
    def "C" {
        def "C" {
            int val = 5
        }
    }
}
"#,
            "/A/C",
            &[],
            None,
        ),
        (
            "a class beneath a specialized child",
            "</Base/S>: </Base/C/S>",
            r#"
def "A" (specializes = </Base/C>) {}
def "Base" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            over "S" (inherits = </Cls>) {}
        }
    }
}
def "Cls" {
    def "T" {}
}
"#,
            "/A/S",
            &["T"],
            None,
        ),
        (
            "a missing class beneath two relocations",
            "</A/S/C>: </A/T>, </B/S/C>: </B/T>",
            r#"
def "A" (inherits = </B>) {}
def "B" (payload = </Base>) {}
def "Base" (specializes = </Missing>) {}
"#,
            "/A",
            &["T"],
            None,
        ),
    ];
    for (name, pairs, body, path, children, value) in scenes {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
        assert_eq!(sorted_child_names(&stage, path)?, children, "{name}");
        let attribute = stage.attribute(sdf::path(path)?.append_property("val")?)?;
        assert_eq!(attribute.get::<i32>()?, value, "{name}");
    }
    Ok(())
}

/// An arc whose selected variant alone defines the prim is the arc that brings
/// the prim in, so an edit target through it lands in that variant.
#[test]
fn arc_target_variant_child() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "A" (references = </Base>) {}
def "Base" (
    prepend variantSets = "v"
    variants = { string v = "x" }
) {
    variantSet "v" = {
        "x" {
            def "C" {}
        }
    }
}
"#,
    )?;
    let child = sdf::path("/A/C")?;
    let target = stage.edit_target_for_node(&child, EditTargetArc::Reference)?;
    assert_eq!(target.map_to_spec_path(&child), Some(sdf::path("/Base{v=x}C")?));
    Ok(())
}

/// A prim a relocation brings from a variant keeps the class it is authored
/// with there.
#[test]
fn class_at_relocated_variant() -> Result<()> {
    for arc in ["inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        let body = format!(
            r#"
def "A" (
    prepend variantSets = "v"
    variants = {{ string v = "x" }}
) {{
    variantSet "v" = {{
        "x" {{
            def "Old" ({arc} = </Base>) {{}}
        }}
    }}
}}
def "Base" {{
    int v = 8
    def "K" {{}}
}}
"#
        );
        let stage = open_text(&dir, &format!("{}{body}", relocates("</A/Old>: </A/New>")))?;
        assert_eq!(stage.attribute("/A/New.v")?.get::<i32>()?, Some(8), "{arc}");
        assert_eq!(child_names(&stage, "/A/New")?, ["K"], "{arc}");
    }
    Ok(())
}

/// A class beneath the prim that references it back has no path of its own on
/// the referencing side, so no arc is implied to the prim standing there (C++
/// `MapSourceToTarget`).
#[test]
fn implied_class_owned_path() -> Result<()> {
    for arc in ["inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("asset.usda"),
            format!(
                r#"#usda 1.0
def "A" {{
    def "P" ({arc} = </View/C>) {{}}
}}
class "View" {{
    class "C" {{
        int v = 1
    }}
}}
"#
            ),
        )?;
        let stage = open_text(
            &dir,
            r#"#usda 1.0
def "View" (references = @./asset.usda@</A>) {
    def "C" {
        int v = 9
        def "K" {}
    }
}
"#,
        )?;
        assert_eq!(stage.attribute("/View/P.v")?.get::<i32>()?, Some(1), "{arc}");
        assert!(child_names(&stage, "/View/P")?.is_empty(), "{arc}");
    }
    Ok(())
}

/// What a class holds beneath the inheriting prim's namespace is named where a
/// reference to a prim below that one puts it: values, targets, notices and
/// edits (C++ 26.08).
#[test]
fn implied_class_subroot() -> Result<()> {
    for reference in ["references", "payload"] {
        for class in ["inherits", "specializes"] {
            let case = format!("{reference} {class}");
            let dir = tempfile::tempdir()?;
            fs::write(
                dir.path().join("asset.usda"),
                format!(
                    r#"#usda 1.0
class "C" {{
    def "P" {{}}
}}
def "A" ({class} = </C>) {{
    def "P" {{}}
}}
"#
                ),
            )?;
            let stage = open_text(
                &dir,
                &format!(
                    r#"#usda 1.0
def "View" ({reference} = @./asset.usda@</A/P>) {{}}
over "C" {{
    over "P" {{
        int v = 9
        rel r = </C/P/K>
        int c.connect = </C/P/K.o>
        pathExpression q = "/C/P/K"
        def "K" {{}}
    }}
}}
"#
                ),
            )?;
            assert_eq!(stage.attribute("/View.v")?.get::<i32>()?, Some(9), "{case}");
            assert_eq!(target_names(&stage, "/View.r")?, ["/View/K"], "{case}");
            let connections = stage.attribute("/View.c")?.connections()?;
            assert_eq!(connections, [sdf::path("/View/K.o")?], "{case}");
            let q = stage.attribute("/View.q")?.get::<sdf::PathExpression>()?;
            assert_eq!(q.expect("a value").to_string(), "/View/K", "{case}");

            let (notices, _sink) = capture_notices(&stage);
            stage.attribute("/C/P.v")?.set(11)?;
            let info = notices.borrow().changed_info_only.clone();
            assert!(info.contains(&sdf::path("/View.v")?), "{case}: {info:?}");
        }
    }
    Ok(())
}

/// A class implied across a reference with a time offset is read at its own
/// layer's times (C++ `PcpMapFunction::ImpliedClass` keeps the class arc's
/// offset).
#[test]
fn implied_class_offset() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("asset.usda"),
        "#usda 1.0\ndef \"A\" (inherits = </C>) {}\nclass \"C\" {}\n",
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "View" (references = @./asset.usda@</A> (offset = 10; scale = 2)) {}
class "C" {
    double v.timeSamples = { 1: 9, 2: 11 }
}
"#,
    )?;
    let samples = stage
        .attribute("/View.v")?
        .time_samples()?
        .expect("the class's samples");
    assert_eq!(samples.iter().map(|sample| sample.0).collect::<Vec<_>>(), [1.0, 2.0]);
    Ok(())
}

/// A class's target beneath a relocated prim is named by the relocation that
/// put the prim there, where another one owns the path above it (C++ 26.08).
#[test]
fn implied_class_crossed_relocates() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let asset = r#"
class "C" {
    def "Z" {}
    def "B" {
        def "K" {
            int val = 1
        }
    }
}
def "A" (inherits = </C>) {}
"#;
    fs::write(
        dir.path().join("asset.usda"),
        format!("{}{asset}", relocates("</A/B/K>: </A/W>")),
    )?;
    let body = r#"
def "View" (references = @./asset.usda@</A>) {}
class "C" {
    rel r = </C/B/K>
    pathExpression e = "/C/B/K"
}
"#;
    let pairs = "</View/Z>: </View/B>, </View/W>: </View/B/K>";
    let stage = open_text(&dir, &format!("{}{body}", relocates(pairs)))?;
    assert_eq!(stage.composition_errors().len(), 0);
    assert_eq!(stage.attribute("/View/B/K.val")?.get::<i32>()?, Some(1));
    assert_eq!(target_names(&stage, "/View.r")?, ["/View/B/K"]);
    let e = stage.attribute("/View.e")?.get::<sdf::PathExpression>()?;
    assert_eq!(e.expect("a value").to_string(), "/View/B/K");
    Ok(())
}

/// A relocation into a prim its source inherits from is a cycle: the relocated
/// prim holds the child it is, and that child nothing (C++ 26.08).
#[test]
fn relocation_cycle_ends() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"
def "P0" (references = </P2>) {
    def "S" {}
}
def "P2" {
    def "C" (inherits = </P2/S>) {}
}
"#;
    let stage = open_text(&dir, &format!("{}{body}", relocates("</P0/C>: </P0/S/C>")))?;
    assert_eq!(child_names(&stage, "/P0/S/C")?, ["C"]);
    assert!(child_names(&stage, "/P0/S/C/C")?.is_empty());
    let errors = stage.composition_errors();
    assert!(
        errors
            .iter()
            .any(|error| matches!(error, pcp::CompositionDiagnostic::ArcCycle(_))),
        "{errors:?}"
    );
    Ok(())
}

/// A relocation in the namespace of a reference's target is implied to the
/// namespace of the prim that authors the reference. There it moves `/P2/C/S`
/// to `/P2/C`, the prim above it, which is a cycle (C++ 26.08).
#[test]
fn implied_relocation_cycle() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let body = r#"#usda 1.0
(
    relocates = {
        </P2/S>: </P2/C/S>,
        </P4/S>: </P4/C>
    }
)
def "P2" (references = </P4>) {}
"#;
    let stage = open_text(&dir, body)?;
    stage.prim("/P2/C")?.child_names()?;
    let errors = stage.composition_errors();
    let relocated = errors.iter().any(|error| match error {
        pcp::CompositionDiagnostic::ArcCycle(cycle) => {
            cycle.composing.as_str() == "/P2/C" && cycle.hops.last().is_some_and(|hop| hop.path.as_str() == "/P2/C/S")
        }
        _ => false,
    });
    assert!(relocated, "{errors:?}");
    Ok(())
}

/// A specializes that a root-level arc already brings still implies the classes
/// beneath it upward (C++ 26.08).
#[test]
fn placeholder_implies_classes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("b.usda"),
        r#"#usda 1.0
over "P1" (inherits = </P3>) {
    over "T" (
        variants = { string v = "x" }
        prepend variantSets = "v"
    ) {
        over "C" (prepend variantSets = "v") {
            variantSet "v" = {
                "x" (specializes = </P1/C/T>) {}
            }
        }
        def "S" (payload = </P2/S>) {}
        variantSet "v" = {
            "x" (payload = </P2>) {}
        }
    }
}
def "P2" {
    def "S" (
        variants = { string v = "x" }
        prepend variantSets = "v"
    ) {
        variantSet "v" = {
            "x" (specializes = </P2/C>) {}
        }
    }
}
def "P3" {
    def "C" (inherits = </P3/T>) {}
}
"#,
    )?;
    let body = r#"#usda 1.0
def "P0" {
    over "S" {
        def "C" (
            inherits = </P0/T>
            payload = @./b.usda@</P1/C>
        ) {}
    }
    over "T" {
        def "T" {
            int val = 7
            def "K" {}
        }
    }
}
"#;
    let stage = open_text(&dir, body)?;
    assert_eq!(child_names(&stage, "/P0/S/C/S")?, ["K"]);
    assert_eq!(stage.attribute("/P0/S/C/S.val")?.get::<i32>()?, Some(7));
    Ok(())
}

/// A class an asset names like a prim above the reference to it is not implied
/// to that prim, which would hold itself (C++ `_CheckForCycle`). The cycle is
/// reported once, and goes when the arc is retargeted.
#[test]
fn implied_class_cycle() -> Result<()> {
    for arc in ["inherits", "specializes"] {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("asset.usda"),
            format!(
                r#"#usda 1.0
def "A" {{
    def "P" ({arc} = </World>) {{}}
}}
class "World" {{
    int v = 1
}}
class "Alt" {{
    int v = 7
}}
"#
            ),
        )?;
        let stage = open_text(
            &dir,
            r#"#usda 1.0
def "World" {
    int v = 9
    def "View" (references = @./asset.usda@</A>) {}
}
class "Alt" {
    def "Restored" {}
}
"#,
        )?;
        let read = || -> Result<_> {
            Ok((
                stage.attribute("/World/View/P.v")?.get::<i32>()?,
                child_names(&stage, "/World/View/P")?,
                stage
                    .composition_errors()
                    .iter()
                    .map(|error| matches!(error, pcp::CompositionDiagnostic::ArcCycle(_)))
                    .collect::<Vec<_>>(),
            ))
        };
        assert_eq!(read()?, (Some(1), vec![], vec![true]), "{arc}");
        let asset = identifier_by_leaf(&stage, "asset.usda");
        let field = match arc {
            "inherits" => sdf::FieldKey::InheritPaths,
            _ => sdf::FieldKey::Specializes,
        };
        for (target, expected) in [
            ("/Alt", (Some(7), vec!["Restored".to_owned()], vec![])),
            ("/World", (Some(1), vec![], vec![true])),
        ] {
            let list = vt::Value::PathListOp(sdf::PathListOp::explicit([sdf::path(target)?]));
            stage.layer(&asset)?.expect("loaded").edit(|edit| {
                edit.data_mut().set_field(&sdf::path("/A/P")?, field.as_str(), list);
                Ok(())
            })?;
            assert_eq!(read()?, expected, "{arc} {target}");
        }
    }
    Ok(())
}

/// A clip set supplies values only where its `primPath` is the absolute path of
/// a prim, held as a string; the expectations are what C++ 26.08 reads.
#[test]
fn clip_set_prim_path() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("clip.usda"),
        "#usda 1.0\ndef \"P\" { int x.timeSamples = { 1: 5, 2: 6 } }\n",
    )?;
    for (prim_path, sourced) in [
        ("string primPath = \"/P\"", true),
        ("", false),
        ("string primPath = \"\"", false),
        ("string primPath = \"P\"", false),
        ("string primPath = \"/P.x\"", false),
        ("string primPath = \"/\"", false),
        ("string primPath = \"/P//\"", false),
        ("string primPath = \"/P{v=a}\"", false),
        ("token primPath = \"/P\"", false),
        ("asset primPath = @/P@", false),
    ] {
        let stage = open_text(
            &dir,
            &format!(
                "#usda 1.0\ndef \"P\" (\nclips = {{\ndictionary default = {{\n\
                 asset[] assetPaths = [@./clip.usda@]\ndouble2[] active = [(0, 0)]\n{prim_path}\n}}\n}}\n) {{ int x }}\n"
            ),
        )?;
        let attr = stage.attribute("/P.x")?;
        let read = attr.get_at::<i32>(usd::TimeCode::new(1.0))?;
        assert_eq!(read, sourced.then_some(5), "{prim_path:?}");
        assert_eq!(attr.might_be_time_varying()?, sourced, "{prim_path:?}");
    }
    Ok(())
}
