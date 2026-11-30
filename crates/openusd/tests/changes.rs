//! Composition-invalidation tests: the surgical cache invalidation that
//! `pcp::Changes` drives from a layer's `sdf::ChangeList` — an authoring call
//! drops only the affected prim indices, with a "blow the world" fallback for
//! layer-stack edits. The change-record derivation itself
//! (`sdf::ChangeList::from_overlay`) is unit-tested in `src/sdf/change.rs`.

use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::mem;
use std::path::Path as FsPath;
use std::rc::Rc;

use openusd::Result;
use openusd::{gf, pcp, sdf, tf, usd, vt};

#[test]
fn change_list_entry_dedups() {
    let mut cl = sdf::ChangeList::new();
    let p = sdf::Path::abs_root();
    cl.entry_mut(&p).flags |= sdf::ChangeFlags::ADD_NON_INERT_PRIM;
    cl.entry_mut(&p).note("specifier", sdf::FieldChange::Value);
    assert_eq!(cl.entries().len(), 1);
    assert!(cl.entries()[0].1.flags.contains(sdf::ChangeFlags::ADD_NON_INERT_PRIM));
    assert!(cl.entries()[0].1.changed("specifier"));
}

#[test]
fn change_list_empty_until_entry() {
    let mut cl = sdf::ChangeList::new();
    assert!(cl.is_empty());
    cl.entry_mut(&sdf::Path::abs_root());
    assert!(!cl.is_empty());
}

fn open_in_memory() -> usd::Stage {
    usd::Stage::builder().in_memory("anon.usda").expect("in-memory stage")
}

fn exists(stage: &usd::Stage, path: &str) -> bool {
    stage.prim(path).unwrap().is_valid().unwrap()
}

/// The revision of the prim index cached at `path`.
fn revision(stage: &usd::Stage, path: &str) -> Option<u64> {
    stage.index_revision(&sdf::path(path).unwrap())
}

fn child_names(stage: &usd::Stage, path: &str) -> Vec<String> {
    stage
        .prim(path)
        .unwrap()
        .child_names()
        .unwrap()
        .into_iter()
        .map(String::from)
        .collect()
}

/// The composed-change path channels a [`usd::CommittedChange`] reports,
/// accumulated across every notice an edit publishes.
#[derive(Default, Debug)]
struct Notices {
    resynced: Vec<sdf::Path>,
    changed_info_only: Vec<sdf::Path>,
    asset_paths_resynced: Vec<sdf::Path>,
}

/// Installs a sink recording all three channels, so a test can pin what an
/// `expressionVariables` edit publishes as well as what it invalidates.
fn capture_notices(stage: &usd::Stage) -> Rc<RefCell<Notices>> {
    let notices = Rc::new(RefCell::new(Notices::default()));
    let sink = notices.clone();
    stage
        .add_sink(move |_stage: &usd::Stage, change: &usd::CommittedChange<'_>| {
            let mut n = sink.borrow_mut();
            n.resynced.extend(change.resynced.iter().cloned());
            n.changed_info_only.extend(change.changed_info_only.iter().cloned());
            n.asset_paths_resynced
                .extend(change.asset_paths_resynced.iter().cloned());
        })
        .unwrap();
    notices
}

/// Parses each of `paths`, for comparing a captured channel against literals.
fn paths(paths: &[&str]) -> Vec<sdf::Path> {
    paths.iter().map(|p| sdf::path(p).expect("valid path")).collect()
}

/// The identifier of the loaded layer whose file name is `leaf`.
fn identifier_by_leaf(stage: &usd::Stage, leaf: &str) -> String {
    stage
        .layer_identifiers()
        .into_iter()
        .find(|id| FsPath::new(id).ends_with(leaf))
        .expect("layer is loaded")
}

/// Warm two sibling prim indices, author at one — the other must stay indexed.
#[test]
fn author_keeps_sibling_indexed() {
    let stage = open_in_memory();
    stage.define_prim("/Foo").unwrap().set_type_name("Xform").unwrap();
    stage.define_prim("/Bar").unwrap().set_type_name("Xform").unwrap();

    let _ = stage.prim("/Foo").unwrap().type_name().unwrap();
    let _ = stage.prim("/Bar").unwrap().type_name().unwrap();
    assert!(stage.is_indexed(&sdf::path("/Foo").unwrap()));
    let bar = revision(&stage, "/Bar");
    assert!(bar.is_some());

    stage.override_prim("/Foo").unwrap().set_kind("component").unwrap();

    assert_eq!(
        revision(&stage, "/Bar"),
        bar,
        "/Bar's index must not be dropped when authoring at /Foo",
    );
}

/// A `typeName` or `kind` edit resyncs the prim in the notice, as C++
/// `UsdStage` recomposes it, while its index stays: neither field
/// restructures composition.
#[test]
fn type_kind_resync() -> Result<()> {
    let stage = open_in_memory();
    stage.define_prim("/Foo")?.set_type_name("Xform")?;
    stage.define_prim("/Foo/Child")?;
    let _ = stage.prim("/Foo")?.type_name()?;
    let foo = revision(&stage, "/Foo");
    let notices = capture_notices(&stage);

    stage.prim("/Foo")?.set_type_name("Scope")?;
    stage.prim("/Foo")?.set_kind("component")?;
    let _ = stage.prim("/Foo")?.type_name()?;

    assert_eq!(revision(&stage, "/Foo"), foo, "the index stays");
    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/Foo", "/Foo"]));
    assert!(notices.changed_info_only.is_empty(), "{:?}", notices.changed_info_only);
    Ok(())
}

/// A `fallbackPrimTypes` edit resyncs the whole stage from the root layer,
/// which the stage reads it from, and nothing from a sublayer, which it
/// does not.
#[test]
fn fallback_types_resync() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("sub.usda"), "#usda 1.0\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\n\ndef \"A\"\n{\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let _ = stage.prim("/A")?.type_name()?;
    let notices = capture_notices(&stage);

    let mut fallbacks = vt::Dictionary::new();
    fallbacks.insert("Light".into(), vt::Value::token_vec(["Scope"]));
    for (leaf, resyncs) in [("sub.usda", false), ("root.usda", true)] {
        stage.edit_layer(&identifier_by_leaf(&stage, leaf), |e| {
            e.pseudo_root_mut()?
                .set("fallbackPrimTypes", vt::Value::Dictionary(fallbacks.clone()));
            Ok(())
        })?;
        let resynced = mem::take(&mut notices.borrow_mut().resynced);
        assert_eq!(
            resynced.contains(&sdf::Path::abs_root()),
            resyncs,
            "{leaf}: {resynced:?}"
        );
    }
    Ok(())
}

/// A significant change at an ancestor invalidates a self-root-only descendant.
///
/// `/Foo/Bar`'s sole node is the skipped self-Root, so it registers only in the
/// layer-agnostic `by_path` map and never appears in the per-layer subtree
/// lookup. The literal-path subtree drop in `fanout_significant` still reaches
/// it, because it is a namespace descendant of the changed `/Foo`, so it
/// recomposes.
#[test]
fn significant_at_ancestor_drops_descendant() {
    let stage = open_in_memory();
    stage.define_prim("/Foo").unwrap().set_type_name("Xform").unwrap();
    stage.define_prim("/Foo/Bar").unwrap().set_type_name("Xform").unwrap();

    let _ = stage.prim("/Foo").unwrap().type_name().unwrap();
    let _ = stage.prim("/Foo/Bar").unwrap().type_name().unwrap();
    assert!(stage.is_indexed(&sdf::path("/Foo").unwrap()));
    assert!(stage.is_indexed(&sdf::path("/Foo/Bar").unwrap()));
    let before = revision(&stage, "/Foo/Bar");

    stage.override_prim("/Foo").unwrap().set_instanceable(true).unwrap();

    assert_ne!(
        revision(&stage, "/Foo/Bar"),
        before,
        "a significant change at /Foo must invalidate its self-root-only descendant /Foo/Bar",
    );
}

/// Attribute value writes never invalidate the owning prim's graph.
#[test]
fn attribute_value_keeps_owner_indexed() {
    let stage = open_in_memory();
    let attr = stage
        .define_prim("/A")
        .unwrap()
        .set_type_name("Xform")
        .unwrap()
        .create_attribute("x", "double")
        .unwrap()
        .set(vt::Value::Double(1.0))
        .unwrap();

    let _ = stage.prim("/A").unwrap().type_name().unwrap();
    let before = revision(&stage, "/A");
    assert!(before.is_some());

    let attr = attr.set(vt::Value::Double(2.0)).unwrap();
    assert_eq!(
        revision(&stage, "/A"),
        before,
        "attribute value writes must not invalidate the prim graph",
    );
    assert_eq!(attr.get().unwrap(), Some(vt::Value::Double(2.0)));
}

/// `instanceable` is a significant-promoter: authoring it recomposes the
/// owner.
#[test]
fn set_instanceable_invalidates_owner() {
    let stage = open_in_memory();
    stage.define_prim("/Inst").unwrap().set_type_name("Xform").unwrap();
    stage.define_prim("/Other").unwrap().set_type_name("Xform").unwrap();
    let _ = stage.prim("/Inst").unwrap().type_name().unwrap();
    let _ = stage.prim("/Other").unwrap().type_name().unwrap();
    assert!(stage.is_indexed(&sdf::path("/Inst").unwrap()));
    let inst = revision(&stage, "/Inst");
    let other = revision(&stage, "/Other");

    stage.override_prim("/Inst").unwrap().set_instanceable(true).unwrap();

    assert_ne!(
        revision(&stage, "/Inst"),
        inst,
        "instanceable is a significant-tier field; owner must be invalidated",
    );
    assert_eq!(revision(&stage, "/Other"), other, "unrelated prim must keep its index",);
}

/// Authoring `instanceable` on an ancestor turns an already queried
/// descendant into an instance proxy, and clearing it turns the descendant
/// back.
#[test]
fn instanceable_flips_proxy() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Asset" {
    def "Child" {
        def "Leaf" {}
    }
}
def "Inst" (
    references = </Asset>
)
{
}
"#,
    )?;
    let stage = usd::Stage::open(root.to_str().unwrap())?;
    let leaf = || stage.prim("/Inst/Child/Leaf");
    assert!(!leaf()?.is_instance_proxy()?);

    stage.override_prim("/Inst")?.set_instanceable(true)?;
    assert!(leaf()?.is_instance_proxy()?, "the leaf now sits under an instance");

    stage.override_prim("/Inst")?.set_instanceable(false)?;
    assert!(!leaf()?.is_instance_proxy()?, "and leaves it again");
    Ok(())
}

/// Turning an ancestor's `def` into an `over` undefines a descendant a
/// traversal already composed, and turning it back defines it again.
#[test]
fn specifier_flips_defined() -> Result<()> {
    let stage = open_in_memory();
    for path in ["/A", "/A/B", "/A/B/C"] {
        stage.define_prim(path)?;
    }
    let mut visited = Vec::new();
    stage.traverse(usd::PrimPredicate::DEFAULT, |path| visited.push(path.clone()))?;
    assert!(visited.contains(&sdf::path("/A/B/C")?));
    assert!(stage.prim("/A/B/C")?.is_defined()?);

    let set_specifier = |specifier| -> Result<()> {
        stage.root_layer().edit(|edit| {
            edit.prim_mut(&sdf::path("/A")?)?
                .expect("the prim is authored")
                .set_specifier(specifier);
            Ok(())
        })?;
        Ok(())
    };
    set_specifier(sdf::Specifier::Over)?;
    assert!(!stage.prim("/A/B/C")?.is_defined()?, "an over ancestor undefines it");

    set_specifier(sdf::Specifier::Def)?;
    assert!(
        stage.prim("/A/B/C")?.is_defined()?,
        "and a def ancestor defines it again"
    );
    Ok(())
}

/// `kind` is a spec-only metadata change on an existing prim — the cached
/// index survives, and the new opinion is still visible (live read).
#[test]
fn kind_change_no_op_for_cache() {
    let stage = open_in_memory();
    let prim = stage.define_prim("/A").unwrap().set_type_name("Xform").unwrap();
    let _ = stage.prim("/A").unwrap().type_name().unwrap();
    let before = revision(&stage, "/A");
    assert!(before.is_some());

    prim.set_kind("group").unwrap();

    assert_eq!(
        revision(&stage, "/A"),
        before,
        "spec-only field changes must not invalidate the prim graph",
    );
    assert_eq!(stage.prim("/A").unwrap().kind().unwrap().as_deref(), Some("group"));
}

/// A `defaultPrim` edit evicts only the prims whose composition resolved a
/// reference or payload through the field. Prims that never consulted it — here,
/// every prim on the stage — keep their cached indices.
#[test]
fn default_prim_keeps_unrelated() {
    let stage = open_in_memory();
    stage.define_prim("/World").unwrap().set_type_name("Xform").unwrap();
    stage.define_prim("/Other").unwrap().set_type_name("Xform").unwrap();

    let _ = stage.prim("/World").unwrap().type_name().unwrap();
    let _ = stage.prim("/Other").unwrap().type_name().unwrap();
    assert!(stage.indexed_count() >= 2);
    let count = stage.indexed_count();
    let builds = stage.tally().builds;

    stage.set_default_prim("World").unwrap();

    assert_eq!(
        stage.tally().builds - builds,
        0,
        "no prim resolves an arc through the default, so none is evicted",
    );

    assert_eq!(
        stage.indexed_count(),
        count,
        "no prim resolves an arc through the default, so none is evicted"
    );
    assert_eq!(stage.default_prim().as_deref(), Some("World"));
}

/// `override_prim` on a cached miss invalidates so the over becomes visible.
#[test]
fn override_after_cached_miss() {
    let stage = open_in_memory();
    assert!(!exists(&stage, "/A"));
    assert!(stage.is_indexed(&sdf::path("/A").unwrap()));

    stage.override_prim("/A").unwrap();

    assert!(exists(&stage, "/A"), "inert add must invalidate cached empty index");
}

/// Auto-created ancestor `over`s are recorded so a cached miss on the ancestor
/// path gets invalidated alongside the new leaf.
#[test]
fn define_invalidates_ancestors() {
    let stage = open_in_memory();
    assert!(!exists(&stage, "/A"));
    assert!(!exists(&stage, "/A/B"));

    stage.define_prim("/A/B/C").unwrap().set_type_name("Xform").unwrap();

    assert!(exists(&stage, "/A"), "auto-created /A must be visible");
    assert!(exists(&stage, "/A/B"), "auto-created /A/B must be visible");
    assert!(child_names(&stage, "/A").contains(&"B".to_string()));
    assert!(child_names(&stage, "/A/B").contains(&"C".to_string()));
}

/// `create_attribute` auto-creates the owning prim; the ancestor add must
/// invalidate the cached miss.
#[test]
fn create_attribute_invalidates_owner() {
    let stage = open_in_memory();
    assert!(!exists(&stage, "/Mesh"));

    stage.create_attribute("/Mesh.x", "double").unwrap();

    assert!(
        exists(&stage, "/Mesh"),
        "auto-created owning prim /Mesh must be visible after create_attribute",
    );
}

/// A redundant `define_prim` on an existing prim is a no-op for the cache.
#[test]
fn idempotent_define_preserves_cache() {
    let stage = open_in_memory();
    stage.define_prim("/Foo").unwrap().set_type_name("Xform").unwrap();
    stage.define_prim("/Foo/Child").unwrap();
    let _ = stage.prim("/Foo").unwrap().type_name().unwrap();
    let _ = stage.prim("/Foo/Child").unwrap().type_name().unwrap();
    let foo = revision(&stage, "/Foo");
    let child = revision(&stage, "/Foo/Child");
    assert!(foo.is_some() && child.is_some());

    stage.define_prim("/Foo").unwrap();

    assert_eq!(revision(&stage, "/Foo"), foo);
    assert_eq!(revision(&stage, "/Foo/Child"), child);
}

/// A redundant `override_prim` on an existing spec is a no-op for the cache.
#[test]
fn idempotent_override_preserves_cache() {
    let stage = open_in_memory();
    stage.define_prim("/Foo").unwrap();
    let _ = stage.prim("/Foo").unwrap().type_name().unwrap();
    let before = revision(&stage, "/Foo");
    assert!(before.is_some());

    stage.override_prim("/Foo").unwrap();

    assert_eq!(revision(&stage, "/Foo"), before);
}

/// `add_applied_schema` writes `apiSchemas`, which is resolved off the cached
/// prim index — the owner must recompose.
#[test]
fn add_applied_schema_invalidates_owner() {
    let stage = open_in_memory();
    let prim = stage.define_prim("/A").unwrap().set_type_name("Xform").unwrap();
    assert_eq!(
        stage.prim(prim.path()).unwrap().api_schemas().unwrap(),
        Vec::<tf::Token>::new()
    );
    assert!(stage.is_indexed(&sdf::path("/A").unwrap()));
    let before = revision(&stage, "/A");

    prim.add_applied_schema("MaterialBindingAPI").unwrap();

    assert_ne!(
        revision(&stage, "/A"),
        before,
        "apiSchemas authoring must invalidate the owner's cached prim index",
    );
    assert_eq!(
        stage.prim("/A").unwrap().api_schemas().unwrap(),
        vec![tf::Token::from("MaterialBindingAPI")],
    );
}

/// Re-setting `defaultPrim` to the current value must not blow the cache.
#[test]
fn idempotent_default_prim_preserves_cache() {
    let stage = open_in_memory();
    stage.define_prim("/World").unwrap();
    stage.set_default_prim("World").unwrap();
    let _ = stage.prim("/World").unwrap().type_name().unwrap();
    assert!(stage.indexed_count() > 0);
    let count = stage.indexed_count();
    let builds = stage.tally().builds;

    stage.set_default_prim("World").unwrap();

    assert_eq!(
        stage.tally().builds - builds,
        0,
        "redundant set_default_prim must not clear cached indices"
    );

    assert_eq!(
        stage.indexed_count(),
        count,
        "redundant set_default_prim must not clear cached indices"
    );
}

/// Writes a stage whose `/Empty` references `@t.usda@` with no prim path (so the
/// arc resolves through the target's `defaultPrim`), `/Explicit` names the same
/// target prim outright, and `/Source` is an unrelated local prim that merely
/// shares the default prim's path. `t.usda`'s `defaultPrim` is `default_prim`.
fn open_default_prim_fixture(dir: &tempfile::TempDir, default_prim: Option<&str>) -> Result<usd::Stage> {
    let header = match default_prim {
        Some(name) => format!("#usda 1.0\n(\n    defaultPrim = \"{name}\"\n)\n"),
        None => "#usda 1.0\n".to_string(),
    };
    fs::write(
        dir.path().join("t.usda"),
        format!("{header}def \"Source\" {{ custom double y = 1 }}\ndef \"Second\" {{ custom double y = 2 }}\n"),
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Empty" (
    references = @./t.usda@
)
{
}
def "Explicit" (
    references = @./t.usda@</Source>
)
{
}
def "Source" {
    custom double local = 3
}
"#,
    )?;
    let stage = usd::Stage::open(root.to_str().unwrap())?;
    // Warm every index, including the bystander cached at `/Source`.
    stage.attribute("/Empty.y")?.get::<f64>()?;
    assert_eq!(stage.attribute("/Explicit.y")?.get::<f64>()?, Some(1.0));
    assert_eq!(stage.attribute("/Source.local")?.get::<f64>()?, Some(3.0));
    Ok(stage)
}

/// Authors `name` as the referenced `t.usda`'s `defaultPrim`, the edit every
/// test over [`open_default_prim_fixture`] performs.
fn set_target_default_prim(stage: &usd::Stage, name: &str) -> Result<()> {
    let target = identifier_by_leaf(stage, "t.usda");
    stage
        .layer(&target)?
        .expect("target layer is live")
        .edit(|e| e.set_default_prim(name))?;
    Ok(())
}

/// Repointing a referenced layer's `defaultPrim` reports the C++ set: the
/// dependents of the prim path it used to name. That reaches the prim that
/// resolved through the field and the one that named the same path explicitly —
/// which C++ resyncs too — but not a stage prim that merely happens to be cached
/// at that path and never reads the edited layer.
#[test]
fn default_prim_resync_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_default_prim_fixture(&dir, Some("Source"))?;
    let notices = capture_notices(&stage);
    let empty = revision(&stage, "/Empty");
    let explicit = revision(&stage, "/Explicit");

    set_target_default_prim(&stage, "Second")?;

    assert_ne!(revision(&stage, "/Empty"), empty, "the consumer recomposes");
    assert_eq!(
        revision(&stage, "/Explicit"),
        explicit,
        "an explicit target composes the same, so it is reported but keeps its index"
    );
    assert_eq!(stage.attribute("/Empty.y")?.get::<f64>()?, Some(2.0));
    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/Empty", "/Explicit"]));
    assert_eq!(
        notices.changed_info_only,
        paths(&["/"]),
        "the layer's own metadata changed, and no resync covers its pseudo-root"
    );
    Ok(())
}

/// Authoring a `defaultPrim` where there was none reports the prims that
/// recorded consulting the field. C++ reaches them by fanning out from the
/// pseudo-root site on the layer, which also sweeps in every other dependent of
/// it; the record names exactly the consumers, so `/Explicit` stays out.
#[test]
fn absent_default_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_default_prim_fixture(&dir, None)?;
    let notices = capture_notices(&stage);
    assert_eq!(
        stage.attribute("/Empty.y")?.get::<f64>()?,
        None,
        "nothing to resolve yet"
    );

    set_target_default_prim(&stage, "Source")?;

    assert_eq!(
        stage.attribute("/Empty.y")?.get::<f64>()?,
        Some(1.0),
        "the arc that had no default recomposes"
    );
    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/Empty"]));
    assert_eq!(
        notices.changed_info_only,
        paths(&["/"]),
        "no resync covers the pseudo-root, so the metadata change is still reported"
    );
    Ok(())
}

/// The same edit on the stage's own root layer — what `Stage::set_default_prim`
/// always writes — reports only the internal reference that consults it, not
/// every prim reading the root layer.
#[test]
fn root_layer_default_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "Source" {
    custom double y = 1
}
def "Empty" (
    references = <>
)
{
}
def "Other" {
    custom double o = 3
}
"#,
    )?;
    let stage = usd::Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/Empty.y")?.get::<f64>()?,
        None,
        "no default to resolve"
    );
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(3.0));
    let notices = capture_notices(&stage);

    stage.set_default_prim("Source")?;

    assert_eq!(
        notices.borrow().resynced,
        paths(&["/Empty"]),
        "only the internal reference consults the field, though every prim reads this layer"
    );
    assert_eq!(
        stage.attribute("/Empty.y")?.get::<f64>()?,
        Some(1.0),
        "and it recomposes against the new default"
    );
    Ok(())
}

/// Re-spelling the same prim leaves the composed default where it was, so
/// nothing resyncs and nothing is evicted — but the authored token did change,
/// so the pseudo-root is still reported as changed info.
#[test]
fn respelling_info_only_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_default_prim_fixture(&dir, Some("Source"))?;
    let count = stage.indexed_count();
    let builds = stage.tally().builds;
    let notices = capture_notices(&stage);

    set_target_default_prim(&stage, "/Source")?;

    // Read through the stage before borrowing the sink's slot: a composed read
    // drains any pending edit, which fires the sink.
    assert_eq!(stage.tally().builds - builds, 0, "nothing is evicted");
    assert_eq!(stage.indexed_count(), count, "nothing is evicted");
    let notices = notices.borrow();
    assert!(notices.resynced.is_empty(), "nothing resyncs: {:?}", notices.resynced);
    assert_eq!(notices.changed_info_only, paths(&["/"]));
    Ok(())
}

/// Writes a stage whose `/User` selects a variant through `${SEL}` while
/// `/Other` reads no variable, and opens it — the fixture behind the
/// fine-grained `expressionVariables` invalidation tests.
fn open_variant_fixture(dir: &tempfile::TempDir) -> Result<usd::Stage> {
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    expressionVariables = { string SEL = "x" }
)
def "User" (
    variantSets = "v"
    variants = { string v = "`${SEL}`" }
)
{
    variantSet "v" = {
        "x" { custom double vx = 1 }
        "y" { custom double vy = 2 }
    }
}
def "Other" {
    custom double o = 3
}
"#,
    )?;
    let stage = usd::Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/User.vx")?.get::<f64>()?, Some(1.0), "SEL=x at open");
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(3.0));
    assert!(stage.is_indexed(&sdf::path("/User")?));
    assert!(stage.is_indexed(&sdf::path("/Other")?));
    Ok(stage)
}

/// Editing `expressionVariables` to add a name no prim reads keeps every
/// cached index warm — the fine-grained diff finds no dependents (C++
/// `_DidChangeLayerStackExpressionVariables` step 4, empty intersection).
#[test]
fn unused_var_keeps_index() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_variant_fixture(&dir)?;
    let notices = capture_notices(&stage);
    let user = revision(&stage, "/User");
    let other = revision(&stage, "/Other");
    assert!(user.is_some() && other.is_some());

    stage.set_expression_variables(HashMap::from([
        ("SEL".to_string(), vt::Value::String("x".to_string())),
        ("FREE".to_string(), vt::Value::String("z".to_string())),
    ]))?;

    {
        let notices = notices.borrow();
        assert!(
            notices.resynced.is_empty(),
            "no prim reads FREE, got {:?}",
            notices.resynced
        );
        assert_eq!(
            notices.asset_paths_resynced,
            paths(&["/"]),
            "the root stack's composed variables moved, so any asset value may re-resolve"
        );
        assert_eq!(notices.changed_info_only, paths(&["/"]));
    }
    assert_eq!(
        revision(&stage, "/User"),
        user,
        "/User reads SEL, whose value is unchanged — its index survives"
    );
    assert_eq!(
        revision(&stage, "/Other"),
        other,
        "/Other reads no variable — its index survives"
    );
    Ok(())
}

/// Changing a variable's value invalidates exactly the prims whose builds
/// recorded reading it: `/User`'s variant selection recomposes to the new
/// branch while `/Other` keeps its index.
#[test]
fn used_var_drops_user() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_variant_fixture(&dir)?;
    let notices = capture_notices(&stage);
    let user = revision(&stage, "/User");
    let other = revision(&stage, "/Other");

    stage.set_expression_variables(HashMap::from([("SEL".to_string(), vt::Value::String("y".to_string()))]))?;

    {
        let notices = notices.borrow();
        assert_eq!(notices.resynced, paths(&["/User"]), "only the reader recomposes");
        assert_eq!(notices.asset_paths_resynced, paths(&["/"]));
        assert_eq!(notices.changed_info_only, paths(&["/"]));
    }
    assert_ne!(
        revision(&stage, "/User"),
        user,
        "/User recorded reading SEL, so it recomposes"
    );
    assert_eq!(
        revision(&stage, "/Other"),
        other,
        "/Other reads no variable — its index survives"
    );
    assert_eq!(
        stage.attribute("/User.vy")?.get::<f64>()?,
        Some(2.0),
        "/User recomposes with the new selection"
    );
    assert_eq!(stage.attribute("/User.vx")?.get::<f64>()?, None);
    Ok(())
}

/// A changed name that feeds a stack's own `${VAR}` sublayer entry is
/// significant for every prim using the stack — the membership swaps — so even
/// a prim reading no variable recomposes (C++ step 3, the sublayer-dependency
/// hit).
#[test]
fn sublayer_dep_drops_stack() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    expressionVariables = { string W = "a" }
    subLayers = [@`"${W}.usda"`@]
)
def "Other" {
    custom double o = 3
}
"#,
    )?;
    fs::write(
        dir.path().join("a.usda"),
        r#"#usda 1.0
def "A" {
    custom double x = 1
}
"#,
    )?;
    fs::write(
        dir.path().join("b.usda"),
        r#"#usda 1.0
def "B" {
    custom double y = 2
}
"#,
    )?;

    let stage = usd::Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, Some(1.0), "W=a at open");
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(3.0));
    let notices = capture_notices(&stage);
    let other = revision(&stage, "/Other");

    stage.set_expression_variables(HashMap::from([("W".to_string(), vt::Value::String("b".to_string()))]))?;

    assert_ne!(
        revision(&stage, "/Other"),
        other,
        "W selects a root-stack sublayer, so the change is stack-significant"
    );
    {
        let notices = notices.borrow();
        assert_eq!(notices.resynced, paths(&["/"]), "the whole root stack recomposes");
        assert!(
            notices.asset_paths_resynced.is_empty(),
            "the stage-wide resync already covers every asset value, got {:?}",
            notices.asset_paths_resynced
        );
        assert!(
            notices.changed_info_only.is_empty(),
            "the pseudo-root info change is subsumed by the pseudo-root resync"
        );
    }
    assert_eq!(
        stage.attribute("/B.y")?.get::<f64>()?,
        Some(2.0),
        "the newly selected b.usda loads and composes"
    );
    assert_eq!(
        stage.attribute("/A.x")?.get::<f64>()?,
        None,
        "a.usda's selection dropped"
    );
    Ok(())
}

/// Authoring a reference target's first `expressionVariables` flips the target
/// stack's variable source (root → itself), which resyncs every prim using the
/// stack even though no prim recorded reading a variable (C++ step 2). Its
/// composed set moved too — from empty to the authored pair — so the asset-path
/// channel names the same prims, and the resync subsumes them.
#[test]
fn source_change_resyncs() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "P" (
    references = @t.usda@
) {}
def "Other" {
    custom double o = 3
}
"#,
    )?;
    fs::write(
        dir.path().join("t.usda"),
        r#"#usda 1.0
(
    defaultPrim = "P"
)
def "P" {
    custom double x = 1
}
"#,
    )?;

    let stage = usd::Stage::open(root.to_str().unwrap())?;
    assert_eq!(stage.attribute("/P.x")?.get::<f64>()?, Some(1.0));
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(3.0));
    let p = revision(&stage, "/P");
    let other = revision(&stage, "/Other");

    let notices = capture_notices(&stage);
    let target_id = identifier_by_leaf(&stage, "t.usda");
    stage
        .layer(&target_id)?
        .expect("target layer is live")
        .edit(|e| e.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("x".to_string()))])))?;

    assert_ne!(
        revision(&stage, "/P"),
        p,
        "the target stack's variable source flipped, so its user resyncs"
    );
    {
        let notices = notices.borrow();
        assert_eq!(notices.resynced, paths(&["/P"]));
        assert!(
            notices.asset_paths_resynced.is_empty(),
            "the /P resync already covers its asset values, got {:?}",
            notices.asset_paths_resynced
        );
        // The edited layer is not local, so this is `Provenance::DirectLayerEdit`
        // and the entry is `t.usda`'s own pseudo-root. Pruning compares it only
        // against the resyncs in its own namespace, and the stage-namespace `/P`
        // is not one of them, so it survives untouched.
        assert_eq!(notices.changed_info_only, paths(&["/"]));
    }
    assert_eq!(
        revision(&stage, "/Other"),
        other,
        "/Other does not use the target stack — its index survives"
    );
    assert_eq!(stage.attribute("/P.x")?.get::<f64>()?, Some(1.0), "/P recomposes");
    Ok(())
}

/// A root variable read inside a referenced stack: the root edit's delta
/// cascades to the seeded target stack (C++ step 5), and the prim recorded its
/// read through the ancestral sub-build merge, so exactly that prim resyncs
/// and recomposes against the newly selected asset.
#[test]
fn chain_propagation() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
(
    expressionVariables = { string V = "x" }
)
def "P" (
    references = @a.usda@</Outer/Inner>
) {}
def "Other" {
    custom double o = 3
}
"#,
    )?;
    fs::write(
        dir.path().join("a.usda"),
        r#"#usda 1.0
def "Outer" (
    references = @`"${V}.usda"`@
)
{
    def "Inner" {}
}
"#,
    )?;
    fs::write(
        dir.path().join("x.usda"),
        r#"#usda 1.0
(
    defaultPrim = "O"
)
def "O" {
    def "Inner" {
        custom double vx = 1
    }
}
"#,
    )?;
    fs::write(
        dir.path().join("y.usda"),
        r#"#usda 1.0
(
    defaultPrim = "O"
)
def "O" {
    def "Inner" {
        custom double vy = 2
    }
}
"#,
    )?;

    let stage = usd::Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.vx")?.get::<f64>()?,
        Some(1.0),
        "V=x reaches the referenced stack's `${{V}}` reference"
    );
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(3.0));
    let notices = capture_notices(&stage);
    let p = revision(&stage, "/P");
    let other = revision(&stage, "/Other");

    stage.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("y".to_string()))]))?;

    assert_ne!(
        revision(&stage, "/P"),
        p,
        "the delta cascades to the seeded target stack and finds /P's recorded read"
    );
    {
        let notices = notices.borrow();
        assert_eq!(notices.resynced, paths(&["/P"]), "only the recorded reader recomposes");
        assert_eq!(
            notices.asset_paths_resynced,
            paths(&["/"]),
            "the root stack moved too, so its pseudo-root subsumes the cascaded stack's users"
        );
        assert_eq!(notices.changed_info_only, paths(&["/"]));
    }
    assert_eq!(
        revision(&stage, "/Other"),
        other,
        "/Other reads no variable — its index survives"
    );
    assert_eq!(
        stage.attribute("/P.vy")?.get::<f64>()?,
        Some(2.0),
        "/P recomposes against the newly selected y.usda"
    );
    assert_eq!(stage.attribute("/P.vx")?.get::<f64>()?, None);
    Ok(())
}

/// A failed `${VAR}` evaluation records the undefined name as a dependency, so
/// later defining the variable resyncs the prim and the repaired arc composes
/// — without the definition, the failure would pin forever.
#[test]
fn failure_records_dep() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "P" (
    references = @`${TGT}`@
)
{
    custom double local = 5
}
"#,
    )?;
    fs::write(
        dir.path().join("t.usda"),
        r#"#usda 1.0
(
    defaultPrim = "P"
)
def "P" {
    custom double x = 1
}
"#,
    )?;

    let stage = usd::Stage::open(root.to_str().unwrap())?;
    assert_eq!(
        stage.attribute("/P.local")?.get::<f64>()?,
        Some(5.0),
        "the prim composes past the failed arc expression"
    );
    assert!(
        stage
            .composition_errors()
            .iter()
            .any(|e| matches!(e, pcp::CompositionDiagnostic::InvalidExpression { .. })),
        "the undefined reference expression is diagnosed"
    );
    assert!(stage.is_indexed(&sdf::path("/P")?));

    stage.set_expression_variables(HashMap::from([(
        "TGT".to_string(),
        vt::Value::String("t.usda".to_string()),
    )]))?;

    assert_eq!(
        stage.attribute("/P.x")?.get::<f64>()?,
        Some(1.0),
        "defining TGT resyncs /P and the repaired reference composes"
    );
    assert!(
        stage.composition_errors().is_empty(),
        "the healed expression stops reporting, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A reference fixture still composes correctly through the dependency-aware
/// cache after the change-recording rework.
#[test]
fn reference_fixture_composes() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let path = format!("{manifest}/fixtures/sublayer_override.usda");
    let stage = usd::Stage::open(&path).expect("open sublayer fixture");

    let children = child_names(&stage, "/World");
    assert!(children.contains(&"Cube".to_string()));
    assert!(children.contains(&"Sphere".to_string()));
    assert!(stage.is_indexed(&sdf::path("/World").unwrap()));
}

/// The automatic layer-stack sweep, end to end through the public API:
/// composing enough reference targets ripens the mint-count trigger, so the
/// next edit seam (a mute) sweeps — removing the muted target's stack, which
/// nothing references once its user's index dropped — and the unmute demand
/// path recomposes it transparently, values intact.
#[test]
fn threshold_sweep_recomposes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let count = 40;
    let mut root_text = String::from("#usda 1.0\n");
    for i in 0..count {
        root_text.push_str(&format!("def \"P{i}\" (\n    references = @t{i}.usda@</P>\n) {{}}\n"));
        fs::write(
            dir.path().join(format!("t{i}.usda")),
            format!("#usda 1.0\ndef \"P\" {{\n    custom double x = {i}\n}}\n"),
        )?;
    }
    let root = dir.path().join("root.usda");
    fs::write(&root, root_text)?;

    let stage = usd::Stage::open(root.to_str().unwrap())?;
    for i in 0..count {
        assert_eq!(stage.attribute(format!("/P{i}.x"))?.get::<f64>()?, Some(i as f64));
    }

    // The mute drops /P0's index and runs the ripe sweep; every other target
    // stack stays referenced by its cached index and survives.
    let t0 = identifier_by_leaf(&stage, "t0.usda");
    let p39 = revision(&stage, "/P39");
    assert!(p39.is_some());
    stage.mute_layer(t0.clone());
    assert_eq!(
        stage.attribute("/P0.x")?.get::<f64>()?,
        None,
        "the muted target is gone"
    );
    assert_eq!(revision(&stage, "/P39"), p39, "unrelated indices survive the sweep");

    stage.unmute_layer(&t0);
    for i in 0..count {
        assert_eq!(
            stage.attribute(format!("/P{i}.x"))?.get::<f64>()?,
            Some(i as f64),
            "every target composes after the sweep-and-recompose round trip"
        );
    }
    assert!(
        stage.composition_errors().is_empty(),
        "no diagnostics accrete across the sweep, got {:?}",
        stage.composition_errors()
    );
    Ok(())
}

/// A clip set's `clips` dictionary, selecting `active_index` from two clips.
fn clip_metadata(active_index: f64) -> vt::Value {
    let set = HashMap::from([
        (
            "assetPaths".to_string(),
            vt::Value::AssetPathVec(vec!["./clipA.usda".into(), "./clipB.usda".into()]),
        ),
        (
            "manifestAssetPath".to_string(),
            vt::Value::AssetPath("./manifest.usda".into()),
        ),
        ("primPath".to_string(), vt::Value::String("/Model".to_string())),
        (
            "active".to_string(),
            vt::Value::Vec2dVec(vec![gf::vec2d(0.0, active_index)]),
        ),
    ]);
    vt::Value::Dictionary(vt::Dictionary::from([(
        "default".to_string(),
        vt::Value::Dictionary(set.into()),
    )]))
}

/// A stage whose `/Model` carries a two-clip set selecting the first, with the
/// subtree composed so there is something for a later edit to evict.
fn open_clip_fixture(dir: &tempfile::TempDir) -> Result<usd::Stage> {
    for (name, sample) in [("clipA.usda", 1.0), ("clipB.usda", 2.0)] {
        fs::write(
            dir.path().join(name),
            format!("#usda 1.0\ndef \"Model\"\n{{\n    float size.timeSamples = {{\n        0: {sample}\n    }}\n}}\n"),
        )?;
    }
    fs::write(
        dir.path().join("manifest.usda"),
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"Model\"\n{\n    float size\n    def \"Child\"\n    {\n    }\n}\n",
    )?;

    let stage = usd::Stage::open(root.to_str().unwrap())?;
    stage
        .prim("/Model")?
        .set_metadata(sdf::FieldKey::Clips.as_str(), clip_metadata(0.0))?;
    assert!(exists(&stage, "/Model/Child"));
    assert_eq!(clip_value(&stage), Some(1.0));
    Ok(stage)
}

/// `/Model.size` at time 0. Read through `vt::Value` because a usda
/// `timeSamples` entry carries the type its literal spells, not the one the
/// attribute declares.
fn clip_value(stage: &usd::Stage) -> Option<f64> {
    stage
        .attribute("/Model.size")
        .unwrap()
        .get_at::<vt::Value>(usd::TimeCode::new(0.0))
        .expect("value_at")
        .map(|value| value.cast::<f64>().expect("numeric"))
}

/// Editing what a clip set holds invalidates nothing: the sets are composed
/// live on each clip query, and only whether the metadata exists is cached.
/// The notice still resyncs the prim, as C++ `UsdStage` recomposes a prim
/// whose clip metadata changed.
#[test]
fn clip_edit_is_inert() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_clip_fixture(&dir)?;
    let count = stage.indexed_count();
    let builds = stage.tally().builds;
    let notices = capture_notices(&stage);

    // Re-point the schedule at the other clip: the metadata is still there, so
    // only what it holds changed.
    stage
        .prim("/Model")?
        .set_metadata(sdf::FieldKey::Clips.as_str(), clip_metadata(1.0))?;

    // Read through the stage before borrowing the sink's slot: a composed read
    // drains any pending edit, which fires the sink.
    assert_eq!(clip_value(&stage), Some(2.0), "the new schedule takes effect");
    assert_eq!(stage.tally().builds - builds, 0, "nothing is evicted");
    assert_eq!(stage.indexed_count(), count, "nothing is evicted");
    let notices = notices.borrow();
    assert_eq!(notices.resynced, [sdf::path("/Model")?], "the prim resyncs");
    Ok(())
}

/// Removing the metadata, by contrast, is a presence change and must resync the
/// subtree that inherited the cached answer.
#[test]
fn clip_removal_resyncs_subtree() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_clip_fixture(&dir)?;
    let notices = capture_notices(&stage);

    stage.prim("/Model")?.clear_metadata(sdf::FieldKey::Clips.as_str())?;

    assert_eq!(clip_value(&stage), None, "the clips no longer source the value");
    let notices = notices.borrow();
    assert_eq!(notices.resynced, paths(&["/Model"]));
    Ok(())
}

/// A value edit is reported at every composed path that reads it, not only the
/// one it was authored on: a prim referencing the edited site composes the same
/// property, and a consumer watching it must be told (C++
/// `_AddAffectedStagePaths` translates an info change through the dependency
/// map before reporting it).
#[test]
fn info_change_names_referrer() {
    let stage = open_in_memory();
    stage.define_prim("/Source").unwrap();
    stage.create_attribute("/Source.x", "double").unwrap();
    stage
        .override_prim("/Ref")
        .unwrap()
        .set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Source").unwrap(),
                ..Default::default()
            }])),
        )
        .unwrap();
    // Compose the referrer so the dependency map records what it reads.
    assert_eq!(stage.attribute("/Ref.x").unwrap().get::<f64>().unwrap(), None);

    let notices = capture_notices(&stage);
    stage
        .attribute("/Source.x")
        .unwrap()
        .set(vt::Value::Double(4.0))
        .unwrap();

    let notices = notices.borrow();
    assert!(
        notices.changed_info_only.contains(&sdf::path("/Ref.x").unwrap()),
        "the referrer's composed property must be reported, got {:?}",
        notices.changed_info_only
    );
    assert!(
        notices.changed_info_only.contains(&sdf::path("/Source.x").unwrap()),
        "so must the authored path itself, got {:?}",
        notices.changed_info_only
    );
}

/// A relocate renames a referenced prim in the referrer's namespace, so a
/// resync under the relocation source must be reported at the *relocated*
/// composed path — the one a consumer watches — and not at the pre-relocation
/// path an identity translation would produce.
#[test]
fn relocated_resync_notice() -> Result<()> {
    let dir = relocated_reference()?;
    let stage = usd::Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    // Compose the relocated prim so its index is cached and its dependency on
    // the source site registered; nothing is registered for a prim never built.
    assert!(stage.prim("/Ref/Moved")?.is_valid()?);

    let notices = capture_notices(&stage);
    // `active` is a significant field, so this goes through the significant
    // tier rather than being reported as an info change. The edit targets the
    // referenced layer, where the prim is actually authored.
    let source = identifier_by_leaf(&stage, "source.usda");
    stage.layer(&source)?.expect("loaded").edit(|edit| {
        edit.prim_mut(&sdf::path("/Source/Inner")?)
            .expect("the source layer parsed")
            .expect("the prim is authored there")
            .set_active(false);
        Ok(())
    })?;

    // The edit is queued; composing again publishes it to the sink.
    let _ = stage.prim("/Ref/Moved")?.is_valid()?;
    let notices = notices.borrow();
    assert!(
        notices.resynced.contains(&sdf::path("/Ref/Moved")?),
        "the relocated composed path must be resynced, got {:?}",
        notices.resynced
    );
    assert!(
        !notices.resynced.contains(&sdf::path("/Ref/Inner")?),
        "the pre-relocation path is not a composed path, got {:?}",
        notices.resynced
    );
    Ok(())
}

/// The info-only channel translates the whole path, property suffix included,
/// so a value edit under a relocation source is reported at the relocated
/// property (C++ `_AddAffectedStagePaths`).
#[test]
fn relocated_info_notice() -> Result<()> {
    let dir = relocated_reference()?;
    let stage = usd::Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    // Warm the consumer: the dependency exists only for a cached index.
    assert_eq!(stage.attribute("/Ref/Moved.x")?.get::<f64>()?, Some(1.0));

    let notices = capture_notices(&stage);
    let source = identifier_by_leaf(&stage, "source.usda");
    stage.layer(&source)?.expect("loaded").edit(|edit| {
        edit.attribute_mut(&sdf::path("/Source/Inner.x")?)
            .expect("the source layer parsed")
            .expect("the attribute is authored there")
            .set_default(vt::Value::Double(2.0))?;
        Ok(())
    })?;

    // The edit is queued; reading through it publishes the notice.
    assert_eq!(stage.attribute("/Ref/Moved.x")?.get::<f64>()?, Some(2.0));
    let notices = notices.borrow();
    assert!(
        notices.changed_info_only.contains(&sdf::path("/Ref/Moved.x")?),
        "the relocated composed property must be named, got {:?}",
        notices.changed_info_only
    );
    assert!(
        !notices.changed_info_only.contains(&sdf::path("/Ref/Inner.x")?),
        "the identity-derived path must not appear, got {:?}",
        notices.changed_info_only
    );
    Ok(())
}

/// A reference whose target relocates `/Source/Inner` to `/Source/Moved`, so
/// the referrer composes it at `/Ref/Moved` — a rename *below* the arc's own
/// site, which is what an identity translation cannot reconstruct.
fn relocated_reference() -> Result<tempfile::TempDir> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("source.usda"),
        r#"#usda 1.0

def "Source"
{
    def "Inner"
    {
        double x = 1
    }
}
"#,
    )?;
    // The relocate is authored in the referrer's own layer stack, where the
    // source carries no opinion of its own — an opinion at a relocation source
    // is invalid in the stack that relocates it.
    fs::write(
        dir.path().join("root.usda"),
        r#"#usda 1.0
(
    relocates = {
        </Ref/Inner>: </Ref/Moved>
    }
)

def "Ref" (
    references = @./source.usda@</Source>
)
{
}
"#,
    )?;
    Ok(dir)
}

/// What one direct edit of a referenced layer reports, with the changed
/// fields asked of each info-only path inside the notice.
#[derive(Debug, PartialEq)]
struct DirectEdit {
    resynced: Vec<sdf::Path>,
    changed_info_only: Vec<sdf::Path>,
    /// Each info-only path with the fields `changed_fields` names for it.
    fields: Vec<(sdf::Path, Vec<tf::Token>)>,
    direct: bool,
}

/// Pins what a direct edit of a referenced layer reports today, where the
/// referenced layer's own paths and the stage's share the notice: `/P`
/// references `/R` in `t.usda`, and an unrelated stage prim `/R`, spelled
/// like the layer path, is composed and cached.
///
/// Today's answer is wrong in three ways. The layer's `/R.v` and `/R/New`
/// are reported as though they were the stage's `/R`, which the edit leaves
/// alone. `changed_fields` names nothing for the referencing `/P.v`, and
/// names the layer's field for the stage's `/R.v`. Reporting stage paths
/// alone fixes all three, and this test changes with it.
#[test]
fn direct_edit_mixed_paths() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"R\" {\n    double v = 0\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"P\" (\n    references = @./t.usda@</R>\n) {}\ndef \"R\" {\n    double v = 5\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert_eq!(stage.attribute("/P.v")?.get::<f64>()?, Some(0.0));
    assert_eq!(stage.attribute("/R.v")?.get::<f64>()?, Some(5.0));
    let heard = Rc::new(RefCell::new(Vec::<DirectEdit>::new()));
    let sink = Rc::clone(&heard);
    stage.add_sink(move |_: &usd::Stage, change: &usd::CommittedChange<'_>| {
        sink.borrow_mut().push(DirectEdit {
            resynced: change.resynced.to_vec(),
            changed_info_only: change.changed_info_only.to_vec(),
            fields: change
                .changed_info_only
                .iter()
                .map(|path| (path.clone(), change.changed_fields(path).cloned().collect()))
                .collect(),
            direct: matches!(change.provenance, usd::Provenance::DirectLayerEdit),
        });
    })?;
    let layer = identifier_by_leaf(&stage, "t.usda");

    stage.edit_layer(&layer, |e| {
        if let Some(mut v) = e.attribute_mut("/R.v")? {
            v.set(sdf::FieldKey::Default.as_str(), 1.0);
        }
        Ok(())
    })?;
    stage.edit_layer(&layer, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/R/New", sdf::Specifier::Def, "")?;
        Ok(())
    })?;

    let (p_v, r_v) = (sdf::path("/P.v")?, sdf::path("/R.v")?);
    assert_eq!(
        *heard.borrow(),
        [
            DirectEdit {
                resynced: Vec::new(),
                changed_info_only: vec![p_v.clone(), r_v.clone()],
                fields: vec![(p_v, Vec::new()), (r_v, vec![tf::Token::from("default")])],
                direct: true,
            },
            DirectEdit {
                resynced: paths(&["/P/New", "/R/New"]),
                changed_info_only: Vec::new(),
                fields: Vec::new(),
                direct: true,
            },
        ]
    );
    assert_eq!(stage.attribute("/P.v")?.get::<f64>()?, Some(1.0));
    assert_eq!(
        stage.attribute("/R.v")?.get::<f64>()?,
        Some(5.0),
        "the stage's /R is untouched"
    );
    Ok(())
}
