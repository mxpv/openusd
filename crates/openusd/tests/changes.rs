//! Composition-invalidation tests: the surgical cache invalidation that
//! `pcp::Changes` drives from a layer's `sdf::ChangeList` — an authoring call
//! drops only the affected prim indices, with a "blow the world" fallback for
//! layer-stack edits. The change-record derivation itself
//! (`sdf::ChangeList::from_overlay`) is unit-tested in `src/sdf/change.rs`.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::fs;
use std::mem;
use std::panic::{self, AssertUnwindSafe};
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

/// The composed-change path channels a commit's [`usd::ObjectsChanged`]
/// reports, accumulated across every notice an edit publishes.
#[derive(Default, Debug)]
struct Notices {
    resynced: Vec<sdf::Path>,
    changed_info_only: Vec<sdf::Path>,
    asset_paths_resynced: Vec<sdf::Path>,
}

/// Installs a sink recording all three channels, so a test can pin what an
/// `expressionVariables` edit publishes as well as what it invalidates. The
/// sink records while the returned subscription lives.
fn capture_notices(stage: &usd::Stage) -> (Rc<RefCell<Notices>>, usd::Subscription) {
    let notices = Rc::new(RefCell::new(Notices::default()));
    let sink = notices.clone();
    let subscription = stage
        .add_sink(usd::ObjectsSink(
            move |_stage: &usd::Stage, change: &usd::ObjectsChanged<'_>| {
                if !matches!(change.cause, usd::Cause::Commit(_)) {
                    return;
                }
                let mut n = sink.borrow_mut();
                n.resynced.extend(change.resynced.iter().cloned());
                n.changed_info_only.extend(change.changed_info_only.iter().cloned());
                n.asset_paths_resynced
                    .extend(change.asset_paths_resynced.iter().cloned());
            },
        ))
        .unwrap();
    (notices, subscription)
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

/// An asset whose `/Lib` inherits `/I/C`, a class the layer that references it
/// overrides at the same path.
const CLASS_ASSET: &str = r#"#usda 1.0
(
    defaultPrim = "Lib"
)
class "I" {
    class "C" {
        int v = 5
    }
}
def "Lib" (inherits = </I/C>) {}
"#;

/// An edit beneath an instance is an edit of the instance's child that
/// references the edited prim, and none of a child the prim is a class of
/// through another layer. The override counts for neither child. The rows are
/// C++ 26.08's.
#[test]
fn instance_local_edit_notice() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "C" {
        int v = 1
    }
    def "W" (references = TARGET) {}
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
    let rows: [(&str, &[&str]); 2] = [
        ("</I/C>", &["/A/W.v", "/__Prototype_1/C.v", "/__Prototype_1/W.v"]),
        ("@./asset.usda@</Lib>", &["/__Prototype_1/C.v"]),
    ];
    for (target, reported) in rows {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("asset.usda"), CLASS_ASSET)?;
        let stage = open_text(&dir, &TEXT.replace("TARGET", target))?;
        stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
        let read = || stage.attribute("/I/W.v")?.get::<i32>();
        assert_eq!(read()?, Some(1), "{target}");
        let (notices, _subscription) = capture_notices(&stage);
        stage.root_layer().edit(|e| {
            let mut v = e.attribute_mut("/I/C.v")?.expect("the override is authored");
            v.set_default(vt::Value::Int(2))?;
            Ok::<_, sdf::AuthoringError>(())
        })?;
        let mut changed = notices.take().changed_info_only;
        changed.sort();
        assert_eq!(changed, paths(reported), "{target}");
        assert_eq!(read()?, Some(1), "{target}");
    }
    Ok(())
}

/// An edit of a class beneath an instance leaves a prim that takes the class
/// through another layer, or by a specialize inside a variant, as it is and
/// reports nothing of it (C++ 26.08). The prim's own edits still refresh it.
#[test]
fn instance_local_implied_class() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)
def "A" {
    def "C" {
        int v = 1
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" {
        int v = 100
    }
}
QUERY"#;
    const REFERENCE: &str = r#"def "Q" (references = @./asset.usda@) {}
"#;
    const VARIANT: &str = r#"def "Q" (
    variants = { string s = "x" }
    prepend variantSets = "s"
) {
    variantSet "s" = {
        "x" (specializes = </I/C>) {}
    }
}
"#;
    for query in [REFERENCE, VARIANT] {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("asset.usda"), CLASS_ASSET)?;
        fs::write(dir.path().join("weak.usda"), "#usda 1.0\nover \"I\" {}\n")?;
        let stage = open_text(&dir, &TEXT.replace("QUERY", query))?;
        stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
        let read = || stage.attribute("/Q.v")?.get::<i32>();
        assert_eq!(read()?, Some(1));
        let (notices, _subscription) = capture_notices(&stage);
        stage.root_layer().edit(|e| {
            let mut class = e.prim_mut("/I/C")?.expect("the override is authored");
            class.set_active(false);
            Ok::<_, sdf::AuthoringError>(())
        })?;
        assert_eq!(notices.take().resynced, paths(&["/__Prototype_1/C"]));
        assert_eq!(read()?, Some(1));
        let weak = stage.layer(&identifier_by_leaf(&stage, "weak.usda"))?.expect("loaded");
        let rows: [(&str, &[&str], &[&str]); 2] = [("/I/C", &["/__Prototype_1/C"], &[]), ("/Q", &[], &["/Q"])];
        for (path, resynced, info) in rows {
            weak.edit(|e| sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Over, "").map(drop))?;
            let notice = notices.take();
            assert_eq!(notice.resynced, paths(resynced), "{path}");
            assert_eq!(notice.changed_info_only, paths(info), "{path}");
            assert_eq!(read()?, Some(1), "{path}");
        }
    }
    Ok(())
}

/// A reference to the prim at `path` in the referencing layer stack.
fn local_reference(path: &str) -> sdf::Reference {
    sdf::Reference {
        prim_path: sdf::path(path).expect("valid path"),
        ..Default::default()
    }
}

/// Opens `text` as the root layer in `dir`, where `/Q.v` reads 1, and applies
/// `edit` to the layer whose file name is `edited`. `/Q.v` then reads the value
/// `expected` names, on the stage and on one opened on the saved layers, and
/// `/Q` recomposes and resyncs as `expected` says. Returns the stage.
fn check_instance_edit(
    dir: &tempfile::TempDir,
    text: &str,
    row: &str,
    edited: &str,
    edit: impl FnOnce(&usd::Stage, &sdf::LayerHandle) -> Result<()>,
    expected: (i32, bool),
) -> Result<usd::Stage> {
    let (value, resyncs) = expected;
    let stage = open_text(dir, text)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let read = |stage: &usd::Stage| stage.attribute("/Q.v")?.get::<i32>();
    assert_eq!(read(&stage)?, Some(1), "{row}");
    let (notices, _subscription) = capture_notices(&stage);
    let built = revision(&stage, "/Q");
    let layer = stage.layer(&identifier_by_leaf(&stage, edited))?.expect("loaded");
    edit(&stage, &layer)?;
    assert_eq!(read(&stage)?, Some(value), "{row}");
    assert_eq!(revision(&stage, "/Q") != built, resyncs, "{row}");
    assert_eq!(notices.take().resynced.contains(&sdf::path("/Q")?), resyncs, "{row}");
    layer.save()?;
    let root = dir.path().join("root.usda");
    let fresh = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert_eq!(read(&fresh)?, Some(value), "{row}");
    Ok(stage)
}

/// A prim whose only tie to an instance is a class the instance silences
/// recomposes when an edit can change what the instance composes, and is left
/// alone by any other edit. The values are those C++ 26.08 reads from a stage
/// opened on the edited layers.
#[test]
fn instance_local_structure() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" (
    prepend variantSets = "s"
    variants = {
        string s = "x"
    }
) {
    def "C" {}
    variantSet "s" = {
        "x" {
            over "C" {
                int v = 1
            }
        }
        "z" {
            over "C" {
                int v = 42
            }
        }
    }
}
def "B" {
    def "C" {
        int v = 2
    }
}
def "Extra" {
    def "C" {
        int v = 7
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" {
        int v = 100
    }
}
def "Q" (references = @./asset.usda@) {}
"#;
    type Edit = fn(&usd::Prim) -> Result<()>;
    let rows: [(&str, Edit, i32, bool); 10] = [
        ("ordinary", |i| Ok(i.set_instanceable(false)?), 100, true),
        (
            "replaced",
            |i| Ok(i.references().set([local_reference("/B")])?),
            2,
            true,
        ),
        (
            "stronger",
            |i| Ok(i.references().set([local_reference("/Extra"), local_reference("/A")])?),
            7,
            true,
        ),
        (
            "weaker",
            |i| Ok(i.references().set([local_reference("/A"), local_reference("/Extra")])?),
            1,
            true,
        ),
        ("inherits", |i| Ok(i.inherits().add("/Extra")?), 7, true),
        ("selection", |i| Ok(i.variant_set("s").set_selection("z")?), 42, true),
        (
            "unused selection",
            |i| Ok(i.variant_set("t").set_selection("z")?),
            1,
            true,
        ),
        ("no arc", |i| Ok(i.references().clear()?), 100, true),
        ("inactive", |i| Ok(i.set_active(false)?), 1, false),
        ("kind", |i| Ok(i.set_kind("component")?), 1, false),
    ];
    for (name, edit, value, resyncs) in rows {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("asset.usda"), CLASS_ASSET)?;
        let apply = |stage: &usd::Stage, _: &sdf::LayerHandle| edit(&stage.prim("/I")?);
        let stage = check_instance_edit(&dir, TEXT, name, "root.usda", apply, (value, resyncs))?;
        if name == "weaker" {
            let stack = stage.prim("/Q")?.prim_stack()?;
            let sites: Vec<&str> = stack.iter().map(|site| site.path.as_str()).collect();
            assert_eq!(sites, ["/Q", "/A/C", "/A{s=x}C", "/Extra/C", "/Lib", "/I/C"]);
        }
    }
    Ok(())
}

/// The same holds of an instance in a model the stage references, of one
/// beneath a prim that becomes an instance itself or is removed, and of one a
/// variant holds or adds an arc to. An empty over at the instance in a weaker
/// layer, or an arc an unselected variant adds, leaves the prim alone. The
/// values are those C++ 26.08 reads from a stage opened on the edited layers.
#[test]
fn instance_local_structure_layers() -> Result<()> {
    const SCENE: &str = r#"#usda 1.0
LAYERS
def "A" {
    def "C" {
        int v = 1
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" {
        int v = 100
    }
}
def "Q" (references = @./asset.usda@) {}
"#;
    const NESTED: &str = r#"#usda 1.0
def "B" {}
def "A" {
    def "C" {
        int v = 1
    }
}
def "P" (references = </B>) {
    def "I" (
        instanceable = true
        references = </A>
    ) {}
}
def "Q" (references = @./nested.usda@</Lib>) {}
"#;
    const VARIANT: &str = r#"#usda 1.0
def "A" {
    def "C" {
        int v = 1
    }
}
def "Extra" {
    def "C" {
        int v = 7
    }
}
def "P" (
    prepend variantSets = "s"
    variants = {
        string s = "x"
    }
) {
    LOCAL
    variantSet "s" = {
        "x" {
            HELD
        }
    }
}
def "Q" (references = @./nested.usda@</Lib>) {}
"#;
    const INSTANCE: &str = r#"def "I" (
        instanceable = true
        references = </A>
    ) {}"#;
    const NESTED_ASSET: &str = r#"#usda 1.0
class "P" {
    class "I" {
        class "C" {
            int v = 5
        }
    }
}
def "Lib" (inherits = </P/I/C>) {}
"#;
    type Edit = fn(&mut sdf::LayerEdit<'_>) -> std::result::Result<(), sdf::AuthoringError>;
    let model = SCENE.replace("LAYERS", "");
    let layered = SCENE.replace("LAYERS", "(\n    subLayers = [@./weak.usda@]\n)");
    let referrer = "#usda 1.0\ndef \"Q\" (references = @./model.usda@</Q>) {}\n";
    let ordinary: Edit = |e| {
        e.prim_mut("/I")?.expect("authored").set_instanceable(false);
        Ok(())
    };
    let instance: Edit = |e| {
        e.prim_mut("/P")?.expect("authored").set_instanceable(true);
        Ok(())
    };
    let removed: Edit = |e| {
        e.remove_spec(&sdf::path("/P")?)?;
        Ok(())
    };
    fn refer(e: &mut sdf::LayerEdit<'_>, at: &str) -> std::result::Result<(), sdf::AuthoringError> {
        let mut prim = sdf::PrimSpec::new(e.data_mut(), at, sdf::Specifier::Over, "")?;
        prim.set(
            sdf::FieldKey::References,
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([local_reference("/Extra")])),
        );
        Ok(())
    }
    let extra: Edit = |e| refer(e, "/P{s=x}I");
    let unselected: Edit = |e| refer(e, "/P{s=y}I");
    let held: Edit = |e| {
        e.prim_mut("/P{s=x}I")?.expect("authored").set_instanceable(false);
        Ok(())
    };
    let over: Edit = |e| sdf::PrimSpec::new(e.data_mut(), "/I", sdf::Specifier::Over, "").map(drop);
    let bare = NESTED.replace(r#"def "P" (references = </B>)"#, r#"def "P""#);
    let in_variant = VARIANT.replace("LOCAL", "").replace("HELD", INSTANCE);
    let beside_variant = VARIANT.replace("LOCAL", INSTANCE).replace("HELD", "");
    // The variant the prim selects comes with the edit.
    let unheld = beside_variant.replace(r#""x" {"#, r#""y" {"#);
    let two_variants = beside_variant.replace(r#""x" {"#, "\"y\" {}\n        \"x\" {");
    let rows: [(&str, &str, &str, Edit, i32, bool); 8] = [
        ("model", referrer, "model.usda", ordinary, 100, true),
        ("becomes an instance", NESTED, "root.usda", instance, 5, true),
        ("removed", &bare, "root.usda", removed, 5, true),
        ("held by a variant", &in_variant, "root.usda", held, 1, true),
        ("arc from a variant", &beside_variant, "root.usda", extra, 7, true),
        ("arc from a new variant", &unheld, "root.usda", extra, 7, true),
        ("unselected variant", &two_variants, "root.usda", unselected, 1, false),
        ("empty over", &layered, "weak.usda", over, 1, false),
    ];
    for (row, text, edited, edit, value, resyncs) in rows {
        let dir = tempfile::tempdir()?;
        let files = [
            ("asset.usda", CLASS_ASSET),
            ("nested.usda", NESTED_ASSET),
            ("model.usda", &model),
            ("weak.usda", "#usda 1.0\n"),
        ];
        for (name, text) in files {
            fs::write(dir.path().join(name), text)?;
        }
        let apply = |_: &usd::Stage, layer: &sdf::LayerHandle| {
            layer.edit(edit)?;
            Ok(())
        };
        check_instance_edit(&dir, text, row, edited, apply, (value, resyncs))?;
    }
    Ok(())
}

/// The first spec at an arc target of an instanceable prim, or the loss of the
/// last, can change whether the prim is an instance or what it shares. Either
/// resyncs a prim that reads a child of it, even where the value stays. A spec
/// at the inert specialized target, or at one another layer holds too,
/// leaves the reader alone. The values are those C++ 26.08 reads from a stage
/// opened on the edited layers.
#[test]
fn instance_shared_content() -> Result<()> {
    /// An edit of the stage.
    type Step = fn(&usd::Stage) -> Result<()>;
    /// Adds an empty over at `path` of the layer `leaf` names.
    fn over(stage: &usd::Stage, leaf: &str, path: &str) -> Result<()> {
        let layer = stage.layer(&identifier_by_leaf(stage, leaf))?.expect("loaded");
        layer.edit(|e| sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Over, "").map(drop))?;
        Ok(())
    }
    /// Removes the spec at `path` of the layer `leaf` names.
    fn remove(stage: &usd::Stage, leaf: &str, path: &str) -> Result<()> {
        let layer = stage.layer(&identifier_by_leaf(stage, leaf))?.expect("loaded");
        layer.edit(|e| e.remove_spec(&sdf::path(path)?).map(drop))?;
        Ok(())
    }
    const ROOT: &str = "root.usda";
    const WEAK: &str = "weak.usda";
    const TEXT: &str = r#"#usda 1.0
def "I" (
    instanceable = true
    ARCS
) {
    over "C" {
        int v = 100
    }
}
def "Base" {
    def "A" {
        def "C" {
            int v = 7
        }
    }
}
def "P" (references = </Base>) {}
def "B" {
    int v = 1
}
def "D" {}
def "Out" (references = [</I/C>, </B>]) {}
"#;
    let arcs = |arcs: &str| TEXT.replace("ARCS", arcs);
    let layered = arcs("references = </A>").replace("#usda 1.0", "#usda 1.0\n(\n    subLayers = [@./weak.usda@]\n)");
    let class = arcs("references = </A>").replace("[</I/C>, </B>]", "@./asset.usda@");
    let masked = arcs("references = </A>").replace("instanceable = true", "instanceable = false");
    let add: Step = |s| over(s, ROOT, "/A");
    let drop_it: Step = |s| remove(s, ROOT, "/A");
    // The name of a case, its root layer, the value the reader opens with, and
    // per edit the value it leaves and whether it resyncs the reader.
    type Row = (&'static str, String, i32, Vec<(Step, i32, bool)>);
    let rows: Vec<Row> = vec![
        (
            "inherits",
            arcs("inherits = </A>"),
            100,
            vec![(add, 1, true), (drop_it, 100, true)],
        ),
        (
            "references",
            arcs("references = </A>"),
            100,
            vec![(add, 1, true), (drop_it, 100, true)],
        ),
        (
            "payload",
            arcs("payload = </A>"),
            100,
            vec![(add, 1, true), (drop_it, 100, true)],
        ),
        ("class", class, 100, vec![(add, 5, true), (drop_it, 100, true)]),
        (
            "specializes",
            arcs("specializes = </A>"),
            100,
            vec![(add, 100, false), (drop_it, 100, false)],
        ),
        // The other target keeps the prim an instance.
        (
            "two targets",
            arcs("references = [</A>, </D>]"),
            1,
            vec![(add, 1, true), (drop_it, 1, true)],
        ),
        (
            "beneath a target",
            arcs("references = [</P/A>, </D>]"),
            1,
            vec![
                (|s| over(s, ROOT, "/P/A"), 7, true),
                (|s| remove(s, ROOT, "/P/A"), 1, true),
            ],
        ),
        (
            "swapped",
            arcs("references = [</A>, </E>]"),
            100,
            vec![
                (add, 1, true),
                (
                    |s| {
                        s.root_layer().edit(|e| {
                            e.remove_spec(&sdf::path("/A")?)?;
                            sdf::PrimSpec::new(e.data_mut(), "/E", sdf::Specifier::Over, "").map(drop)
                        })?;
                        Ok(())
                    },
                    1,
                    true,
                ),
                (|s| remove(s, ROOT, "/E"), 100, true),
            ],
        ),
        (
            "two layers",
            layered.clone(),
            1,
            vec![
                (add, 1, false),
                (|s| remove(s, WEAK, "/A"), 1, false),
                (drop_it, 100, true),
            ],
        ),
        (
            "muted",
            layered,
            1,
            vec![
                (
                    |s| {
                        s.mute_layer(identifier_by_leaf(s, WEAK));
                        Ok(())
                    },
                    100,
                    true,
                ),
                (
                    |s| {
                        s.unmute_layer(&s.muted_layers()[0]);
                        Ok(())
                    },
                    1,
                    true,
                ),
            ],
        ),
        (
            "instanceable later",
            masked,
            100,
            vec![
                (add, 100, false),
                (|s| Ok(s.prim("/I")?.set_instanceable(true).map(drop)?), 1, true),
                (drop_it, 100, true),
            ],
        ),
    ];
    for (name, text, initial, steps) in rows {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("asset.usda"), CLASS_ASSET)?;
        fs::write(dir.path().join(WEAK), "#usda 1.0\nover \"A\" {}\n")?;
        let stage = open_text(&dir, &text)?;
        stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
        let read = || stage.attribute("/Out.v")?.get::<i32>();
        assert_eq!(read()?, Some(initial), "{name}");
        let (notices, _subscription) = capture_notices(&stage);
        for (at, (step, value, resyncs)) in steps.into_iter().enumerate() {
            let built = revision(&stage, "/Out");
            step(&stage)?;
            assert_eq!(read()?, Some(value), "{name} {at}");
            assert_eq!(revision(&stage, "/Out") != built, resyncs, "{name} {at}");
            let resynced = notices.take().resynced.contains(&sdf::path("/Out")?);
            // The notices captured are those of edits.
            assert!(name == "muted" || resynced == resyncs, "{name} {at}");
        }
    }
    Ok(())
}

/// A spec at the arc target of an inactive instanceable prim recomposes the
/// index of a prim beneath it that reads another child of it. The stage holds
/// no prototype for such a prim, so its own index is what the edit drops. The
/// stacks are those a C++ 26.08 `PcpCache` composes on the edited layer.
#[test]
fn inactive_instance_shared_content() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "Base" {
    def "A" {
        def "C" {
            int v = 7
        }
    }
}
def "P" (references = </Base>) {}
def "D" {
    def "W" (references = </I/C>) {}
}
def "I" (
    active = false
    instanceable = true
    references = [</P/A>, </D>]
) {
    over "C" {
        int v = 100
    }
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_text(&dir, TEXT)?;
    let stack = || -> Result<Vec<sdf::Path>> {
        let sites = stage.prim_index("/I/W")?.prim_stack()?;
        Ok(sites.into_iter().map(|site| site.path).collect())
    };
    assert_eq!(stack()?, paths(&["/D/W"]));
    let layer = stage.root_layer();
    layer.edit(|e| sdf::PrimSpec::new(e.data_mut(), "/P/A", sdf::Specifier::Over, "").map(drop))?;
    assert_eq!(stack()?, paths(&["/D/W", "/Base/A/C"]));
    layer.edit(|e| e.remove_spec(&sdf::path("/P/A")?).map(drop))?;
    assert_eq!(stack()?, paths(&["/D/W"]));
    Ok(())
}

/// A variant set declared on a class overridden beneath an instance, in a layer
/// stronger than those that hold it, is among the sets of a prim that inherits
/// the class (C++ 26.08).
#[test]
fn instance_local_class_sets() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)
def "A" {
    def "C" {
        int v = 1
    }
}
def "I" (
    instanceable = true
    references = </A>
) {}
def "Q" (references = @./asset.usda@) {}
"#;
    const WEAK: &str = r#"#usda 1.0
over "I" {
    over "C" {
        int v = 100
    }
}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("asset.usda"), CLASS_ASSET)?;
    fs::write(dir.path().join("weak.usda"), WEAK)?;
    let stage = open_text(&dir, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let names = || stage.prim("/Q")?.variant_sets().names();
    assert!(names()?.is_empty());
    stage.root_layer().edit(|e| {
        sdf::PrimSpec::new(e.data_mut(), "/I/C", sdf::Specifier::Over, "")?;
        name_set(e, &sdf::path("/I/C")?);
        Ok::<_, sdf::AuthoringError>(())
    })?;
    assert_eq!(names()?, ["s"]);
    Ok(())
}

/// An edit beneath an instance reports a prim whose arc names the edited
/// opinions' ancestor, and changes none of its variant sets (C++ 26.08).
#[test]
fn instance_local_erased_site() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "Only" {}
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "Only" {}
}
def "Out" (references = </I/Only>) {
    def "K" {}
}
"#;
    let stage = open_text(&tempfile::tempdir()?, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let (notices, _subscription) = capture_notices(&stage);
    let site = sdf::path("/I/Only/K")?;
    let check = |edit: &str| -> Result<()> {
        assert_eq!(
            notices.take().resynced,
            paths(&["/Out/K", "/__Prototype_1/Only/K"]),
            "{edit}"
        );
        assert!(stage.prim("/Out/K")?.variant_sets().names()?.is_empty(), "{edit}");
        Ok(())
    };
    let root = stage.root_layer();
    root.edit(|e| sdf::PrimSpec::new(e.data_mut(), &site, sdf::Specifier::Over, "").map(drop))?;
    check("add")?;
    root.edit(|e| {
        name_set(e, &site);
        Ok::<_, sdf::AuthoringError>(())
    })?;
    check("name a set")?;
    root.edit(|e| e.remove_spec(&site).map(drop))?;
    check("remove")
}

/// An empty over added at or beneath the opinion an arc names in an instance
/// resyncs the prim the arc composes, and one removed changes its info alone.
/// Neither changes what an instance referencing it shares (C++ 26.08).
#[test]
fn instance_local_over_rows() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "Only" {
        def "Z" {}
    }
}
def "I" (
    instanceable = true
    references = </A>
) {}
def "Out" (
    instanceable = FLAG
    references = </I/Only>
) {
    def "K" {
        def "L" {}
    }
}
def "Other" (
    instanceable = FLAG
    references = </A/Only>
) {}
"#;
    for flag in ["true", "false"] {
        let stage = open_text(&tempfile::tempdir()?, &TEXT.replace("FLAG", flag))?;
        stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
        let prototype = || stage.prim("/Out")?.prototype();
        let shared = prototype()?;
        assert_eq!(shared.is_some(), flag == "true");
        assert_eq!(stage.prim("/Other")?.prototype()?, shared);
        let (notices, _subscription) = capture_notices(&stage);
        let sites = match flag {
            "true" => vec![("/I/Only", "/Out")],
            _ => vec![
                ("/I/Only", "/Out"),
                ("/I/Only/K", "/Out/K"),
                ("/I/Only/K/L", "/Out/K/L"),
            ],
        };
        for (site, out) in &sites {
            stage
                .root_layer()
                .edit(|e| sdf::PrimSpec::new(e.data_mut(), *site, sdf::Specifier::Over, "").map(drop))?;
            let notice = notices.take();
            assert!(notice.resynced.contains(&sdf::path(out)?), "add {site}: {notice:?}");
            assert!(
                !notice.resynced.contains(&sdf::path("/Other")?),
                "add {site}: {notice:?}"
            );
            if let Some(prototype) = &shared {
                assert!(notice.resynced.contains(prototype), "add {site}: {notice:?}");
                let children = stage.prim(prototype)?.children()?;
                assert_eq!(children.len(), 1, "add {site}");
            }
        }
        for (site, out) in sites.iter().rev() {
            stage
                .root_layer()
                .edit(|e| e.remove_spec(&sdf::path(site)?).map(drop))?;
            let notice = notices.take();
            assert!(!notice.resynced.contains(&sdf::path(out)?), "remove {site}: {notice:?}");
            assert!(
                notice.changed_info_only.contains(&sdf::path(out)?),
                "remove {site}: {notice:?}"
            );
        }
        assert_eq!(prototype()?, shared);
    }
    Ok(())
}

/// A spec that fills in an ancestral arc of one instance leaves the prototype
/// it shares, and the other instances, as they are.
#[test]
fn instance_ancestral_fill_in() -> Result<()> {
    const ASSET: &str = "#usda 1.0\ndef \"X\" {}\n";
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "Z" {}
}
def "W" (references = @./asset.usda@</X>) {
    def "Out" (
        instanceable = true
        references = </A>
    ) {}
}
def "Other" (
    instanceable = true
    references = </A>
) {}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("asset.usda"), ASSET)?;
    let stage = open_text(&dir, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let shared = stage.prim("/W/Out")?.prototype()?.expect("an instance");
    let (notices, _subscription) = capture_notices(&stage);
    let asset = stage.layer(&identifier_by_leaf(&stage, "asset.usda"))?.expect("loaded");
    asset.edit(|e| sdf::PrimSpec::new(e.data_mut(), "/X/Out", sdf::Specifier::Over, "").map(drop))?;
    let notice = notices.take();
    assert!(notice.resynced.contains(&sdf::path("/W/Out")?), "{notice:?}");
    assert!(!notice.resynced.contains(&sdf::path("/Other")?), "{notice:?}");
    for instance in ["/W/Out", "/Other"] {
        assert_eq!(stage.prim(instance)?.prototype()?.as_ref(), Some(&shared));
    }
    assert_eq!(stage.prim(&shared)?.children()?.len(), 1);
    Ok(())
}

/// A spec that fills in an arc of an instance gives it another prototype,
/// whatever other site the edit writes and in either order (C++ 26.08).
#[test]
fn instance_shared_fill_in() -> Result<()> {
    const TWO: &str = r#"#usda 1.0
def "A" {
    def "Only" {}
}
def "Alt" (
    instanceable = true
    references = </A/Only>
) {}
def "I" (
    instanceable = true
    references = </A>
) {}
def "Out" (
    instanceable = true
    references = [</I/Only>, <REF>]
) {}
"#;
    // Before and after `/I/Only` in path order.
    for target in ["/B", "/Ref"] {
        let sites = ["/I/Only", target];
        let stage = open_text(&tempfile::tempdir()?, &TWO.replace("REF", target))?;
        stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
        let shared = stage.prim("/Alt")?.prototype()?.expect("an instance");
        assert_eq!(stage.prim("/Out")?.prototype()?.as_ref(), Some(&shared));
        stage.root_layer().edit(|e| {
            sites
                .iter()
                .try_for_each(|site| sdf::PrimSpec::new(e.data_mut(), *site, sdf::Specifier::Over, "").map(drop))
        })?;
        let own = stage.prim("/Out")?.prototype()?.expect("still an instance");
        for (prototype, instance) in [(&shared, "/Alt"), (&own, "/Out")] {
            assert_eq!(stage.prim(prototype)?.instances()?, [sdf::path(instance)?], "{sites:?}");
        }
    }
    Ok(())
}

/// A spec a relocation maps from beneath a prototype back onto its root leaves
/// the prototype as it is (C++ 26.08).
#[test]
fn prototype_relocated_onto() -> Result<()> {
    const WEAK: &str = r#"#usda 1.0
over "X" {
    over "W" {
        over "Old" {}
    }
}
"#;
    const ASSET: &str = r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
    relocates = {
        </P/W/Old>: </Model>
    }
)
def "X" {
    def "W" {}
}
def "Geo" {}
def "P" (references = </X>) {
    def "W" (
        instanceable = true
        references = </Geo>
    ) {}
}
def "Model" {
    def "Child" (
        instanceable = false
        references = </P/W>
    ) {}
}
"#;
    const TEXT: &str = r#"#usda 1.0
def "I" (
    instanceable = true
    references = @./asset.usda@</Model>
) {}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("weak.usda"), WEAK)?;
    fs::write(dir.path().join("asset.usda"), ASSET)?;
    let stage = open_text(&dir, TEXT)?;
    let prototype = stage.prim("/I")?.prototype()?.expect("an instance");
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    assert_eq!(stage.prim("/I/Child")?.children()?.len(), 0);
    let asset = stage.layer(&identifier_by_leaf(&stage, "asset.usda"))?.expect("loaded");
    asset.edit(|e| sdf::PrimSpec::new(e.data_mut(), "/X/W/Old", sdf::Specifier::Over, "").map(drop))?;
    assert_eq!(stage.prim("/I")?.prototype()?.as_ref(), Some(&prototype));
    assert_eq!(stage.prim(&prototype)?.children()?.len(), 1);
    Ok(())
}

/// A spec a referenced layer holds at a prototype's own path leaves the
/// prototype as it is, whatever other site the edit writes (C++ 26.08).
#[test]
fn prototype_path_in_asset() -> Result<()> {
    const ASSET: &str = r#"#usda 1.0
def "A" {
    def "Only" {
        def "Z" {}
    }
}
def "z" (
    instanceable = true
    references = </A>
) {}
"#;
    const TEXT: &str = r#"#usda 1.0
def "Out" (
    instanceable = true
    references = @./asset.usda@</z/Only>
) {}
"#;
    for sites in [&["/__Prototype_1"][..], &["/__Prototype_1", "/z/Only"]] {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("asset.usda"), ASSET)?;
        let stage = open_text(&dir, TEXT)?;
        stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
        let prototype = stage.prim("/Out")?.prototype()?.expect("an instance");
        assert_eq!(prototype, sdf::path("/__Prototype_1")?);
        let (_notices, _subscription) = capture_notices(&stage);
        let asset = stage.layer(&identifier_by_leaf(&stage, "asset.usda"))?.expect("loaded");
        asset.edit(|e| {
            sites
                .iter()
                .try_for_each(|site| sdf::PrimSpec::new(e.data_mut(), *site, sdf::Specifier::Over, "").map(drop))
        })?;
        assert_eq!(stage.prim("/Out")?.prototype()?.as_ref(), Some(&prototype), "{sites:?}");
        assert_eq!(stage.prim(&prototype)?.children()?.len(), 1, "{sites:?}");
    }
    Ok(())
}

/// A spec at the target of a relocation, which the relocated prim does not
/// read, leaves the prototype of a relocated instance as it is, with the
/// prototype an instance nested in it shares (C++ 26.08).
#[test]
fn instance_relocated_over() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
(
    relocates = {
        </B/Old>: </B/New>
    }
)
def "Leaf" {}
def "Geo" {
    def "N" (
        instanceable = true
        references = </Leaf>
    ) {}
}
def "RefB" {
    def "Old" (
        instanceable = true
        references = </Geo>
    ) {}
}
def "B" (references = </RefB>) {}
def "Other" (
    instanceable = true
    references = </Leaf>
) {}
"#;
    let stage = open_text(&tempfile::tempdir()?, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let shared = stage.prim("/B/New")?.prototype()?.expect("an instance");
    let leaf = stage.prim("/Other")?.prototype()?;
    assert_eq!(stage.prim("/B/New/N")?.prototype()?, leaf);
    let (notices, _subscription) = capture_notices(&stage);
    stage
        .root_layer()
        .edit(|e| sdf::PrimSpec::new(e.data_mut(), "/RefB/New", sdf::Specifier::Over, "").map(drop))?;
    let notice = notices.take();
    assert!(!notice.resynced.contains(&sdf::path("/Other")?), "{notice:?}");
    assert_eq!(stage.prim("/B/New")?.prototype()?.as_ref(), Some(&shared));
    assert_eq!(stage.prim(&shared)?.children()?.len(), 1);
    Ok(())
}

/// One edit that empties an arc target of an instance and writes beneath
/// another gives the instance a new prototype (C++ 26.08).
#[test]
fn instance_shared_emptied() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "A" {
    def "Only" {
        def "Z" {}
    }
}
over "Base" {}
def "I" (
    instanceable = true
    references = </A>
) {}
def "Out" (
    instanceable = true
    references = [</I/Only>, </Base>]
) {}
"#;
    let stage = open_text(&tempfile::tempdir()?, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let shared = stage.prim("/Out")?.prototype()?.expect("an instance");
    stage.root_layer().edit(|e| {
        e.remove_spec(&sdf::path("/Base")?)?;
        sdf::PrimSpec::new(e.data_mut(), "/I/Only", sdf::Specifier::Over, "").map(drop)
    })?;
    let own = stage.prim("/Out")?.prototype()?.expect("still an instance");
    assert_ne!(own, shared);
    assert_eq!(stage.prim(&own)?.children()?.len(), 1);
    Ok(())
}

/// A spec an instance's target reads through its parent reaches the prototype,
/// though no node held its site (C++ 26.08).
#[test]
fn instance_shared_parent_arc() -> Result<()> {
    const TEXT: &str = r#"#usda 1.0
def "X" {}
def "A" (references = </X>) {
    def "Only" {}
}
def "Out" (
    instanceable = true
    references = </A/Only>
) {}
"#;
    let stage = open_text(&tempfile::tempdir()?, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let shared = stage.prim("/Out")?.prototype()?;
    let (notices, _subscription) = capture_notices(&stage);
    let site = sdf::path("/X/Only")?;
    stage
        .root_layer()
        .edit(|e| sdf::PrimSpec::new(e.data_mut(), site.clone(), sdf::Specifier::Over, "").map(drop))?;
    let notice = notices.take();
    let prototype = stage.prim("/Out")?.prototype()?.expect("an instance");
    assert_eq!(Some(&prototype), shared.as_ref());
    for prim in [&sdf::path("/Out")?, &prototype] {
        assert!(notice.resynced.contains(prim), "{prim}: {notice:?}");
    }
    stage
        .root_layer()
        .edit(|e| sdf::PrimSpec::new(e.data_mut(), "/X/Only/New", sdf::Specifier::Def, "").map(drop))?;
    assert_eq!(stage.prim(&prototype)?.children()?.len(), 1);
    Ok(())
}

/// A spec removed beneath an instance in another layer changes the info of the
/// prim that reads it, though the two are spelled alike (C++ 26.08).
#[test]
fn instance_local_same_spelling() -> Result<()> {
    const MODEL: &str = r#"#usda 1.0
def "A" {
    def "Only" {}
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "Only" {
        over "K" {
            over "L" {}
        }
    }
}
"#;
    const TEXT: &str = r#"#usda 1.0
def "I" {
    def "Only" (references = @./model.usda@</I/Only>) {
        def "K" {
            def "L" {}
        }
    }
}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("model.usda"), MODEL)?;
    let stage = open_text(&dir, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let (notices, _subscription) = capture_notices(&stage);
    let model = stage.layer(&identifier_by_leaf(&stage, "model.usda"))?.expect("loaded");
    let site = sdf::path("/I/Only/K/L")?;
    model.edit(|e| e.remove_spec(&site).map(drop))?;
    let notice = notices.take();
    assert!(notice.resynced.is_empty(), "{notice:?}");
    assert_eq!(notice.changed_info_only, [site]);
    Ok(())
}

/// Editing `/I/C` in the model reports nothing for `/Out`, whose index erased
/// the implied class at `/I/C/K`, which holds no spec (C++ 26.08).
#[test]
fn instance_local_erased_class() -> Result<()> {
    const ASSET: &str = r#"#usda 1.0
class "I" {
    class "C" {
        def "K" {
            int v = 5
        }
    }
}
def "Lib" (inherits = </I/C>) {}
"#;
    const MODEL: &str = r#"#usda 1.0
def "A" {
    def "C" {
        int v = 1
    }
}
def "I" (
    instanceable = true
    references = </A>
) {
    over "C" {
        int v = 100
    }
}
def "Q" (references = @./asset.usda@</Lib>) {}
"#;
    const TEXT: &str = r#"#usda 1.0
def "Out" (
    inherits = </I/C/K>
    references = @./model.usda@</Q/K>
) {}
class "I" {
    class "C" {
        class "K" {}
    }
}
"#;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("asset.usda"), ASSET)?;
    fs::write(dir.path().join("model.usda"), MODEL)?;
    let stage = open_text(&dir, TEXT)?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let read = || stage.attribute("/Out.v")?.get::<i32>();
    assert_eq!(read()?, Some(5));
    let (notices, _subscription) = capture_notices(&stage);
    let model = stage.layer(&identifier_by_leaf(&stage, "model.usda"))?.expect("loaded");
    model.edit(|e| {
        let doc = vt::Value::String("x".into());
        e.data_mut()
            .set_field(&sdf::path("/I/C")?, sdf::FieldKey::Documentation.as_str(), doc);
        Ok::<_, sdf::AuthoringError>(())
    })?;
    let notice = notices.take();
    assert!(notice.changed_info_only.is_empty() && notice.resynced.is_empty());
    Ok(())
}

/// A prim that a relocation names keeps its place while the source spec comes
/// and goes, and leaves and returns with the relocation. The rows are C++
/// 26.08's.
#[test]
fn relocation_named_prim_edits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    relocates = { </A/X>: </B/K> }
)
def "Base" {}
def "A" (references = </Base>) {}
def "B" {}
def "View" (references = </B>) {}
"#,
    )?;
    let named = ["/B/K", "/View/K"];
    let check = |valid: bool, defined: bool, v: Option<i32>, what: &str| -> Result<()> {
        for path in named {
            let prim = stage.prim(path)?;
            assert_eq!(prim.is_valid()?, valid, "{what}: {path}");
            assert_eq!(prim.is_defined()?, defined, "{what}: {path}");
            let value = stage.attribute(format!("{path}.v").as_str())?.get::<i32>()?;
            assert_eq!(value, v, "{what}: {path}");
        }
        Ok(())
    };
    check(true, false, None, "open")?;

    let (notices, _subscription) = capture_notices(&stage);
    let resynced = || {
        let mut paths = mem::take(&mut *notices.borrow_mut()).resynced;
        paths.sort();
        paths
    };
    stage.root_layer().edit(|edit| {
        let source = sdf::path("/Base/X").unwrap();
        sdf::PrimSpec::new(edit.data_mut(), source.clone(), sdf::Specifier::Def, "")?;
        let v = source.append_property("v").unwrap();
        sdf::AttributeSpec::new(edit.data_mut(), v, "int", sdf::Variability::Varying, true)?.set_default(6)?;
        Ok::<_, sdf::AuthoringError>(())
    })?;
    assert_eq!(resynced(), paths(&["/B/K", "/Base/X", "/View/K"]));
    check(true, true, Some(6), "source added")?;

    let source = sdf::path("/Base/X")?;
    stage.root_layer().edit(|edit| edit.remove_spec(&source).map(drop))?;
    assert_eq!(resynced(), paths(&["/B/K", "/Base/X", "/View/K"]));
    check(true, false, None, "source removed")?;

    let pairs = stage.root_layer().relocates()?;
    stage.root_layer().edit(|edit| edit.set_relocates(Vec::new()))?;
    check(false, false, None, "relocation removed")?;
    stage.root_layer().edit(|edit| edit.set_relocates(pairs))?;
    check(true, false, None, "relocation restored")?;

    let view = stage.prim("/View/K")?;
    view.set_active(false)?;
    assert!(view.is_valid()? && !view.is_active()?);
    assert!(stage.prim("/B/K")?.is_active()?);
    Ok(())
}

/// A name written to a child list with no spec beneath it, on a stage that
/// holds relocations, is a prim while the list holds it, as on a stage opened
/// on the edited layer.
#[test]
fn listed_name_edits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_text(
        &dir,
        "#usda 1.0\n(\n    relocates = { </A/X>: </B/K> }\n)\ndef \"A\" {}\ndef \"B\" { def \"C\" {} }\n",
    )?;
    let agrees = |listed: bool| -> Result<()> {
        let names = stage.prim("/B")?.child_names()?;
        assert_eq!(names.iter().any(|name| name == "N"), listed);
        assert_eq!(stage.prim("/B/N")?.is_valid()?, listed);
        assert!(stage.prim("/B/K")?.is_valid()?);
        Ok(())
    };
    agrees(false)?;
    let edits = [
        (vec!["C", "N"], None, true),
        (vec!["C"], None, false),
        (vec!["C", "N"], Some(["N", "C"]), true),
        (vec!["C"], Some(["C", "N"]), false),
    ];
    for (names, order, listed) in edits {
        stage.root_layer().edit(|layer| {
            let children = vt::Value::token_vec(names);
            let b = sdf::path("/B")?;
            if let Some(order) = order {
                let order = vt::Value::token_vec(order);
                layer.data_mut().set_field(&b, sdf::FieldKey::PrimOrder.as_str(), order);
            }
            layer
                .data_mut()
                .set_field(&b, sdf::ChildrenKey::PrimChildren.as_str(), children);
            Ok::<_, sdf::AuthoringError>(())
        })?;
        agrees(listed)?;
    }
    Ok(())
}

/// An edit of a prim with a reference that fails to load keeps the prims cached
/// beneath it, and is reported as without the reference, also where another
/// prim's children change with the edit.
#[test]
fn failed_reference_notice() -> Result<()> {
    let notice = |asset: &str, changing: bool, added: bool| -> Result<Vec<sdf::Path>> {
        let selects = if changing { "x" } else { "y" };
        let held = if added { "" } else { "over \"D\" {}" };
        let text = format!(
            r#"#usda 1.0
def "E" (variants = {{ string v = "{selects}" }}) {{ {held} }}
def "B" (variants = {{ string v = "y" }}) {{ over "D" {{}} }}
def "Missing" {{}}
def "N" (references = </E>)
{{
    def "D" (references = {asset}</Missing>) {{ def "X" {{ def "Y" {{}} }} }}
}}
def "P" (
    references = [</E>, </B>]
    variantSets = "v"
)
{{
    def "C" {{}}
    def "D" {{ def "X" (specializes = </P/C>) {{}} }}
    variantSet "v" = {{
        "x" {{ over "C" {{ def "KX" {{}} }} }}
        "y" {{ over "C" {{ def "KY" {{}} }} }}
    }}
}}
"#
        );
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("root.usda");
        fs::write(&path, text)?;
        fs::write(dir.path().join("broken.usda"), "#usda 1.0\ndef {")?;
        let stage = usd::Stage::open(path.to_str().expect("utf-8 path"))?;
        for prim in ["/N/D/X/Y", "/P/D/X"] {
            assert!(exists(&stage, prim));
        }
        let cached = revision(&stage, "/N/D/X");
        let (notices, _sink) = capture_notices(&stage);
        stage.edit_layer(stage.root_layer().identifier(), |e| {
            if added {
                sdf::PrimSpec::new(e.data_mut(), "/E/D", sdf::Specifier::Over, "")?;
            } else {
                e.remove_spec(&sdf::path("/E/D")?)?;
            }
            Ok(())
        })?;
        assert_eq!(revision(&stage, "/N/D/X"), cached, "{asset} {changing} {added}");
        let mut resynced = notices.borrow().resynced.clone();
        resynced.sort();
        Ok(resynced)
    };
    for (changing, added) in [(false, false), (false, true), (true, false), (true, true)] {
        let resolved = notice("", changing, added)?;
        for asset in ["@missing.usda@", "@broken.usda@"] {
            assert_eq!(notice(asset, changing, added)?, resolved, "{asset} {changing} {added}");
        }
    }
    Ok(())
}

/// An edit that changes what a prim hands down does not report a child for a
/// reference of the child's that failed to load and still does.
#[test]
fn failed_child_unreported() -> Result<()> {
    let notice = |asset: &str| -> Result<Vec<sdf::Path>> {
        let text = format!(
            "#usda 1.0\ndef \"E\" {{}}\ndef \"Missing\" {{}}\ndef \"N\" (references = </E>) {{\n    \
             def \"D\" {{ def \"X\" (references = {asset}</Missing>) {{ def \"Y\" {{}} }} }}\n}}\n"
        );
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("root.usda");
        fs::write(&path, text)?;
        fs::write(dir.path().join("broken.usda"), "#usda 1.0\ndef {")?;
        let stage = usd::Stage::open(path.to_str().expect("utf-8 path"))?;
        assert!(exists(&stage, "/N/D/X/Y"));
        let (notices, _sink) = capture_notices(&stage);
        stage.override_prim("/E/D")?;
        let mut resynced = notices.borrow().resynced.clone();
        resynced.sort();
        Ok(resynced)
    };
    let resolved = notice("")?;
    assert!(!resolved.contains(&sdf::path("/N/D/X")?), "{resolved:?}");
    for asset in ["@missing.usda@", "@broken.usda@"] {
        assert_eq!(notice(asset)?, resolved, "{asset}");
    }
    Ok(())
}

/// A child whose target names another asset once the file is there opens it,
/// also where another prim recorded that asset's failure.
#[test]
fn moved_target_opens() -> Result<()> {
    for warm in [false, true] {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("root.usda");
        fs::write(
            &path,
            "#usda 1.0\ndef \"E\" {}\ndef \"N\" (references = </E>) {\n    \
             def \"D\" { def \"X\" (references = @t.usda@</T>) {} }\n}\n\
             def \"Q\" (references = @./t.usda@</T>) {}\n",
        )?;
        let stage = usd::Stage::open(path.to_str().expect("utf-8 path"))?;
        assert!(exists(&stage, "/N/D/X"));
        if warm {
            assert!(exists(&stage, "/Q"));
        }
        fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef \"T\" { def \"New\" {} }\n")?;
        stage.override_prim("/E/D")?;
        assert!(exists(&stage, "/N/D/X/New"), "{warm}");
    }
    Ok(())
}

/// A child that composes as before under what its parent hands down stays as
/// it is, and opens a repaired target at an edit of its own.
#[test]
fn kept_child_waits() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("root.usda");
    fs::write(
        &path,
        "#usda 1.0\ndef \"E\" {}\ndef \"N\" (references = </E>) {\n    \
         def \"D\" { def \"X\" (references = @./t.usda@</T>) {} }\n}\n",
    )?;
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef {")?;
    let stage = usd::Stage::open(path.to_str().expect("utf-8 path"))?;
    assert!(exists(&stage, "/N/D/X"));
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef \"T\" { def \"New\" {} }\n")?;
    stage.override_prim("/E/D")?;
    assert!(!exists(&stage, "/N/D/X/New"));
    stage.prim("/N/D/X")?.set_instanceable(true)?;
    assert!(exists(&stage, "/N/D/X/New"));
    Ok(())
}

/// A child that changes with what its parent hands down opens a repaired
/// target, which then recovers for every prim that names it.
#[test]
fn changed_child_retries() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("root.usda");
    fs::write(
        &path,
        r#"#usda 1.0
def "E" (variants = { string v = "x" }) {}
def "B" (variants = { string v = "y" }) { over "D" {} }
def "N" (references = </E>) { def "D" { def "X" (references = @./t.usda@</T>) {} } }
def "P" (
    references = [</E>, </B>]
    variantSets = "v"
)
{
    def "C" {}
    def "D" {
        def "X" (
            references = @./t.usda@</T>
            specializes = </P/C>
        ) {}
    }
    variantSet "v" = {
        "x" { over "C" { def "KX" {} } }
        "y" { over "C" { def "KY" {} } }
    }
}
"#,
    )?;
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef {")?;
    let stage = usd::Stage::open(path.to_str().expect("utf-8 path"))?;
    assert!(exists(&stage, "/N/D/X") && exists(&stage, "/P/D/X/KY"));
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef \"T\" { def \"New\" {} }\n")?;
    stage.override_prim("/E/D")?;
    assert!(exists(&stage, "/P/D/X/KX") && exists(&stage, "/P/D/X/New"));
    assert!(exists(&stage, "/N/D/X/New"));
    Ok(())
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
    let (notices, _sink) = capture_notices(&stage);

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
    let (notices, _sink) = capture_notices(&stage);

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

/// A `framesPerSecond` edit recomposes only from a layer that authors no
/// `timeCodesPerSecond`, whose rate falls back on it, whether the layer is
/// the root, a sublayer or a reference target. Beside an authored rate it
/// keeps every index, and the stage's own layers report the pseudo-root's
/// info (C++ `Pcp_EntryRequiresLayerStackOffsetsChange` sees no rate change).
#[test]
fn fps_edit_follows_rate() -> Result<()> {
    for authored in [true, false] {
        let dir = tempfile::tempdir()?;
        let rate = if authored { "    timeCodesPerSecond = 24\n" } else { "" };
        fs::write(dir.path().join("sub.usda"), format!("#usda 1.0\n(\n{rate})\n"))?;
        fs::write(
            dir.path().join("ref.usda"),
            format!("#usda 1.0\n(\n{rate})\n\ndef \"R\"\n{{\n}}\n"),
        )?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            format!(
                "#usda 1.0\n(\n{rate}    subLayers = [@./sub.usda@]\n)\n\n\
                 def \"A\" (\n    references = @./ref.usda@</R>\n)\n{{\n}}\n"
            ),
        )?;
        let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
        let _ = stage.prim("/A")?.type_name()?;
        let (notices, _sink) = capture_notices(&stage);
        for leaf in ["ref.usda", "sub.usda", "root.usda"] {
            let before = revision(&stage, "/A");
            stage.edit_layer(&identifier_by_leaf(&stage, leaf), |e| {
                e.pseudo_root_mut()?.set_frames_per_second(30.0);
                Ok(())
            })?;
            let n = mem::take(&mut *notices.borrow_mut());
            let _ = stage.prim("/A")?.type_name()?;
            assert_eq!(revision(&stage, "/A") == before, authored, "{leaf}: {n:?}");
            assert_eq!(n.resynced.is_empty(), authored, "{leaf}: {n:?}");
            if leaf != "ref.usda" {
                assert_eq!(n.resynced.contains(&sdf::Path::abs_root()), !authored, "{leaf}: {n:?}");
                if authored {
                    assert_eq!(n.changed_info_only, paths(&["/"]), "{leaf}");
                }
            }
        }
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
        .define_typed_prim("/A", "Xform")
        .unwrap()
        .create_attribute("x", "double")
        .unwrap();
    attr.set(vt::Value::Double(1.0)).unwrap();

    let _ = stage.prim("/A").unwrap().type_name().unwrap();
    let before = revision(&stage, "/A");
    assert!(before.is_some());

    attr.set(vt::Value::Double(2.0)).unwrap();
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
    let prim = stage.define_typed_prim("/A", "Xform").unwrap();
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
    let prim = stage.define_typed_prim("/A", "Xform").unwrap();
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
    let (notices, _sink) = capture_notices(&stage);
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
    // The edited layer is outside the root layer stack, so its pseudo-root is
    // no stage path (C++ `_AddAffectedStagePaths`, stage.cpp:4295-4310).
    assert!(notices.changed_info_only.is_empty(), "{:?}", notices.changed_info_only);
    Ok(())
}

/// Authoring a `defaultPrim` where there was none resyncs every dependent of
/// the layer, as C++ fans out from its pseudo-root site, reaching the prim
/// whose unresolved arc left a placeholder there and `/Explicit` beside it.
#[test]
fn absent_default_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_default_prim_fixture(&dir, None)?;
    let (notices, _sink) = capture_notices(&stage);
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
    assert_eq!(notices.resynced, paths(&["/Empty", "/Explicit"]));
    // The edited layer is outside the root layer stack, so its pseudo-root is
    // no stage path (C++ `_AddAffectedStagePaths`, stage.cpp:4295-4310).
    assert!(notices.changed_info_only.is_empty(), "{:?}", notices.changed_info_only);
    Ok(())
}

/// A target `defaultPrim` of `.` anchors to the pseudo-root, as C++
/// `ConvertDefaultPrimTokenToPath` does, and `..` names nothing. Each move
/// between an absent default, `.`, `..` and a prim resyncs the dependents of
/// the old site, or of `/` for none (26.08 probes). Only the prim composes
/// anything.
#[test]
fn dot_default_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_default_prim_fixture(&dir, None)?;
    let (notices, _sink) = capture_notices(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    let layer = stage.layer(&target)?.expect("target layer is live");
    for (default, y) in [
        (".", None),
        ("Source", Some(1.0)),
        (".", None),
        ("..", None),
        (".", None),
    ] {
        notices.replace(Notices::default());
        // The checked setter refuses `.`, which names no prim.
        layer.edit(|e| {
            e.pseudo_root_mut()?.set_default_prim(default);
            Ok(())
        })?;
        assert_eq!(stage.attribute("/Empty.y")?.get::<f64>()?, y, "{default}");
        let notices = notices.borrow();
        assert_eq!(notices.resynced, paths(&["/Empty", "/Explicit"]), "{default}");
        assert!(
            notices.changed_info_only.is_empty(),
            "{default}: {:?}",
            notices.changed_info_only
        );
    }
    Ok(())
}

/// The same edit on the stage's own root layer, what `Stage::set_default_prim`
/// always writes, resyncs the whole stage, as C++ does: the fanout from the
/// pseudo-root reaches the root dependency of `/`. Only the internal reference
/// that consults the field recomposes.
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
    let (notices, _sink) = capture_notices(&stage);

    let builds = stage.tally().builds;

    stage.set_default_prim("Source")?;

    assert_eq!(notices.borrow().resynced, paths(&["/"]));
    assert!(notices.borrow().changed_info_only.is_empty());
    assert_eq!(
        stage.attribute("/Empty.y")?.get::<f64>()?,
        Some(1.0),
        "and it recomposes against the new default"
    );
    assert_eq!(stage.attribute("/Other.o")?.get::<f64>()?, Some(3.0));
    assert_eq!(stage.tally().builds - builds, 1, "only `/Empty` is rebuilt");
    Ok(())
}

/// Re-spelling the same prim leaves the composed default where it was, so
/// nothing resyncs and nothing is evicted. The authored token did change, so
/// the mounts reading the referenced layer's `/` change info.
#[test]
fn respelling_info_only_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_default_prim_fixture(&dir, Some("Source"))?;
    let count = stage.indexed_count();
    let builds = stage.tally().builds;
    let (notices, _sink) = capture_notices(&stage);

    set_target_default_prim(&stage, "/Source")?;

    // Read through the stage before borrowing the sink's slot: a composed read
    // drains any pending edit, which fires the sink.
    assert_eq!(stage.tally().builds - builds, 0, "nothing is evicted");
    assert_eq!(stage.indexed_count(), count, "nothing is evicted");
    let notices = notices.borrow();
    assert!(notices.resynced.is_empty(), "nothing resyncs: {:?}", notices.resynced);
    // C++ `_AddAffectedStagePaths` reports no stage `/` for a layer outside
    // the root layer stack (stage.cpp:4295-4310).
    assert_eq!(notices.changed_info_only, paths(&["/Empty", "/Explicit"]));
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
    let (notices, _sink) = capture_notices(&stage);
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
        // `/User` reads the root stack below `/` through its variant (C++
        // 26.08 names `/` and `/User`).
        assert_eq!(notices.changed_info_only, paths(&["/", "/User"]));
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
    let (notices, _sink) = capture_notices(&stage);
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
    let (notices, _sink) = capture_notices(&stage);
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

    let (notices, _sink) = capture_notices(&stage);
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
        // The edited layer is not local, so its pseudo-root is no stage path
        // (C++ `_AddAffectedStagePaths`, stage.cpp:4295-4310).
        assert!(notices.changed_info_only.is_empty(), "{:?}", notices.changed_info_only);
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
    let (notices, _sink) = capture_notices(&stage);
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

/// An edit read through a relocation in a nested prototype is named in that
/// prototype, at the relocated path. The rows are C++ 26.08's.
#[test]
fn nested_prototype_relocated_notice() -> Result<()> {
    let value: Edit = |e| {
        let mut v = e.attribute_mut("/Src/Old.v")?.expect("authored");
        v.set_default(vt::Value::Double(2.0))
    };
    let below_source: Edit = |e| sdf::PrimSpec::new(e.data_mut(), "/Src/Old/E", sdf::Specifier::Over, "").map(drop);
    let at_target: Edit = |e| sdf::PrimSpec::new(e.data_mut(), "/B/New", sdf::Specifier::Over, "").map(drop);
    let below_target: Edit = |e| sdf::PrimSpec::new(e.data_mut(), "/B/New/F", sdf::Specifier::Over, "").map(drop);
    let removed: Edit = |e| e.remove_spec(&sdf::path("/Src/Old/K")?).map(drop);
    let rows: [(&str, Edit, &[&str], &[&str]); 5] = [
        ("a value", value, &[], &["/New.v"]),
        ("a prim beneath the source", below_source, &["/New/E"], &[]),
        ("a prim at the target", at_target, &[], &["/New"]),
        ("a prim beneath the target", below_target, &["/New/F"], &["/New"]),
        ("a removed prim", removed, &["/New/K"], &[]),
    ];
    for (name, edit, resynced, info) in rows {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("asset.usda"),
            r#"#usda 1.0
(
    relocates = {
        </B/Old>: </B/New>
    }
)
def "A" {
    def "N" (
        instanceable = true
        references = </B>
    ) {
    }
}
def "B" (
    references = </Src>
) {
}
def "Src" {
    def "Old" {
        double v = 1
        def "K" {
        }
    }
}
"#,
        )?;
        let stage = open_text(
            &dir,
            r#"#usda 1.0
def "I" (
    instanceable = true
    references = @./asset.usda@</A>
) {
}
def "J" (
    instanceable = true
    references = @./asset.usda@</A>
) {
}
"#,
        )?;
        let inner = stage.prim("/I/N")?.prototype()?.expect("an instance");
        assert_eq!(stage.attribute("/I/N/New.v")?.get::<f64>()?, Some(1.0));
        assert!(stage.prim("/I/N/New/K")?.is_valid()?);

        let (notices, _sink) = capture_notices(&stage);
        let asset = stage.layer(&identifier_by_leaf(&stage, "asset.usda"))?.expect("loaded");
        asset.edit(edit)?;

        let sorted = |found: &[sdf::Path]| {
            let mut found: Vec<_> = found.iter().map(ToString::to_string).collect();
            found.sort();
            found
        };
        let named = |tails: &[&str]| tails.iter().map(|tail| format!("{inner}{tail}")).collect::<Vec<_>>();
        let notices = notices.borrow();
        assert_eq!(sorted(&notices.resynced), named(resynced), "{name}: resynced");
        assert_eq!(sorted(&notices.changed_info_only), named(info), "{name}: info");
    }
    Ok(())
}

/// Prims of a prototype whose assets may re-resolve are named in the
/// prototype, a nested one included, and not in the instance it composes from.
/// The rows are C++ 26.08's.
#[test]
fn prototype_asset_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("vars.usda"),
        r#"#usda 1.0
(
    expressionVariables = {
        string V = "a"
    }
)
def "Tex" {
    asset a = @`"${V}.png"`@
}
"#,
    )?;
    fs::write(
        dir.path().join("asset.usda"),
        r#"#usda 1.0
def "B" {
    def "Direct" (
        references = @./vars.usda@</Tex>
    ) {
    }
    def "Nested" (
        instanceable = true
        references = </Inner>
    ) {
    }
}
def "Inner" {
    def "Tex" (
        references = @./vars.usda@</Tex>
    ) {
    }
}
"#,
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
def "I" (
    instanceable = true
    references = @./asset.usda@</B>
) {
}
def "J" (
    instanceable = true
    references = @./asset.usda@</B>
) {
}
"#,
    )?;
    let outer = stage.prim("/I")?.prototype()?.expect("an instance");
    let inner = stage.prim("/I/Nested")?.prototype()?.expect("an instance");
    assert!(stage.attribute("/I/Direct.a")?.get::<vt::Value>()?.is_some());
    assert!(stage.attribute("/I/Nested/Tex.a")?.get::<vt::Value>()?.is_some());

    let (notices, _sink) = capture_notices(&stage);
    let vars = stage.layer(&identifier_by_leaf(&stage, "vars.usda"))?.expect("loaded");
    vars.edit(|e| e.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("b".to_string()))])))?;

    let mut read: Vec<_> = notices
        .borrow()
        .asset_paths_resynced
        .iter()
        .map(ToString::to_string)
        .collect();
    read.sort();
    let mut expected = vec![format!("{outer}/Direct"), format!("{inner}/Tex")];
    expected.sort();
    assert_eq!(read, expected);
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
            vt::Value::AssetPathVec(vec!["./clipA.usda".into(), "./clipB.usda".into()].into()),
        ),
        (
            "manifestAssetPath".to_string(),
            vt::Value::AssetPath("./manifest.usda".into()),
        ),
        ("primPath".to_string(), vt::Value::String("/Model".to_string())),
        (
            "active".to_string(),
            vt::Value::Vec2dVec(vec![gf::vec2d(0.0, active_index)].into()),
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
    let (notices, _sink) = capture_notices(&stage);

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
    let (notices, _sink) = capture_notices(&stage);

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

    let (notices, _sink) = capture_notices(&stage);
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

    let (notices, _sink) = capture_notices(&stage);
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

    let (notices, _sink) = capture_notices(&stage);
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

/// Of two sublayers that relocate one source, the stronger decides where it
/// goes, whichever that is after an edit of `subLayers`.
#[test]
fn sublayer_order_relocates() -> Result<()> {
    let dir = relocated_reference()?;
    let to =
        |target: &str| format!("#usda 1.0\n(\n    relocates = {{\n        </Ref/Inner>: </Ref/{target}>\n    }}\n)\n");
    fs::write(dir.path().join("a.usda"), to("A"))?;
    fs::write(dir.path().join("b.usda"), to("B"))?;
    let root = "#usda 1.0\n(\n    subLayers = [@./a.usda@, @./b.usda@]\n)\n\
        def \"Ref\" (\n    references = @./source.usda@</Source>\n)\n{\n}\n";
    fs::write(dir.path().join("root.usda"), root)?;
    let stage = usd::Stage::open(dir.path().join("root.usda").to_str().unwrap())?;
    let children = || -> Result<Vec<String>> {
        let names = stage.prim("/Ref")?.child_names()?;
        Ok(names.iter().map(ToString::to_string).collect())
    };
    assert_eq!(children()?, ["A"]);

    let edits: [(&[&str], &str); 4] = [
        (&["./b.usda", "./a.usda"], "B"),
        (&["./a.usda"], "A"),
        (&["./b.usda", "./a.usda"], "B"),
        (&[], "Inner"),
    ];
    for (sublayers, child) in edits {
        stage.root_layer().edit(|edit| {
            edit.pseudo_root_mut()?.set_sublayers(sublayers.iter().copied());
            Ok(())
        })?;
        assert_eq!(children()?, [child], "{sublayers:?}");
        assert!(stage.prim(format!("/Ref/{child}").as_str())?.is_valid()?);
    }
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

/// A direct edit of a referenced layer reports stage paths alone: `/P`
/// references `/R` in `t.usda`, and an unrelated stage prim `/R`, spelled
/// like the layer path, is composed and cached. The layer's `/R.v` and
/// `/R/New` reach the stage only as the referencing `/P.v` and `/P/New`
/// (C++ `_AddAffectedStagePaths` adds the edited path itself only for a
/// layer of the stage's root layer stack, stage.cpp:4295-4310), and
/// `changed_fields` names the layer's field for `/P.v` and nothing for the
/// stage's `/R.v`.
#[test]
fn direct_edit_stage_paths() -> Result<()> {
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
    /// Each transaction, its provenance from its record and the rest from
    /// what it changed, which follows the record.
    struct Heard(Rc<RefCell<Vec<DirectEdit>>>, sdf::Path);
    impl usd::StageSink for Heard {
        fn after_commit(&self, _: &usd::Stage, change: &usd::CommittedChange<'_>) {
            self.0.borrow_mut().push(DirectEdit {
                resynced: Vec::new(),
                changed_info_only: Vec::new(),
                fields: Vec::new(),
                direct: matches!(change.provenance, usd::Provenance::DirectLayerEdit),
            });
        }
        fn objects_changed(&self, _: &usd::Stage, change: &usd::ObjectsChanged<'_>) {
            assert_eq!(
                change.changed_fields(&self.1).count(),
                0,
                "the stage's /R.v is untouched"
            );
            let mut heard = self.0.borrow_mut();
            let edit = heard.last_mut().expect("the commit's record came first");
            edit.resynced = change.resynced.to_vec();
            edit.changed_info_only = change.changed_info_only.to_vec();
            edit.fields = change
                .changed_info_only
                .iter()
                .map(|path| (path.clone(), change.changed_fields(path).cloned().collect()))
                .collect();
        }
    }
    let heard = Rc::new(RefCell::new(Vec::<DirectEdit>::new()));
    let (p_v, r_v) = (sdf::path("/P.v")?, sdf::path("/R.v")?);
    let _sink = stage.add_sink(Heard(Rc::clone(&heard), r_v.clone()))?;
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

    assert_eq!(
        *heard.borrow(),
        [
            DirectEdit {
                resynced: Vec::new(),
                changed_info_only: vec![p_v.clone()],
                fields: vec![(p_v, vec![tf::Token::from("default")])],
                direct: true,
            },
            DirectEdit {
                resynced: paths(&["/P/New"]),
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

/// One row of a notice's composed report, with each contributing entry
/// named by its record's layer file and its authored path.
#[derive(Debug, PartialEq)]
struct Row {
    path: String,
    coverage: Option<usd::ObjectCoverage>,
    asset: bool,
    contributors: Vec<(String, String)>,
    fields: Vec<String>,
}

/// Builds a [`Row`] in a test's expectations.
fn row(path: &str, coverage: Option<usd::ObjectCoverage>, contributors: &[(&str, &str)], fields: &[&str]) -> Row {
    Row {
        path: path.into(),
        coverage,
        asset: false,
        contributors: contributors.iter().map(|&(l, p)| (l.into(), p.into())).collect(),
        fields: fields.iter().map(|&f| f.into()).collect(),
    }
}

/// Installs a sink recording each notice's rows, which also checks that the
/// derived path sets agree with them, while the returned subscription lives.
fn capture_rows(stage: &usd::Stage) -> (Rc<RefCell<Vec<Vec<Row>>>>, usd::Subscription) {
    let heard = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&heard);
    let subscription = stage
        .add_sink(usd::ObjectsSink(
            move |_: &usd::Stage, change: &usd::ObjectsChanged<'_>| {
                if !matches!(change.cause, usd::Cause::Commit(_)) {
                    return;
                }
                let leaf = |key: &sdf::LayerKey| {
                    FsPath::new(&key.identifier)
                        .file_name()
                        .map(|name| name.to_string_lossy().into_owned())
                        .unwrap_or_default()
                };
                let rows: Vec<Row> = change
                    .objects
                    .iter()
                    .map(|object| Row {
                        path: object.path().to_string(),
                        coverage: object.coverage(),
                        asset: object.asset_subtree(),
                        contributors: object
                            .contributors()
                            .iter()
                            .map(|&id| {
                                let (layer, path, _) = change.objects.resolve_entry(id).expect("a recorded entry");
                                (leaf(layer), path.to_string())
                            })
                            .collect(),
                        fields: object.changed_fields().map(|f| f.as_str().to_owned()).collect(),
                    })
                    .collect();
                let covered = |keep: fn(Option<usd::ObjectCoverage>) -> bool| -> Vec<sdf::Path> {
                    change
                        .objects
                        .iter()
                        .filter(|object| keep(object.coverage()))
                        .map(|object| object.path().clone())
                        .collect()
                };
                assert_eq!(
                    change.resynced,
                    covered(|c| c.is_some_and(usd::ObjectCoverage::is_resync)).as_slice()
                );
                assert_eq!(
                    change.changed_info_only,
                    covered(|c| c == Some(usd::ObjectCoverage::Info)).as_slice()
                );
                sink.borrow_mut().push(rows);
            },
        ))
        .unwrap();
    (heard, subscription)
}

/// What an authoring step of a variant notice test returns.
type Authored = std::result::Result<(), sdf::AuthoringError>;

/// An edit a variant notice test makes to its layer.
type Edit = fn(&mut sdf::LayerEdit<'_>) -> Authored;

/// The rows a variant notice test expects of an edit, each as its path,
/// coverage, the entry reaching it in the edited layer, and its fields.
type Expected = &'static [(
    &'static str,
    usd::ObjectCoverage,
    Option<&'static str>,
    &'static [&'static str],
)];

const VC: &str = "variantChildren";
const VSC: &str = "variantSetChildren";

/// Adds the variant `name` of the set `set` to `prim`.
fn add(e: &mut sdf::LayerEdit<'_>, prim: &str, set: &str, name: &str) -> Authored {
    e.prim_mut(prim)?
        .expect("the prim is authored")
        .add_variant(set, name)?;
    Ok(())
}

/// Removes the spec at `path` with its subtree.
fn remove(e: &mut sdf::LayerEdit<'_>, path: &str) -> Authored {
    e.remove_spec(&sdf::path(path)?)?;
    Ok(())
}

/// Runs each named edit of `cases` on a fresh stage holding `content`,
/// first in its root layer and then in a sublayer, and checks the one notice
/// it sends against the rows expected, or that it sends none.
fn run_variant_cases(content: &str, cases: &[(&str, Edit, Expected)]) -> Result<()> {
    for sublayer in [false, true] {
        for (name, edit, expected) in cases {
            let dir = tempfile::tempdir()?;
            let root = dir.path().join("root.usda");
            let edited = if sublayer {
                fs::write(&root, "#usda 1.0\n(\n    subLayers = [@sub.usda@]\n)\n")?;
                fs::write(dir.path().join("sub.usda"), format!("#usda 1.0\n{content}"))?;
                "sub.usda"
            } else {
                fs::write(&root, format!("#usda 1.0\n{content}"))?;
                "root.usda"
            };
            let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
            stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
            let (heard, _sink) = capture_rows(&stage);
            stage.edit_layer(&identifier_by_leaf(&stage, edited), edit)?;
            let expected: Vec<Vec<Row>> = match expected.is_empty() {
                true => Vec::new(),
                false => vec![
                    expected
                        .iter()
                        .map(|&(path, coverage, entry, fields)| {
                            let contributors: Vec<_> = entry.map(|entry| (edited, entry)).into_iter().collect();
                            row(path, Some(coverage), &contributors, fields)
                        })
                        .collect(),
                ],
            };
            assert_eq!(*heard.borrow(), expected, "{name}, sublayer {sublayer}");
        }
    }
    Ok(())
}

/// A variant or variant set that comes or goes names its owner's composed
/// variant options changed (`variantChildren`), as C++ 26.08 reports it:
/// info on the owner and each prim reading it when nothing recomposes, and
/// beside the resync when the selected variant or a set goes. The same edits
/// in a sublayer report the same rows. An entry that recomposes the prim
/// (`kind`, `active`) reports nothing for the variant, and one that only
/// changes its type info (`typeName`) still names it.
#[test]
fn variant_lifecycle() -> Result<()> {
    use usd::ObjectCoverage::{Info, SubtreeResync};
    const CONTENT: &str = r#"def "A" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "X" {
            }
        }
        "y" {
            def "Y" {
            }
        }
    }
}
def "R" (
    references = </Src>
) {}
over "Src" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "X" {
            }
        }
        "y" {
            def "Y" {
            }
        }
    }
}
def "N" {}
"#;
    fn author(e: &mut sdf::LayerEdit<'_>, field: &str, value: vt::Value) -> Authored {
        add(e, "/A", "v", "z")?;
        e.data_mut().set_field(&sdf::path("/A{v=z}")?, field, value);
        Ok(())
    }
    let cases: [(&str, Edit, Expected); 14] = [
        (
            "unselected added",
            |e| add(e, "/A", "v", "z"),
            &[("/A", Info, None, &[VC])],
        ),
        (
            "unselected added with a def",
            |e| {
                add(e, "/A", "v", "z")?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=z}Z", sdf::Specifier::Def, "")?;
                Ok(())
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "unselected removed",
            |e| remove(e, "/A{v=y}"),
            &[("/A", Info, None, &[VC])],
        ),
        (
            "selected removed",
            |e| remove(e, "/A{v=x}"),
            &[("/A", SubtreeResync, Some("/A{v=x}"), &[VC])],
        ),
        (
            "second set added",
            |e| add(e, "/A", "w", "a"),
            &[("/A", Info, None, &[VC])],
        ),
        (
            "first set added",
            |e| add(e, "/N", "w", "a"),
            &[("/N", SubtreeResync, Some("/N"), &[VC, VSC])],
        ),
        (
            "set removed",
            |e| remove(e, "/A{v=}"),
            &[("/A", SubtreeResync, Some("/A"), &[VC, VSC])],
        ),
        (
            "def in an unselected variant",
            |e| {
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}C", sdf::Specifier::Def, "")?;
                Ok(())
            },
            &[],
        ),
        ("def removed from an unselected variant", |e| remove(e, "/A{v=y}Y"), &[]),
        (
            "unselected added through a reference",
            |e| add(e, "/Src", "v", "z"),
            &[("/R", Info, None, &[VC]), ("/Src", Info, None, &[VC])],
        ),
        (
            "unselected removed through a reference",
            |e| remove(e, "/Src{v=y}"),
            &[("/R", Info, None, &[VC]), ("/Src", Info, None, &[VC])],
        ),
        (
            "selected removed through a reference",
            |e| remove(e, "/Src{v=x}"),
            &[
                ("/R", SubtreeResync, Some("/Src{v=x}"), &[VC]),
                ("/Src", SubtreeResync, Some("/Src{v=x}"), &[VC]),
            ],
        ),
        (
            "unselected added with a typeName",
            |e| author(e, sdf::FieldKey::TypeName.as_str(), vt::Value::Token("Xform".into())),
            &[("/A", Info, None, &[VC])],
        ),
        (
            "unselected added with a kind",
            |e| author(e, sdf::FieldKey::Kind.as_str(), vt::Value::Token("group".into())),
            &[],
        ),
    ];
    run_variant_cases(CONTENT, &cases)
}

/// A selected variant holding no specs, with an owner and a prim referencing
/// it, beside a prim referencing an `over` in another layer that holds none.
const EMPTY_SPECS: &str = r#"def "A" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
        }
        "y" {
            def "Y" {
            }
        }
    }
}
def "R" (
    references = </A>
) {}
def "I" (
    instanceable = true
    references = </A>
) {}
def "Q" (
    references = @a.usda@</Src>
) {}
"#;

/// Removing a spec that holds nothing from a prim that keeps other specs
/// changes the prim's spec stack alone, which C++ 26.08 reports as info on
/// each prim reading it (`PcpChanges::DidChangeSpecs`): an empty selected
/// variant names its owner's `variantChildren` besides. An instance whose key
/// loses the variant's node recomposes. Re-adding the variant with a `def`
/// composes the `def` again.
#[test]
fn empty_spec_removal() -> Result<()> {
    use usd::ObjectCoverage::{ExactPrimRefresh, Info};
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, format!("#usda 1.0\n{EMPTY_SPECS}"))?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\nover \"Src\" {\n}\ndef \"Other\" {\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
    let (heard, _sink) = capture_rows(&stage);
    stage.edit_layer(&identifier_by_leaf(&stage, "root.usda"), |e| remove(e, "/A{v=x}"))?;
    let removal = [("root.usda", "/A{v=x}")];
    assert_eq!(
        heard.take(),
        [vec![
            row("/A", Some(Info), &removal, &[VC]),
            row("/I", Some(ExactPrimRefresh), &removal, &[VC]),
            row("/R", Some(Info), &removal, &[VC]),
        ]]
    );
    stage.edit_layer(&identifier_by_leaf(&stage, "root.usda"), |e| {
        add(e, "/A", "v", "x")?;
        sdf::PrimSpec::new(e.data_mut(), "/A{v=x}X", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    heard.take();
    assert_eq!(child_names(&stage, "/A"), ["X"]);
    assert_eq!(child_names(&stage, "/R"), ["X"]);
    stage.edit_layer(&identifier_by_leaf(&stage, "a.usda"), |e| remove(e, "/Src"))?;
    assert_eq!(heard.take(), [vec![row("/Q", Some(Info), &[("a.usda", "/Src")], &[])]]);
    Ok(())
}

/// A created prim reports `specifier` among its changed fields when a write
/// changed it from the `over` its spec falls back on, as C++ 26.08 reports
/// `SdfPrimSpec::New` setting it: a `def` or `class` does, set back to `over`
/// in the same edit or removed again, and an `over` does not, nor a write or
/// erase that leaves a spec reading as one. A variant created with an explicit
/// `specifier` recomposes its owner, so it names no `variantChildren`, but
/// one replaced so still does, as the removal C++ reports apart from the add
/// names it.
#[test]
fn created_specifier() -> Result<()> {
    use usd::ObjectCoverage::{ExactPrimRefresh, Info, SubtreeResync};
    const CONTENT: &str = r#"def "A" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
        }
        "y" {
        }
    }
}
over "O" {
}
def "E" {
}
"#;
    fn create(e: &mut sdf::LayerEdit<'_>, path: &str, specifier: sdf::Specifier) -> Authored {
        sdf::PrimSpec::new(e.data_mut(), path, specifier, "")?;
        Ok(())
    }
    fn specify(e: &mut sdf::LayerEdit<'_>, path: &str, specifier: sdf::Specifier) -> Authored {
        e.data_mut().set_field(
            &sdf::path(path)?,
            sdf::FieldKey::Specifier.as_str(),
            vt::Value::Specifier(specifier),
        );
        Ok(())
    }
    fn erase(e: &mut sdf::LayerEdit<'_>, path: &str) -> Authored {
        e.data_mut()
            .erase_field(&sdf::path(path)?, sdf::FieldKey::Specifier.as_str());
        Ok(())
    }
    /// Sets the spec's `specifier`, or erases it (`None`), through the spec
    /// API, which authors as C++ `SdfLayer::SetField` and `EraseField` do.
    fn typed(e: &mut sdf::LayerEdit<'_>, path: &str, specifier: Option<sdf::Specifier>) -> Authored {
        let mut spec = e.prim_mut(path)?.expect("a prim or variant spec");
        match specifier {
            Some(specifier) => spec.set_specifier(specifier),
            None => spec.erase(sdf::FieldKey::Specifier.as_str()),
        }
        Ok(())
    }
    const SPEC: &str = "specifier";
    const VC: &str = "variantChildren";
    fn kind(e: &mut sdf::LayerEdit<'_>, path: &str) -> Authored {
        e.data_mut().set_field(
            &sdf::path(path)?,
            sdf::FieldKey::Kind.as_str(),
            vt::Value::Token(tf::Token::from("component")),
        );
        Ok(())
    }
    let cases: [(&str, Edit, Expected); 24] = [
        (
            "def",
            |e| create(e, "/B", sdf::Specifier::Def),
            &[("/B", SubtreeResync, Some("/B"), &[SPEC])],
        ),
        (
            "class",
            |e| create(e, "/B", sdf::Specifier::Class),
            &[("/B", SubtreeResync, Some("/B"), &[SPEC])],
        ),
        (
            "over",
            |e| create(e, "/B", sdf::Specifier::Over),
            &[("/B", ExactPrimRefresh, Some("/B"), &[])],
        ),
        (
            "def restored to over",
            |e| {
                create(e, "/B", sdf::Specifier::Def)?;
                specify(e, "/B", sdf::Specifier::Over)
            },
            &[("/B", SubtreeResync, Some("/B"), &[SPEC])],
        ),
        (
            "over made def",
            |e| {
                create(e, "/B", sdf::Specifier::Over)?;
                specify(e, "/B", sdf::Specifier::Def)
            },
            &[("/B", SubtreeResync, Some("/B"), &[SPEC])],
        ),
        (
            "def in the selected variant",
            |e| create(e, "/A{v=x}C", sdf::Specifier::Def),
            &[("/A/C", SubtreeResync, Some("/A{v=x}C"), &[SPEC])],
        ),
        (
            "def replaces a def",
            |e| {
                remove(e, "/E")?;
                create(e, "/E", sdf::Specifier::Def)
            },
            &[("/E", SubtreeResync, Some("/E"), &[SPEC])],
        ),
        (
            "over replaces a def",
            |e| {
                remove(e, "/E")?;
                create(e, "/E", sdf::Specifier::Over)
            },
            &[("/E", SubtreeResync, Some("/E"), &[])],
        ),
        (
            "def created and removed",
            |e| {
                create(e, "/B", sdf::Specifier::Def)?;
                remove(e, "/B")
            },
            &[("/B", SubtreeResync, Some("/B"), &[SPEC])],
        ),
        (
            "variant with a specifier",
            |e| {
                add(e, "/A", "v", "z")?;
                specify(e, "/A{v=z}", sdf::Specifier::Def)
            },
            &[],
        ),
        (
            "over with its specifier erased",
            |e| {
                create(e, "/B", sdf::Specifier::Over)?;
                erase(e, "/B")
            },
            &[("/B", ExactPrimRefresh, Some("/B"), &[])],
        ),
        (
            "unselected variant replaced by a def",
            |e| {
                remove(e, "/A{v=y}")?;
                add(e, "/A", "v", "y")?;
                specify(e, "/A{v=y}", sdf::Specifier::Def)
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "selected variant replaced by a def",
            |e| {
                remove(e, "/A{v=x}")?;
                add(e, "/A", "v", "x")?;
                specify(e, "/A{v=x}", sdf::Specifier::Def)
            },
            &[("/A", SubtreeResync, Some("/A{v=x}"), &[SPEC, VC])],
        ),
        (
            "over written, variant removed and recreated",
            |e| {
                specify(e, "/A{v=y}", sdf::Specifier::Over)?;
                remove(e, "/A{v=y}")?;
                add(e, "/A", "v", "y")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "over written on a variant",
            |e| specify(e, "/A{v=y}", sdf::Specifier::Over),
            &[],
        ),
        (
            "def set over, erased and set def",
            |e| {
                specify(e, "/E", sdf::Specifier::Over)?;
                erase(e, "/E")?;
                specify(e, "/E", sdf::Specifier::Def)
            },
            &[("/E", SubtreeResync, Some("/E"), &[SPEC])],
        ),
        (
            "def set over, erased and removed",
            |e| {
                specify(e, "/E", sdf::Specifier::Over)?;
                erase(e, "/E")?;
                remove(e, "/E")
            },
            &[("/E", SubtreeResync, Some("/E"), &[SPEC])],
        ),
        ("held over erased", |e| erase(e, "/O"), &[]),
        ("held over erased by the spec", |e| typed(e, "/O", None), &[]),
        (
            "held def erased by the spec",
            |e| typed(e, "/E", None),
            &[("/E", SubtreeResync, Some("/E"), &[SPEC])],
        ),
        (
            "def set, variant removed, recreated and set def",
            |e| {
                specify(e, "/A{v=y}", sdf::Specifier::Def)?;
                remove(e, "/A{v=y}")?;
                add(e, "/A", "v", "y")?;
                specify(e, "/A{v=y}", sdf::Specifier::Def)
            },
            &[],
        ),
        (
            "variant removed, recreated and set kind and def",
            |e| {
                remove(e, "/A{v=y}")?;
                add(e, "/A", "v", "y")?;
                kind(e, "/A{v=y}")?;
                specify(e, "/A{v=y}", sdf::Specifier::Def)
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "kind set, variant removed, recreated and set def",
            |e| {
                kind(e, "/A{v=y}")?;
                remove(e, "/A{v=y}")?;
                add(e, "/A", "v", "y")?;
                specify(e, "/A{v=y}", sdf::Specifier::Def)
            },
            &[],
        ),
        (
            "over set and erased on a variant by the spec",
            |e| {
                typed(e, "/A{v=y}", Some(sdf::Specifier::Over))?;
                typed(e, "/A{v=y}", None)
            },
            &[],
        ),
    ];
    run_variant_cases(CONTENT, &cases)
}

/// A prim that becomes an instance, or stops being one, exchanges the prims
/// beneath it, which its row covers.
#[test]
fn instance_flip_coverage() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "P" (
    instanceable = true
    references = @a.usda@</A>
) {
    def "D" {
    }
}
"#,
    )?;
    fs::write(dir.path().join("a.usda"), "#usda 1.0\n")?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
    let a = identifier_by_leaf(&stage, "a.usda");
    let (heard, _sink) = capture_rows(&stage);
    let covered = |rows: Vec<Vec<Row>>| {
        rows.into_iter()
            .flatten()
            .any(|row| row.path == "/P" && row.coverage == Some(usd::ObjectCoverage::SubtreeResync))
    };
    assert!(!stage.prim("/P")?.is_instance()?);
    assert_eq!(child_names(&stage, "/P"), ["D"]);
    stage.edit_layer(&a, |edit| {
        sdf::PrimSpec::over(edit.data_mut(), sdf::path("/A")?)?;
        Ok(())
    })?;
    assert!(covered(heard.take()), "added");
    assert!(stage.prim("/P")?.is_instance()?);
    assert!(child_names(&stage, "/P").is_empty());
    stage.edit_layer(&a, |edit| remove(edit, "/A"))?;
    assert!(covered(heard.take()), "removed");
    assert!(!stage.prim("/P")?.is_instance()?);
    assert_eq!(child_names(&stage, "/P"), ["D"]);
    Ok(())
}

/// An instance that exchanges one node of its key for another in one edit stays
/// an instance, and its row is for itself alone, in whichever order the layers
/// are edited. A relocation in a node local to it does not widen the row.
#[test]
fn instance_exchange_coverage() -> Result<()> {
    for added_first in [false, true] {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            r#"#usda 1.0
def "P" (
    references = @e.usda@</E>
) {
    def "I" (
        instanceable = true
        references = [@a.usda@</A>, @b.usda@</B>]
    ) {
        def "Local" {
        }
    }
}
"#,
        )?;
        fs::write(
            dir.path().join("e.usda"),
            "#usda 1.0\n(\n    relocates = {\n        </E/I/L>: </E/Moved>\n    }\n)\ndef \"E\" {\n}\n",
        )?;
        let (from, to) = if added_first {
            ("b.usda", "a.usda")
        } else {
            ("a.usda", "b.usda")
        };
        let site = |leaf: &str| if leaf == "a.usda" { "/A" } else { "/B" };
        fs::write(dir.path().join(to), "#usda 1.0\n")?;
        fs::write(
            dir.path().join(from),
            format!("#usda 1.0\nover \"{}\" {{\n}}\n", &site(from)[1..]),
        )?;
        let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
        let (heard, _sink) = capture_rows(&stage);
        let (gone, added) = (sdf::path(site(from))?, sdf::path(site(to))?);
        let ids = [identifier_by_leaf(&stage, from), identifier_by_leaf(&stage, to)];
        stage.batch_edit(&[&ids[0], &ids[1]], |edits| {
            edits[0].remove_spec(&gone)?;
            sdf::PrimSpec::over(edits[1].data_mut(), added.clone())?;
            Ok(())
        })?;
        let rows: Vec<_> = heard
            .take()
            .into_iter()
            .flatten()
            .map(|row| (row.path, row.coverage))
            .collect();
        assert_eq!(
            rows,
            [("/P/I".to_owned(), Some(usd::ObjectCoverage::ExactPrimRefresh))],
            "{added_first}"
        );
        assert!(stage.prim("/P/I")?.is_instance()?);
    }
    Ok(())
}

/// Emptying an arc node keeps an instance's notice as C++ 26.08 gives it: an
/// instance whose key holds the node recomposes, even after an edit that
/// left it cached. Where that was its only node, it is no instance after, and
/// its row covers the children it gains. One whose key does not hold the node
/// (the node is ancestral) reports info. A prim spelled like an emptied site in
/// another layer reports info for the arc that reads it.
#[test]
fn emptied_arc_keys() -> Result<()> {
    use usd::ObjectCoverage::{Info, SubtreeResync};
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        r#"#usda 1.0
def "I" (
    instanceable = true
    references = @a.usda@</Src>
) {
    def "Local" {
    }
}
def "R" (
    references = @a.usda@</S>
) {
    def "C" (
        instanceable = true
        references = </Other>
    ) {
    }
}
def "Other" {
    def "K" {
    }
}
def "Q" (
    references = @a.usda@</Src2>
) {}
"#,
    )?;
    fs::write(
        dir.path().join("a.usda"),
        "#usda 1.0\nover \"Src\" {\n}\nover \"S\" {\n    over \"C\" {\n    }\n}\nover \"Src2\" {\n}\nover \"Q\" {\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
    let (heard, _sink) = capture_rows(&stage);
    let root_layer = identifier_by_leaf(&stage, "root.usda");
    let a = identifier_by_leaf(&stage, "a.usda");
    stage.edit_layer(&root_layer, |e| {
        e.data_mut().set_field(
            &sdf::path("/I")?,
            sdf::FieldKey::Documentation.as_str(),
            vt::Value::String("d".into()),
        );
        Ok(())
    })?;
    stage.edit_layer(&a, |e| remove(e, "/Src"))?;
    assert_eq!(
        heard.take(),
        [
            vec![row("/I", Some(Info), &[("root.usda", "/I")], &["documentation"])],
            vec![row("/I", Some(SubtreeResync), &[("a.usda", "/Src")], &[])],
        ]
    );
    assert!(!stage.prim("/I")?.is_instance()?);
    assert_eq!(child_names(&stage, "/I"), ["Local"]);
    stage.edit_layer(&a, |e| remove(e, "/S/C"))?;
    assert_eq!(
        heard.take(),
        [vec![row("/R/C", Some(Info), &[("a.usda", "/S/C")], &[])]]
    );
    stage.edit_layer(&a, |e| {
        remove(e, "/Src2")?;
        remove(e, "/Q")
    })?;
    assert_eq!(heard.take(), [vec![row("/Q", Some(Info), &[("a.usda", "/Src2")], &[])]]);
    Ok(())
}

/// A spec created and removed again in one edit reports its add and its
/// removal (C++ 26.08). A variant that came and went names its owner's
/// `variantChildren`, with the fields the variant authored on the owner a
/// missing selection made it stand for. Under an owner the edit removed, it
/// names it on the owner's resync. A prim or property that came and went is
/// resynced. A reorder of a variant's children before its removal recomposes
/// its owner, so the variant is not named, nor is a variant removed and
/// created again with fields that recompose its owner on both sides. One
/// whose removed or new lifetime holds no such field is named, as is one
/// that went through a lifetime created and removed in between. A lifetime
/// reorders by an order it writes or a children list it permutes, as C++
/// `_IsOrderChangeOnly` judges it, and the new variant's children are its
/// own.
#[test]
fn created_then_removed() -> Result<()> {
    use usd::ObjectCoverage::{ExactPrimRefresh, Info, PropertyResync, SubtreeResync};
    const CONTENT: &str = r#"def "A" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "X" {
            }
        }
        "y" {
            def "Y1" {
            }
            def "Y2" {
            }
        }
    }
}
def "R" (
    references = </Src>
) {}
over "Src" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
        }
    }
}
over "O" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
        }
    }
}
over "S" (
    variants = { string v = "z" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
        }
    }
}
def "N" {}
"#;
    fn kind(e: &mut sdf::LayerEdit<'_>, path: &str) -> Authored {
        let kind = vt::Value::Token("group".into());
        e.data_mut()
            .set_field(&sdf::path(path)?, sdf::FieldKey::Kind.as_str(), kind);
        Ok(())
    }
    /// Writes the order `Y2`, `Y1` of the children of the prim at `path`.
    fn order(e: &mut sdf::LayerEdit<'_>, path: &str) -> Authored {
        let order = vt::Value::TokenVec(vec![tf::Token::from("Y2"), tf::Token::from("Y1")].into());
        e.data_mut()
            .set_field(&sdf::path(path)?, sdf::FieldKey::PrimOrder.as_str(), order);
        Ok(())
    }
    /// Removes the variant `/A{v=y}` and adds it again, empty.
    fn readd(e: &mut sdf::LayerEdit<'_>) -> Authored {
        remove(e, "/A{v=y}")?;
        add(e, "/A", "v", "y")
    }
    let cases: [(&str, Edit, Expected); 31] = [
        (
            "unselected variant",
            |e| {
                add(e, "/A", "v", "z")?;
                remove(e, "/A{v=z}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "unselected variant with a def",
            |e| {
                add(e, "/A", "v", "z")?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=z}C", sdf::Specifier::Def, "")?;
                remove(e, "/A{v=z}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "unselected variant with a kind",
            |e| {
                add(e, "/A", "v", "z")?;
                kind(e, "/A{v=z}")?;
                remove(e, "/A{v=z}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant through a reference",
            |e| {
                add(e, "/Src", "v", "z")?;
                remove(e, "/Src{v=z}")
            },
            &[("/R", Info, None, &[VC]), ("/Src", Info, None, &[VC])],
        ),
        (
            "variant selected while missing",
            |e| {
                add(e, "/S", "v", "z")?;
                remove(e, "/S{v=z}")
            },
            &[("/S", Info, Some("/S{v=z}"), &[VC])],
        ),
        (
            "variant selected while missing, with a kind",
            |e| {
                add(e, "/S", "v", "z")?;
                kind(e, "/S{v=z}")?;
                remove(e, "/S{v=z}")
            },
            &[("/S", SubtreeResync, Some("/S{v=z}"), &["kind", VC])],
        ),
        (
            "variant under a removed def",
            |e| {
                add(e, "/A", "v", "z")?;
                remove(e, "/A")
            },
            &[("/A", SubtreeResync, Some("/A"), &[VC])],
        ),
        (
            "variant under a removed over",
            |e| {
                add(e, "/O", "v", "z")?;
                remove(e, "/O")
            },
            &[("/O", SubtreeResync, Some("/O"), &[VC])],
        ),
        (
            "second variant set",
            |e| {
                add(e, "/A", "w", "a")?;
                remove(e, "/A{w=}")
            },
            &[("/A", SubtreeResync, Some("/A"), &[VC, VSC])],
        ),
        (
            "first variant set",
            |e| {
                add(e, "/N", "w", "a")?;
                remove(e, "/N{w=}")
            },
            &[("/N", SubtreeResync, Some("/N"), &[VC, VSC])],
        ),
        (
            "prim holding a variant set",
            |e| {
                sdf::PrimSpec::new(e.data_mut(), "/F", sdf::Specifier::Over, "")?;
                add(e, "/F", "v", "a")?;
                remove(e, "/F")
            },
            &[("/F", SubtreeResync, Some("/F"), &[VC, VSC])],
        ),
        (
            "children reordered before the removal",
            |e| {
                let reversed = vt::Value::TokenVec(vec![tf::Token::from("Y2"), tf::Token::from("Y1")].into());
                let y = sdf::path("/A{v=y}")?;
                e.data_mut()
                    .set_field(&y, sdf::ChildrenKey::PrimChildren.as_str(), reversed);
                remove(e, "/A{v=y}")
            },
            &[],
        ),
        (
            "over",
            |e| {
                sdf::PrimSpec::new(e.data_mut(), "/P", sdf::Specifier::Over, "")?;
                remove(e, "/P")
            },
            &[("/P", ExactPrimRefresh, Some("/P"), &[])],
        ),
        (
            "over with a kind",
            |e| {
                sdf::PrimSpec::new(e.data_mut(), "/P", sdf::Specifier::Over, "")?;
                kind(e, "/P")?;
                remove(e, "/P")
            },
            &[("/P", SubtreeResync, Some("/P"), &["kind"])],
        ),
        (
            "variant with a kind created again",
            |e| {
                add(e, "/A", "v", "z")?;
                kind(e, "/A{v=z}")?;
                remove(e, "/A{v=z}")?;
                add(e, "/A", "v", "z")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "def under an unselected variant",
            |e| {
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}C", sdf::Specifier::Def, "")?;
                remove(e, "/A{v=y}C")
            },
            &[],
        ),
        (
            "variant replaced, with a kind before and after",
            |e| {
                kind(e, "/A{v=y}")?;
                remove(e, "/A{v=y}")?;
                add(e, "/A", "v", "y")?;
                kind(e, "/A{v=y}")
            },
            &[],
        ),
        (
            "variant replaced, with a kind after alone",
            |e| {
                readd(e)?;
                kind(e, "/A{v=y}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced, with a kind before alone",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced twice, with a kind before and after",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                readd(e)?;
                kind(e, "/A{v=y}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced twice, with a kind on each new one",
            |e| {
                readd(e)?;
                kind(e, "/A{v=y}")?;
                readd(e)?;
                kind(e, "/A{v=y}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced and removed again",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                kind(e, "/A{v=y}")?;
                remove(e, "/A{v=y}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant created twice, with a kind each time",
            |e| {
                add(e, "/A", "v", "z")?;
                kind(e, "/A{v=z}")?;
                remove(e, "/A{v=z}")?;
                add(e, "/A", "v", "z")?;
                kind(e, "/A{v=z}")
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced, with a kind before and an order after",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                order(e, "/A{v=y}")
            },
            &[],
        ),
        (
            "variant replaced, with an order before and a kind after",
            |e| {
                order(e, "/A{v=y}")?;
                readd(e)?;
                kind(e, "/A{v=y}")
            },
            &[],
        ),
        (
            "variant replaced, with an order before alone",
            |e| {
                order(e, "/A{v=y}")?;
                readd(e)
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced, with a kind before and its children in another order",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}Y2", sdf::Specifier::Def, "")?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}Y1", sdf::Specifier::Def, "")?;
                Ok(())
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced, with a kind before and its children again",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}Y1", sdf::Specifier::Def, "")?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}Y2", sdf::Specifier::Def, "")?;
                Ok(())
            },
            &[("/A", Info, None, &[VC])],
        ),
        (
            "variant replaced, with a kind before and its children reordered",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}Y1", sdf::Specifier::Def, "")?;
                sdf::PrimSpec::new(e.data_mut(), "/A{v=y}Y2", sdf::Specifier::Def, "")?;
                let order = vt::Value::TokenVec(vec![tf::Token::from("Y2"), tf::Token::from("Y1")].into());
                e.data_mut()
                    .set_field(&sdf::path("/A{v=y}")?, sdf::ChildrenKey::PrimChildren.as_str(), order);
                Ok(())
            },
            &[],
        ),
        (
            "variant replaced, with a kind before and a def after",
            |e| {
                kind(e, "/A{v=y}")?;
                readd(e)?;
                let def = vt::Value::Specifier(sdf::Specifier::Def);
                e.data_mut()
                    .set_field(&sdf::path("/A{v=y}")?, sdf::FieldKey::Specifier.as_str(), def);
                Ok(())
            },
            &[],
        ),
        (
            "attribute",
            |e| {
                let a = sdf::path("/N.a")?;
                e.data_mut().create_spec(a.clone(), sdf::SpecType::Attribute);
                let int = vt::Value::Token("int".into());
                e.data_mut().set_field(&a, sdf::FieldKey::TypeName.as_str(), int);
                remove(e, "/N.a")
            },
            &[("/N.a", PropertyResync, Some("/N.a"), &["typeName"])],
        ),
    ];
    run_variant_cases(CONTENT, &cases)
}

/// The layer the move tests edit.
const MOVES: &str = r#"#usda 1.0
def Xform "N" (
    kind = "component"
) {
    custom double x = 3
    rel r = </N.r>
    double y.connect = </N.y>
    rel q = </N/C>
    def Scope "C" {
        double k = 2
    }
}
def "X" {
}
def "Y" {
}
def "G" {
    rel out = </N>
}
over "O" (
    kind = "group"
) {
}
over "E" {
}
over "K" (
    kind = "component"
) {
    float d = 1
    def "Child" {
    }
}
over "L" {
    float d = 1
    def "Child" {
    }
}
over "V" {
    variantSet "v" = {
        "a" {
        }
    }
}
def "Z" {
    def "C" {
    }
    def "S" {
    }
}
def "A" (
    variants = {
        string v = "a"
    }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "a" {
            def "B" {
            }
        }
    }
}
"#;

/// A namespace move reports no field it carried, as C++ 26.08 reports a
/// moved spec's entry: both prims of a move resync with no field, a
/// property renamed in place is info at its new name alone, a property
/// reparented resyncs both names, and a target the editor rewrites after the
/// moves reports its field where the batch leaves it. Each row reads as C++
/// prints it, `R` for a resync and `I` for info, with its changed fields.
#[test]
fn move_fields() -> Result<()> {
    let cases: &[(&[(&str, &str)], &str)] = &[
        (&[("/N", "/T")], "R/N[] R/T[] I/G.out[targetPaths]"),
        (&[("/X", "/H")], "R/H[] R/X[]"),
        (&[("/N", "/X/T")], "R/N[] R/X/T[] I/G.out[targetPaths]"),
        (&[("/O", "/P")], "R/O[] R/P[]"),
        (&[("/E", "/X/E")], "R/E[] R/X/E[]"),
        (&[("/A", "/D")], "R/A[] R/D[]"),
        (&[("/N", "/T"), ("/T", "/U")], "R/N[] R/U[] I/G.out[targetPaths]"),
        (
            &[("/N", "/X/T"), ("/X/T", "/Y/U")],
            "R/N[] R/X/T[] R/Y/U[] I/G.out[targetPaths]",
        ),
        (
            &[("/N", "/X/T"), ("/X/T", "/X/U")],
            "R/N[] R/X/U[] I/G.out[targetPaths]",
        ),
        (
            &[("/N", "/T"), ("/T", "/Y/U")],
            "R/N[] R/T[] R/Y/U[] I/G.out[targetPaths]",
        ),
        (&[("/N/C", "/N/D"), ("/N", "/T")], "R/N[] R/T[] I/G.out[targetPaths]"),
        (&[("/K", "/Q")], "R/K[] R/Q[]"),
        (&[("/K", "/X/K")], "R/K[] R/X/K[]"),
        (&[("/L", "/M")], "R/L[] R/M[]"),
        (&[("/V", "/W")], "R/V[] R/W[]"),
        (&[("/V", "/X/V")], "R/V[] R/X/V[]"),
        (&[("/Z/C", "/Z/D"), ("/Z", "/T")], "R/T[] R/Z[]"),
        (
            &[("/Z/C", "/Z/T"), ("/Z/S", "/Z/C"), ("/Z/T", "/Z/S")],
            "R/Z/C[] R/Z/S[]",
        ),
        (&[("/K", "/R"), ("/R", "/K")], "R/K[]"),
        (&[("/K", "/X/K"), ("/X/K", "/K")], "R/K[] R/X/K[]"),
        (&[("/N.x", "/N.z")], "I/N.z[]"),
        (&[("/N.r", "/N.s")], "I/N.s[targetPaths]"),
        (&[("/N.y", "/N.z")], "I/N.z[connectionPaths]"),
        (&[("/N.q", "/N.w")], "I/N.w[]"),
        (&[("/N/C.k", "/N/C.m")], "I/N/C.m[]"),
        (&[("/G.out", "/G.o2")], "I/G.o2[]"),
        (&[("/N.x", "/X.x")], "R/N.x[] R/X.x[]"),
        (&[("/N.x", "/X.q")], "R/N.x[] R/X.q[]"),
        (&[("/N.x", "/N.z"), ("/N.z", "/N.w")], "I/N.w[]"),
        (&[("/N.x", "/N.z"), ("/N.z", "/N.x")], "I/N.x[]"),
        (&[("/N.x", "/X.x"), ("/X.x", "/X.z")], "R/N.x[] R/X.z[] I/X.x[]"),
        // The target fixup writes `/X.s` once, after the moves, as C++
        // writes it after the Sdf moves.
        (
            &[("/N.r", "/N.m"), ("/N.m", "/X.s"), ("/N.x", "/N.m"), ("/N.m", "/N.z")],
            "R/N.m[] R/X.s[targetPaths] I/N.z[]",
        ),
        // The editor rewrites `/N.y`'s connection to itself as it moves
        // it, as C++ `UsdNamespaceEditor` does for one rename.
        (
            &[("/N.x", "/N.t"), ("/N.y", "/N.x"), ("/N.t", "/N.y")],
            "I/N.x[connectionPaths] I/N.y[]",
        ),
    ];
    let mut failed = Vec::new();
    for (moves, expected) in cases {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, MOVES)?;
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
        let (heard, _sink) = capture_rows(&stage);
        let property = sdf::path(moves[0].0)?.is_property();
        let mut editor = usd::NamespaceEditor::new(&stage);
        for (src, dst) in *moves {
            match property {
                true => editor.move_property(*src, *dst)?,
                false => editor.move_prim(*src, *dst)?,
            };
        }
        editor.apply()?;
        let heard = heard.borrow();
        let rows = cpp_rows(&heard);
        if rows != *expected {
            failed.push(format!("{moves:?}\n    heard    {rows}\n    expected {expected}"));
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    Ok(())
}

/// A target spec a moved relationship holds, and a relational attribute
/// beneath it with its connections, move with it as part of the move, which
/// reports the relationship alone, as C++ 26.08 records the moved root's
/// entry alone.
#[test]
fn move_carried_target() -> Result<()> {
    for (dst, expected) in [("/N.s", "I/N.s[targetPaths]"), ("/X.r", "R/N.r[] R/X.r[targetPaths]")] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, MOVES)?;
        let rel = sdf::path("/N.r")?;
        let target = sdf::path("/N/C")?;
        let held = rel.append_target(&target)?;
        stage.root_layer().edit(|e| {
            let data = e.data_mut();
            data.create_spec(held.clone(), sdf::SpecType::RelationshipTarget);
            data.set_field(&held, sdf::FieldKey::Documentation.as_str(), vt::Value::from("kept"));
            let listed = vt::Value::PathVec(vec![target.clone()]);
            data.set_field(&rel, sdf::ChildrenKey::RelationshipTargetChildren.as_str(), listed);
            let weight = held.append_property("weight").expect("relational attribute");
            data.create_spec(weight.clone(), sdf::SpecType::Attribute);
            let connected = sdf::PathListOp::explicit([sdf::path("/N.x").expect("a property path")]);
            data.set_field(
                &weight,
                sdf::FieldKey::ConnectionPaths.as_str(),
                vt::Value::PathListOp(connected),
            );
            let names = vt::Value::TokenVec(vec![tf::Token::from("weight")].into());
            data.set_field(&held, sdf::ChildrenKey::PropertyChildren.as_str(), names);
            Ok(())
        })?;
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
        let (heard, _sink) = capture_rows(&stage);
        let mut editor = usd::NamespaceEditor::new(&stage);
        editor.move_property("/N.r", dst)?;
        editor.apply()?;
        assert_eq!(cpp_rows(&heard.borrow()), expected, "{dst}");
    }
    Ok(())
}

/// The nodes an open stage keeps after an edit of `clips` are those of a stage
/// opened on the edited layer: authored or cleared beside another clip anchor,
/// above a sub-root target, and with a spec added and removed, over a weaker
/// one too.
#[test]
fn clip_edits_keep_nodes() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("weak.usda"),
        "#usda 1.0\nover \"W\" { over \"D\" {} }\n",
    )?;
    let stage = open_text(
        &dir,
        r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)
def "P" (references = [</C>, </E>, </W>]) { def "D" { def "L" {} } }
def "C" (clips = {}) {}
def "E" {}
def "W" {}
def "Outer" { def "In" {} }
def "Q" (references = </Outer/In>) { def "D" { def "L" {} } }
"#,
    )?;
    let prims = ["/P", "/P/D", "/P/D/L", "/Q", "/Q/D", "/Q/D/L"];
    let sites = |stage: &usd::Stage, prim: &str| -> Result<Vec<String>> {
        let index = stage.prim_index(prim)?.graph()?;
        Ok(index.nodes().map(|node| node.path().to_string()).collect())
    };
    let check = |edit: &str, site: &str, kept: bool| -> Result<()> {
        let copy = dir.path().join("copy.usda");
        fs::write(&copy, stage.root_layer().export_to_string()?)?;
        let fresh = usd::Stage::open(copy.to_str().expect("utf-8 temp path"))?;
        let mut held = false;
        for prim in prims {
            let open = sites(&stage, prim)?;
            assert_eq!(open, sites(&fresh, prim)?, "{edit}: {prim}");
            held |= open.iter().any(|path| path == site);
        }
        assert_eq!(held, kept, "{edit}: {site}");
        Ok(())
    };
    check("opened", "/E/D/L", false)?;
    let clips = || vt::Value::from(vt::Dictionary::default());
    for (prim, site) in [("/E", "/E/D/L"), ("/Outer", "/Outer/In/D/L")] {
        stage.prim(prim)?.set_metadata("clips", clips())?;
        check("clips authored", site, true)?;
        stage.prim(prim)?.clear_metadata("clips")?;
        check("clips cleared", site, false)?;
    }
    // The second prim has a weaker spec that stands throughout.
    for (prim, site) in [("/E/D", "/E/D/L"), ("/W/D", "/W/D/L")] {
        stage.root_layer().edit(|edit| {
            let mut spec = sdf::PrimSpec::new(edit.data_mut(), prim, sdf::Specifier::Over, "")?;
            spec.set("clips", clips());
            Ok(())
        })?;
        check("spec added", site, true)?;
        stage.remove_prim(prim)?;
        check("spec removed", site, false)?;
    }
    Ok(())
}

/// The stage over a root layer holding `text`, written into `dir`.
fn open_text(dir: &tempfile::TempDir, text: &str) -> Result<usd::Stage> {
    let root = dir.path().join("root.usda");
    fs::write(&root, text)?;
    usd::Stage::open(root.to_str().expect("utf-8 temp path"))
}

/// The targets and connections a namespace edit leaves authored: each path a
/// moved spec holds follows the batch once, to where the batch leaves what it
/// names, as C++ `UsdNamespaceEditor` fixes targets up after the Sdf moves.
#[test]
fn move_targets() -> Result<()> {
    type Read = fn(&usd::Stage, &str) -> Result<Vec<String>>;
    let targets: Read = |stage, at| {
        let read = stage.relationship(sdf::path(at)?)?.targets()?;
        Ok(read.iter().map(|path| path.as_str().to_owned()).collect())
    };
    let connections: Read = |stage, at| {
        let read = stage.attribute(sdf::path(at)?)?.connections()?;
        Ok(read.iter().map(|path| path.as_str().to_owned()).collect())
    };
    // The moves, the property read after them, how to read it, and what it reads.
    type Case<'a> = (&'a [(&'a str, &'a str)], &'a str, Read, &'a [&'a str]);
    let cases: &[Case<'_>] = &[
        (&[("/N", "/X/T")], "/X/T.q", targets, &["/X/T/C"]),
        (&[("/N", "/X/T")], "/G.out", targets, &["/X/T"]),
        (&[("/N.r", "/N.s")], "/N.s", targets, &["/N.s"]),
        (&[("/N.y", "/N.z")], "/N.z", connections, &["/N.z"]),
        (
            &[("/N.r", "/N.m"), ("/N.m", "/X.s"), ("/N.x", "/N.m"), ("/N.m", "/N.z")],
            "/X.s",
            targets,
            &["/X.s"],
        ),
        (
            &[("/N.x", "/N.t"), ("/N.y", "/N.x"), ("/N.t", "/N.y")],
            "/N.x",
            connections,
            &["/N.x"],
        ),
    ];
    for (moves, at, read, expected) in cases {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, MOVES)?;
        let property = sdf::path(moves[0].0)?.is_property();
        let mut editor = usd::NamespaceEditor::new(&stage);
        for (src, dst) in *moves {
            match property {
                true => editor.move_property(*src, *dst)?,
                false => editor.move_prim(*src, *dst)?,
            };
        }
        editor.apply()?;
        assert_eq!(read(&stage, at)?, *expected, "{moves:?} at {at}");
    }
    Ok(())
}

/// A path a field holds follows the batch, brackets included, when its outer
/// path lies under the edited prim, and drops out when the prim is deleted.
/// One whose brackets alone name the prim stays as authored, as C++
/// `UsdNamespaceEditor` checks the outer path's prefix.
#[test]
fn move_bracket_targets() -> Result<()> {
    const LAYER: &str = r#"#usda 1.0
def "N" {
    rel out = </N>
}
def "G" {
    rel out = </N>
    rel t = [</G.out[/N]>, </N.out[/N]>]
}
"#;
    for (moved, expected) in [
        (Some("/T"), &["/G.out[/N]", "/T.out[/T]"][..]),
        (None, &["/G.out[/N]"][..]),
    ] {
        let dir = tempfile::tempdir()?;
        let stage = open_text(&dir, LAYER)?;
        let mut editor = usd::NamespaceEditor::new(&stage);
        match moved {
            Some(dst) => editor.move_prim("/N", dst)?,
            None => editor.delete_prim("/N")?,
        };
        editor.apply()?;
        let read = stage.relationship(sdf::path("/G.t")?)?.targets()?;
        let read: Vec<&str> = read.iter().map(|path| path.as_str()).collect();
        assert_eq!(read, expected, "{moved:?}");
    }
    Ok(())
}

/// A property renamed in place reads at its new name alone. The notice names
/// the rename as info at the new name, yet the property names, value, timed
/// queries and targets the stage composed before the rename all read anew, a
/// read at the new name that found nothing included.
#[test]
fn property_rename_reads() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    fs::write(&root, MOVES)?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let prim = stage.prim("/N")?;
    let names = |prim: &usd::Prim| -> Result<Vec<String>> {
        let mut names: Vec<_> = prim.property_names()?.iter().map(|name| name.to_string()).collect();
        names.sort();
        Ok(names)
    };
    assert_eq!(names(&prim)?, ["q", "r", "x", "y"]);
    assert_eq!(stage.attribute("/N.x")?.get::<f64>()?, Some(3.0));
    assert_eq!(stage.relationship("/N.q")?.targets()?, [sdf::path("/N/C")?]);
    // The new names read empty first, and a timed query of the old name has
    // its source.
    assert_eq!(stage.attribute("/N.z")?.get::<f64>()?, None);
    assert!(stage.relationship("/N.w")?.targets()?.is_empty());
    let old = stage.attribute("/N.x")?.query();
    let new = stage.attribute("/N.z")?.query();
    let time = usd::TimeCode::new(1.0);
    assert_eq!(old.get_at::<f64>(time)?, Some(3.0));
    assert_eq!(new.get_at::<f64>(time)?, None);
    let mut editor = usd::NamespaceEditor::new(&stage);
    editor.move_property("/N.x", "/N.z")?.move_property("/N.q", "/N.w")?;
    editor.apply()?;
    assert_eq!(names(&prim)?, ["r", "w", "y", "z"]);
    assert_eq!(stage.attribute("/N.z")?.get::<f64>()?, Some(3.0));
    assert_eq!(stage.attribute("/N.x")?.get::<f64>()?, None);
    assert_eq!(old.get_at::<f64>(time)?, None);
    assert_eq!(new.get_at::<f64>(time)?, Some(3.0));
    assert_eq!(stage.relationship("/N.w")?.targets()?, [sdf::path("/N/C")?]);
    assert!(stage.relationship("/N.q")?.targets()?.is_empty());
    Ok(())
}

/// The rows `heard` recorded, as the C++ probes print them: the resynced
/// paths, then the info-only ones, each with its changed fields. A prim C++
/// resyncs is resynced with its subtree, so a prim that only recomposed
/// itself prints `E`, which no C++ row matches.
fn cpp_rows(heard: &[Vec<Row>]) -> String {
    let rows: Vec<&Row> = heard.iter().flatten().collect();
    let print = |resync: bool| {
        rows.iter()
            .filter(move |row| row.coverage.is_some_and(|coverage| coverage.is_resync() == resync))
            .map(move |row| {
                let mark = match row.coverage {
                    Some(usd::ObjectCoverage::ExactPrimRefresh) => "E",
                    _ if resync => "R",
                    _ => "I",
                };
                format!("{mark}{}", print_row(row))
            })
    };
    print(true).chain(print(false)).collect::<Vec<_>>().join(" ")
}

/// `row`'s path with its changed fields, as the C++ probes print them.
fn print_row(row: &Row) -> String {
    format!("{}[{}]", row.path, row.fields.join(","))
}

/// A variant edited under a prim that is itself inside a variant names that
/// prim, at each prim reading it and at its spelling with the selections
/// stripped (C++ 26.08): an option added on the selected `/Src{v=x}X`
/// reaches `/R/X` and `/Src/X`, one on the unselected `/Src{v=y}Y` only the
/// stripped `/Src/Y`. A variant edited in a prototype's source is named once,
/// at the prototype prim the instances share.
#[test]
fn variant_nested_owner() -> Result<()> {
    const ROOT: &str = r#"def "R" (
    references = </Src>
) {}
over "Src" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "X" (
                variants = { string q = "a" }
                prepend variantSets = "q"
            ) {
                variantSet "q" = {
                    "a" {
                    }
                }
            }
        }
        "y" {
            def "Y" (
                variants = { string q = "a" }
                prepend variantSets = "q"
            ) {
                variantSet "q" = {
                    "a" {
                    }
                }
            }
        }
    }
}
def "I1" (
    instanceable = true
    references = @model.usda@</Model>
) {}
def "I2" (
    instanceable = true
    references = @model.usda@</Model>
) {}
"#;
    const MODEL: &str = r#"def "Model" {
    def "C" (
        variants = { string v = "x" }
        prepend variantSets = "v"
    ) {
        variantSet "v" = {
            "x" {
            }
        }
    }
}
"#;
    let dir = tempfile::tempdir()?;
    let open = || -> Result<usd::Stage> {
        let stage = open_layers(&dir, &[("root.usda", ROOT), ("model.usda", MODEL)], &[])?;
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
        Ok(stage)
    };
    for (owner, expected) in [("/Src{v=x}X", vec!["/R/X", "/Src/X"]), ("/Src{v=y}Y", vec!["/Src/Y"])] {
        let stage = open()?;
        let (heard, _sink) = capture_rows(&stage);
        stage.edit_layer(&identifier_by_leaf(&stage, "root.usda"), |e| {
            e.prim_mut(owner)?
                .expect("the prim is authored")
                .add_variant("q", "b")?;
            Ok(())
        })?;
        assert_eq!(
            *heard.borrow(),
            [info_rows(&expected, &[], &["variantChildren"])],
            "{owner}"
        );
    }
    let stage = open()?;
    let prototype = stage.prim("/I1")?.prototype()?.expect("an instance has a prototype");
    assert_eq!(stage.prim("/I2")?.prototype()?, Some(prototype.clone()));
    let (heard, _sink) = capture_rows(&stage);
    stage.edit_layer(&identifier_by_leaf(&stage, "model.usda"), |e| {
        e.prim_mut("/Model/C")?
            .expect("the prim is authored")
            .add_variant("v", "z")?;
        Ok(())
    })?;
    let at = format!("{prototype}/C");
    assert_eq!(*heard.borrow(), [info_rows(&[at.as_str()], &[], &["variantChildren"])]);
    Ok(())
}

/// An edit reaching a prim through an arc inside a relocated variant names the
/// prim that composes it, where C++ 26.08 names the relocation's source. A
/// site a relocation in the referenced layer blocks names nothing, as in C++.
#[test]
fn relocated_variant_rows() -> Result<()> {
    const ROOT: &str = r#"(
    relocates = { </A/Old>: </A/New> }
)
def "A" (
    variants = { string v = "x" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "x" {
            def "Old" {
                def "Mount" (references = @lib.usda@</Lib>) {}
            }
        }
    }
    over "New" {}
}
"#;
    const LIB: &str = r#"(
    relocates = {
        </Lib/Src>: </Else/Dst>,
        </Lib/One/Src>: </Lib/Two/Dst>
    }
)
def "Lib" (references = </Base>) {
    def "One" (references = </Part>) {}
    def "Two" {}
}
def "Part" {
    def "Src" {
        double p = 1
    }
}
def "Base" {
    double q = 1
    def "Src" {
        double p = 1
    }
}
def "Else" {}
"#;
    const VIEW: &str = "def \"View\" (references = @root.usda@</A/New>) {}\n";
    let dir = tempfile::tempdir()?;
    open_layers(
        &dir,
        &[("root.usda", ROOT), ("lib.usda", LIB), ("view.usda", VIEW)],
        &[],
    )?;
    for (file, parent) in [("root.usda", "/A/New"), ("view.usda", "/View")] {
        for (site, expected) in [
            ("/Base/Src.p", None),
            ("/Base.q", Some("Mount.q")),
            ("/Part/Src.p", Some("Mount/Two/Dst.p")),
        ] {
            let stage = usd::Stage::open(dir.path().join(file).to_str().expect("utf-8 temp path"))?;
            stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
            let (heard, _sink) = capture_rows(&stage);
            set_default(&stage, &identifier_by_leaf(&stage, "lib.usda"), site, 5.0)?;
            let expected = expected.map_or(String::new(), |path| format!("I{parent}/{path}[default]"));
            assert_eq!(cpp_rows(&heard.borrow()), expected, "{site} in {file}");
        }
    }
    Ok(())
}

/// An edit to what a second relocation moves out of a relocated prim names it
/// where that relocation puts it, composed or not.
#[test]
fn relocated_twice_rows() -> Result<()> {
    const ROOT: &str = r#"(
    relocates = {
        </A/Old>: </A/New>,
        </A/New/X>: </B/Y>
    }
)
def "A" (references = </Base>) {}
def "B" {}
def "Base" {
    def "Old" {
        def "X" {
            double p = 1
        }
    }
}
"#;
    let dir = tempfile::tempdir()?;
    let stage = open_layers(&dir, &[("root.usda", ROOT)], &["/A/New"])?;
    let (heard, _sink) = capture_rows(&stage);
    set_default(&stage, &identifier_by_leaf(&stage, "root.usda"), "/Base/Old/X.p", 5.0)?;
    assert_eq!(cpp_rows(&heard.borrow()), "I/B/Y.p[default] I/Base/Old/X.p[default]");
    Ok(())
}

/// An edit to what an arc in a variant brings to a relocation's target names
/// the prim there, whether a relocation moves it on its way or not.
#[test]
fn variant_at_target_rows() -> Result<()> {
    let cases = [
        ("", "New", "I/View/New/C.p[default]"),
        (
            "</A/Old>: </A/New>, ",
            "Old",
            "I/View/New/C.p[default] I/View/Old/C.p[default]",
        ),
    ];
    for (pairs, name, rows) in cases {
        let text = format!(
            r#"(
    relocates = {{ {pairs}</View/Spare>: </View/New> }}
)
def "A" (
    prepend variantSets = "v"
    variants = {{ string v = "x" }}
) {{
    variantSet "v" = {{
        "x" {{
            def "{name}" {{
                def "C" {{
                    double p = 1
                }}
            }}
        }}
    }}
}}
def "View" (
    prepend variantSets = "w"
    variants = {{ string w = "y" }}
) {{
    variantSet "w" = {{
        "y" (references = </A>) {{}}
    }}
}}
"#
        );
        let dir = tempfile::tempdir()?;
        let stage = open_layers(&dir, &[("root.usda", &text)], &["/View/New"])?;
        let read = usd::AttributeQuery::new(&stage.attribute("/View/New/C.p")?);
        assert_eq!(read.get::<f64>()?, Some(1.0), "{name}");
        let (heard, _sink) = capture_rows(&stage);
        let site = format!("/A{{v=x}}{name}/C.p");
        set_default(&stage, &identifier_by_leaf(&stage, "root.usda"), &site, 5.0)?;
        assert_eq!(cpp_rows(&heard.borrow()), rows, "{name}");
        assert_eq!(read.get::<f64>()?, Some(5.0), "{name}");
    }
    Ok(())
}

/// The composed report's contract, row by row: each stage path once, with
/// its coverage, the entries that reached it and their fields.
///
/// `t.usda`'s `/S` is mounted twice, by `/M1` and `/M2`, and a stage prim
/// `/S` spelled like it is cached beside them. An info edit, a significant
/// one and an inert spec, each in `t.usda`, reach both mounts with the
/// entry, and never the bystander (C++ `_AddAffectedStagePaths`,
/// stage.cpp:4295-4324). Two local layers authoring one path give one row
/// with both entries (C++ `GetChangedFields` unioning the row's entries,
/// notice.cpp:67-79). A prim that gains its first spec beside a property is
/// refreshed alone, so the property's own resync survives beside it. A
/// change beneath an instance is named in its prototype (stage.cpp:4752).
#[test]
fn object_rows_contract() -> Result<()> {
    use usd::ObjectCoverage::{ExactPrimRefresh, Info, PropertyResync, SubtreeResync};
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"S\" {\n    double x = 0\n}\ndef \"K\" {\n    def \"C\" {\n        double y = 0\n    }\n}\n",
    )?;
    fs::write(dir.path().join("sub.usda"), "#usda 1.0\nover \"L\" {}\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\n\
         def \"M1\" (\n    references = @./t.usda@</S>\n) {}\n\
         def \"M2\" (\n    references = @./t.usda@</S>\n) {}\n\
         def \"S\" {\n    double x = 5\n    def \"N\" {}\n    def \"O\" {}\n}\n\
         def \"L\" {}\n\
         def \"I1\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n\
         def \"I2\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    for path in ["/M1.x", "/M2.x", "/S.x", "/I1/C.y", "/I2/C.y"] {
        stage.attribute(path)?.get::<f64>()?;
    }
    for path in ["/S/N", "/S/O", "/A"] {
        stage.prim(path)?.is_valid()?;
    }
    let prototype = stage.prim("/I1")?.prototype()?.expect("an instance");
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    let sub = identifier_by_leaf(&stage, "sub.usda");
    let root_id = stage.root_layer().identifier().to_owned();

    // An info edit, a significant one and an inert spec in the referenced
    // layer, each at a path the stage's own `/S` spells too.
    stage.edit_layer(&target, |e| {
        if let Some(mut x) = e.attribute_mut("/S.x")? {
            x.set(sdf::FieldKey::Default.as_str(), 1.0);
        }
        Ok(())
    })?;
    stage.edit_layer(&target, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/S/N", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    stage.edit_layer(&target, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/S/O", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    // Two local layers authoring one path.
    stage.batch_edit(&[&root_id, &sub], |edits| {
        for (edit, field) in edits.iter_mut().zip(["comment", "documentation"]) {
            let mut prim = edit.prim_mut("/L")?.expect("a spec of /L in each layer");
            prim.set(field, "note".to_string());
        }
        Ok(())
    })?;
    // A prim's first spec beside a property of it.
    stage.edit_layer(&root_id, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/A", sdf::Specifier::Over, "")?;
        sdf::AttributeSpec::new(e.data_mut(), "/A.z", "double", sdf::Variability::Varying, true)?;
        Ok(())
    })?;
    // A property of a prototype prim.
    stage.edit_layer(&target, |e| {
        if let Some(mut y) = e.attribute_mut("/K/C.y")? {
            y.set(sdf::FieldKey::Default.as_str(), 2.0);
        }
        Ok(())
    })?;

    let notices = heard.borrow();
    let expected = [
        vec![
            row("/M1.x", Some(Info), &[("t.usda", "/S.x")], &["default"]),
            row("/M2.x", Some(Info), &[("t.usda", "/S.x")], &["default"]),
        ],
        vec![
            row("/M1/N", Some(SubtreeResync), &[("t.usda", "/S/N")], &["specifier"]),
            row("/M2/N", Some(SubtreeResync), &[("t.usda", "/S/N")], &["specifier"]),
        ],
        vec![
            row("/M1/O", Some(ExactPrimRefresh), &[("t.usda", "/S/O")], &[]),
            row("/M2/O", Some(ExactPrimRefresh), &[("t.usda", "/S/O")], &[]),
        ],
        vec![row(
            "/L",
            Some(Info),
            &[("root.usda", "/L"), ("sub.usda", "/L")],
            &["comment", "documentation"],
        )],
        // C++ leaves the automatic `propertyChildren` out of a prim's
        // changed fields (sdf/changeManager.cpp:322).
        vec![
            row("/A", Some(ExactPrimRefresh), &[("root.usda", "/A")], &[]),
            row(
                "/A.z",
                Some(PropertyResync),
                &[("root.usda", "/A.z")],
                &["custom", "typeName"],
            ),
        ],
        vec![row(
            &format!("{prototype}/C.y"),
            Some(Info),
            &[("t.usda", "/K/C.y")],
            &["default"],
        )],
    ];
    assert_eq!(notices.len(), expected.len());
    for (notice, expected) in notices.iter().zip(expected) {
        assert_eq!(*notice, expected);
    }
    Ok(())
}

/// An inert spec in a referenced layer at a path a stage prim both spells
/// and reads, through its ancestor's reference, joins that prim's stack.
#[test]
fn spelled_mount_refreshed() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef \"S\" {}\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"S\" (\n    references = @./t.usda@</S>\n) {\n    def \"O\" {}\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let layers = |stage: &usd::Stage| -> Result<Vec<String>> {
        Ok(stage
            .prim("/S/O")?
            .prim_stack()?
            .iter()
            .map(|site| site.layer.identifier().to_owned())
            .collect())
    };
    assert_eq!(layers(&stage)?.len(), 1);
    let target = identifier_by_leaf(&stage, "t.usda");
    stage.edit_layer(&target, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/S/O", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    assert_eq!(layers(&stage)?, [stage.root_layer().identifier().to_owned(), target]);
    Ok(())
}

/// A spec that moves an instance's key retires its prototype: the
/// prototype's whole namespace resyncs, beside the instance.
#[test]
fn rekey_retires_subtree() -> Result<()> {
    use usd::ObjectCoverage::SubtreeResync;
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0
def \"A\" {
    def \"C\" {}
}
",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0
def \"Inst\" (
    instanceable = true
             references = [@./t.usda@</A>, @./t.usda@</B>]
) {}
",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    let prototype = stage.prim("/Inst")?.prototype()?.expect("an instance");
    stage.prim(prototype.append_child("C")?)?.is_valid()?;
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    stage.edit_layer(&target, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/B", sdf::Specifier::Over, "")?;
        Ok(())
    })?;
    stage.flush()?;
    // C++ `PcpChanges::DidChangeSpecs` resyncs the instance significantly
    // (pcp/changes.cpp:2001-2002), and the prototype it composed goes with
    // its namespace.
    //
    // TODO: C++ gives the retired prototype no entry; ours keeps it until a
    // notice can tell a retired root apart (`names_at_instances`).
    let source = [("t.usda", "/B")];
    assert_eq!(
        *heard.borrow(),
        [vec![
            row("/Inst", Some(SubtreeResync), &source, &[]),
            row(&prototype.to_string(), Some(SubtreeResync), &source, &[]),
            row("/__Prototype_2", Some(SubtreeResync), &[], &[]),
        ]]
    );
    Ok(())
}

/// Removing a prim from a referenced layer resyncs the mount that reads a
/// site beneath it, and the mount's row carries the removal. The defining
/// `/A/X` makes the removal significant, so `/A` alone records it (C++
/// `SdfLayer::_DeleteSpec`).
#[test]
fn removal_below_mount_attributed() -> Result<()> {
    use usd::ObjectCoverage::SubtreeResync;
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"A\" {\n    def \"X\" {\n        double x = 0\n    }\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\ndef \"A\" {\n    def \"B\" (\n        references = @./t.usda@</A/X>\n    ) {}\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    stage.attribute("/A/B.x")?.get::<f64>()?;
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    stage.edit_layer(&target, |e| {
        e.remove_spec(&sdf::path("/A")?)?;
        Ok(())
    })?;
    assert_eq!(
        *heard.borrow(),
        [vec![row("/A/B", Some(SubtreeResync), &[("t.usda", "/A")], &[])]]
    );
    Ok(())
}

/// A notice names the fields the edit wrote, as C++ 26.08 reports them: a
/// removed spec's fields only when the edit wrote them first, no
/// `propertyOrder`, and no `variantSetChildren` for a set appended beside
/// another (C++ `Sdf_ChangeManager::DidChangeField`).
#[test]
fn reported_fields() -> Result<()> {
    use usd::ObjectCoverage::{Info, PropertyResync, SubtreeResync};
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root.usda");
    let open = || -> Result<usd::Stage> {
        fs::write(
            &root,
            "#usda 1.0\ndef \"A\" (\n    variants = { string v = \"x\" }\n    prepend variantSets = \"v\"\n) {\n    \
             variantSet \"v\" = {\n        \"x\" {\n        }\n    }\n}\ndef \"B\" (\n    kind = \"component\"\n    \
             documentation = \"b\"\n) {\n    double x = 1\n    double y = 2\n    rel r = </A>\n}\ndef \"S\" {\n    \
             double y = 5\n}\n",
        )?;
        let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {})?;
        Ok(stage)
    };
    let doc = sdf::FieldKey::Documentation.as_str();
    type Edit = fn(&mut sdf::LayerEdit<'_>) -> std::result::Result<(), sdf::AuthoringError>;
    let cases: [(Edit, Row); 5] = [
        (
            |e| e.remove_spec(&sdf::path("/B")?).map(drop),
            row("/B", Some(SubtreeResync), &[("root.usda", "/B")], &[]),
        ),
        (
            |e| {
                let b = sdf::path("/B")?;
                let doc = sdf::FieldKey::Documentation.as_str();
                e.data_mut().set_field(&b, doc, vt::Value::String("new".into()));
                e.remove_spec(&b).map(drop)
            },
            row("/B", Some(SubtreeResync), &[("root.usda", "/B")], &[doc]),
        ),
        (
            |e| e.remove_spec(&sdf::path("/B.r")?).map(drop),
            row("/B.r", Some(PropertyResync), &[("root.usda", "/B.r")], &[]),
        ),
        (
            |e| {
                let order = vt::Value::TokenVec(vec![tf::Token::from("y"), tf::Token::from("x")].into());
                let order_key = sdf::FieldKey::PropertyOrder.as_str();
                e.data_mut().set_field(&sdf::path("/B")?, order_key, order);
                Ok(())
            },
            row("/B", Some(Info), &[("root.usda", "/B")], &[]),
        ),
        // A copy over the middle property rewrites it in place, as C++
        // `SdfCopySpec` does: its owner's properties keep their order.
        (
            |e| sdf::copy_spec_within(e.data_mut(), &sdf::path("/S.y")?, &sdf::path("/B.y")?).map(drop),
            row("/B.y", Some(Info), &[("root.usda", "/B.y")], &["default"]),
        ),
    ];
    for (edit, expected) in cases {
        let stage = open()?;
        let (heard, _sink) = capture_rows(&stage);
        let target = identifier_by_leaf(&stage, "root.usda");
        stage.edit_layer(&target, edit)?;
        assert_eq!(*heard.borrow(), [vec![expected]]);
    }
    // Adding a second set appends to the list the prim holds, and writes
    // the set's name. The set's spec names the prim's variant options
    // changed: C++ `AddVariantSet`, which writes the two in separate change
    // blocks, sends info `/A [variantChildren]` and then this resync.
    let stage = open()?;
    let (heard, _sink) = capture_rows(&stage);
    stage.prim("/A")?.variant_sets().add("w")?;
    assert_eq!(
        *heard.borrow(),
        [vec![row(
            "/A",
            Some(SubtreeResync),
            &[("root.usda", "/A")],
            &["variantChildren", "variantSetNames"]
        )]]
    );
    Ok(())
}

/// Removing a typed `over` that holds a prim's only type opinion is a
/// non-inert removal (C++ `SdfLayer::_IsInert`, layer.cpp:4943-4955), so it
/// resyncs the prim (pcp/changes.cpp:1183-1184) and the prim loses its type.
#[test]
fn typed_over_removal_resyncs() -> Result<()> {
    use usd::ObjectCoverage::SubtreeResync;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("base.usda"), "#usda 1.0\ndef \"mat\" {}\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./base.usda@]\n)\nover Xform \"mat\" {}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert_eq!(stage.prim("/mat")?.type_name()?.unwrap_or_default().as_str(), "Xform");
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "root.usda");
    stage.edit_layer(&target, |e| {
        e.remove_spec(&sdf::path("/mat")?)?;
        Ok(())
    })?;
    assert_eq!(
        *heard.borrow(),
        [vec![row("/mat", Some(SubtreeResync), &[("root.usda", "/mat")], &[])]]
    );
    assert_eq!(stage.prim("/mat")?.type_name()?.unwrap_or_default().as_str(), "");
    Ok(())
}

/// Removing an untyped `over` weighs it with its subtree: the defining child
/// and the valued property make the removal significant, and the prim the
/// weaker layer defines loses both. C++ resyncs `/A` alone
/// (`SdfLayer::_IsInertSubtree`, layer.cpp:4820, 5010-5065).
#[test]
fn over_subtree_removal_covered() -> Result<()> {
    use usd::ObjectCoverage::SubtreeResync;
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("base.usda"), "#usda 1.0\ndef \"A\" {}\n")?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n(\n    subLayers = [@./base.usda@]\n)\nover \"A\" {\n    double x = 1\n    def Xform \"B\" {}\n}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert!(exists(&stage, "/A/B"));
    assert!(stage.attribute("/A.x")?.is_defined()?);
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "root.usda");
    stage.edit_layer(&target, |e| {
        e.remove_spec(&sdf::path("/A")?)?;
        Ok(())
    })?;
    assert!(!exists(&stage, "/A/B"));
    assert!(!stage.attribute("/A.x")?.is_defined()?);
    assert_eq!(
        *heard.borrow(),
        [vec![row("/A", Some(SubtreeResync), &[("root.usda", "/A")], &[])]]
    );
    Ok(())
}

/// A removal weighs the subtree it takes away as one (C++
/// `SdfLayer::_DeleteSpec`), and the notice follows. 26.08, with a weaker
/// sublayer defining `/A`: a defining or custom spec under the root makes
/// the root's removal significant, and an inert subtree reports each spec.
/// Removing the defining child first leaves the root inert.
///
/// C++ names `/A/B` alone for the inert subtree, the property's resync
/// merged into the prim it recomposes. Ours names `/A/B.x` beside it: the
/// prim's [`ExactPrimRefresh`](usd::ObjectCoverage::ExactPrimRefresh) row
/// implies nothing beneath it.
#[test]
fn subtree_removal_weighed() -> Result<()> {
    type Case = (
        &'static str,
        &'static [&'static str],
        &'static [&'static str],
        &'static [&'static str],
    );
    let cases: [Case; 4] = [
        ("over \"A\" {\n    def \"B\" {}\n}\n", &["/A"], &["/A"], &[]),
        (
            "over \"A\" {\n    over \"B\" {\n        int x\n    }\n}\n",
            &["/A"],
            &["/A/B", "/A/B.x"],
            &["/A"],
        ),
        (
            "over \"A\" {\n    over \"B\" {}\n    custom int y\n}\n",
            &["/A"],
            &["/A"],
            &[],
        ),
        (
            "over \"A\" {\n    def \"B\" {}\n}\n",
            &["/A/B", "/A"],
            &["/A/B"],
            &["/A"],
        ),
    ];
    for (body, removed, resynced, info) in cases {
        let dir = tempfile::tempdir()?;
        let stage = open_layers(
            &dir,
            &[
                ("base.usda", "def \"A\" {}\n"),
                ("root.usda", &format!("(\n    subLayers = [@./base.usda@]\n)\n{body}")),
            ],
            &["/A"],
        )?;
        let (notices, _sink) = capture_notices(&stage);
        let target = identifier_by_leaf(&stage, "root.usda");
        stage.edit_layer(&target, |e| {
            for path in removed {
                e.remove_spec(&sdf::path(*path)?)?;
            }
            Ok(())
        })?;
        let notices = notices.borrow();
        assert_eq!(
            (notices.resynced.as_slice(), notices.changed_info_only.as_slice()),
            (paths(resynced).as_slice(), paths(info).as_slice()),
            "{removed:?} from {body}"
        );
        assert!(stage.prim("/A")?.is_valid()?);
        assert!(!stage.prim("/A/B")?.is_valid()?, "{body}");
    }
    Ok(())
}

/// A variant set beneath a removed `over` is not weighed, as C++
/// `SdfLayer::_IsInertSubtree` reaches it as a prim child of its name, so a
/// defining prim in its selected variant leaves the removal inert. The
/// composed child the variant brought in goes with it all the same.
#[test]
fn variant_removal_inert() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "base.usda",
                "def \"A\" (\n    variants = {\n        string v = \"x\"\n    }\n    prepend variantSets = \"v\"\n) {}\n",
            ),
            (
                "root.usda",
                "(\n    subLayers = [@./base.usda@]\n)\n\
                 over \"A\" {\n    variantSet \"v\" = {\n        \"x\" {\n            def \"C\" {}\n        }\n    }\n}\n",
            ),
        ],
        &["/A", "/A/C"],
    )?;
    let target = identifier_by_leaf(&stage, "root.usda");
    stage.edit_layer(&target, |e| {
        e.remove_spec(&sdf::path("/A")?)?;
        Ok(())
    })?;
    assert!(stage.prim("/A")?.is_valid()?);
    assert!(!stage.prim("/A/C")?.is_valid()?);
    assert!(child_names(&stage, "/A").is_empty());
    Ok(())
}

/// A significant edit of a referenced layer retires only the prototypes of
/// the prims it restructures: a stage instance spelled like the edited path,
/// reading another layer, keeps its prototype (C++ `UsdStage` recomposing
/// the prototypes of the composed paths it recomposes,
/// `_ComputeSubtreesToRecompose`, stage.cpp:5146-5160).
#[test]
fn bystander_keeps_prototype() -> Result<()> {
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"S\" {\n    def \"C\" {}\n}\ndef \"K\" {\n    def \"C\" {}\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\
         def \"M\" (\n    references = @./t.usda@</S>\n) {}\n\
         def \"S\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n\
         def \"T\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert!(stage.prim("/S/C")?.is_valid()?);
    assert!(stage.prim("/T/C")?.is_valid()?);
    let prototype = stage.prim("/S")?.prototype()?.expect("an instance");
    let child = format!("{prototype}/C");
    let composed = revision(&stage, &child);
    assert!(composed.is_some(), "the prototype's child is composed");

    let target = identifier_by_leaf(&stage, "t.usda");
    stage.edit_layer(&target, |e| {
        let mut s = e.prim_mut("/S")?.expect("a spec of /S");
        s.set(sdf::FieldKey::Active.as_str(), false);
        Ok(())
    })?;

    assert_eq!(
        revision(&stage, &child),
        composed,
        "the prototype is not composed again"
    );
    assert_eq!(stage.prim("/S")?.prototype()?, Some(prototype.clone()));
    assert_eq!(stage.prim("/T")?.prototype()?, Some(prototype));
    Ok(())
}

/// Removing the last spec of a prim a mount reads below it names the prim
/// it took away as refreshed, though no index of it was composed, as the
/// removal of a stage path's own last spec does.
#[test]
fn uncached_removal_refreshed() -> Result<()> {
    use usd::ObjectCoverage::ExactPrimRefresh;
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"S\" {\n    over \"C\" {}\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(&root, "#usda 1.0\ndef \"M\" (\n    references = @./t.usda@</S>\n) {}\n")?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    stage.prim("/M")?.is_valid()?;
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    stage.edit_layer(&target, |e| {
        e.remove_spec(&sdf::path("/S/C")?)?;
        Ok(())
    })?;
    assert_eq!(
        *heard.borrow(),
        [vec![row("/M/C", Some(ExactPrimRefresh), &[("t.usda", "/S/C")], &[])]]
    );
    assert!(!stage.prim("/M/C")?.is_valid()?);
    Ok(())
}

/// A sink unwinding out of `after_commit` leaves the transaction queued: the
/// next delivery hands its record to the sinks after the failing one, then
/// its composed report to every sink. Every sink hears the record before the
/// report. A sink unwinding out of `objects_changed` leaves the report queued
/// for the sinks after it alike. A read from inside an edit through a layer
/// handle delivers none of it: the edit holds the layers' store. A read after
/// an edit that commits nothing delivers it.
#[test]
fn objects_survive_panic() -> Result<()> {
    struct Failing {
        name: &'static str,
        fail: Cell<bool>,
        fail_objects: Rc<Cell<bool>>,
        heard: Rc<RefCell<Vec<String>>>,
    }
    impl usd::StageSink for Failing {
        fn after_commit(&self, _: &usd::Stage, _: &usd::CommittedChange<'_>) {
            self.heard.borrow_mut().push(format!("{} commit", self.name));
            if self.fail.replace(false) {
                panic!("a failing sink");
            }
        }
        fn objects_changed(&self, _: &usd::Stage, change: &usd::ObjectsChanged<'_>) {
            let resynced: Vec<_> = change.resynced.iter().map(ToString::to_string).collect();
            self.heard
                .borrow_mut()
                .push(format!("{} objects {}", self.name, resynced.join(",")));
            if self.fail_objects.replace(false) {
                panic!("a failing sink");
            }
        }
    }
    let stage = open_in_memory();
    let heard = Rc::new(RefCell::new(Vec::new()));
    let fail_objects = Rc::new(Cell::new(false));
    let sink = |name, fail, fail_objects| Failing {
        name,
        fail: Cell::new(fail),
        fail_objects,
        heard: Rc::clone(&heard),
    };
    let _first = stage.add_sink(sink("first", true, Rc::clone(&fail_objects)))?;
    let _second = stage.add_sink(sink("second", false, Rc::default()))?;

    let unwound = panic::catch_unwind(AssertUnwindSafe(|| stage.define_prim("/A")));
    assert!(unwound.is_err(), "the sink panics in after_commit");
    assert_eq!(*heard.borrow(), ["first commit"]);

    stage.flush()?;
    assert_eq!(
        *heard.borrow(),
        ["first commit", "second commit", "first objects /A", "second objects /A"]
    );

    heard.borrow_mut().clear();
    fail_objects.set(true);
    let unwound = panic::catch_unwind(AssertUnwindSafe(|| stage.define_prim("/B")));
    assert!(unwound.is_err(), "the sink panics in objects_changed");
    assert_eq!(*heard.borrow(), ["first commit", "second commit", "first objects /B"]);

    stage.flush()?;
    assert_eq!(
        *heard.borrow(),
        ["first commit", "second commit", "first objects /B", "second objects /B"]
    );

    // A read inside a later edit through a layer handle finds the store
    // held: the report left queued waits for the edit's end, ahead of the
    // edit's own.
    heard.borrow_mut().clear();
    fail_objects.set(true);
    let unwound = panic::catch_unwind(AssertUnwindSafe(|| stage.define_prim("/C")));
    assert!(unwound.is_err(), "the sink panics in objects_changed");
    assert_eq!(*heard.borrow(), ["first commit", "second commit", "first objects /C"]);

    stage.root_layer().edit(|e| {
        let _read = stage.prim("/C").unwrap().is_valid();
        assert_eq!(*heard.borrow(), ["first commit", "second commit", "first objects /C"]);
        sdf::PrimSpec::new(e.data_mut(), "/D", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    assert_eq!(
        *heard.borrow(),
        [
            "first commit",
            "second commit",
            "first objects /C",
            "second objects /C",
            "first commit",
            "second commit",
            "first objects /D",
            "second objects /D",
        ]
    );

    // An edit through a layer handle that commits nothing leaves the report
    // queued, and the next plain read delivers it.
    heard.borrow_mut().clear();
    fail_objects.set(true);
    let unwound = panic::catch_unwind(AssertUnwindSafe(|| stage.define_prim("/E")));
    assert!(unwound.is_err(), "the sink panics in objects_changed");
    stage.root_layer().edit(|_| {
        let _read = stage.prim("/E").unwrap().is_valid();
        Ok(())
    })?;
    assert_eq!(*heard.borrow(), ["first commit", "second commit", "first objects /E"]);
    assert!(stage.prim("/E")?.is_valid()?);
    assert_eq!(
        *heard.borrow(),
        ["first commit", "second commit", "first objects /E", "second objects /E"]
    );
    Ok(())
}

/// A sink let go as a later one is installed, whose destructor commits
/// through a layer handle, has its edit drained as the handle's commit ends,
/// before the new sink joins: the new sink hears neither half of that
/// transaction.
#[test]
fn reaped_sink_edit_unheard() -> Result<()> {
    struct Committing(sdf::LayerHandle);
    impl usd::StageSink for Committing {}
    impl Drop for Committing {
        fn drop(&mut self) {
            self.0
                .edit(|e| {
                    sdf::PrimSpec::new(e.data_mut(), "/Z", sdf::Specifier::Def, "")?;
                    Ok(())
                })
                .unwrap();
        }
    }
    struct Hearing(Rc<RefCell<Vec<String>>>);
    impl usd::StageSink for Hearing {
        fn before_commit(&self, _: &usd::Stage, change: &usd::PendingChange<'_>) {
            self.0.borrow_mut().push(format!("before {}", change.generation));
        }
        fn after_commit(&self, _: &usd::Stage, change: &usd::CommittedChange<'_>) {
            self.0.borrow_mut().push(format!("after {}", change.generation));
        }
    }
    let stage = open_in_memory();
    let root = stage.root_layer();
    let before = Rc::new(RefCell::new(Vec::new()));
    let _before = stage.add_sink(Hearing(Rc::clone(&before)))?;
    let committing = stage.add_sink(Committing(root.clone()))?;
    // Ended inside an edit of the layers, the sink is let go only at the
    // stage's next boundary: the flush installing the next sink.
    root.edit(|_| {
        drop(committing);
        Ok(())
    })?;
    let heard = Rc::new(RefCell::new(Vec::new()));
    let _hearing = stage.add_sink(Hearing(Rc::clone(&heard)))?;
    assert!(stage.prim("/Z")?.is_valid()?);
    stage.define_prim("/A")?;
    let before = before.borrow();
    let heard = heard.borrow();
    assert_eq!(before.len(), 4, "the sink installed first hears both: {before:?}");
    assert_eq!(*heard, before[2..], "the sink installed next hears the second");
    Ok(())
}

/// Sets `path`'s default in the layer `layer` names to `value`.
fn set_default(stage: &usd::Stage, layer: &str, path: &str, value: f64) -> Result<()> {
    stage.edit_layer(layer, |e| {
        let mut attribute = e.attribute_mut(path)?.expect("an attribute spec");
        attribute.set(sdf::FieldKey::Default.as_str(), value);
        Ok(())
    })?;
    Ok(())
}

/// A change of a top-level instance's own info or property is named at each
/// instance, and not at the prototype root, which C++ names only where it
/// recomposes (stage.cpp:5146-5156): an instance is no descendant of an
/// instance, so C++ keeps the paths its dependencies give
/// (`_IsObjectDescendantOfInstance`, stage.cpp:2873-2885). A descendant is
/// named in the prototype, and an instance-local opinion at its instance.
#[test]
fn instance_rows_named() -> Result<()> {
    use usd::ObjectCoverage::{Info, PropertyResync};
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"K\" {\n    double z = 0\n    def \"C\" {\n        double y = 0\n    }\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\
         def \"I1\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {\n    double w = 1\n}\n\
         def \"I2\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    for path in ["/I1.z", "/I2.z", "/I1/C.y", "/I2/C.y", "/I1.w"] {
        stage.attribute(path)?.get::<f64>()?;
    }
    let prototype = stage.prim("/I1")?.prototype()?.expect("an instance");
    assert_eq!(stage.prim("/I2")?.prototype()?, Some(prototype.clone()));
    // A prototype root holds no property of its own (C++ giving it an empty
    // prim index, primData.cpp:83-87).
    assert!(stage.prim(&prototype)?.property_names()?.is_empty());
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");
    let root_id = stage.root_layer().identifier().to_owned();

    set_default(&stage, &target, "/K.z", 1.0)?;
    stage.edit_layer(&target, |e| {
        sdf::AttributeSpec::new(e.data_mut(), "/K.n", "double", sdf::Variability::Varying, true)?;
        Ok(())
    })?;
    stage.edit_layer(&target, |e| {
        let mut k = e.prim_mut("/K")?.expect("a spec of /K");
        k.set("comment", "note".to_string());
        Ok(())
    })?;
    set_default(&stage, &target, "/K/C.y", 1.0)?;
    set_default(&stage, &root_id, "/I1.w", 2.0)?;

    let z = [("t.usda", "/K.z")];
    let n = [("t.usda", "/K.n")];
    let k = [("t.usda", "/K")];
    let added = ["custom", "typeName"];
    assert_eq!(
        *heard.borrow(),
        [
            vec![
                row("/I1.z", Some(Info), &z, &["default"]),
                row("/I2.z", Some(Info), &z, &["default"]),
            ],
            vec![
                row("/I1.n", Some(PropertyResync), &n, &added),
                row("/I2.n", Some(PropertyResync), &n, &added),
            ],
            vec![
                row("/I1", Some(Info), &k, &["comment"]),
                row("/I2", Some(Info), &k, &["comment"]),
            ],
            vec![row(
                &format!("{prototype}/C.y"),
                Some(Info),
                &[("t.usda", "/K/C.y")],
                &["default"]
            )],
            vec![row("/I1.w", Some(Info), &[("root.usda", "/I1.w")], &["default"])],
        ]
    );
    Ok(())
}

/// A prototype whose canonical instance lies in another prototype is named
/// for its own property, beside that instance's prim in the enclosing
/// prototype, as C++ names both prototypes an index beneath an instance
/// serves (`Usd_InstanceCache::_PrototypeUsesPrimIndexPath`,
/// instanceCache.cpp:559-637). A top-level instance of it is named at
/// itself.
#[test]
fn nested_prototype_named() -> Result<()> {
    use usd::ObjectCoverage::Info;
    let dir = tempfile::tempdir()?;
    fs::write(
        dir.path().join("t.usda"),
        "#usda 1.0\ndef \"K\" {\n    double z = 0\n    def \"C\" {}\n}\n\
         def \"W\" {\n    def \"N\" (\n        instanceable = true\n        references = </K>\n    ) {}\n}\n",
    )?;
    let root = dir.path().join("root.usda");
    fs::write(
        &root,
        "#usda 1.0\n\
         def \"W1\" (\n    instanceable = true\n    references = @./t.usda@</W>\n) {}\n\
         def \"I1\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n",
    )?;
    let stage = usd::Stage::open(root.to_str().expect("utf-8 temp path"))?;
    assert!(stage.prim("/W1/N/C")?.is_valid()?);
    stage.attribute("/W1/N.z")?.get::<f64>()?;
    stage.attribute("/I1.z")?.get::<f64>()?;
    let outer = stage.prim("/W1")?.prototype()?.expect("an instance");
    let nested = outer.append_child("N")?;
    let inner = stage.prim(&nested)?.prototype()?.expect("a nested instance");
    assert_eq!(stage.prim("/I1")?.prototype()?, Some(inner.clone()));
    let (heard, _sink) = capture_rows(&stage);
    let target = identifier_by_leaf(&stage, "t.usda");

    set_default(&stage, &target, "/K.z", 1.0)?;

    let z = [("t.usda", "/K.z")];
    let mut expected = vec![
        row("/I1.z", Some(Info), &z, &["default"]),
        row(&format!("{nested}.z"), Some(Info), &z, &["default"]),
        row(&format!("{inner}.z"), Some(Info), &z, &["default"]),
    ];
    expected.sort_by(|a, b| a.path.cmp(&b.path));
    assert_eq!(*heard.borrow(), [expected]);
    Ok(())
}

/// Sets `documentation` on the spec at `path` in the layer `layer` names,
/// its pseudo-root for `/`.
fn set_doc(stage: &usd::Stage, layer: &str, path: &str) -> Result<()> {
    stage.edit_layer(layer, |e| {
        e.data_mut()
            .set_field(&sdf::path(path)?, "documentation", vt::Value::String("q".into()));
        Ok(())
    })?;
    Ok(())
}

/// Opens `root.usda` among `layers`, each written to a temporary directory
/// as `(file name, body)`, and composes each of `prims`.
fn open_layers(dir: &tempfile::TempDir, layers: &[(&str, &str)], prims: &[&str]) -> Result<usd::Stage> {
    for (name, body) in layers {
        fs::write(dir.path().join(name), format!("#usda 1.0\n{body}"))?;
    }
    let stage = usd::Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 temp path"))?;
    for path in prims {
        assert!(stage.prim(*path)?.is_valid()?, "{path} composes");
    }
    Ok(stage)
}

/// `Info` rows at `paths`, sorted, each reached by `contributors` and naming
/// `fields`.
fn info_rows(paths: &[&str], contributors: &[(&str, &str)], fields: &[&str]) -> Vec<Row> {
    let mut rows: Vec<Row> = paths
        .iter()
        .map(|path| row(path, Some(usd::ObjectCoverage::Info), contributors, fields))
        .collect();
    rows.sort_by(|a, b| a.path.cmp(&b.path));
    rows
}

/// An info edit names the stage paths C++ `_AddAffectedStagePaths` gives
/// (C++ 26.08, `FindSiteDependencies` with `recurseOnSite`): each dependent
/// with a direct arc at or above the edited site, translated through every
/// node of it whose site prefixes the registration, and each one below the
/// site, translated from its own registration. A purely ancestral mount
/// (`/Mount/Sub` for an edit of `/Parent`) is not named, nor is a prim
/// below a property's owner.
#[test]
fn projection_probe_rows() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Parent\" (\n    doc = \"p\"\n) {\n    custom double x = 1\n    def \"Child\" {\n        \
                 def \"Sub\" {}\n    }\n}\n\
                 def \"Mount\" (\n    references = </Parent/Child>\n) {}\n\
                 def \"Src\" {\n    def \"In\" (\n        references = </Parent/Child>\n    ) {}\n}\n\
                 def \"I\" (\n    instanceable = true\n    references = </Src>\n) {}\n\
                 def \"J\" (\n    instanceable = true\n    references = </Src>\n) {}\n\
                 def \"R\" (\n    references = @./ext.usda@</E>\n) {}\n\
                 def \"M1\" (\n    references = @./lib.usda@</L>\n) {}\n\
                 def \"M2\" (\n    references = @./lib.usda@</L>\n) {}\n",
            ),
            (
                "ext.usda",
                "def \"E\" {\n    def \"Kid\" (\n        references = </Lib/X>\n    ) {}\n}\n\
                 def \"Lib\" {\n    def \"X\" {\n        def \"Y\" {}\n    }\n}\n",
            ),
            ("lib.usda", "def \"L\" {\n    def \"Deep\" {}\n}\n"),
        ],
        &[
            "/Parent/Child/Sub",
            "/Mount/Sub",
            "/Src/In/Sub",
            "/I/In/Sub",
            "/J/In/Sub",
            "/R/Kid/Y",
            "/M1/Deep",
            "/M2/Deep",
        ],
    )?;
    let prototype = stage.prim("/I")?.prototype()?.expect("an instance");
    let proto_in = format!("{prototype}/In");
    let proto_sub = format!("{prototype}/In/Sub");
    let (heard, _sink) = capture_rows(&stage);
    let root = stage.root_layer().identifier().to_owned();
    let ext = identifier_by_leaf(&stage, "ext.usda");
    let lib = identifier_by_leaf(&stage, "lib.usda");

    set_doc(&stage, &root, "/Parent")?;
    set_doc(&stage, &root, "/Parent/Child")?;
    set_doc(&stage, &root, "/Parent/Child/Sub")?;
    set_default(&stage, &root, "/Parent.x", 2.0)?;
    set_doc(&stage, &root, "/Src")?;
    set_doc(&stage, &root, "/")?;
    set_doc(&stage, &ext, "/Lib")?;
    set_doc(&stage, &ext, "/E")?;
    set_doc(&stage, &ext, "/")?;
    stage.edit_layer(&lib, |e| {
        let data = vt::Dictionary::from([("k".to_string(), vt::Value::String("v".into()))]);
        e.pseudo_root_mut()?.set("customLayerData", vt::Value::Dictionary(data));
        Ok(())
    })?;
    set_doc(&stage, &lib, "/")?;

    let doc = ["documentation"];
    let expected = [
        info_rows(
            &["/Parent", "/Mount", "/Src/In", &proto_in],
            &[("root.usda", "/Parent")],
            &doc,
        ),
        info_rows(
            &["/Parent/Child", "/Mount", "/Src/In", &proto_in],
            &[("root.usda", "/Parent/Child")],
            &doc,
        ),
        info_rows(
            &["/Parent/Child/Sub", "/Mount/Sub", "/Src/In/Sub", &proto_sub],
            &[("root.usda", "/Parent/Child/Sub")],
            &doc,
        ),
        info_rows(&["/Parent.x"], &[("root.usda", "/Parent.x")], &["default"]),
        info_rows(&["/Src", "/I", "/J"], &[("root.usda", "/Src")], &doc),
        info_rows(
            &["/", "/I", "/J", "/Mount", "/Src/In", &proto_in],
            &[("root.usda", "/")],
            &doc,
        ),
        info_rows(&["/R/Kid"], &[("ext.usda", "/Lib")], &doc),
        info_rows(&["/R"], &[("ext.usda", "/E")], &doc),
        info_rows(&["/R", "/R/Kid"], &[("ext.usda", "/")], &doc),
        info_rows(&["/M1", "/M2"], &[("lib.usda", "/")], &["customLayerData"]),
        info_rows(&["/M1", "/M2"], &[("lib.usda", "/")], &doc),
    ];
    let heard = heard.borrow();
    assert_eq!(heard.len(), expected.len());
    for (notice, expected) in heard.iter().zip(expected) {
        assert_eq!(*notice, expected);
    }
    Ok(())
}

/// An opinion in a variant reaches a dependent through an ancestral node
/// whose site prefixes the dependent's registration: `/M/N` registers
/// `/Lib/N/Sub{v=x}`, and its node `/Lib/N`, from `/M`'s reference, carries
/// the edit to `/M/N/Sub` (C++ 26.08).
#[test]
fn variant_projection_ancestral() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[(
            "root.usda",
            "def \"Lib\" {\n    def \"N\" {\n        def \"Sub\" (\n            variantSets = \"v\"\n            \
             variants = { string v = \"x\" }\n        ) {\n            variantSet \"v\" = {\n                \
             \"x\" {\n                    def \"In\" {}\n                }\n                \
             \"y\" {\n                    def \"In\" {}\n                }\n            }\n        }\n    }\n}\n\
             def \"M\" (\n    references = </Lib>\n) {\n    def \"N\" (\n        references = </Lib/N/Sub>\n    ) {\n        \
             over \"Sub\" (\n            variants = { string v = \"y\" }\n        ) {}\n    }\n}\n",
        )],
        &["/Lib/N/Sub/In", "/M/N/Sub/In", "/M/N/In"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    let root = stage.root_layer().identifier().to_owned();

    set_doc(&stage, &root, "/Lib/N/Sub{v=x}")?;
    set_doc(&stage, &root, "/Lib/N/Sub{v=y}")?;

    let doc = ["documentation"];
    assert_eq!(
        *heard.borrow(),
        [
            info_rows(
                &["/Lib/N/Sub", "/M/N", "/M/N/Sub"],
                &[("root.usda", "/Lib/N/Sub{v=x}")],
                &doc
            ),
            info_rows(&["/M/N/Sub"], &[("root.usda", "/Lib/N/Sub{v=y}")], &doc),
        ]
    );
    Ok(())
}

/// A registration below the edited site translates through every node of
/// its dependent whose site prefixes it: `/M` registers `/Lib/Nested/Leaf`
/// through its second reference, and its first, to `/Lib`, carries that
/// registration to `/M/Nested/Leaf` (C++ 26.08).
#[test]
fn deeper_registration_projected() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[(
            "root.usda",
            "def \"Lib\" {\n    def \"Nested\" {\n        def \"Leaf\" {}\n    }\n}\n\
             def \"M\" (\n    references = [</Lib>, </Lib/Nested/Leaf>]\n) {}\n",
        )],
        &["/M/Nested/Leaf", "/Lib/Nested/Leaf"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    let root = stage.root_layer().identifier().to_owned();

    set_doc(&stage, &root, "/Lib/Nested")?;

    assert_eq!(
        *heard.borrow(),
        [info_rows(
            &["/Lib/Nested", "/M", "/M/Nested", "/M/Nested/Leaf"],
            &[("root.usda", "/Lib/Nested")],
            &["documentation"]
        )]
    );
    Ok(())
}

/// A property edit names only the property under each dependent at or
/// above its prim, never a dependent registered below the prim (C++
/// `FindSiteDependencies`, cache.cpp:719); a prim edit names both. Two
/// entries of one batch reaching one stage path both contribute to its row
/// (C++ 26.08).
#[test]
fn property_projection_rows() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Mount\" (\n    references = @./lib.usda@</L>\n) {}\n\
                 def \"Other\" (\n    references = @./lib.usda@</L/C>\n) {}\n",
            ),
            (
                "lib.usda",
                "def \"L\" {\n    double x = 1\n    def \"C\" {\n        double y = 1\n    }\n}\n",
            ),
        ],
        &["/Mount/C", "/Other"],
    )?;
    stage.attribute("/Mount.x")?.get::<f64>()?;
    let (heard, _sink) = capture_rows(&stage);
    let lib = identifier_by_leaf(&stage, "lib.usda");

    set_doc(&stage, &lib, "/L")?;
    set_default(&stage, &lib, "/L.x", 2.0)?;
    stage.edit_layer(&lib, |e| {
        for (path, text) in [("/L", "a"), ("/L/C", "b")] {
            e.prim_mut(path)?
                .expect("a spec")
                .set("documentation", text.to_string());
        }
        Ok(())
    })?;

    let doc = ["documentation"];
    let l = ("lib.usda", "/L");
    let c = ("lib.usda", "/L/C");
    assert_eq!(
        *heard.borrow(),
        [
            info_rows(&["/Mount", "/Other"], &[l], &doc),
            info_rows(&["/Mount.x"], &[("lib.usda", "/L.x")], &["default"]),
            vec![
                row("/Mount", Some(usd::ObjectCoverage::Info), &[l], &doc),
                row("/Mount/C", Some(usd::ObjectCoverage::Info), &[c], &doc),
                row("/Other", Some(usd::ObjectCoverage::Info), &[c, l], &doc),
            ],
        ]
    );
    Ok(())
}

/// A specializes arc reached through an ancestral reference is direct, at
/// its own node and at the copy propagated to the root (C++ 26.08).
#[test]
fn specializes_projection_rows() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Mount\" (\n    references = @./lib.usda@</L>\n) {}\n",
            ),
            (
                "lib.usda",
                "class \"S\" {\n    def \"K\" {}\n}\n\
                 def \"L\" {\n    def \"C\" (\n        specializes = </S>\n    ) {}\n}\n",
            ),
        ],
        &["/Mount/C/K"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    let lib = identifier_by_leaf(&stage, "lib.usda");

    set_doc(&stage, &lib, "/S")?;
    set_doc(&stage, &lib, "/S/K")?;
    set_doc(&stage, &lib, "/")?;

    let doc = ["documentation"];
    assert_eq!(
        *heard.borrow(),
        [
            info_rows(&["/Mount/C"], &[("lib.usda", "/S")], &doc),
            info_rows(&["/Mount/C/K"], &[("lib.usda", "/S/K")], &doc),
            info_rows(&["/Mount", "/Mount/C"], &[("lib.usda", "/")], &doc),
        ]
    );
    Ok(())
}

/// A reference whose target layer has no `defaultPrim` lands on the layer
/// stack's pseudo-root as a placeholder, which names the referrer for an edit
/// anywhere in the stack, translated through the arc, but not its namespace
/// child. An internal reference with no default would land on an ancestor of
/// its own prim, so it leaves no placeholder (C++ 26.08).
#[test]
fn placeholder_projection_rows() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Empty\" (\n    references = @./t.usda@\n) {\n    def \"Child\" {}\n}\n\
                 def \"Loop\" (\n    references = <>\n) {}\n",
            ),
            ("t.usda", "(\n    subLayers = [@./sub.usda@]\n)\ndef \"X\" {}\n"),
            ("sub.usda", "def \"Y\" {}\n"),
        ],
        &["/Empty/Child", "/Loop"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    let root = identifier_by_leaf(&stage, "root.usda");
    let t = identifier_by_leaf(&stage, "t.usda");
    let sub = identifier_by_leaf(&stage, "sub.usda");

    set_doc(&stage, &t, "/X")?;
    set_doc(&stage, &t, "/")?;
    set_doc(&stage, &sub, "/")?;
    set_doc(&stage, &root, "/")?;

    let doc = ["documentation"];
    assert_eq!(
        *heard.borrow(),
        [
            info_rows(&["/Empty/X"], &[("t.usda", "/X")], &doc),
            info_rows(&["/Empty"], &[("t.usda", "/")], &doc),
            info_rows(&["/Empty"], &[("sub.usda", "/")], &doc),
            info_rows(&["/"], &[("root.usda", "/")], &doc),
        ]
    );
    Ok(())
}

/// The placeholder a reference with no `defaultPrim` lands on composes
/// nothing: the referrer gains no child from the target layer, even where
/// value clips keep its seeded copy, and a batch defining such a child still
/// authors it.
#[test]
fn placeholder_composes_nothing() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Empty\" (\n    references = @./t.usda@\n) {}\n\
                 def \"E\" (\n    clips = {}\n    references = @./t.usda@\n) {}\n",
            ),
            ("t.usda", "def \"X\" {\n    double v = 1\n}\n"),
        ],
        &["/Empty", "/E"],
    )?;
    assert!(stage.prim("/Empty")?.children()?.is_empty());
    assert!(!stage.prim("/Empty/X")?.is_valid()?);

    stage.edit(|edit| {
        edit.define_prim("/Scratch")?;
        edit.define_prim("/E/X")?;
        Ok::<_, openusd::Error>(())
    })?;
    assert!(stage.prim("/E/X")?.is_defined()?, "the batch authors the child");
    assert_eq!(stage.attribute("/E/X.v")?.get::<f64>()?, None);
    Ok(())
}

/// A root-layer `defaultPrim` edit names the prim at the old path before any
/// read composed it, and a first default resyncs `/` alone, dropping an info
/// change batched with it inside a prototype (C++ 26.08).
#[test]
fn root_default_rows() -> Result<()> {
    use usd::ObjectCoverage::{Info, SubtreeResync};
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[(
            "root.usda",
            "(\n    defaultPrim = \"A\"\n)\ndef \"A\" {}\ndef \"B\" {}\n",
        )],
        &[],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    stage.set_default_prim("B")?;
    assert_eq!(
        *heard.borrow(),
        [vec![
            row("/", Some(Info), &[("root.usda", "/")], &["defaultPrim"]),
            row("/A", Some(SubtreeResync), &[], &[]),
        ]]
    );

    // An old default through a variant selection is named in stage
    // namespace, at the prim the selection composes.
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[(
            "root.usda",
            "(\n    defaultPrim = \"A{v=x}Child\"\n)\n\
             def \"A\" (\n    variants = { string v = \"x\" }\n    prepend variantSets = \"v\"\n) {\n    \
             variantSet \"v\" = {\n        \"x\" {\n            def \"Child\" {}\n        }\n    }\n}\n",
        )],
        &["/A/Child"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    stage.set_default_prim("A")?;
    let resynced: Vec<String> = heard.borrow()[0]
        .iter()
        .filter(|row| row.coverage == Some(SubtreeResync))
        .map(|row| row.path.clone())
        .collect();
    assert_eq!(resynced, ["/A/Child"]);

    // An old default naming no prim names nothing at its path.
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[("root.usda", "(\n    defaultPrim = \"Missing\"\n)\ndef \"A\" {}\n")],
        &[],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    stage.set_default_prim("A")?;
    assert_eq!(
        *heard.borrow(),
        [vec![row("/", Some(Info), &[("root.usda", "/")], &["defaultPrim"])]]
    );

    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"I\" (\n    instanceable = true\n    references = @./m.usda@</Model>\n) {}\n",
            ),
            ("m.usda", "def \"Model\" {\n    def \"Kid\" {}\n}\n"),
        ],
        &["/I"],
    )?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let (heard, _sink) = capture_rows(&stage);
    let root = identifier_by_leaf(&stage, "root.usda");
    let model = identifier_by_leaf(&stage, "m.usda");
    stage.batch_edit(&[&root, &model], |edits| {
        edits[0].set_default_prim("I")?;
        edits[1]
            .prim_mut("/Model/Kid")?
            .expect("a spec of /Model/Kid")
            .set("documentation", "q".to_string());
        Ok(())
    })?;
    assert_eq!(*heard.borrow(), [vec![row("/", Some(SubtreeResync), &[], &[])]]);
    Ok(())
}

/// A significant edit anywhere in a target layer with no `defaultPrim`
/// resyncs the referrer's path for it, through the placeholder (C++ 26.08).
#[test]
fn placeholder_significant_notice() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Empty\" (\n    references = @./t.usda@\n) {}\ndef \"Plain\" {}\n",
            ),
            ("t.usda", "def \"X\" {}\n"),
        ],
        &["/Empty", "/Plain"],
    )?;
    let (notices, _sink) = capture_notices(&stage);
    let t = identifier_by_leaf(&stage, "t.usda");

    stage.edit_layer(&t, |e| {
        sdf::PrimSpec::new(e.data_mut(), "/Z", sdf::Specifier::Def, "")?;
        Ok(())
    })?;
    stage.edit_layer(&t, |e| {
        e.data_mut()
            .set_field(&sdf::path("/X")?, "kind", vt::Value::Token("group".into()));
        Ok(())
    })?;

    assert_eq!(notices.borrow().resynced, paths(&["/Empty/Z", "/Empty/X"]));
    Ok(())
}

/// A `defaultPrim` edit names the C++ 26.08 set: a significant change at the
/// prim path the field used to name, or at `/` when it named none, beside
/// the field's own info rows. On the root layer stack that reaches the prim
/// at the old path, through its root dependency, and with no old path the
/// whole stage, which keeps no entry. An instance names the field, and its
/// prototype only that it recomposed.
#[test]
fn default_prim_rows() -> Result<()> {
    use usd::ObjectCoverage::{Info, SubtreeResync};
    let field = [("root.usda", "/")];
    let dp = ["defaultPrim"];

    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[(
            "root.usda",
            "(\n    defaultPrim = \"Source\"\n)\ndef \"Source\" {\n    def \"Kid\" {}\n}\n\
             def \"Empty\" (\n    references = <>\n) {}\n\
             def \"Explicit\" (\n    references = </Source>\n) {}\n\
             def \"Other\" {}\n",
        )],
        &["/Source/Kid", "/Empty/Kid", "/Explicit/Kid", "/Other"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    let root = identifier_by_leaf(&stage, "root.usda");
    stage.set_default_prim("Other")?;
    stage
        .layer(&root)?
        .expect("root layer is live")
        .edit(|e| e.clear_default_prim())?;
    stage.set_default_prim("Source")?;
    assert_eq!(
        *heard.borrow(),
        [
            vec![
                row("/", Some(Info), &field, &dp),
                row("/Empty", Some(SubtreeResync), &field, &dp),
                row("/Explicit", Some(SubtreeResync), &field, &dp),
                row("/Source", Some(SubtreeResync), &[], &[]),
            ],
            vec![
                row("/", Some(Info), &field, &dp),
                row("/Empty", Some(SubtreeResync), &field, &dp),
                row("/Explicit", Some(Info), &field, &dp),
                row("/Other", Some(SubtreeResync), &[], &[]),
            ],
            vec![row("/", Some(SubtreeResync), &[], &[])],
        ]
    );

    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Mount\" (\n    references = @./t.usda@</Asset>\n) {}\n",
            ),
            (
                "t.usda",
                "(\n    defaultPrim = \"Asset/Old\"\n)\ndef \"Asset\" {\n    def \"Old\" {}\n}\n",
            ),
        ],
        &["/Mount/Old"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    set_target_default_prim(&stage, "Asset")?;
    assert_eq!(
        *heard.borrow(),
        [vec![
            row("/Mount", Some(Info), &[("t.usda", "/")], &dp),
            row("/Mount/Old", Some(SubtreeResync), &[], &[]),
        ]]
    );

    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"Explicit\" (\n    instanceable = true\n    references = @./t.usda@</Source>\n) {}\n",
            ),
            (
                "t.usda",
                "(\n    defaultPrim = \"Source\"\n)\ndef \"Source\" {\n    def \"K\" {}\n}\ndef \"Second\" {}\n",
            ),
        ],
        &["/Explicit"],
    )?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let (heard, _sink) = capture_rows(&stage);
    set_target_default_prim(&stage, "Second")?;
    assert_eq!(
        *heard.borrow(),
        [vec![
            row("/Explicit", Some(SubtreeResync), &[("t.usda", "/")], &dp),
            row("/__Prototype_1", Some(SubtreeResync), &[], &[]),
        ]]
    );

    // An instance that reaches the layer through the field retires its
    // prototype for a new one.
    //
    // TODO: C++ gives the retired `/__Prototype_1` no entry either; ours keeps
    // it until a notice can tell a retired root apart (`names_at_instances`).
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "def \"I\" (\n    instanceable = true\n    references = @./t.usda@\n) {}\n",
            ),
            (
                "t.usda",
                "(\n    defaultPrim = \"A\"\n)\ndef \"A\" {\n    def \"K\" {}\n}\ndef \"B\" {\n    def \"L\" {}\n}\n",
            ),
        ],
        &["/I"],
    )?;
    stage.traverse(usd::PrimPredicate::ALL, |_| {})?;
    let (heard, _sink) = capture_rows(&stage);
    set_target_default_prim(&stage, "B")?;
    assert_eq!(
        *heard.borrow(),
        [vec![
            row("/I", Some(SubtreeResync), &[("t.usda", "/")], &dp),
            row("/__Prototype_1", Some(SubtreeResync), &[("t.usda", "/")], &dp),
            row("/__Prototype_2", Some(SubtreeResync), &[], &[]),
        ]]
    );
    Ok(())
}

/// A relocated prim is named at its target for an edit at, above or below
/// the relocation's source, and not for one at the site the target hides
/// (C++ 26.08).
#[test]
fn relocate_projection_rows() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = open_layers(
        &dir,
        &[
            (
                "root.usda",
                "(\n    relocates = {\n        </Mount/C>: </Mount/D>\n    }\n)\n\
                 def \"Mount\" (\n    references = @./lib.usda@</L>\n) {}\n",
            ),
            (
                "lib.usda",
                "def \"L\" {\n    def \"C\" {\n        def \"G\" {}\n    }\n    def \"D\" {}\n}\n",
            ),
        ],
        &["/Mount/D/G"],
    )?;
    let (heard, _sink) = capture_rows(&stage);
    let lib = identifier_by_leaf(&stage, "lib.usda");

    set_doc(&stage, &lib, "/L/C")?;
    set_doc(&stage, &lib, "/L")?;
    set_doc(&stage, &lib, "/")?;
    set_doc(&stage, &lib, "/L/C/G")?;
    set_doc(&stage, &lib, "/L/D")?;

    let doc = ["documentation"];
    assert_eq!(
        *heard.borrow(),
        [
            info_rows(&["/Mount/D"], &[("lib.usda", "/L/C")], &doc),
            info_rows(&["/Mount", "/Mount/D"], &[("lib.usda", "/L")], &doc),
            info_rows(&["/Mount", "/Mount/D"], &[("lib.usda", "/")], &doc),
            info_rows(&["/Mount/D/G"], &[("lib.usda", "/L/C/G")], &doc),
        ]
    );
    Ok(())
}

/// Adds the variant set `s` to the prim spec at `path`.
fn name_set(e: &mut sdf::LayerEdit<'_>, path: &sdf::Path) {
    let sets = sdf::StringListOp::prepended(["s".to_string()]);
    let field = sdf::FieldKey::VariantSetNames.as_str();
    e.data_mut().set_field(path, field, vt::Value::StringListOp(sets));
}
