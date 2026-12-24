use crate::common;

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fs;
use std::rc::{Rc, Weak};

use common::{Notice, RecordingObserver};
use common::{TempDir, open_masked, p, stage};
use openusd::{sdf, tf, usd};
use openusd_imaging::hd::locator::{Locator, LocatorSet};
use openusd_imaging::hd::scene_index::{Added, Dirtied, Removed, SceneIndex};
use openusd_imaging::usd_imaging::StageSceneIndex;
use openusd_imaging::usd_imaging::adapter::{Adapter, AdapterRegistry, PopulationMode};

const SCENE: &str = r#"#usda 1.0
def Xform "world"
{
    def Mesh "geo"
    {
    }
    def Points "pts"
    {
    }
}
"#;

fn added(path: &str, ty: &str) -> Notice {
    Notice::Added(Added {
        path: p(path),
        ty: tf::Token::from(ty),
    })
}

#[test]
fn set_stage_adds() {
    let (_dir, stage) = stage(SCENE);
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(stage);
    assert_eq!(
        recorder.take(),
        [
            added("/", ""),
            added("/world", ""),
            added("/world/geo", "mesh"),
            added("/world/pts", "points")
        ]
    );
    assert_eq!(index.prim(&p("/world/geo")).ty, "mesh");
    assert!(index.prim(&p("/world")).is_defined());
    assert!(!index.prim(&p("/world/nothing")).is_defined());
    assert_eq!(index.children(&p("/world")), [p("/world/geo"), p("/world/pts")]);
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/world")]);
    assert!(index.prim(&sdf::Path::abs_root()).is_defined());
}

#[test]
fn replace_removes_first() {
    let (_a, first) = stage(SCENE);
    let (_b, second) = stage("#usda 1.0\ndef Mesh \"other\"\n{\n}\n");
    let index = StageSceneIndex::new();
    index.set_stage(first);
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(second);
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed {
                path: sdf::Path::abs_root()
            }),
            added("/", ""),
            added("/other", "mesh")
        ]
    );
    assert!(!index.prim(&p("/world/geo")).is_defined());
}

#[test]
fn set_inside_edit() {
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    // Inside an edit of its layers the stage refuses the index's sink, and
    // reads nothing.
    usd.root_layer()
        .edit(|_| {
            index.set_stage(usd.clone());
            Ok(())
        })
        .unwrap();
    assert_eq!(recorder.take(), [added("/", "")]);
    usd.remove_prim("/world/pts").unwrap();
    index.apply_pending_updates();
    // The edits made without the sink are unknown: every prim is added again.
    assert_eq!(
        recorder.take(),
        [added("/", ""), added("/world", ""), added("/world/geo", "mesh")]
    );
    assert_eq!(index.children(&p("/world")), [p("/world/geo")]);
    usd.remove_prim("/world/geo").unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), [Notice::Removed(Removed { path: p("/world/geo") })]);
}

#[test]
fn replaced_inside_edit() {
    let (_a, first) = stage(SCENE);
    let (_b, second) = stage("#usda 1.0\ndef Mesh \"other\"\n{\n}\n");
    let index = StageSceneIndex::new();
    index.set_stage(first.clone());
    // The first stage's sink ends at once, inside an edit of its layers too.
    first
        .root_layer()
        .edit(|_| {
            index.set_stage(second.clone());
            Ok(())
        })
        .unwrap();
    let recorder = RecordingObserver::on(index.as_ref());
    first.remove_prim("/world/pts").unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), []);
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/other")]);
}

/// A stage that refused the index's sink delivers what reads found to its
/// other sinks as the index installs the sink again, and one of them
/// replacing the index's stage leaves the new stage's sink in place, not the
/// old one's.
#[test]
fn replaced_while_installing() {
    /// Replaces the index's stage with `.1` at the first read discovery.
    struct Swap(Weak<StageSceneIndex>, RefCell<Option<usd::Stage>>);
    impl usd::StageSink for Swap {
        fn objects_changed(&self, _: &usd::Stage, _: &usd::ObjectsChanged<'_>) {
            if let Some(index) = self.0.upgrade()
                && let Some(stage) = self.1.take()
            {
                index.set_stage(stage);
            }
        }
    }
    let (_a, first) = stage(
        "#usda 1.0\ndef \"Lib\"\n{\n    def Mesh \"m\"\n    {\n    }\n}\ndef \"I\" (\n    instanceable = true\n    references = </Lib>\n)\n{\n}\n",
    );
    let (_b, second) = stage("#usda 1.0\ndef Mesh \"other\"\n{\n}\n");
    let index = StageSceneIndex::new();
    let _swap = first
        .add_sink(Swap(Rc::downgrade(&index), RefCell::new(Some(second))))
        .unwrap();
    first
        .root_layer()
        .edit(|_| {
            index.set_stage(first.clone());
            Ok(())
        })
        .unwrap();
    // A read registering a prototype: its discovery waits for a flush.
    assert!(first.prim("/I").unwrap().prototype().unwrap().is_some());
    index.apply_pending_updates();
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/other")]);
    let recorder = RecordingObserver::on(index.as_ref());
    index.stage().expect("a stage").define_prim("/fresh").unwrap();
    first.define_prim("/stale").unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), [added("/fresh", "")]);
}

#[test]
fn masked_stage() {
    let dir = TempDir::new().unwrap();
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Mesh \"a\"\n    {\n        def Xform \"inner\"\n        {\n        }\n    }\n    def Mesh \"b\"\n    {\n    }\n}\n",
    );
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(open_masked(&root, &["/world/a"]));
    assert_eq!(
        recorder.take(),
        [
            added("/", ""),
            added("/world", ""),
            added("/world/a", "mesh"),
            added("/world/a/inner", "")
        ]
    );
    assert!(!index.prim(&p("/world/b")).is_defined());
}

#[test]
fn inactive_abstract_hidden() {
    let (_dir, stage) = stage(
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Mesh \"off\" (\n        active = false\n    )\n    {\n    }\n}\nclass Xform \"_class\"\n{\n}\nover \"undefined\"\n{\n    def Mesh \"pebble\"\n    {\n    }\n}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    assert!(!index.prim(&p("/world/off")).is_defined());
    assert!(!index.prim(&p("/_class")).is_defined());
    // Overs are exposed, as UsdImaging's traversal does not require a
    // defining specifier.
    assert!(index.prim(&p("/undefined")).is_defined());
    assert_eq!(index.prim(&p("/undefined/pebble")).ty, "mesh");
    assert_eq!(index.children(&sdf::Path::abs_root()), [p("/world"), p("/undefined")]);
}

#[test]
fn instance_contents_are_hidden() {
    let (_dir, stage) = stage(
        "#usda 1.0\ndef Xform \"asset\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\ndef Xform \"inst\" (\n    instanceable = true\n    references = </asset>\n)\n{\n}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(stage);
    assert!(index.prim(&p("/inst")).is_defined());
    assert!(!index.prim(&p("/inst/geo")).is_defined());
    assert!(index.children(&p("/inst")).is_empty());
}

#[test]
fn same_stage_silent() {
    // `UsdImagingStageSceneIndex::SetStage` returns for the stage it holds.
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(usd);
    assert!(recorder.take().is_empty());
}

#[test]
fn idle_updates_silent() {
    // What population's own reads composed (prototypes, a payload's
    // contents) is held already: applying updates over an unedited stage,
    // once its reads are flushed, notifies nothing.
    let dir = TempDir::new().unwrap();
    dir.write(
        "element.usda",
        "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n",
    );
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"a\" (\n        instanceable = true\n        payload = @./element.usda@\n    )\n    {\n    }\n    def Xform \"b\" (\n        instanceable = true\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let usd = common::open(&root);
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    let recorder = RecordingObserver::on(index.as_ref());
    index.apply_pending_updates();
    index.apply_pending_updates();
    assert!(recorder.take().is_empty());
    assert_eq!(index.children(&p("/")).len(), 2, "/world and one prototype");
    // Reading the prototype again, through the stage and through the index,
    // finds nothing new: updates stay silent.
    let prototype = usd.prim("/world/b").unwrap().prototype().unwrap().expect("an instance");
    assert!(
        usd.prim(prototype.append_child("geo").unwrap())
            .unwrap()
            .is_valid()
            .unwrap()
    );
    let children = index.children(&prototype);
    assert_eq!(children, [prototype.append_child("geo").unwrap()]);
    for child in children {
        assert!(index.prim(&child).is_defined());
    }
    index.apply_pending_updates();
    assert!(recorder.take().is_empty());
}

#[test]
fn read_discovery_applied() {
    // A read finds the value clip that was missing when the stage opened:
    // the stage holds what it found until a drain, which applying updates
    // asks for, so the index hears of `/A` as C++ hears at once.
    let dir = TempDir::new().unwrap();
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef \"A\" (\n    clips = {\n        dictionary default = {\n            asset[] assetPaths = [@./late.usda@]\n            string primPath = \"/M\"\n            double2[] active = [(0, 0)]\n        }\n    }\n)\n{\n    double x\n}\n",
    );
    let clip = dir.write(
        "clip.usda",
        "#usda 1.0\ndef \"M\" {\n    double x.timeSamples = {\n        0: 5,\n    }\n}\n",
    );
    let usd = common::open(&root);
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    let x = || {
        usd.attribute("/A.x")
            .unwrap()
            .get_at::<f64>(usd::TimeCode::new(0.0))
            .unwrap()
    };
    assert_eq!(x(), None);
    fs::copy(&clip, clip.with_file_name("late.usda")).unwrap();
    assert_eq!(x(), Some(5.0));
    let recorder = RecordingObserver::on(index.as_ref());
    index.apply_pending_updates();
    // The recovered clip resyncs `/A` whole, and nothing else is sent; a
    // second application has nothing left.
    assert_eq!(recorder.take(), [added("/A", "")]);
    index.apply_pending_updates();
    assert!(recorder.take().is_empty());
}

#[test]
fn busy_read_uncached() {
    // A read the stage refuses inside an edit of its layers answers nothing
    // and is asked again once the edit is done.
    let (_dir, usd) = stage(SCENE);
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    let mut inside = None;
    usd.root_layer()
        .edit(|_| {
            inside = Some(index.children(&p("/world")));
            Ok(())
        })
        .unwrap();
    assert_eq!(inside, Some(Vec::new()), "the stage was busy");
    assert_eq!(index.children(&p("/world")), [p("/world/geo"), p("/world/pts")]);
}

#[test]
fn unloaded_prims_included() {
    let dir = TempDir::new().unwrap();
    dir.write("element.usda", "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"elem\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let open_unloaded = || {
        common::stage_builder()
            .load(usd::InitialLoadSet::LoadNone)
            .open(root.to_str().unwrap())
            .unwrap()
    };
    let loaded_only = StageSceneIndex::new();
    loaded_only.set_stage(open_unloaded());
    assert!(!loaded_only.prim(&p("/world/elem")).is_defined());

    let with_unloaded = StageSceneIndex::new();
    with_unloaded.set_include_unloaded_prims(true);
    with_unloaded.set_stage(open_unloaded());
    assert!(with_unloaded.prim(&p("/world/elem")).is_defined());
    assert!(!with_unloaded.prim(&p("/world/elem/geo")).is_defined());
    assert!(with_unloaded.children(&p("/world/elem")).is_empty());
}

/// An inert spec that gives a held prim its first opinion through its parent's
/// reference rebuilds its index alone: the prim is repopulated with its
/// descendants, as UsdImaging repopulates every prim the stage resyncs.
#[test]
fn inert_spec_resyncs() {
    let (_dir, usd) = stage(
        "#usda 1.0\ndef \"Lib\"\n{\n}\ndef \"world\" (\n    references = </Lib>\n)\n{\n    def Xform \"holder\"\n    {\n        def Mesh \"child\"\n        {\n        }\n    }\n}\n",
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    let recorder = RecordingObserver::on(index.as_ref());
    usd.root_layer()
        .edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Lib/holder", sdf::Specifier::Over, "")?;
            Ok(())
        })
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            added("/Lib/holder", ""),
            added("/world/holder", ""),
            added("/world/holder/child", "mesh")
        ]
    );
    assert_eq!(index.children(&p("/world/holder")), [p("/world/holder/child")]);
}

/// An adapter that stands for its prim's descendants, as a material's does.
struct Representing;

impl Adapter for Representing {
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentsSelfAndDescendants
    }
}

/// A material that answers for a change to a shader it stands for, as
/// `UsdImagingMaterialAdapter` invalidates from a descendant.
struct Shading;

impl Adapter for Shading {
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentsSelfAndDescendants
    }

    fn invalidate_from_descendant(
        &self,
        _ancestor: &usd::Prim,
        _descendant: &usd::Prim,
        properties: &BTreeSet<String>,
        resync: bool,
    ) -> LocatorSet {
        match resync && properties.contains("") {
            true => LocatorSet::from(Locator::parse("material")),
            false => LocatorSet::new(),
        }
    }
}

/// A shader whose index an inert spec rebuilds alone is resynced as
/// UsdImaging resyncs a prim its ancestor represents: its material is
/// dirtied in its place.
#[test]
fn inert_spec_dirties_material() {
    let (_dir, usd) = stage(
        "#usda 1.0\ndef \"Lib\"\n{\n    over \"mat\"\n    {\n    }\n}\ndef \"world\" (\n    references = </Lib>\n)\n{\n    def Material \"mat\"\n    {\n        def Shader \"sh\"\n        {\n        }\n    }\n}\n",
    );
    let mut registry = AdapterRegistry::standard();
    registry.set_type("Material", Rc::new(Shading));
    let index = StageSceneIndex::with_adapters(registry);
    index.set_stage(usd.clone());
    let recorder = RecordingObserver::on(index.as_ref());
    usd.root_layer()
        .edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Lib/mat/sh", sdf::Specifier::Over, "")?;
            Ok(())
        })
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            added("/Lib/mat/sh", ""),
            Notice::Dirtied(Dirtied {
                path: p("/world/mat"),
                locators: LocatorSet::from(Locator::parse("material")),
            })
        ]
    );
}

/// Removing the typed `over` a held prim's reference reads rebuilds the
/// prim's index alone, and leaves it a material no longer: the descendants
/// the material stood for are added with it.
#[test]
fn mode_change_repopulates() {
    let (_dir, usd) = stage(
        "#usda 1.0\nover Material \"Target\"\n{\n}\ndef \"holder\" (\n    references = </Target>\n)\n{\n    def Mesh \"child\"\n    {\n    }\n}\n",
    );
    let mut registry = AdapterRegistry::standard();
    registry.set_type("Material", Rc::new(Representing));
    let index = StageSceneIndex::with_adapters(registry);
    index.set_stage(usd.clone());
    assert!(index.children(&p("/holder")).is_empty());
    let recorder = RecordingObserver::on(index.as_ref());
    usd.root_layer()
        .edit(|e| {
            e.remove_spec(&p("/Target"))?;
            Ok(())
        })
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed { path: p("/Target") }),
            added("/holder", ""),
            added("/holder/child", "mesh")
        ]
    );
    assert_eq!(index.children(&p("/holder")), [p("/holder/child")]);
}

/// A held prim that becomes a material, its index rebuilt alone, in the
/// same update as a child resynced beneath it is repopulated in the child's
/// place: the child it now stands for is not announced.
#[test]
fn mode_change_covers_resync() {
    let (_dir, usd) = stage(
        "#usda 1.0\nover Xform \"Strong\"\n{\n}\nover Material \"Weak\"\n{\n}\n\
         def \"holder\" (\n    references = [</Strong>, </Weak>]\n)\n{\n    def Mesh \"child\"\n    {\n    }\n}\n",
    );
    let mut registry = AdapterRegistry::standard();
    registry.set_type("Material", Rc::new(Representing));
    let index = StageSceneIndex::with_adapters(registry);
    index.set_stage(usd.clone());
    assert_eq!(index.children(&p("/holder")), [p("/holder/child")]);
    let recorder = RecordingObserver::on(index.as_ref());
    usd.root_layer()
        .edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/holder/added", sdf::Specifier::Def, "Mesh")?;
            Ok(())
        })
        .unwrap();
    usd.root_layer()
        .edit(|e| {
            e.remove_spec(&p("/Strong"))?;
            Ok(())
        })
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed { path: p("/Strong") }),
            Notice::Removed(Removed {
                path: p("/holder/child")
            }),
            added("/holder", "")
        ]
    );
    assert!(index.children(&p("/holder")).is_empty());
}

/// Two nested held prims that both become materials, their indices rebuilt
/// alone, are repopulated once, from the outer one, which removes the inner
/// one it now stands for.
#[test]
fn nested_mode_change() {
    let (_dir, usd) = stage(
        "#usda 1.0
over Xform \"Strong\"
{
}
over Material \"Weak\"
{
}
         def \"holder\" (
    references = [</Strong>, </Weak>]
)
{
         def \"inner\" (
    references = [</Strong>, </Weak>]
)
{
    def Mesh \"child\"
    {
    }
}
}
",
    );
    let mut registry = AdapterRegistry::standard();
    registry.set_type("Material", Rc::new(Representing));
    let index = StageSceneIndex::with_adapters(registry);
    index.set_stage(usd.clone());
    assert_eq!(index.children(&p("/holder/inner")), [p("/holder/inner/child")]);
    let recorder = RecordingObserver::on(index.as_ref());
    usd.root_layer()
        .edit(|e| {
            e.remove_spec(&p("/Strong"))?;
            Ok(())
        })
        .unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed { path: p("/Strong") }),
            Notice::Removed(Removed {
                path: p("/holder/inner")
            }),
            Notice::Removed(Removed {
                path: p("/holder/inner/child")
            }),
            added("/holder", "")
        ]
    );
    assert!(index.children(&p("/holder")).is_empty());
}

/// A held prim that becomes a native instance, its index rebuilt alone, loses
/// the local child the instance does not share, and regains it when it stops
/// being an instance.
#[test]
fn instance_flip_repopulates() {
    let (_dir, usd) = stage(
        "#usda 1.0
def Scope \"Inst\" (
    instanceable = true
    inherits = </Class>
)
{
         def Mesh \"Local\"
    {
    }
}
",
    );
    let index = StageSceneIndex::new();
    index.set_stage(usd.clone());
    assert_eq!(index.children(&p("/Inst")), [p("/Inst/Local")]);
    let recorder = RecordingObserver::on(index.as_ref());
    usd.override_prim("/Class").unwrap();
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed { path: p("/Inst/Local") }),
            added("/Class", ""),
            added("/Inst", ""),
            added("/__Prototype_1", "")
        ]
    );
    assert!(index.children(&p("/Inst")).is_empty());
    assert!(usd.remove_prim("/Class").unwrap());
    index.apply_pending_updates();
    assert_eq!(
        recorder.take(),
        [
            Notice::Removed(Removed { path: p("/Class") }),
            Notice::Removed(Removed {
                path: p("/__Prototype_1")
            }),
            added("/Inst", ""),
            added("/Inst/Local", "mesh")
        ]
    );
    assert_eq!(index.children(&p("/Inst")), [p("/Inst/Local")]);
}

#[test]
fn load_leaves_siblings() {
    let dir = TempDir::new().unwrap();
    dir.write("element.usda", "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"a\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n    def Xform \"b\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let usd = common::stage_builder()
        .load(usd::InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())
        .unwrap();
    let index = StageSceneIndex::new();
    index.set_include_unloaded_prims(true);
    index.set_stage(usd.clone());
    let recorder = RecordingObserver::on(index.as_ref());
    usd.load("/world/a", usd::LoadPolicy::WithDescendants).unwrap();
    index.apply_pending_updates();
    // The loaded prim is resynced with its subtree, as USD names it alone.
    // `/world`, which openusd names by its load rule alone (it has no
    // payload of its own), is not notified, nor is `/world/b`.
    assert_eq!(recorder.take(), [added("/world/a", ""), added("/world/a/geo", "mesh")]);
}

#[test]
fn load_adds_parent_once() {
    let dir = TempDir::new().unwrap();
    dir.write("element.usda", "#usda 1.0\n(\n    defaultPrim = \"element\"\n)\ndef Xform \"element\"\n{\n    def Mesh \"geo\"\n    {\n    }\n}\n");
    let root = dir.write(
        "root.usda",
        "#usda 1.0\ndef Xform \"world\"\n{\n    def Xform \"a\" (\n        payload = @./element.usda@\n    )\n    {\n    }\n}\n",
    );
    let usd = common::stage_builder()
        .load(usd::InitialLoadSet::LoadNone)
        .open(root.to_str().unwrap())
        .unwrap();
    let index = StageSceneIndex::new();
    let recorder = RecordingObserver::on(index.as_ref());
    index.set_stage(usd.clone());
    // Unloaded prims excluded: `/world`, which has no payload, is loaded and
    // added with the stage; its unloaded child is not.
    assert_eq!(recorder.take(), [added("/", ""), added("/world", "")]);
    usd.load("/world/a", usd::LoadPolicy::WithDescendants).unwrap();
    index.apply_pending_updates();
    assert_eq!(recorder.take(), [added("/world/a", ""), added("/world/a/geo", "mesh")]);
    assert_eq!(index.children(&p("/world")), [p("/world/a")]);
}
