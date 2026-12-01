#![allow(clippy::unwrap_used)]

mod common;

use common::{Notice, RecordingObserver, TempDir, open, p};
use openusd::vt::Value;
use openusd_imaging::hd::data_source::locate;
use openusd_imaging::hd::locator::Locator;
use openusd_imaging::hd::scene_index::SceneIndex;
use openusd_imaging::usd_imaging::StageSceneIndex;

/// Three prototypes over four instances, `a` used by instance 0 alone and
/// `c` by instance 3 alone. Each layer appends one inactive id.
const WEAK: &str = r#"#usda 1.0
def PointInstancer "pi" (
    append inactiveIds = [0]
)
{
    rel prototypes = [</pi/a>, </pi/b>, </pi/c>]
    int[] protoIndices = [0, 1, 1, 2]
    point3f[] positions = [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)]
    def Xform "a"
    {
    }
    def Xform "b"
    {
    }
    def Xform "c"
    {
    }
}
"#;

const ROOT: &str = r#"#usda 1.0
(
    subLayers = [@weak.usda@]
)
over "pi" (
    append inactiveIds = [3]
)
{
}
"#;

fn read(index: &StageSceneIndex, member: &str) -> Value {
    let data = index.prim(&p("/pi")).data.unwrap();
    let locator = Locator::new(["instancerTopology", member]);
    locate(&data, &locator).unwrap().value().unwrap()
}

fn instance_indices(index: &StageSceneIndex) -> Vec<Value> {
    let data = index.prim(&p("/pi")).data.unwrap();
    let indices = locate(&data, &Locator::parse("instancerTopology/instanceIndices")).unwrap();
    let indices = indices.as_vector().unwrap();
    (0..indices.len())
        .map(|i| indices.get(i).unwrap().value().unwrap())
        .collect()
}

#[test]
fn inactive_prototypes_pruned() {
    let dir = TempDir::new().unwrap();
    dir.write("weak.usda", WEAK);
    let root = dir.write("root.usda", ROOT);
    let index = StageSceneIndex::new();
    index.set_stage(open(&root));

    // Both layers' ids compose: `a` and `c` have every instance inactive.
    assert_eq!(read(&index, "prototypes"), Value::PathVec(vec![p("/pi/b")]));
    assert_eq!(instance_indices(&index), [Value::IntVec(vec![1, 2])]);

    // Instance 3 moves to `b`. `c` has no instance left and only `a` is
    // pruned, with `prototypes` dirtied beside the indices. The indices run
    // to the largest prototype index used, as UsdImaging's do.
    let recorder = RecordingObserver::on(index.as_ref());
    index
        .stage()
        .unwrap()
        .attribute("/pi.protoIndices")
        .unwrap()
        .set(Value::IntVec(vec![0, 1, 1, 1]))
        .unwrap();
    index.apply_pending_updates();
    let notices = recorder.take();
    let topology = Locator::parse("instancerTopology/prototypes");
    assert!(
        notices
            .iter()
            .any(|n| matches!(n, Notice::Dirtied(d) if d.locators.intersects(&topology))),
        "{notices:?}"
    );
    assert_eq!(read(&index, "prototypes"), Value::PathVec(vec![p("/pi/b"), p("/pi/c")]));
    assert_eq!(instance_indices(&index), [Value::IntVec(vec![1, 2, 3])]);
}
