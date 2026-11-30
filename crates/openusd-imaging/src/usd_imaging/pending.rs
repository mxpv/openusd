//! Stage changes recorded between two `apply_pending_updates` calls, as
//! `UsdImagingStageSceneIndex` queues `ObjectsChanged`.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::rc::Weak;

use openusd::{sdf, tf, usd};

/// What changed on the stage since updates were last applied.
#[derive(Default)]
pub struct Pending {
    /// Prims whose subtree must be repopulated.
    pub resynced: BTreeSet<sdf::Path>,
    /// Prims recomposed in place (`usd::Resynced::prims`), none of them at
    /// or under a resynced prim once
    /// [`settle`](Self::settle)d: what is held for each is read again,
    /// without a notice.
    pub recomposed: BTreeSet<sdf::Path>,
    /// Per prim, the properties whose spec appeared or vanished.
    pub resynced_properties: BTreeMap<sdf::Path, BTreeSet<String>>,
    /// Per prim, the properties whose value or metadata changed.
    pub updated_properties: BTreeMap<sdf::Path, BTreeSet<String>>,
    /// Prims whose own fields changed (info-only): nothing is notified for
    /// them, but the children held for each are forgotten, since a field
    /// such as `primOrder` reorders them.
    pub info_changed: BTreeSet<sdf::Path>,
    /// The subtrees where asset paths may resolve elsewhere though no
    /// authored value changed (an `expressionVariables` edit): their
    /// asset-valued attributes' data are dirtied
    /// (`GetResolvedAssetPathsResyncedPaths`).
    pub asset_paths: BTreeSet<sdf::Path>,
    /// The subtrees a `recomposed` notice names: prims a read's loads
    /// dropped, and the prototypes reads composed, the index's own
    /// population among them. Each joins [`resynced`](Self::resynced) once
    /// [`admit_read`](Self::admit_read) has left out what the index holds.
    pub read_subtrees: BTreeSet<sdf::Path>,
}

impl Pending {
    fn property(map: &mut BTreeMap<sdf::Path, BTreeSet<String>>, path: &sdf::Path) {
        if let Some((prim, name)) = path.split_property() {
            map.entry(prim).or_default().insert(name.to_owned());
        }
    }

    fn record_resyncs(&mut self, resynced: &[sdf::Path]) {
        for path in resynced {
            if path.is_property() {
                Self::property(&mut self.resynced_properties, path);
            } else {
                self.resynced.insert(path.prim_path());
            }
        }
    }

    /// A committed change, row by row, as
    /// `UsdImagingStageSceneIndex::_OnUsdObjectsChanged` queues it: a
    /// resynced prim's subtree is repopulated, and a prim refreshed alone is
    /// too, as C++ `UsdStage` names it among its resyncs; a property whose
    /// spec came or went is resynced, and one whose info changed updated; a
    /// prim whose info changed is resynced when one of its changed fields is
    /// a plugin field (`plugin`), and otherwise notifies nothing. A change
    /// to a prim's built-in fields alone notifies nothing: openusd reports
    /// those C++ `UsdStage` resyncs for (`typeName`, `apiSchemas`, `kind`,
    /// ...) as resyncs. An asset subtree is queued for its asset-valued
    /// attributes beside whatever else its row reports.
    fn record(&mut self, change: &usd::CommittedChange<'_>, plugin: impl Fn(&tf::Token) -> bool) {
        for object in change.objects.iter() {
            let path = object.path();
            match object.coverage() {
                Some(usd::ObjectCoverage::SubtreeResync | usd::ObjectCoverage::ExactPrimRefresh) => {
                    self.resynced.insert(path.clone());
                }
                Some(usd::ObjectCoverage::PropertyResync) => Self::property(&mut self.resynced_properties, path),
                Some(usd::ObjectCoverage::Info) if path.is_property() => {
                    Self::property(&mut self.updated_properties, path);
                }
                Some(usd::ObjectCoverage::Info) if object.changed_fields().any(&plugin) => {
                    self.resynced.insert(path.clone());
                }
                Some(usd::ObjectCoverage::Info) => {
                    self.info_changed.insert(path.clone());
                }
                None => {}
            }
            if object.asset_subtree() {
                self.asset_paths.insert(path.clone());
            }
        }
    }

    /// A notice's subtree resyncs and the prims it recomposed in place.
    fn record_resynced(&mut self, resynced: usd::Resynced<'_>) {
        self.record_resyncs(resynced.subtrees);
        self.recomposed.extend(resynced.prims.iter().cloned());
    }

    /// Resyncs each subtree a read reported, but for those `held` answers
    /// for: a prototype the index populated after the read composed it is
    /// already current, and UsdImaging, over a stage that composes its
    /// prototypes up front, is never told of it.
    pub fn admit_read(&mut self, held: impl Fn(&sdf::Path) -> bool) {
        for path in mem::take(&mut self.read_subtrees) {
            if !held(&path) {
                self.resynced.insert(path);
            }
        }
    }

    /// The resynced prims, minimal in ancestors, as
    /// `_ApplyPendingResyncs` coalesces them; the recomposed prims one
    /// covers are dropped, since repopulating it adds them again: notices
    /// from separate commits may overlap.
    pub fn settle(&mut self) -> Vec<sdf::Path> {
        let mut covered = sdf::PathTable::new();
        let mut roots = Vec::new();
        // A prefix sorts before the paths it prefixes, so each root comes
        // before what it covers.
        for path in &self.resynced {
            if !covered.contains_ancestor(path) {
                covered.insert(path.clone(), ());
                roots.push(path.clone());
            }
        }
        self.recomposed.retain(|p| !covered.contains_ancestor(p));
        roots
    }
}

/// The stage sink that records into a [`Pending`]. It holds the queue
/// weakly: a sink a busy stage refused to remove (`usd::Stage::remove_sink`)
/// records nothing once the index has dropped the queue.
pub struct Recorder(pub Weak<RefCell<Pending>>);

impl Recorder {
    fn record(&self, f: impl FnOnce(&mut Pending)) {
        if let Some(pending) = self.0.upgrade() {
            f(&mut pending.borrow_mut());
        }
    }
}

impl usd::StageSink for Recorder {
    /// UsdImaging resyncs every prototype a change creates, which C++
    /// `UsdStage` names in its notice.
    fn interests(&self) -> usd::Interests {
        usd::Interests::all()
    }

    fn after_commit(&self, stage: &usd::Stage, change: &usd::CommittedChange<'_>) {
        let registry = stage.schema_registry();
        self.record(|pending| {
            pending.record(change, |field| registry.metadata_field(field.as_str()).is_some());
        });
    }

    fn load_rules_changed(&self, _stage: &usd::Stage, resynced: usd::Resynced<'_>) {
        self.record(|pending| pending.record_resynced(resynced));
    }

    fn layer_muting_changed(&self, _stage: &usd::Stage, _layer: &str, _muted: bool, resynced: usd::Resynced<'_>) {
        self.record(|pending| pending.record_resynced(resynced));
    }

    fn loads_retried(&self, _stage: &usd::Stage, resynced: usd::Resynced<'_>) {
        self.record(|pending| pending.record_resynced(resynced));
    }

    fn recomposed(&self, _stage: &usd::Stage, resynced: usd::Resynced<'_>) {
        self.record(|pending| {
            pending.read_subtrees.extend(resynced.subtrees.iter().cloned());
            pending.recomposed.extend(resynced.prims.iter().cloned());
        });
    }
}
