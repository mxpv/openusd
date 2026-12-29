//! Stage changes recorded between two `apply_pending_updates` calls, as
//! `UsdImagingStageSceneIndex` queues `ObjectsChanged`.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::rc::Weak;

use openusd::{sdf, tf, usd};
use openusd_schemas::hydra;

/// What changed on the stage since updates were last applied.
#[derive(Default)]
pub struct Pending {
    /// Prims whose subtree must be repopulated.
    pub resynced: BTreeSet<sdf::Path>,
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
    /// The prototypes reads composed for the first time
    /// (`usd::ObjectsChanged::discovered`), the index's own population
    /// among them. Each joins [`resynced`](Self::resynced) once
    /// [`admit_read`](Self::admit_read) has left out what the index holds.
    pub read_subtrees: BTreeSet<sdf::Path>,
}

impl Pending {
    fn property(&mut self, path: &sdf::Path, resync: bool) {
        let Some((prim, name)) = path.split_property() else {
            return;
        };
        // Instance expansion changes which descendants the index exposes.
        if name == hydra::tokens::HYDRA_EXPAND_INSTANCES {
            self.resynced.insert(prim);
        } else if resync {
            self.resynced_properties
                .entry(prim)
                .or_default()
                .insert(name.to_owned());
        } else {
            self.updated_properties.entry(prim).or_default().insert(name.to_owned());
        }
    }

    /// A composed change, row by row, as
    /// `UsdImagingStageSceneIndex::_OnUsdObjectsChanged` queues it: a
    /// resynced prim's subtree is repopulated, and so is a prim recomposed
    /// alone, as UsdImaging repopulates the subtree of every prim path C++
    /// `UsdStage` resyncs; a [`LoadRule`](usd::ObjectCoverage::LoadRule)
    /// row is skipped, as C++ names no such prim; a property whose spec
    /// came or went is resynced, and one whose info changed updated; a prim
    /// whose info changed is resynced when one of its changed fields is a
    /// plugin field (`plugin`), and otherwise notifies nothing. A change to
    /// a prim's built-in fields alone notifies nothing: openusd reports
    /// those C++ `UsdStage` resyncs for (`typeName`, `apiSchemas`, `kind`,
    /// ...) as resyncs. An asset subtree is queued for its asset-valued
    /// attributes beside whatever else its row reports. A property renamed in
    /// place is resynced at both of its names (`usd::PathChange::renamed`),
    /// where C++ UsdImaging, told of the new name alone, keeps what it read
    /// at the old one. A prototype a read
    /// discovered waits for [`admit_read`](Self::admit_read).
    fn record(&mut self, change: &usd::ObjectsChanged<'_>, plugin: impl Fn(&tf::Token) -> bool) {
        for object in change.objects.iter() {
            let path = object.path();
            match object.coverage() {
                Some(usd::ObjectCoverage::SubtreeResync | usd::ObjectCoverage::ExactPrimRefresh) => {
                    self.resynced.insert(path.clone());
                }
                Some(usd::ObjectCoverage::PropertyResync) => self.property(path, true),
                Some(usd::ObjectCoverage::Info) | None if object.renamed() => {
                    self.property(path, true);
                }
                Some(usd::ObjectCoverage::Info) if path.is_property() => {
                    self.property(path, false);
                }
                Some(usd::ObjectCoverage::Info) if object.changed_fields().any(&plugin) => {
                    self.resynced.insert(path.clone());
                }
                Some(usd::ObjectCoverage::Info) => {
                    self.info_changed.insert(path.clone());
                }
                Some(usd::ObjectCoverage::LoadRule) | None => {}
            }
            if object.asset_subtree() {
                self.asset_paths.insert(path.clone());
            }
        }
        self.read_subtrees.extend(change.discovered.iter().cloned());
    }

    /// Resyncs each prototype a read discovered, but for those `held`
    /// answers for: a prototype the index populated after the read composed
    /// it is already current, and UsdImaging, over a stage that composes its
    /// prototypes up front, is never told of it.
    pub fn admit_read(&mut self, held: impl Fn(&sdf::Path) -> bool) {
        for path in mem::take(&mut self.read_subtrees) {
            if !held(&path) {
                self.resynced.insert(path);
            }
        }
    }

    /// The resynced prims, minimal in ancestors, as
    /// `_ApplyPendingResyncs` coalesces them: notices from separate commits
    /// may overlap.
    pub fn settle(&self) -> Vec<sdf::Path> {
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
        roots
    }
}

/// The stage sink that records into a [`Pending`]. It holds the queue
/// weakly, so the stage, which lets an ended sink go only at its next
/// boundary, never keeps a queue the index dropped.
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

    fn objects_changed(&self, stage: &usd::Stage, change: &usd::ObjectsChanged<'_>) {
        let registry = stage.schema_registry();
        self.record(|pending| {
            pending.record(change, |field| registry.metadata_field(field.as_str()).is_some());
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A prototype a read discovered waits for `admit_read`, which resyncs
    /// it only when the index does not hold it already.
    #[test]
    fn discovery_admits_unheld() {
        let roots = [
            sdf::path("/__Prototype_1").unwrap(),
            sdf::path("/__Prototype_2").unwrap(),
        ];
        let change = usd::ObjectsChanged {
            cause: &usd::Cause::Found,
            objects: usd::ObjectChanges::default(),
            resynced: &[],
            changed_info_only: &[],
            asset_paths_resynced: &[],
            discovered: &roots,
            renamed_properties: &[],
        };
        let mut pending = Pending::default();
        pending.record(&change, |_| false);
        assert!(pending.resynced.is_empty());
        pending.admit_read(|path| *path == roots[0]);
        assert_eq!(pending.resynced.into_iter().collect::<Vec<_>>(), [roots[1].clone()]);
    }
}
