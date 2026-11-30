//! Shared helpers for the integration tests.

#![allow(dead_code)]

pub mod control;
pub mod render;

use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::rc::{Rc, Weak};
use std::{fs, io};

use openusd::sdf;
use openusd::usd::{InitialLoadSet, Stage, StageBuilder, StagePopulationMask};
use openusd_imaging::hd::{Added, Dirtied, Observer, Removed, Renamed, SceneIndex};

/// A temporary directory, removed on drop.
pub struct TempDir(tempfile::TempDir);

impl TempDir {
    pub fn new() -> io::Result<Self> {
        tempfile::tempdir().map(Self)
    }

    pub fn path(&self) -> &Path {
        self.0.path()
    }

    /// Writes `text` to `name` in this directory and returns its path.
    pub fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.path().join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, text).unwrap();
        path
    }
}

/// A stage builder with openusd-schemas' registry, which typed schemas and
/// their fallbacks need, and the `.mtlx` format, as a host gives it.
pub fn stage_builder() -> StageBuilder {
    Stage::builder()
        .schema_registry(openusd_schemas::schema_registry())
        .format(&openusd_mtlx::MTLX)
}

/// Opens `root` with the schema registry, all payloads loaded.
pub fn open(root: &Path) -> Stage {
    stage_builder()
        .load(InitialLoadSet::LoadAll)
        .open(root.to_str().unwrap())
        .unwrap()
}

/// Opens `root` with the schema registry, masked to `paths`.
pub fn open_masked(root: &Path, paths: &[&str]) -> Stage {
    let mask = StagePopulationMask::new(paths.iter().map(|p| sdf::path(*p).unwrap())).unwrap();
    stage_builder()
        .load(InitialLoadSet::LoadAll)
        .mask(mask)
        .open(root.to_str().unwrap())
        .unwrap()
}

/// A stage from USDA `text`, written as `root.usda` in a fresh directory.
pub fn stage(text: &str) -> (TempDir, Stage) {
    let dir = TempDir::new().unwrap();
    let root = dir.write("root.usda", text);
    let stage = open(&root);
    (dir, stage)
}

pub fn p(s: &str) -> sdf::Path {
    sdf::path(s).unwrap()
}

/// One notice, as an observer received it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Notice {
    Added(Added),
    Removed(Removed),
    Dirtied(Dirtied),
    Renamed(Renamed),
}

/// An observer recording every notice in order.
#[derive(Default)]
pub struct RecordingObserver(RefCell<Vec<Notice>>);

impl RecordingObserver {
    /// A recording observer registered on `index`; keep it alive for as
    /// long as it should record.
    pub fn on(index: &dyn SceneIndex) -> Rc<Self> {
        let recorder = Rc::new(Self::default());
        let weak: Weak<dyn Observer> = Rc::downgrade(&(recorder.clone() as Rc<dyn Observer>));
        index.add_observer(weak);
        recorder
    }

    /// The notices recorded since the last call, which are cleared.
    pub fn take(&self) -> Vec<Notice> {
        self.0.take()
    }
}

impl Observer for RecordingObserver {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Added));
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Removed));
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Dirtied));
    }

    fn renamed(&self, _: &dyn SceneIndex, entries: &[Renamed]) {
        self.0.borrow_mut().extend(entries.iter().cloned().map(Notice::Renamed));
    }
}
