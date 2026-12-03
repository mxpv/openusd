//! `DependencyForwardingSceneIndex`: dirty notices forwarded along the
//! dependencies prims declare in `__dependencies`, as
//! `HdDependencyForwardingSceneIndex`.
//!
//! A prim's dependencies are read when the prim is read through this index
//! (and again when its `__dependencies` is dirtied), never by walking the
//! scene: a dependency counts once its declaring prim has been read. Then:
//!
//! - a prim dirtied at locators intersecting a depended-on locator dirties
//!   its dependents at their affected locators, transitively, each
//!   (prim, locator) once per notice;
//! - a depended-on prim added again (a resync) dirties its other dependents
//!   at every locator they declare on it;
//! - a depended-on prim removed dirties its dependents that are not removed
//!   with it likewise, and a removed or re-added dependent forgets what it
//!   declared.
//!
//! The index answers `__dependencies` as a block on a prim whose
//! dependencies it tracks: it has forwarded them, so observers need not.
//!
//! It is a filter a consumer adds over its terminal scene index (a Hydra
//! renderer adds it as a scene index plugin, arnold-usd at phase 1000), not
//! part of UsdImaging's chain.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, btree_map};
use std::mem;
use std::rc::{Rc, Weak};

use openusd::{sdf, tf};

use crate::hd::data_source::retained::{RetainedContainer, block};
use crate::hd::data_source::{ContainerHandle, Overlay};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
use crate::hd::scene_index_plugin::{InsertionOrder, RendererFilter};
use crate::hd::schema::DependenciesSchema;
use crate::hd::tokens::dependencies as t;

/// A scene index forwarding dirty notices along `__dependencies`.
pub struct DependencyForwardingSceneIndex {
    input: SceneIndexHandle,
    me: Weak<DependencyForwardingSceneIndex>,
    state: RefCell<State>,
    /// `__dependencies` blocked, overlaid on a prim whose dependencies the
    /// index tracks.
    blocked: ContainerHandle,
    observers: Observers,
}

/// One declared dependency's locators (`_LocatorsEntry`).
struct LocatorsEntry {
    depended_on: Locator,
    affected: Locator,
}

/// What one affected prim declares on one depended-on prim
/// (`_AffectedPrimDependencyEntry`).
#[derive(Default)]
struct AffectedPrimDependency {
    entries: BTreeMap<tf::Token, LocatorsEntry>,
    flagged_for_deletion: bool,
}

/// The prims one affected prim depends on
/// (`_AffectedPrimToDependsOnPathsEntry`).
#[derive(Default)]
struct AffectedPrimEntry {
    depends_on: BTreeSet<sdf::Path>,
    flagged_for_deletion: bool,
}

/// A prim's declared dependencies, as read from its data.
type Declared = Vec<(tf::Token, sdf::Path, Locator, Locator)>;

/// The dependencies the index tracks, both ways.
#[derive(Default)]
struct State {
    /// Depended-on prim to its dependents (`_dependedOnPrimToDependentsMap`).
    dependents: BTreeMap<sdf::Path, BTreeMap<sdf::Path, AffectedPrimDependency>>,
    /// Affected prim to the prims it depends on
    /// (`_affectedPrimToDependsOnPathsMap`).
    depends_on: BTreeMap<sdf::Path, AffectedPrimEntry>,
    /// Depended-on prims with an entry flagged for deletion
    /// (`_potentiallyDeletedDependedOnPaths`).
    potentially_deleted_depended_on: BTreeSet<sdf::Path>,
    /// Affected prims flagged for deletion
    /// (`_potentiallyDeletedAffectedPaths`).
    potentially_deleted_affected: BTreeSet<sdf::Path>,
}

/// What one notice's forwarding gathers.
struct Walk {
    /// The `__dependencies` locator.
    deps: Locator,
    /// `(prim, locator)` pairs already dirtied (`_VisitedNodeSet`).
    visited: BTreeSet<(sdf::Path, Locator)>,
    /// The dirty notices forwarded.
    more: Vec<Dirtied>,
    /// The prims whose dependencies are read again after the notice.
    rebuild: BTreeSet<sdf::Path>,
}

impl DependencyForwardingSceneIndex {
    /// A dependency forwarding index over `input`.
    pub fn new(input: SceneIndexHandle) -> Rc<Self> {
        let index = Rc::new_cyclic(|me| Self {
            input: input.clone(),
            me: me.clone(),
            state: RefCell::new(State::default()),
            blocked: RetainedContainer::new([(t::DEPENDENCIES, block())]).into_handle(),
            observers: Observers::default(),
        });
        let observer: Weak<dyn Observer> = index.me.clone();
        input.add_observer(observer);
        index
    }

    /// Clears and re-reads the dependencies of each of `paths`, then drops
    /// what was flagged for deletion.
    fn rebuild_and_collect(&self, rebuild: BTreeSet<sdf::Path>) {
        for path in rebuild {
            let declared = declared(&path, &self.input.prim(&path));
            let mut state = self.state.borrow_mut();
            state.clear(&path);
            state.update(&path, declared);
        }
        self.state.borrow_mut().remove_deleted_entries();
    }
}

impl SceneIndex for DependencyForwardingSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        let mut prim = self.input.prim(path);
        let mut tracked = self.state.borrow().depends_on.contains_key(path);
        if !tracked {
            let declared = declared(path, &prim);
            tracked = declared.is_some();
            self.state.borrow_mut().update(path, declared);
        }
        if tracked && let Some(data) = prim.data.take() {
            prim.data = Some(Overlay::handle([self.blocked.clone(), data]));
        }
        prim
    }

    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        self.input.children(path)
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.observers.remove(observer);
    }
}

impl Observer for DependencyForwardingSceneIndex {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        // TODO(rayon): C++ handles the entries, and then the rebuilds, in
        // parallel (`WorkParallelForN`); each entry reads only its own
        // dependents, with the walk shared.
        let mut walk = Walk::new();
        for entry in entries {
            self.state.borrow_mut().clear(&entry.path);
            let state = self.state.borrow();
            let Some(dependents) = state.dependents.get(&entry.path) else {
                continue;
            };
            for (affected_path, dependency) in dependents {
                if *affected_path != entry.path {
                    state.forward(affected_path, dependency.all_affected(), &mut walk);
                }
            }
        }
        self.rebuild_and_collect(walk.rebuild);
        self.observers.send_added(self, entries);
        self.observers.send_dirtied(self, &walk.more);
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        if entries.first().is_some_and(|e| e.path.is_abs_root()) {
            self.state.borrow_mut().reset();
            self.observers.send_removed(self, entries);
            return;
        }
        let under_removed = |path: &sdf::Path| entries.iter().any(|e| path.has_prefix(&e.path));
        // TODO(rayon): C++ walks both dependency maps in parallel
        // (`WorkParallelForTBBRange`); each entry is flagged or dirtied on
        // its own.
        // TODO(perf): both maps are scanned whole for each notice, as C++
        // scans them; a subtree query over each removed path would visit
        // only what it covers.
        {
            let mut state = self.state.borrow_mut();
            let State {
                depends_on,
                potentially_deleted_affected,
                ..
            } = &mut *state;
            for (path, entry) in depends_on.iter_mut().filter(|(p, _)| under_removed(p)) {
                entry.flagged_for_deletion = true;
                potentially_deleted_affected.insert(path.clone());
            }
            if state.potentially_deleted_affected.len() == state.depends_on.len() {
                state.reset();
                drop(state);
                self.observers.send_removed(self, entries);
                return;
            }
        }
        // Dependents removed with what they depend on are flagged first, and
        // skipped below.
        {
            let mut state = self.state.borrow_mut();
            let State {
                dependents,
                potentially_deleted_depended_on,
                ..
            } = &mut *state;
            for (on, dependents) in dependents.iter_mut() {
                for (affected_path, dependency) in dependents.iter_mut() {
                    if under_removed(affected_path) {
                        dependency.flagged_for_deletion = true;
                        potentially_deleted_depended_on.insert(on.clone());
                    }
                }
            }
        }
        let mut walk = Walk::new();
        {
            let state = self.state.borrow();
            for (on, dependents) in &state.dependents {
                for (affected_path, dependency) in dependents {
                    if dependency.flagged_for_deletion {
                        continue;
                    }
                    for _ in entries.iter().filter(|e| on.has_prefix(&e.path)) {
                        state.forward(affected_path, dependency.all_affected(), &mut walk);
                    }
                }
            }
        }
        self.rebuild_and_collect(walk.rebuild);
        self.observers.send_removed(self, entries);
        self.observers.send_dirtied(self, &walk.more);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        let mut walk = Walk::new();
        // TODO(rayon): C++ handles the entries in parallel, as for additions.
        {
            let state = self.state.borrow();
            for entry in entries {
                if entry.locators.intersects(&walk.deps) && walk.visited.insert((entry.path.clone(), walk.deps.clone()))
                {
                    walk.rebuild.insert(entry.path.clone());
                }
                state.prim_dirtied(&entry.path, &entry.locators, &mut walk);
            }
        }
        self.rebuild_and_collect(walk.rebuild);
        if walk.more.is_empty() {
            self.observers.send_dirtied(self, entries);
        } else {
            let mut all = entries.to_vec();
            all.extend(walk.more);
            self.observers.send_dirtied(self, &all);
        }
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

impl RendererFilter {
    /// Dependency forwarding ([`DependencyForwardingSceneIndex`]) at phase
    /// 1000, `AtEnd`, as hdPrman and arnold-usd register it.
    pub fn dependency_forwarding() -> Self {
        Self::new(1000, InsertionOrder::AtEnd, |input| {
            DependencyForwardingSceneIndex::new(input) as SceneIndexHandle
        })
    }
}

impl Walk {
    /// A walk that has visited nothing.
    fn new() -> Self {
        Self {
            deps: Locator::new([t::DEPENDENCIES]),
            visited: BTreeSet::new(),
            more: Vec::new(),
            rebuild: BTreeSet::new(),
        }
    }

    /// The locators of `affected_path` that `dependency` dirties for a
    /// change at `locators`, each `(prim, locator)` once per walk. A prim
    /// whose `__dependencies` is affected is marked to be read again after
    /// the notice (once per prim).
    fn affected(
        &mut self,
        affected_path: &sdf::Path,
        dependency: &AffectedPrimDependency,
        locators: &LocatorSet,
    ) -> LocatorSet {
        let mut affected = LocatorSet::new();
        for entry in dependency.entries.values() {
            if !locators.intersects(&entry.depended_on)
                || !self.visited.insert((affected_path.clone(), entry.affected.clone()))
            {
                continue;
            }
            affected.insert(entry.affected.clone());
            let rebuilds = entry.affected == self.deps
                || (entry.affected.intersects(&self.deps)
                    && self.visited.insert((affected_path.clone(), self.deps.clone())));
            if rebuilds {
                self.rebuild.insert(affected_path.clone());
            }
        }
        affected
    }
}

impl AffectedPrimDependency {
    /// Every locator this dependency affects.
    fn all_affected(&self) -> LocatorSet {
        self.entries.values().map(|e| e.affected.clone()).collect()
    }
}

impl State {
    /// Forgets every dependency (`_ResetDependencies`).
    fn reset(&mut self) {
        *self = State::default();
    }

    /// `_UpdateDependencies`. As in C++, the entries of a re-read prim on a
    /// depended-on prim keep every name read before: a name dropped from
    /// `__dependencies` keeps forwarding while the prim declares another on
    /// the same depended-on prim.
    fn update(&mut self, path: &sdf::Path, declared: Option<Declared>) {
        let Some(declared) = declared else {
            return;
        };
        let entry = self.depends_on.entry(path.clone()).or_default();
        entry.flagged_for_deletion = false;
        for (name, on, depended_on, affected) in declared {
            entry.depends_on.insert(on.clone());
            let reverse = self.dependents.entry(on).or_default().entry(path.clone()).or_default();
            reverse.entries.insert(name, LocatorsEntry { depended_on, affected });
            reverse.flagged_for_deletion = false;
        }
    }

    /// `_ClearDependencies`: flags what `path` declares, for deletion at the
    /// end of the notice.
    fn clear(&mut self, path: &sdf::Path) {
        let Some(entry) = self.depends_on.get_mut(path) else {
            return;
        };
        entry.flagged_for_deletion = true;
        self.potentially_deleted_affected.insert(path.clone());
        for on in &entry.depends_on {
            if let Some(dependency) = self.dependents.get_mut(on).and_then(|m| m.get_mut(path)) {
                dependency.flagged_for_deletion = true;
                self.potentially_deleted_depended_on.insert(on.clone());
            }
        }
    }

    /// `RemoveDeletedEntries`.
    fn remove_deleted_entries(&mut self) {
        for on in mem::take(&mut self.potentially_deleted_depended_on) {
            if let Some(affected) = self.dependents.get_mut(&on) {
                affected.retain(|_, d| !d.flagged_for_deletion);
                if affected.is_empty() {
                    self.dependents.remove(&on);
                }
            }
        }
        for path in mem::take(&mut self.potentially_deleted_affected) {
            if self.depends_on.get(&path).is_some_and(|e| e.flagged_for_deletion) {
                self.depends_on.remove(&path);
            }
        }
    }

    /// `_PrimDirtied`: the dependents of `path` dirtied by `locators`,
    /// transitively, depth-first in the order C++ recurses. The walk keeps
    /// its own stack, which a long dependency chain cannot overflow.
    fn prim_dirtied(&self, path: &sdf::Path, locators: &LocatorSet, walk: &mut Walk) {
        // Each frame holds the dependents of one prim still to visit, with
        // the locators that prim was dirtied at.
        let mut stack: Vec<(btree_map::Iter<'_, sdf::Path, AffectedPrimDependency>, LocatorSet)> = Vec::new();
        if let Some(dependents) = self.dependents.get(path) {
            stack.push((dependents.iter(), locators.clone()));
        }
        while let Some((dependents, locators)) = stack.last_mut() {
            let Some((affected_path, dependency)) = dependents.next() else {
                stack.pop();
                continue;
            };
            let affected = walk.affected(affected_path, dependency, locators);
            if affected.is_empty() {
                continue;
            }
            walk.more.push(Dirtied {
                path: affected_path.clone(),
                locators: affected.clone(),
            });
            if let Some(next) = self.dependents.get(affected_path) {
                stack.push((next.iter(), affected));
            }
        }
    }

    /// Dirties `affected_path` at `affected`, unless empty, and its
    /// dependents transitively.
    fn forward(&self, affected_path: &sdf::Path, affected: LocatorSet, walk: &mut Walk) {
        if affected.is_empty() {
            return;
        }
        walk.more.push(Dirtied {
            path: affected_path.clone(),
            locators: affected.clone(),
        });
        self.prim_dirtied(affected_path, &affected, walk);
    }
}

/// The dependencies `prim` at `path` declares, `None` when it has no
/// `__dependencies`. A dependency without a depended-on prim, or with the
/// empty path, is on `path` itself.
fn declared(path: &sdf::Path, prim: &Prim) -> Option<Declared> {
    let schema = DependenciesSchema::get(prim.data.as_ref()?)?;
    Some(
        schema
            .entries()
            .into_iter()
            .map(|(name, dependency)| {
                let on = dependency
                    .depended_on_prim_path()
                    .filter(|on| !on.is_empty())
                    .unwrap_or_else(|| path.clone());
                let depended_on = dependency.depended_on_data_source_locator().unwrap_or_default();
                let affected = dependency.affected_data_source_locator().unwrap_or_default();
                (name, on, depended_on, affected)
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use openusd::sdf;

    use super::DependencyForwardingSceneIndex;
    use crate::hd::data_source::retained::{RetainedContainer, container};
    use crate::hd::locator::{Locator, LocatorSet};
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};
    use crate::hd::scene_index::{Dirtied, Prim, Removed, RetainedSceneIndex, SceneIndex};
    use crate::hd::schema::DependencySchema;

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    /// A prim declaring `affected` depends on `on`'s `depended_on`.
    fn declaring(on: &str, depended_on: &str, affected: &str) -> Prim {
        Prim::new(
            "thing",
            RetainedContainer::new([(
                "__dependencies",
                container([(
                    "dep",
                    DependencySchema::build(Some(&p(on)), &Locator::parse(depended_on), &Locator::parse(affected)),
                )]),
            )])
            .into_handle(),
        )
    }

    fn plain() -> Prim {
        Prim::new("thing", RetainedContainer::default().into_handle())
    }

    fn dirtied(path: &str, locator: &str) -> Notice {
        Notice::Dirtied(Dirtied {
            path: p(path),
            locators: LocatorSet::from(Locator::parse(locator)),
        })
    }

    #[test]
    fn chained_dependency() {
        let input = RetainedSceneIndex::new();
        input.add_prims([
            (p("/a"), declaring("/b", "y", "x")),
            (p("/b"), declaring("/c", "z", "y")),
            (p("/c"), plain()),
        ]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        // Dependencies count once their declaring prim has been read.
        index.prim(&p("/a"));
        index.prim(&p("/b"));
        let recorder = RecordingObserver::on(index.as_ref());
        input.dirty_prims([(p("/c"), LocatorSet::from(Locator::parse("z")))]);
        assert_eq!(
            recorder.take(),
            [dirtied("/c", "z"), dirtied("/b", "y"), dirtied("/a", "x")]
        );
    }

    #[test]
    fn unread_not_forwarded() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), declaring("/b", "y", "x")), (p("/b"), plain())]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        let recorder = RecordingObserver::on(index.as_ref());
        input.dirty_prims([(p("/b"), LocatorSet::from(Locator::parse("y")))]);
        assert_eq!(recorder.take(), [dirtied("/b", "y")]);
    }

    #[test]
    fn unrelated_not_forwarded() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), declaring("/b", "y", "x")), (p("/b"), plain())]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        index.prim(&p("/a"));
        let recorder = RecordingObserver::on(index.as_ref());
        input.dirty_prims([(p("/b"), LocatorSet::from(Locator::parse("w")))]);
        assert_eq!(recorder.take(), [dirtied("/b", "w")]);
    }

    #[test]
    fn removed_dirties_dependents() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), declaring("/b", "y", "x")), (p("/b"), plain())]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        index.prim(&p("/a"));
        let recorder = RecordingObserver::on(index.as_ref());
        input.remove_prims([p("/b")]);
        assert_eq!(
            recorder.take(),
            [Notice::Removed(Removed { path: p("/b") }), dirtied("/a", "x"),]
        );
    }

    #[test]
    fn readded_dirties_dependents() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), declaring("/b", "y", "x")), (p("/b"), plain())]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        index.prim(&p("/a"));
        let recorder = RecordingObserver::on(index.as_ref());
        input.add_prims([(p("/b"), plain())]);
        let notices = recorder.take();
        assert_eq!(notices.last(), Some(&dirtied("/a", "x")), "{notices:?}");
    }

    #[test]
    fn tracked_blocked() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), declaring("/b", "y", "x")), (p("/b"), plain())]);
        let index = DependencyForwardingSceneIndex::new(input);
        let data = index.prim(&p("/a")).data.unwrap();
        assert!(data.names().iter().any(|n| n == "__dependencies"));
        assert!(data.get(&"__dependencies".into()).is_none());
    }

    #[test]
    fn empty_path_self() {
        let input = RetainedSceneIndex::new();
        let declaring_self = Prim::new(
            "thing",
            RetainedContainer::new([(
                "__dependencies",
                container([(
                    "dep",
                    DependencySchema::build(Some(&sdf::Path::default()), &Locator::parse("y"), &Locator::parse("x")),
                )]),
            )])
            .into_handle(),
        );
        input.add_prims([(p("/a"), declaring_self)]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        index.prim(&p("/a"));
        let recorder = RecordingObserver::on(index.as_ref());
        input.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("y")))]);
        assert_eq!(recorder.take(), [dirtied("/a", "y"), dirtied("/a", "x")]);
    }

    #[test]
    fn cycle_ends() {
        let input = RetainedSceneIndex::new();
        input.add_prims([
            (p("/a"), declaring("/b", "y", "x")),
            (p("/b"), declaring("/a", "x", "y")),
        ]);
        let index = DependencyForwardingSceneIndex::new(input.clone());
        index.prim(&p("/a"));
        index.prim(&p("/b"));
        let recorder = RecordingObserver::on(index.as_ref());
        input.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("x")))]);
        assert_eq!(
            recorder.take(),
            [dirtied("/a", "x"), dirtied("/b", "y"), dirtied("/a", "x")]
        );
    }
}
