//! Payload loading: load and unload requests, load rules, and the walk
//! finding what can load.

use std::mem;

use crate::usd::StagePopulationMask;
use crate::{Result, pcp, sdf, usd};

use super::Stage;

/// Initial payload loading behavior for a stage.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum InitialLoadSet {
    /// Load all payload arcs during stage population.
    #[default]
    LoadAll,
    /// Leave payload arcs unloaded during stage population.
    LoadNone,
}

/// How deeply a [`Stage::load`] call expands payloads. Mirrors C++
/// `UsdLoadPolicy`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum LoadPolicy {
    /// Load the requested prim, its ancestors, and every descendant payload
    /// recursively. C++ `UsdLoadWithDescendants`.
    #[default]
    WithDescendants,
    /// Load only the requested prim (and its ancestors); a descendant with
    /// no rule of its own is excluded. C++ `UsdLoadWithoutDescendants`.
    WithoutDescendants,
}

/// Restores a stage's load rules on drop — the RAII half of
/// [`Stage::find_loadable`]'s transient `LoadRules::all()` swap, so the
/// original rules are reinstalled even if the walk between construction and
/// drop returns early on error.
struct LoadRulesGuard<'a> {
    stage: &'a Stage,
    original: pcp::LoadRules,
}

impl Drop for LoadRulesGuard<'_> {
    fn drop(&mut self) {
        self.stage
            .composition
            .swap_load_rules(mem::take(&mut self.original), pcp::Requested::default(), self.stage);
    }
}

impl Stage {
    /// Loads `path`'s payload — and its ancestors', if not already loaded —
    /// per `policy` (C++ `UsdStage::Load`). Loading an already-loaded path is
    /// legal and simply costs nothing (see [`load_rules`](Self::load_rules)'s
    /// no-op guarantee). `path` need not currently resolve to a composed
    /// prim, since loading a not-yet-visible descendant is the common case.
    ///
    /// The stage's sinks hear
    /// [`Cause::LoadRules`](crate::usd::Cause::LoadRules): an observer re-reads
    /// `path`'s subtree, and an ancestor whose own payload this loads, and is
    /// told of each ancestor the rules now include with no payload of its own
    /// to read them
    /// ([`ObjectCoverage::LoadRule`](crate::usd::ObjectCoverage::LoadRule)).
    ///
    /// A `path` that normalizes into a `/__Prototype_N` prototype's namespace
    /// is silently ignored: load rules are always authored in real-namespace
    /// terms, so a rule on a synthetic prototype path would never be
    /// consulted. C++ drops such a path too, but reports a coding error first.
    /// Nor is `path` checked for being present and active on the stage, which
    /// C++ does reject: such a subtree never composes whatever its load rule
    /// says, so the rule simply sits inert in the table.
    pub fn load(&self, path: impl sdf::IntoPath, policy: LoadPolicy) -> Result<(), sdf::PathParseError> {
        self.load_path(&sdf::try_into_path(path)?, policy);
        Ok(())
    }

    /// [`load`](Self::load) for an already-validated path.
    pub(in crate::usd) fn load_path(&self, path: &sdf::Path, policy: LoadPolicy) {
        let Some(path) = Self::normalize_load_target(path) else {
            return;
        };
        let requested = pcp::Requested {
            paths: vec![path.clone()],
            unconditional: false,
        };
        self.composition.install_load_rules(
            move |rules| match policy {
                LoadPolicy::WithDescendants => rules.load_with_descendants(path),
                LoadPolicy::WithoutDescendants => rules.load_without_descendants(path),
            },
            requested,
            self,
        );
    }

    /// Unloads `path`'s payload and everything beneath it (C++
    /// `UsdStage::Unload`). Same leniency as [`load`](Self::load) for a
    /// prototype-namespace path, and the same notice.
    ///
    /// The layers the unloaded payloads brought in, and that nothing loaded
    /// still uses, leave the stage, and the registry frees each unless
    /// something else holds it, a [`sdf::LayerHandle`] or another stage. A
    /// layer with unsaved edits stays, as does the edit target's, unlike C++,
    /// which frees a dirty layer nothing holds and holds the edit target's
    /// weakly; so does a layer with no file to read it from again, and a layer
    /// a value clip reads stays for the clip alone, composing nothing. Loading
    /// the payload again reads a freed layer from its file. A
    /// [`sdf::LayerSink`] does not hold its layer, and goes with it. Called
    /// from a [`StageSink`](crate::usd::StageSink), the layers leave once the
    /// delivery that called it is over.
    pub fn unload(&self, path: impl sdf::IntoPath) -> Result<(), sdf::PathParseError> {
        self.unload_path(&sdf::try_into_path(path)?);
        Ok(())
    }

    /// [`unload`](Self::unload) for an already-validated path.
    pub(in crate::usd) fn unload_path(&self, path: &sdf::Path) {
        let Some(path) = Self::normalize_load_target(path) else {
            return;
        };
        let requested = pcp::Requested {
            paths: vec![path.clone()],
            unconditional: false,
        };
        self.composition
            .install_load_rules(move |rules| rules.unload(path), requested, self);
    }

    /// Loads every path in `to_load` (with `policy`) and unloads every path
    /// in `to_unload`, applying every edit to one clone of the rules and
    /// recomposing once for the whole batch (C++ `UsdStage::LoadAndUnload`).
    /// Every `to_unload` path is applied before
    /// any `to_load` path, matching C++'s own "unloads first, then loads" —
    /// so a path in both sets ends up loaded, and unloading an ancestor while
    /// loading one of its descendants in the same call still leaves the
    /// descendant reachable (the ancestor resolves to
    /// [`pcp::Rule::Only`], not excluded, via
    /// [`pcp::LoadRules::effective_rule`]'s lookahead).
    pub fn load_and_unload(
        &self,
        to_load: impl IntoIterator<Item = (impl sdf::IntoPath, LoadPolicy)>,
        to_unload: impl IntoIterator<Item: sdf::IntoPath>,
    ) -> Result<(), sdf::PathParseError> {
        // Convert (and fail) before any rule is edited, so a bad path in
        // either set leaves the stage untouched.
        let to_unload: Vec<Option<sdf::Path>> = to_unload
            .into_iter()
            .map(|path| Ok(Self::normalize_load_target(&sdf::try_into_path(path)?)))
            .collect::<Result<_, sdf::PathParseError>>()?;
        let to_load: Vec<Option<(sdf::Path, LoadPolicy)>> = to_load
            .into_iter()
            .map(
                |(path, policy)| Ok(Self::normalize_load_target(&sdf::try_into_path(path)?).map(|path| (path, policy))),
            )
            .collect::<Result<_, sdf::PathParseError>>()?;
        // C++ checks for a no-op only when one of the two sets it was given
        // is empty, before it sets aside the paths it cannot load or unload.
        let unconditional = !to_load.is_empty() && !to_unload.is_empty();
        let to_unload: Vec<sdf::Path> = to_unload.into_iter().flatten().collect();
        let to_load: Vec<(sdf::Path, LoadPolicy)> = to_load.into_iter().flatten().collect();
        let requested = pcp::Requested {
            paths: to_unload
                .iter()
                .chain(to_load.iter().map(|(path, _)| path))
                .cloned()
                .collect(),
            unconditional,
        };
        self.composition.install_load_rules(
            |rules| {
                for path in to_unload {
                    rules.unload(path);
                }
                for (path, policy) in to_load {
                    match policy {
                        LoadPolicy::WithDescendants => rules.load_with_descendants(path),
                        LoadPolicy::WithoutDescendants => rules.load_without_descendants(path),
                    }
                }
            },
            requested,
            self,
        );
        Ok(())
    }

    /// A clone of the stage's current load rules (C++
    /// `UsdStage::GetLoadRules`).
    pub fn load_rules(&self) -> pcp::LoadRules {
        self.cache().load_rules().clone()
    }

    /// Replaces the stage's load rules wholesale, recomposing every cached
    /// index the change could affect (C++ `UsdStage::SetLoadRules`) — the
    /// same bounded invalidation [`load`](Self::load)/[`unload`](Self::unload)
    /// use, not a blunt whole-stage drop, since the affected set is already
    /// provably sufficient (see [`pcp::LoadRules`]'s module documentation).
    pub fn set_load_rules(&self, rules: pcp::LoadRules) {
        self.composition
            .install_load_rules(|current| *current = rules, pcp::Requested::default(), self);
    }

    /// Every prim below `root` (inclusive) that carries a payload arc, loaded
    /// or not, excluding inactive prims (C++ `UsdStage::FindLoadable`).
    ///
    /// Discovering a payload nested several levels deep requires actually
    /// reading its target layer — there is no way to know a layer's content
    /// without loading it — so this call transiently installs
    /// [`pcp::LoadRules::all`] to make every payload discoverable, walks the
    /// tree, and then restores the stage's original load rules. Neither swap
    /// notifies [`Cause::LoadRules`](crate::usd::Cause::LoadRules), and
    /// [`load_rules`](Self::load_rules) reads back the original table
    /// afterward, so the *rules* are not observable — but if `root`'s current
    /// rules are not already the all-inclusive default, each swap can still
    /// evict cached prim indices (matching whatever `set_load_rules` would do
    /// for that same transition), which a cached value view stamped on one of
    /// them will notice.
    ///
    /// It also leaves every payload-target layer under `root` loaded, though
    /// the load *rules* are restored: the swaps free no layer, so one stays
    /// until the next edit or load-rules change drops the layers no loaded
    /// prim uses.
    /// C++'s own `FindLoadable` equally must traverse (and thus compose)
    /// every candidate subtree.
    // TODO(perf): when the stage's current rules are not already
    // `LoadRules::all()`, the install and the restore each evict the whole
    // store (the root rule itself changes), so a stage opened with
    // `InitialLoadSet::LoadNone` pays two full-store recomposes per call: the
    // install's evictions wait, unsettled, until the restore, and the
    // restore's settle as the walk ends. A scratch cache the walk composes
    // into, left uncommitted, would avoid this, and with it the
    // `suspend_settling` flag that keeps the walk's own reads from settling
    // under the swapped rules, but is a larger change than this method
    // currently needs. It would also retire the private prototype roots the
    // walk mints in the shared cache, and the filtering every notice does to
    // keep their namespaces out (`pcp::IndexCache::set_private`).
    pub fn find_loadable(&self, root: impl sdf::IntoPath) -> Result<Vec<sdf::Path>> {
        let root = sdf::try_into_path(root)?.prim_path();
        self.settle()?;
        // A sink delivered to during the walk would see the transient rules.
        let quiet = self.composition.quiet(self);
        // What the walk registers under the transient rules is reported to
        // no one, unless real work reaches it once they are restored.
        let temporary = self.composition.begin_temporary();
        let walked = {
            // Declared first, so it drops after the restore.
            let _suspended = self.composition.suspend_settling();
            let _guard = LoadRulesGuard {
                stage: self,
                original: self.load_rules(),
            };
            self.composition
                .swap_load_rules(pcp::LoadRules::all(), pcp::Requested::default(), self);
            let mut found = Vec::new();
            self.walk_loadable(&root, &mut found).map(|()| found)
        };
        // The prims the swaps dropped settle under the rules restored.
        self.composition.settle_now(self);
        self.composition.end_temporary(temporary, self);
        // What the walk's loads reconciled reaches the sinks now.
        drop(quiet);
        let mut found = walked?;
        found.sort();
        found.dedup();
        Ok(found)
    }

    /// Every prim currently included by the load rules — i.e. carrying a
    /// payload arc whose own rule currently resolves loaded (C++
    /// `UsdStage::GetLoadSet`). Unlike [`load_rules`](Self::load_rules), this
    /// reports the actual composed state, not the raw authored rules.
    pub fn load_set(&self) -> Result<Vec<sdf::Path>> {
        Ok(self
            .find_loadable(sdf::Path::abs_root())?
            .into_iter()
            .filter(|path| self.is_path_loaded(path))
            .collect())
    }

    /// Collects every active, payload-carrying prim at or below `path` into
    /// `found` — the walk behind [`find_loadable`](Self::find_loadable). An
    /// explicit work stack, not native recursion, so a pathologically deep
    /// prim hierarchy cannot overflow the call stack — matching
    /// [`traverse`](Self::traverse)'s own approach to the same style of
    /// whole-tree walk.
    fn walk_loadable(&self, path: &sdf::Path, found: &mut Vec<sdf::Path>) -> Result<()> {
        let mut stack = vec![path.clone()];
        while let Some(path) = stack.pop() {
            let prim = usd::Prim::new(self, path.clone());
            if !prim.is_active()? {
                continue;
            }
            if usd::prim::has_payload(self, &path)? {
                found.push(path.clone());
            }
            for child in prim.children()? {
                stack.push(child.path().clone());
            }
        }
        Ok(())
    }

    /// Reduces `path` to an absolute prim path (`prim_path` strips a property
    /// suffix and `strip_variant_selections` collapses any variant
    /// segment — [`pcp::LoadRules`]' table requires genuinely prim-only
    /// paths), then drops a path in the reserved `/__Prototype_N` namespace,
    /// where load rules are never consulted (see [`pcp::LoadRules`]'s
    /// instancing notes) — silently, where C++ reports a coding error before
    /// dropping it (`UsdStage::_IsValidForUnload`, which likewise rejects the
    /// relative path this absolutizes). The test is syntactic, so it
    /// does not depend on whether that prototype has been registered yet.
    ///
    /// A cheap early exit for `load`/`unload`/`load_and_unload` — the real
    /// enforcement of the same invariant lives in `IndexCache::set_load_rules`,
    /// the single choke point every mutation (including a caller-supplied
    /// [`set_load_rules`](Self::set_load_rules) table this normalization never
    /// sees) passes through.
    fn normalize_load_target(path: &sdf::Path) -> Option<sdf::Path> {
        let path = sdf::Path::abs_root().make_absolute(&path.prim_path().strip_variant_selections());
        (!pcp::is_prototype_namespace(&path)).then_some(path)
    }

    /// `true` if `path`'s own payload is included by the stage's load rules —
    /// the per-ancestor check behind
    /// [`Prim::is_loaded`](crate::usd::Prim::is_loaded).
    pub(crate) fn is_path_loaded(&self, path: &sdf::Path) -> bool {
        self.cache().is_loaded(path)
    }

    /// Returns the stage's initial payload loading behavior, as requested at
    /// open time (`StageBuilder::load`). The live, runtime-mutable policy is
    /// [`load_rules`](Self::load_rules).
    pub fn initial_load_set(&self) -> InitialLoadSet {
        self.initial_load_set
    }

    /// Returns the population mask this stage was opened with (C++
    /// `UsdStage::GetPopulationMask`, which likewise returns by value).
    ///
    /// The mask lives on the composition cache, where it also keys instancing
    /// (see [`StagePopulationMask`]), so this hands back a copy rather than a
    /// borrow into it.
    pub fn mask(&self) -> StagePopulationMask {
        self.cache().population_mask().clone()
    }
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};
    use std::fs;
    use std::panic::{self, AssertUnwindSafe};
    use std::rc::Rc;
    use std::sync::atomic::Ordering;

    use crate::usd::sink::StageSink;
    use crate::usd::stage::tests::{
        Events, FLIPPED_ROOT, NESTED, PAYLOAD_FILES, REFERENCED, TARGET, clip_x, define_raw, edit_layer, found,
        hooked_stage, identifier_by_leaf, layer_named, payload_fixture, payload_pair, payload_stage, record_resyncs,
        set_clip_x, set_hook,
    };
    use crate::usd::stage::{EditTarget, WeakStage};
    use crate::{ar, vt};

    use super::*;

    /// Unloading a payload drops its layer from the stage, and the registry
    /// frees it when nothing else holds it.
    #[test]
    fn unload_frees_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, payload) = payload_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder().registry(registry.clone()).open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        assert_eq!(stage.layer_count(), 2);
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 1, "the payload layer left the stage");
        assert!(registry.find(&payload, None)?.is_none(), "and the registry");
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P/C")?.is_valid()?, "loading it again reads it again");
        Ok(())
    }

    /// A layer sink that reads the stage as an unload frees its layer reads
    /// it settled, and leaves the stage sound.
    #[test]
    fn freed_sink_reads_stage() -> Result<()> {
        struct Reader {
            stage: WeakStage,
            read: Rc<Cell<Option<bool>>>,
        }
        impl sdf::LayerSink for Reader {}
        impl Drop for Reader {
            fn drop(&mut self) {
                if let Some(stage) = self.stage.upgrade() {
                    let valid = stage
                        .prim("/P")
                        .map_err(crate::Error::from)
                        .and_then(|prim| prim.is_valid());
                    self.read.set(Some(valid.is_ok()));
                }
            }
        }
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let read = Rc::new(Cell::new(None));
        stage
            .layer(&identifier_by_leaf(&stage, "payload.usda"))?
            .expect("the payload layer")
            .add_sink(Reader {
                stage: stage.downgrade(),
                read: Rc::clone(&read),
            })?;

        stage.unload("/P")?;
        assert_eq!(read.get(), Some(true), "the read as the layer is freed settles");
        assert!(stage.prim("/P")?.is_valid()?, "the stage is sound");
        Ok(())
    }

    /// A sink that unloads a payload from its callback keeps the payload's
    /// layer through the delivery: the layer leaves once the drain the
    /// delivery runs in ends, before the edit that started it returns.
    #[test]
    fn sink_unload_frees_later() -> Result<()> {
        struct Unloader {
            during: Rc<Cell<Option<usize>>>,
        }
        impl StageSink for Unloader {
            fn after_commit(&self, stage: &Stage, _: &usd::CommittedChange<'_>) {
                if self.during.get().is_none() {
                    stage.unload("/P").expect("the unload succeeds");
                    self.during.set(Some(stage.layer_count()));
                }
            }
        }
        let dir = tempfile::tempdir()?;
        let (root, payload) = payload_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder().registry(registry.clone()).open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        assert_eq!(stage.layer_count(), 2);
        let during = Rc::new(Cell::new(None));
        let _sink = stage.add_sink(Unloader {
            during: Rc::clone(&during),
        })?;

        stage.define_prim("/T")?;
        assert_eq!(during.get(), Some(2), "the layer stays through the delivery");
        assert_eq!(stage.layer_count(), 1, "and leaves when the drain ends");
        assert!(registry.find(&payload, None)?.is_none());
        Ok(())
    }

    /// A sink panic that ends the delivery before its drain's end leaves the
    /// reclaim an unload in a sink deferred for the next call into the stage.
    #[test]
    fn deferred_reclaim_survives_panic() -> Result<()> {
        struct Unloader;
        impl StageSink for Unloader {
            fn after_commit(&self, stage: &Stage, _: &usd::CommittedChange<'_>) {
                stage.unload("/P").expect("the unload succeeds");
            }
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                assert_ne!(*change.cause, usd::Cause::LoadRules, "the sink fails");
            }
        }
        let dir = tempfile::tempdir()?;
        let (root, payload) = payload_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder().registry(registry.clone()).open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let _sink = stage.add_sink(Unloader)?;

        let unwound = panic::catch_unwind(AssertUnwindSafe(|| stage.define_prim("/T")));
        assert!(unwound.is_err());
        assert!(stage.prim("/T")?.is_valid()?);
        assert_eq!(stage.layer_count(), 1, "the next call frees the layer");
        assert!(registry.find(&payload, None)?.is_none());
        Ok(())
    }

    /// A handle to an unloaded payload's layer keeps it in the registry, edits
    /// included, though the stage drops it.
    #[test]
    fn unload_kept_by_handle() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, payload) = payload_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder().registry(registry.clone()).open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let held = registry.find(&payload, None)?.expect("the stage holds the payload");
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 1);
        assert!(registry.find(&payload, None)?.is_some(), "the handle keeps it");
        drop(held);
        registry.sweep();
        assert!(registry.find(&payload, None)?.is_none());
        Ok(())
    }

    /// A payload layer with unsaved edits stays through an unload, so loading
    /// it again finds the edits.
    #[test]
    fn unload_keeps_dirty() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let identifier = layer_named(&stage, "payload.usda");
        stage.edit_layer(&identifier, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/Unsaved", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 2, "the dirty layer stays");
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P/Unsaved")?.is_valid()?);
        Ok(())
    }

    /// An unloaded payload layer an undo step names stays until the history
    /// lets it go.
    #[test]
    fn unload_keeps_undo() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = usd::UndoStage::from(Stage::open(&root)?);
        assert!(stage.prim("/P/C")?.is_valid()?);
        let identifier = layer_named(&stage, "payload.usda");
        stage.edit_layer(&identifier, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/Saved", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.layer(&identifier)?.expect("loaded").save()?;
        stage.define_prim("/Newer")?;
        assert_eq!(stage.undo_depth(), 2);
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 2, "the undo step keeps the layer");
        assert_eq!(stage.undo_depth(), 2);
        stage.reset();
        assert_eq!(stage.layer_count(), 1, "released by the history, it leaves");
        Ok(())
    }

    /// An unrelated edit tries no failed load again; an explicit retry does.
    #[test]
    fn edit_skips_failed_loads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"P\" (references = @broken.usda@) {}\n",
        )?;
        fs::write(dir.path().join("broken.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
        let (registry, opens) = sdf::layer_registry::tests::counting_registry();
        let stage = Stage::builder()
            .registry(registry)
            .open(dir.path().join("root.usda").to_string_lossy())?;
        assert!(stage.prim("/P")?.is_valid()?);
        let tried = opens.load(Ordering::Relaxed);

        stage.define_prim("/Q")?;
        assert!(stage.prim("/P")?.is_valid()?);
        assert_eq!(opens.load(Ordering::Relaxed), tried, "the edit opens nothing");
        stage.retry_loads()?;
        assert!(opens.load(Ordering::Relaxed) > tried, "the retry opens the asset again");
        Ok(())
    }

    /// An edit that leaves a saved layer unused keeps it while an undo step
    /// names it, so both steps undo.
    #[test]
    fn edit_keeps_undo_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = usd::UndoStage::from(Stage::open(&root)?);
        assert!(stage.prim("/P/C")?.is_valid()?);
        let identifier = layer_named(&stage, "payload.usda");
        stage.edit_layer(&identifier, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/Saved", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.layer(&identifier)?.expect("loaded").save()?;
        let root_layer = stage.root_layer().identifier().to_owned();
        stage.edit_layer(&root_layer, |e| {
            e.remove_spec(&sdf::path("/P")?)?;
            Ok(())
        })?;
        assert_eq!(stage.layer_count(), 2, "the undo step keeps the payload layer");
        assert_eq!(stage.undo_depth(), 2);

        assert!(stage.undo()?);
        assert!(stage.prim("/P/Saved")?.is_valid()?);
        assert!(stage.undo()?);
        assert!(!stage.prim("/P/Saved")?.is_valid()?);
        Ok(())
    }

    /// An anonymous payload layer has no file to read back, so an unload keeps
    /// it and loading the payload again finds its content.
    #[test]
    fn unload_keeps_anonymous() -> Result<()> {
        let registry = sdf::LayerRegistry::default();
        let mut payload = sdf::Layer::new_anonymous("payload.usda");
        edit_layer(&mut payload, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M", sdf::Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/M/C", sdf::Specifier::Def, "").unwrap();
        });
        let identifier = payload.identifier().to_owned();
        let held = registry.adopt(payload).map_err(|refused| refused.error)?;
        let stage = Stage::builder().registry(registry).in_memory("root.usda")?;
        let root = stage.root_layer().identifier().to_string();
        stage.edit_layer(&root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/P", sdf::Specifier::Def, "")?;
            e.data_mut().set_field(
                &sdf::path("/P")?,
                sdf::FieldKey::Payload.as_str(),
                vt::Value::PayloadListOp(sdf::PayloadListOp::prepended([sdf::Payload {
                    asset_path: identifier.clone(),
                    prim_path: sdf::path("/M")?,
                    ..Default::default()
                }])),
            );
            Ok(())
        })?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        drop(held);
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 2, "the anonymous layer stays");
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        Ok(())
    }

    /// A payload layer the load rules leave unused after a walk read it
    /// leaves at the next edit.
    #[test]
    fn walk_orphan_freed() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::builder().load(InitialLoadSet::LoadNone).open(&root)?;
        assert_eq!(stage.find_loadable("/")?, [sdf::path("/P")?]);
        assert!(!stage.cache().has_work(), "the walk settled what its swaps dropped");
        assert_eq!(stage.layer_count(), 2, "finding the payload read its layer");
        stage.define_prim("/Other")?;
        assert_eq!(stage.layer_count(), 1);
        Ok(())
    }

    /// A payload whose prims read value clips leaves with its clip sets.
    #[test]
    fn unload_frees_clipped() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"P\" (payload = @./payload.usda@</M>) {}\n",
        )?;
        fs::write(
            dir.path().join("payload.usda"),
            r#"#usda 1.0
def "M" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/M"
            double2[] active = [(0, 0)]
        }
    }
)
{
    double x
}
"#,
        )?;
        fs::write(
            dir.path().join("clip.usda"),
            "#usda 1.0\ndef \"M\" {\n    double x.timeSamples = {\n        0: 5,\n    }\n}\n",
        )?;
        let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        assert_eq!(
            stage.attribute("/P.x")?.get_at::<f64>(usd::TimeCode::new(0.0))?,
            Some(5.0)
        );
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 1, "the clipped payload leaves");
        assert!(
            !stage.composition.settled_cache().has_clip_sources(),
            "and retracts the clip sources it registered"
        );
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert_eq!(
            stage.attribute("/P.x")?.get_at::<f64>(usd::TimeCode::new(0.0))?,
            Some(5.0)
        );
        Ok(())
    }

    /// An unload made while a handle edit holds the registry's layers frees
    /// nothing then, and the next edit or load-rules change frees the layer.
    #[test]
    fn unload_inside_edit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let handle = stage.root_layer();
        handle.edit(|_| {
            stage.unload("/P").expect("a valid path");
            Ok(())
        })?;
        assert_eq!(stage.layer_count(), 2, "the busy registry freed nothing");
        stage.load("/Nothing", LoadPolicy::WithDescendants)?;
        assert_eq!(stage.layer_count(), 1);
        Ok(())
    }

    /// A payload layer whose every relocate is invalid takes its relocate
    /// error with it when it leaves.
    #[test]
    fn unload_drops_relocate_error() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"P\" (payload = @./payload.usda@</M>) {}\n",
        )?;
        fs::write(
            dir.path().join("payload.usda"),
            "#usda 1.0\n(\n    relocates = { </M/C/D>: </M> }\n)\ndef \"M\" {\n    def \"C\" {}\n}\n",
        )?;
        let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        let relocate_errors = |stage: &Stage| {
            stage
                .composition_errors()
                .iter()
                .filter(|error| matches!(error, pcp::CompositionDiagnostic::InvalidRelocate { .. }))
                .count()
        };
        assert!(stage.prim("/P/C")?.is_valid()?);
        assert_eq!(relocate_errors(&stage), 1, "the loaded payload reports its relocate");
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 1);
        assert_eq!(relocate_errors(&stage), 0, "the error left with its layer");
        Ok(())
    }

    /// The layer an open edit context will restore as the edit target stays
    /// through an unload, so authoring after the context ends still reaches it.
    #[test]
    fn unload_keeps_saved_target() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let payload = layer_named(&stage, "payload.usda");
        let root_layer = stage.root_layer().identifier().to_string();
        stage.set_edit_target(EditTarget::for_layer(payload.clone()))?;
        {
            let _context = stage.edit_context(EditTarget::for_layer(root_layer))?;
            stage.unload("/P")?;
            assert_eq!(stage.layer_count(), 2, "the target the context restores stays");
        }
        stage.edit_layer(&payload, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/After", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        Ok(())
    }

    /// A payload layer an unload kept for its unsaved edits leaves at the next
    /// edit once it is saved.
    #[test]
    fn saved_layer_leaves_later() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let payload = layer_named(&stage, "payload.usda");
        stage.edit_layer(&payload, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/Unsaved", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 2, "the dirty layer stays");
        stage.layer(&payload)?.expect("held").save()?;
        assert_eq!(stage.layer_count(), 2, "a save edits nothing on the stage");
        stage.define_prim("/T")?;
        assert_eq!(stage.layer_count(), 1, "saved, it leaves");
        Ok(())
    }

    /// A sink that unloads as an edit context switches the target cannot free
    /// the layer the context will restore.
    #[test]
    fn context_switch_unload() -> Result<()> {
        struct Unloads;
        impl StageSink for Unloads {
            fn edit_target_changed(&self, stage: &Stage) {
                stage.unload("/P").expect("a valid path");
            }
        }

        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P/C")?.is_valid()?);
        let payload = layer_named(&stage, "payload.usda");
        let root_layer = stage.root_layer().identifier().to_string();
        stage.set_edit_target(EditTarget::for_layer(payload.clone()))?;
        let sink = stage.add_sink(Unloads)?;
        {
            let _context = stage.edit_context(EditTarget::for_layer(root_layer))?;
            assert_eq!(stage.layer_count(), 2, "the target the context restores stays");
        }
        sink.detach().map_err(|(_, error)| error)?;
        stage.edit_layer(&payload, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/After", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        Ok(())
    }

    /// A layer read first as a value clip, then loaded as a payload layer and
    /// edited, gives its clip readers the edit, and stays once the payload
    /// unloads while a clip set names it.
    #[test]
    fn clip_payload_unload() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            r#"#usda 1.0
def "A" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./clip.usda@]
            string primPath = "/M"
            double2[] active = [(0, 0)]
        }
    }
)
{
    double x
}
def "P" (payload = @./clip.usda@</M>) {}
"#,
        )?;
        fs::write(
            dir.path().join("clip.usda"),
            "#usda 1.0\ndef \"M\" {\n    double x.timeSamples = {\n        0: 5,\n    }\n}\n",
        )?;
        let stage = Stage::builder()
            .load(InitialLoadSet::LoadNone)
            .open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        assert_eq!(stage.layer_count(), 2, "the clip layer joined the stage");
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P")?.is_valid()?);
        set_clip_x(&stage, 7.0)?;
        assert_eq!(clip_x(&stage)?, Some(7.0), "the clip reads the edit");
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 2, "the clip set keeps the layer");
        assert_eq!(clip_x(&stage)?, Some(7.0));
        Ok(())
    }

    /// A read whose layer load commits to a layer of the stage answers from
    /// the composition that edit makes, and the edit's notice waits for the
    /// next drain to deliver it.
    #[test]
    fn read_reconciles_load_commit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), REFERENCED, &[("a.usda", TARGET)], "a.usda")?;
        let root = stage.root_layer();
        set_hook(move || define_raw(&root, "/Late"));
        let (resyncs, _sink) = record_resyncs(&stage);

        assert!(stage.prim("/P/Inner")?.is_valid()?);
        assert!(
            stage.composition.pending_is_empty(),
            "the read reconciled the load's edit"
        );
        assert!(resyncs.borrow().is_empty(), "a read delivers nothing");
        assert!(stage.prim("/Late")?.is_valid()?);
        stage.process_pending();
        assert_eq!(*resyncs.borrow(), [vec!["/Late".to_owned()]]);
        Ok(())
    }

    /// The resyncs of an edit a read's load commits, which the drain the
    /// read reconciles it in leaves uncomposed, compose at the next
    /// boundary: the instance the edit made registers, and its prototype
    /// reaches the sinks with what operations found.
    #[test]
    fn load_commit_composed_later() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = format!(
            "{REFERENCED}class \"Lib\"
{{
    def \"Q\" {{
        def \"m\" {{}}
    }}
}}
def \"I\" (references = </Lib/Q>) {{}}
"
        );
        let stage = hooked_stage(dir.path(), &root, &[("a.usda", TARGET)], "a.usda")?;
        let layer = stage.root_layer();
        set_hook(move || {
            layer
                .edit(|e| {
                    e.data_mut()
                        .set_field(&sdf::path("/I")?, "instanceable", vt::Value::Bool(true));
                    Ok(())
                })
                .expect("the layer is free");
        });
        struct Recomposed(Rc<RefCell<Vec<sdf::Path>>>);
        impl usd::StageSink for Recomposed {
            fn interests(&self) -> usd::Interests {
                usd::Interests::all()
            }
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                if found(change.cause) {
                    self.0.borrow_mut().extend(change.resynced.iter().cloned());
                }
            }
        }
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Recomposed(Rc::clone(&heard)))?;

        assert!(stage.prim("/P/Inner")?.is_valid()?);
        stage.flush()?;
        let heard = heard.borrow().clone();
        assert!(heard.iter().any(pcp::is_prototype_namespace), "{heard:?}");
        assert_eq!(stage.cache().prototypes().len(), 1, "the walk registered /I");
        Ok(())
    }

    /// Makes `path` an instance in `layer` through its handle, as user code a
    /// resolver runs would.
    fn instance_raw(layer: &sdf::LayerHandle, path: &str) {
        layer
            .edit(|e| {
                e.data_mut()
                    .set_field(&sdf::path(path)?, "instanceable", vt::Value::Bool(true));
                Ok(())
            })
            .expect("the layer is free");
    }

    /// A load whose resolver commits an instance: the load's notice names
    /// the prototype the load composed, the edit's commit follows it, and
    /// the prototype the load's settlement composed for the edit follows the
    /// commit, though the load's notice was reserved first.
    #[test]
    fn load_resolver_instance() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0\ndef \"W\" (payload = @w.usda@) {}\ndef \"T\" (references = @lib.usda@</Q>) {}\n";
        let stage = payload_stage(dir.path(), root)?;
        let layer = stage.root_layer();
        set_hook(move || instance_raw(&layer, "/T"));
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;

        stage.load("/W", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        let loaded = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
        let edited = stage.prim("/T")?.prototype()?.expect("/T is an instance");
        let w = sdf::path("/W")?;
        let t = sdf::path("/T")?;
        assert_eq!(
            *events.borrow(),
            [
                ("load", vec![w, loaded]),
                ("commit", vec![t]),
                ("recomposed", vec![edited]),
            ]
        );
        Ok(())
    }

    /// Two instances of one source in a payload, the one the load exposes
    /// and the one the edit its resolver commits makes, by an override in
    /// the root layer: whichever registers first mints the shared root,
    /// which the callbacks name exactly once.
    #[test]
    fn shared_key_named_once() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0\ndef \"W\" (payload = @w.usda@) {}\n";
        let stage = payload_stage(dir.path(), root)?;
        fs::write(
            dir.path().join("w.usda"),
            PAYLOAD_FILES[0].1.replace(
                "    def \"C\"",
                "    def \"T\" (references = @lib.usda@</P>) {}\n    def \"C\"",
            ),
        )?;
        let layer = stage.root_layer();
        set_hook(move || {
            layer
                .edit(|e| {
                    sdf::PrimSpec::new(e.data_mut(), "/W/T", sdf::Specifier::Over, "")?;
                    e.data_mut()
                        .set_field(&sdf::path("/W/T")?, "instanceable", vt::Value::Bool(true));
                    Ok(())
                })
                .expect("the layer is free");
        });
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;

        stage.load("/W", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        let shared = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
        assert_eq!(stage.prim("/W/T")?.prototype()?, Some(shared.clone()));
        let named = events
            .borrow()
            .iter()
            .flat_map(|(_, paths)| paths.clone())
            .filter(|path| *path == shared)
            .count();
        assert_eq!(named, 1, "{:?}", events.borrow());
        Ok(())
    }

    /// A deferred retarget of a registered instance: the edit a load's
    /// resolver commits retargets `/T` to a source whose layer is not loaded
    /// yet. The transfer of `/T`'s retired prototype waits for that layer,
    /// and the replacement and the prototype nested in it follow the edit's
    /// commit, though the load's settlement composed them.
    #[test]
    fn deferred_retarget_follows() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("src2.usda"),
            "#usda 1.0\ndef \"S\"\n{\n    def \"Inner\" (\n        instanceable = true\n        references = @lib.usda@</Q>\n    ) {}\n}\n",
        )?;
        let root = "#usda 1.0\ndef \"W\" (payload = @w.usda@) {}\ndef \"T\" (\n    instanceable = true\n    references = @lib.usda@</P>\n) {}\n";
        let stage = payload_stage(dir.path(), root)?;
        let retired = stage.prim("/T")?.prototype()?.expect("/T is an instance");
        let layer = stage.root_layer();
        set_hook(move || {
            layer
                .edit(|e| {
                    let references = sdf::ReferenceListOp::explicit([sdf::Reference {
                        asset_path: "src2.usda".into(),
                        prim_path: sdf::path("/S")?,
                        ..Default::default()
                    }]);
                    e.data_mut()
                        .set_field(&sdf::path("/T")?, "references", vt::Value::ReferenceListOp(references));
                    Ok(())
                })
                .expect("the layer is free");
        });
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;

        stage.load("/W", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        let replaced = stage.prim("/T")?.prototype()?.expect("/T is an instance");
        let nested = stage.prim("/T/Inner")?.prototype()?.expect("/T/Inner is an instance");
        let loaded = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
        let mut follow = vec![replaced, nested];
        follow.sort();
        let t = sdf::path("/T")?;
        let w = sdf::path("/W")?;
        assert_eq!(
            *events.borrow(),
            [
                ("load", vec![w, loaded]),
                ("commit", vec![t, retired]),
                ("recomposed", follow),
            ]
        );
        Ok(())
    }

    /// A library class and two prims referencing it, neither an instance.
    const REFERRERS: &str = "#usda 1.0\nclass \"Lib\"\n{\n    def \"P\"\n    {\n        def \"Body\" {}\n    }\n}\ndef \"W\"\n{\n    def \"A\" (\n        instanceable = false\n        references = </Lib/P>\n    ) {}\n    def \"B\" (\n        instanceable = false\n        references = </Lib/P>\n    ) {}\n}\n";

    /// Two transactions settled together name what they composed once, in
    /// their snapshot's recomposed notice: a read's load runs a resolver
    /// that commits both, its drain takes them as one snapshot, and neither
    /// commit claims the prototype their instances share.
    #[test]
    fn joint_snapshot_recomposed() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let text = format!("{REFERRERS}def \"R\" (references = @r.usda@) {{}}\n");
        let stage = hooked_stage(
            dir.path(),
            &text,
            &[("r.usda", "#usda 1.0\n(\n    defaultPrim = \"X\"\n)\ndef \"X\" {}\n")],
            "r.usda",
        )?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        let layer = stage.root_layer();
        set_hook(move || {
            instance_raw(&layer, "/W/A");
            instance_raw(&layer, "/W/B");
        });
        assert!(stage.prim("/R")?.is_valid()?);
        stage.flush()?;
        let prototype = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
        assert_eq!(
            *events.borrow(),
            [
                ("commit", vec![sdf::path("/W/A")?]),
                ("commit", vec![sdf::path("/W/B")?]),
                ("recomposed", vec![prototype]),
            ]
        );
        Ok(())
    }

    /// A load drains the commits queued before it first, as one snapshot,
    /// and its own notice follows them.
    #[test]
    fn load_after_pending() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0\ndef \"W\" (payload = @w.usda@) {}\n";
        let stage = payload_stage(dir.path(), root)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        let layer = stage.root_layer();
        define_raw(&layer, "/X");
        define_raw(&layer, "/Y");
        stage.load("/W", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        let loaded = stage.prim("/W/A")?.prototype()?.expect("/W/A is an instance");
        assert_eq!(
            *events.borrow(),
            [
                ("commit", vec![sdf::path("/X")?]),
                ("commit", vec![sdf::path("/Y")?]),
                ("load", vec![sdf::path("/W")?, loaded]),
            ]
        );
        Ok(())
    }

    /// A settlement an edit's load interrupts names what it settled, and the
    /// edit the load committed names the prototype its own change composed:
    /// adding `w.usda` under `/W` loads it, whose resolver makes `/W/B` an
    /// instance, and only the second commit names `/W/B`'s prototype.
    #[test]
    fn interrupted_settlement_once() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(
            dir.path(),
            REFERRERS,
            &[("w.usda", "#usda 1.0\n(\n    defaultPrim = \"R\"\n)\ndef \"R\" {}\n")],
            "w.usda",
        )?;
        let layer = stage.root_layer();
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        set_hook(move || instance_raw(&layer, "/W/B"));
        stage.prim("/W")?.references().add("w.usda")?;
        stage.flush()?;
        let prototype = stage.prim("/W/B")?.prototype()?.expect("/W/B is an instance");
        let heard = events.borrow();
        let named: Vec<usize> = heard
            .iter()
            .enumerate()
            .filter(|(_, (_, paths))| paths.contains(&prototype))
            .map(|(at, _)| at)
            .collect();
        assert_eq!(named.len(), 1, "{heard:?}");
        assert_eq!(heard[named[0]].0, "commit", "{heard:?}");
        assert!(heard[named[0]].1.contains(&sdf::path("/W/B")?), "{heard:?}");
        Ok(())
    }

    /// A walk under temporary load rules publishes nothing it alone
    /// registered: `find_loadable` reaches the instance inside an unloaded
    /// payload, and once the rules are restored, no notice names its
    /// prototype and the stage holds none.
    #[test]
    fn find_loadable_quiet() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0\ndef \"W\" (payload = @w.usda@) {}\n";
        let stage = payload_stage(dir.path(), root)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;

        let loadable = stage.find_loadable("/")?;
        assert!(loadable.contains(&sdf::path("/W")?), "{loadable:?}");
        stage.flush()?;
        let named: Vec<_> = events
            .borrow()
            .iter()
            .flat_map(|(_, paths)| paths.clone())
            .filter(pcp::is_prototype_namespace)
            .collect();
        assert!(named.is_empty(), "{:?}", events.borrow());
        assert!(stage.prototypes()?.is_empty());
        Ok(())
    }

    /// A load beneath an ancestor that has not composed yet: the edit the
    /// resolver commits while the ancestor composes follows the load's
    /// notice, which the load reserved before composing anything.
    #[test]
    fn load_reserves_first() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), FLIPPED_ROOT)?;
        let layer = stage.root_layer();
        let ran = Rc::new(Cell::new(false));
        let flag = Rc::clone(&ran);
        set_hook(move || {
            flag.set(true);
            instance_raw(&layer, "/T");
        });
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        assert!(!ran.get(), "nothing has composed /W");

        stage.load("/W/A", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        assert!(ran.get());
        let heard = events.borrow();
        assert_eq!(heard.first().map(|(kind, _)| *kind), Some("load"), "{heard:?}");
        let commit = heard.iter().position(|(kind, _)| *kind == "commit");
        assert_eq!(commit, Some(1), "{heard:?}");
        Ok(())
    }

    /// A load beneath an instance no read has reached refreshes the
    /// instance, whose inclusion flipped, and names its prototype.
    #[test]
    fn load_names_refreshed() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0
def \"I\" (
    instanceable = true
    references = @lib.usda@</P>
) {}
";
        let stage = payload_stage(dir.path(), root)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        stage.load("/I/Body", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        let prototype = stage.prim("/I")?.prototype()?.expect("/I is an instance");
        let heard = events.borrow();
        assert_eq!(heard.first().map(|(kind, _)| *kind), Some("load"), "{heard:?}");
        assert!(heard[0].1.contains(&prototype), "{heard:?}");
        Ok(())
    }

    /// A load and work a read left, settling together, each demanding a
    /// layer of their own: the prototype the load composes goes out in its
    /// notice, and the one the read's work composes after it.
    #[test]
    fn demands_owned_apart() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let files = [
            (
                "root.usda",
                "#usda 1.0\nclass \"Lib\"\n{\n    def \"P\"\n    {\n        def \"Inner\" (\n            instanceable = true\n            references = @b.usda@\n        ) {}\n    }\n}\ndef \"A\" (\n    instanceable = true\n    references = </Lib/P>\n) {}\ndef \"W\" (payload = @w.usda@) {}\n",
            ),
            (
                "w.usda",
                "#usda 1.0\n(\n    defaultPrim = \"R\"\n)\ndef \"R\"\n{\n    def \"I\" (\n        instanceable = true\n        references = @a.usda@\n    ) {}\n}\n",
            ),
            (
                "a.usda",
                "#usda 1.0\n(\n    defaultPrim = \"X\"\n)\ndef \"X\"\n{\n    def \"m\" {}\n}\n",
            ),
            (
                "b.usda",
                "#usda 1.0\n(\n    defaultPrim = \"Y\"\n)\ndef \"Y\"\n{\n    def \"n\" {}\n}\n",
            ),
        ];
        for (file, content) in files {
            fs::write(dir.path().join(file), content)?;
        }
        let stage = Stage::builder()
            .load(InitialLoadSet::LoadNone)
            .open(dir.path().join("root.usda").to_string_lossy())?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        // The read leaves the walk of `/A`'s prototype, which demands
        // `b.usda`, for the next settlement.
        assert!(stage.prim("/A")?.prototype()?.is_some());
        stage.load("/W", usd::LoadPolicy::WithDescendants)?;
        stage.flush()?;
        let loaded = stage.prim("/W/I")?.prototype()?.expect("/W/I is an instance");
        let heard = events.borrow();
        let load = heard.iter().find(|(kind, _)| *kind == "load");
        assert!(load.is_some_and(|(_, paths)| paths.contains(&loaded)), "{heard:?}");
        Ok(())
    }

    /// A metadata edit beneath the source of prototypes `find_loadable`
    /// registered privately names no path in their namespaces.
    #[test]
    fn private_info_hidden() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), NESTED, &[], "none.usda")?;
        let heard: Rc<RefCell<Vec<sdf::Path>>> = Rc::default();
        let log = Rc::clone(&heard);
        let _sink = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
            let paths = change.resynced.iter().chain(change.changed_info_only);
            log.borrow_mut().extend(paths.cloned());
        }))?;
        stage.find_loadable("/A")?;
        stage.flush()?;
        assert_eq!(stage.cache().prototypes().len(), 2);
        stage.root_layer().edit(|e| {
            e.data_mut().set_field(
                &sdf::path("/Geo/m")?,
                "documentation",
                vt::Value::String("a note".to_string()),
            );
            Ok(())
        })?;
        stage.flush()?;
        let heard = heard.borrow();
        assert!(heard.contains(&sdf::path("/Geo/m")?), "{heard:?}");
        assert!(!heard.iter().any(pcp::is_prototype_namespace), "{heard:?}");
        Ok(())
    }

    /// An edit a read's resolver commits retargets the instance the read
    /// resolves beneath: with a default sink, the prototype the edit mints
    /// and the one nested in it, which the read goes on to mint, go out in
    /// one notice.
    #[test]
    fn lazy_retarget_together() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0\nclass \"Lib\"\n{\n    def \"P\"\n    {\n        def \"Inner\" (\n            instanceable = true\n            references = @g.usda@\n        ) {}\n    }\n    def \"Q\"\n    {\n        def \"Inner\" (\n            instanceable = true\n            references = </Geo>\n        ) {}\n    }\n}\ndef \"Geo\"\n{\n    def \"m\" {}\n}\ndef \"T\" (\n    instanceable = true\n    references = </Lib/P>\n) {}\n";
        let stage = hooked_stage(
            dir.path(),
            root,
            &[("g.usda", "#usda 1.0\n(\n    defaultPrim = \"G\"\n)\ndef \"G\" {}\n")],
            "g.usda",
        )?;
        let layer = stage.root_layer();
        set_hook(move || {
            layer
                .edit(|e| {
                    let reference = sdf::Reference {
                        prim_path: sdf::path("/Lib/Q")?,
                        ..Default::default()
                    };
                    e.data_mut().set_field(
                        &sdf::path("/T")?,
                        "references",
                        vt::Value::ReferenceListOp(sdf::ReferenceListOp::explicit(vec![reference])),
                    );
                    Ok(())
                })
                .expect("the layer is free");
        });
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), false))?;
        assert!(stage.prim("/T/Inner")?.prototype()?.is_some());
        stage.flush()?;
        let outer = stage.prim("/T")?.prototype()?.expect("/T is an instance");
        let inner = stage.prim("/T/Inner")?.prototype()?.expect("/T/Inner is an instance");
        let heard = events.borrow();
        let naming = |root: &sdf::Path| heard.iter().position(|(_, paths)| paths.contains(root));
        assert!(naming(&outer).is_some(), "{heard:?}");
        assert_eq!(naming(&outer), naming(&inner), "{heard:?}");
        Ok(())
    }

    /// The prototypes `find_loadable` registered under its temporary rules,
    /// an outer one and the one nested in it, stay unannounced when an edit
    /// retires them: the deactivation names the prim alone, and no path in
    /// their namespaces.
    #[test]
    fn private_retire_quiet() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), NESTED, &[], "none.usda")?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        stage.find_loadable("/A")?;
        stage.flush()?;
        assert_eq!(
            stage.cache().prototypes().len(),
            2,
            "find_loadable registered /A and its nested instance"
        );
        let layer = stage.root_layer();
        layer
            .edit(|e| {
                e.data_mut()
                    .set_field(&sdf::path("/A")?, "active", vt::Value::Bool(false));
                Ok(())
            })
            .expect("the layer is free");
        stage.flush()?;
        let heard = events.borrow();
        let named = heard
            .iter()
            .flat_map(|(_, paths)| paths)
            .any(pcp::is_prototype_namespace);
        assert!(!named, "{heard:?}");
        Ok(())
    }

    /// An instance outside the payload [`PAYLOAD_FILES`]' `w.usda`, whose
    /// prototype `w.usda`'s own instance shares.
    const SHARED_ROOT: &str = "#usda 1.0\ndef \"A\" (\n    instanceable = true\n    references = @lib.usda@</P>\n) {}\ndef \"W\" (payload = @w.usda@) {}\n";

    /// Runs `find_loadable` from inside an edit of the root layer, which
    /// holds the store: the walk fails, and the work restoring the
    /// population its temporary rules left settles later.
    fn find_loadable_held(stage: &Stage) -> Result<()> {
        let inner = stage.clone();
        stage.root_layer().edit(move |_| {
            assert!(inner.find_loadable("/").is_err(), "the walk cannot load");
            Ok(())
        })?;
        Ok(())
    }

    /// A private prototype the work restoring the population takes back,
    /// once `find_loadable` left that work unsettled, turns public and is
    /// named as found.
    #[test]
    fn restore_publishes_private() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), SHARED_ROOT)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        stage.find_loadable("/")?;
        stage.flush()?;
        let prototypes = stage.cache().prototypes();
        let [prototype] = prototypes.as_slice() else {
            panic!("one prototype: {prototypes:?}");
        };
        assert!(stage.cache().is_private(prototype));
        assert!(events.borrow().is_empty(), "{:?}", events.borrow());

        find_loadable_held(&stage)?;
        stage.flush()?;
        assert_eq!(stage.cache().prototypes(), prototypes, "the same root");
        assert!(!stage.cache().is_private(prototype));
        assert_eq!(*events.borrow(), [("recomposed", vec![prototype.clone()])]);
        Ok(())
    }

    /// The work restoring the population that an interrupted
    /// `find_loadable` left settles under the temporary rules of the next
    /// one, and what it registers there stays private.
    #[test]
    fn restore_in_next_walk() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), SHARED_ROOT)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        stage.find_loadable("/")?;
        stage.flush()?;
        let before = stage.cache().prototypes();
        find_loadable_held(&stage)?;
        stage.find_loadable("/")?;
        stage.flush()?;
        let prototypes = stage.cache().prototypes();
        assert_eq!(prototypes.len(), before.len(), "{before:?} became {prototypes:?}");
        assert!(
            prototypes.iter().all(|root| stage.cache().is_private(root)),
            "{prototypes:?}"
        );
        assert!(events.borrow().is_empty(), "{:?}", events.borrow());
        Ok(())
    }

    /// A public prototype the work restoring the population takes back
    /// under its own identity, once `find_loadable` left that work
    /// unsettled, is named by no notice.
    #[test]
    fn restore_public_quiet() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), SHARED_ROOT)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        let prototype = stage.prim("/A")?.prototype()?.expect("/A is an instance");
        stage.find_loadable("/")?;
        stage.flush()?;
        assert_eq!(*events.borrow(), [("discovered", vec![prototype.clone()])]);
        events.borrow_mut().clear();

        find_loadable_held(&stage)?;
        stage.flush()?;
        assert_eq!(stage.cache().prototypes(), vec![prototype.clone()], "the same root");
        assert!(!stage.cache().is_private(&prototype));
        assert!(events.borrow().is_empty(), "{:?}", events.borrow());
        Ok(())
    }

    /// A private prototype an edit retires and takes back is named once,
    /// by that edit, and not again by an instance joining it.
    #[test]
    fn private_taken_back_once() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0
def \"A\" (
    instanceable = true
    references = @lib.usda@</P>
) {}
def \"B\" (references = @lib.usda@</P>) {}
";
        let stage = payload_stage(dir.path(), root)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        stage.find_loadable("/A")?;
        stage.flush()?;
        // A spec beneath the instance retires its prototype, and settling
        // the edit takes the root back under the key it kept.
        define_raw(&stage.root_layer(), "/A/Extra");
        stage.flush()?;
        stage.prim("/B")?.set_instanceable(true)?;
        stage.flush()?;
        let prototype = stage.prim("/A")?.prototype()?.expect("/A is an instance");
        assert_eq!(stage.prim("/B")?.prototype()?, Some(prototype.clone()));
        let heard = events.borrow();
        let named = heard.iter().filter(|(_, paths)| paths.contains(&prototype)).count();

        assert_eq!(named, 1, "{heard:?}");
        Ok(())
    }

    /// A resolver that commits on every open of an asset that cannot be read
    /// does not keep a read retrying it: the edit was committed before the
    /// failure it would clear.
    #[test]
    fn load_commit_keeps_failure() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"P\" (references = @broken.usda@</X>) {}\n",
        )?;
        fs::write(dir.path().join("broken.usda"), "not a layer")?;
        thread_local! {
            /// The stage's root layer, which the resolver edits.
            static ROOT: RefCell<Option<sdf::LayerHandle>> = const { RefCell::new(None) };
            /// How many times the resolver has opened `broken.usda`.
            static OPENS: Cell<usize> = const { Cell::new(0) };
        }
        let resolver = sdf::layer_registry::tests::HookResolver::new(|resolved| {
            if ar::split_file_name(resolved.as_str()).1 == "broken.usda" {
                let opened = OPENS.get() + 1;
                OPENS.set(opened);
                assert!(opened < 10, "the read keeps retrying the asset");
                let layer = ROOT.with_borrow(Clone::clone).expect("the stage is open");
                define_raw(&layer, &format!("/Log{opened}"));
            }
        });
        let stage = Stage::builder()
            .resolver(resolver)
            .open(dir.path().join("root.usda").to_string_lossy())?;
        ROOT.set(Some(stage.root_layer()));

        assert!(stage.prim("/P")?.is_valid()?);
        assert_eq!(OPENS.get(), 1);
        assert!(stage.prim("/Log1")?.is_valid()?);
        Ok(())
    }

    /// A prim an edit resyncs is composed again at once and keeps its payload
    /// layer: unloading another prim does not free it, so a later read of the
    /// prim neither opens its file again nor sees a change made to the file.
    #[test]
    fn resynced_keeps_payload() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, opens) = payload_pair(dir.path())?;
        let root = stage.root_layer().identifier().to_owned();
        let built = stage.index_revision(&sdf::path("/P")?);
        assert!(built.is_some());
        stage.edit_layer(&root, |e| {
            let inherits = sdf::PathListOp::prepended([sdf::path("/Base")?]);
            e.data_mut().set_field(
                &sdf::path("/P")?,
                sdf::FieldKey::InheritPaths.as_str(),
                vt::Value::PathListOp(inherits),
            );
            Ok(())
        })?;
        let rebuilt = stage.index_revision(&sdf::path("/P")?);
        assert!(rebuilt.is_some() && rebuilt != built, "composed again with the edit");
        stage.unload("/Q")?;
        fs::write(
            dir.path().join("p.usda"),
            "#usda 1.0\ndef \"X\" {\n    def \"D\" {}\n}\n",
        )?;
        let opened = opens.load(Ordering::Relaxed);

        assert!(
            stage.prim("/P/C")?.is_valid()?,
            "the layer held before the file changed"
        );
        assert!(!stage.prim("/P/D")?.is_valid()?);
        assert_eq!(opens.load(Ordering::Relaxed), opened, "the payload is not read again");
        Ok(())
    }

    /// An edit that retargets a payload loads the new target as it lands,
    /// since the prim it changed is composed again at once, and frees the
    /// target it left.
    #[test]
    fn retarget_loads_early() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, _) = payload_pair(dir.path())?;
        fs::write(dir.path().join("r.usda"), "#usda 1.0\ndef \"Z\" {}\n")?;
        let root = stage.root_layer().identifier().to_owned();
        let layers = stage.layer_count();
        stage.edit_layer(&root, |e| {
            let payloads = sdf::PayloadListOp::explicit([sdf::Payload {
                asset_path: "r.usda".into(),
                prim_path: sdf::path("/Z")?,
                ..Default::default()
            }]);
            e.data_mut().set_field(
                &sdf::path("/P")?,
                sdf::FieldKey::Payload.as_str(),
                vt::Value::PayloadListOp(payloads),
            );
            Ok(())
        })?;
        assert_eq!(stage.layer_count(), layers, "the new target loaded, the old one left");
        let held = stage.layer_identifiers();
        assert!(held.iter().any(|id| id.ends_with("r.usda")), "{held:?}");
        assert!(!held.iter().any(|id| id.ends_with("p.usda")), "{held:?}");
        Ok(())
    }

    /// A prim deleted through a layer handle frees its payload layer as the
    /// handle's edit ends.
    #[test]
    fn handle_delete_frees() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, _) = payload_pair(dir.path())?;
        let layers = stage.layer_count();
        stage.root_layer().edit(|e| {
            e.remove_spec(&sdf::path("/P")?)?;
            Ok(())
        })?;
        assert_eq!(stage.layer_count(), layers - 1);
        Ok(())
    }

    /// An explicit identity payload offset matches an omitted one, as in C++,
    /// so deleting `@content.usda@</Box> (offset = 0; scale = 1)` removes the
    /// payload a weaker layer added without an offset.
    #[test]
    fn payload_identity_offset() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write("content.usda", "#usda 1.0\ndef \"Box\" {\n    def \"Child\" {}\n}\n")?;
        write(
            "weak.usda",
            "#usda 1.0\ndef \"Root\" (\n    prepend payload = @content.usda@</Box>\n) {}\n",
        )?;
        write(
            "root.usda",
            "#usda 1.0\n(\n    subLayers = [@weak.usda@]\n)\nover \"Root\" (\n    delete payload = @content.usda@</Box> (offset = 0; scale = 1)\n) {}\n",
        )?;
        let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;

        assert!(stage.prim("/Root")?.is_defined()?);
        assert!(
            !stage.prim("/Root/Child")?.is_valid()?,
            "the deleted payload contributes nothing"
        );
        Ok(())
    }
}
