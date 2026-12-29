//! Payload loading: load and unload requests, load rules, and the walk
//! finding what can load.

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
            Some(requested),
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
            .install_load_rules(move |rules| rules.unload(path), Some(requested), self);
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
            Some(requested),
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
            .install_load_rules(|current| *current = rules, None, self);
    }

    /// Every active prim at or below `root` whose index composes a payload
    /// arc, loaded or not, sorted (C++ `UsdStage::FindLoadable`). A payload a
    /// reference brings in counts, though the prim's own `payload` field is
    /// empty.
    ///
    /// The walk reads the stage as it is composed, instance proxies
    /// included. A payload nested in one that is unloaded is not composed,
    /// so it is found once its ancestor loads. A prototype root is not
    /// independently loadable, and is never listed. A `root` that names no
    /// prim on the stage ([`prim`](Self::prim)) lists nothing.
    pub fn find_loadable(&self, root: impl sdf::IntoPath) -> Result<Vec<sdf::Path>> {
        let root = self.prim(root)?;
        if root.path().is_empty() {
            return Ok(Vec::new());
        }
        let root = root.path();
        let active =
            usd::PrimPredicate::new(usd::PrimStatus::ACTIVE, usd::PrimStatus::empty()).with_instance_proxies(true);
        let mut found = Vec::new();
        self.traverse_from(root, active, |path| {
            // A prototype root reads no opinions, so it answers `false`.
            if self.masked_opinions(path, |graph, cache| Ok(cache.index(graph, path)?.has_payloads()))? {
                found.push(path.clone());
            }
            Ok(())
        })?;
        found.sort();
        Ok(found)
    }

    /// Every prim currently included by the load rules — i.e. carrying a
    /// payload arc whose own rule currently resolves loaded (C++
    /// `UsdStage::GetLoadSet`), sorted. Unlike
    /// [`load_rules`](Self::load_rules), this reports the actual composed
    /// state, not the raw authored rules. Instance proxies that share a
    /// prototype's prim are named once, by the path of the index they read,
    /// as C++ names the payloads its cache includes.
    pub fn load_set(&self) -> Result<Vec<sdf::Path>> {
        let mut loaded = Vec::new();
        for path in self.find_loadable(sdf::Path::abs_root())? {
            let source = self.with_cache(|graph, cache| cache.source_index_path(graph, &path))?;
            if self.is_path_loaded(&source) {
                loaded.push(source);
            }
        }
        loaded.sort();
        loaded.dedup();
        Ok(loaded)
    }

    /// Reduces `path` to an absolute prim path (`prim_path` strips a property
    /// suffix and `strip_variant_selections` collapses any variant
    /// segment — [`pcp::LoadRules`]' table requires genuinely prim-only
    /// paths), then drops a path that climbs above the pseudo-root and one in
    /// the reserved `/__Prototype_N` namespace, where load rules are never
    /// consulted (see [`pcp::LoadRules`]'s instancing notes) — silently, where
    /// C++ reports a coding error before dropping it
    /// (`UsdStage::_IsValidForUnload`, which likewise rejects the relative path
    /// this absolutizes). The test is syntactic, so it does not depend on
    /// whether that prototype has been registered yet.
    ///
    /// A cheap early exit for `load`/`unload`/`load_and_unload` — the real
    /// enforcement of the same invariant lives in `IndexCache::set_load_rules`,
    /// the single choke point every mutation (including a caller-supplied
    /// [`set_load_rules`](Self::set_load_rules) table this normalization never
    /// sees) passes through.
    fn normalize_load_target(path: &sdf::Path) -> Option<sdf::Path> {
        let path = sdf::Path::abs_root().make_absolute(&path.prim_path().strip_variant_selections());
        (!path.is_empty() && !pcp::is_prototype_namespace(&path)).then_some(path)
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
    use std::collections::HashMap;
    use std::fs;
    use std::panic::{self, AssertUnwindSafe};
    use std::rc::Rc;
    use std::sync::atomic::Ordering;

    use crate::usd::sink::StageSink;
    use crate::usd::stage::tests::{
        Events, FLIPPED_ROOT, PAYLOAD_FILES, REFERENCED, TARGET, clip_x, counting_stage, define_raw, edit_layer, found,
        hooked_stage, identifier_by_leaf, layer_named, payload_fixture, payload_pair, payload_stage, record_named,
        record_resyncs, set_clip_x, set_hook,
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
        let root = "#usda 1.0\ndef \"P\" (references = @broken.usda@) {}\n";
        let files = [("broken.usda", "#usda 1.0\ndef Broken {{{ not valid\n")];
        let (stage, opens) = counting_stage(dir.path(), root, &files)?;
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

    /// `find_loadable` lists an unloaded payload without reading its layer,
    /// and leaves no work behind.
    #[test]
    fn walk_reads_nothing() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        let stage = Stage::builder().load(InitialLoadSet::LoadNone).open(&root)?;
        assert_eq!(stage.find_loadable("/")?, [sdf::path("/P")?]);
        assert!(!stage.cache().has_work());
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

    /// A read answers from the prim as it composes after an edit its load
    /// commits, also where the edit changes only what the prim's parent hands
    /// down, and the next delivery reports the prim.
    #[test]
    fn load_commit_reaches_child() -> Result<()> {
        let root = r#"#usda 1.0
def "E" (variants = { string v = "x" }) { over "D" {} }
def "B" (variants = { string v = "y" }) { over "D" {} }
def "P" (
    references = [</E>, </B>]
    variantSets = "v"
)
{
    def "C" {}
    def "D" { def "X" (specializes = </P/C>) {} }
    variantSet "v" = {
        "x" { over "C" { def "Ref" (references = @a.usda@</A>) {} } }
        "y" {}
    }
}
"#;
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), root, &[("a.usda", TARGET)], "a.usda")?;
        assert!(stage.prim("/P/D/X")?.is_valid()?);
        let layer = stage.root_layer();
        set_hook(move || {
            layer
                .edit(|e| e.remove_spec(&sdf::path("/E/D")?).map(drop))
                .expect("the layer is free");
        });
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), false))?;
        assert!(!stage.prim("/P/D/X/Ref/Inner")?.is_valid()?);
        stage.flush()?;
        let x = sdf::path("/P/D/X")?;
        let events = events.borrow();
        assert!(events.iter().any(|(_, resynced)| resynced.contains(&x)), "{events:?}");
        Ok(())
    }

    /// A read answers from the prim as it composes once an edit its load
    /// commits has another prim open the asset the prim failed to load.
    #[test]
    fn load_commit_repairs_answer() -> Result<()> {
        let root = r#"#usda 1.0
def "P" {}
def "Q" (references = @./t.usda@</T>) {
    def "Trigger" (references = @a.usda@</A>) {}
}
"#;
        let dir = tempfile::tempdir()?;
        let files = [("a.usda", TARGET), ("t.usda", "not a layer")];
        let stage = hooked_stage(dir.path(), root, &files, "a.usda")?;
        assert!(stage.prim("/P")?.is_valid()? && stage.prim("/Q")?.is_valid()?);
        let repaired = "#usda 1.0\ndef \"T\" { def \"Trigger\" { def \"New\" {} } }\n";
        fs::write(dir.path().join("t.usda"), repaired)?;
        stage.define_prim("/Other")?;
        let layer = stage.root_layer();
        set_hook(move || reference_from_p(&layer, "./t.usda"));
        assert!(stage.prim("/Q/Trigger/New")?.is_valid()?);
        Ok(())
    }

    /// A read answers from a clip as it loads once an edit its load commits has
    /// a prim open the clip, which no prim but the clip's reported as broken.
    #[test]
    fn load_commit_repairs_clip() -> Result<()> {
        let root = r#"#usda 1.0
def "P" {}
def "Q" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./shot.usda@]
            string primPath = "/T"
            double2[] active = [(0, 0)]
        }
    }
)
{
    double y
    def "Trigger" (references = @a.usda@</A>) { double x }
}
"#;
        let dir = tempfile::tempdir()?;
        let files = [("a.usda", TARGET), ("shot.usda", "not a layer")];
        let stage = hooked_stage(dir.path(), root, &files, "a.usda")?;
        let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(stage.prim("/P")?.is_valid()? && read("/Q.y")?.is_none());
        let shot = "#usda 1.0\ndef \"T\" { def \"Trigger\" { double x.timeSamples = { 0: 7 } } }\n";
        fs::write(dir.path().join("shot.usda"), shot)?;
        stage.define_prim("/Other")?;
        let layer = stage.root_layer();
        set_hook(move || reference_from_p(&layer, "./shot.usda"));
        assert_eq!(read("/Q/Trigger.x")?, Some(7.0));
        Ok(())
    }

    /// A read answers from a repaired clip where an edit its load commits
    /// reaches the clip's set, composing its prim again or not.
    #[test]
    fn load_commit_retries_clip() -> Result<()> {
        let referrer = "def \"T\" (references = @a.usda@</A>) { double x }\n";
        let root = format!("{CLIP_ROOT}def \"P\" {{}}\n").replace("double x\n", &format!("double x\n    {referrer}"));
        let shot = "#usda 1.0\ndef \"A\" { double x\n def \"T\" { double x.timeSamples = { 0: 7 } } }\n";
        for recompose in [true, false] {
            let dir = tempfile::tempdir()?;
            let files = [
                ("a.usda", TARGET),
                ("shot.usda", "not a layer"),
                ("weak.usda", "#usda 1.0\n"),
            ];
            let stage = hooked_stage(dir.path(), &root, &files, "a.usda")?;
            let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
            assert!(!matches!(read("/A.x"), Ok(Some(_))));
            fs::write(dir.path().join("shot.usda"), shot)?;
            define_raw(&stage.root_layer(), "/Other");
            stage.flush()?;
            let layer = stage.root_layer();
            set_hook(move || {
                let edited = layer.edit(|e| {
                    if recompose {
                        let references = sdf::ReferenceListOp::explicit([sdf::Reference {
                            prim_path: sdf::path("/P")?,
                            ..Default::default()
                        }]);
                        e.data_mut()
                            .set_field(&sdf::path("/A")?, "references", references.into());
                    } else {
                        let value = vt::Value::String("v".into());
                        e.set_expression_variables(HashMap::from([("V".to_string(), value)]))?;
                    }
                    Ok(())
                });
                edited.expect("the layer is free");
            });
            assert_eq!(read("/A/T.x")?, Some(7.0), "{recompose}");
        }
        Ok(())
    }

    /// References `/T` of `asset` from `/P` of `layer`.
    fn reference_from_p(layer: &sdf::LayerHandle, asset: &str) {
        let edited = layer.edit(|e| {
            let reference = sdf::Reference {
                asset_path: asset.into(),
                prim_path: sdf::path("/T")?,
                ..Default::default()
            };
            let references = sdf::ReferenceListOp::explicit([reference]);
            e.data_mut()
                .set_field(&sdf::path("/P")?, "references", references.into());
            Ok(())
        });
        edited.expect("the layer is free");
    }

    /// A clip is tried once after an edit, also where a prim's reference to it
    /// has it tried.
    #[test]
    fn clip_retry_is_shared() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = format!("{CLIP_ROOT}def \"R\" (references = @./shot.usda@</A>) {{}}\n");
        let files = [("weak.usda", "#usda 1.0\n"), ("shot.usda", "not a layer")];
        let (stage, opens) = counting_stage(dir.path(), &root, &files)?;
        assert!(!matches!(clip_x(&stage), Ok(Some(_))) && stage.prim("/R")?.is_valid()?);
        let before = opens.load(Ordering::Relaxed);
        stage.prim("/R")?.set_instanceable(true)?;
        assert!(stage.prim("/R")?.is_valid()?);
        let tried = opens.load(Ordering::Relaxed);
        assert_eq!(tried, before + 1, "the reference tries the asset");
        assert!(!matches!(clip_x(&stage), Ok(Some(_))));
        assert_eq!(opens.load(Ordering::Relaxed), tried);
        Ok(())
    }

    /// An edit settles where the clips of the prim it composes again name the
    /// asset the prim fails to load.
    #[test]
    fn edit_settles_failed_clip() -> Result<()> {
        let set = clip_set("@./shot.usda@", "");
        let root = format!("#usda 1.0\ndef \"P\" (references = @./shot.usda@</A>\n{set}) {{ double x }}\n");
        for file in [None, Some("not a layer")] {
            let dir = tempfile::tempdir()?;
            if let Some(text) = file {
                fs::write(dir.path().join("shot.usda"), text)?;
            }
            fs::write(dir.path().join("root.usda"), &root)?;
            let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
            assert!(
                stage
                    .attribute("/P.x")?
                    .get_at::<vt::Value>(usd::TimeCode::from(0.0))
                    .is_ok_and(|value| value.is_none())
            );
            stage.prim("/P")?.set_instanceable(true)?;
            assert!(!stage.cache().has_work(), "{file:?}");
        }
        Ok(())
    }

    /// The source instance of a prototype gains a reference to an asset that
    /// failed to load and is there since: the edit opens it, and the other prim
    /// that failed to load it composes again.
    #[test]
    fn edit_retries_for_instance() -> Result<()> {
        let root = r#"#usda 1.0
def "Lib" { def "C" {} }
def "I" (instanceable = true references = </Lib>) {}
def "J" (instanceable = true references = </Lib>) {}
def "Q" (references = @./extra.usda@</X>) {}
"#;
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), root, &[], "a.usda")?;
        for prim in ["/I/C", "/J/C", "/Q"] {
            assert!(stage.prim(prim)?.is_valid()?);
        }
        let _sink = stage.add_sink(usd::ObjectsSink(|_: &Stage, _: &usd::ObjectsChanged<'_>| {}))?;
        fs::write(
            dir.path().join("extra.usda"),
            "#usda 1.0\ndef \"X\" { def \"Extra\" {} }\n",
        )?;
        stage.prim("/I")?.references().add(sdf::Reference {
            asset_path: "./extra.usda".to_owned(),
            prim_path: sdf::path("/X")?,
            ..Default::default()
        })?;
        assert!(!stage.cache().has_work());
        for prim in ["/I/Extra", "/I/C", "/J/C", "/Q/Extra"] {
            assert!(stage.prim(prim)?.is_valid()?, "{prim}");
        }
        assert!(!stage.prim("/J/Extra")?.is_valid()?);
        Ok(())
    }

    /// An edit that replaces the only instance of a prototype keeps the
    /// prototype's path, also where the new instance, or another prim it
    /// composes again, waits for a load that failed before.
    #[test]
    fn edit_retry_keeps_prototype() -> Result<()> {
        for arcs in ["</Lib>", "[</Lib>, @bad.usda@</X>]"] {
            let root = format!(
                r#"#usda 1.0
def "Lib" {{ def "C" {{}} }}
def "A" (instanceable = true references = {arcs}) {{}}
def "X" (references = @bad.usda@</X>) {{}}
def "F" {{}}
"#
            );
            replace_instance(&root, arcs)?;
        }
        Ok(())
    }

    /// Removes `/A` of `root` and gives `/Z` its references, `/F` one to
    /// `bad.usda`, in one edit, and checks that `/Z` takes the prototype.
    fn replace_instance(root: &str, arcs: &str) -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), root, &[("bad.usda", "not a layer")], "a.usda")?;
        for prim in ["/A/C", "/X", "/F"] {
            assert!(stage.prim(prim)?.is_valid()?);
        }
        let prototype = stage.prim("/A")?.prototype()?.expect("an instance");
        struct All;
        impl usd::StageSink for All {
            fn interests(&self) -> usd::Interests {
                usd::Interests::all()
            }
        }
        let _sink = stage.add_sink(All)?;
        stage.edit_layer(stage.root_layer().identifier(), |e| {
            let shared = e.data_mut().field(&sdf::path("/A")?, "references")?.into_owned();
            e.remove_spec(&sdf::path("/A")?)?;
            let bad = sdf::Reference {
                asset_path: "bad.usda".to_owned(),
                prim_path: sdf::path("/X")?,
                ..Default::default()
            };
            sdf::PrimSpec::new(e.data_mut(), "/Z", sdf::Specifier::Def, "")?;
            let bad = vt::Value::ReferenceListOp(sdf::ListOp::explicit([bad]));
            for (prim, references) in [("/Z", shared), ("/F", bad)] {
                e.data_mut().set_field(&sdf::path(prim)?, "references", references);
            }
            e.data_mut()
                .set_field(&sdf::path("/Z")?, "instanceable", vt::Value::Bool(true));
            Ok(())
        })?;
        let kept = stage.prim("/Z")?.prototype()?.expect("an instance");
        assert_eq!(kept, prototype, "{arcs}");
        Ok(())
    }

    /// Has each run of the hook define a prim in `layer`, make the edit
    /// `then` of it, and count the run in `opens`.
    fn edit_each_open(layer: sdf::LayerHandle, opens: Rc<Cell<usize>>, then: fn(&sdf::LayerHandle, usize)) {
        set_hook(move || {
            opens.set(opens.get() + 1);
            assert!(opens.get() < 10, "the asset is opened without end");
            define_raw(&layer, &format!("/Log{}", opens.get()));
            then(&layer, opens.get());
            edit_each_open(layer, opens, then);
        });
    }

    /// An edit that opens an asset which keeps failing ends, also where every
    /// open commits an edit of its own, and where a sublayer entry that edit
    /// has the stage reconsider names the asset too.
    #[test]
    fn edit_retries_once() -> Result<()> {
        for sublayers in ["", "(subLayers = [@bad.usda@])\n"] {
            let root = format!("#usda 1.0\n{sublayers}def \"P\" (references = @bad.usda@</X>) {{}}\n");
            let dir = tempfile::tempdir()?;
            let stage = hooked_stage(dir.path(), &root, &[("bad.usda", "not a layer")], "bad.usda")?;
            assert!(stage.prim("/P")?.is_valid()?);
            let opens = Rc::new(Cell::new(0));
            edit_each_open(stage.root_layer(), Rc::clone(&opens), |layer, count| {
                let variables = HashMap::from([("COUNT".to_owned(), vt::Value::String(count.to_string()))]);
                let edited = layer.edit(|e| e.set_expression_variables(variables));
                edited.expect("the layer is free");
            });
            stage.prim("/P")?.set_instanceable(true)?;
            assert_eq!(opens.get(), 1, "{sublayers}");
            assert!(!stage.cache().has_work() && stage.prim("/Log1")?.is_valid()?);
        }
        Ok(())
    }

    /// A layer over `weak.usda` whose `/A` has a clip set on `shot.usda`, its
    /// manifest too.
    const CLIP_ROOT: &str = r#"#usda 1.0
(
    subLayers = [@./weak.usda@]
)
def "A" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@./shot.usda@]
            asset manifestAssetPath = @./shot.usda@
            string primPath = "/A"
            double2[] active = [(0, 0)]
        }
    }
)
{
    double x
}
"#;

    /// [`CLIP_ROOT`] with a `/B` whose clip set is that of `/A`.
    fn twin_clip_root() -> String {
        let prim = &CLIP_ROOT[CLIP_ROOT.find("def").expect("a prim")..];
        format!("{CLIP_ROOT}{}", prim.replace("def \"A\"", "def \"B\""))
    }

    /// Checks that notices named `/A` and `/B` as resynced and no path as
    /// changed alone, given what `record_named` recorded.
    fn assert_twins_resynced([resynced, changed]: &[Vec<sdf::Path>; 2]) {
        for prim in ["/A", "/B"] {
            assert!(resynced.iter().any(|path| path.as_str() == prim), "{resynced:?}");
        }
        assert!(changed.is_empty(), "{changed:?}");
    }

    /// The metadata of a prim whose clip set reads `/A` of `asset`, an asset
    /// path with its delimiters, and has the lines `more`.
    fn clip_set(asset: &str, more: &str) -> String {
        format!(
            "clips = {{ dictionary default = {{\nasset[] assetPaths = [{asset}]\nstring primPath = \"/A\"\n\
             double2[] active = [(0, 0)]\n{more}\n}} }}"
        )
    }

    /// The clip a clip set reads by the variable `V`.
    const CLIP_OF_V: &str = "@`\"./${V}.usda\"`@";

    /// A clip layer whose `/A.x` is 7.
    const SHOT: &str = "#usda 1.0\ndef \"A\" { double x.timeSamples = { 0: 7 } }\n";

    /// The first read after an edit tries a clip that failed to load once more,
    /// whatever the edit. A prim that opens the repaired asset gives the clip
    /// its values too.
    #[test]
    fn failed_clip_retries() -> Result<()> {
        let root = format!(
            "#usda 1.0\ndef \"Anim\" ({}) {{ double x }}\ndef \"R\" (references = @./shot.usda@</A>) {{}}\n",
            clip_set("@./shot.usda@", "")
        );
        for (file, prim) in [
            (None, "/R"),
            (Some("not a layer"), "/R"),
            (Some("not a layer"), "/Anim"),
        ] {
            let dir = tempfile::tempdir()?;
            if let Some(text) = file {
                fs::write(dir.path().join("shot.usda"), text)?;
            }
            let (stage, opens) = counting_stage(dir.path(), &root, &[])?;
            let read = || stage.attribute("/Anim.x")?.get_at::<f64>(usd::TimeCode::from(0.0));
            assert!(stage.prim("/R")?.is_valid()?);
            assert!(!matches!(read(), Ok(Some(_))));
            let tried = opens.load(Ordering::Relaxed);
            stage.define_prim("/Q")?;
            assert_eq!(opens.load(Ordering::Relaxed), tried, "the edit opens nothing itself");
            let retries = usize::from(file.is_some());
            for _ in 0..2 {
                assert!(!matches!(read(), Ok(Some(_))));
                assert_eq!(opens.load(Ordering::Relaxed), tried + retries, "{file:?} {prim}");
            }
            for _ in 0..2 {
                stage.mute_layer("other.usda");
                assert!(!matches!(read(), Ok(Some(_))));
                assert_eq!(opens.load(Ordering::Relaxed), tried + 2 * retries, "{file:?} {prim}");
            }

            fs::write(dir.path().join("shot.usda"), SHOT)?;
            stage.prim(prim)?.set_instanceable(true)?;
            assert_eq!(read()?, Some(7.0), "{file:?} {prim}");
        }
        Ok(())
    }

    /// A clip set whose anchor goes and comes back tries its failed clip again,
    /// and one that read a clip as missing hears that it cannot be read.
    #[test]
    fn failed_clip_returns() -> Result<()> {
        let set = clip_set("@./shot.usda@", "");
        let anim = format!("#usda 1.0\ndef \"Anim\" ({set}) {{ double x }}\n");
        let root = "#usda 1.0\n(\n    subLayers = [@./anim.usda@]\n)\ndef \"R\" (references = @./shot.usda@</A>) {}\n";
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("anim.usda"), anim)?;
        fs::write(dir.path().join("root.usda"), root)?;
        let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
        let read = || stage.attribute("/Anim.x")?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(stage.prim("/R")?.is_valid()? && read()?.is_none());

        fs::write(dir.path().join("shot.usda"), "not a layer")?;
        stage.prim("/R")?.set_instanceable(true)?;
        assert!(read()?.is_none());
        let unreadable =
            |error: &pcp::CompositionDiagnostic| matches!(error, pcp::CompositionDiagnostic::UnreadableClip { .. });
        assert!(stage.composition_errors().iter().any(unreadable));

        let layer = layer_named(&stage, "anim.usda");
        stage.mute_layer(layer.clone());
        assert!(!stage.prim("/Anim")?.is_valid()?);
        fs::write(dir.path().join("shot.usda"), SHOT)?;
        stage.unmute_layer(&layer);
        assert_eq!(read()?, Some(7.0));
        Ok(())
    }

    /// A clip set authored after its clip was repaired, which failed for
    /// another set, reads the clip.
    #[test]
    fn authored_clip_retries() -> Result<()> {
        let set = clip_set("@./shot.usda@", "");
        let root = format!("#usda 1.0\ndef \"A\" ({set}) {{ double x }}\ndef \"B\" {{ double x }}\n");
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), &root, &[("shot.usda", "not a layer")], "a.usda")?;
        let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(read("/A.x")?.is_none() && read("/B.x")?.is_none());
        fs::write(dir.path().join("shot.usda"), SHOT)?;
        stage.root_layer().edit(|e| {
            let clips = e.data_mut().field(&sdf::path("/A")?, "clips")?.into_owned();
            e.data_mut().set_field(&sdf::path("/B")?, "clips", clips);
            Ok(())
        })?;
        assert_eq!(read("/B.x")?, Some(7.0));
        Ok(())
    }

    /// A question about a write tries a broken clip once after an edit, and
    /// never a broken target the prim reported, which stays as it is. One about
    /// a prim not composed yet tries its target, as a read does.
    #[test]
    fn standing_opens_once() -> Result<()> {
        let referrers =
            ["Q", "R"].map(|name| format!("def \"{name}\" (references = @./t.usda@</T>) {{ double x = 1 }}\n"));
        let root = format!("{CLIP_ROOT}{}", referrers.concat());
        let dir = tempfile::tempdir()?;
        let files = [
            ("weak.usda", "#usda 1.0\n"),
            ("shot.usda", "not a layer"),
            ("t.usda", "not a layer"),
        ];
        let (stage, opens) = counting_stage(dir.path(), &root, &files)?;
        let target = stage.edit_target_for_local_layer(&layer_named(&stage, "weak.usda"));
        stage.set_edit_target(target.expect("a local layer"))?;
        let clip = || stage.attribute("/A.x")?.shadowing_opinion_at(usd::TimeCode::from(0.0));
        let root_layer = stage.root_layer();
        assert!(!matches!(clip_x(&stage), Ok(Some(_))) && stage.prim("/Q")?.is_valid()?);

        let before = opens.load(Ordering::Relaxed);
        define_raw(&root_layer, "/Other");
        for _ in 0..2 {
            assert!(clip().is_err());
        }
        let tried = opens.load(Ordering::Relaxed);
        assert_eq!(tried, before + 1, "the edit has the clip tried once");

        fs::write(dir.path().join("t.usda"), "#usda 1.0\ndef \"T\" { def \"New\" {} }\n")?;
        define_raw(&root_layer, "/Another");
        assert!(stage.attribute("/Q.x")?.shadowing_opinion_at(None)?.is_some());
        assert_eq!(opens.load(Ordering::Relaxed), tried, "the prim reported its target");
        assert!(!stage.prim("/Q/New")?.is_valid()?);
        assert!(stage.attribute("/R.x")?.shadowing_opinion_at(None)?.is_some());
        assert_eq!(opens.load(Ordering::Relaxed), tried + 1);
        assert!(stage.prim("/Q/New")?.is_valid()?);
        Ok(())
    }

    /// A clip set that leaves a clip and returns to it reads what the clip came
    /// to declare meanwhile.
    #[test]
    fn returning_set_rereads_clip() -> Result<()> {
        let root = format!(
            "#usda 1.0\n(\nexpressionVariables = {{ string V = \"one\" }}\n)\ndef \"A\" ({}) {{ double x\ndouble y }}\n\
             def \"B\" ({}) {{ double x }}\n",
            clip_set(CLIP_OF_V, ""),
            clip_set("@./one.usda@", ""),
        );
        let dir = tempfile::tempdir()?;
        let files = [("one.usda", SHOT), ("two.usda", SHOT)];
        let stage = hooked_stage(dir.path(), &root, &files, "a.usda")?;
        let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(read("/A.x")? == Some(7.0) && read("/B.x")? == Some(7.0) && read("/A.y")?.is_none());
        let point = |to: &str| {
            let value = vt::Value::String(to.into());
            let variables = HashMap::from([("V".to_string(), value)]);
            stage.root_layer().edit(|e| e.set_expression_variables(variables))?;
            stage.flush()
        };
        point("two")?;
        stage.edit_layer(&layer_named(&stage, "one.usda"), |edit| {
            let attr = sdf::AttributeSpec::new(edit.data_mut(), "/A.y", "double", sdf::Variability::Varying, false)?;
            let path = attr.path().clone();
            let samples = vec![(0.0, vt::Value::Double(5.0))];
            edit.data_mut()
                .set_field(&path, "timeSamples", vt::Value::TimeSamples(samples));
            Ok(())
        })?;
        point("one")?;
        assert_eq!(read("/A.y")?, Some(5.0));
        Ok(())
    }

    /// An attribute query reads a clip repaired before an edit, or a manifest
    /// found since, as a read of the attribute does.
    #[test]
    fn query_retries_clip() -> Result<()> {
        for (manifest, file, shot) in [
            ("", "shot.usda", "not a layer"),
            ("asset manifestAssetPath = @./late.usda@", "late.usda", SHOT),
        ] {
            let set = clip_set("@./shot.usda@", manifest);
            let root = format!("#usda 1.0\n(\nsubLayers = [@./weak.usda@]\n)\ndef \"A\" ({set}) {{ double x }}\n");
            let weak = "#usda 1.0\nover \"A\" { double x.timeSamples = { 0: 1 } }\n";
            let dir = tempfile::tempdir()?;
            let files = [("weak.usda", weak), ("shot.usda", shot)];
            let stage = hooked_stage(dir.path(), &root, &files, "a.usda")?;
            let query = usd::AttributeQuery::new(&stage.attribute("/A.x")?);
            let read = || query.get_at::<f64>(usd::TimeCode::from(0.0));
            assert_eq!(read()?, Some(1.0), "{file}");
            fs::write(dir.path().join(file), SHOT)?;
            if file == "shot.usda" {
                define_raw(&stage.root_layer(), "/Other");
            }
            assert_eq!(read()?, Some(7.0), "{file}");
            assert_eq!(clip_x(&stage)?, Some(7.0), "{file}");
        }
        Ok(())
    }

    /// A read answers from a repaired clip where only a weaker anchor's set was
    /// never read before.
    #[test]
    fn weaker_set_keeps_answer() -> Result<()> {
        let child = "double x\n    def \"T\" { double x }\n";
        let root = CLIP_ROOT.replace("double x\n", child);
        let weak = "#usda 1.0\nover \"A\" { over \"T\" (clips = { dictionary default = {\nasset[] assetPaths = \
                    [@./shot.usda@]\nstring primPath = \"/A/T\"\n} }) {} }\n";
        let dir = tempfile::tempdir()?;
        let files = [("shot.usda", "not a layer"), ("weak.usda", weak)];
        let stage = hooked_stage(dir.path(), &root, &files, "a.usda")?;
        let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(!matches!(read("/A.x"), Ok(Some(_))));
        let shot = "#usda 1.0\ndef \"A\" { double x\n def \"T\" { double x.timeSamples = { 0: 7 } } }\n";
        fs::write(dir.path().join("shot.usda"), shot)?;
        define_raw(&stage.root_layer(), "/Other");
        assert_eq!(read("/A/T.x")?, Some(7.0));
        Ok(())
    }

    /// A read ends where each open of its broken clip commits an edit.
    #[test]
    fn failing_clip_commits() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let files = [("shot.usda", "not a layer"), ("weak.usda", "#usda 1.0\n")];
        let stage = hooked_stage(dir.path(), CLIP_ROOT, &files, "shot.usda")?;
        let opened = Rc::new(Cell::new(0));
        edit_each_open(stage.root_layer(), Rc::clone(&opened), |_, _| {});
        for tries in 1..3 {
            for _ in 0..2 {
                assert!(!matches!(clip_x(&stage), Ok(Some(_))));
            }
            assert_eq!(opened.get(), tries);
            define_raw(&stage.root_layer(), &format!("/Edit{tries}"));
        }
        Ok(())
    }

    /// A clip repaired before an unrelated edit has every prim that read it
    /// named once a read opens it.
    #[test]
    fn repaired_clip_names_readers() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let files = [("shot.usda", "not a layer"), ("weak.usda", "#usda 1.0\n")];
        let stage = hooked_stage(dir.path(), &twin_clip_root(), &files, "a.usda")?;
        let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(!matches!(read("/A.x"), Ok(Some(_))) && !matches!(read("/B.x"), Ok(Some(_))));
        fs::write(dir.path().join("shot.usda"), SHOT)?;
        define_raw(&stage.root_layer(), "/Other");
        stage.flush()?;
        let (named, _sink) = record_named(&stage);
        assert_eq!(read("/A.x")?, Some(7.0));
        stage.flush()?;
        assert_twins_resynced(&named.borrow());
        assert_eq!(read("/B.x")?, Some(7.0));
        Ok(())
    }

    /// An edit that a read's load commits points a clip set elsewhere, and a
    /// later edit of the clip it names now is heard for its prim.
    #[test]
    fn load_commit_moves_clip() -> Result<()> {
        let set = |asset: &str| clip_set(asset, &format!("asset manifestAssetPath = {asset}"));
        let root = format!(
            "#usda 1.0\n(\nexpressionVariables = {{ string V = \"one\" }}\n)\ndef \"A\" ({}) {{ double x }}\ndef \"B\" \
             ({}) {{ double x }}\ndef \"R\" (references = @a.usda@</A>) {{}}\n",
            set(CLIP_OF_V),
            set("@./two.usda@"),
        );
        let dir = tempfile::tempdir()?;
        let files = [("a.usda", TARGET), ("one.usda", SHOT), ("two.usda", SHOT)];
        let stage = hooked_stage(dir.path(), &root, &files, "a.usda")?;
        let read = |attr: &str| stage.attribute(attr)?.get_at::<f64>(usd::TimeCode::from(0.0));
        assert!(read("/A.x")? == Some(7.0) && read("/B.x")? == Some(7.0));
        let layer = stage.root_layer();
        set_hook(move || {
            let value = vt::Value::String("two".into());
            let edited = layer.edit(|e| e.set_expression_variables(HashMap::from([("V".to_string(), value)])));
            edited.expect("the layer is free");
        });
        assert!(stage.prim("/R")?.is_valid()?);
        let (named, _sink) = record_named(&stage);
        stage.edit_layer(&layer_named(&stage, "two.usda"), |edit| {
            let samples = vec![(0.0, vt::Value::Double(9.0))];
            edit.data_mut()
                .set_field(&sdf::path("/A.x")?, "timeSamples", vt::Value::TimeSamples(samples));
            Ok(())
        })?;
        assert_twins_resynced(&named.borrow());
        assert_eq!(read("/A.x")?, Some(9.0));
        Ok(())
    }

    /// A question about a write reads a repaired clip as a read does, where the
    /// clip failed for a set of another prim.
    #[test]
    fn standing_reads_new_set() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let files = [("shot.usda", "not a layer"), ("weak.usda", "#usda 1.0\n")];
        let stage = hooked_stage(dir.path(), &twin_clip_root(), &files, "a.usda")?;
        let target = stage.edit_target_for_local_layer(&layer_named(&stage, "weak.usda"));
        stage.set_edit_target(target.expect("a local layer"))?;
        let time = usd::TimeCode::from(0.0);
        assert!(!matches!(stage.attribute("/A.x")?.get_at::<f64>(time), Ok(Some(_))));
        fs::write(dir.path().join("shot.usda"), SHOT)?;
        define_raw(&stage.root_layer(), "/Other");
        let site = stage.attribute("/B.x")?.shadowing_opinion_at(time)?;
        assert_eq!(site.expect("the clip is stronger").path, sdf::path("/B.x")?);
        Ok(())
    }

    /// An edit settles whole where it retires the prototype of an instance that
    /// only what its parent hands down changes.
    #[test]
    fn edit_settles_retired_child() -> Result<()> {
        let root = r#"#usda 1.0
def "E" (variants = { string v = "x" }) {}
def "B" (variants = { string v = "y" }) { over "D" {} }
def "P" (
    references = [</E>, </B>]
    variantSets = "v"
)
{
    def "C" {}
    def "D" { def "X" (instanceable = true specializes = </P/C>) {} }
    variantSet "v" = {
        "x" { over "C" { def "K" { def "L" {} } } }
        "y" { over "C" { def "K" { def "M" {} } } }
    }
}
"#;
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), root, &[], "a.usda")?;
        assert!(stage.prim("/P/D/X/K/M")?.is_valid()?);
        stage.edit(|edit| edit.override_prim("/E/D").map(drop))?;
        assert!(!stage.cache().has_work());
        assert!(stage.prim("/P/D/X/K/L")?.is_valid()?);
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

    /// `find_loadable` reads only what the stage composes: it lists an
    /// unloaded payload without loading it, so the instance inside registers
    /// no prototype, and no notice names one.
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
        assert!(!stage.prim("/W")?.is_loaded()?);
        Ok(())
    }

    /// A root with `/A`, an instance of [`PAYLOAD_FILES`]' `lib.usda`, beside
    /// `/W`, whose payload `w.usda` holds an instance of the same prototype.
    const SHARED_ROOT: &str = "#usda 1.0\ndef \"A\" (\n    instanceable = true\n    references = @lib.usda@</P>\n) {}\ndef \"W\" (payload = @w.usda@) {}\n";

    /// `find_loadable` reads the stage as any read does: the prototype of
    /// an instance its walk enters is named discovered, once, and a second
    /// walk names nothing.
    #[test]
    fn find_loadable_discovers() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), SHARED_ROOT)?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        assert_eq!(stage.find_loadable("/")?, [sdf::path("/W")?]);
        stage.flush()?;
        let prototype = stage.prim("/A")?.prototype()?.expect("/A is an instance");
        assert_eq!(*events.borrow(), [("discovered", vec![prototype])]);
        events.borrow_mut().clear();
        stage.find_loadable("/")?;
        stage.flush()?;
        assert!(events.borrow().is_empty(), "{:?}", events.borrow());
        Ok(())
    }

    /// One notice a [`Ledger`] heard: its cause, and each prototype root it
    /// named discovered or resynced, with whether the stage held that root as
    /// the notice was delivered.
    #[derive(Debug)]
    struct Told {
        cause: String,
        named: Vec<(sdf::Path, bool)>,
    }

    /// A complete listener recording every prototype root each notice names.
    struct Ledger(Rc<RefCell<Vec<Told>>>);

    impl StageSink for Ledger {
        fn interests(&self) -> usd::Interests {
            usd::Interests::all()
        }
        fn objects_changed(&self, stage: &Stage, change: &usd::ObjectsChanged<'_>) {
            let cache = stage.composition.settled_cache();
            let mut roots: Vec<sdf::Path> = (change.discovered.iter().chain(change.resynced))
                .filter(|path| pcp::is_prototype_root(path))
                .cloned()
                .collect();
            // A resynced `/` names every root, those told before and those
            // the stage holds.
            if change.resynced.first().is_some_and(sdf::Path::is_abs_root) {
                let told = self.0.borrow();
                roots.extend(
                    told.iter()
                        .flat_map(|told| told.named.iter().map(|(root, _)| root.clone())),
                );
                roots.extend(cache.prototypes().iter().cloned());
                roots.sort();
                roots.dedup();
            }
            if roots.is_empty() {
                return;
            }
            let named = (roots.into_iter())
                .map(|root| {
                    let held = cache.is_prototype(&root);
                    (root, held)
                })
                .collect();
            self.0.borrow_mut().push(Told {
                cause: format!("{:?}", change.cause),
                named,
            });
        }
    }

    /// What breaks the notice invariant over `heard` against `now`, the
    /// prototype roots the stage holds: a root whose last naming found it
    /// held and that is gone, or found it gone and that is back (stale); a
    /// root no naming found held (phantom); and a held root no notice named
    /// (missed).
    fn broken(heard: &[Told], now: &[sdf::Path]) -> Vec<String> {
        let mut last: HashMap<&sdf::Path, (bool, &str)> = HashMap::new();
        let mut ever: HashMap<&sdf::Path, bool> = HashMap::new();
        for told in heard {
            for (root, held) in &told.named {
                last.insert(root, (*held, &told.cause));
                *ever.entry(root).or_default() |= *held;
            }
        }
        let mut broken = Vec::new();
        for (root, (held, cause)) in &last {
            if *held != now.contains(root) {
                broken.push(format!("stale {root}: last named by {cause}, held={held}"));
            } else if !ever[root] {
                broken.push(format!("phantom {root}: last named by {cause}"));
            }
        }
        for root in now {
            if !last.contains_key(root) {
                broken.push(format!("missed {root}"));
            }
        }
        broken.sort();
        broken
    }

    /// Runs `ops` on a stage whose `/A` and whose payload `/W` share a
    /// prototype that nests an instance, everything loaded when `load_all`,
    /// under a [`Ledger`] installed before anything composes, and returns
    /// what breaks the notice invariant once flushed, and again once
    /// `Stage::prototypes` registered every prototype. Each character is a
    /// step: `r` reads `/A`'s prototype, `h` runs `find_loadable` from inside
    /// an edit holding the store, `f` runs `find_loadable`, `F` flushes, and
    /// `u` and `l` unload and load `/W`.
    fn nested_ops(load_all: bool, ops: &str) -> Result<Vec<String>> {
        let dir = tempfile::tempdir()?;
        let stage = payload_stage(dir.path(), SHARED_ROOT)?;
        fs::write(
            dir.path().join("lib.usda"),
            "#usda 1.0\ndef \"P\"\n{\n    def \"Body\" {}\n    def \"N\" (\n        instanceable = true\n        references = </Q>\n    ) {}\n}\ndef \"Q\"\n{\n    def \"Leg\" {}\n}\n",
        )?;
        if load_all {
            stage.load("/", LoadPolicy::WithDescendants)?;
        }
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Ledger(Rc::clone(&heard)))?;
        for op in ops.chars() {
            match op {
                'r' => {
                    stage.prim("/A")?.prototype()?;
                }
                'h' => {
                    let inner = stage.clone();
                    stage.root_layer().edit(move |_| {
                        assert!(inner.find_loadable("/").is_err(), "the store is held");
                        Ok(())
                    })?;
                }
                'f' => {
                    stage.find_loadable("/")?;
                }
                'F' => stage.flush()?,
                'u' => stage.unload("/W")?,
                'l' => stage.load("/W", LoadPolicy::WithDescendants)?,
                _ => panic!("unknown step {op}"),
            }
        }
        stage.flush()?;
        let mut breaks = broken(&heard.borrow(), &stage.cache().prototypes());
        // Every step sequence runs over the nested prototype it is about.
        let prototypes = stage.prototypes()?;
        let cache = stage.cache();
        let nested = (prototypes.iter()).any(|inner| {
            (cache.instances_of(inner).iter())
                .any(|instance| pcp::is_prototype_namespace(instance) && instance.name() == Some("N"))
        });
        drop(cache);
        assert!(nested, "a prototype registers the nested instance N: {prototypes:?}");
        stage.flush()?;
        let after = broken(&heard.borrow(), &stage.cache().prototypes());
        breaks.extend(after.into_iter().map(|b| format!("{b} (after prototypes)")));
        Ok(breaks)
    }

    /// Every prototype root a sink is told of across `find_loadable` walks,
    /// loads, unloads and reads, with a prototype nested in a shared one,
    /// still exists or a later notice names it again, and none goes
    /// unnamed: with nothing loaded, and with everything loaded but `/W`.
    #[test]
    fn nested_find_loadable() -> Result<()> {
        let none = [
            "rfF", "hrfF", "rhfF", "rhrfF", "rFhrfF", "rFhFfF", "rFfFhrfF", "hFfF", "lfF", "lFufF", "ulfF", "lFhF",
            "lFhrF", "lFhfF", "lFhuF", "rFlFhuF", "lFhuFlF", "rFlhurfF",
        ];
        let all = [
            "urfF",
            "uhrfF",
            "urhfF",
            "urhrfF",
            "uhrhrfF",
            "urFhrfF",
            "urFhFfF",
            "urFlhurfF",
        ];
        let cases = (none.iter().map(|ops| (false, *ops))).chain(all.iter().map(|ops| (true, *ops)));
        let mut failures = Vec::new();
        for (load_all, ops) in cases {
            let broken = nested_ops(load_all, ops)?;
            if !broken.is_empty() {
                failures.push(format!("load_all={load_all} ops={ops}: {broken:?}"));
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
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

    /// A path that climbs above the pseudo-root sets no load rule.
    #[test]
    fn climbing_path_ignored() -> Result<()> {
        let stage = Stage::builder().in_memory("root.usda")?;
        let rules = stage.load_rules();
        stage.unload("../B")?;
        assert_eq!(stage.load_rules(), rules);
        stage.load("../B", LoadPolicy::WithDescendants)?;
        assert_eq!(stage.load_rules(), rules);
        Ok(())
    }
}
