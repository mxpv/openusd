//! The stage's layers: queries over the layer stack, sublayer edits, and
//! batched edits across layers.

use std::iter;

use crate::{Result, ar, pcp, sdf};

use super::{Stage, StageAuthoringError};

impl Stage {
    /// Returns the number of layers the stage holds (including session layers).
    ///
    /// Layers behind references and payloads load on demand as composition
    /// reaches their arcs, and value-clip layers as a value read reaches them,
    /// so this is the count loaded by the queries performed so far, less the
    /// layers an edit, an [`unload`](Self::unload) or another load-rules
    /// change freed, mirroring C++ `UsdStage::GetUsedLayers` (which counts
    /// clip layers by default). The root layer stack is always fully loaded.
    pub fn layer_count(&self) -> usize {
        self.layers().len()
    }

    /// Returns `true` when the composition cache currently holds a prim
    /// index at `path`, for callers that want to observe cache occupancy. To
    /// tell whether an edit built it again, compare
    /// [`index_revision`](Self::index_revision).
    pub fn is_indexed(&self, path: &sdf::Path) -> bool {
        self.cache().is_indexed(path)
    }

    /// The revision of the prim index cached at `path`, or `None` when none
    /// is: a number that changes whenever the index is built again. Useful
    /// for verifying surgical invalidation, since a prim an edit invalidates
    /// is composed again before the edit returns, or retired (`None`) when it
    /// no longer exists, unless its settling failed or an edit of the stage's
    /// layers held the layers.
    pub fn index_revision(&self, path: &sdf::Path) -> Option<u64> {
        self.cache().built_revision(path).map(pcp::PrimRevision::get)
    }

    /// Total number of cached prim indices.
    pub fn indexed_count(&self) -> usize {
        self.cache().indexed_count()
    }

    /// How much composition-graph data the stage holds and how much composing
    /// it copied.
    pub fn graph_stats(&self) -> pcp::GraphStats {
        self.cache().graph_stats()
    }

    /// What composing the stage and settling its edits have cost so far. The
    /// read settles queued edits first, and counts what that costs.
    pub fn tally(&self) -> pcp::Tally {
        self.cache().tally()
    }

    /// Returns the identifiers of the layers currently loaded by the stage.
    /// Layers in the session and root layer stack appear first, in strength
    /// order, with each layer listed once. The remaining layers follow in
    /// lexicographic identifier order.
    ///
    /// Reference, payload and value-clip layers load on demand, so this lists
    /// the layers reached by the queries performed so far, less those an
    /// edit or a load-rules change freed (C++ `UsdStage::GetUsedLayers`).
    /// Traverse the stage to force every reachable layer to load.
    pub fn layer_identifiers(&self) -> Vec<String> {
        self.layers().identifiers()
    }

    /// The layers the stage uses, in
    /// [`layer_identifiers`](Self::layer_identifiers) order (C++
    /// `UsdStage::GetUsedLayers`): every composed layer stack's members and
    /// the layers held for value clips. A layer the stage keeps only for its
    /// unsaved edits or its undo history is not among them. Each is listed
    /// once, two sharing an identifier included.
    pub fn used_layers(&self) -> Vec<sdf::LayerHandle> {
        let layers = self.layers();
        let used = layers.used_layers();
        layers
            .listed_ids()
            .into_iter()
            .filter(|id| used.contains(id))
            .map(|id| layers.handle(id).clone())
            .collect()
    }

    /// Returns the identifiers of the stage's root layer stack — the session
    /// layers, the root layer, and its sublayers, in strength order. Mirrors
    /// C++ `UsdStage::GetLayerStack` (with `includeSessionLayers = true`).
    ///
    /// Unlike [`layer_identifiers`](Self::layer_identifiers), which lists the
    /// loaded layers including those reached across reference/payload arcs, this
    /// is only the local layer stack a top-level prim scans for direct opinions.
    pub fn layer_stack(&self) -> Vec<String> {
        self.layers().root_layer_stack_identifiers()
    }

    /// Returns `true` if the stage has a session layer.
    pub fn has_session_layer(&self) -> bool {
        self.session_layer.is_some()
    }

    /// A handle to the stage's root layer (C++ `UsdStage::GetRootLayer`). The
    /// root layer is fixed for the stage's lifetime, so this reads no composed
    /// state and leaves pending edits queued.
    ///
    /// Holding the handle stops no load, traversal or edit; see
    /// [`sdf::LayerHandle`] for how its reads and the spec handles it gives
    /// out borrow the layer.
    ///
    /// ```no_run
    /// # use openusd::usd;
    /// # fn f(stage: &usd::Stage) -> openusd::Result<()> {
    /// let root = stage.root_layer();
    /// let relocates = root.relocates()?;
    /// if let Some(world) = root.prim("/World")? {
    ///     let kind = world.kind()?;
    /// }
    ///
    /// // Several reads of one unchanged layer.
    /// let guard = root.try_borrow()?;
    /// let start = guard.start_time_code();
    /// let end = guard.end_time_code();
    /// # Ok(())
    /// # }
    /// ```
    pub fn root_layer(&self) -> sdf::LayerHandle {
        self.root_layer.clone()
    }

    /// Edit the stage's layer named `identifier` directly, as one atomic
    /// transaction (see [`sdf::Layer::edit`]), and integrate it into
    /// composition before returning. Returns whether the edit produced a
    /// composition change. An advanced escape hatch: prefer the stage's
    /// authoring methods, which route through the current
    /// [`EditTarget`](super::EditTarget).
    ///
    /// The edit authors at the layer's own paths. Edited through a non-local
    /// (referenced or payload) layer, it is flagged
    /// [`Provenance::DirectLayerEdit`](crate::usd::Provenance::DirectLayerEdit),
    /// and what it changed ([`ObjectsChanged`](crate::usd::ObjectsChanged))
    /// names the stage paths that compose what it authored. Returns
    /// [`StageAuthoringError::LayerNotFound`] if no such layer is in the stage.
    pub fn edit_layer(
        &self,
        identifier: &str,
        f: impl FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    ) -> Result<bool, StageAuthoringError> {
        self.batch_edit(&[identifier], |edits| {
            f(&mut edits[0]).map_err(StageAuthoringError::from)
        })
    }

    /// A handle to the stage's layer named `identifier`, or `None` if no such
    /// layer is in the stage. `identifier` is matched by canonical identifier,
    /// or by the real path the layer was read from. An edit through the handle
    /// is not attributed to the stage: the stage integrates it like any direct
    /// layer edit, flagged
    /// [`Provenance::DirectLayerEdit`](crate::usd::Provenance::DirectLayerEdit)
    /// on a non-local layer. The layer is read through live queries or a borrow
    /// (see [`root_layer`](Self::root_layer)).
    ///
    /// The root and session layers, fixed for the stage's lifetime, are found
    /// by their real path, or by their identifier where the registry holds
    /// them under it for the stage, without reading the layer graph. Any
    /// other lookup, another spelling of those two included, first applies
    /// the edits queued for composition. It fails with
    /// [`pcp::QueryError::Poisoned`] on a poisoned stage, and with
    /// [`sdf::LayerError::Busy`] where it cannot apply them: from inside an
    /// [`edit`](sdf::LayerHandle::edit) of a layer on the stage's
    /// registry while an earlier edit of them is still queued (the layer it
    /// names may be one that edit adds or removes), and from user code (a
    /// resolver, a file format) composition runs while the stage is
    /// part-composed.
    pub fn layer(&self, identifier: &str) -> Result<Option<sdf::LayerHandle>, pcp::QueryError> {
        // A root or session layer answers to its identifier where the stage
        // finds it by it. No other layer takes an anonymous one's; the store
        // tells for one read from a file, and the graph where the store
        // cannot.
        let named = |layer: &&sdf::LayerHandle| {
            layer.resolved_path() == Some(identifier)
                || layer.identifier() == identifier
                    && (layer.resolved_path().is_none()
                        || matches!(layer.found_by(identifier, ar::ResolverContext::empty()), Ok(Some(true))))
        };
        if let Some(layer) = iter::once(&self.root_layer).chain(&self.session_layer).find(named) {
            return Ok(Some(layer.clone()));
        }
        self.settle()?;
        let layers = self.composition.settled_graph();
        Ok(layers.id_of(identifier).map(|id| layers.handle(id).clone()))
    }

    /// Edit several of the stage's layers as one atomic transaction, then drive a
    /// single composition recompose — the public door for multi-layer authoring
    /// of a stage's layers.
    ///
    /// `layers` names the layers to edit by canonical identifier; `f` receives one
    /// [`LayerEdit`](sdf::LayerEdit) per name, in the same order, so `edits[i]`
    /// authors `layers[i]`. The batch is all-or-nothing: an authoring error from
    /// `f`, a [`sdf::LayerSink`] veto, or a panic rolls every layer back, leaving
    /// none partially applied; the layers commit together and the composed scene
    /// is coherent on return. Returns whether the batch produced a composition
    /// change.
    ///
    /// For a single layer, prefer the stage's typed authoring methods (which
    /// route through the current [`EditTarget`](super::EditTarget)) or
    /// [`edit_layer`](Self::edit_layer). Returns
    /// [`StageAuthoringError::LayerNotFound`] if a name is not in the stage and
    /// [`StageAuthoringError::DuplicateLayer`] if a name is repeated. On any
    /// error the stage is left untouched.
    pub fn batch_edit(
        &self,
        layers: &[&str],
        f: impl FnOnce(&mut [sdf::LayerEdit<'_>]) -> Result<(), StageAuthoringError>,
    ) -> Result<bool, StageAuthoringError> {
        self.settle()?;
        let mut ids = Vec::with_capacity(layers.len());
        {
            let graph = self.layers();
            for &identifier in layers {
                let id = graph
                    .id_of(identifier)
                    .ok_or_else(|| StageAuthoringError::LayerNotFound {
                        layer: identifier.to_string(),
                    })?;
                if ids.contains(&id) {
                    return Err(StageAuthoringError::DuplicateLayer {
                        layer: identifier.to_string(),
                    });
                }
                ids.push(id);
            }
        }
        self.author_layers_txn(&ids, None, true, |realized, edits| {
            // `edits[i]` authors `layers[i]` is this method's public contract, so
            // the realized ids must still line up with the requested ones.
            debug_assert_eq!(realized.len(), ids.len(), "batch_edit realized every layer");
            f(edits)
        })
    }

    /// The identifiers of the layers contributing to `parent`'s sublayer stack,
    /// in strength order (the parent first). Empty when `parent` is not in the
    /// stage. `parent` is matched by its canonical identifier.
    pub fn sub_layers(&self, parent: &str) -> Vec<String> {
        let graph = self.layers();
        let Some(parent_id) = graph.id_of(parent) else {
            return Vec::new();
        };
        graph.identifiers_of(graph.sublayer_stack(parent_id).iter().map(|&(id, _)| id))
    }

    /// A handle to the stage's strongest session layer, if one was provided
    /// (C++ `UsdStage::GetSessionLayer`). The layer is read through live
    /// queries or a borrow (see [`root_layer`](Self::root_layer)). The
    /// strongest session layer is fixed for the stage's lifetime, so this
    /// reads no composed state and leaves pending edits queued.
    pub fn session_layer(&self) -> Option<sdf::LayerHandle> {
        self.session_layer.clone()
    }

    /// Resolves a layer id — as carried by a composition
    /// [`Node`](pcp::Node) (`layer_id`, `layer_stack`) — to its identifier.
    /// Unlike [`Self::layer_stack`], this covers every loaded layer, including
    /// those reached across reference/payload arcs.
    pub fn layer_identifier(&self, id: pcp::LayerId) -> Option<String> {
        self.layers().try_identifier(id).map(str::to_string)
    }

    /// The raw `(layer id, sublayer offset)` members of `node`'s layer stack, in
    /// strength order (C++ `PcpNodeRef::GetLayerStack`'s layers and offsets). A
    /// composition [`Node`](pcp::Node) references its layer stack by handle and
    /// leaves the members to the cache, so this resolves them through the stage's
    /// layer graph for composition introspection. The offsets are the authored
    /// sublayer offsets; the arc time offset is read separately from the node's
    /// `map_to_root`. Returns `None` for a stale view — a node cloned out of an
    /// index the stage has since dropped, whose stack reclamation removed; a
    /// recomposition mints a successor under a fresh id, never the stale
    /// handle's.
    pub fn node_layer_stack(&self, node: pcp::Node<'_>) -> Option<Vec<(pcp::LayerId, sdf::LayerOffset)>> {
        self.layers().try_layer_stack(node.layer_stack_id()).map(<[_]>::to_vec)
    }

    /// Inserts `layer` as a sublayer of `parent` at `pos`. `parent` is matched
    /// by its canonical identifier.
    ///
    /// `parent`'s `subLayers` / `subLayerOffsets` metadata is the single source
    /// of truth: this authors `layer`'s identifier and `offset` there, then
    /// rebuilds the graph edges and invalidates composition through the same
    /// change pipeline an ordinary `subLayers` edit uses. The sublayer therefore
    /// persists on save.
    ///
    /// `layer` joins the stage under its own identifier, which must be the
    /// spelling the stage's resolver gives a layer of that name; an anonymous
    /// identifier always is. The stage's registry takes `layer`, as
    /// [`LayerRegistry::adopt`](sdf::LayerRegistry::adopt) does.
    ///
    /// Returns [`StageAuthoringError::LayerNotFound`] if `parent` is not in the
    /// stage, [`StageAuthoringError::Layer`] if `parent` is read-only, and
    /// [`StageAuthoringError::Registry`] with [`sdf::LayerError::Misnamed`]
    /// when the stage's resolver spells `layer`'s identifier another way, with
    /// [`sdf::LayerError::Duplicate`] when the registry already holds a layer
    /// with `layer`'s identifier or read from its file, or with
    /// [`sdf::LayerError::Busy`] when `parent` cannot be edited now (a
    /// [`LayerGuard`](sdf::LayerGuard) borrows it, or an edit of the
    /// registry's layers is in progress). In
    /// every case the graph is left untouched — `layer` only joins it once the
    /// parent edit succeeds, so a failed insert never leaves an orphan node —
    /// and `layer` is dropped.
    ///
    /// If `layer` authors its own `subLayers` naming layers not yet loaded,
    /// the recompose records them as sublayer demands and the load barrier
    /// opens them from disk, with one that fails to resolve surfacing as an
    /// [`UnresolvedSublayer`](pcp::CompositionDiagnostic::UnresolvedSublayer) diagnostic — the
    /// same treatment the root layer's sublayers get at open.
    pub fn insert_layer(
        &self,
        parent: &str,
        pos: usize,
        layer: sdf::Layer,
        offset: sdf::LayerOffset,
    ) -> Result<(), StageAuthoringError> {
        self.settle()?;
        let identifier = layer.identifier().to_string();
        // Author the parent's metadata first; the child node is added only after
        // this succeeds (the authored asset path is a plain string, so the node
        // need not exist yet — only the later rebuild's edge resolution needs it).
        let edited = {
            let layers = self.composition.authoring_graph();
            let parent_id = layers.id_of(parent).ok_or_else(|| StageAuthoringError::LayerNotFound {
                layer: parent.to_string(),
            })?;
            let adopted = layers.layer_registry().adopt(layer);
            let joined = match adopted {
                Ok(handle) => sdf::LoadedLayer::from(handle),
                Err(refused) => {
                    // The refused layer drops, running its sinks, once the
                    // borrow is released.
                    drop(layers);
                    return Err(refused.error.into());
                }
            };
            self.commit_layer(&layers, parent_id, None, None, |l| {
                l.pseudo_root_mut()
                    .map(|mut root| root.insert_sublayer(pos, identifier, offset))
                    .map_err(StageAuthoringError::from)
            })
            .map(|committed| (committed, joined))
        };
        // Add the child node only once the parent edit succeeded, so a failed
        // insert never leaves an orphan node. Interning subscribes
        // the stage's recorder, the same path opening a stage uses. It runs
        // before the parent's sinks hear of the edit. A sink that reads the
        // stage then composes the child given here, not a copy read from its
        // file.
        let edited = edited.map(|(committed, joined)| self.composition.join_edited(joined, committed, self));
        self.composition.end_edit(self);
        edited
    }

    /// Removes the sublayer `child` from `parent`'s `subLayers` and its aligned
    /// `subLayerOffsets` entry, then rebuilds the graph edges and invalidates
    /// composition through the change pipeline. `parent` is matched by its
    /// canonical identifier; `child` may be either a canonical identifier (as
    /// returned by [`sub_layers`](Self::sub_layers)) or the as-authored asset
    /// path — both are resolved to the same layer, and the authored `subLayers`
    /// entry pointing at that layer is the one removed, even when the entry is a
    /// relative path that differs from the canonical identifier.
    ///
    /// Returns `Ok(true)` if a sublayer was removed, `Ok(false)` if `child` is
    /// not a sublayer of `parent`, [`StageAuthoringError::LayerNotFound`] if
    /// `parent` is not in the stage, and [`StageAuthoringError::Layer`] if
    /// `parent` is read-only.
    pub fn remove_layer(&self, parent: &str, child: &str) -> Result<bool, StageAuthoringError> {
        self.settle()?;
        let edited = {
            let layers = self.composition.authoring_graph();
            let parent_id = layers.id_of(parent).ok_or_else(|| StageAuthoringError::LayerNotFound {
                layer: parent.to_string(),
            })?;
            // Resolve `child` to a layer id (an exact canonical identifier, or an
            // asset path authored relative to `parent`), then find the authored
            // `subLayers` entry that resolves to the same layer. An entry is
            // authored relative to `parent`, so anchoring it the way the load path
            // interned the sublayer makes the entry's canonical id comparable to
            // `child_id` even when the entry string differs from the canonical id.
            let authored = {
                let view = layers.view()?;
                view.find_relative(child, parent_id).and_then(|child_id| {
                    let subs = view.layer(parent_id).pseudo_root()?.sublayers()?;
                    subs.into_iter()
                        .find(|entry| view.find_relative(entry, parent_id) == Some(child_id))
                })
            };
            authored.map(|entry| {
                self.commit_layer(&layers, parent_id, None, None, move |l| {
                    l.pseudo_root_mut()
                        .map(|mut root| root.remove_sublayer(&entry))
                        .map(|_| ())
                        .map_err(StageAuthoringError::from)
                })
            })
        };
        // A removed entry changes `subLayers`, so a non-empty change set means a
        // sublayer was removed; no authored entry means nothing to remove.
        match edited {
            Some(edited) => {
                let edited = edited.map(|committed| self.composition.deliver(committed, self));
                self.composition.end_edit(self);
                edited
            }
            None => Ok(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::fs;
    use std::panic::{self, AssertUnwindSafe};
    use std::path::Path as FsPath;
    use std::rc::Rc;
    use std::sync::Mutex;

    use crate::sdf::usda;
    use crate::tf::par::tests::on_threads;
    use crate::usd::sink::{PendingChange, StageSink};
    #[cfg(debug_assertions)]
    use crate::usd::stage::tests::while_queued;
    use crate::usd::stage::tests::{
        MakeStage, edit_layer, identifier_by_leaf, in_memory_stage, large_layer, layer_named, opinion_layer, traversed,
        write_cross_stage_fixture,
    };
    use crate::usd::stage::{EditTargetArc, LoadPolicy, PrimPredicate, WeakStage};
    use crate::{tf, usd, vt};

    use super::*;

    /// Strands and reclaims /M1's contextual reference stack on the
    /// cross-stage fixture: captures the /M1 reference edit target, resolves
    /// its stack, then clears mid1's authored variables — the source flip
    /// drops /M1's index, leaving the old contextual instance unowned, and
    /// the sweep reclaims it. Returns the target layer and the reclaimed
    /// stack id.
    fn strand_m1_stack(stage: &Stage) -> Result<(pcp::LayerId, pcp::LayerStackId)> {
        let target = stage.edit_target_for_node(&sdf::Path::new("/M1")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let before = stage.mapped_target_stack(t_layer)?.id();

        let mid1 = identifier_by_leaf(stage, "mid1.usda");
        stage
            .layer(&mid1)?
            .expect("mid1 is live")
            .edit(|e| e.set_expression_variables(HashMap::new()))?;
        // The drain seam drops /M1's index — the stack's only owner — and the
        // ownership loss schedules the sweep at that same seam.
        assert!(
            !stage.layers().stack_is_live(before),
            "losing the last owner reclaims the stack at the edit seam"
        );
        Ok((t_layer, before))
    }

    /// A pinned stack survives the sweep that reclaims it unpinned.
    #[test]
    fn pinned_stack_survives() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = Stage::open(write_cross_stage_fixture(dir.path())?)?;
        let target = stage.edit_target_for_node(&sdf::Path::new("/M1")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let pin = stage.mapped_target_stack(t_layer)?;
        let stack = pin.id();

        let mid1 = identifier_by_leaf(&stage, "mid1.usda");
        stage
            .layer(&mid1)?
            .expect("mid1 is live")
            .edit(|e| e.set_expression_variables(HashMap::new()))?;
        assert!(stage.layers().stack_is_live(stack), "the pin keeps the stack");
        Ok(())
    }

    /// A source flip strands the old contextual stack and reclamation removes
    /// it once its only owner — the referring prim's index — drops; the
    /// re-keyed arc resolves a successor under a fresh id, never the
    /// reclaimed one, and composes the flipped context's values.
    #[test]
    fn swept_key_recomposes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = write_cross_stage_fixture(dir.path())?;
        let stage = Stage::open(&path)?;
        let x_at_m1 = |stage: &Stage| -> Result<Option<vt::Value>> {
            stage
                .attribute("/M1.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))
        };
        assert_eq!(x_at_m1(&stage)?, Some(vt::Value::Double(1.0)), "V=a selects a.usda");

        let (t_layer, before) = strand_m1_stack(&stage)?;

        assert_eq!(
            x_at_m1(&stage)?,
            None,
            "the flipped context no longer selects a.usda's opinion"
        );
        let after = stage.mapped_target_stack(t_layer)?.id();
        assert_ne!(after, before, "the successor mints under a fresh id");
        assert!(stage.layers().stack_is_live(after));
        Ok(())
    }

    /// An edit target captured before a sweep stays usable after it: the
    /// carried value identity re-resolves through the demand loop, minting a
    /// successor for the reclaimed contextual stack, and an opinion authored
    /// through the target composes.
    #[test]
    fn swept_edit_target_recomposes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = write_cross_stage_fixture(dir.path())?;
        let stage = Stage::open(&path)?;
        let (t_layer, before) = strand_m1_stack(&stage)?;

        // Resolve the dormant target first — no query has recomposed /M1, so
        // the demand loop itself must recompose the reclaimed chain.
        let after = stage.mapped_target_stack(t_layer)?.id();
        assert_ne!(after, before, "the dormant identity resolves a fresh successor");
        assert!(stage.layers().stack_is_live(after));

        stage.attribute("/M1.x")?.set(vt::Value::Double(7.0))?;
        assert_eq!(
            stage
                .attribute("/M1.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(7.0)),
            "the opinion authored through the recomposed target composes"
        );
        Ok(())
    }

    /// Diagnostics stay coupled to composition state, not cache warmth: an
    /// unresolved-selection error retires with the stack once nothing owns
    /// it, recomposition re-derives the successor's own diagnostic, and a
    /// later edit round's failure requeue resurrects neither.
    #[test]
    fn sweep_clears_stack_diagnostics() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"M1\" (\n    payload = @mid1.usda@</P>\n) {}\n",
        )?;
        write(
            "mid1.usda",
            "#usda 1.0\n(\n    expressionVariables = { string V = \"missing\" }\n)\ndef \"P\" (\n    references = @t.usda@</P>\n) {}\n",
        )?;
        write(
            "t.usda",
            "#usda 1.0\n(\n    subLayers = [@`\"${V}.usda\"`@]\n)\ndef \"P\" {}\n",
        )?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        let mentions = |stage: &Stage, needle: &str| {
            stage
                .composition_errors()
                .iter()
                .any(|error| error.to_string().contains(needle))
        };
        assert!(stage.prim("/M1")?.is_defined()?, "the payload chain composes");
        assert!(mentions(&stage, "missing.usda"), "the unresolved selection reports");

        // Clearing mid1's variables re-keys the arc away from the old
        // contextual stack; the sweep retires it together with its bucket.
        let (_, old) = strand_m1_stack(&stage)?;
        assert!(
            !mentions(&stage, "missing.usda"),
            "the reclaimed stack's diagnostic retires with it"
        );

        // Recomposition re-derives diagnostics from current state: the
        // flipped context leaves `${V}` undefined, so the successor reports
        // V.usda.
        let _ = stage.prim("/M1")?.is_defined()?;
        assert!(!stage.layers().stack_is_live(old));
        assert!(
            mentions(&stage, "V.usda"),
            "the successor stack's own unresolved selection reports"
        );

        // A retry clears the load-failure memo and requeues failures from the
        // surviving buckets; the reclaimed bucket is gone, so no demand
        // derives against the dead stack and the survivor keeps reporting.
        stage.retry_loads()?;
        assert!(!mentions(&stage, "missing.usda"));
        assert!(mentions(&stage, "V.usda"));
        Ok(())
    }

    /// A source flip strands a whole fan of contextual stacks at once, and
    /// the flip edit's own pending-drain seam — no bypassing sweep call —
    /// reclaims them: settling the referring prims it drops releases every
    /// fan member's last owner, and the sweep at the end of the edit takes
    /// them.
    #[test]
    fn gated_seam_reclaims() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        let fan = 3;
        let mut root_text = String::from("#usda 1.0\n");
        let mut mid_text = String::from("#usda 1.0\n(\n    expressionVariables = { string V = \"a\" }\n)\n");
        for i in 0..fan {
            root_text.push_str(&format!("def \"P{i}\" (\n    payload = @mid.usda@</P{i}>\n) {{}}\n"));
            mid_text.push_str(&format!("def \"P{i}\" (\n    references = @t{i}.usda@</P>\n) {{}}\n"));
            write(
                &format!("t{i}.usda"),
                "#usda 1.0\ndef \"P\" {\n    custom double x\n}\n",
            )?;
        }
        write("root.usda", &root_text)?;
        write("mid.usda", &mid_text)?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        for i in 0..fan {
            assert!(stage.prim(format!("/P{i}"))?.is_defined()?);
        }
        let target = stage.edit_target_for_node(&sdf::Path::new("/P0")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t0.usda is loaded");
        stage.set_edit_target(target)?;
        let before = stage.mapped_target_stack(t_layer)?.id();
        stage.set_edit_target(stage.edit_target_root())?;

        // The flip drops every referring index; settling them orphans the
        // whole fan, and the sweep at the end of the edit reclaims it.
        let mid = identifier_by_leaf(&stage, "mid.usda");
        stage
            .layer(&mid)?
            .expect("mid is live")
            .edit(|e| e.set_expression_variables(HashMap::new()))?;
        assert!(stage.prim("/P0")?.is_defined()?);
        assert!(
            !stage.layers().stack_is_live(before),
            "the gated seam sweep reclaims the stranded stack"
        );
        Ok(())
    }

    /// Warming a referenced prim and then removing it reclaims its target
    /// stack and diagnostic at the next sweep, without the deleted path ever
    /// being queried again.
    #[test]
    fn deleted_prim_reclaims() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"D\" (\n    references = @t.usda@</P>\n) {}\ndef \"Other\" {}\n",
        )?;
        write(
            "t.usda",
            "#usda 1.0\n(\n    subLayers = [@gone.usda@]\n)\ndef \"P\" {}\n",
        )?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        let mentions_gone = |stage: &Stage| {
            stage
                .composition_errors()
                .iter()
                .any(|error| error.to_string().contains("gone.usda"))
        };
        assert!(stage.prim("/D")?.is_defined()?, "the reference composes");
        assert!(mentions_gone(&stage), "the missing sublayer reports");
        let target = stage.edit_target_for_node(&sdf::Path::new("/D")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let stack = stage.mapped_target_stack(t_layer)?.id();
        stage.set_edit_target(stage.edit_target_root())?;

        assert!(stage.remove_prim("/D")?, "the prim spec is removed");
        assert!(
            !stage.layers().stack_is_live(stack),
            "the deleted prim's target stack is reclaimed at the edit seam, without a re-query"
        );
        assert!(!mentions_gone(&stage), "its diagnostic retires with it");
        Ok(())
    }

    /// Repeatedly warming and deleting referenced prims keeps the registry
    /// and the diagnostic buckets bounded: each cycle's stack and error are
    /// reclaimed before the next.
    #[test]
    fn repeated_delete_bounded() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        let cycles = 5;
        let mut root_text = String::from("#usda 1.0\n");
        for i in 0..cycles {
            root_text.push_str(&format!("def \"D{i}\" (\n    references = @t.usda@</P>\n) {{}}\n"));
        }
        write("root.usda", &root_text)?;
        write(
            "t.usda",
            "#usda 1.0\n(\n    subLayers = [@gone.usda@]\n)\ndef \"P\" {}\n",
        )?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        let mut baseline = None;
        for i in 0..cycles {
            assert!(stage.prim(format!("/D{i}"))?.is_defined()?);
            assert!(stage.remove_prim(format!("/D{i}"))?);
            let counts = {
                let layers = stage.layers();
                (layers.live_stack_count(), layers.diagnostic_bucket_count())
            };
            match baseline {
                None => baseline = Some(counts),
                Some(baseline) => assert_eq!(
                    counts, baseline,
                    "registry and diagnostics stay bounded across delete cycles"
                ),
            }
        }
        Ok(())
    }

    /// A single unload releases the payload target's last cache owner, and
    /// the load-rules seam itself sweeps: stack and diagnostic retire without
    /// any re-query, and reloading recomposes both.
    #[test]
    fn single_unload_reclaims() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"L\" (\n    payload = @p.usda@</P>\n) {}\n",
        )?;
        write(
            "p.usda",
            "#usda 1.0\n(\n    subLayers = [@gone.usda@]\n)\ndef \"P\" {}\n",
        )?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        let mentions_gone = |stage: &Stage| {
            stage
                .composition_errors()
                .iter()
                .any(|error| error.to_string().contains("gone.usda"))
        };
        assert!(stage.prim("/L")?.is_defined()?, "the payload composes");
        assert!(mentions_gone(&stage), "the missing sublayer reports");
        let target = stage.edit_target_for_node(&sdf::Path::new("/L")?, EditTargetArc::Payload)?;
        let p_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("p.usda is loaded");
        stage.set_edit_target(target)?;
        let stack = stage.mapped_target_stack(p_layer)?.id();
        stage.set_edit_target(stage.edit_target_root())?;

        stage.unload("/L")?;
        assert!(
            !stage.layers().stack_is_live(stack),
            "the unload seam reclaims the orphaned payload stack"
        );
        assert!(!mentions_gone(&stage), "its diagnostic retires with it");

        stage.load("/L", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/L")?.is_defined()?, "reloading recomposes");
        assert!(mentions_gone(&stage), "recomposition re-derives the diagnostic");
        Ok(())
    }

    /// A single mute releases the reference target's last cache owner, and
    /// the mute seam itself sweeps; unmuting and re-querying recomposes the
    /// target and re-derives its diagnostic.
    #[test]
    fn single_mute_reclaims() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"M\" (\n    references = @t.usda@</P>\n) {}\n",
        )?;
        write(
            "t.usda",
            "#usda 1.0\n(\n    subLayers = [@gone.usda@]\n)\ndef \"P\" {}\n",
        )?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        let mentions_gone = |stage: &Stage| {
            stage
                .composition_errors()
                .iter()
                .any(|error| error.to_string().contains("gone.usda"))
        };
        assert!(stage.prim("/M")?.is_defined()?, "the reference composes");
        assert!(mentions_gone(&stage), "the missing sublayer reports");
        let target = stage.edit_target_for_node(&sdf::Path::new("/M")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let stack = stage.mapped_target_stack(t_layer)?.id();
        stage.set_edit_target(stage.edit_target_root())?;

        let t_id = identifier_by_leaf(&stage, "t.usda");
        stage.mute_layer(t_id.clone());
        assert!(
            !stage.layers().stack_is_live(stack),
            "the mute seam reclaims the orphaned reference stack"
        );
        assert!(!mentions_gone(&stage), "its diagnostic retires with it");

        stage.unmute_layer(&t_id);
        assert!(stage.prim("/M")?.is_defined()?, "unmuting recomposes");
        assert!(mentions_gone(&stage), "recomposition re-derives the diagnostic");
        Ok(())
    }

    /// A stack shared by several cached prims survives until its final cache
    /// owner is removed.
    #[test]
    fn shared_stack_survives() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    references = @t.usda@</P>\n) {}\ndef \"B\" (\n    references = @t.usda@</P>\n) {}\n",
        )?;
        write("t.usda", "#usda 1.0\ndef \"P\" {}\n")?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        assert!(stage.prim("/A")?.is_defined()?);
        assert!(stage.prim("/B")?.is_defined()?);
        let target = stage.edit_target_for_node(&sdf::Path::new("/A")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let stack = stage.mapped_target_stack(t_layer)?.id();
        stage.set_edit_target(stage.edit_target_root())?;

        assert!(stage.remove_prim("/A")?);
        assert!(
            stage.layers().stack_is_live(stack),
            "the shared stack survives while another cached prim owns it"
        );
        assert!(stage.remove_prim("/B")?);
        assert!(
            !stage.layers().stack_is_live(stack),
            "removing the final owner reclaims the shared stack"
        );
        Ok(())
    }

    /// Deletion through a direct layer edit — not `Stage::remove_prim` —
    /// reclaims the same way: ownership follows the cached index, not the
    /// authoring entry point.
    #[test]
    fn direct_delete_reclaims() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"D\" (\n    references = @t.usda@</P>\n) {}\n",
        )?;
        write("t.usda", "#usda 1.0\ndef \"P\" {}\n")?;
        let root_path = dir.path().join("root.usda");
        let stage = Stage::open(root_path.to_str().expect("utf-8 path"))?;

        assert!(stage.prim("/D")?.is_defined()?);
        let target = stage.edit_target_for_node(&sdf::Path::new("/D")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let stack = stage.mapped_target_stack(t_layer)?.id();
        stage.set_edit_target(stage.edit_target_root())?;

        let root_id = identifier_by_leaf(&stage, "root.usda");
        let d_path = sdf::Path::new("/D")?;
        stage
            .layer(&root_id)?
            .expect("root is live")
            .edit(|e| e.remove_spec(&d_path).map(|_| ()))?;
        assert!(
            !stage.layers().stack_is_live(stack),
            "a direct-layer deletion reclaims the target stack too"
        );
        Ok(())
    }

    /// A node cloned out of a dropped index is a weak snapshot: after its
    /// stack is reclaimed, `node_layer_stack` reports `None` rather than an
    /// empty-but-plausible member list.
    #[test]
    fn stale_node_returns_none() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = write_cross_stage_fixture(dir.path())?;
        let stage = Stage::open(&path)?;
        assert!(stage.prim("/M1")?.is_defined()?);

        let index = stage.prim_index("/M1")?.graph()?;
        let target = stage.edit_target_for_node(&sdf::Path::new("/M1")?, EditTargetArc::Reference)?;
        let t_layer = stage
            .layers()
            .id_of(target.layer_identifier())
            .expect("t.usda is loaded");
        stage.set_edit_target(target)?;
        let before = stage.mapped_target_stack(t_layer)?.id();
        let node = index
            .nodes()
            .find(|node| node.layer_stack_id() == before)
            .expect("the reference node composes in the contextual stack");
        assert!(stage.node_layer_stack(node).is_some(), "a live node's members resolve");

        strand_m1_stack(&stage)?;
        assert!(
            stage.node_layer_stack(node).is_none(),
            "a reclaimed stack reads as None, not as an empty stack"
        );
        Ok(())
    }

    /// The parent layer's authored `subLayers` asset paths.
    fn authored_sublayers(stage: &Stage) -> Vec<String> {
        let root = stage.root_layer().borrow();
        root.pseudo_root().and_then(|pr| pr.sublayers()).unwrap_or_default()
    }

    /// Re-inserting a layer whose identifier the stage already holds is refused
    /// with [`sdf::LayerError::Duplicate`], as C++ refuses a new layer under an
    /// open identifier, and the loaded node keeps its data and its derived
    /// sublayer children. Anonymous layers are unique, so the colliding
    /// identifier is fabricated with [`sdf::Layer::new_in_memory`].
    #[test]
    fn insert_layer_keeps_loaded_node() -> Result<()> {
        // Build root → mid → leaf incrementally so `mid` is a loaded node with a
        // derived child edge to `leaf`, and `leaf`'s opinion composes.
        let stage = Stage::builder().in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        let mid = sdf::Layer::new_in_memory("mid.usda");
        let mid_id = mid.identifier().to_string();
        stage.insert_layer(&root_id, 0, mid, sdf::LayerOffset::IDENTITY)?;
        stage.insert_layer(&mid_id, 0, opinion_layer("leaf.usda", 5.0)?, sdf::LayerOffset::IDENTITY)?;
        assert_eq!(
            stage
                .attribute("/A.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(5.0))
        );

        // Re-insert `mid` by its identifier, passing a fresh empty layer with the
        // same identifier. The loaded `mid` (whose `subLayers` still names
        // `leaf`) stays, so `leaf`'s opinion survives.
        let reinserted = stage.insert_layer(
            &root_id,
            0,
            sdf::Layer::new_in_memory(&mid_id),
            sdf::LayerOffset::IDENTITY,
        );
        assert!(
            matches!(
                reinserted,
                Err(StageAuthoringError::Registry(sdf::LayerError::Duplicate { .. }))
            ),
            "{reinserted:?}"
        );
        assert_eq!(
            stage
                .attribute("/A.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(5.0)),
            "the already-loaded mid layer's child edge to leaf must survive re-insertion"
        );
        Ok(())
    }

    /// `remove_layer` resolves `child` to a layer before matching, so a
    /// sublayer authored with a relative path (whose canonical identifier — the
    /// resolved absolute path — differs from the authored entry) is still removed
    /// when named by the canonical identifier `sub_layers` returns.
    #[test]
    fn remove_layer_resolves_relative() -> Result<()> {
        // root.usda authors `subLayers = [@./sub.usda@]`; sub.usda sits beside it
        // on disk. The sublayer is interned under its absolute identifier, which
        // differs from the authored `./sub.usda`, and `remove_layer` anchors the
        // authored entry against root to match it.
        let tmp = tempfile::tempdir()?;
        let root_path = tmp.path().join("root.usda");
        let sub_path = tmp.path().join("sub.usda");

        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["./sub.usda"]);
        });
        root.export(root_path.to_string_lossy())?;
        opinion_layer("sub.usda", 5.0)?.export(sub_path.to_string_lossy())?;

        let stage = Stage::open(root_path.to_string_lossy())?;
        assert_eq!(
            stage
                .attribute("/A.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(5.0)),
            "the relative sublayer composes its opinion"
        );

        // sub_layers reports the canonical absolute identifier, not the authored
        // `./sub.usda` string.
        let root_id = stage.root_layer().identifier().to_string();
        let sub_canonical = stage
            .sub_layers(&root_id)
            .into_iter()
            .find(|id| id != &root_id)
            .expect("the sublayer is in the stack");
        assert_ne!(
            sub_canonical, "./sub.usda",
            "the canonical id differs from the authored entry"
        );

        // Removing by that canonical identifier must still drop the relative
        // `./sub.usda` entry (exact-string matching would have missed it).
        assert!(
            stage.remove_layer(&root_id, &sub_canonical)?,
            "the relative sublayer is removed when named by canonical identifier"
        );
        assert_eq!(
            stage
                .attribute("/A.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            None,
            "the removed sublayer's opinion is gone"
        );
        assert!(
            authored_sublayers(&stage).is_empty(),
            "the authored subLayers entry is gone"
        );
        Ok(())
    }

    /// Builds a stage where `/P` references a shared target with no expression
    /// variables and `/Q` reaches the same target through `middle.usda` (which
    /// defines `V = "chosen"`), composes `/P` first so the target loads unseeded,
    /// and asserts the target's `${V}` sublayer (resolving to `chosen.usda`, which
    /// overrides `/T.x` to 42) still contributes to `/Q`. `target_layers` supplies
    /// `target.usda` and any layer it sublayers. Returns the composed stage so a
    /// caller can make further assertions over it.
    fn assert_shared_target_seeds_later_arc(target_layers: &[(&str, &str)]) -> Result<Stage> {
        let tmp = tempfile::tempdir()?;
        let write = |name: &str, body: &str| std::fs::write(tmp.path().join(name), body);
        write(
            "root.usda",
            r#"#usda 1.0
def "P" (
    references = @./target.usda@</T>
) {
}
def "Q" (
    references = @./middle.usda@</Q>
) {
}
"#,
        )?;
        write(
            "middle.usda",
            r#"#usda 1.0
(
    expressionVariables = {
        string V = "chosen"
    }
)
def "Q" (
    references = @./target.usda@</T>
) {
}
"#,
        )?;
        write(
            "chosen.usda",
            r#"#usda 1.0
over "T" {
    custom double x = 42
}
"#,
        )?;
        for &(name, body) in target_layers {
            write(name, body)?;
        }

        let stage = Stage::open(tmp.path().join("root.usda").to_string_lossy())?;
        // Compose `/P` first, loading the shared target under the empty (no
        // variable) context.
        let _ = stage
            .attribute("/P.x")?
            .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?;
        // `/Q` reaches the same target carrying `V=chosen`; the target's `${V}`
        // sublayer must resolve and contribute `chosen.usda`'s opinion.
        assert_eq!(
            stage
                .attribute("/Q.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(42.0)),
            "the later variable-carrying arc seeds the shared target's ${{V}} sublayer",
        );
        Ok(stage)
    }

    /// A reference target shared by two arcs resolves its `${VAR}` sublayer
    /// against a later variable-carrying arc even when an earlier variable-free
    /// arc interned it first (the `${V}` sublayer is authored on the target root).
    #[test]
    fn shared_target_seeds_later_var_arc() -> Result<()> {
        assert_shared_target_seeds_later_arc(&[(
            "target.usda",
            r#"#usda 1.0
(
    subLayers = [
        @`"./${V}.usda"`@
    ]
)
def "T" {
}
"#,
        )])
        .map(|_| ())
    }

    /// As [`shared_target_seeds_later_var_arc`], but the `${VAR}` sublayer is
    /// nested below the target root, under a literal sublayer (`mid.usda`). The
    /// re-seed must scan the whole subtree to demand a re-open, and the re-open
    /// must re-walk the already-present `mid.usda` to load the now-resolvable
    /// `chosen.usda`.
    #[test]
    fn shared_target_seeds_nested_var_sublayer() -> Result<()> {
        assert_shared_target_seeds_later_arc(&[
            (
                "target.usda",
                r#"#usda 1.0
(
    subLayers = [
        @./mid.usda@
    ]
)
def "T" {
}
"#,
            ),
            (
                "mid.usda",
                r#"#usda 1.0
(
    subLayers = [
        @`"./${V}.usda"`@
    ]
)
"#,
            ),
        ])
        .map(|_| ())
    }

    /// A variable-free arc to a shared `${VAR}`-sublayer target stays isolated from
    /// another arc that reached the same target carrying a variable, even when the
    /// variable-carrying arc composed first. Each arc resolves the `${V}` sublayer
    /// against its own inherited context, so `/P` (no variable) does not pick up
    /// `/Q`'s `V=chosen` sublayer and `/P.x` stays absent.
    #[test]
    fn shared_target_contexts_isolated() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let write = |name: &str, body: &str| std::fs::write(tmp.path().join(name), body);
        write(
            "root.usda",
            r#"#usda 1.0
def "P" (
    references = @./target.usda@</T>
) {
}
def "Q" (
    references = @./middle.usda@</Q>
) {
}
"#,
        )?;
        write(
            "middle.usda",
            r#"#usda 1.0
(
    expressionVariables = {
        string V = "chosen"
    }
)
def "Q" (
    references = @./target.usda@</T>
) {
}
"#,
        )?;
        write(
            "target.usda",
            r#"#usda 1.0
(
    subLayers = [
        @`"./${V}.usda"`@
    ]
)
def "T" {
}
"#,
        )?;
        write(
            "chosen.usda",
            r#"#usda 1.0
over "T" {
    custom double x = 42
}
"#,
        )?;

        let stage = Stage::open(tmp.path().join("root.usda").to_string_lossy())?;
        // Compose `/Q` first: it reaches the target carrying `V=chosen`, so the
        // target's `${V}` sublayer resolves to `chosen.usda`.
        assert_eq!(
            stage
                .attribute("/Q.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(42.0)),
            "the variable-carrying arc resolves the `${{V}}` sublayer",
        );
        // `/P` reaches the same target with no variable. Its `${V}` sublayer cannot
        // resolve, so `/P.x` stays absent — not polluted by `/Q`'s context.
        assert_eq!(
            stage
                .attribute("/P.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            None,
            "the variable-free arc is isolated from the other arc's context",
        );
        Ok(())
    }

    /// A target shared by a variable-free arc and a later variable-carrying arc
    /// re-opens under the second arc's context to reach its `${V}` sublayer. That
    /// re-walk re-visits the target's genuinely-missing `missing.usda` sublayer,
    /// but the diagnostic is recorded once, not once per open.
    #[test]
    fn shared_target_error_once() -> Result<()> {
        let stage = assert_shared_target_seeds_later_arc(&[(
            "target.usda",
            r#"#usda 1.0
(
    subLayers = [
        @./missing.usda@,
        @`"./${V}.usda"`@
    ]
)
def "T" {
}
"#,
        )])?;
        let reported = stage
            .composition_errors()
            .into_iter()
            .filter(|e| e.to_string().contains("missing.usda"))
            .count();
        assert_eq!(reported, 1, "the missing sublayer is reported once across both opens");
        Ok(())
    }

    /// An in-memory stage whose root authors a `./`-relative sublayer composes
    /// it: the dot-relative entry normalizes to the child's interned identifier
    /// (C++ `ArResolver::CreateIdentifier` drops `.` via `TfNormPath`), so the
    /// edge forms even though the child is an in-memory layer with no file to
    /// canonicalize against.
    #[test]
    fn dot_relative_sublayer_in_memory() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["./sub.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("sub.usda", 5.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        assert_eq!(
            stage
                .attribute("/A.x")?
                .get_at::<vt::Value>(crate::usd::TimeCode::new(0.0))?,
            Some(vt::Value::Double(5.0)),
            "the dot-relative sublayer composes its opinion"
        );
        Ok(())
    }

    /// An absolute `subLayers` entry on an anonymous layer names a file
    /// without an anchor, so the load barrier opens it from disk (C++
    /// `SdfComputeAssetPathRelativeToLayer` resolves it unanchored): through
    /// `insert_layer`, and authored on the in-memory stage's anonymous root.
    #[test]
    fn anon_absolute_sublayer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let sub_path = dir.path().join("sub.usda");
        fs::write(&sub_path, "#usda 1.0\ndef \"Sub\" {}\n")?;
        let sub = sub_path.to_str().expect("utf-8 path");

        let stage = Stage::builder().in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        let mut anon = sdf::Layer::new_anonymous("lop.usda");
        edit_layer(&mut anon, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([sub]);
        });
        stage.insert_layer(&root_id, 0, anon, sdf::LayerOffset::IDENTITY)?;
        assert!(stage.prim("/Sub")?.is_defined()?, "the inserted layer's sublayer loads");
        assert!(stage.composition_errors().is_empty());

        let stage = Stage::builder().in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        stage.edit_layer(&root_id, |e| {
            e.pseudo_root_mut()?.set_sublayers([sub]);
            Ok(())
        })?;
        assert!(stage.prim("/Sub")?.is_defined()?, "the root's authored sublayer loads");
        assert!(stage.composition_errors().is_empty());
        Ok(())
    }

    /// An anonymous layer's tag does not anchor the paths it authors. Under a
    /// tag ending in `.usdz`, a search-path entry still resolves through the
    /// resolver's search directories (C++ `SdfComputeAssetPathRelativeToLayer`
    /// creates an anonymous layer's identifiers without an anchor).
    #[test]
    fn anon_search_sublayer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("sub.usda"),
            "#usda 1.0
def \"Sub\" {}
",
        )?;
        let stage = Stage::builder()
            .resolver(ar::DefaultResolver::with_search_paths([dir.path()]))
            .in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        let mut anon = sdf::Layer::new_anonymous("lop.usdz");
        edit_layer(&mut anon, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["sub.usda"]);
        });
        stage.insert_layer(&root_id, 0, anon, sdf::LayerOffset::IDENTITY)?;
        assert!(stage.prim("/Sub")?.is_defined()?, "the search-path sublayer loads");
        assert!(stage.composition_errors().is_empty());
        Ok(())
    }

    /// A reference that reaches a loaded layer under a second spelling of its
    /// file composes on the first read.
    #[test]
    fn reference_second_spelling() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("lib.usda"),
            "#usda 1.0\ndef \"S\" {\n    def \"Child\" {}\n}\n",
        )?;
        let absolute = dir.path().join("lib.usda").canonicalize()?;
        let absolute = absolute.to_str().expect("utf-8 path").to_owned();
        let stage = Stage::builder()
            .resolver(ar::DefaultResolver::with_search_paths([dir.path()]))
            .in_memory("root.usda")?;
        let root = stage.root_layer().identifier().to_string();
        stage.edit_layer(&root, |e| {
            for (prim, asset_path) in [("/A", absolute.as_str()), ("/B", "lib.usda")] {
                sdf::PrimSpec::new(e.data_mut(), prim, sdf::Specifier::Def, "")?;
                e.data_mut().set_field(
                    &sdf::path(prim)?,
                    sdf::FieldKey::References.as_str(),
                    vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                        asset_path: asset_path.into(),
                        prim_path: sdf::path("/S")?,
                        ..Default::default()
                    }])),
                );
            }
            Ok(())
        })?;
        assert!(stage.prim("/A/Child")?.is_valid()?);
        assert!(
            stage.prim("/B/Child")?.is_valid()?,
            "the second spelling composes at once"
        );
        Ok(())
    }

    /// Two spellings of one file, a search-path one and its absolute path,
    /// name one layer, whichever the stage reaches first.
    #[test]
    fn two_spellings_one_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"Sub\" {}\n")?;
        let absolute = dir.path().join("sub.usda").canonicalize()?;
        let absolute = absolute.to_str().expect("utf-8 path").to_owned();
        for (first, second) in [("sub.usda", absolute.as_str()), (absolute.as_str(), "sub.usda")] {
            let stage = Stage::builder()
                .resolver(ar::DefaultResolver::with_search_paths([dir.path()]))
                .in_memory("root.usda")?;
            let root_id = stage.root_layer().identifier().to_string();
            stage.edit_layer(&root_id, |e| {
                e.pseudo_root_mut()?.set_sublayers([first]);
                Ok(())
            })?;
            assert!(stage.prim("/Sub")?.is_defined()?);
            let mut other = sdf::Layer::new_in_memory("other.usda");
            edit_layer(&mut other, |e| {
                e.pseudo_root_mut().unwrap().set_sublayers([second]);
            });
            stage.insert_layer(&root_id, 1, other, sdf::LayerOffset::IDENTITY)?;
            assert!(
                stage.composition_errors().is_empty(),
                "{:?}",
                stage.composition_errors()
            );
            assert_eq!(stage.layer_count(), 3, "the root, other.usda and one sub.usda");
            let other = stage.layers().id_of("other.usda").expect("other.usda is in the graph");
            assert_eq!(
                stage.layers().sublayer_stack(other).len(),
                2,
                "{second} reaches the sub.usda {first} loaded"
            );
        }
        Ok(())
    }

    /// A departed layer's sinks drop once the stage's composition is free, so
    /// a sink whose drop queries the stage does not meet a borrowed stage.
    #[test]
    fn departed_sink_drops_free() -> Result<()> {
        struct Probe {
            stage: WeakStage,
            dropped: Rc<Cell<bool>>,
        }
        impl sdf::LayerSink for Probe {}
        impl Drop for Probe {
            fn drop(&mut self) {
                if let Some(stage) = self.stage.upgrade() {
                    let _ = stage.layer_count();
                }
                self.dropped.set(true);
            }
        }

        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"P\" (payload = @./payload.usda@</M>) {}\n",
        )?;
        fs::write(
            dir.path().join("payload.usda"),
            "#usda 1.0\n(\n    relocates = { </M/C>: </M/D> }\n)\ndef \"M\" {\n    def \"C\" {}\n}\n",
        )?;
        let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        assert!(stage.prim("/P")?.is_valid()?);
        let payload = layer_named(&stage, "payload.usda");
        let dropped = Rc::new(Cell::new(false));
        stage.layer(&payload)?.expect("held").add_sink(Probe {
            stage: stage.downgrade(),
            dropped: Rc::clone(&dropped),
        })?;
        stage.unload("/P")?;
        assert!(dropped.get(), "the sink went with its layer");
        assert_eq!(stage.layer_count(), 1);
        Ok(())
    }

    /// A `subLayers` edit scopes its invalidation to the stacks the edited layer
    /// belongs to: editing a reference target's sublayer stack drops the
    /// referencing prim's index (its composition reads that target) while a prim
    /// composed only from the root stack keeps its cached index. A blanket cache
    /// clear would drop both.
    #[test]
    fn edit_keeps_independent_index() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Ref", sdf::Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &sdf::path("/Ref").unwrap(),
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "target.usda".into(),
                    prim_path: sdf::path("/Target").unwrap(),
                    ..Default::default()
                }])),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Indep", sdf::Specifier::Def, "").unwrap();
        });
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Target", sdf::Specifier::Def, "").unwrap();
        });

        let stage = Stage::builder().make_stage(vec![root, target], 0, pcp::Diagnostics::default());
        let (refp, indep) = (sdf::path("/Ref")?, sdf::path("/Indep")?);
        // Force both prim indices into the cache (querying /Ref loads the target).
        assert!(stage.prim(refp.clone())?.is_valid()?);
        assert!(stage.prim(indep.clone())?.is_valid()?);
        assert!(stage.is_indexed(&refp) && stage.is_indexed(&indep));

        // Edit the reference target's sublayer stack — only /Ref reads it.
        let before = (stage.index_revision(&refp), stage.index_revision(&indep));
        let extra = sdf::Layer::new_in_memory("extra.usda");
        stage.insert_layer("target.usda", 0, extra, sdf::LayerOffset::IDENTITY)?;
        assert_ne!(
            stage.index_revision(&refp),
            before.0,
            "the referencing prim recomposes against the edited target stack"
        );
        assert_eq!(
            stage.index_revision(&indep),
            before.1,
            "the independent prim keeps its cached index"
        );
        Ok(())
    }

    /// Editing a reference target's sublayer stack re-resolves that target's stack
    /// instance, so the referencing prim recomposes against the inserted sublayer's
    /// stronger opinion.
    #[test]
    fn target_edit_recomposes_ref() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Ref", sdf::Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &sdf::path("/Ref").unwrap(),
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "target.usda".into(),
                    prim_path: sdf::path("/A").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", sdf::Specifier::Def, "").unwrap();
            e.pseudo_root_mut().unwrap().set_sublayers(["base.usda"]);
        });

        let stage = Stage::builder().make_stage(
            vec![root, target, opinion_layer("base.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let ref_x = || stage.attribute("/Ref.x")?.get::<f64>();
        assert_eq!(ref_x()?, Some(1.0), "the reference target's sublayer opinion composes");

        // Insert a stronger sublayer into the target's stack; the referencing prim
        // must recompose against the re-resolved target stack.
        stage.insert_layer(
            "target.usda",
            0,
            opinion_layer("over.usda", 2.0)?,
            sdf::LayerOffset::IDENTITY,
        )?;
        assert_eq!(
            ref_x()?,
            Some(2.0),
            "editing the target's subLayers re-resolves its stack and recomposes the referencing prim"
        );
        Ok(())
    }

    /// A `subLayers` edit that introduces a previously-absent prim invalidates its
    /// cached negative result, so the prim becomes visible: the cached miss composed
    /// against the edited layer's stack, so the scoped layer-set drop reaches it.
    #[test]
    fn edit_revives_missing_prim() -> Result<()> {
        let root = sdf::Layer::new_in_memory("root.usda");
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        let newp = sdf::path("/New")?;
        // Query the absent prim, caching a negative (empty) index.
        assert!(!stage.prim(newp.clone())?.is_valid()?, "the prim is absent");
        assert!(stage.is_indexed(&newp), "the miss is cached");

        // Add a root sublayer that defines the prim.
        let mut over = sdf::Layer::new_in_memory("over.usda");
        edit_layer(&mut over, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/New", sdf::Specifier::Def, "").unwrap();
        });
        stage.insert_layer("root.usda", 0, over, sdf::LayerOffset::IDENTITY)?;
        assert!(
            stage.prim(newp.clone())?.is_valid()?,
            "the subLayers edit invalidates the cached miss and the prim becomes visible"
        );
        Ok(())
    }

    /// A cached miss for a reference descendant is invalidated when the reference
    /// target's sublayer stack gains a spec for it — the decisive case, since the
    /// miss's only tie to the edited layer is its arc node, not its root-stack
    /// local node.
    #[test]
    fn target_edit_revives_descendant() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Ref", sdf::Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &sdf::path("/Ref").unwrap(),
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "target.usda".into(),
                    prim_path: sdf::path("/T").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/T", sdf::Specifier::Def, "").unwrap();
        });

        let stage = Stage::builder().make_stage(vec![root, target], 0, pcp::Diagnostics::default());
        let missing = sdf::path("/Ref/Missing")?;
        assert!(
            !stage.prim(missing.clone())?.is_valid()?,
            "the reference descendant is absent"
        );
        assert!(stage.is_indexed(&missing), "the miss is cached");

        // Add a sublayer to the target that defines the missing prim.
        let mut over = sdf::Layer::new_in_memory("over.usda");
        edit_layer(&mut over, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/T", sdf::Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/T/Missing", sdf::Specifier::Def, "").unwrap();
        });
        stage.insert_layer("target.usda", 0, over, sdf::LayerOffset::IDENTITY)?;
        assert!(
            stage.prim(missing.clone())?.is_valid()?,
            "editing the target's subLayers invalidates the cached reference-descendant miss"
        );
        Ok(())
    }

    /// A direct edit through a `layer` handle to `subLayers` rebuilds the
    /// graph's edges before any graph query observes it: `sub_layers` reflects
    /// the removal with no intervening composed read to trigger the flush.
    #[test]
    fn raw_sublayer_edit_current() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak1.usda", "weak2.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![
                root,
                opinion_layer("weak1.usda", 1.0)?,
                opinion_layer("weak2.usda", 2.0)?,
            ],
            0,
            pcp::Diagnostics::default(),
        );
        assert_eq!(
            stage.sub_layers("root.usda"),
            vec!["root.usda", "weak1.usda", "weak2.usda"]
        );

        {
            let root = stage.layer("root.usda")?.expect("root layer");
            root.edit(|e| {
                e.pseudo_root_mut().unwrap().set_sublayers(["weak2.usda"]);
                Ok(())
            })?;
        }
        assert_eq!(stage.sub_layers("root.usda"), vec!["root.usda", "weak2.usda"]);
        Ok(())
    }

    /// `batch_edit` authors several of the stage's layers as one transaction; both
    /// edits land and the composed scene reflects them after one recompose.
    #[test]
    fn batch_edit_atomic() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );

        let changed = stage.batch_edit(&["root.usda", "weak.usda"], |edits| {
            sdf::PrimSpec::new(edits[0].data_mut(), "/FromRoot", sdf::Specifier::Def, "")?;
            sdf::PrimSpec::new(edits[1].data_mut(), "/FromWeak", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        assert!(changed);
        assert!(stage.prim("/FromRoot")?.is_valid()?);
        assert!(stage.prim("/FromWeak")?.is_valid()?);
        Ok(())
    }

    /// A `batch_edit` that a sink's panic aborts on its second layer reaches
    /// the stage's sinks as one aborted transaction.
    #[test]
    fn batch_abort_once() -> Result<()> {
        struct Log {
            seen: Cell<usize>,
            aborted: Rc<RefCell<Vec<u64>>>,
        }
        impl StageSink for Log {
            fn before_commit(&self, _: &Stage, _: &PendingChange<'_>) {
                if self.seen.replace(self.seen.get() + 1) == 1 {
                    panic!("the sink panics on the second layer");
                }
            }
            fn aborted(&self, _: &Stage, generation: u64) {
                self.aborted.borrow_mut().push(generation);
            }
        }

        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let aborted = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Log {
            seen: Cell::new(0),
            aborted: Rc::clone(&aborted),
        })?;
        let unwound = panic::catch_unwind(AssertUnwindSafe(|| {
            stage.batch_edit(&["root.usda", "weak.usda"], |edits| {
                sdf::PrimSpec::new(edits[0].data_mut(), "/FromRoot", sdf::Specifier::Def, "")?;
                sdf::PrimSpec::new(edits[1].data_mut(), "/FromWeak", sdf::Specifier::Def, "")?;
                Ok(())
            })
        }));
        assert!(unwound.is_err());
        stage.process_pending();
        assert_eq!(aborted.borrow().len(), 1, "{:?}", aborted.borrow());
        Ok(())
    }

    /// A stage edit and then a mute a sink makes from `after_commit` reach the
    /// other sinks in that order, after the change that fired the sink.
    #[test]
    fn nested_mute_in_order() -> Result<()> {
        struct Log(Rc<RefCell<Vec<String>>>);
        impl StageSink for Log {
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                if let usd::Cause::Commit(_) = change.cause {
                    let paths: Vec<_> = change.resynced.iter().map(|path| path.as_str().to_owned()).collect();
                    self.0.borrow_mut().push(format!("commit {}", paths.join(",")));
                }
            }
            fn layer_muting_changed(&self, _: &Stage, layer: &str, _: bool) {
                self.0.borrow_mut().push(format!("mute {layer}"));
            }
        }

        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let _sink = {
            let nested = stage.clone();
            let fired = Cell::new(false);
            stage.add_sink(move |_: &Stage, _: &usd::CommittedChange<'_>| {
                if !fired.replace(true) {
                    nested.define_prim("/A").expect("the nested edit");
                    nested.mute_layer("weak.usda");
                }
            })?
        };
        let log = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Log(Rc::clone(&log)))?;
        stage.define_prim("/World")?;
        assert_eq!(*log.borrow(), ["commit /World", "commit /A", "mute weak.usda"]);
        Ok(())
    }

    /// A sink on the first layer of a `batch_edit` that reads the stage from its
    /// `after_commit` composes the whole batch, which the stage reports as one
    /// change.
    #[test]
    fn batch_read_in_sink() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let events = Rc::new(Cell::new(0));
        let _sink = {
            let events = events.clone();
            stage.add_sink(move |_: &Stage, _: &usd::CommittedChange<'_>| events.set(events.get() + 1))?
        };
        let seen = Rc::new(Cell::new(None));
        let layer = stage.layer("root.usda")?.expect("root layer");
        let sink = {
            let (stage, seen) = (stage.clone(), seen.clone());
            layer.add_sink(move |_: &str, _: &sdf::ChangeList| {
                seen.set(Some(
                    stage
                        .prim("/FromWeak")
                        .expect("a valid path")
                        .is_valid()
                        .expect("a read"),
                ));
            })?
        };
        stage.batch_edit(&["root.usda", "weak.usda"], |edits| {
            sdf::PrimSpec::new(edits[0].data_mut(), "/FromRoot", sdf::Specifier::Def, "")?;
            sdf::PrimSpec::new(edits[1].data_mut(), "/FromWeak", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        layer.remove_sink(sink)?;
        assert_eq!(seen.get(), Some(true), "the sink composes the batch's other layer");
        assert_eq!(events.get(), 1, "the batch is one change");
        Ok(())
    }

    /// A direct edit a layer sink makes while a `batch_edit` delivers queues
    /// behind the whole batch: the stage sees the batch as one change, then
    /// the nested edit as another.
    #[test]
    fn nested_edit_after_batch() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let events = Rc::new(Cell::new(0));
        let _sink = {
            let events = events.clone();
            stage.add_sink(move |_: &Stage, _: &usd::CommittedChange<'_>| events.set(events.get() + 1))?
        };
        let layer = stage.layer("root.usda")?.expect("root layer");
        let nested = layer.clone();
        let fired = Rc::new(Cell::new(false));
        let once = fired.clone();
        let sink = layer.add_sink(move |_: &str, _: &sdf::ChangeList| {
            if !once.replace(true) {
                nested
                    .edit(|e| {
                        sdf::PrimSpec::new(e.data_mut(), "/Nested", sdf::Specifier::Def, "")?;
                        Ok(())
                    })
                    .expect("nested edit");
            }
        })?;

        stage.batch_edit(&["root.usda", "weak.usda"], |edits| {
            sdf::PrimSpec::new(edits[0].data_mut(), "/FromRoot", sdf::Specifier::Def, "")?;
            sdf::PrimSpec::new(edits[1].data_mut(), "/FromWeak", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        layer.remove_sink(sink)?;
        stage.process_pending();

        assert!(stage.prim("/Nested")?.is_valid()?);
        assert_eq!(events.get(), 2, "the batch is one change and the nested edit another");
        Ok(())
    }

    /// A `ReplayStage` records a multi-layer `batch_edit` as one forward diff per
    /// layer, reading each layer's own change against its own data — so a spec
    /// authored only in the weaker layer is captured, not masked by the strongest
    /// layer holding no such spec.
    #[test]
    fn replay_multi_layer_batch() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        let recorder = crate::usd::ReplayStage::from(stage);
        recorder.batch_edit(&["root.usda", "weak.usda"], |edits| {
            sdf::PrimSpec::new(edits[0].data_mut(), "/FromRoot", sdf::Specifier::Def, "")?;
            sdf::PrimSpec::new(edits[1].data_mut(), "/FromWeak", sdf::Specifier::Def, "")?;
            Ok(())
        })?;

        let paths: Vec<sdf::Path> = recorder
            .diff()
            .iter()
            .flat_map(|d| d.edits.iter().map(|e| e.path().clone()))
            .collect();
        assert!(paths.contains(&sdf::path("/FromRoot")?));
        assert!(
            paths.contains(&sdf::path("/FromWeak")?),
            "the sublayer's edit is captured"
        );
        Ok(())
    }

    /// A `batch_edit` whose closure errors rolls every layer back, so no partial
    /// edit survives on the layers it had already staged.
    #[test]
    fn batch_edit_rolls_back() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );

        let result = stage.batch_edit(&["root.usda", "weak.usda"], |edits| {
            sdf::PrimSpec::new(edits[0].data_mut(), "/FromRoot", sdf::Specifier::Def, "")?;
            // A property path is invalid for a prim spec, aborting the batch.
            sdf::PrimSpec::new(edits[1].data_mut(), "/Bad.attr", sdf::Specifier::Def, "")?;
            Ok(())
        });
        assert!(result.is_err());
        assert!(
            !stage.prim("/FromRoot")?.is_valid()?,
            "the staged root edit rolled back with the batch"
        );
        Ok(())
    }

    /// A dry run validates against composed state, so the seam takes the settled
    /// borrow: reaching it with an edit still queued trips the backstop rather
    /// than validating against a stale graph.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "settled composition access")]
    fn dry_run_requires_settled() {
        let stage = in_memory_stage().expect("stage");
        let root = stage.root_layer().identifier().to_string();
        let root_id = stage.layers().id_of(&root).expect("root layer id");
        while_queued(&stage, move |stage| {
            let _ = stage.author_layers_txn(
                &[root_id],
                None,
                false,
                |_ids, _edits| Ok::<(), StageAuthoringError>(()),
            );
        })
        .expect("direct edit commits");
    }

    /// A batch that authors nothing reports no change; the flag comes from the
    /// transaction, not from the batch being non-empty.
    #[test]
    fn batch_edit_no_op() -> Result<()> {
        let stage = in_memory_stage()?;
        let root = stage.root_layer().identifier().to_string();
        assert!(!stage.batch_edit(&[&root], |_edits| Ok(()))?);
        Ok(())
    }

    /// `batch_edit` rejects an unknown layer and a repeated one before authoring.
    #[test]
    fn batch_edit_bad_args() -> Result<()> {
        let stage = in_memory_stage()?;
        let root = stage.root_layer().identifier().to_string();
        assert!(matches!(
            stage.batch_edit(&["missing.usda"], |_| Ok(())),
            Err(StageAuthoringError::LayerNotFound { .. })
        ));
        assert!(matches!(
            stage.batch_edit(&[root.as_str(), root.as_str()], |_| Ok(())),
            Err(StageAuthoringError::DuplicateLayer { .. })
        ));
        Ok(())
    }

    /// A reference to a large text layer composes like any other when the
    /// traversal that reaches it reaches other targets too: the load pass
    /// that leaves the large one decoding opens it in a later pass.
    #[test]
    fn large_layer_beside_others() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            large_layer(&dir.path().join("big.usda"), 9, &[])?;
            fs::write(
                dir.path().join("small.usda"),
                "#usda 1.0\ndef \"Small\" {\n    def \"Child\" {}\n}\n",
            )?;
            fs::write(
                dir.path().join("root.usda"),
                "#usda 1.0\ndef \"A\" (references = @big.usda@</Big>) {}\ndef \"B\" (references = @small.usda@</Small>) {}\n",
            )?;
            let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
            assert_eq!(
                traversed(&stage, PrimPredicate::DEFAULT)?,
                ["/A", "/A/Child", "/B", "/B/Child"]
            );
            Ok(())
        })
    }

    /// A large text layer that is all a query's loads have to open is opened
    /// once its decode ends.
    #[test]
    fn large_layer_alone() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            large_layer(&dir.path().join("big.usda"), 9, &[])?;
            fs::write(
                dir.path().join("root.usda"),
                "#usda 1.0\ndef \"A\" (references = @big.usda@</Big>) {}\ndef \"C\" (references = @big.usda@</Big>) {}\n",
            )?;
            let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
            assert_eq!(
                traversed(&stage, PrimPredicate::DEFAULT)?,
                ["/A", "/A/Child", "/C", "/C/Child"]
            );
            Ok(())
        })
    }

    /// A large layer whose decode in the query's scope panics is read by its
    /// load, on the calling thread, and composes: the query does not decode
    /// it in the scope again.
    #[cfg(feature = "rayon")]
    #[test]
    fn large_layer_decode_panics() -> Result<()> {
        /// Text read as `.usda`, whose decode panics on a thread of the
        /// pool.
        struct PoolPanic;

        impl sdf::FileFormat for PoolPanic {
            fn format_id(&self) -> tf::Token {
                "poolPanic".into()
            }

            fn extensions(&self) -> &[&str] {
                &["poolpanic"]
            }

            fn reads_own_bytes(&self) -> bool {
                true
            }

            fn decodes_eagerly(&self) -> bool {
                true
            }

            fn read_bytes(
                &self,
                bytes: ar::AssetBuffer,
                source_name: &str,
            ) -> Result<sdf::LayerData, sdf::FormatError> {
                assert!(rayon::current_thread_index().is_none(), "decoded on the pool");
                usda::UsdaFileFormat.read_bytes(bytes, source_name)
            }

            fn write(
                &self,
                data: &dyn sdf::AbstractData,
                sink: &mut dyn sdf::WriteSeek,
                args: &sdf::FileFormatArgs,
            ) -> Result<(), sdf::FormatError> {
                usda::UsdaFileFormat.write(data, sink, args)
            }
        }

        static POOL_PANIC: PoolPanic = PoolPanic;
        // The test thread is outside the global pool, so the load's read runs
        // on it and only the decode in the scope runs on the pool. A pool of
        // one thread defers nothing.
        if !tf::par::is_parallel() {
            return Ok(());
        }
        let dir = tempfile::tempdir()?;
        large_layer(&dir.path().join("big.poolpanic"), 9, &[])?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"A\" (references = @big.poolpanic@</Big>) {}\n",
        )?;
        let stage = Stage::builder()
            .format(&POOL_PANIC)
            .open(dir.path().join("root.usda").to_string_lossy())?;
        assert_eq!(traversed(&stage, PrimPredicate::DEFAULT)?, ["/A", "/A/Child"]);
        Ok(())
    }

    /// Text read as `.usda` from a `.counted` file, decoding eagerly, which
    /// records the source of every decode in [`COUNTED_DECODES`].
    struct Counted;

    /// The one [`Counted`] format the tests give their stages.
    static COUNTED: Counted = Counted;

    /// The sources [`Counted`] has decoded, in every test.
    static COUNTED_DECODES: Mutex<Vec<String>> = Mutex::new(Vec::new());

    impl sdf::FileFormat for Counted {
        fn format_id(&self) -> tf::Token {
            "counted".into()
        }

        fn extensions(&self) -> &[&str] {
            &["counted"]
        }

        fn reads_own_bytes(&self) -> bool {
            true
        }

        fn decodes_eagerly(&self) -> bool {
            true
        }

        fn read_bytes(&self, bytes: ar::AssetBuffer, source_name: &str) -> Result<sdf::LayerData, sdf::FormatError> {
            tf::lock(&COUNTED_DECODES).push(source_name.to_owned());
            usda::UsdaFileFormat.read_bytes(bytes, source_name)
        }

        fn write(
            &self,
            data: &dyn sdf::AbstractData,
            sink: &mut dyn sdf::WriteSeek,
            args: &sdf::FileFormatArgs,
        ) -> Result<(), sdf::FormatError> {
            usda::UsdaFileFormat.write(data, sink, args)
        }
    }

    /// How many times [`Counted`] has decoded the file `name` in `dir`.
    fn decodes(dir: &FsPath, name: &str) -> usize {
        let dir = dir
            .file_name()
            .map(|dir| dir.to_string_lossy().into_owned())
            .unwrap_or_default();
        tf::lock(&COUNTED_DECODES)
            .iter()
            .filter(|source| source.contains(&dir) && ar::split_file_name(source).1 == name)
            .count()
    }

    /// A stage over `root.usda` in `dir`, reading [`Counted`] layers.
    fn counted_stage(dir: &FsPath, root: &str) -> Result<Stage> {
        fs::write(dir.join("root.usda"), root)?;
        Stage::builder()
            .format(&COUNTED)
            .open(dir.join("root.usda").to_string_lossy())
    }

    /// A large layer a query references, and names as the sublayer of another
    /// layer it references, decodes once: the stack that names it opens once
    /// its decode has ended.
    #[test]
    fn large_sublayer_decodes_once() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            large_layer(&dir.path().join("big.counted"), 9, &[])?;
            fs::write(
                dir.path().join("small.usda"),
                "#usda 1.0\n(\n    subLayers = [@big.counted@]\n)\ndef \"Small\" {}\n",
            )?;
            let stage = counted_stage(
                dir.path(),
                "#usda 1.0\ndef \"A\" (references = @big.counted@</Big>) {}\ndef \"B\" (references = @small.usda@</Small>) {}\n",
            )?;
            assert_eq!(traversed(&stage, PrimPredicate::DEFAULT)?, ["/A", "/A/Child", "/B"]);
            assert_eq!(decodes(dir.path(), "big.counted"), 1);
            Ok(())
        })
    }

    /// Two layers a query references that share a sublayer naming a large
    /// layer it references both wait for that layer's decode, which runs
    /// once.
    #[test]
    fn large_sublayer_shared() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            large_layer(&dir.path().join("big.counted"), 9, &[])?;
            fs::write(
                dir.path().join("mid.usda"),
                "#usda 1.0\n(\n    subLayers = [@big.counted@]\n)\n",
            )?;
            for name in ["one", "two"] {
                fs::write(
                    dir.path().join(format!("{name}.usda")),
                    format!("#usda 1.0\n(\n    subLayers = [@mid.usda@]\n)\ndef \"{name}\" {{}}\n"),
                )?;
            }
            let stage = counted_stage(
                dir.path(),
                "#usda 1.0\ndef \"A\" (references = @big.counted@</Big>) {}\n\
                 def \"B\" (references = @one.usda@</one>) {}\n\
                 def \"C\" (references = @two.usda@</two>) {}\n",
            )?;
            assert_eq!(
                traversed(&stage, PrimPredicate::DEFAULT)?,
                ["/A", "/A/Child", "/B", "/C"]
            );
            assert_eq!(decodes(dir.path(), "big.counted"), 1);
            Ok(())
        })
    }

    /// Large layers a query references, two of them naming the third as a
    /// sublayer, all compose, each decoded once: a layer whose stack waits
    /// for another keeps its decode for the round that opens it.
    #[test]
    fn large_layers_chained() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            large_layer(&dir.path().join("a.counted"), 9, &["c.counted"])?;
            large_layer(&dir.path().join("b.counted"), 9, &["c.counted"])?;
            large_layer(&dir.path().join("c.counted"), 9, &[])?;
            let stage = counted_stage(
                dir.path(),
                "#usda 1.0\ndef \"A\" (references = @a.counted@</Big>) {}\n\
                 def \"B\" (references = @b.counted@</Big>) {}\n\
                 def \"C\" (references = @c.counted@</Big>) {}\n",
            )?;
            assert_eq!(
                traversed(&stage, PrimPredicate::DEFAULT)?,
                ["/A", "/A/Child", "/B", "/B/Child", "/C", "/C/Child"]
            );
            for name in ["a.counted", "b.counted", "c.counted"] {
                assert_eq!(decodes(dir.path(), name), 1, "{name}");
            }
            Ok(())
        })
    }

    /// Removing a sublayer frees it with the edit.
    #[test]
    fn removed_sublayer_frees() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\n",
        )?;
        fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"S\" {}\n")?;
        let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
        assert_eq!(stage.layer_count(), 2);
        let root = stage.root_layer().identifier().to_owned();
        assert!(stage.remove_layer(&root, "./sub.usda")?);
        assert_eq!(stage.layer_count(), 1);
        Ok(())
    }

    /// Two copies of `lib/a.usda`: a stage's registry holds the one a search
    /// context finds in `high/`, and a root under the empty context, whose
    /// resolver searches `low/`, names `lib/a.usda` and that `high/` file by
    /// its absolute path. Each copy defines `/P.x`, `low` as 1 and `high` as
    /// 2, with `/Low` or `/High` beside it.
    struct Copies {
        /// The directory holding both copies and the root.
        dir: tempfile::TempDir,
        /// The registry the stage opens on.
        registry: sdf::LayerRegistry,
        /// The `high/` copy, held as the search context opened it.
        high: sdf::LayerHandle,
        /// The root layer.
        root: String,
    }

    impl Copies {
        /// The copies under a root `root` writes, given the absolute path of
        /// the `high/` copy.
        fn new(root: impl FnOnce(&str) -> String) -> Result<Self> {
            let dir = tempfile::tempdir()?;
            for (shelf, name, x) in [("low", "Low", 1), ("high", "High", 2)] {
                let lib = dir.path().join(shelf).join("lib");
                fs::create_dir_all(&lib)?;
                fs::write(
                    lib.join("a.usda"),
                    format!("#usda 1.0\n\ndef \"P\"\n{{\n    double x = {x}\n}}\n\ndef \"{name}\"\n{{\n}}\n"),
                )?;
            }
            let (registry, high) = Self::registry(dir.path())?;
            let high_path = dir.path().join("high/lib/a.usda").to_string_lossy().replace('\\', "/");
            let path = dir.path().join("root.usda");
            fs::write(&path, root(&high_path))?;
            Ok(Self {
                dir,
                registry,
                high,
                root: path.to_string_lossy().into_owned(),
            })
        }

        /// A registry whose resolver searches `dir`'s `low/`, holding the
        /// `high/` copy of `lib/a.usda` as a context searching `high/` opened
        /// it.
        fn registry(dir: &FsPath) -> Result<(sdf::LayerRegistry, sdf::LayerHandle)> {
            let resolver = ar::DefaultResolver::with_search_paths([dir.join("low")]);
            let registry = sdf::LayerRegistry::new(Box::new(resolver));
            let context = ar::ResolverContext::new().with(ar::DefaultResolverContext::new([dir.join("high")]));
            let high = registry.find_or_open("lib/a.usda", &context)?.expect("resolves");
            Ok((registry, high))
        }

        /// A stage over the same root and files on a registry of its own, and
        /// the `high/` copy it holds.
        fn mirror(&self) -> Result<(Stage, sdf::LayerHandle)> {
            let (registry, high) = Self::registry(self.dir.path())?;
            Ok((Stage::builder().registry(registry).open(&self.root)?, high))
        }

        /// A root sublayering `first` and then `second`.
        fn sublayers(first: &str, second: &str) -> String {
            format!("#usda 1.0\n(\n    subLayers = [\n        @{first}@,\n        @{second}@\n    ]\n)\n")
        }

        /// A root sublayering the bare path and then the `high/` copy.
        fn bare_first(high: &str) -> String {
            Self::sublayers("lib/a.usda", high)
        }

        /// The real path of the `high/` copy, which names it on a stage.
        fn high_path(&self) -> &str {
            self.high.resolved_path().expect("read from a file")
        }

        /// A stage on the registry over the root.
        fn stage(&self) -> Result<Stage> {
            Stage::builder().registry(self.registry.clone()).open(&self.root)
        }

        /// `/P.x` as the copy `stage` holds at `name` authors it.
        fn x(stage: &Stage, name: &str) -> Result<f64> {
            let layer = stage.layer(name)?.expect("the stage holds the copy");
            let layer = layer.borrow();
            let spec = layer.attribute("/P.x")?.expect("the copy authors x");
            Ok(spec
                .default()
                .expect("x has a default")
                .try_as_double()
                .expect("x is a double"))
        }

        /// How many of `stage`'s layers take the shared identifier.
        fn shared(stage: &Stage) -> usize {
            stage
                .layer_identifiers()
                .iter()
                .filter(|id| *id == "lib/a.usda")
                .count()
        }
    }

    /// A stage composing two layers that share an identifier keeps both
    /// layers' opinions, the one held under another context included.
    #[test]
    fn copies_both_compose() -> Result<()> {
        for (root, x) in [
            (Copies::bare_first as fn(&str) -> String, 1.0),
            (|high: &str| Copies::sublayers(high, "lib/a.usda"), 2.0),
        ] {
            let copies = Copies::new(root)?;
            let stage = copies.stage()?;
            assert!(stage.prim("/Low")?.is_valid()?, "the bare-path copy composes");
            assert!(stage.prim("/High")?.is_valid()?, "the absolute-path copy composes");
            let shared = Copies::shared(&stage);
            assert_eq!(shared, 2, "two layers: {:?}", stage.layer_identifiers());
            assert_eq!(
                stage.attribute("/P.x")?.get::<f64>()?,
                Some(x),
                "the first sublayer is stronger"
            );
            let high = stage
                .layer(copies.high_path())?
                .expect("the absolute path names the high copy");
            assert!(high == copies.high, "the stage holds the registry's high copy");
            assert_eq!(
                Copies::x(&stage, "lib/a.usda")?,
                1.0,
                "the identifier names the bare-path copy"
            );
        }
        Ok(())
    }

    /// An edit target the stage builds for the absolute-path copy writes to
    /// it, not to the copy its identifier names on the stage.
    #[test]
    fn copies_edit_lands() -> Result<()> {
        let copies = Copies::new(Copies::bare_first)?;
        let stage = copies.stage()?;
        let target = stage
            .edit_target_for_local_layer(copies.high_path())
            .expect("the high copy is local");
        {
            let _context = stage.edit_context(target)?;
            stage.attribute("/P.x")?.set(5.0)?;
        }
        assert_eq!(Copies::x(&stage, copies.high_path())?, 5.0);
        assert_eq!(Copies::x(&stage, "lib/a.usda")?, 1.0, "the bare-path copy is untouched");
        Ok(())
    }

    /// An edit of the absolute-path copy undoes on that copy.
    #[test]
    fn copies_edit_undoes() -> Result<()> {
        let copies = Copies::new(Copies::bare_first)?;
        let stage = usd::UndoStage::from(copies.stage()?);
        let target = stage
            .edit_target_for_local_layer(copies.high_path())
            .expect("the high copy is local");
        stage.set_edit_target(target)?;
        stage.attribute("/P.x")?.set(5.0)?;
        assert_eq!(Copies::x(&stage, copies.high_path())?, 5.0);
        assert!(stage.undo()?);
        assert_eq!(Copies::x(&stage, copies.high_path())?, 2.0, "the edit is undone");
        assert_eq!(Copies::x(&stage, "lib/a.usda")?, 1.0, "the bare-path copy is untouched");
        Ok(())
    }

    /// An edit target for a reference to the absolute-path copy writes to
    /// that copy.
    #[test]
    fn copies_arc_target() -> Result<()> {
        let copies = Copies::new(|high| {
            format!(
                "#usda 1.0\n\ndef \"A\" (\n    references = @lib/a.usda@</P>\n)\n{{\n}}\n\n\
                 def \"B\" (\n    references = @{high}@</P>\n)\n{{\n}}\n"
            )
        })?;
        let stage = copies.stage()?;
        assert_eq!(stage.attribute("/A.x")?.get::<f64>()?, Some(1.0));
        assert_eq!(stage.attribute("/B.x")?.get::<f64>()?, Some(2.0));
        let target = stage.edit_target_for_node(&sdf::path("/B")?, EditTargetArc::Reference)?;
        assert_eq!(target.layer_identifier(), "lib/a.usda");
        {
            let _context = stage.edit_context(target)?;
            stage.attribute("/B.x")?.set(5.0)?;
        }
        assert_eq!(stage.attribute("/B.x")?.get::<f64>()?, Some(5.0));
        assert_eq!(
            stage.attribute("/A.x")?.get::<f64>()?,
            Some(1.0),
            "the bare-path copy is untouched"
        );
        Ok(())
    }

    /// Muting the absolute-path copy leaves the bare-path copy composing, and
    /// the spelling `muted_layers` reports unmutes it.
    #[test]
    fn copies_mute_one() -> Result<()> {
        let copies = Copies::new(Copies::bare_first)?;
        let stage = copies.stage()?;
        stage.mute_layer(copies.high_path().to_owned());
        assert!(!stage.prim("/High")?.is_valid()?, "the muted copy contributes nothing");
        assert!(stage.prim("/Low")?.is_valid()?, "the other copy still composes");
        let shared = Copies::shared(&stage);
        assert_eq!(
            shared,
            1,
            "the muted copy left the graph: {:?}",
            stage.layer_identifiers()
        );
        let muted = stage.muted_layers();
        assert_eq!(muted.len(), 1, "{muted:?}");
        assert!(
            !stage.is_layer_muted("lib/a.usda"),
            "the identifier names the unmuted copy"
        );
        stage.unmute_layer(&muted[0]);
        assert!(stage.muted_layers().is_empty());
        assert!(stage.prim("/High")?.is_valid()?, "the unmuted copy composes again");
        assert!(stage.prim("/Low")?.is_valid()?);
        Ok(())
    }

    /// One transaction writing both copies at one spec path records a diff
    /// per copy, each read from and naming its own layer: replayed onto a
    /// mirror stage over the same files, each lands on its copy.
    #[test]
    fn copies_replay_both() -> Result<()> {
        let copies = Copies::new(Copies::bare_first)?;
        let stage = usd::ReplayStage::from(copies.stage()?);
        let high_path = copies.high_path().to_owned();
        stage.batch_edit(&["lib/a.usda", &high_path], |edits| {
            for (edit, x) in edits.iter_mut().zip([7.0, 8.0]) {
                edit.attribute_mut("/P.x")?.expect("x is authored").set_default(x)?;
            }
            Ok(())
        })?;
        let diffs = stage.diff();
        assert_eq!(diffs.len(), 2, "{diffs:?}");

        let (mirror, high) = copies.mirror()?;
        for diff in &diffs {
            mirror.apply_diff(diff, usd::ApplyMode::SourceLayer)?;
        }
        assert_eq!(Copies::x(&mirror, "lib/a.usda")?, 7.0);
        assert_eq!(
            Copies::x(&mirror, high.resolved_path().expect("read from a file"))?,
            8.0
        );
        Ok(())
    }
}
