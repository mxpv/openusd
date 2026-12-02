//! Layer muting: the layers a stage composes without, and their
//! opinions withdrawn and restored.

use super::Stage;

impl Stage {
    /// Mutes the layer with the given identifier so it contributes no opinions to
    /// composition — as if absent from every layer stack it participates in
    /// (C++ `UsdStage::MuteLayer` → `PcpCache::RequestLayerMuting`). Muting
    /// prunes the layer's whole sublayer subtree, not just the one layer.
    ///
    /// The muted layer, and the layers only it brought in, leave the stage, and
    /// the registry frees each unless something else holds it, as
    /// [`unload`](Self::unload) frees a payload's. Undo steps touching a layer
    /// that leaves are dropped. Staying are a layer with unsaved edits, the
    /// edit target's layer, one with no file to read it from again, the session
    /// layers the stage opened with (a sublayer added to one later leaves), and
    /// the root of a reference or payload target still composed. A layer a
    /// value clip reads stays for the clip alone, composing nothing. A sublayer
    /// muted at open ([`StageBuilder::mute`](super::StageBuilder::mute)) is not
    /// read. [`unmute_layer`](Self::unmute_layer) reads a freed layer from its
    /// file again. Called from a [`StageSink`](crate::usd::StageSink), the
    /// layers leave once the delivery that called it is over.
    ///
    /// The layer need not be loaded: muting an identifier the stage does not
    /// (yet) contain records it and takes effect if such a layer is later
    /// encountered. A loaded layer answers to its identifier and to the file it
    /// resolved to (a layer found through a resolver search directory keeps the
    /// search path as its identifier), and either spelling mutes, unmutes or
    /// queries the same layer. The session layer can be muted; the root layer
    /// cannot (it "would lead to empty layer stacks", matching C++), so a
    /// request to mute it is ignored and `is_layer_muted` stays false for the
    /// root.
    ///
    /// This implements Pcp/Stage-level muting. Sdf-level layer muting
    /// (`SdfLayer::SetMuted`, a process-global data swap) is a separate feature
    /// and is not implemented.
    ///
    /// Panics from inside an [`edit`](crate::sdf::LayerHandle::edit) of a layer
    /// on the stage's registry, and from user code (a resolver, a file format)
    /// composition runs while it reads the stage's layers.
    pub fn mute_layer(&self, identifier: impl Into<String>) {
        self.composition
            .apply_mute(|graph| graph.mute_layer(identifier.into()), true, self);
    }

    /// Unmutes the layer with the given identifier, restoring its opinions to
    /// composition (C++ `UsdStage::UnmuteLayer`).
    ///
    /// Panics from inside an [`edit`](crate::sdf::LayerHandle::edit) of a layer
    /// on the stage's registry, and from user code (a resolver, a file format)
    /// composition runs while it reads the stage's layers.
    pub fn unmute_layer(&self, identifier: &str) {
        self.composition
            .apply_mute(|graph| graph.unmute_layer(identifier), false, self);
    }

    /// Whether the layer with the given identifier is currently muted.
    pub fn is_layer_muted(&self, identifier: &str) -> bool {
        self.layers().is_layer_muted(identifier)
    }

    /// The currently muted layer identifiers, sorted for a deterministic result.
    pub fn muted_layers(&self) -> Vec<String> {
        self.layers().muted_layers()
    }
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::fs;
    use std::rc::Rc;

    use crate::usd::sink::StageSink;
    use crate::usd::stage::tests::{
        MakeStage, edit_layer, layer_named, opinion_layer, payload_fixture, read_ax, shared_fixture, sublayer_layers,
    };
    use crate::{Result, ar, pcp, sdf, usd, vt};

    use super::*;

    /// Muting a sublayer suppresses its opinions, so a stronger value falls back
    /// to the weaker sublayer; unmuting restores the stronger opinion.
    #[test]
    fn mute_sublayer_drops_opinions() -> Result<()> {
        let stage = Stage::builder().make_stage(
            sublayer_layers(&[("strong.usda", 9.0), ("weak.usda", 5.0)])?,
            0,
            pcp::Diagnostics::default(),
        );
        assert_eq!(read_ax(&stage)?, Some(9.0));

        stage.mute_layer("strong.usda");
        assert!(stage.is_layer_muted("strong.usda"));
        assert_eq!(read_ax(&stage)?, Some(5.0), "value falls back to the weaker sublayer");

        stage.unmute_layer("strong.usda");
        assert!(!stage.is_layer_muted("strong.usda"));
        assert_eq!(read_ax(&stage)?, Some(9.0), "unmuting restores the stronger opinion");
        Ok(())
    }

    /// An anonymous root's mute of an in-memory sublayer's bare name, made
    /// once the sublayer is loaded, names that layer, as the sublayer entry
    /// names it.
    #[test]
    fn mute_bare_loaded() -> Result<()> {
        let mut layers = sublayer_layers(&[("strong.usda", 9.0), ("weak.usda", 5.0)])?;
        let mut root = sdf::Layer::new_anonymous("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["strong.usda", "weak.usda"]);
        });
        layers[0] = root;
        let stage = Stage::builder().make_stage(layers, 0, pcp::Diagnostics::default());
        assert_eq!(read_ax(&stage)?, Some(9.0));

        stage.mute_layer("strong.usda");
        assert!(stage.is_layer_muted("strong.usda"));
        assert_eq!(read_ax(&stage)?, Some(5.0), "the bare name mutes the loaded layer");
        stage.unmute_layer("strong.usda");
        assert_eq!(read_ax(&stage)?, Some(9.0));
        Ok(())
    }

    /// An attribute query on the pseudo-root leaves no empty path in the index
    /// cache, so a later mute and unmute do not panic dropping it.
    #[test]
    fn mute_after_root_query() -> Result<()> {
        let stage = Stage::builder().make_stage(
            sublayer_layers(&[("strong.usda", 9.0), ("weak.usda", 5.0)])?,
            0,
            pcp::Diagnostics::default(),
        );
        for name in ["purpose", "visibility"] {
            assert!(stage.prim("/")?.attribute(name).get::<vt::Value>()?.is_none());
        }

        stage.mute_layer("strong.usda");
        assert_eq!(read_ax(&stage)?, Some(5.0));
        stage.unmute_layer("strong.usda");
        assert_eq!(read_ax(&stage)?, Some(9.0));
        Ok(())
    }

    /// Muting a session layer suppresses its pseudo-root stage metadata too, so
    /// `startTimeCode` falls back to the root layer's opinion.
    #[test]
    fn mute_session_metadata() -> Result<()> {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        edit_layer(&mut session, |e| {
            e.set_start_time_code(10.0).unwrap();
        });
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.set_start_time_code(1.0).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![session, root], 1, pcp::Diagnostics::default());
        assert_eq!(stage.start_time_code(), 10.0, "the session opinion wins");

        stage.mute_layer("session.usda");
        assert_eq!(
            stage.start_time_code(),
            1.0,
            "muting the session falls back to the root opinion"
        );
        Ok(())
    }

    /// Muting a session layer prunes its whole sublayer subtree, not just the
    /// session layer itself, so a sublayer's opinion disappears too.
    #[test]
    fn mute_session_prunes_subtree() -> Result<()> {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        edit_layer(&mut session, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["subsession.usda"]);
        });
        let subsession = opinion_layer("subsession.usda", 7.0)?;
        let root = sdf::Layer::new_in_memory("root.usda");
        let stage = Stage::builder().make_stage(vec![session, subsession, root], 2, pcp::Diagnostics::default());
        assert_eq!(read_ax(&stage)?, Some(7.0), "the session sublayer contributes");

        stage.mute_layer("session.usda");
        assert_eq!(
            read_ax(&stage)?,
            None,
            "muting the session layer prunes its sublayer subtree"
        );

        stage.unmute_layer("session.usda");
        assert_eq!(read_ax(&stage)?, Some(7.0), "unmuting restores the subtree");
        Ok(())
    }

    /// Muting a session layer prunes the session descendants its `${VAR}` sublayers
    /// bring in, not only the layers a plain sublayer names. The session root's
    /// `CHILD` variable expands to `strong.usda`; muting the session root must drop
    /// `strong.usda` from the composed stack even though the edge is an expression the
    /// context-free graph does not carry.
    #[test]
    fn mute_session_expr_subtree() -> Result<()> {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        edit_layer(&mut session, |e| {
            let mut pr = e.pseudo_root_mut().unwrap();
            pr.set_expression_variables(HashMap::from([(
                "CHILD".to_string(),
                vt::Value::String("strong".into()),
            )]));
            pr.set_sublayers([r#"`"${CHILD}.usda"`"#]);
        });
        let stage = Stage::builder().make_stage(
            vec![
                session,
                opinion_layer("strong.usda", 2.0)?,
                opinion_layer("root.usda", 1.0)?,
            ],
            2,
            pcp::Diagnostics::default(),
        );
        assert_eq!(
            read_ax(&stage)?,
            Some(2.0),
            "the expression-resolved session sublayer contributes"
        );

        stage.mute_layer("session.usda");
        assert_eq!(
            read_ax(&stage)?,
            Some(1.0),
            "muting the session root drops its expression-resolved sublayer subtree, so the root wins"
        );

        stage.unmute_layer("session.usda");
        assert_eq!(read_ax(&stage)?, Some(2.0), "unmuting restores the expression subtree");
        Ok(())
    }

    /// The pruned session subtree follows expression edges below a muted *intermediate*
    /// session layer too. `mid` (a plain session sublayer) expands `${CHILD}` — a
    /// variable authored on the session root — to `strong.usda`; muting `mid` drops
    /// `strong.usda` with it.
    #[test]
    fn mute_intermediate_expr_subtree() -> Result<()> {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        edit_layer(&mut session, |e| {
            let mut pr = e.pseudo_root_mut().unwrap();
            pr.set_expression_variables(HashMap::from([(
                "CHILD".to_string(),
                vt::Value::String("strong".into()),
            )]));
            pr.set_sublayers(["mid.usda"]);
        });
        let mut mid = sdf::Layer::new_in_memory("mid.usda");
        edit_layer(&mut mid, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${CHILD}.usda"`"#]);
        });
        let stage = Stage::builder().make_stage(
            vec![
                session,
                mid,
                opinion_layer("strong.usda", 2.0)?,
                opinion_layer("root.usda", 1.0)?,
            ],
            3,
            pcp::Diagnostics::default(),
        );
        assert_eq!(
            read_ax(&stage)?,
            Some(2.0),
            "the expression sublayer under mid contributes"
        );

        stage.mute_layer("mid.usda");
        assert_eq!(
            read_ax(&stage)?,
            Some(1.0),
            "muting mid drops the strong.usda it expands to"
        );
        Ok(())
    }

    /// Unmuting a layer selected only through a stack variable invalidates the prim
    /// indices composed against its stack. The root's `${V}` sublayer resolves to
    /// `strong.usda`, which contributes the child prim `/A/Child`; that edge is absent
    /// from the context-free graph, so the mute fanout must still reach the root layer,
    /// or the cached-miss index for `/A/Child` keeps it absent after `strong` returns.
    #[test]
    fn unmute_expr_sublayer_recomposes() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            let mut pr = e.pseudo_root_mut().unwrap();
            pr.set_expression_variables(HashMap::from([("V".to_string(), vt::Value::String("strong".into()))]));
            pr.set_sublayers([r#"`"${V}.usda"`"#, "weak.usda"]);
        });
        let mut strong = sdf::Layer::new_in_memory("strong.usda");
        edit_layer(&mut strong, |e| {
            sdf::AttributeSpec::new(e.data_mut(), "/A/Child.y", "double", sdf::Variability::Varying, true)
                .unwrap()
                .set_default(vt::Value::Double(5.0))
                .expect("value fits the declared type");
        });
        let stage = Stage::builder().make_stage(
            vec![root, strong, opinion_layer("weak.usda", 1.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        assert!(
            stage.prim("/A/Child")?.is_valid()?,
            "the expression sublayer strong.usda contributes /A/Child"
        );

        stage.mute_layer("strong.usda");
        assert!(
            !stage.prim("/A/Child")?.is_valid()?,
            "muting strong.usda removes its /A/Child"
        );

        stage.unmute_layer("strong.usda");
        assert!(
            stage.prim("/A/Child")?.is_valid()?,
            "unmuting recomposes the index so /A/Child, selected via the expression sublayer, returns"
        );
        Ok(())
    }

    /// A session-layer opinion disappears when the session layer is muted.
    #[test]
    fn mute_session_layer() -> Result<()> {
        let session = opinion_layer("session.usda", 7.0)?;
        let root = sdf::Layer::new_in_memory("root.usda");
        let stage = Stage::builder().make_stage(vec![session, root], 1, pcp::Diagnostics::default());
        assert_eq!(read_ax(&stage)?, Some(7.0));

        stage.mute_layer("session.usda");
        assert_eq!(read_ax(&stage)?, None, "the muted session layer contributes nothing");
        Ok(())
    }

    /// Muting the root layer is rejected: it stays unmuted and composition is
    /// unchanged.
    #[test]
    fn mute_root_rejected() -> Result<()> {
        let stage = Stage::builder().make_stage(vec![opinion_layer("root.usda", 3.0)?], 0, pcp::Diagnostics::default());
        let root_id = stage.root_layer().identifier().to_string();

        stage.mute_layer(root_id.clone());
        assert!(!stage.is_layer_muted(&root_id), "the root layer cannot be muted");
        assert!(stage.muted_layers().is_empty());
        assert_eq!(read_ax(&stage)?, Some(3.0), "composition is unchanged");
        Ok(())
    }

    /// Muting a sublayer that itself has sublayers prunes the whole subtree.
    #[test]
    fn mute_prunes_subtree() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["mid.usda"]);
        });
        let mut mid = sdf::Layer::new_in_memory("mid.usda");
        edit_layer(&mut mid, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["leaf.usda"]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, mid, opinion_layer("leaf.usda", 5.0)?],
            0,
            pcp::Diagnostics::default(),
        );
        assert_eq!(read_ax(&stage)?, Some(5.0));

        stage.mute_layer("mid.usda");
        assert_eq!(read_ax(&stage)?, None, "the muted layer's whole subtree is pruned");

        stage.unmute_layer("mid.usda");
        assert_eq!(read_ax(&stage)?, Some(5.0));
        Ok(())
    }

    /// Muting drops the indices that read the muted layer, so an
    /// [`AttributeQuery`] built before the mute returns the new composed value
    /// afterward: its stamp names a prim whose entry is gone.
    #[test]
    fn mute_retires_query() -> Result<()> {
        let stage = Stage::builder().make_stage(
            sublayer_layers(&[("strong.usda", 9.0), ("weak.usda", 5.0)])?,
            0,
            pcp::Diagnostics::default(),
        );
        let query = stage.attribute("/A.x")?.query();
        assert_eq!(query.get_at::<f64>(crate::usd::TimeCode::new(0.0))?, Some(9.0));

        stage.mute_layer("strong.usda");
        assert_eq!(
            query.get_at::<f64>(crate::usd::TimeCode::new(0.0))?,
            Some(5.0),
            "the pre-mute query reflects the post-mute value"
        );
        Ok(())
    }

    /// Muting an identifier not present in the stage stores it without panicking
    /// and leaves composition unchanged.
    #[test]
    fn mute_unknown_identifier_noop() -> Result<()> {
        let stage = Stage::builder().make_stage(vec![opinion_layer("root.usda", 3.0)?], 0, pcp::Diagnostics::default());
        stage.mute_layer("nonexistent.usda");
        assert!(stage.is_layer_muted("nonexistent.usda"));
        assert_eq!(read_ax(&stage)?, Some(3.0), "an unmatched mute changes nothing");
        Ok(())
    }

    /// `mute_layer` / `unmute_layer` are reflected by `is_layer_muted` and
    /// `muted_layers`.
    #[test]
    fn muted_layers_roundtrip() -> Result<()> {
        let stage = Stage::builder().make_stage(
            sublayer_layers(&[("a.usda", 1.0), ("b.usda", 2.0)])?,
            0,
            pcp::Diagnostics::default(),
        );
        stage.mute_layer("a.usda");
        stage.mute_layer("b.usda");
        assert_eq!(stage.muted_layers(), vec!["a.usda".to_string(), "b.usda".to_string()]);
        assert!(stage.is_layer_muted("a.usda"));

        stage.unmute_layer("a.usda");
        assert_eq!(stage.muted_layers(), vec!["b.usda".to_string()]);
        assert!(!stage.is_layer_muted("a.usda"));
        Ok(())
    }

    /// Muting an identifier before its layer is loaded takes effect once a later
    /// `insert_layer` interns a matching layer; unmuting restores it.
    #[test]
    fn mute_before_load_excludes() -> Result<()> {
        let stage = Stage::builder().in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();

        stage.mute_layer("late.usda");
        assert!(stage.is_layer_muted("late.usda"));

        stage.insert_layer(
            &root_id,
            0,
            opinion_layer("late.usda", 5.0)?,
            sdf::LayerOffset::IDENTITY,
        )?;
        assert_eq!(
            read_ax(&stage)?,
            None,
            "a layer muted before loading is excluded once interned"
        );

        stage.unmute_layer("late.usda");
        assert_eq!(read_ax(&stage)?, Some(5.0), "unmuting restores the now-loaded layer");
        Ok(())
    }

    /// An anonymous layer is muted by its `anon:` identifier even in a filesystem
    /// stage: it has no asset-resolvable location, so canonicalization passes the
    /// identifier through (C++ `_GetCanonicalLayerId`) rather than anchoring it
    /// against the root.
    #[test]
    fn mute_anonymous_sublayer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root_path = dir.path().join("root.usda");
        std::fs::write(&root_path, "#usda 1.0\n")?;
        let stage = Stage::open(root_path.to_str().unwrap())?;
        let root_id = stage.root_layer().identifier().to_string();

        let mut anon = sdf::Layer::new_anonymous("opinion.usda");
        edit_layer(&mut anon, |e| {
            sdf::AttributeSpec::new(e.data_mut(), "/A.x", "double", sdf::Variability::Varying, true)
                .unwrap()
                .set_default(vt::Value::Double(5.0))
                .expect("value fits the declared type");
        });
        let anon_id = anon.identifier().to_string();
        stage.insert_layer(&root_id, 0, anon, sdf::LayerOffset::IDENTITY)?;
        assert_eq!(read_ax(&stage)?, Some(5.0), "the anonymous sublayer contributes");

        stage.mute_layer(anon_id.clone());
        assert!(
            stage.is_layer_muted(&anon_id),
            "the anonymous layer reads as muted by its id"
        );
        assert_eq!(
            read_ax(&stage)?,
            None,
            "muting the anonymous sublayer drops its opinion"
        );

        stage.unmute_layer(&anon_id);
        assert_eq!(read_ax(&stage)?, Some(5.0), "unmuting restores it");
        Ok(())
    }

    /// Muting a layer frees it, and unmuting reads it again.
    #[test]
    fn mute_frees_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder().registry(registry.clone()).open(&root)?;
        assert!(stage.prim("/Sub")?.is_valid()?);
        let weak = layer_named(&stage, "sub.usda");
        stage.mute_layer(weak.as_str());
        assert_eq!(stage.layer_count(), 1, "the muted layer left the stage");
        assert!(registry.find(&weak, None)?.is_none(), "and the registry");
        assert!(stage.is_layer_muted(&weak), "it stays muted");
        assert!(!stage.prim("/Sub")?.is_valid()?);
        stage.unmute_layer(&weak);
        assert!(stage.prim("/Sub")?.is_valid()?, "unmuted, it is read again");
        assert_eq!(stage.layer_count(), 2);
        Ok(())
    }

    /// A muted layer with unsaved edits stays, so unmuting it finds them.
    #[test]
    fn mute_keeps_dirty() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        let weak = layer_named(&stage, "sub.usda");
        stage.edit_layer(&weak, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Unsaved", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.mute_layer(weak.as_str());
        assert_eq!(stage.layer_count(), 2, "the dirty layer stays");
        stage.unmute_layer(&weak);
        assert!(stage.prim("/Unsaved")?.is_valid()?);
        Ok(())
    }

    /// A muted layer an undo step names stays until the history lets it go.
    #[test]
    fn mute_keeps_undo() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        let stage = usd::UndoStage::from(Stage::open(&root)?);
        let weak = layer_named(&stage, "sub.usda");
        stage.edit_layer(&weak, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Saved", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.layer(&weak)?.expect("loaded").save()?;
        assert!(stage.can_undo());
        stage.mute_layer(weak.as_str());
        assert_eq!(stage.layer_count(), 2, "the undo step keeps the muted layer");
        assert!(stage.can_undo());
        stage.reset();
        assert_eq!(stage.layer_count(), 1, "released by the history, it leaves");
        stage.unmute_layer(&weak);
        assert!(stage.prim("/Saved")?.is_valid()?, "the saved edit reads back");
        Ok(())
    }

    /// Unmuting a sublayer its mute freed resyncs the prims it composes into.
    #[test]
    fn unmute_freed_resyncs() -> Result<()> {
        /// Each muting notice in order: the toggle itself, then what it
        /// recomposed, with whether it muted and what it resynced.
        type Notices = Rc<RefCell<Vec<(&'static str, bool, Vec<sdf::Path>)>>>;
        struct Log(Notices);
        impl StageSink for Log {
            fn layer_muting_changed(&self, _: &Stage, _: &str, muted: bool) {
                self.0.borrow_mut().push(("toggle", muted, Vec::new()));
            }
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                if let usd::Cause::Mute { muted, .. } = change.cause {
                    self.0.borrow_mut().push(("objects", *muted, change.resynced.to_vec()));
                }
            }
        }

        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        let stage = Stage::open(&root)?;
        let weak = layer_named(&stage, "sub.usda");
        let log = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Log(Rc::clone(&log)))?;
        stage.mute_layer(weak.as_str());
        assert!(!stage.prim("/Sub")?.is_valid()?, "composed while muted");
        assert_eq!(stage.layer_count(), 1);
        stage.unmute_layer(&weak);
        assert!(stage.prim("/Sub")?.is_valid()?);
        let log = log.borrow();
        let [.., toggle, (kind, muted, resynced)] = log.as_slice() else {
            panic!("the unmute notified twice: {log:?}");
        };
        assert_eq!(*toggle, ("toggle", false, Vec::new()), "the toggle comes first");
        assert_eq!((*kind, *muted), ("objects", false));
        assert!(!resynced.is_empty(), "the unmute resyncs what the layer reaches");
        Ok(())
    }

    /// A muted layer two spellings name keeps answering to both once freed,
    /// and unmuting by either reads it again.
    #[test]
    fn freed_mute_both_spellings() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"Sub\" {}\n")?;
        let absolute = dir.path().join("sub.usda").canonicalize()?;
        let absolute = absolute.to_str().expect("utf-8 path").to_owned();
        for unmute_by in ["sub.usda", absolute.as_str()] {
            let stage = Stage::builder()
                .resolver(ar::DefaultResolver::with_search_paths([dir.path()]))
                .in_memory("root.usda")?;
            let root_id = stage.root_layer().identifier().to_string();
            stage.edit_layer(&root_id, |e| {
                e.pseudo_root_mut()?.set_sublayers(["sub.usda"]);
                Ok(())
            })?;
            let mut other = sdf::Layer::new_in_memory("other.usda");
            edit_layer(&mut other, |e| {
                e.pseudo_root_mut().unwrap().set_sublayers([absolute.as_str()]);
            });
            stage.insert_layer(&root_id, 1, other, sdf::LayerOffset::IDENTITY)?;
            assert!(stage.prim("/Sub")?.is_defined()?);
            stage.mute_layer("sub.usda");
            assert_eq!(stage.layer_count(), 2, "sub.usda left the stage");
            assert!(stage.is_layer_muted("sub.usda"));
            assert!(stage.is_layer_muted(&absolute), "the other spelling reads muted");
            assert!(!stage.prim("/Sub")?.is_defined()?);
            stage.unmute_layer(unmute_by);
            assert!(stage.muted_layers().is_empty(), "unmuted by {unmute_by}");
            assert!(stage.prim("/Sub")?.is_defined()?, "read again");
        }
        Ok(())
    }

    /// Muting a session layer frees a sublayer added to it after the stage
    /// opened, though the session layer stays, and unmuting reads it again.
    #[test]
    fn session_mute_frees_child() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("root.usda"), "#usda 1.0\n")?;
        fs::write(dir.path().join("session.usda"), "#usda 1.0\n")?;
        fs::write(dir.path().join("extra.usda"), "#usda 1.0\ndef \"E\" {}\n")?;
        let stage = Stage::builder()
            .session_layer(dir.path().join("session.usda").to_string_lossy().into_owned())
            .open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        let session = layer_named(&stage, "session.usda");
        stage.edit_layer(&session, |e| {
            e.pseudo_root_mut()?.set_sublayers(["./extra.usda"]);
            Ok(())
        })?;
        assert!(stage.prim("/E")?.is_valid()?);
        assert_eq!(stage.layer_count(), 3);
        stage.mute_layer(session.as_str());
        assert_eq!(stage.layer_count(), 2, "the session layer stays, its sublayer leaves");
        assert!(!stage.prim("/E")?.is_valid()?);
        stage.unmute_layer(&session);
        assert!(stage.prim("/E")?.is_valid()?, "unmuted, the sublayer is read again");
        assert_eq!(stage.layer_count(), 3);
        Ok(())
    }

    /// Muting a sublayer frees only it: a payload layer whose prims the mute
    /// recomposes stays.
    #[test]
    fn mute_keeps_payload() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (root, _) = payload_fixture(dir.path())?;
        fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"Sub\" {}\n")?;
        let stage = Stage::open(&root)?;
        let root_id = stage.root_layer().identifier().to_string();
        stage.edit_layer(&root_id, |e| {
            e.pseudo_root_mut()?.set_sublayers(["./sub.usda"]);
            Ok(())
        })?;
        assert!(stage.prim("/Sub")?.is_valid()?);
        assert!(stage.prim("/P/C")?.is_valid()?);
        assert_eq!(stage.layer_count(), 3);
        stage.mute_layer(layer_named(&stage, "sub.usda"));
        assert_eq!(stage.layer_count(), 2, "the payload layer stays");
        assert!(stage.prim("/P/C")?.is_valid()?);
        Ok(())
    }

    /// A layer muted at open leaves the stage, and unmuting reads it.
    #[test]
    fn open_mute_unread() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        let sub = dir.path().join("sub.usda").to_str().expect("utf-8 path").to_owned();
        let stage = Stage::builder().mute([sub.as_str()]).open(&root)?;
        assert!(stage.is_layer_muted(&sub));
        assert_eq!(stage.layer_count(), 1, "the muted layer is not on the stage");
        stage.unmute_layer(&sub);
        assert!(stage.prim("/Sub")?.is_valid()?, "unmuted, it is read");
        assert_eq!(stage.layer_count(), 2);
        Ok(())
    }

    /// A builder mute of the root layer is ignored.
    #[test]
    fn open_mute_root_ignored() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        let stage = Stage::builder().mute([root.as_str()]).open(&root)?;
        assert!(stage.muted_layers().is_empty());
        assert!(stage.prim("/A")?.is_valid()?);
        assert!(stage.prim("/Sub")?.is_valid()?);
        Ok(())
    }

    /// A session layer muted at open stays, its sublayers unread, and
    /// unmuting composes them.
    #[test]
    fn open_mute_session() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = shared_fixture(dir.path())?;
        fs::write(
            dir.path().join("session.usda"),
            "#usda 1.0\n(\n    subLayers = [@./extra.usda@]\n)\n",
        )?;
        fs::write(dir.path().join("extra.usda"), "#usda 1.0\ndef \"E\" {}\n")?;
        let session = dir.path().join("session.usda").to_str().expect("utf-8 path").to_owned();
        let stage = Stage::builder()
            .session_layer(session.clone())
            .mute([session.as_str()])
            .open(&root)?;
        assert!(stage.is_layer_muted(&session));
        assert!(!stage.prim("/E")?.is_valid()?);
        assert_eq!(stage.layer_count(), 3, "the session layer, the root and its sublayer");
        stage.unmute_layer(&session);
        assert!(stage.prim("/E")?.is_valid()?, "unmuted, its sublayer is read");
        Ok(())
    }

    /// A freed muted layer joining again under another of its spellings is
    /// muted.
    #[test]
    fn freed_mute_rejoin() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("sub.usda"), "#usda 1.0\ndef \"Sub\" {}\n")?;
        let absolute = dir.path().join("sub.usda").canonicalize()?;
        let absolute = absolute.to_str().expect("utf-8 path").to_owned();
        let stage = Stage::builder()
            .resolver(ar::DefaultResolver::with_search_paths([dir.path()]))
            .in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        stage.edit_layer(&root_id, |e| {
            e.pseudo_root_mut()?.set_sublayers(["sub.usda"]);
            Ok(())
        })?;
        assert!(stage.prim("/Sub")?.is_defined()?);
        stage.mute_layer("sub.usda");
        assert_eq!(stage.layer_count(), 1, "sub.usda left the stage");
        let mut again = sdf::Layer::new_in_memory(absolute.as_str());
        edit_layer(&mut again, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Sub", sdf::Specifier::Def, "").unwrap();
        });
        stage.insert_layer(&root_id, 1, again, sdf::LayerOffset::IDENTITY)?;
        assert!(stage.is_layer_muted(&absolute));
        assert!(!stage.prim("/Sub")?.is_defined()?, "it joined muted");
        Ok(())
    }

    /// Muting a layer that is a reference target skips the arc without panicking
    /// (its `sublayer_stack` is empty); unmuting restores the referenced opinion.
    #[test]
    fn mute_reference_target() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/P", sdf::Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &sdf::path("/P").unwrap(),
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "target.usda".into(),
                    prim_path: sdf::path("/Target").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Target", sdf::Specifier::Def, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Target.x", "double", sdf::Variability::Varying, true)
                .unwrap()
                .set_default(vt::Value::Double(5.0))
                .expect("value fits the declared type");
        });

        let stage = Stage::builder().make_stage(vec![root, target], 0, pcp::Diagnostics::default());
        let read_px = |stage: &Stage| stage.attribute("/P.x")?.get_at::<f64>(crate::usd::TimeCode::new(0.0));
        assert_eq!(read_px(&stage)?, Some(5.0), "the reference brings /Target.x to /P.x");

        stage.mute_layer("target.usda");
        assert_eq!(
            read_px(&stage)?,
            None,
            "muting the reference target drops the arc without panic"
        );

        stage.unmute_layer("target.usda");
        assert_eq!(read_px(&stage)?, Some(5.0), "unmuting restores the referenced opinion");
        Ok(())
    }

    /// Toggling a reference target's mute recomposes only the prims that reach it:
    /// the referencing prim's index is dropped while a sibling that does not
    /// depend on the target keeps its cached index.
    #[test]
    fn mute_keeps_independent_index() -> Result<()> {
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
        // Force both prim indices into the cache.
        assert!(stage.prim(refp.clone())?.is_valid()?);
        assert!(stage.prim(indep.clone())?.is_valid()?);
        assert!(stage.is_indexed(&refp) && stage.is_indexed(&indep));

        let revisions = |stage: &Stage| (stage.index_revision(&refp), stage.index_revision(&indep));
        let before = revisions(&stage);
        stage.mute_layer("target.usda");
        let muted = revisions(&stage);
        assert_ne!(muted.0, before.0, "the referencing prim is recomposed");
        assert!(muted.0.is_some(), "settlement rebuilt it");
        assert_eq!(muted.1, before.1, "the independent prim keeps its cached index");

        stage.unmute_layer("target.usda");
        let unmuted = revisions(&stage);
        assert_ne!(unmuted.0, muted.0, "unmuting recomposes the referencing prim");
        assert_eq!(unmuted.1, before.1, "unmuting leaves the independent prim cached");
        Ok(())
    }

    /// A prim whose only opinion lives in a sublayer of the root composes into a
    /// single local node on the stage Root layer stack, which the reverse
    /// `layer → indices` map registers under every member layer the node spans
    /// (`session`, `root`, and the `child` sublayer). Muting `child` fans out to
    /// `{child, root}`, so the index is found through its `child` registration
    /// even though the stack's strongest member is the unaffected session layer.
    /// Registering only the stack's strongest member would leave this index stale.
    #[test]
    fn mute_sublayer_drops_root_stack_index() -> Result<()> {
        let session = sdf::Layer::new_in_memory("session.usda");
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["child.usda"]);
        });
        let mut child = sdf::Layer::new_in_memory("child.usda");
        edit_layer(&mut child, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/P", sdf::Specifier::Def, "").unwrap();
        });

        // session at index 0, root + its `child` sublayer after: /P's Root node
        // spans [session, root, child].
        let stage = Stage::builder().make_stage(vec![session, root, child], 1, pcp::Diagnostics::default());
        let p = sdf::path("/P")?;
        assert!(stage.prim(p.clone())?.is_valid()?);
        assert!(stage.is_indexed(&p), "the sublayer opinion composes and caches");

        stage.mute_layer("child.usda");
        assert!(
            !stage.is_indexed(&p),
            "muting the root sublayer holding /P's opinion drops the cached index"
        );
        Ok(())
    }
}
