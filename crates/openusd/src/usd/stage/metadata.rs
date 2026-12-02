//! Stage metadata: the time codes, color configuration, expression variables
//! and the like that the root and session layers hold, read and authored.

use std::collections::HashMap;

use crate::usd::composition;
use crate::usd::interp::InterpolationType;
use crate::usd::sink::{Cause, Payload};
use crate::{Result, pcp, sdf, tf, usd, vt};

use super::{Stage, StageAuthoringError};

impl Stage {
    /// Author `defaultPrim` on the stage's root layer.
    ///
    /// `defaultPrim` is a layer-level field that resolves from the root layer
    /// only (AOUSD §12.2.7), so this method always writes to the root layer
    /// regardless of the current [`EditTarget`](super::EditTarget). Mirrors C++
    /// `UsdStage::SetDefaultPrim` which routes through `GetRootLayer()`.
    ///
    /// `name` must name a prim, in either spelling — `"World"`, `"World/Char"`,
    /// or `"/World/Char"`. See [`sdf::LayerEdit::set_default_prim`].
    pub fn set_default_prim(&self, name: impl Into<String>) -> Result<(), StageAuthoringError> {
        let name = name.into();
        self.with_root_layer(|layer| {
            // The layer records the `defaultPrim` change, and deriving it skips
            // cache invalidation when the value isn't changing.
            layer.set_default_prim(name)?;
            Ok(())
        })
    }

    /// Authors the root layer's `customLayerData` dictionary. Mirrors C++
    /// `UsdStage::GetRootLayer()->SetCustomLayerData()`: the write targets the
    /// root layer regardless of the current [`EditTarget`](super::EditTarget),
    /// pairing with [`Stage::custom_layer_data`].
    pub fn set_custom_layer_data(&self, value: impl Into<vt::Value>) -> Result<(), StageAuthoringError> {
        let value = value.into();
        self.with_root_layer(|layer| {
            layer
                .pseudo_root_mut()?
                .set(sdf::FieldKey::CustomLayerData.as_str(), value);
            Ok(())
        })
    }

    /// Authors `startTimeCode` on the current edit target's layer, which must
    /// be the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`].
    /// Mirrors C++ `UsdStage::SetStartTimeCode`.
    pub fn set_start_time_code(&self, time: f64) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_start_time_code(time))
    }

    /// Authors `endTimeCode` on the current edit target's layer, which must be
    /// the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`].
    /// Mirrors C++ `UsdStage::SetEndTimeCode`.
    pub fn set_end_time_code(&self, time: f64) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_end_time_code(time))
    }

    /// Authors `timeCodesPerSecond` on the current edit target's layer, which
    /// must be the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`].
    /// Mirrors C++ `UsdStage::SetTimeCodesPerSecond`.
    pub fn set_time_codes_per_second(&self, rate: f64) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_time_codes_per_second(rate))
    }

    /// Authors the pseudo-root metadata `field` on the current edit target's
    /// layer, which must be the root or session layer; any other target fails
    /// with [`StageAuthoringError::StageMetadataTarget`]. Mirrors C++
    /// `UsdStage::SetMetadata`, and [`stage_metadata`](Self::stage_metadata)
    /// reads it back.
    ///
    /// A value of another type than the field is declared with is converted
    /// to it where the conversion loses nothing, and is
    /// [`StageAuthoringError::ValueType`] otherwise. `defaultPrim`,
    /// `subLayers`, `subLayerOffsets` and `layerRelocates` are
    /// [`StageAuthoringError::ReservedField`]: each is authored through the
    /// operation that validates it.
    pub fn set_stage_metadata(
        &self,
        field: &'static str,
        value: impl Into<vt::Value>,
    ) -> Result<(), StageAuthoringError> {
        usd::authoring::check_reserved(sdf::SpecType::PseudoRoot, field)?;
        let value = self.coerce_metadata(field, value.into())?;
        self.with_stage_metadata_layer(|layer| {
            layer.pseudo_root_mut()?.set(field, value);
            Ok(())
        })
    }

    /// Removes the opinion the current edit target's layer holds for the
    /// pseudo-root metadata `field`, on the terms of
    /// [`set_stage_metadata`](Self::set_stage_metadata). Mirrors C++
    /// `UsdStage::ClearMetadata`.
    pub fn clear_stage_metadata(&self, field: &'static str) -> Result<(), StageAuthoringError> {
        usd::authoring::check_reserved(sdf::SpecType::PseudoRoot, field)?;
        self.with_stage_metadata_layer(|layer| {
            layer.pseudo_root_mut()?.erase(field);
            Ok(())
        })
    }

    /// Authors `colorConfiguration` on the current edit target's layer,
    /// which must be the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`]. Mirrors C++
    /// `UsdStage::SetColorConfiguration`.
    pub fn set_color_configuration(&self, config: impl Into<sdf::AssetPath>) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_color_configuration(config))
    }

    /// Authors `colorManagementSystem` on the current edit target's layer,
    /// which must be the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`]. Mirrors C++
    /// `UsdStage::SetColorManagementSystem`.
    pub fn set_color_management_system(&self, cms: impl Into<tf::Token>) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_color_management_system(cms))
    }

    /// Authors `framesPerSecond` on the current edit target's layer, which
    /// must be the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`].
    /// Mirrors C++ `UsdStage::SetFramesPerSecond`.
    pub fn set_frames_per_second(&self, rate: f64) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_frames_per_second(rate))
    }

    /// Authors `expressionVariables` on the current edit target's layer, which
    /// must be the root or session layer; any other target fails with
    /// [`StageAuthoringError::StageMetadataTarget`].
    /// The dictionary supplies the values `${VAR}` expressions in sublayer asset
    /// paths and reference/payload targets resolve against; replacing it
    /// recomposes every prim whose composition reads the edited layer stack.
    pub fn set_expression_variables(&self, vars: HashMap<String, vt::Value>) -> Result<(), StageAuthoringError> {
        self.with_stage_metadata_layer(|layer| layer.set_expression_variables(vars))
    }

    /// Returns the `defaultPrim` metadata from the root layer, if set.
    ///
    /// When a session layer is present, `defaultPrim` is still read from
    /// the root layer (not the session layer), matching C++ behavior.
    pub fn default_prim(&self) -> Option<tf::Token> {
        self.with_cache(|g, _| Ok(g.shared().default_prim()))
            .unwrap_or_default()
    }

    /// Returns composed pseudo-root stage metadata, honoring a session-layer
    /// opinion over the root layer, and falling back to the default a
    /// registered family declares for a field that applies to layers where no
    /// layer authors it
    /// (C++ `UsdStage::GetMetadata`, with `SdfSchema::GetFallback` behind it).
    ///
    /// The session and root layers' dictionaries merge, over the fallback
    /// dictionary where there is one, and an `asset` path is resolved against
    /// the layer that authored it.
    ///
    /// Distinct from [`Stage::field`] on [`sdf::Path::abs_root`]. Returns an
    /// undecoded [`vt::Value`]; the caller coerces it.
    pub fn stage_metadata(&self, field: impl AsRef<str>) -> Result<Option<vt::Value>> {
        let field = field.as_ref();
        let authored = self.stage_metadata_with(field, pcp::AssetMode::Resolve)?;
        let fallback = self.schema_registry().stage_metadata_fallback(&tf::Token::from(field));
        Ok(match (authored, fallback) {
            (Some(vt::Value::Dictionary(mut dict)), Some(vt::Value::Dictionary(fallback))) => {
                dict.over(fallback.clone());
                Some(vt::Value::Dictionary(dict))
            }
            (Some(authored), _) => Some(authored),
            (None, fallback) => fallback.cloned(),
        })
    }

    /// The authored half of [`stage_metadata`](Self::stage_metadata), with its
    /// `asset` paths as `assets` says: what a flattened layer keeps.
    pub(crate) fn stage_metadata_with(&self, field: &str, assets: pcp::AssetMode) -> Result<Option<vt::Value>> {
        Ok(self.with_cache(|g, c| c.stage_metadata(g, field, assets))?)
    }

    /// Whether the session or root layer authors the pseudo-root metadata
    /// `field` (C++ `UsdStage::HasAuthoredMetadata`). A fallback counts for
    /// nothing, and a block counts as an opinion, so this tells a stage that
    /// states a value equal to the fallback, or blocks the field, from one
    /// that says nothing.
    pub fn has_authored_stage_metadata(&self, field: impl AsRef<str>) -> Result<bool> {
        Ok(self.with_cache(|g, _| Ok(g.shared().has_stage_metadata(field.as_ref())))?)
    }

    /// The stage's `startTimeCode`, or `0.0` when unauthored. The session
    /// layer's opinion wins over the root layer (via [`Stage::stage_metadata`]).
    /// Mirrors C++ `UsdStage::GetStartTimeCode`.
    pub fn start_time_code(&self) -> f64 {
        self.metadata_as::<f64>(sdf::FieldKey::StartTimeCode).unwrap_or(0.0)
    }

    /// The stage's `endTimeCode`, or `0.0` when unauthored. The session layer's
    /// opinion wins over the root layer. Mirrors C++ `UsdStage::GetEndTimeCode`.
    pub fn end_time_code(&self) -> f64 {
        self.metadata_as::<f64>(sdf::FieldKey::EndTimeCode).unwrap_or(0.0)
    }

    /// Whether the stage authors both `startTimeCode` and `endTimeCode`.
    /// Mirrors C++ `UsdStage::HasAuthoredTimeCodeRange`.
    pub fn has_authored_time_code_range(&self) -> bool {
        [sdf::FieldKey::StartTimeCode, sdf::FieldKey::EndTimeCode]
            .into_iter()
            .all(|field| self.has_authored_stage_metadata(field.as_str()).unwrap_or(false))
    }

    /// The stage's `timeCodesPerSecond`. Falls back to the authored
    /// `framesPerSecond`, then to `24.0`, when unauthored. The session layer's
    /// opinion wins over the root layer. Mirrors C++
    /// `UsdStage::GetTimeCodesPerSecond`.
    pub fn time_codes_per_second(&self) -> f64 {
        self.metadata_as::<f64>(sdf::FieldKey::TimeCodesPerSecond)
            .or_else(|| self.metadata_as::<f64>(sdf::FieldKey::FramesPerSecond))
            .unwrap_or(24.0)
    }

    /// The stage's `colorConfiguration`: the asset path of the color
    /// configuration pipeline tools read the stage's display colors with,
    /// unrelated to the color spaces of its attributes, resolved against the
    /// layer that authors it. The session layer's opinion wins over the root
    /// layer's; where neither authors a non-empty path, this is the
    /// [`color_configuration_fallback`](super::StageBuilder::color_configuration_fallback)
    /// the stage was built with. Mirrors C++ `UsdStage::GetColorConfiguration`.
    pub fn color_configuration(&self) -> Option<sdf::AssetPath> {
        self.metadata_as::<sdf::AssetPath>(sdf::FieldKey::ColorConfiguration)
            .filter(|config| !config.authored_path.is_empty())
            .or_else(|| self.color_config_fallbacks.configuration.clone())
    }

    /// The stage's `colorManagementSystem`, the system that reads its
    /// [`color_configuration`](Self::color_configuration). The session layer's
    /// opinion wins over the root layer's; where neither authors a non-empty
    /// name, this is the
    /// [`color_management_system_fallback`](super::StageBuilder::color_management_system_fallback)
    /// the stage was built with. Mirrors C++
    /// `UsdStage::GetColorManagementSystem`.
    pub fn color_management_system(&self) -> Option<tf::Token> {
        self.metadata_as::<tf::Token>(sdf::FieldKey::ColorManagementSystem)
            .filter(|cms| !cms.is_empty())
            .or_else(|| self.color_config_fallbacks.management_system.clone())
    }

    /// The color configuration and management system the stage was built to
    /// fall back to (C++ `UsdStage::GetColorConfigFallbacks`).
    pub fn color_config_fallbacks(&self) -> (Option<&sdf::AssetPath>, Option<&tf::Token>) {
        let fallbacks = &self.color_config_fallbacks;
        (fallbacks.configuration.as_ref(), fallbacks.management_system.as_ref())
    }

    /// The stage's `framesPerSecond`, or `24.0` when unauthored. The session
    /// layer's opinion wins over the root layer. Mirrors C++
    /// `UsdStage::GetFramesPerSecond`.
    pub fn frames_per_second(&self) -> f64 {
        self.metadata_as::<f64>(sdf::FieldKey::FramesPerSecond).unwrap_or(24.0)
    }

    /// Reads a composed stage-metadata field as a `T`, honoring the
    /// session-over-root resolution of [`Stage::stage_metadata`]. `None` when
    /// unauthored or stored as another type.
    fn metadata_as<T: TryFrom<vt::Value>>(&self, field: sdf::FieldKey) -> Option<T> {
        self.stage_metadata(field.as_str())
            .ok()
            .flatten()
            .and_then(|value| T::try_from(value).ok())
    }

    /// Returns the stage-level interpolation mode applied when resolving a
    /// value at a time code (see
    /// [`Attribute::get`](crate::usd::Attribute::get)). AOUSD §12.5 defaults
    /// this to [`InterpolationType::Linear`].
    pub fn interpolation(&self) -> InterpolationType {
        self.interpolation.get()
    }

    /// Override the stage-level interpolation mode at runtime (C++
    /// `UsdStage::SetInterpolationType`). Nothing recomposes: the next value
    /// resolution reads the new mode. A different mode tells sinks the whole
    /// stage resynced
    /// ([`StageSink::objects_changed`](crate::usd::StageSink::objects_changed)
    /// with the absolute root and each prototype root they were told of, for
    /// [`Cause::Interpolation`]), as interpolated values may have moved
    /// anywhere; the current mode tells them nothing.
    pub fn set_interpolation(&self, mode: InterpolationType) {
        if self.interpolation.replace(mode) != mode && self.listeners.get().objects > 0 {
            let root = Payload::structural(vec![sdf::Path::abs_root()]);
            let notice = composition::StageNotice::Objects(Cause::Interpolation, Box::new(root));
            self.composition.announce(notice, self);
        }
    }

    /// Returns the root layer's `customLayerData` dictionary, if authored.
    /// Mirrors C++ `UsdStage::GetRootLayer()->GetCustomLayerData()`: layer
    /// metadata is read from the root layer alone, not composed across the
    /// layer stack.
    pub fn custom_layer_data(&self) -> Result<Option<vt::Value>> {
        Ok(self.field::<vt::Value>(sdf::Path::abs_root(), sdf::FieldKey::CustomLayerData)?)
    }

    /// Borrow the stage's root layer, hand it to `f`, then drive cache
    /// invalidation from the closure's [`sdf::ChangeList`]. See
    /// [`Stage::with_target_layer_at`] for the contract. Unlike that method,
    /// this ignores the edit target and its mapping — `defaultPrim` is a
    /// root-layer field authored at `abs_root` verbatim.
    fn with_root_layer<F>(&self, f: F) -> Result<(), StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    {
        let layer_id = self
            .composition
            .authoring_graph()
            .root_id()
            .expect("every stage has a root layer");
        self.author_on_layer(layer_id, None, f)
    }

    /// Author stage-level metadata on the current edit target's layer, but only
    /// when that layer is the stage's root or session layer — the layers stage
    /// metadata resolves from (session over root). Mirrors C++ `UsdStage`'s
    /// edit-target-aware stage-metadata authoring; returns
    /// [`StageAuthoringError::StageMetadataTarget`] when the edit target is any
    /// other layer, where the opinion would never resolve.
    ///
    /// The closure authors at `abs_root` verbatim; the edit target's namespace
    /// mapping is irrelevant for layer-wide metadata.
    fn with_stage_metadata_layer<F>(&self, f: F) -> Result<(), StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    {
        let layer_id = self.edit_target_layer_id()?;
        {
            let layers = self.composition.authoring_graph();
            if layers.root_id() != Some(layer_id) && !layers.session_layers().contains(&layer_id) {
                return Err(StageAuthoringError::StageMetadataTarget {
                    layer: layers.identifier(layer_id).to_string(),
                });
            }
        }
        self.author_on_layer(layer_id, None, f)
    }
}

#[cfg(test)]
mod tests {
    use crate::usd::stage::EditTarget;
    use crate::usd::stage::tests::{MakeStage, edit_layer, in_memory_stage, opinion_layer};

    use super::*;

    /// Editing the root layer's `timeCodesPerSecond`, or the `framesPerSecond`
    /// it falls back on when unauthored, re-scales the sublayer edge offsets,
    /// so a time-sampled value from a sublayer at a different rate recomposes
    /// to the value a fresh open at the new rate produces.
    #[test]
    fn tcps_edit_rescales_samples() -> Result<()> {
        for fps in [false, true] {
            tcps_rescale_case(fps)?;
        }
        Ok(())
    }

    /// Checks [`tcps_edit_rescales_samples`] with the root rate authored as
    /// `framesPerSecond` when `fps` is set, else as `timeCodesPerSecond`.
    fn tcps_rescale_case(fps: bool) -> Result<()> {
        let build = |root_tcps: f64| -> Stage {
            let mut root = sdf::Layer::new_in_memory("root.usda");
            edit_layer(&mut root, |e| {
                let mut pr = e.pseudo_root_mut().unwrap();
                pr.set_sublayers(["sub.usda"]);
                if fps {
                    pr.set_frames_per_second(root_tcps);
                } else {
                    pr.set_time_codes_per_second(root_tcps);
                }
            });
            let mut sub = sdf::Layer::new_in_memory("sub.usda");
            edit_layer(&mut sub, |e| {
                e.pseudo_root_mut().unwrap().set_time_codes_per_second(2.0);
                let mut x =
                    sdf::AttributeSpec::new(e.data_mut(), "/A.x", "double", sdf::Variability::Varying, true).unwrap();
                x.set_time_sample(0.0, vt::Value::Double(0.0))
                    .expect("value fits the declared type");
                x.set_time_sample(20.0, vt::Value::Double(200.0))
                    .expect("value fits the declared type");
            });
            Stage::builder().make_stage(vec![root, sub], 0, pcp::Diagnostics::default())
        };
        let read = |s: &Stage| s.attribute("/A.x")?.get_at::<f64>(crate::usd::TimeCode::new(8.0));

        let stage = build(1.0);
        let before = read(&stage)?;
        if fps {
            stage.set_frames_per_second(2.0)?;
        } else {
            stage.set_time_codes_per_second(2.0)?;
        }
        let after = read(&stage)?;
        let fresh = read(&build(2.0))?;

        assert_ne!(before, fresh, "the root rate changes the retimed sample value ({fps})");
        assert_eq!(
            after, fresh,
            "editing the rate recomposes the sublayer offset to the fresh-open value ({fps})"
        );
        Ok(())
    }

    /// Editing the root layer's `expressionVariables` re-expands a `${VAR}`
    /// sublayer asset path, so the cached prim index recomposes against the newly
    /// named sublayer — the correctness gap the expression-variable invalidation
    /// closes (a stale read before the fix).
    #[test]
    fn expr_var_edit_recomposes_sublayer() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            let mut pr = e.pseudo_root_mut().unwrap();
            pr.set_expression_variables(HashMap::from([("WHICH".to_string(), vt::Value::String("a".into()))]));
            pr.set_sublayers([r#"`"${WHICH}.usda"`"#]);
        });
        let stage = Stage::builder().make_stage(
            vec![root, opinion_layer("a.usda", 1.0)?, opinion_layer("b.usda", 2.0)?],
            0,
            pcp::Diagnostics::default(),
        );

        assert_eq!(
            stage.attribute("/A.x")?.get::<f64>()?,
            Some(1.0),
            "the WHICH-valued sublayer resolves to a.usda"
        );
        stage.set_expression_variables(HashMap::from([("WHICH".to_string(), vt::Value::String("b".into()))]))?;
        assert_eq!(
            stage.attribute("/A.x")?.get::<f64>()?,
            Some(2.0),
            "editing WHICH re-expands the sublayer to b.usda and recomposes the cached index"
        );
        Ok(())
    }

    /// A `${VAR}` sublayer in the root layer resolves against an expression
    /// variable authored on the *session* layer: the session is part of the root
    /// layer stack, so its variables seed the root's sublayer expansion — the same
    /// composition a `${VAR}` reference already gets.
    #[test]
    fn session_var_resolves_sublayer() -> Result<()> {
        let mut session = sdf::Layer::new_in_memory("session.usda");
        edit_layer(&mut session, |e| {
            e.pseudo_root_mut()
                .unwrap()
                .set_expression_variables(HashMap::from([("WHICH".to_string(), vt::Value::String("a".into()))]));
        });
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers([r#"`"${WHICH}.usda"`"#]);
        });
        let stage = Stage::builder().make_stage(
            vec![
                session,
                root,
                opinion_layer("a.usda", 1.0)?,
                opinion_layer("b.usda", 2.0)?,
            ],
            1,
            pcp::Diagnostics::default(),
        );

        assert_eq!(
            stage.attribute("/A.x")?.get::<f64>()?,
            Some(1.0),
            "the root sublayer expression resolves against the session layer's WHICH variable"
        );
        Ok(())
    }

    /// The stage time-code range round-trips through the root layer and reports
    /// the documented unauthored defaults beforehand.
    #[test]
    fn stage_time_code_range() -> Result<()> {
        let stage = in_memory_stage()?;
        assert_eq!(stage.start_time_code(), 0.0);
        assert_eq!(stage.end_time_code(), 0.0);
        assert!(!stage.has_authored_time_code_range());

        stage.set_start_time_code(1.0)?;
        stage.set_end_time_code(48.0)?;

        assert_eq!(stage.start_time_code(), 1.0);
        assert_eq!(stage.end_time_code(), 48.0);
        assert_eq!(stage.root_layer().start_time_code()?, 1.0);
        assert!(stage.has_authored_time_code_range());
        Ok(())
    }

    /// `time_codes_per_second` falls back to the authored `framesPerSecond`,
    /// then to `24.0`, when no `timeCodesPerSecond` opinion exists.
    #[test]
    fn stage_tcps_fps_fallback() -> Result<()> {
        let stage = in_memory_stage()?;
        assert_eq!(stage.time_codes_per_second(), 24.0);
        assert_eq!(stage.frames_per_second(), 24.0);

        stage.set_frames_per_second(30.0)?;
        assert_eq!(stage.time_codes_per_second(), 30.0);

        stage.set_time_codes_per_second(48.0)?;
        assert_eq!(stage.time_codes_per_second(), 48.0);
        Ok(())
    }

    /// `has_authored_time_code_range` requires both endpoints; one alone is
    /// not a range.
    #[test]
    fn authored_time_code_range() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.set_start_time_code(0.0)?;
        assert!(!stage.has_authored_time_code_range());
        stage.set_end_time_code(10.0)?;
        assert!(stage.has_authored_time_code_range());
        Ok(())
    }

    /// Stage metadata resolves only from the root and session layers, so the
    /// time-code setters reject an edit target on any other layer (a sublayer
    /// here) and author successfully once it is back on the root.
    #[test]
    fn time_code_target_rejects() -> Result<()> {
        let stage = in_memory_stage()?;
        let root = stage.root_layer().identifier().to_string();
        let sub = sdf::Layer::new_anonymous("sub.usda");
        let sub_id = sub.identifier().to_string();
        stage.insert_layer(&root, 0, sub, sdf::LayerOffset::IDENTITY)?;

        stage.set_edit_target(EditTarget::for_layer(sub_id.clone()))?;
        let err = stage
            .set_start_time_code(1.0)
            .expect_err("sublayer target must be rejected");
        assert!(matches!(err, StageAuthoringError::StageMetadataTarget { layer } if layer == sub_id));

        let err = stage
            .set_stage_metadata("comment", "on a sublayer")
            .expect_err("sublayer target must be rejected");
        assert!(matches!(err, StageAuthoringError::StageMetadataTarget { layer } if layer == sub_id));
        assert!(!stage.has_authored_stage_metadata("comment")?);

        stage.set_edit_target(EditTarget::for_layer(root))?;
        stage.set_start_time_code(1.0)?;
        assert_eq!(stage.start_time_code(), 1.0);
        stage.set_stage_metadata("comment", "on the root")?;
        assert_eq!(stage.stage_metadata("comment")?, Some(vt::Value::from("on the root")));
        Ok(())
    }
}
