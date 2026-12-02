//! Prim and property authoring: defining, overriding and removing
//! specs on the edit target.

use crate::usd::authoring::{Operation, PlanState, PrimOp};
use crate::{Result, sdf, tf, usd};

use super::{Stage, StageAuthoringError};

impl Stage {
    /// Author a `def` prim spec at `path` on the edit target's layer and return
    /// a [`Prim`](crate::usd::Prim) handle (C++ `UsdStage::DefinePrim` with no
    /// type). The returned handle takes field setters (`set_type_name`,
    /// `set_active`, `set_kind`, …) and child-property authoring
    /// (`create_attribute`, `create_relationship`) on a prim the stage
    /// composes. One it will not compose — outside its population mask, below
    /// an inactive prim, or inside a variant it has not selected — takes no
    /// setter, and gets its type through
    /// [`define_typed_prim`](Self::define_typed_prim).
    pub fn define_prim(&self, path: impl sdf::IntoPath) -> Result<usd::Prim, StageAuthoringError> {
        self.define_typed_prim(path, "")
    }

    /// Author a `def` prim spec typed `type_name` at `path` on the edit
    /// target's layer and return a [`Prim`](crate::usd::Prim) handle (C++
    /// `UsdStage::DefinePrim(path, typeName)`). A prim the stage holds as
    /// defined is left as it is, unless `type_name` names a type other than
    /// its own; any other prim gets a `def` spec on the edit target, typed
    /// `type_name` where that is not empty, which is
    /// [`define_prim`](Self::define_prim). An ancestor the stage does not
    /// hold as defined gets a `def` of its own in the same write, its type
    /// left alone: a prim is [defined](crate::usd::Prim::is_defined) only under
    /// defined ancestors. A prim the stage does not hold at all, outside its
    /// population or below an inactive prim, counts as undefined here, as
    /// the invalid `UsdPrim` does in C++.
    pub fn define_typed_prim(
        &self,
        path: impl sdf::IntoPath,
        type_name: impl Into<String>,
    ) -> Result<usd::Prim, StageAuthoringError> {
        let path = sdf::try_into_path(path)?;
        let type_name = tf::Token::from(type_name.into());
        self.author_prim(path, PrimOp::Define { type_name })
    }

    /// Return the prim at `path`, authoring an `over` spec for it on the edit
    /// target's layer only where the stage holds no prim there (C++
    /// `UsdStage::OverridePrim`). A prim some layer already composes is
    /// returned as it is, with no spec added: a later write through the
    /// handle creates the spec it needs on the edit target. An `over` is
    /// authored with `over` ancestors where they have no spec there. The
    /// returned handle's setters author additional fields.
    pub fn override_prim(&self, path: impl sdf::IntoPath) -> Result<usd::Prim, StageAuthoringError> {
        let path = sdf::try_into_path(path)?;
        self.author_prim(path, PrimOp::Override)
    }

    /// Plans the prim operation `op` at `path` on its own and commits it, the
    /// decision a [`StageEdit`](crate::usd::StageEdit) makes for the same
    /// request.
    ///
    /// A define whose own writes leave an ancestor's composition unknown to
    /// the plan (a spec that revives an arc only a rebuild composes) defines
    /// the parent on its own first, as C++ commits each prim of the chain,
    /// and is decided again against what that commit composes.
    fn author_prim(&self, path: sdf::Path, op: PrimOp) -> Result<usd::Prim, StageAuthoringError> {
        let mut plan = PlanState::untracked();
        match plan.admit(
            self,
            Operation::Prim {
                path: path.clone(),
                op: op.clone(),
            },
        ) {
            Err(StageAuthoringError::PlannedEffectUnknown { .. })
                if matches!(op, PrimOp::Define { .. }) && !path.parent().is_none_or(|parent| parent.is_abs_root()) =>
            {
                self.define_prim(path.parent().expect("checked above"))?;
                plan = PlanState::untracked();
                plan.admit(self, Operation::Prim { path: path.clone(), op })?;
            }
            admitted => admitted?,
        }
        plan.commit(self)?;
        Ok(usd::Prim::new(self, path))
    }

    /// Author an attribute spec at a property path on the edit target's layer,
    /// following C++ `UsdPrim::CreateAttribute`'s contract: an attribute
    /// already at the edit target is returned untouched, whatever type it
    /// declares; otherwise the declaration composition finds — the schema's,
    /// else the strongest authored spec's — is stamped. Only an attribute
    /// nothing declares is created with `type_name`, variability `Varying`
    /// and `custom = true`, the supplied type being checked (an empty spelling
    /// is rejected) only in that case. A
    /// relationship at the path is
    /// [`SpecKindMismatch`](StageAuthoringError::SpecKindMismatch), and a prim
    /// the stage does not hold — outside the population mask or below an
    /// inactive prim — is [`PrimNotValid`](StageAuthoringError::PrimNotValid).
    pub fn create_attribute(
        &self,
        path: impl sdf::IntoPath,
        type_name: impl Into<sdf::ValueTypeName>,
    ) -> Result<usd::Attribute, StageAuthoringError> {
        self.attribute_builder(path, type_name).build()
    }

    /// The same authoring, with what the attribute is declared as — and the
    /// value it starts with — left to the caller. Everything the builder
    /// carries is authored as one edit of the target layer.
    pub fn attribute_builder(
        &self,
        path: impl sdf::IntoPath,
        type_name: impl Into<sdf::ValueTypeName>,
    ) -> usd::AttributeBuilder<'static> {
        usd::AttributeBuilder::new(self.property_site(path), type_name.into())
    }

    /// Author a relationship spec at a property path on the edit target's
    /// layer, following C++ `UsdPrim::CreateRelationship`'s contract: a
    /// relationship already at the edit target is returned untouched;
    /// otherwise the declaration composition finds — the schema's, else the
    /// strongest authored spec's — is stamped. Only a relationship nothing
    /// declares is created `custom` and uniform, as C++ generic property
    /// authoring does; a
    /// [`relationship_builder`](Self::relationship_builder) says otherwise. An
    /// attribute at the path is
    /// [`SpecKindMismatch`](StageAuthoringError::SpecKindMismatch), and a prim
    /// the stage does not hold is
    /// [`PrimNotValid`](StageAuthoringError::PrimNotValid).
    pub fn create_relationship(&self, path: impl sdf::IntoPath) -> Result<usd::Relationship, StageAuthoringError> {
        self.relationship_builder(path).build()
    }

    /// The same authoring, with the declaration left to the caller.
    pub fn relationship_builder(&self, path: impl sdf::IntoPath) -> usd::RelationshipBuilder<'static> {
        usd::RelationshipBuilder::new(self.property_site(path))
    }

    /// The stage and property path a builder authors at, or what naming them
    /// hit: the stage-tier counterpart of `Prim::property_target`.
    fn property_site(&self, path: impl sdf::IntoPath) -> Result<(Stage, sdf::Path), StageAuthoringError> {
        Ok((self.clone(), sdf::try_into_path(path)?))
    }

    /// Author several prims and properties as one transaction.
    ///
    /// `f` receives the transaction: [`StageEdit`](crate::usd::StageEdit)
    /// offers the same authoring entry points this stage does, and the prim
    /// operations and property builders it hands out queue their writes rather
    /// than committing them. The queue is written together when `f` returns —
    /// all of it, or on any error none of it — and `f`'s own value comes back
    /// once it commits, so the handle a caller wants returns through it.
    ///
    /// Each operation is planned against the stage with the prims the batch has
    /// queued so far composed in, and for every batch it accepts, the commit
    /// authors what the same calls made one after another would author. The
    /// sequences it cannot plan, and refuses, are listed on
    /// [`StageEdit`](crate::usd::StageEdit). Ordinary reads inside `f` see the
    /// stage as it stands. A builder taken from the stage or a
    /// [`Prim`](crate::usd::Prim) still commits on its own unless it is handed
    /// to the transaction with
    /// [`AttributeBuilder::in_edit`](crate::usd::AttributeBuilder::in_edit) or
    /// [`RelationshipBuilder::in_edit`](crate::usd::RelationshipBuilder::in_edit),
    /// and such a commit, or a muting or load-rule change, that moves what the
    /// batch planned against makes the batch
    /// [`PlanStale`](StageAuthoringError::PlanStale).
    ///
    /// The batch is tied to the edit target it opened on, and moving that
    /// target inside `f` is [`StageAuthoringError::EditTargetMoved`]: a queued
    /// property has already resolved its spec path, its value and its sample
    /// time through the target it was planned against.
    ///
    /// The error is the closure's own: any type a [`StageAuthoringError`]
    /// converts into, so a caller layered on the stage reports its failures
    /// through the same transaction. A closure that ends in a bare `Ok` names
    /// the type, as `Ok::<_, StageAuthoringError>(..)`.
    ///
    /// ```
    /// # use openusd::usd;
    /// # fn main() -> openusd::Result<()> {
    /// let stage = usd::Stage::builder().in_memory("anon.usda")?;
    /// stage.define_prim("/Cylinder")?;
    ///
    /// let radius = stage.edit(|edit| {
    ///     let cylinder = edit.prim("/Cylinder")?;
    ///     cylinder.attribute_builder("height", "double").set(2.0).build()?;
    ///     cylinder.attribute_builder("radius", "double").set(1.0).build()
    /// })?;
    ///
    /// assert_eq!(radius.get::<f64>()?, Some(1.0));
    /// # Ok(())
    /// # }
    /// ```
    pub fn edit<T, E>(&self, f: impl FnOnce(&usd::StageEdit) -> Result<T, E>) -> Result<T, E>
    where
        E: From<StageAuthoringError>,
    {
        let edit = usd::StageEdit::new(self);
        let value = f(&edit)?;
        edit.commit()?;
        Ok(value)
    }

    /// Remove the prim spec at `path` (and its descendant specs) from the
    /// current edit target's layer. Mirrors C++ `UsdStage::RemovePrim`: the
    /// spec the target maps `path` to is removed as its real parent's name
    /// child (`SdfPrimSpec::RemoveNameChild`), the child of that parent its
    /// name names. Mapped to a variant (`/A{v=s}`), that is the parent's child
    /// named after the selection (`/A/s`), removed when the parent lists it;
    /// the variant itself stays.
    ///
    /// Returns `true` when a spec was present and removed, `false` when the
    /// edit-target layer had nothing to remove. The removal is authored on the
    /// current [`EditTarget`](super::EditTarget), is delivered to sinks, and
    /// invalidates the affected composition subtree — a prim removed from the
    /// edit-target layer drops out of the composed stage when no weaker layer
    /// still defines it.
    pub fn remove_prim(&self, path: impl sdf::IntoPath) -> Result<bool, StageAuthoringError> {
        let path = sdf::try_into_path(path)?;
        if path.is_property() {
            return Err(sdf::AuthoringError::InvalidPath {
                path,
                reason: "remove_prim expects a prim path, got a property path",
            }
            .into());
        }
        let (layer, spec_path) = self.target_spec_path(&path)?;
        self.edit_target_layer(layer, spec_path, |layer, layer_path| {
            let data = layer.data();
            let held = data
                .spec_type(&layer_path)
                .is_some_and(sdf::SpecType::is_prim_or_variant);
            let name = match layer_path.last_element() {
                Some(sdf::PathElement::Prim(name)) => Some(name),
                Some(sdf::PathElement::Variant { set, selection }) => {
                    Some(if selection.is_empty() { set } else { selection })
                }
                _ => None,
            };
            let (Some(parent), Some(name)) = (layer_path.parent(), name.filter(|_| held)) else {
                return Ok(());
            };
            sdf::remove_name_child(layer.data_mut(), &parent, name)?;
            Ok(())
        })
    }

    /// Remove the property spec (attribute or relationship) at `path` from the
    /// current edit target's layer. Mirrors C++ `UsdPrim::RemoveProperty`.
    ///
    /// Returns `true` when a spec was present and removed, `false` when the
    /// edit-target layer had nothing at `path`. The removal is authored on the
    /// current [`EditTarget`](super::EditTarget), is delivered to sinks, and
    /// invalidates the owning prim.
    pub fn remove_property(&self, path: impl sdf::IntoPath) -> Result<bool, StageAuthoringError> {
        let path = sdf::try_into_path(path)?;
        if !path.is_property() {
            return Err(sdf::AuthoringError::InvalidPath {
                path,
                reason: "remove_property expects a property path, got a prim path",
            }
            .into());
        }
        self.remove_spec(&path)
    }

    /// Erase the spec at `path` on the current edit target's layer, routing
    /// through [`with_target_layer_at`](Self::with_target_layer_at) so the edit
    /// target mapping, change recording, invalidation, and notice all run. The
    /// returned `bool` reflects whether the erase recorded any change, which is
    /// exactly whether a spec was present. Used by
    /// [`remove_property`](Self::remove_property).
    ///
    /// Runs without the instancing validation of `with_target_layer_at`, as
    /// C++ `_RemovePrim` / `_RemoveProperty` do: stripping a layer's stale
    /// opinion beneath an instance or at a prototype path is what removal is
    /// for.
    fn remove_spec(&self, path: &sdf::Path) -> Result<bool, StageAuthoringError> {
        let (layer, spec_path) = self.target_spec_path(path)?;
        self.edit_target_layer(layer, spec_path, |layer, layer_path| {
            layer.remove_spec(&layer_path)?;
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::usd::stage::tests::{MakeStage, edit_layer, payload_pair};
    use crate::{pcp, vt};

    use super::*;

    #[test]
    fn remove_connection_deletes_inherited() -> Result<()> {
        let target = sdf::Path::new("/Mat.outputs:out")?;
        let input = sdf::Path::new("/Mat.inputs:in")?;

        let mut strong = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut strong, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });

        let mut weak = sdf::Layer::new_in_memory("weak.usda");
        edit_layer(&mut weak, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Mat", sdf::Specifier::Def, "Shader").unwrap();
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Mat.outputs:out",
                "color3f",
                sdf::Variability::Varying,
                true,
            )
            .unwrap();
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Mat.inputs:in",
                "color3f",
                sdf::Variability::Varying,
                true,
            )
            .unwrap()
            .edit_connections()
            .set([target.clone()])
            .unwrap();
        });

        let stage = Stage::builder().make_stage(vec![strong, weak], 0, pcp::Diagnostics::default());
        let attr = crate::usd::Attribute::new(&stage, input.clone());

        assert_eq!(attr.connections()?, vec![target.clone()]);
        assert!(attr.remove_connection(&target)?);
        assert!(attr.connections()?.is_empty());

        let op = stage
            .root_layer()
            .attribute(input.clone())?
            .expect("delete authored on the root layer")
            .connection_path_list()?
            .unwrap();
        assert_eq!(op.deleted_items(), vec![target]);
        Ok(())
    }

    /// A target a weaker layer holds is prepended on the edit target as
    /// well; composition lists it once.
    #[test]
    fn add_connection_inherited() -> Result<()> {
        let target = sdf::Path::new("/Mat.outputs:out")?;
        let input = sdf::Path::new("/Mat.inputs:in")?;

        let mut strong = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut strong, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });

        let mut weak = sdf::Layer::new_in_memory("weak.usda");
        edit_layer(&mut weak, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Mat", sdf::Specifier::Def, "Shader").unwrap();
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Mat.outputs:out",
                "color3f",
                sdf::Variability::Varying,
                true,
            )
            .unwrap();
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Mat.inputs:in",
                "color3f",
                sdf::Variability::Varying,
                true,
            )
            .unwrap()
            .edit_connections()
            .set([target.clone()])
            .unwrap();
        });

        let stage = Stage::builder().make_stage(vec![strong, weak], 0, pcp::Diagnostics::default());
        let attr = crate::usd::Attribute::new(&stage, input.clone());
        attr.add_connection(target.clone())?;

        assert_eq!(attr.connections()?, vec![target.clone()]);
        let op = stage
            .root_layer()
            .attribute(input)?
            .expect("authored on the root layer")
            .connection_path_list()?
            .expect("connections");
        assert_eq!(op.prepended_items(), vec![target]);
        Ok(())
    }

    /// A target re-added on the layer that deletes it composes again, the
    /// delete left as it is (C++ `Usd_InsertListItem`).
    #[test]
    fn add_connection_after_delete() -> Result<()> {
        let target = sdf::Path::new("/Mat.outputs:out")?;
        let input = sdf::Path::new("/Mat.inputs:in")?;

        let mut strong = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut strong, |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["weak.usda"]);
        });

        let mut weak = sdf::Layer::new_in_memory("weak.usda");
        edit_layer(&mut weak, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Mat", sdf::Specifier::Def, "Shader").unwrap();
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Mat.outputs:out",
                "color3f",
                sdf::Variability::Varying,
                true,
            )
            .unwrap();
            sdf::AttributeSpec::new(
                e.data_mut(),
                "/Mat.inputs:in",
                "color3f",
                sdf::Variability::Varying,
                true,
            )
            .unwrap()
            .edit_connections()
            .set([target.clone()])
            .unwrap();
        });

        let stage = Stage::builder().make_stage(vec![strong, weak], 0, pcp::Diagnostics::default());
        let attr = crate::usd::Attribute::new(&stage, input.clone());

        assert!(attr.remove_connection(&target)?);
        assert!(attr.connections()?.is_empty());
        attr.add_connection(target.clone())?;

        assert_eq!(attr.connections()?, vec![target.clone()]);
        let op = stage
            .root_layer()
            .attribute(input.clone())?
            .expect("authored on the root layer")
            .connection_path_list()?
            .unwrap();
        assert_eq!(op.deleted_items(), vec![target.clone()]);
        assert_eq!(op.prepended_items(), vec![target]);
        Ok(())
    }

    /// Deleting a prim retires it: it is not composed again, and the edit
    /// frees its payload layer.
    #[test]
    fn deleted_prim_retires() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, _) = payload_pair(dir.path())?;
        let root = stage.root_layer().identifier().to_owned();
        let layers = stage.layer_count();
        stage.edit_layer(&root, |e| {
            e.remove_spec(&sdf::path("/P")?)?;
            Ok(())
        })?;
        assert!(!stage.is_indexed(&sdf::path("/P")?));
        assert!(!stage.is_indexed(&sdf::path("/P/C")?));
        assert_eq!(stage.layer_count(), layers - 1, "its payload layer left with the edit");
        Ok(())
    }

    /// `remove_prim` through a variant edit target removes the real parent's
    /// child the selection names when the parent lists it, as C++
    /// `UsdStage::_RemovePrim` does, and leaves the variant in every case.
    #[test]
    fn remove_prim_variant_target() -> Result<()> {
        // Each case: whether `/A/s` exists, whether `/A` lists it, and
        // whether the removal takes it.
        for (exists, listed, removed) in [(true, true, true), (true, false, false), (false, false, false)] {
            let stage = Stage::builder().in_memory("anon.usda")?;
            stage.define_prim("/A")?;
            let root = stage.root_layer().identifier().to_string();
            stage.edit_layer(&root, |layer| {
                sdf::PrimSpec::new(layer.data_mut(), "/A{v=s}C", sdf::Specifier::Def, "")?;
                let child = sdf::path("/A/s")?;
                if exists {
                    layer.data_mut().create_spec(child, sdf::SpecType::Prim);
                }
                if listed {
                    let key = sdf::ChildrenKey::PrimChildren.as_str();
                    layer
                        .data_mut()
                        .set_field(&sdf::path("/A")?, key, vt::Value::token_vec(["s"]));
                }
                Ok(())
            })?;
            let target = crate::usd::EditTarget::for_local_direct_variant(root, sdf::path("/A{v=s}")?)?;
            stage.set_edit_target(target)?;
            assert_eq!(stage.remove_prim("/A")?, removed);
            let layer = stage.root_layer();
            let layer = layer.borrow();
            assert_eq!(layer.data().has_spec(&sdf::path("/A/s")?), exists && !removed);
            assert!(layer.data().has_spec(&sdf::path("/A{v=s}")?));
            assert!(layer.data().has_spec(&sdf::path("/A{v=s}C")?));
        }
        Ok(())
    }

    /// Removing the selected variant that references a prim, after the
    /// owning prim composed, takes the referenced children away: the
    /// variant's removal is a prim removal, as C++ `Sdf_ChangeManager::
    /// DidRemoveSpec` reports it.
    #[test]
    fn remove_selected_variant() -> Result<()> {
        let (_dir, stage) = crate::usd::stage::tests::scene(&[(
            "root.usda",
            r#"def "Ref" {
    def "C" {}
}
def "A" (
    variants = { string v = "s" }
    prepend variantSets = "v"
) {
    variantSet "v" = {
        "s" (references = </Ref>) {}
    }
}"#,
        )])?;
        assert_eq!(stage.prim("/A")?.child_names()?, ["C"]);
        let root = stage.root_layer().identifier().to_string();
        let variant = sdf::path("/A{v=s}")?;
        stage.edit_layer(&root, |layer| layer.remove_spec(&variant).map(|_| ()))?;
        assert!(stage.prim("/A")?.child_names()?.is_empty());
        Ok(())
    }
}
