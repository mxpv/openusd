//! `SettingsOverrideSceneIndex`: host overrides of renderer settings, as a
//! filter over the render settings prim, in place of Hydra's settings map.
//!
//! The overrides are overlaid on the target settings prim's
//! `renderSettings/namespacedSettings`, stronger than what the stage
//! authors. The target is the active render settings prim
//! (`sceneGlobals/activeRenderSettingsPrim`) unless the host names one.
//! Each change dirties only the key it changes, so a renderer can tell a
//! setting it applies live from one that restarts it. Settings stay in one
//! place: what the renderer reads is what the terminal index says.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::hd::data_source::retained::{self, RetainedContainer};
use crate::hd::data_source::{Container, ContainerHandle, DataSource, Overlay, locate};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
use crate::hd::tokens::{prim_type, render as r, scene_globals as g};
use openusd::{sdf, tf, vt};

/// A filter overlaying host values on a render settings prim's namespaced
/// settings.
///
/// A host registers it as a renderer filter above the scene globals it sets
/// and above the standard chain, which flattens the settings: phase 0,
/// `AtEnd`, after the scene globals `UsdImagingGLEngine` registers at
/// phase 0, `AtStart`.
pub struct SettingsOverrideSceneIndex {
    input: SceneIndexHandle,
    overrides: RefCell<BTreeMap<tf::Token, vt::Value>>,
    /// The settings prim the host named, `None` to follow the active one.
    explicit: RefCell<Option<sdf::Path>>,
    /// The target the overrides were last applied to, to dirty it when the
    /// target moves.
    applied: RefCell<Option<sdf::Path>>,
    me: Weak<SettingsOverrideSceneIndex>,
    observers: Observers,
}

/// A render settings prim's data, with the overrides overlaid while the
/// prim is their target, decided at each read from it. The prim's data held
/// across an override or target change answers with the change; a container
/// got from it is the overrides as they stood. While no override applies it
/// answers as the input does.
struct Overridden {
    index: Weak<SettingsOverrideSceneIndex>,
    path: sdf::Path,
    input: ContainerHandle,
}

impl Overridden {
    /// The data with the overrides overlaid, while they apply to this prim.
    fn overridden(&self) -> Option<ContainerHandle> {
        let index = self.index.upgrade()?;
        let overrides = index.overrides.borrow();
        if overrides.is_empty() || index.applied.borrow().as_ref() != Some(&self.path) {
            return None;
        }
        let namespaced = retained::container(overrides.iter().map(|(k, v)| (k.clone(), retained::value(v.clone()))));
        let ours = RetainedContainer::new([(
            r::RENDER_SETTINGS,
            retained::container([(r::NAMESPACED_SETTINGS, namespaced)]),
        )])
        .into_handle();
        Some(Overlay::handle([ours, self.input.clone()]))
    }
}

impl Container for Overridden {
    fn names(&self) -> Vec<tf::Token> {
        self.overridden().unwrap_or_else(|| self.input.clone()).names()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name.as_str() != r::RENDER_SETTINGS {
            return self.input.get(name);
        }
        self.overridden().unwrap_or_else(|| self.input.clone()).get(name)
    }
}

impl SettingsOverrideSceneIndex {
    /// A filter over `input` with no override, following the active render
    /// settings prim.
    pub fn new(input: SceneIndexHandle) -> Rc<Self> {
        let index = Rc::new_cyclic(|me| Self {
            input: input.clone(),
            overrides: RefCell::default(),
            explicit: RefCell::default(),
            applied: RefCell::default(),
            me: me.clone(),
            observers: Observers::default(),
        });
        let observer: Weak<dyn Observer> = index.me.clone();
        input.add_observer(observer);
        index.applied.replace(index.target_now());
        index
    }

    /// The settings prim the overrides apply to now.
    fn target_now(&self) -> Option<sdf::Path> {
        if let Some(explicit) = self.explicit.borrow().clone() {
            return Some(explicit);
        }
        let root = self.input.prim(&sdf::Path::abs_root()).data?;
        match locate(&root, &Locator::new([g::SCENE_GLOBALS, g::ACTIVE_RENDER_SETTINGS_PRIM]))?.value()? {
            vt::Value::Path(path) if !path.is_empty() => Some(path),
            _ => None,
        }
    }

    fn key_locator(key: &tf::Token) -> Locator {
        Locator::new([r::RENDER_SETTINGS, r::NAMESPACED_SETTINGS, key.as_str()])
    }

    fn dirty_keys(path: Option<sdf::Path>, keys: impl IntoIterator<Item = tf::Token>) -> Option<Dirtied> {
        let path = path?;
        let locators: LocatorSet = keys.into_iter().map(|k| Self::key_locator(&k)).collect();
        (!locators.is_empty()).then_some(Dirtied { path, locators })
    }

    fn send(&self, entries: Vec<Dirtied>) {
        self.observers.send_dirtied(self, &entries);
    }

    /// Overrides `key` with `value`. Dirties the target at that key, unless
    /// it already held that override.
    pub fn set(&self, key: impl Into<tf::Token>, value: impl Into<vt::Value>) {
        let (key, value) = (key.into(), value.into());
        if self.overrides.borrow().get(&key) == Some(&value) {
            return;
        }
        self.overrides.borrow_mut().insert(key.clone(), value);
        let target = self.target_now();
        self.applied.replace(target.clone());
        self.send(Self::dirty_keys(target, [key]).into_iter().collect());
    }

    /// Clears the override of `key`, dirtying the target at that key when
    /// there was one.
    pub fn clear(&self, key: impl Into<tf::Token>) {
        let key = key.into();
        if self.overrides.borrow_mut().remove(&key).is_none() {
            return;
        }
        let target = self.target_now();
        self.applied.replace(target.clone());
        self.send(Self::dirty_keys(target, [key]).into_iter().collect());
    }

    /// Applies the overrides to `path`, or to the active settings prim for
    /// `None`. The old and new targets are dirtied at every overridden key.
    pub fn target(&self, path: Option<sdf::Path>) {
        self.explicit.replace(path);
        let moved = self.retarget();
        self.send(moved);
    }

    /// The override of `key`, if any.
    pub fn get(&self, key: &tf::Token) -> Option<vt::Value> {
        self.overrides.borrow().get(key).cloned()
    }

    /// Dirties the old and new targets when the target moved.
    /// Moves the overrides to the current target, answering the old and
    /// new targets' overridden keys to dirty.
    fn retarget(&self) -> Vec<Dirtied> {
        let new = self.target_now();
        let old = self.applied.replace(new.clone());
        if old == new {
            return Vec::new();
        }
        let keys: Vec<tf::Token> = self.overrides.borrow().keys().cloned().collect();
        [old, new]
            .into_iter()
            .filter_map(|path| Self::dirty_keys(path, keys.iter().cloned()))
            .collect()
    }
}

impl SceneIndex for SettingsOverrideSceneIndex {
    /// A render settings prim's data with the overrides overlaid while it is
    /// their target, decided when the data is read.
    fn prim(&self, path: &sdf::Path) -> Prim {
        let mut prim = self.input.prim(path);
        if prim.ty.as_str() != prim_type::RENDER_SETTINGS {
            return prim;
        }
        if let Some(input) = prim.data.take() {
            prim.data = Some(Rc::new(Overridden {
                index: self.me.clone(),
                path: path.clone(),
                input,
            }));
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

impl Observer for SettingsOverrideSceneIndex {
    /// The target moves before the notice is forwarded, so an observer
    /// reading the settings while notified finds the overrides on the new
    /// target.
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        let moved = if self.explicit.borrow().is_none() && entries.iter().any(|e| e.path.is_abs_root()) {
            self.retarget()
        } else {
            Vec::new()
        };
        self.observers.send_added(self, entries);
        self.send(moved);
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        self.observers.send_removed(self, entries);
    }

    /// The target moves before the notice is forwarded, as for `added`.
    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        let active = Locator::new([g::SCENE_GLOBALS, g::ACTIVE_RENDER_SETTINGS_PRIM]);
        let moved = if self.explicit.borrow().is_none()
            && entries
                .iter()
                .any(|e| e.path.is_abs_root() && e.locators.intersects(&active))
        {
            self.retarget()
        } else {
            Vec::new()
        };
        self.observers.send_dirtied(self, entries);
        self.send(moved);
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hd::scene_index::RetainedSceneIndex;

    fn settings_prim(index: &RetainedSceneIndex, path: &str) {
        let prim = Prim {
            ty: tf::Token::new(prim_type::RENDER_SETTINGS),
            data: Some(RetainedContainer::new(Vec::<(tf::Token, DataSource)>::new()).into_handle()),
        };
        index.add_prims([(sdf::path(path).unwrap(), prim)]);
    }

    /// A prim the overrides do not target reads as the input does, with no
    /// container the input lacks.
    #[test]
    fn untargeted_reads_input() {
        let input = RetainedSceneIndex::new();
        settings_prim(&input, "/a");
        settings_prim(&input, "/b");
        let index = SettingsOverrideSceneIndex::new(input);
        index.target(Some(sdf::path("/a").unwrap()));
        index.set("test:quality", vt::Value::Int(4));
        let names = |path: &str| index.prim(&sdf::path(path).unwrap()).data.unwrap().names();
        assert!(names("/b").is_empty());
        assert_eq!(names("/a"), vec![tf::Token::new(r::RENDER_SETTINGS)]);
        index.clear("test:quality");
        assert!(names("/a").is_empty());
    }
}
