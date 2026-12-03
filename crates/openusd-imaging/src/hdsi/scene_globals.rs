//! `SceneGlobalsSceneIndex`: the scene globals a host sets, as
//! `HdsiSceneGlobalsSceneIndex`.
//!
//! Hydra's `sceneGlobals/currentFrame` does not come from UsdImaging's
//! chain: the application appends this filter and drives it. It passes its
//! input through and gives the absolute root a `sceneGlobals` container,
//! overlaid over the input root's data and stronger than it, that names
//! `activeRenderPassPrim`, `activeRenderSettingsPrim`, `primaryCameraPrim`,
//! `currentFrame`, `timeCodesPerSecond` and `sceneStateId` whether set or
//! not:
//! - a field the host has set reads its value, live: a container obtained
//!   before a later set reads the new value, as Hydra's data source reads
//!   its index;
//! - a field never set reads what the input's `sceneGlobals` gives there
//!   (the stage's `timeCodesPerSecond`, its `activeRenderSettingsPrim` when
//!   authored), or nothing (`currentFrame`), as OpenUSD 26.08's Hydra gives
//!   no data source for it;
//! - the input root's other data, and its `startTimeCode` and
//!   `endTimeCode` (which this filter never sets, as Hydra's), are kept.
//!
//! A prim path reads as a `Value::Path`. Hydra's empty `SdfPath` still
//! hides the input's value, so an empty path (`sdf::Path::default()`) is
//! held as one. `currentFrame` and `timeCodesPerSecond` are
//! `Value::Double`, `sceneStateId` a `Value::Int`.
//!
//! Each setter, when its value differs from the one held, stores it and
//! notifies `/` dirtied at exactly its field's locator
//! (`sceneGlobals/currentFrame`, ...). The first set of a field notifies.
//! The current frame compares as a time code (NaN equals NaN), the other
//! fields with `==` (so `timeCodesPerSecond` set to NaN again notifies
//! again), as Hydra's.
//!
//! # Placement
//!
//! UsdImaging's chain does not build it. usdview's `UsdImagingGLEngine`
//! registers it for every renderer at insertion phase 0, `AtStart`, so the
//! renderer filters after it can read and observe the scene globals.
//!
//! # The host pattern
//!
//! The input's time and the current frame are independent, as in Hydra. A
//! host sets both together, as `UsdImagingGLEngine::Render` calls `SetTime`
//! on its stage scene index then `SetCurrentFrame` on this one:
//!
//! ```
//! use openusd::{sdf, vt};
//! use openusd_imaging::hd::{Locator, RetainedSceneIndex, SceneIndex, locate};
//! use openusd_imaging::hdsi::scene_globals::SceneGlobalsSceneIndex;
//!
//! let globals = SceneGlobalsSceneIndex::new(RetainedSceneIndex::new());
//! globals.set_current_frame(1001.0);
//!
//! // What a delegate reads, as under Hydra.
//! let root = globals.prim(&sdf::Path::abs_root()).data.unwrap();
//! let frame = locate(&root, &Locator::parse("sceneGlobals/currentFrame")).and_then(|d| d.value());
//! assert_eq!(frame, Some(vt::Value::Double(1001.0)));
//! ```

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use openusd::{sdf, tf, vt};

use crate::hd::data_source::retained::{RetainedContainer, value};
use crate::hd::data_source::{Container, ContainerHandle, DataSource, Overlay};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
use crate::hd::scene_index_plugin::{InsertionOrder, RendererFilter};
use crate::hd::tokens::scene_globals as t;

/// The fields a host has set; `None` until set.
#[derive(Default)]
struct Fields {
    active_render_pass_prim: Option<sdf::Path>,
    active_render_settings_prim: Option<sdf::Path>,
    primary_camera_prim: Option<sdf::Path>,
    current_frame: Option<f64>,
    time_codes_per_second: Option<f64>,
    scene_state_id: Option<i32>,
}

/// The names the root's `sceneGlobals` gives, set or not, in Hydra's order.
const NAMES: [&str; 6] = [
    t::ACTIVE_RENDER_PASS_PRIM,
    t::ACTIVE_RENDER_SETTINGS_PRIM,
    t::PRIMARY_CAMERA_PRIM,
    t::CURRENT_FRAME,
    t::TIME_CODES_PER_SECOND,
    t::SCENE_STATE_ID,
];

/// A scene index giving the absolute root the scene globals a host sets.
pub struct SceneGlobalsSceneIndex {
    input: SceneIndexHandle,
    fields: Rc<RefCell<Fields>>,
    /// The root's `sceneGlobals` container, reading `fields` live.
    root: ContainerHandle,
    observers: Observers,
}

impl SceneGlobalsSceneIndex {
    /// A scene globals index over `input`, every field unset.
    pub fn new(input: SceneIndexHandle) -> Rc<Self> {
        let fields: Rc<RefCell<Fields>> = Rc::default();
        let globals: ContainerHandle = Rc::new(Globals(fields.clone()));
        let root = RetainedContainer::new([(t::SCENE_GLOBALS, DataSource::Container(globals))]).into_handle();
        let index = Rc::new(Self {
            input: input.clone(),
            fields,
            root,
            observers: Observers::default(),
        });
        input.add_observer(Rc::downgrade(&(index.clone() as Rc<dyn Observer>)));
        index
    }

    /// Notifies `/` dirtied at `sceneGlobals/<field>`.
    fn dirty(&self, field: &str) {
        self.observers.send_dirtied(
            self,
            &[Dirtied {
                path: sdf::Path::abs_root(),
                locators: LocatorSet::from(Locator::new([t::SCENE_GLOBALS, field])),
            }],
        );
    }

    /// Stores `new` in the field `select` names, unless `equal` to the value
    /// held, and notifies the change.
    fn set<T>(
        &self,
        field: &str,
        select: impl Fn(&mut Fields) -> &mut Option<T>,
        new: T,
        equal: impl Fn(&T, &T) -> bool,
    ) {
        {
            let mut fields = self.fields.borrow_mut();
            let slot = select(&mut fields);
            if slot.as_ref().is_some_and(|held| equal(held, &new)) {
                return;
            }
            *slot = Some(new);
        }
        self.dirty(field);
    }

    /// Sets `sceneGlobals/activeRenderPassPrim`
    /// (`SetActiveRenderPassPrimPath`). Nothing else is dirtied: a filter
    /// downstream resolves what the pass names.
    pub fn set_active_render_pass(&self, path: sdf::Path) {
        self.set(
            t::ACTIVE_RENDER_PASS_PRIM,
            |f| &mut f.active_render_pass_prim,
            path,
            PartialEq::eq,
        );
    }

    /// Sets `sceneGlobals/activeRenderSettingsPrim`
    /// (`SetActiveRenderSettingsPrimPath`).
    pub fn set_active_render_settings(&self, path: sdf::Path) {
        self.set(
            t::ACTIVE_RENDER_SETTINGS_PRIM,
            |f| &mut f.active_render_settings_prim,
            path,
            PartialEq::eq,
        );
    }

    /// Sets `sceneGlobals/primaryCameraPrim` (`SetPrimaryCameraPrimPath`).
    pub fn set_primary_camera(&self, path: sdf::Path) {
        self.set(
            t::PRIMARY_CAMERA_PRIM,
            |f| &mut f.primary_camera_prim,
            path,
            PartialEq::eq,
        );
    }

    /// Sets `sceneGlobals/currentFrame` (`SetCurrentFrame`), compared as a
    /// time code: NaN (the default time) equals NaN.
    pub fn set_current_frame(&self, frame: f64) {
        self.set(t::CURRENT_FRAME, |f| &mut f.current_frame, frame, equal_time_codes);
    }

    /// Sets `sceneGlobals/timeCodesPerSecond` (`SetTimeCodesPerSecond`).
    pub fn set_time_codes_per_second(&self, time_codes_per_second: f64) {
        self.set(
            t::TIME_CODES_PER_SECOND,
            |f| &mut f.time_codes_per_second,
            time_codes_per_second,
            PartialEq::eq,
        );
    }

    /// Sets `sceneGlobals/sceneStateId` (`SetSceneStateId`): a value the
    /// host injects to learn when the scene state it names has been
    /// processed.
    pub fn set_scene_state_id(&self, id: i32) {
        self.set(t::SCENE_STATE_ID, |f| &mut f.scene_state_id, id, PartialEq::eq);
    }
}

impl SceneIndex for SceneGlobalsSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        let mut prim = self.input.prim(path);
        if path.is_abs_root() {
            let ours = self.root.clone();
            prim.data = Some(match prim.data {
                Some(input) => Rc::new(Overlay::new([ours, input])),
                None => ours,
            });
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

impl Observer for SceneGlobalsSceneIndex {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        self.observers.send_added(self, entries);
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        self.observers.send_removed(self, entries);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        self.observers.send_dirtied(self, entries);
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

impl RendererFilter {
    /// The scene globals a host sets ([`SceneGlobalsSceneIndex`]) at phase 0,
    /// `AtStart`, as `UsdImagingGLEngine` registers it for every renderer
    /// ("insert earlier so downstream scene indices can query and be
    /// notified of changes"). `on_built` receives the built index, for the
    /// host to drive, as the engine keeps it. `on_built` runs whenever the
    /// filter is built, before the plugin creates its renderer or declines.
    pub fn scene_globals(on_built: impl Fn(Rc<SceneGlobalsSceneIndex>) + 'static) -> Self {
        Self::new(0, InsertionOrder::AtStart, move |input| {
            let index = SceneGlobalsSceneIndex::new(input);
            on_built(index.clone());
            index as SceneIndexHandle
        })
    }
}

/// The root's `sceneGlobals`, read live from the index's fields
/// (`_SceneGlobalsDataSource`).
struct Globals(Rc<RefCell<Fields>>);

impl Container for Globals {
    fn names(&self) -> Vec<tf::Token> {
        NAMES.into_iter().map(tf::Token::new).collect()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let fields = self.0.borrow();
        match name.as_str() {
            t::ACTIVE_RENDER_PASS_PRIM => fields.active_render_pass_prim.as_ref().map(path_value),
            t::ACTIVE_RENDER_SETTINGS_PRIM => fields.active_render_settings_prim.as_ref().map(path_value),
            t::PRIMARY_CAMERA_PRIM => fields.primary_camera_prim.as_ref().map(path_value),
            t::CURRENT_FRAME => fields.current_frame.map(value),
            t::TIME_CODES_PER_SECOND => fields.time_codes_per_second.map(value),
            t::SCENE_STATE_ID => fields.scene_state_id.map(value),
            _ => None,
        }
    }
}

/// A path's value; the empty path, unlike an absent field, still hides the
/// input's.
fn path_value(path: &sdf::Path) -> DataSource {
    value(vt::Value::Path(path.clone()))
}

/// Whether two frames are equal as time codes: both NaN (the default time),
/// or equal numbers (`_IsEqualTimeCode`).
fn equal_time_codes(a: &f64, b: &f64) -> bool {
    (a.is_nan() && b.is_nan()) || a == b
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hd::data_source::retained::container;
    use crate::hd::locate;
    use crate::hd::scene_index::RetainedSceneIndex;
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    /// The input a stage gives with `startTimeCode = 1001`, `endTimeCode =
    /// 1050`, `timeCodesPerSecond = 24`, `upAxis = "Z"`,
    /// `renderSettingsPrimPath = "/Render/a"` and an untyped `/world`.
    fn authored() -> Rc<RetainedSceneIndex> {
        let input = RetainedSceneIndex::new();
        let root = RetainedContainer::new([
            (
                t::SCENE_GLOBALS,
                container([
                    (t::START_TIME_CODE, value(1001.0f64)),
                    (t::END_TIME_CODE, value(1050.0f64)),
                    (t::TIME_CODES_PER_SECOND, value(24.0f64)),
                    (t::ACTIVE_RENDER_SETTINGS_PRIM, value(vt::Value::Path(p("/Render/a")))),
                ]),
            ),
            ("__usdUpAxis", container([("upAxis", value(tf::Token::from("Z")))])),
        ]);
        input.add_prims([
            (sdf::Path::abs_root(), Prim::new("", root.into_handle())),
            (p("/world"), Prim::new("", RetainedContainer::default().into_handle())),
        ]);
        input
    }

    fn over_authored() -> Rc<SceneGlobalsSceneIndex> {
        SceneGlobalsSceneIndex::new(authored())
    }

    fn read(index: &dyn SceneIndex, locator: &str) -> Option<vt::Value> {
        let root = index.prim(&sdf::Path::abs_root()).data?;
        locate(&root, &Locator::parse(locator)).and_then(|d| d.value())
    }

    fn dirtied_root(field: &str) -> Notice {
        Notice::Dirtied(Dirtied {
            path: sdf::Path::abs_root(),
            locators: LocatorSet::from(Locator::new(["sceneGlobals", field])),
        })
    }

    #[test]
    fn unset_fields_fall_through() {
        let globals = over_authored();
        assert_eq!(read(globals.as_ref(), "sceneGlobals/currentFrame"), None);
        assert_eq!(read(globals.as_ref(), "sceneGlobals/activeRenderPassPrim"), None);
        assert_eq!(read(globals.as_ref(), "sceneGlobals/primaryCameraPrim"), None);
        assert_eq!(read(globals.as_ref(), "sceneGlobals/sceneStateId"), None);
        // From the input, beneath.
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/timeCodesPerSecond"),
            Some(vt::Value::Double(24.0))
        );
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/activeRenderSettingsPrim"),
            Some(vt::Value::Path(p("/Render/a")))
        );
        // Every field is named, set or not, with the input's own.
        let root = globals.prim(&sdf::Path::abs_root()).data.unwrap();
        let mut names = locate(&root, &Locator::parse("sceneGlobals"))
            .unwrap()
            .as_container()
            .unwrap()
            .names();
        names.sort();
        assert_eq!(
            names,
            [
                "activeRenderPassPrim",
                "activeRenderSettingsPrim",
                "currentFrame",
                "endTimeCode",
                "primaryCameraPrim",
                "sceneStateId",
                "startTimeCode",
                "timeCodesPerSecond",
            ]
            .map(tf::Token::from)
        );
    }

    #[test]
    fn overlay_keeps_input() {
        let globals = over_authored();
        globals.set_current_frame(1001.0);
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/currentFrame"),
            Some(vt::Value::Double(1001.0))
        );
        assert_eq!(
            read(globals.as_ref(), "__usdUpAxis/upAxis"),
            Some(vt::Value::Token(tf::Token::from("Z")))
        );
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/startTimeCode"),
            Some(vt::Value::Double(1001.0))
        );
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/endTimeCode"),
            Some(vt::Value::Double(1050.0))
        );
        // Other prims and children pass through.
        assert_eq!(globals.children(&sdf::Path::abs_root()), [p("/world")]);
        assert_eq!(globals.prim(&p("/world")).ty, "");
        assert!(globals.prim(&p("/world")).is_defined());
        let world = globals.prim(&p("/world")).data.unwrap();
        assert!(locate(&world, &Locator::parse("sceneGlobals")).is_none());
    }

    #[test]
    fn set_field_hides_input() {
        let globals = over_authored();
        globals.set_active_render_settings(p("/Render/b"));
        globals.set_time_codes_per_second(48.0);
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/activeRenderSettingsPrim"),
            Some(vt::Value::Path(p("/Render/b")))
        );
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/timeCodesPerSecond"),
            Some(vt::Value::Double(48.0))
        );
    }

    #[test]
    fn empty_path_hides_input() {
        let globals = over_authored();
        globals.set_active_render_settings(sdf::Path::default());
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/activeRenderSettingsPrim"),
            Some(vt::Value::Path(sdf::Path::default()))
        );
    }

    #[test]
    fn reads_are_live() {
        let globals = over_authored();
        let root = globals.prim(&sdf::Path::abs_root()).data.unwrap();
        globals.set_active_render_pass(p("/Render/pass"));
        globals.set_primary_camera(p("/world/cam"));
        globals.set_current_frame(12.5);
        globals.set_scene_state_id(7);
        let at = |l: &str| locate(&root, &Locator::parse(l)).and_then(|d| d.value());
        assert_eq!(
            at("sceneGlobals/activeRenderPassPrim"),
            Some(vt::Value::Path(p("/Render/pass")))
        );
        assert_eq!(
            at("sceneGlobals/primaryCameraPrim"),
            Some(vt::Value::Path(p("/world/cam")))
        );
        assert_eq!(at("sceneGlobals/currentFrame"), Some(vt::Value::Double(12.5)));
        assert_eq!(at("sceneGlobals/sceneStateId"), Some(vt::Value::Int(7)));
    }

    #[test]
    fn globals_alone_without_input() {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/a"), Prim::new("mesh", RetainedContainer::default().into_handle()))]);
        let globals = SceneGlobalsSceneIndex::new(input);
        let root = globals.prim(&sdf::Path::abs_root());
        assert!(root.is_defined());
        assert_eq!(root.data.unwrap().names(), [tf::Token::from("sceneGlobals")]);
        globals.set_current_frame(3.0);
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/currentFrame"),
            Some(vt::Value::Double(3.0))
        );
    }

    #[test]
    fn setters_dirty_own_field() {
        let globals = over_authored();
        let recorder = RecordingObserver::on(globals.as_ref());
        globals.set_active_render_pass(p("/Render/pass"));
        assert_eq!(recorder.take(), [dirtied_root("activeRenderPassPrim")]);
        globals.set_active_render_settings(p("/Render/b"));
        assert_eq!(recorder.take(), [dirtied_root("activeRenderSettingsPrim")]);
        globals.set_primary_camera(p("/cam"));
        assert_eq!(recorder.take(), [dirtied_root("primaryCameraPrim")]);
        globals.set_current_frame(1.0);
        assert_eq!(recorder.take(), [dirtied_root("currentFrame")]);
        globals.set_time_codes_per_second(30.0);
        assert_eq!(recorder.take(), [dirtied_root("timeCodesPerSecond")]);
        globals.set_scene_state_id(1);
        assert_eq!(recorder.take(), [dirtied_root("sceneStateId")]);
    }

    #[test]
    fn equal_value_is_silent() {
        let globals = over_authored();
        let recorder = RecordingObserver::on(globals.as_ref());
        // The input gives 24 and /Render/a; the first set still notifies.
        globals.set_time_codes_per_second(24.0);
        globals.set_active_render_settings(p("/Render/a"));
        assert_eq!(
            recorder.take(),
            [
                dirtied_root("timeCodesPerSecond"),
                dirtied_root("activeRenderSettingsPrim")
            ]
        );
        globals.set_time_codes_per_second(24.0);
        globals.set_active_render_settings(p("/Render/a"));
        globals.set_active_render_pass(sdf::Path::default());
        globals.set_active_render_pass(sdf::Path::default());
        globals.set_scene_state_id(0);
        globals.set_scene_state_id(0);
        assert_eq!(
            recorder.take(),
            [dirtied_root("activeRenderPassPrim"), dirtied_root("sceneStateId")]
        );
    }

    #[test]
    fn nan_frames_and_rates() {
        let globals = over_authored();
        let recorder = RecordingObserver::on(globals.as_ref());
        globals.set_current_frame(f64::NAN);
        globals.set_current_frame(f64::NAN);
        assert_eq!(recorder.take(), [dirtied_root("currentFrame")]);
        globals.set_time_codes_per_second(f64::NAN);
        globals.set_time_codes_per_second(f64::NAN);
        assert_eq!(
            recorder.take(),
            [dirtied_root("timeCodesPerSecond"), dirtied_root("timeCodesPerSecond")]
        );
    }

    #[test]
    fn current_frame_round_trip() {
        let globals = over_authored();
        let recorder = RecordingObserver::on(globals.as_ref());
        globals.set_current_frame(1001.0);
        globals.set_current_frame(1001.0);
        globals.set_current_frame(1002.0);
        assert_eq!(
            recorder.take(),
            [dirtied_root("currentFrame"), dirtied_root("currentFrame")]
        );
        assert_eq!(
            read(globals.as_ref(), "sceneGlobals/currentFrame"),
            Some(vt::Value::Double(1002.0))
        );
    }

    #[test]
    fn input_notices_pass_through() {
        let input = RetainedSceneIndex::new();
        let globals = SceneGlobalsSceneIndex::new(input.clone());
        let recorder = RecordingObserver::on(globals.as_ref());
        input.add_prims([(
            p("/a"),
            Prim::new("mesh", RetainedContainer::new([("x", value(1.0f64))]).into_handle()),
        )]);
        input.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("x")))]);
        input.remove_prims([p("/a")]);
        assert_eq!(
            recorder.take(),
            [
                Notice::Added(Added {
                    path: p("/a"),
                    ty: tf::Token::from("mesh"),
                }),
                Notice::Dirtied(Dirtied {
                    path: p("/a"),
                    locators: LocatorSet::from(Locator::parse("x")),
                }),
                Notice::Removed(Removed { path: p("/a") }),
            ]
        );
    }
}
