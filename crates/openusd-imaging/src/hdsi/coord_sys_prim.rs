//! `CoordSysPrimSceneIndex`: a `coordSys` prim for every coordinate system
//! bound, as `HdsiCoordSysPrimSceneIndex`.
//!
//! When a prim `P` binds the name `FOO` to a prim `Q` (`coordSysBinding/FOO`
//! is `Q`), the index adds the prim `Q/__coordSys_FOO` of type `coordSys`
//! and rewrites `P`'s binding to name it. The added prim carries
//! - `coordSys/name`, `FOO`;
//! - `xform`, `Q`'s own, read from the input;
//! - `__dependencies/xformDependency`, its `xform` on `Q`'s `xform`, so that
//!   a renderer filter forwarding dependencies dirties it when `Q` moves.
//!
//! Some renderers accept a binding to a `coordSys` prim only, where USD lets
//! one target any prim. A binding to an empty or non-prim path is left as it
//! is and adds nothing (`UsdImagingDelegate` added property-path prims of
//! its own). A `coordSys` prim is shared by the bindings of its name to its
//! target, counted, and removed with the last of them.
//!
//! It is in no UsdImaging chain: a renderer that wants it adds it over its
//! input, after flattening has given each prim the bindings it inherits
//! (hdPrman adds it at phase 900, `AtEnd`).
//!
//! Notices are Hydra's, quirk included: an added entry, or a dirtied one
//! intersecting `coordSysBinding`, drops the prim's bindings and counts them
//! again, then sends the entries, the `coordSys` prims added, then those
//! removed. A prim that held the only binding of its `coordSys` prim and is
//! added again, or dirtied at `coordSysBinding`, without its binding
//! changing, therefore has that prim notified added, then removed, while the
//! index still answers it. Removing a targeted prim does not release the
//! bindings to it: its `coordSys` prims are still listed and answered, and
//! are not notified added again when the target comes back.
//!
//! A binding whose name is not an identifier (`ns:foo`) names the empty
//! path, as Hydra's. Hydra also lists that empty path among the target's
//! children and notifies it; this index adds no prim for it.
//!
//! As Hydra's, it does not look for a prim of the input at the path it
//! generates: an authored child `Q/__coordSys_FOO` is hidden behind the
//! `coordSys` prim while a binding holds it, listed twice among `Q`'s
//! children, and notified removed with the last binding although the input
//! still holds it. A renderer that needs otherwise wraps the filter in a
//! renderer filter of its own.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use openusd::sdf;
use openusd::tf::Token;
use openusd::vt::Value;

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, ContainerHandle, DataSource};
use crate::hd::locator::Locator;
use crate::hd::scene_index::{
    Added, Dirtied, Observer, Observers, Prim, Removed, Renamed, SceneIndex, SceneIndexHandle,
    renamed_as_removed_and_added,
};
use crate::hd::schema::{DependencySchema, member_container};
use crate::hd::tokens::{coord_sys, dependencies, prim_type, xform};

/// The prefix of the name of a `coordSys` prim this index adds.
pub const COORD_SYS_PRIM_PREFIX: &str = "__coordSys_";

/// The name of the `coordSys` prim's dependency on its target's transform.
const XFORM_DEPENDENCY: &str = "xformDependency";

/// Whether a binding to `target` is left alone (`_IgnoreBinding`).
fn ignored(target: &sdf::Path) -> bool {
    target.is_empty() || !target.is_prim()
}

/// The `coordSys` prim for the binding of `name` to `target`
/// (`_PathForCoordSysPrim`). `None` where the prim name is not an
/// identifier (a namespaced instance name), where C++ `AppendChild` gives
/// the empty path.
pub fn coord_sys_prim_path(target: &sdf::Path, name: &Token) -> Option<sdf::Path> {
    target
        .append_child(format!("{COORD_SYS_PRIM_PREFIX}{}", name.as_str()))
        .ok()
}

/// One binding a prim makes: its name and the prim it targets.
type Binding = (Token, sdf::Path);

#[derive(Default)]
struct State {
    /// The bindings each prim makes (`_primToBindings`).
    bindings: BTreeMap<sdf::Path, Vec<Binding>>,
    /// The bindings to each targeted prim, counted by name
    /// (`_targetedPrimToNameToRefCount`).
    targeted: BTreeMap<sdf::Path, BTreeMap<Token, usize>>,
}

impl State {
    /// Drops `bindings`' counts, recording each `coordSys` prim that loses
    /// its last binding (`_RemoveBindings`).
    fn release(&mut self, bindings: &[Binding], removed: &mut BTreeSet<sdf::Path>) {
        for (name, target) in bindings {
            let Some(names) = self.targeted.get_mut(target) else {
                continue;
            };
            let Some(count) = names.get_mut(name) else {
                continue;
            };
            if *count == 0 {
                continue;
            }
            *count -= 1;
            if *count > 0 {
                continue;
            }
            if let Some(path) = coord_sys_prim_path(target, name) {
                removed.insert(path);
            }
            names.remove(name);
            if names.is_empty() {
                self.targeted.remove(target);
            }
        }
    }

    /// `_RemoveBindingsForPrim`.
    fn remove_prim(&mut self, prim: &sdf::Path, removed: &mut BTreeSet<sdf::Path>) {
        if let Some(bindings) = self.bindings.remove(prim) {
            self.release(&bindings, removed);
        }
    }

    /// `_RemoveBindingsForSubtree`: the bindings of `root` and every prim
    /// under it.
    fn remove_subtree(&mut self, root: &sdf::Path, removed: &mut BTreeSet<sdf::Path>) {
        // Paths are ordered by their text: the subtree follows `root`, mixed
        // with siblings whose names extend its own.
        let under: Vec<sdf::Path> = self
            .bindings
            .range(root.clone()..)
            .map(|(path, _)| path)
            .take_while(|path| path.as_str().starts_with(root.as_str()))
            .filter(|path| path.has_prefix(root))
            .cloned()
            .collect();
        for path in under {
            self.remove_prim(&path, removed);
        }
    }
}

/// A scene index adding a `coordSys` prim per bound coordinate system.
pub struct CoordSysPrimSceneIndex {
    input: SceneIndexHandle,
    me: Weak<CoordSysPrimSceneIndex>,
    state: RefCell<State>,
    observers: Observers,
}

impl CoordSysPrimSceneIndex {
    /// A coordinate system prim index over `input`, counting the bindings
    /// of every prim `input` holds.
    pub fn new(input: SceneIndexHandle) -> Rc<Self> {
        let index = Rc::new_cyclic(|me| Self {
            input: input.clone(),
            me: me.clone(),
            state: RefCell::default(),
            observers: Observers::default(),
        });
        // `HdSceneIndexPrimView`: the root, then its descendants, parents
        // first.
        let mut added = BTreeSet::new();
        let mut stack = vec![sdf::Path::abs_root()];
        while let Some(path) = stack.pop() {
            let mut children = input.children(&path);
            children.reverse();
            stack.extend(children);
            index.add_prim(&path, &mut added);
        }
        let observer: Weak<dyn Observer> = index.me.clone();
        input.add_observer(observer);
        index
    }

    /// Counts the bindings `prim` makes in the input, recording each
    /// `coordSys` prim gaining its first (`_AddBindingsForPrim`).
    fn add_prim(&self, prim: &sdf::Path, added: &mut BTreeSet<sdf::Path>) {
        let Some(schema) = self
            .input
            .prim(prim)
            .data
            .and_then(|data| member_container(&data, coord_sys::COORD_SYS_BINDING))
        else {
            return;
        };
        let mut state = self.state.borrow_mut();
        let mut bindings = Vec::new();
        for name in schema.names() {
            let Some(target) = binding_path(&schema, &name) else {
                continue;
            };
            if ignored(&target) {
                continue;
            }
            let count = state
                .targeted
                .entry(target.clone())
                .or_default()
                .entry(name.clone())
                .or_insert(0);
            if *count == 0
                && let Some(path) = coord_sys_prim_path(&target, &name)
            {
                added.insert(path);
            }
            *count += 1;
            bindings.push((name, target));
        }
        // `emplace`: a prim's bindings already recorded are kept.
        state.bindings.entry(prim.clone()).or_insert(bindings);
    }

    /// The data of the `coordSys` prim at `path`, if this index adds one
    /// there (`_GetCoordSysPrimSource`).
    fn coord_sys_prim(&self, path: &sdf::Path) -> Option<ContainerHandle> {
        if path.is_abs_root() {
            return None;
        }
        let name = path.name()?.strip_prefix(COORD_SYS_PRIM_PREFIX)?;
        let target = path.parent()?;
        let state = self.state.borrow();
        let name = Token::from(name);
        state.targeted.get(&target)?.get(&name)?;
        Some(Rc::new(CoordSysPrim {
            input: self.input.clone(),
            target,
            name,
        }))
    }

    /// Sends the entries, then the `coordSys` prims added, then those
    /// removed.
    fn send_changes(&self, added: BTreeSet<sdf::Path>, removed: BTreeSet<sdf::Path>) {
        if !added.is_empty() {
            let entries: Vec<Added> = added
                .into_iter()
                .map(|path| Added {
                    path,
                    ty: Token::from(prim_type::COORD_SYS),
                })
                .collect();
            self.observers.send_added(self, &entries);
        }
        if !removed.is_empty() {
            let entries: Vec<Removed> = removed.into_iter().map(|path| Removed { path }).collect();
            self.observers.send_removed(self, &entries);
        }
    }
}

/// The path a binding names, if it is a path (`HdPathDataSource::Cast`).
fn binding_path(bindings: &ContainerHandle, name: &Token) -> Option<sdf::Path> {
    match bindings.get(name)?.value()? {
        Value::Path(path) => Some(path),
        _ => None,
    }
}

impl SceneIndex for CoordSysPrimSceneIndex {
    fn prim(&self, path: &sdf::Path) -> Prim {
        if let Some(data) = self.coord_sys_prim(path) {
            return Prim {
                ty: Token::from(prim_type::COORD_SYS),
                data: Some(data),
            };
        }
        let prim = self.input.prim(path);
        let Some(local) = prim.data else {
            return prim;
        };
        Prim {
            ty: prim.ty,
            data: Some(Rc::new(Rewritten(local))),
        }
    }

    fn children(&self, path: &sdf::Path) -> Vec<sdf::Path> {
        let mut children = self.input.children(path);
        if let Some(names) = self.state.borrow().targeted.get(path) {
            children.extend(names.keys().filter_map(|name| coord_sys_prim_path(path, name)));
        }
        children
    }

    fn add_observer(&self, observer: Weak<dyn Observer>) {
        self.observers.add(observer);
    }

    fn remove_observer(&self, observer: &Weak<dyn Observer>) {
        self.observers.remove(observer);
    }
}

impl Observer for CoordSysPrimSceneIndex {
    fn added(&self, _: &dyn SceneIndex, entries: &[Added]) {
        let (mut added, mut removed) = (BTreeSet::new(), BTreeSet::new());
        for e in entries {
            self.state.borrow_mut().remove_prim(&e.path, &mut removed);
            self.add_prim(&e.path, &mut added);
        }
        self.observers.send_added(self, entries);
        self.send_changes(added, removed);
    }

    fn removed(&self, _: &dyn SceneIndex, entries: &[Removed]) {
        let mut removed = BTreeSet::new();
        {
            let mut state = self.state.borrow_mut();
            if !state.bindings.is_empty() {
                for e in entries {
                    state.remove_subtree(&e.path, &mut removed);
                }
            }
        }
        self.observers.send_removed(self, entries);
        self.send_changes(BTreeSet::new(), removed);
    }

    fn dirtied(&self, _: &dyn SceneIndex, entries: &[Dirtied]) {
        let binding = Locator::new([coord_sys::COORD_SYS_BINDING]);
        let (mut added, mut removed) = (BTreeSet::new(), BTreeSet::new());
        for e in entries.iter().filter(|e| e.locators.intersects(&binding)) {
            self.state.borrow_mut().remove_prim(&e.path, &mut removed);
            self.add_prim(&e.path, &mut added);
        }
        self.observers.send_dirtied(self, entries);
        self.send_changes(added, removed);
    }

    fn renamed(&self, sender: &dyn SceneIndex, entries: &[Renamed]) {
        renamed_as_removed_and_added(self, sender, entries);
    }
}

/// A `coordSys` prim's data (`_CoordSysPrimDataSource`).
struct CoordSysPrim {
    input: SceneIndexHandle,
    /// The targeted prim.
    target: sdf::Path,
    name: Token,
}

impl Container for CoordSysPrim {
    fn names(&self) -> Vec<Token> {
        vec![
            Token::from(coord_sys::COORD_SYS),
            Token::from(xform::XFORM),
            Token::from(dependencies::DEPENDENCIES),
        ]
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        match name.as_str() {
            coord_sys::COORD_SYS => Some(container([(coord_sys::NAME, value(Value::Token(self.name.clone())))])),
            xform::XFORM => self.input.prim(&self.target).data?.get(name),
            dependencies::DEPENDENCIES => {
                let locator = Locator::new([xform::XFORM]);
                Some(container([(
                    XFORM_DEPENDENCY,
                    DependencySchema::build(Some(&self.target), &locator, &locator),
                )]))
            }
            _ => None,
        }
    }
}

/// A prim's data with its bindings naming the `coordSys` prims
/// (`_PrimDataSource`).
struct Rewritten(ContainerHandle);

impl Container for Rewritten {
    fn names(&self) -> Vec<Token> {
        self.0.names()
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        let source = self.0.get(name);
        if name != coord_sys::COORD_SYS_BINDING {
            return source;
        }
        let bindings = source?.as_container()?.clone();
        Some(DataSource::Container(Rc::new(RewrittenBindings(bindings))))
    }
}

/// Bindings naming the `coordSys` prims (`_CoordSysBindingDataSource`).
struct RewrittenBindings(ContainerHandle);

impl Container for RewrittenBindings {
    fn names(&self) -> Vec<Token> {
        self.0.names()
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        let source = self.0.get(name)?;
        let Some(Value::Path(target)) = source.value() else {
            return None;
        };
        if ignored(&target) {
            return Some(source);
        }
        // A name that is not an identifier names the empty path, as in C++.
        let path = coord_sys_prim_path(&target, name).unwrap_or_default();
        Some(value(Value::Path(path)))
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use openusd::gf;
    use openusd::vt::Value;

    use super::CoordSysPrimSceneIndex;
    use crate::hd::data_source::locate;
    use crate::hd::data_source::retained::{RetainedContainer, container, value};
    use crate::hd::locator::{Locator, LocatorSet};
    use crate::hd::scene_index::tests::{Notice, RecordingObserver};
    use crate::hd::scene_index::{Added, Dirtied, Prim, Removed, RetainedSceneIndex, SceneIndex};
    use crate::hd::schema::{XformSchema, member_container};

    fn p(s: &str) -> openusd::sdf::Path {
        openusd::sdf::path(s).unwrap()
    }

    fn translation(x: f64, y: f64, z: f64) -> gf::Mat4d {
        gf::Mat4d::translation([x, y, z])
    }

    /// The bindings of the prim at `path`, sorted by name.
    fn bindings(index: &dyn SceneIndex, path: &str) -> Vec<(String, String)> {
        let Some(data) = index.prim(&p(path)).data else {
            return Vec::new();
        };
        let Some(schema) = member_container(&data, "coordSysBinding") else {
            return Vec::new();
        };
        let mut out: Vec<(String, String)> = schema
            .names()
            .into_iter()
            .filter_map(|name| match schema.get(&name)?.value()? {
                Value::Path(target) => Some((name.as_str().to_owned(), target.as_str().to_owned())),
                _ => None,
            })
            .collect();
        out.sort();
        out
    }

    fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
        expected
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect()
    }

    /// A prim of type `ty` binding `bindings`, with `xform` if given.
    fn prim(ty: &str, bindings: &[(&str, &str)], xform: Option<gf::Mat4d>) -> Prim {
        let mut data = RetainedContainer::default();
        if !bindings.is_empty() {
            let bindings: Vec<(&str, _)> = bindings
                .iter()
                .map(|(name, path)| (*name, value(Value::Path(p(path)))))
                .collect();
            data.set("coordSysBinding", container(bindings));
        }
        if let Some(matrix) = xform {
            data.set("xform", container([("matrix", value(Value::Matrix4d(matrix)))]));
        }
        Prim::new(ty, data.into_handle())
    }

    fn binder(bindings: &[(&str, &str)]) -> Prim {
        prim("mesh", bindings, None)
    }

    fn xformable(x: f64) -> Prim {
        prim("", &[], Some(translation(x, 0.0, 0.0)))
    }

    fn added(path: &str, ty: &str) -> Notice {
        Notice::Added(Added {
            path: p(path),
            ty: ty.into(),
        })
    }

    fn removed(path: &str) -> Notice {
        Notice::Removed(Removed { path: p(path) })
    }

    fn dirtied(path: &str, locator: &str) -> Notice {
        Notice::Dirtied(Dirtied {
            path: p(path),
            locators: LocatorSet::from(Locator::parse(locator)),
        })
    }

    fn retained() -> (
        Rc<RetainedSceneIndex>,
        Rc<CoordSysPrimSceneIndex>,
        Rc<RecordingObserver>,
    ) {
        let input = RetainedSceneIndex::new();
        input.add_prims([(p("/q"), xformable(1.0)), (p("/r"), xformable(2.0))]);
        let index = CoordSysPrimSceneIndex::new(input.clone());
        let recorder = RecordingObserver::on(index.as_ref());
        (input, index, recorder)
    }

    #[test]
    fn added_under_targets() {
        // A flattened scene: each prim holds the bindings it inherits.
        let world = [("worldSpace", "/World/Space")];
        let model = [("modelSpace", "/World/model"), ("worldSpace", "/World/Other")];
        let input = RetainedSceneIndex::new();
        input.add_prims([
            (p("/World"), prim("", &world, None)),
            (p("/World/Space"), prim("", &world, Some(translation(1.0, 2.0, 3.0)))),
            (p("/World/Other"), prim("", &world, None)),
            (p("/World/model"), prim("mesh", &model, None)),
            (p("/World/model/leaf"), prim("mesh", &model, None)),
            (p("/World/legacy"), prim("mesh", &world, None)),
        ]);
        let index = CoordSysPrimSceneIndex::new(input);

        let space = p("/World/Space/__coordSys_worldSpace");
        assert!(index.children(&p("/World/Space")).contains(&space));
        for path in [
            "/World/Other/__coordSys_worldSpace",
            "/World/model/__coordSys_modelSpace",
        ] {
            assert!(index.children(&p(path).parent().unwrap()).contains(&p(path)), "{path}");
        }

        let prim = index.prim(&space);
        assert_eq!(prim.ty, "coordSys");
        let data = prim.data.unwrap();
        assert_eq!(
            locate(&data, &Locator::parse("coordSys/name")).and_then(|d| d.value()),
            Some(Value::Token("worldSpace".into()))
        );
        let matrix = XformSchema::get(&data).unwrap().matrix_value().unwrap();
        assert_eq!(matrix, translation(1.0, 2.0, 3.0));
        assert_eq!(
            locate(
                &data,
                &Locator::parse("__dependencies/xformDependency/dependedOnPrimPath")
            )
            .and_then(|d| d.value()),
            Some(Value::Path(p("/World/Space")))
        );

        // Bindings name the coordSys prims.
        assert_eq!(
            bindings(index.as_ref(), "/World/model/leaf"),
            pairs(&[
                ("modelSpace", "/World/model/__coordSys_modelSpace"),
                ("worldSpace", "/World/Other/__coordSys_worldSpace"),
            ])
        );
        // A prim the filter does not add is not answered.
        assert!(index.prim(&p("/World/Space/__coordSys_modelSpace")).data.is_none());
    }

    #[test]
    fn bindings_add_and_remove() {
        let (input, index, recorder) = retained();
        input.add_prims([(p("/a"), binder(&[("foo", "/q")]))]);
        assert_eq!(
            recorder.take(),
            [added("/a", "mesh"), added("/q/__coordSys_foo", "coordSys")]
        );

        // A second binding of the name to the same prim shares it.
        input.add_prims([(p("/b"), binder(&[("foo", "/q")]))]);
        assert_eq!(recorder.take(), [added("/b", "mesh")]);

        // Retargeted: the new target's prim added, the old one kept for /b.
        input.add_prims([(p("/a"), binder(&[("foo", "/r")]))]);
        assert_eq!(
            recorder.take(),
            [added("/a", "mesh"), added("/r/__coordSys_foo", "coordSys")]
        );

        input.remove_prims([p("/b")]);
        assert_eq!(recorder.take(), [removed("/b"), removed("/q/__coordSys_foo")]);
        assert!(index.prim(&p("/q/__coordSys_foo")).data.is_none());
        assert!(!index.children(&p("/q")).contains(&p("/q/__coordSys_foo")));
        assert!(index.prim(&p("/r/__coordSys_foo")).data.is_some());
    }

    #[test]
    fn ancestor_removal_releases() {
        let (input, index, recorder) = retained();
        input.add_prims([
            (p("/g"), Prim::new("", RetainedContainer::default().into_handle())),
            (p("/g/a"), binder(&[("foo", "/q"), ("bar", "/r")])),
            // A sibling whose name extends the removed prim's is kept.
            (p("/g2"), binder(&[("baz", "/q")])),
        ]);
        recorder.take();
        input.remove_prims([p("/g")]);
        assert_eq!(
            recorder.take(),
            [
                removed("/g"),
                removed("/q/__coordSys_foo"),
                removed("/r/__coordSys_bar")
            ]
        );
        assert!(index.prim(&p("/q/__coordSys_baz")).data.is_some());
    }

    #[test]
    fn dirtied_binding_recounted() {
        let (input, index, recorder) = retained();
        input.add_prims([(p("/a"), binder(&[("foo", "/q")]))]);
        recorder.take();
        // Hydra drops the prim's bindings and counts them again: the only
        // binding of its prim notifies it added, then removed.
        input.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("coordSysBinding")))]);
        assert_eq!(
            recorder.take(),
            [
                dirtied("/a", "coordSysBinding"),
                added("/q/__coordSys_foo", "coordSys"),
                removed("/q/__coordSys_foo")
            ]
        );
        // The index still answers it.
        assert!(index.prim(&p("/q/__coordSys_foo")).data.is_some());
        // Another locator recounts nothing.
        input.dirty_prims([(p("/a"), LocatorSet::from(Locator::parse("xform")))]);
        assert_eq!(recorder.take(), [dirtied("/a", "xform")]);
    }

    #[test]
    fn non_prim_target_ignored() {
        let (input, index, recorder) = retained();
        input.add_prims([(p("/a"), binder(&[("foo", "/q.attr")]))]);
        assert_eq!(recorder.take(), [added("/a", "mesh")]);
        assert_eq!(bindings(index.as_ref(), "/a"), pairs(&[("foo", "/q.attr")]));
    }

    #[test]
    fn non_identifier_name() {
        let (input, index, recorder) = retained();
        input.add_prims([(p("/a"), binder(&[("ns:foo", "/q"), ("a.b", "/q"), ("a/b", "/q")]))]);
        // No name makes a child prim: nothing is added under `/q`.
        assert_eq!(recorder.take(), [added("/a", "mesh")]);
        assert_eq!(index.children(&p("/q")), Vec::<openusd::sdf::Path>::new());
        // Each binding names the empty path, masking any weaker one.
        assert_eq!(
            bindings(index.as_ref(), "/a"),
            pairs(&[("a.b", ""), ("a/b", ""), ("ns:foo", "")])
        );
    }
}
