//! Data sources: the lazily read tree of data a prim holds (containers,
//! vectors and sampled values), as `HdDataSource` in Hydra.
//!
//! # Path values
//!
//! A Hydra field typed as one `SdfPath` (`materialBindings/<purpose>/path`,
//! `instance/instancer`, `__usdPrimInfo/niPrototypePath`,
//! `sceneGlobals/activeRenderSettingsPrim`, ...) is a `Value::Path`, the
//! field absent where Hydra's path would be empty unless Hydra reads the
//! empty path (`sceneGlobals`); a field
//! Hydra types as a path array (`VtArray<SdfPath>`) is a `Value::PathVec` of
//! any length. A `Value::Path` is in memory only: openusd's writers refuse
//! it.

use std::any::Any;
use std::collections::HashSet;
use std::fmt;
use std::rc::Rc;

use openusd::{tf, vt};

use crate::hd::locator::{Locator, LocatorSet};

/// Named children, read on demand (`HdContainerDataSource`).
///
/// A container is [`Any`]. A filter recovers its own container type from a
/// [`ContainerHandle`] by upcasting it to `Rc<dyn Any>` and downcasting that
/// (C++ `Cast` of a typed data source handle).
pub trait Container: Any {
    /// The names this container answers.
    fn names(&self) -> Vec<tf::Token>;
    /// The child named `name`, or `None` when it has none.
    fn get(&self, name: &tf::Token) -> Option<DataSource>;
    /// This container as one that can drop part of what it caches, or `None`
    /// when it cannot (C++ `HdInvalidatableContainerDataSource::Cast`).
    fn as_invalidatable(&self) -> Option<&dyn Invalidatable> {
        None
    }
}

/// A container that caches what it computes and can drop the part a set of
/// locators names (`HdInvalidatableContainerDataSource`).
pub trait Invalidatable {
    /// Drops what `dirty` names, relative to this container. Whether
    /// anything was dropped.
    fn invalidate(&self, dirty: &LocatorSet) -> bool;
}

/// Indexed elements, read on demand (`HdVectorDataSource`).
pub trait Vector {
    /// The number of elements.
    fn len(&self) -> usize;
    /// Whether there are no elements.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// The element at `index`, or `None` past the end.
    fn get(&self, index: usize) -> Option<DataSource>;
}

/// A value over time (`HdSampledDataSource`).
///
/// Times are offsets from the owning scene index's current time.
pub trait Sampled {
    /// The value at `offset` from the index's time.
    fn value(&self, offset: f32) -> Option<vt::Value>;
    /// The offsets to sample to cover `[start, end]`, or `None` when the
    /// value is uniform over it (read it at offset 0)
    /// (`GetContributingSampleTimesForInterval`).
    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>>;
}

/// A shared container handle.
///
/// TODO(rayon): Hydra reads a prim's data sources from many threads at once
/// (`HdSceneIndexAdapterSceneDelegate::Sync`). `Arc` handles and `Send +
/// Sync` data sources would let a consumer read independent prims in
/// parallel.
pub type ContainerHandle = Rc<dyn Container>;
/// A shared vector handle.
pub type VectorHandle = Rc<dyn Vector>;
/// A shared sampled value handle.
pub type SampledHandle = Rc<dyn Sampled>;

/// Any data source.
#[derive(Clone)]
pub enum DataSource {
    /// Named children.
    Container(ContainerHandle),
    /// Indexed elements.
    Vector(VectorHandle),
    /// A value over time.
    Sampled(SampledHandle),
    /// A block (`HdBlockDataSource`): in an [`Overlay`], it hides what
    /// weaker containers give at its name.
    Block,
}

impl DataSource {
    /// Whether this is a block.
    pub fn is_block(&self) -> bool {
        matches!(self, DataSource::Block)
    }

    /// This data source as a container.
    pub fn as_container(&self) -> Option<&ContainerHandle> {
        match self {
            DataSource::Container(c) => Some(c),
            _ => None,
        }
    }

    /// This data source as a vector.
    pub fn as_vector(&self) -> Option<&VectorHandle> {
        match self {
            DataSource::Vector(v) => Some(v),
            _ => None,
        }
    }

    /// This data source as a sampled value.
    pub fn as_sampled(&self) -> Option<&SampledHandle> {
        match self {
            DataSource::Sampled(s) => Some(s),
            _ => None,
        }
    }

    /// The value at offset 0, for a sampled data source.
    pub fn value(&self) -> Option<vt::Value> {
        self.as_sampled().and_then(|s| s.value(0.0))
    }
}

impl fmt::Debug for DataSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DataSource::Container(c) => f.debug_tuple("Container").field(&c.names()).finish(),
            DataSource::Vector(v) => f.debug_tuple("Vector").field(&v.len()).finish(),
            DataSource::Sampled(s) => f.debug_tuple("Sampled").field(&s.value(0.0)).finish(),
            DataSource::Block => f.write_str("Block"),
        }
    }
}

/// The data source `locator` names under `container`, or the container
/// itself for the empty locator (`HdContainerDataSource::Get`). A block at
/// the locator is answered as it is.
pub fn locate(container: &ContainerHandle, locator: &Locator) -> Option<DataSource> {
    let mut current = DataSource::Container(container.clone());
    for element in locator.elements() {
        current = current.as_container()?.get(element)?;
    }
    Some(current)
}

/// A hash of `source`'s structure and its values at offset 0
/// (`HdDataSourceHash(ds, 0, 0)`). Data equal in value hashes equal,
/// whatever order a container lists its names in: names are taken sorted
/// and once each, a child that is absent is skipped, and every container
/// and vector is bracketed, each child marked, as C++ marks them. A value
/// is hashed by its text, a dictionary's entries in key order. The code is
/// stable across runs but is not the one C++ computes.
pub fn hash(source: &DataSource) -> u64 {
    fn feed(source: &DataSource, h: &mut tf::HashState) {
        match source {
            DataSource::Container(c) => {
                let mut names = c.names();
                names.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
                names.dedup();
                h.append("CB");
                for name in names {
                    if let Some(child) = c.get(&name) {
                        h.append("Key");
                        h.append(name.as_str());
                        h.append("Value");
                        feed(&child, h);
                    }
                }
                h.append("CE");
            }
            DataSource::Vector(v) => {
                h.append("VB");
                for i in 0..v.len() {
                    h.append("Element");
                    if let Some(child) = v.get(i) {
                        feed(&child, h);
                    }
                }
                h.append("VE");
            }
            DataSource::Sampled(s) => match s.value(0.0) {
                Some(v) => feed_value(&v, h),
                None => h.append("None"),
            },
            DataSource::Block => h.append("Block"),
        }
    }
    // A map's entries are taken in key order, whatever order it lists
    // them in.
    fn feed_dictionary(tag: &str, d: &vt::Dictionary, h: &mut tf::HashState) {
        let mut entries: Vec<_> = d.iter().collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
        h.append(tag);
        for (key, value) in entries {
            h.append(key);
            feed_value(value, h);
        }
        h.append("DE");
    }
    fn feed_value(v: &vt::Value, h: &mut tf::HashState) {
        match v {
            vt::Value::Dictionary(d) => feed_dictionary("DB", d, h),
            vt::Value::UnregisteredDictionary(d) => feed_dictionary("UDB", d, h),
            vt::Value::VariantSelectionMap(m) => {
                let mut entries: Vec<_> = m.iter().collect();
                entries.sort_unstable();
                h.append(format!("VSM{entries:?}"));
            }
            vt::Value::ValueVec(values) => {
                h.append("VVB");
                for value in values {
                    feed_value(value, h);
                }
                h.append("VVE");
            }
            other => h.append(format!("{other:?}")),
        }
    }
    let mut h = tf::HashState::default();
    feed(source, &mut h);
    h.code()
}

/// Containers overlaid, stronger first, as `HdOverlayContainerDataSource`.
///
/// Its names are the union of its containers' (a blocked name included, as
/// Hydra lists it). A name answers from the containers that have it,
/// strongest first: containers found there are overlaid in turn, and the
/// first data source that is not a container ends the search. That data
/// source is the answer when no container came before it; a block answers
/// nothing, hiding what weaker containers give at that name.
pub struct Overlay(Vec<ContainerHandle>);

impl Overlay {
    /// The overlay of `containers`, strongest first.
    pub fn new(containers: impl IntoIterator<Item = ContainerHandle>) -> Self {
        Self(containers.into_iter().collect())
    }

    /// The overlay of `containers` as a handle; a single container is
    /// returned as it is.
    pub fn handle(containers: impl IntoIterator<Item = ContainerHandle>) -> ContainerHandle {
        let mut containers: Vec<ContainerHandle> = containers.into_iter().collect();
        if containers.len() == 1
            && let Some(only) = containers.pop()
        {
            return only;
        }
        Rc::new(Self(containers))
    }

    /// The union of `names`, each kept at its first place, the names seen
    /// held in a set as Hydra's overlay holds them; a container's names are
    /// distinct, so a single list is returned as it is.
    pub fn union(names: impl IntoIterator<Item = Vec<tf::Token>>) -> Vec<tf::Token> {
        let mut lists = names.into_iter();
        let Some(mut union) = lists.next() else {
            return Vec::new();
        };
        let mut rest = lists.flatten().peekable();
        if rest.peek().is_none() {
            return union;
        }
        let mut seen: HashSet<tf::Token> = union.iter().cloned().collect();
        for name in rest {
            if seen.insert(name.clone()) {
                union.push(name);
            }
        }
        union
    }

    /// What an overlay answers at one name from what each of its containers
    /// answers there, stronger first. A single container is answered as it
    /// is, and a block as a block, which a container answering for the
    /// overlay turns into nothing.
    pub fn resolve(answers: impl IntoIterator<Item = DataSource>) -> Option<DataSource> {
        let mut first: Option<ContainerHandle> = None;
        let mut more: Vec<ContainerHandle> = Vec::new();
        for child in answers {
            match child {
                DataSource::Container(child) if first.is_none() => first = Some(child),
                DataSource::Container(child) => more.push(child),
                // Weaker data never replaces the containers found before it.
                _ if first.is_some() => break,
                other => return Some(other),
            }
        }
        let first = first?;
        if more.is_empty() {
            return Some(DataSource::Container(first));
        }
        more.insert(0, first);
        Some(DataSource::Container(Rc::new(Overlay(more))))
    }
}

impl Container for Overlay {
    fn names(&self) -> Vec<tf::Token> {
        Overlay::union(self.0.iter().map(|c| c.names()))
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        Overlay::resolve(self.0.iter().filter_map(|c| c.get(name))).filter(|d| !matches!(d, DataSource::Block))
    }
}

/// The offsets among `samples`, in increasing order, to sample to cover
/// `[start, end]`: those inside it, with the nearest sample before `start`
/// and after `end` (`HdGetContributingSampleTimesForInterval`). `None` when
/// fewer than two samples contribute: the value is uniform over it.
pub fn contributing_sample_times(samples: &[f32], start: f32, end: f32) -> Option<Vec<f32>> {
    let mut times = Vec::new();
    for (i, &t) in samples.iter().enumerate() {
        if times.is_empty() {
            if t > start && i > 0 {
                times.push(samples[i - 1]);
            }
            if t >= start {
                times.push(t);
            }
        } else {
            times.push(t);
        }
        if t >= end {
            break;
        }
    }
    (times.len() > 1).then_some(times)
}

/// The offsets to sample to cover `[start, end]` for a value computed from
/// `sources`: the union of theirs, clamped to the interval as
/// [`contributing_sample_times`] clamps it
/// (`HdGetMergedContributingSampleTimesForInterval`). `None` when every
/// source is uniform over it.
pub fn merged_sample_times<'a>(
    sources: impl IntoIterator<Item = &'a SampledHandle>,
    start: f32,
    end: f32,
) -> Option<Vec<f32>> {
    let mut merged: Option<Vec<f32>> = None;
    for times in sources.into_iter().filter_map(|s| s.sample_times(start, end)) {
        merged.get_or_insert_with(Vec::new).extend(times);
    }
    let mut merged = merged?;
    merged.sort_by(f32::total_cmp);
    merged.dedup();
    contributing_sample_times(&merged, start, end)
}

/// In-memory data sources, for tests and for filters that compute data.
pub mod retained {
    use super::*;

    /// A container holding its children.
    #[derive(Clone, Default)]
    pub struct RetainedContainer(Vec<(tf::Token, DataSource)>);

    impl RetainedContainer {
        /// A container of `entries`, in order. A later entry replaces an
        /// earlier one of the same name.
        pub fn new(entries: impl IntoIterator<Item = (impl Into<tf::Token>, DataSource)>) -> Self {
            let mut container = Self(Vec::new());
            for (name, source) in entries {
                container.set(name, source);
            }
            container
        }

        /// Sets the child `name`.
        pub fn set(&mut self, name: impl Into<tf::Token>, source: DataSource) {
            let name = name.into();
            match self.0.iter_mut().find(|(n, _)| *n == name) {
                Some(entry) => entry.1 = source,
                None => self.0.push((name, source)),
            }
        }

        /// This container as a data source.
        pub fn into_data_source(self) -> DataSource {
            DataSource::Container(Rc::new(self))
        }

        /// This container as a handle.
        pub fn into_handle(self) -> ContainerHandle {
            Rc::new(self)
        }
    }

    impl Container for RetainedContainer {
        fn names(&self) -> Vec<tf::Token> {
            self.0.iter().map(|(n, _)| n.clone()).collect()
        }

        fn get(&self, name: &tf::Token) -> Option<DataSource> {
            self.0.iter().find(|(n, _)| n == name).map(|(_, s)| s.clone())
        }
    }

    /// A vector holding its elements.
    #[derive(Clone, Default)]
    pub struct RetainedVector(Vec<DataSource>);

    impl RetainedVector {
        /// A vector of `elements`.
        pub fn new(elements: impl IntoIterator<Item = DataSource>) -> Self {
            Self(elements.into_iter().collect())
        }

        /// This vector as a data source.
        pub fn into_data_source(self) -> DataSource {
            DataSource::Vector(Rc::new(self))
        }
    }

    impl Vector for RetainedVector {
        fn len(&self) -> usize {
            self.0.len()
        }

        fn get(&self, index: usize) -> Option<DataSource> {
            self.0.get(index).cloned()
        }
    }

    /// A value held at sample offsets (`HdRetainedTypedSampledDataSource`
    /// for one sample, `HdRetainedTypedMultisampledDataSource` for several).
    ///
    /// Read between samples, it answers the nearer one, the earlier on a
    /// tie; read outside them, the first or last. It reports every sample
    /// to cover any interval.
    #[derive(Clone)]
    pub struct RetainedSampled(Vec<(f32, vt::Value)>);

    impl RetainedSampled {
        /// How close a read must be to a sample to answer it exactly, as
        /// Hydra's multisampled data source rounds.
        const EPSILON: f32 = 0.0001;

        /// A uniform value.
        pub fn uniform(value: impl Into<vt::Value>) -> Self {
            Self(vec![(0.0, value.into())])
        }

        /// A value at each offset, sorted by offset.
        pub fn samples(samples: impl IntoIterator<Item = (f32, vt::Value)>) -> Self {
            let mut samples: Vec<_> = samples.into_iter().collect();
            samples.sort_by(|a, b| a.0.total_cmp(&b.0));
            Self(samples)
        }

        /// This value as a data source.
        pub fn into_data_source(self) -> DataSource {
            DataSource::Sampled(Rc::new(self))
        }
    }

    impl Sampled for RetainedSampled {
        fn value(&self, offset: f32) -> Option<vt::Value> {
            for (i, (t, v)) in self.0.iter().enumerate() {
                if *t > offset {
                    let delta = t - offset;
                    if i == 0 || delta < Self::EPSILON {
                        return Some(v.clone());
                    }
                    let (earlier, earlier_value) = &self.0[i - 1];
                    let picked = if offset - earlier <= delta { earlier_value } else { v };
                    return Some(picked.clone());
                }
                if (t - offset).abs() < Self::EPSILON {
                    return Some(v.clone());
                }
            }
            self.0.last().map(|(_, v)| v.clone())
        }

        fn sample_times(&self, _start: f32, _end: f32) -> Option<Vec<f32>> {
            (self.0.len() > 1).then(|| self.0.iter().map(|(t, _)| *t).collect())
        }
    }

    /// A uniform value as a data source.
    pub fn value(value: impl Into<vt::Value>) -> DataSource {
        RetainedSampled::uniform(value).into_data_source()
    }

    /// A container of `entries` as a data source.
    pub fn container(entries: impl IntoIterator<Item = (impl Into<tf::Token>, DataSource)>) -> DataSource {
        RetainedContainer::new(entries).into_data_source()
    }

    /// A block (`HdBlockDataSource`), to hide weaker data in an overlay.
    pub fn block() -> DataSource {
        DataSource::Block
    }
}

#[cfg(test)]
mod tests {
    use openusd::sdf;

    use super::retained::*;
    use super::*;

    #[test]
    fn hash_ignores_name_order() {
        let ab = container([("a", value(1)), ("b", value(2))]);
        let ba = container([("b", value(2)), ("a", value(1))]);
        assert_eq!(hash(&ab), hash(&ba));
        assert_ne!(hash(&ab), hash(&container([("a", value(1)), ("b", value(3))])));
    }

    #[test]
    fn hash_brackets_vectors() {
        let vector = |items: Vec<DataSource>| RetainedVector::new(items).into_data_source();
        let split = vector(vec![vector(vec![value(1)]), value(2)]);
        let joined = vector(vec![vector(vec![value(1), value(2)])]);
        assert_ne!(hash(&split), hash(&joined));
    }

    #[test]
    fn hash_dictionary_order() {
        let dict = |keys: &[&str]| {
            let d: vt::Dictionary = keys
                .iter()
                .map(|k| (k.to_string(), vt::Value::Int(k.len() as i32)))
                .collect();
            value(vt::Value::Dictionary(d))
        };
        let keys: Vec<String> = (0..32).map(|i| "k".repeat(i + 1)).collect();
        let keys: Vec<&str> = keys.iter().map(String::as_str).collect();
        let reversed: Vec<&str> = keys.iter().rev().copied().collect();
        assert_eq!(hash(&dict(&keys)), hash(&dict(&reversed)));
    }

    #[test]
    fn container_names_only() {
        let c = RetainedContainer::new([("radius", value(1.0f64)), ("axis", value(tf::Token::from("Y")))]);
        assert_eq!(c.names(), [tf::Token::from("radius"), tf::Token::from("axis")]);
        for name in c.names() {
            assert!(c.get(&name).is_some());
        }
        assert!(c.get(&tf::Token::from("height")).is_none());
    }

    #[test]
    fn locate_walks_containers() {
        let mesh = container([("topology", container([("faceVertexCounts", value(vec![4i32]))]))]);
        let prim = RetainedContainer::new([("mesh", mesh)]).into_handle();
        let counts = locate(&prim, &Locator::parse("mesh/topology/faceVertexCounts")).and_then(|d| d.value());
        assert_eq!(counts, Some(vt::Value::IntVec(vec![4].into())));
        assert!(locate(&prim, &Locator::parse("mesh/missing")).is_none());
        assert!(
            locate(&prim, &Locator::default())
                .and_then(|d| d.as_container().cloned())
                .is_some()
        );
    }

    #[test]
    fn uniform_no_sample_times() {
        let v = RetainedSampled::uniform(2.0f32);
        assert_eq!(v.sample_times(-0.25, 0.25), None);
        assert_eq!(v.value(0.0), Some(vt::Value::Float(2.0)));
    }

    #[test]
    fn multisampled_reads_nearest() {
        let v = RetainedSampled::samples([(0.0, vt::Value::Float(1.0)), (1.0, vt::Value::Float(2.0))]);
        assert_eq!(v.value(0.25), Some(vt::Value::Float(1.0)));
        assert_eq!(v.value(0.75), Some(vt::Value::Float(2.0)));
        assert_eq!(v.value(0.5), Some(vt::Value::Float(1.0)), "a tie reads the earlier");
        assert_eq!(v.value(-1.0), Some(vt::Value::Float(1.0)));
        assert_eq!(v.value(2.0), Some(vt::Value::Float(2.0)));
        assert_eq!(v.value(0.99995), Some(vt::Value::Float(2.0)));
    }

    #[test]
    fn multisampled_all_times() {
        let v = RetainedSampled::samples([
            (-1.0, vt::Value::Float(1.0)),
            (0.0, vt::Value::Float(2.0)),
            (1.0, vt::Value::Float(3.0)),
        ]);
        assert_eq!(v.sample_times(0.25, 0.5), Some(vec![-1.0, 0.0, 1.0]));
    }

    #[test]
    fn contributing_clamps() {
        let samples = [-1.0, 0.0, 1.0, 2.0];
        assert_eq!(
            contributing_sample_times(&samples, -0.5, 0.5),
            Some(vec![-1.0, 0.0, 1.0])
        );
        assert_eq!(contributing_sample_times(&samples, 0.0, 1.0), Some(vec![0.0, 1.0]));
        assert_eq!(contributing_sample_times(&samples, 3.0, 4.0), None);
        assert_eq!(contributing_sample_times(&samples, -3.0, -2.0), None);
        assert_eq!(contributing_sample_times(&[0.0], -1.0, 1.0), None);
    }

    #[test]
    fn merged_unions_sources() {
        let a: SampledHandle = Rc::new(RetainedSampled::samples([
            (-1.0, vt::Value::Float(0.0)),
            (1.0, vt::Value::Float(0.0)),
        ]));
        let b: SampledHandle = Rc::new(RetainedSampled::samples([
            (0.0, vt::Value::Float(0.0)),
            (2.0, vt::Value::Float(0.0)),
        ]));
        let uniform: SampledHandle = Rc::new(RetainedSampled::uniform(0.0f32));
        assert_eq!(
            merged_sample_times([&a, &b, &uniform], -0.5, 0.5),
            Some(vec![-1.0, 0.0, 1.0])
        );
        assert_eq!(merged_sample_times([&uniform], -0.5, 0.5), None);
    }

    #[test]
    fn block_hides_weaker() {
        let stronger =
            RetainedContainer::new([("__usdPrimInfo", container([("niPrototypePath", block())]))]).into_handle();
        let weaker = RetainedContainer::new([(
            "__usdPrimInfo",
            container([
                ("niPrototypePath", value(vt::Value::Path(sdf::Path::abs_root()))),
                ("kind", value(tf::Token::from("component"))),
            ]),
        )])
        .into_handle();
        let overlay = Overlay::handle([stronger, weaker]);
        assert!(locate(&overlay, &Locator::parse("__usdPrimInfo/niPrototypePath")).is_none());
        assert_eq!(
            locate(&overlay, &Locator::parse("__usdPrimInfo/kind")).and_then(|d| d.value()),
            Some(vt::Value::Token(tf::Token::from("component"))),
            "a sibling of the block still reads through"
        );
    }

    /// A nested overlay's block still hides what an outer overlay's weaker
    /// containers give.
    #[test]
    fn resolve_keeps_block() {
        assert!(matches!(
            Overlay::resolve([block(), value(1i32)]),
            Some(DataSource::Block)
        ));
        let inner = Overlay::resolve([block()]);
        let outer = Overlay::resolve(inner.into_iter().chain([value(2i32)]));
        assert!(matches!(outer, Some(DataSource::Block)));
    }

    #[test]
    fn overlay_strongest_wins() {
        let stronger =
            RetainedContainer::new([("a", value(1i32)), ("c", container([("x", value(1i32))]))]).into_handle();
        let weaker = RetainedContainer::new([
            ("a", value(2i32)),
            ("b", value(3i32)),
            ("c", container([("y", value(2i32))])),
        ])
        .into_handle();
        let overlay = Overlay::handle([stronger, weaker]);
        assert_eq!(
            overlay.names(),
            [tf::Token::from("a"), tf::Token::from("c"), tf::Token::from("b")]
        );
        assert_eq!(
            overlay.get(&tf::Token::from("a")).and_then(|d| d.value()),
            Some(vt::Value::Int(1))
        );
        assert_eq!(
            overlay.get(&tf::Token::from("b")).and_then(|d| d.value()),
            Some(vt::Value::Int(3))
        );
        assert!(locate(&overlay, &Locator::parse("c/x")).is_some());
        assert!(locate(&overlay, &Locator::parse("c/y")).is_some());
    }

    #[test]
    fn located_block_answered() {
        let prim = RetainedContainer::new([("visibility", block())]).into_handle();
        let located = locate(&prim, &Locator::parse("visibility"));
        assert!(located.as_ref().is_some_and(DataSource::is_block));
        assert_eq!(located.and_then(|d| d.value()), None, "a block holds no value");
    }

    #[test]
    fn vector_elements() {
        let v = RetainedVector::new([value(1i32), value(2i32)]);
        assert_eq!(v.len(), 2);
        assert_eq!(v.get(1).and_then(|d| d.value()), Some(vt::Value::Int(2)));
        assert!(v.get(2).is_none());
    }
}
