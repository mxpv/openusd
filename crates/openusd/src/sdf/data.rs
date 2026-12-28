//! Mutable scene description container.
//!
//! Parallels C++ `SdfData`. A flat map from [`Path`] to [`SpecData`] that can
//! be populated programmatically and then handed to a writer.

use std::{
    borrow::Cow,
    collections::{HashSet, hash_map},
    mem,
    sync::Arc,
};

use crate::sdf::{self, FieldKey, Path, PathMap, PathSet, SpecData, SpecType, TimeSampleMap};
use crate::tf;
use crate::vt::{self, Value};

/// The scene-description storage interface, mirroring C++ `SdfAbstractData`.
///
/// An `AbstractData` is an anonymous container of specs (keyed by [`Path`]) and
/// their fields. Like `SdfAbstractData`, the interface is *field-level* and
/// read+write: readers, writers, composition, and authoring all operate through
/// the same set of `has_*` / `try_field` / `create_spec` / `set_field` methods,
/// regardless of whether the backing store decodes eagerly (text, [`Data`]) or
/// lazily (the binary crate reader). The typed spec views
/// ([`PrimSpec`](crate::sdf::PrimSpec) and friends) are a higher-tier
/// convenience layered on top of this interface, paralleling how `SdfPrimSpec`
/// sits above `SdfAbstractData`.
pub trait AbstractData: Send + Sync {
    /// Returns `true` if this data has a spec for the given path.
    fn has_spec(&self, path: &Path) -> bool;

    /// Returns `true` if this data has a field for the given path.
    fn has_field(&self, path: &Path, field: &str) -> bool;

    /// Returns the type of the spec at the given path.
    fn spec_type(&self, path: &Path) -> Option<SpecType>;

    /// Returns the value for a field, or `None` if not authored.
    ///
    /// The value can be either owned or borrowed depending on internals.
    /// In the binary format, the data is typically compressed and/or encoded,
    /// so memory allocation is required to store unpacked result, so owned
    /// values are typically expected. With text parsers, there is a data copy
    /// already stored, so a borrowed value is returned to avoid unnecessary copies.
    ///
    /// Errors propagate I/O or decoding failures; a missing spec or field is
    /// signalled by `Ok(None)`.
    fn try_field(&self, path: &Path, field: &str) -> Result<Option<Cow<'_, Value>>, DataError>;

    /// Returns the times of the samples in the `timeSamples` field at `path`,
    /// ordered, or none if the field holds no samples.
    ///
    /// The default reads the whole field; a format that decodes the sample
    /// times on their own overrides it. C++
    /// `SdfAbstractData::ListTimeSamplesForPath`.
    fn sample_times(&self, path: &Path) -> Result<Vec<f64>, DataError> {
        field_times(self, path)
    }

    /// Returns the times of the two samples in the `timeSamples` field at
    /// `path` that bracket `time`, or `None` if the field holds no samples.
    ///
    /// The pair is the one [`sdf::bracketing_time_samples`] finds among
    /// [`sample_times`](Self::sample_times). C++
    /// `SdfAbstractData::GetBracketingTimeSamplesForPath`.
    fn bracketing_time_samples(&self, path: &Path, time: f64) -> Result<Option<(f64, f64)>, DataError> {
        Ok(sdf::bracketing_time_samples(&self.sample_times(path)?, time))
    }

    /// Returns the sample authored at exactly `time` in the `timeSamples`
    /// field at `path`, or `None` if there is none.
    ///
    /// The default reads the whole field; a format that decodes samples one
    /// by one overrides it. C++ `SdfAbstractData::QueryTimeSample`.
    fn query_time_sample(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        field_sample(self, path, time)
    }

    /// Returns the kind of the sample authored at exactly `time` in the
    /// `timeSamples` field at `path`, or `None` if there is none.
    ///
    /// The default decodes the sample. A format that stores each sample's
    /// type answers from it. C++ `SdfAbstractData::QueryTimeSampleTypeid`.
    fn time_sample_kind(&self, path: &Path, time: f64) -> Result<Option<vt::ValueKind>, DataError> {
        Ok(self
            .query_time_sample(path, time)?
            .map(|value| vt::ValueKind::from(value.as_ref())))
    }

    /// Returns the kind of each sample in the `timeSamples` field at `path`,
    /// in the order of [`sample_times`](Self::sample_times), or none if the
    /// field holds no samples: one read of the field however many samples it
    /// holds.
    ///
    /// The default reads the whole field once. A format that stores each
    /// sample's type answers from those, decoding no value. C++ has no query
    /// for every kind at once; it asks `QueryTimeSampleTypeid` of one sample.
    fn sample_kinds(&self, path: &Path) -> Result<Vec<vt::ValueKind>, DataError> {
        field_kinds(self, path)
    }

    /// Returns the number of samples in the `timeSamples` field at `path`,
    /// zero if the field holds no samples.
    ///
    /// Counts [`sample_times`](Self::sample_times). C++
    /// `SdfAbstractData::GetNumTimeSamplesForPath`.
    fn num_time_samples(&self, path: &Path) -> Result<usize, DataError> {
        Ok(self.sample_times(path)?.len())
    }

    /// Returns the `timeSamples` field at `path` as a read at `time` needs
    /// it: a map holding at least the samples that bracket `time`, or
    /// whatever else the field holds. `None` if the field is not authored.
    ///
    /// Interpolating the result at `time` gives what interpolating the whole
    /// field does. The default returns the whole field, which costs nothing
    /// where the data lends it; a format that decodes samples one by one
    /// overrides it to decode only the bracketing pair.
    fn bracketing_samples(&self, path: &Path, _time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        self.try_field(path, FieldKey::TimeSamples.as_str())
    }

    /// Returns the value for a field, erroring if not authored.
    ///
    /// Use [`AbstractData::try_field`] when absence is an expected condition.
    fn field(&self, path: &Path, field: &str) -> Result<Cow<'_, Value>, DataError> {
        self.try_field(path, field)?.ok_or_else(|| DataError::Missing {
            path: path.clone(),
            field: field.to_owned(),
        })
    }

    /// The kind of the value of `field` at `path`, or `None` if not authored.
    /// Mirrors C++ `SdfAbstractData::GetTypeid`.
    ///
    /// The default decodes the value. A backend that stores each value's type
    /// may answer from it without decoding, and then names a kind even for a
    /// value that fails to decode.
    fn field_kind(&self, path: &Path, field: &str) -> Result<Option<vt::ValueKind>, DataError> {
        Ok(self.try_field(path, field)?.map(|value| vt::ValueKind::from(&*value)))
    }

    /// Returns the field names for a given path in authored order.
    fn list_fields(&self, path: &Path) -> Option<Vec<String>>;

    /// Which of `fields` the spec at `path` authors: bit `i` is set when
    /// `fields[i]` is, for up to 32 names. Zero when there is no spec. One
    /// query asks about several fields of a spec at once, as composition does
    /// to learn which arcs a site authors.
    fn field_mask(&self, path: &Path, fields: &[&str]) -> u32 {
        mask_of(fields, |field| self.has_field(path, field))
    }

    /// Whether the spec at `path` holds no field but those among `fields`,
    /// as [`list_fields`](Self::list_fields) lists them: true where it holds
    /// none, or no spec is there. A backend answers without listing the
    /// fields where it can.
    fn holds_only(&self, path: &Path, fields: &[&str]) -> bool {
        self.list_fields(path)
            .is_none_or(|held| held.iter().all(|field| fields.contains(&field.as_str())))
    }

    /// Returns every authored path, sorted lexicographically.
    ///
    /// The order is deterministic and stable across repeated calls. Emitters
    /// rely on this for reproducible output.
    fn spec_paths(&self) -> Vec<Path>;

    /// Creates an empty spec of type `ty` at `path`, replacing any existing
    /// spec there. Mirrors C++ `SdfAbstractData::CreateSpec`. Fields are
    /// authored separately via [`set_field`](Self::set_field).
    ///
    /// Only the spec record is written. The caller also lists the new spec in
    /// its parent's children field (`primChildren`, `propertyChildren` and
    /// the like), which is how name enumeration, the text writer and
    /// composition find it. The typed spec constructors
    /// ([`PrimSpec::new`](crate::sdf::PrimSpec::new) and friends) do both.
    fn create_spec(&mut self, path: Path, ty: SpecType);

    /// Removes the spec at `path` along with all its fields. Mirrors C++
    /// `SdfAbstractData::EraseSpec`. No-op if no spec exists there. The
    /// change list weighs the removal from the spec alone
    /// ([`Removal::Alone`](sdf::Removal::Alone)).
    fn erase_spec(&mut self, path: &Path) {
        self.erase_spec_as(path, sdf::Removal::Alone);
    }

    /// Removes the spec at `path` along with all its fields, as
    /// [`erase_spec`](Self::erase_spec) does, with the weight `removal` the
    /// change list gives it (C++ `SdfLayerStateDelegateBase::DeleteSpec`'s
    /// `inert`). Backends that track no changes ignore `removal`.
    fn erase_spec_as(&mut self, path: &Path, removal: sdf::Removal);

    /// Sets (or replaces) `field` on the spec at `path`, preserving authored
    /// field order. Mirrors C++ `SdfAbstractData::Set`. The spec must already
    /// exist (create it with [`create_spec`](Self::create_spec) first); setting
    /// a field on an absent spec drops the write (debug builds assert).
    ///
    /// This *replaces* the field value; it does not merge list ops. List-op
    /// accumulation across multiple operator statements is the reader's job
    /// (see `SpecData::add_list_op`), so authoring a list op through this trait
    /// overwrites rather than folds.
    //
    // TODO: lift list-op merge onto this trait so the in-memory and crate
    // backends agree and the typed-view mutators stop re-implementing the fold.
    fn set_field(&mut self, path: &Path, field: &str, value: Value);

    /// Appends `entry`, a name or a target path, to the token or path list
    /// `field` on the spec at `path`, leaving the list a
    /// [`set_field`](Self::set_field) of the longer list would (C++
    /// `SdfLayer::_PrimPushChild`). A field that is absent, or holds anything
    /// but a list of `entry`'s kind, becomes the list of `entry` alone. The
    /// spec must already exist.
    ///
    /// The default reads the list, appends and writes it back. A backend that
    /// holds the list appends to it in place, and one that records changes
    /// may report the append apart from a rewrite of the list.
    fn push_child(&mut self, path: &Path, field: &str, entry: sdf::ChildEntry) -> Result<(), DataError> {
        let list = pushed(self.try_field(path, field)?.map(Cow::into_owned), entry);
        self.set_field(path, field, list);
        Ok(())
    }

    /// Removes the entry at index `at` of the token or path list `field` on
    /// the spec at `path`, as a [`set_field`](Self::set_field) of the shorter
    /// list would (C++ `Sdf_ChildrenUtils::RemoveChild`), and erases the field
    /// once it holds none. No-op when the field holds no list that long.
    ///
    /// The default reads the list, removes the entry and writes it back. A
    /// backend that holds the list removes it in place.
    fn remove_child(&mut self, path: &Path, field: &str, at: usize) -> Result<(), DataError> {
        let Some(mut list) = self.try_field(path, field)?.map(Cow::into_owned) else {
            return Ok(());
        };
        match remove_entry(&mut list, at) {
            Some(0) => self.erase_field(path, field),
            Some(_) => self.set_field(path, field, list),
            None => {}
        }
        Ok(())
    }

    /// Replaces the entry at index `at` of the token or path list `field` on
    /// the spec at `path` with `entry`, as a [`set_field`](Self::set_field)
    /// of the list with that entry changed would (C++
    /// `Sdf_ChildrenUtils::MoveChildForBatchNamespaceEdit` renames a child in
    /// its place). No-op when the field holds no list of `entry`'s kind that
    /// long, or the entry there already is `entry`.
    ///
    /// The default reads the list, replaces the entry and writes it back. A
    /// backend that holds the list replaces it in place.
    fn replace_child(&mut self, path: &Path, field: &str, at: usize, entry: sdf::ChildEntry) -> Result<(), DataError> {
        let Some(mut list) = self.try_field(path, field)?.map(Cow::into_owned) else {
            return Ok(());
        };
        if replace_entry(&mut list, at, entry) {
            self.set_field(path, field, list);
        }
        Ok(())
    }

    /// Removes `field` from the spec at `path`. Mirrors C++
    /// `SdfAbstractData::EraseField`. No-op if the spec or field is absent.
    fn erase_field(&mut self, path: &Path, field: &str);

    /// Records that a write changed `field` of the spec at `path` and the
    /// edit put it back, leaving what the spec holds as it is: C++
    /// `SdfChangeList` keeps such a field among an entry's changed info, its
    /// old and new values equal. A `primChildren` or `propertyChildren` list
    /// records the reorder of a write that permuted it, and a
    /// `variantSetChildren` list the variant-set change of one that changed
    /// it. The default, for a backend that records no changes, ignores it.
    fn restore_field(&mut self, path: &Path, field: &str) {
        let _ = (path, field);
    }

    /// Marks each spec created at or beneath `root` as installed by a
    /// namespace move, until a call with `None`: the fields it is created
    /// with, and the writes made to it meanwhile, came with the spec moved
    /// there, so none reports as changed, and a write of `root`'s place in
    /// its owner's children list reorders nothing. A write after the call
    /// reports as any write does. The default ignores it.
    fn install(&mut self, root: Option<&Path>) {
        let _ = root;
    }

    /// Marks each spec erased at or beneath `root` as taken by a namespace
    /// move, until a call with `None`: the move carried it to its new path,
    /// and C++ records the move as the moved spec's entry alone. An erase
    /// after the call is a removal of its own. The default ignores it.
    fn uproot(&mut self, root: Option<&Path>) {
        let _ = root;
    }

    /// Records that the spec at `from`, which the edit just erased with its
    /// subtree, was moved to `to` (C++ `Sdf_ChangeManager::DidMoveSpec`). A
    /// backend that records changes keeps its moves in order, and a rename
    /// carries the latest change entry at `from` to `to`, as C++
    /// `SdfChangeList::_MoveEntry` does. The default ignores it.
    fn note_moved(&mut self, from: &Path, to: &Path) {
        let _ = (from, to);
    }

    /// Whether the backend records change entries of its own, which a
    /// [`CowData`] staged over it hands its own to as it commits
    /// ([`absorb`](Self::absorb)). The default records none.
    fn keeps_history(&self) -> bool {
        false
    }

    /// Takes `log`, what a [`CowData`] staged over this backend did to the
    /// change entries, in order, and treats the writes its commit makes until
    /// a call with `None` as that log's, recording no change of their own.
    /// The default ignores it.
    fn absorb(&mut self, log: Option<EditLog>) {
        let _ = log;
    }

    /// Takes the specs of data about to be dropped, leaving it empty, so
    /// that whoever drops many can free their specs together. `None`, the
    /// default, leaves the data to free what it holds as it drops.
    fn take_specs(&mut self) -> Option<PathMap<SpecData>> {
        None
    }
}

/// A failure reading a field value through [`AbstractData::try_field`] /
/// [`AbstractData::field`].
///
/// Eager backends ([`Data`], the text reader) never fail a field read; only a
/// lazy backend that decodes on demand — the `.usdc` crate reader — can error,
/// when an authored value fails to decode or decompress.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum DataError {
    /// A backend failed to decode or decompress an authored field value.
    #[error("failed to decode field {field:?} at {path}")]
    Decode {
        /// The spec path whose field failed to decode.
        path: Path,
        /// The name of the field that failed to decode.
        field: String,
        /// The backend-specific decode failure.
        #[source]
        source: Box<dyn std::error::Error + Send + Sync + 'static>,
    },

    /// [`field`](AbstractData::field) was asked for a field that is not
    /// authored on the spec.
    #[error("no field {field:?} at {path}")]
    Missing {
        /// The spec path that was queried.
        path: Path,
        /// The name of the absent field.
        field: String,
    },

    /// A backend listed a path in [`spec_paths`](AbstractData::spec_paths)
    /// but reports no spec there — an [`AbstractData`] contract violation.
    #[error("path {path} reported by spec_paths() has no spec")]
    MissingSpec {
        /// The path with no spec behind it.
        path: Path,
    },
}

/// In-memory mutable layer data.
#[derive(Default, Debug, Clone)]
pub struct Data {
    specs: PathMap<SpecData>,
}

impl Data {
    /// Create an empty container.
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a container holding the pseudo-root alone, the content of a
    /// layer with nothing authored.
    pub fn rooted() -> Self {
        let mut data = Self::new();
        data.create_spec(Path::abs_root(), SpecType::PseudoRoot);
        data
    }

    /// Build a container from a map of pre-parsed spec records, the form a
    /// reader (e.g. the usda parser) produces.
    pub fn from_specs(specs: PathMap<SpecData>) -> Self {
        Self { specs }
    }

    /// Copy every spec and field from `src` into a new `Data`.
    ///
    /// A backend whose `spec_paths` reports a path it then holds no spec for
    /// violates the [`AbstractData`] contract; the copy surfaces that as
    /// [`DataError::MissingSpec`] rather than panicking.
    pub fn from_abstract(src: &dyn AbstractData) -> Result<Self, DataError> {
        let mut out = Self::new();
        for path in src.spec_paths() {
            let ty = src
                .spec_type(&path)
                .ok_or_else(|| DataError::MissingSpec { path: path.clone() })?;
            let spec = out.create_spec(path.clone(), ty);
            if let Some(fields) = src.list_fields(&path) {
                for name in fields {
                    spec.add(&name, src.field(&path, &name)?.into_owned());
                }
            }
        }
        Ok(out)
    }

    /// Insert an empty spec record at `path`, returning it for field authoring.
    /// Replaces any existing spec. The convenience counterpart to the
    /// field-level [`AbstractData::create_spec`], which returns nothing because
    /// the trait can't name `SpecData`. Takes an owned, already-validated
    /// [`Path`], like the trait method; parse text with [`Path::new`] at the
    /// boundary.
    pub fn create_spec(&mut self, path: Path, ty: SpecType) -> &mut SpecData {
        self.specs.insert(path.clone(), SpecData::new(ty));
        self.specs.get_mut(&path).expect("just inserted")
    }

    /// Remove the spec record at `path` and return it, if any.
    pub fn erase_spec(&mut self, path: &Path) -> Option<SpecData> {
        self.specs.remove(path)
    }

    /// Borrow the spec record at `path`.
    pub fn spec(&self, path: &Path) -> Option<&SpecData> {
        self.specs.get(path)
    }

    /// Mutably borrow the spec record at `path`. The way to reach a
    /// `&mut SpecData` for in-place field edits, since the [`AbstractData`]
    /// interface is field-level.
    pub fn spec_mut(&mut self, path: &Path) -> Option<&mut SpecData> {
        self.specs.get_mut(path)
    }

    /// Iterate `(path, spec)` pairs in unspecified order.
    pub fn iter(&self) -> impl Iterator<Item = (&Path, &SpecData)> {
        self.specs.iter()
    }

    /// Number of specs in the container.
    pub fn len(&self) -> usize {
        self.specs.len()
    }

    /// Returns `true` if the container holds no specs.
    pub fn is_empty(&self) -> bool {
        self.specs.is_empty()
    }
}

/// Data holding more specs than this is freed off the thread that drops it.
/// Below it, the transactions' copies and the small layers authoring makes
/// free faster in place than handed to another thread.
const ASYNC_DROP_SPECS: usize = 1024;

/// Many specs are freed off the thread that drops the data (C++
/// `SdfData::~SdfData`), past a thousand or so.
impl Drop for Data {
    fn drop(&mut self) {
        if self.specs.len() > ASYNC_DROP_SPECS {
            tf::drop_async(&mut self.specs);
        }
    }
}

/// Frees the maps [`AbstractData::take_specs`] took from data dropped
/// together: in one piece off this thread where they hold enough specs to be
/// worth it, else here.
pub(super) fn drop_batch(mut maps: Vec<PathMap<SpecData>>) {
    let specs: usize = maps.iter().map(|specs| specs.len()).sum();
    if specs > ASYNC_DROP_SPECS {
        tf::drop_async(&mut maps);
    }
}

impl AbstractData for Data {
    fn has_spec(&self, path: &Path) -> bool {
        self.specs.contains_key(path)
    }

    fn has_field(&self, path: &Path, field: &str) -> bool {
        self.specs.get(path).is_some_and(|spec| spec.contains(field))
    }

    fn spec_type(&self, path: &Path) -> Option<SpecType> {
        self.specs.get(path).map(|spec| spec.ty)
    }

    fn try_field(&self, path: &Path, field: &str) -> Result<Option<Cow<'_, Value>>, DataError> {
        Ok(self.specs.get(path).and_then(|spec| spec.get(field)).map(Cow::Borrowed))
    }

    fn list_fields(&self, path: &Path) -> Option<Vec<String>> {
        self.specs
            .get(path)
            .map(|spec| spec.fields.iter().map(|(k, _)| k.clone()).collect())
    }

    fn field_mask(&self, path: &Path, fields: &[&str]) -> u32 {
        self.specs
            .get(path)
            .map_or(0, |spec| mask_of(fields, |field| spec.contains(field)))
    }

    fn holds_only(&self, path: &Path, fields: &[&str]) -> bool {
        self.specs
            .get(path)
            .is_none_or(|spec| spec.fields.iter().all(|(field, _)| fields.contains(&field.as_str())))
    }

    fn spec_paths(&self) -> Vec<Path> {
        let mut paths: Vec<Path> = self.specs.keys().cloned().collect();
        paths.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        paths
    }

    fn create_spec(&mut self, path: Path, ty: SpecType) {
        self.specs.insert(path, SpecData::new(ty));
    }

    fn erase_spec_as(&mut self, path: &Path, _removal: sdf::Removal) {
        self.specs.remove(path);
    }

    fn set_field(&mut self, path: &Path, field: &str, value: Value) {
        match self.specs.get_mut(path) {
            Some(spec) => spec.add(field, value),
            None => debug_assert!(false, "set_field on absent spec at {path}"),
        }
    }

    fn push_child(&mut self, path: &Path, field: &str, entry: sdf::ChildEntry) -> Result<(), DataError> {
        match self.specs.get_mut(path) {
            Some(spec) => push_entry(spec, field, entry),
            None => debug_assert!(false, "push_child on absent spec at {path}"),
        }
        Ok(())
    }

    fn remove_child(&mut self, path: &Path, field: &str, at: usize) -> Result<(), DataError> {
        if let Some(spec) = self.specs.get_mut(path)
            && spec.get_mut(field).and_then(|list| remove_entry(list, at)) == Some(0)
        {
            spec.remove(field);
        }
        Ok(())
    }

    fn replace_child(&mut self, path: &Path, field: &str, at: usize, entry: sdf::ChildEntry) -> Result<(), DataError> {
        if let Some(list) = self.specs.get_mut(path).and_then(|spec| spec.get_mut(field)) {
            replace_entry(list, at, entry);
        }
        Ok(())
    }

    fn erase_field(&mut self, path: &Path, field: &str) {
        if let Some(spec) = self.specs.get_mut(path) {
            spec.remove(field);
        }
    }

    /// `None` for specs enough to be freed off the thread by themselves.
    fn take_specs(&mut self) -> Option<PathMap<SpecData>> {
        (self.specs.len() <= ASYNC_DROP_SPECS).then(|| mem::take(&mut self.specs))
    }
}

impl<T: AbstractData + ?Sized> AbstractData for Box<T> {
    fn has_spec(&self, path: &Path) -> bool {
        (**self).has_spec(path)
    }

    fn has_field(&self, path: &Path, field: &str) -> bool {
        (**self).has_field(path, field)
    }

    fn spec_type(&self, path: &Path) -> Option<SpecType> {
        (**self).spec_type(path)
    }

    fn try_field(&self, path: &Path, field: &str) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).try_field(path, field)
    }

    fn sample_times(&self, path: &Path) -> Result<Vec<f64>, DataError> {
        (**self).sample_times(path)
    }

    fn bracketing_time_samples(&self, path: &Path, time: f64) -> Result<Option<(f64, f64)>, DataError> {
        (**self).bracketing_time_samples(path, time)
    }

    fn query_time_sample(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).query_time_sample(path, time)
    }

    fn time_sample_kind(&self, path: &Path, time: f64) -> Result<Option<vt::ValueKind>, DataError> {
        (**self).time_sample_kind(path, time)
    }

    fn sample_kinds(&self, path: &Path) -> Result<Vec<vt::ValueKind>, DataError> {
        (**self).sample_kinds(path)
    }

    fn bracketing_samples(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).bracketing_samples(path, time)
    }

    fn field_kind(&self, path: &Path, field: &str) -> Result<Option<vt::ValueKind>, DataError> {
        (**self).field_kind(path, field)
    }

    fn list_fields(&self, path: &Path) -> Option<Vec<String>> {
        (**self).list_fields(path)
    }

    fn field_mask(&self, path: &Path, fields: &[&str]) -> u32 {
        (**self).field_mask(path, fields)
    }

    fn holds_only(&self, path: &Path, fields: &[&str]) -> bool {
        (**self).holds_only(path, fields)
    }

    fn spec_paths(&self) -> Vec<Path> {
        (**self).spec_paths()
    }

    fn create_spec(&mut self, path: Path, ty: SpecType) {
        (**self).create_spec(path, ty);
    }

    fn erase_spec_as(&mut self, path: &Path, removal: sdf::Removal) {
        (**self).erase_spec_as(path, removal);
    }

    fn set_field(&mut self, path: &Path, field: &str, value: Value) {
        (**self).set_field(path, field, value);
    }

    fn push_child(&mut self, path: &Path, field: &str, entry: sdf::ChildEntry) -> Result<(), DataError> {
        (**self).push_child(path, field, entry)
    }

    fn remove_child(&mut self, path: &Path, field: &str, at: usize) -> Result<(), DataError> {
        (**self).remove_child(path, field, at)
    }

    fn replace_child(&mut self, path: &Path, field: &str, at: usize, entry: sdf::ChildEntry) -> Result<(), DataError> {
        (**self).replace_child(path, field, at, entry)
    }

    fn erase_field(&mut self, path: &Path, field: &str) {
        (**self).erase_field(path, field);
    }

    fn restore_field(&mut self, path: &Path, field: &str) {
        (**self).restore_field(path, field);
    }

    fn install(&mut self, root: Option<&Path>) {
        (**self).install(root);
    }

    fn uproot(&mut self, root: Option<&Path>) {
        (**self).uproot(root);
    }

    fn note_moved(&mut self, from: &Path, to: &Path) {
        (**self).note_moved(from, to);
    }

    fn keeps_history(&self) -> bool {
        (**self).keeps_history()
    }

    fn absorb(&mut self, log: Option<EditLog>) {
        (**self).absorb(log);
    }

    fn take_specs(&mut self) -> Option<PathMap<SpecData>> {
        (**self).take_specs()
    }
}

/// A backend borrowed for writing, which a [`CowData`] stages its writes
/// over until it commits them.
impl<T: AbstractData + ?Sized> AbstractData for &mut T {
    fn has_spec(&self, path: &Path) -> bool {
        (**self).has_spec(path)
    }

    fn has_field(&self, path: &Path, field: &str) -> bool {
        (**self).has_field(path, field)
    }

    fn spec_type(&self, path: &Path) -> Option<SpecType> {
        (**self).spec_type(path)
    }

    fn try_field(&self, path: &Path, field: &str) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).try_field(path, field)
    }

    fn sample_times(&self, path: &Path) -> Result<Vec<f64>, DataError> {
        (**self).sample_times(path)
    }

    fn bracketing_time_samples(&self, path: &Path, time: f64) -> Result<Option<(f64, f64)>, DataError> {
        (**self).bracketing_time_samples(path, time)
    }

    fn query_time_sample(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).query_time_sample(path, time)
    }

    fn time_sample_kind(&self, path: &Path, time: f64) -> Result<Option<vt::ValueKind>, DataError> {
        (**self).time_sample_kind(path, time)
    }

    fn sample_kinds(&self, path: &Path) -> Result<Vec<vt::ValueKind>, DataError> {
        (**self).sample_kinds(path)
    }

    fn bracketing_samples(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).bracketing_samples(path, time)
    }

    fn field_kind(&self, path: &Path, field: &str) -> Result<Option<vt::ValueKind>, DataError> {
        (**self).field_kind(path, field)
    }

    fn list_fields(&self, path: &Path) -> Option<Vec<String>> {
        (**self).list_fields(path)
    }

    fn field_mask(&self, path: &Path, fields: &[&str]) -> u32 {
        (**self).field_mask(path, fields)
    }

    fn holds_only(&self, path: &Path, fields: &[&str]) -> bool {
        (**self).holds_only(path, fields)
    }

    fn spec_paths(&self) -> Vec<Path> {
        (**self).spec_paths()
    }

    fn create_spec(&mut self, path: Path, ty: SpecType) {
        (**self).create_spec(path, ty);
    }

    fn erase_spec_as(&mut self, path: &Path, removal: sdf::Removal) {
        (**self).erase_spec_as(path, removal);
    }

    fn set_field(&mut self, path: &Path, field: &str, value: Value) {
        (**self).set_field(path, field, value);
    }

    fn push_child(&mut self, path: &Path, field: &str, entry: sdf::ChildEntry) -> Result<(), DataError> {
        (**self).push_child(path, field, entry)
    }

    fn remove_child(&mut self, path: &Path, field: &str, at: usize) -> Result<(), DataError> {
        (**self).remove_child(path, field, at)
    }

    fn replace_child(&mut self, path: &Path, field: &str, at: usize, entry: sdf::ChildEntry) -> Result<(), DataError> {
        (**self).replace_child(path, field, at, entry)
    }

    fn erase_field(&mut self, path: &Path, field: &str) {
        (**self).erase_field(path, field);
    }

    fn restore_field(&mut self, path: &Path, field: &str) {
        (**self).restore_field(path, field);
    }

    fn install(&mut self, root: Option<&Path>) {
        (**self).install(root);
    }

    fn uproot(&mut self, root: Option<&Path>) {
        (**self).uproot(root);
    }

    fn note_moved(&mut self, from: &Path, to: &Path) {
        (**self).note_moved(from, to);
    }

    fn keeps_history(&self) -> bool {
        (**self).keeps_history()
    }

    fn absorb(&mut self, log: Option<EditLog>) {
        (**self).absorb(log);
    }
}

/// Data shared by everyone holding it, which a write copies first: each
/// mutator goes through [`Arc::make_mut`], so the others keep the data as it
/// was. A write that changes nothing copies nothing.
///
/// TODO(perf): the copy is of the whole data, every spec and value. Specs
/// held each behind its own `Arc` (or a persistent map) would let a write
/// copy only the specs it touches.
impl<T: AbstractData + Clone> AbstractData for Arc<T> {
    fn has_spec(&self, path: &Path) -> bool {
        (**self).has_spec(path)
    }

    fn has_field(&self, path: &Path, field: &str) -> bool {
        (**self).has_field(path, field)
    }

    fn spec_type(&self, path: &Path) -> Option<SpecType> {
        (**self).spec_type(path)
    }

    fn try_field(&self, path: &Path, field: &str) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).try_field(path, field)
    }

    fn sample_times(&self, path: &Path) -> Result<Vec<f64>, DataError> {
        (**self).sample_times(path)
    }

    fn bracketing_time_samples(&self, path: &Path, time: f64) -> Result<Option<(f64, f64)>, DataError> {
        (**self).bracketing_time_samples(path, time)
    }

    fn query_time_sample(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).query_time_sample(path, time)
    }

    fn time_sample_kind(&self, path: &Path, time: f64) -> Result<Option<vt::ValueKind>, DataError> {
        (**self).time_sample_kind(path, time)
    }

    fn sample_kinds(&self, path: &Path) -> Result<Vec<vt::ValueKind>, DataError> {
        (**self).sample_kinds(path)
    }

    fn bracketing_samples(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        (**self).bracketing_samples(path, time)
    }

    fn field_kind(&self, path: &Path, field: &str) -> Result<Option<vt::ValueKind>, DataError> {
        (**self).field_kind(path, field)
    }

    fn list_fields(&self, path: &Path) -> Option<Vec<String>> {
        (**self).list_fields(path)
    }

    fn field_mask(&self, path: &Path, fields: &[&str]) -> u32 {
        (**self).field_mask(path, fields)
    }

    fn holds_only(&self, path: &Path, fields: &[&str]) -> bool {
        (**self).holds_only(path, fields)
    }

    fn spec_paths(&self) -> Vec<Path> {
        (**self).spec_paths()
    }

    fn create_spec(&mut self, path: Path, ty: SpecType) {
        Arc::make_mut(self).create_spec(path, ty);
    }

    fn erase_spec_as(&mut self, path: &Path, removal: sdf::Removal) {
        if self.has_spec(path) {
            Arc::make_mut(self).erase_spec_as(path, removal);
        }
    }

    fn set_field(&mut self, path: &Path, field: &str, value: Value) {
        if self.has_spec(path) {
            Arc::make_mut(self).set_field(path, field, value);
        }
    }

    fn push_child(&mut self, path: &Path, field: &str, entry: sdf::ChildEntry) -> Result<(), DataError> {
        if self.has_spec(path) {
            Arc::make_mut(self).push_child(path, field, entry)?;
        }
        Ok(())
    }

    fn remove_child(&mut self, path: &Path, field: &str, at: usize) -> Result<(), DataError> {
        if self.has_field(path, field) {
            Arc::make_mut(self).remove_child(path, field, at)?;
        }
        Ok(())
    }

    fn replace_child(&mut self, path: &Path, field: &str, at: usize, entry: sdf::ChildEntry) -> Result<(), DataError> {
        if self.has_field(path, field) {
            Arc::make_mut(self).replace_child(path, field, at, entry)?;
        }
        Ok(())
    }

    fn erase_field(&mut self, path: &Path, field: &str) {
        if self.has_field(path, field) {
            Arc::make_mut(self).erase_field(path, field);
        }
    }

    fn take_specs(&mut self) -> Option<PathMap<SpecData>> {
        Arc::get_mut(self)?.take_specs()
    }
}

/// A copy-on-write staging layer over a base [`AbstractData`].
///
/// Writes stage in an overlay, leaving `base` untouched until
/// [`commit`](Self::commit) flushes the staged patch or
/// [`rollback`](Self::rollback) discards it for free; reads return the
/// staged-over-base view. A self-contained staging primitive — for example a
/// layer wraps it (behind a recording proxy) so an authoring transaction can be
/// applied or abandoned wholesale.
///
/// The overlay is field-granular: editing one field of a pre-existing spec
/// stages only that field, so an untouched sibling field — even a large array or
/// time-sample value — is never copied. A newly created spec stages its full
/// field set, since it has no base to read through to.
///
/// See the `sdf::layer` module documentation for why a layer's edits stage
/// copy-on-write rather than applying immediately.
pub struct CowData<T: AbstractData> {
    base: T,
    /// Per-spec staged changes keyed by path; see [`Patch`]. Empty until a write
    /// stages a change, so every read passes straight through to `base`.
    overlay: PathMap<Patch>,
    /// The change entries the overlay closed at each path, keyed by path; see
    /// [`History`]. The writes a patch stages since are the latest entry's.
    history: PathMap<History>,
    /// The root of the subtree a namespace move is installing, whose specs
    /// it creates as moved ([`AbstractData::install`]).
    installing: Option<Path>,
    /// The root of the subtree a namespace move is erasing, the specs it
    /// takes to their new path ([`AbstractData::uproot`]).
    uprooting: Option<Path>,
    /// The namespace moves the overlay made, in order
    /// ([`AbstractData::note_moved`]).
    moves: Vec<(Path, Path)>,
    /// What the overlay did to the change entries, in order, kept where the
    /// base records changes of its own ([`AbstractData::keeps_history`]),
    /// which the commit hands on ([`AbstractData::absorb`]).
    log: Option<Vec<Effect>>,
    /// While the writes under way are those of a nested overlay's commit,
    /// whose entries its log brought ([`AbstractData::absorb`]), the specs
    /// it creates that the nested overlay authored, whose add and fields
    /// stay the latest entry's ([`Effect::Authored`]).
    absorbing: Option<PathSet>,
}

/// One change entry at a path, as C++ `SdfChangeList::Entry` keeps it: the
/// flags the edit raised there, the fields it wrote, and where a namespace
/// move brought the entry from.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(crate) struct Entry {
    /// The add, removal and write flags.
    pub(crate) flags: sdf::ChangeFlags,
    /// Every field a write changed.
    pub(crate) writes: HashSet<String>,
    /// The path the entry was first moved from (C++ `oldPath`).
    pub(crate) old_path: Option<Path>,
    /// Whether a rename in place brought the entry (C++ `didRename`).
    pub(crate) renamed: bool,
}

impl Entry {
    /// Whether the entry records nothing: no flag, write or rename.
    pub(crate) fn is_empty(&self) -> bool {
        self.flags.is_empty() && self.writes.is_empty() && self.old_path.is_none() && !self.renamed
    }

    /// Adds `other`, made later at the same path, to this entry.
    fn merge(&mut self, other: Entry) {
        self.flags |= other.flags;
        if self.writes.is_empty() {
            self.writes = other.writes;
        } else {
            self.writes.extend(other.writes);
        }
        if self.old_path.is_none() {
            self.old_path = other.old_path;
        }
        self.renamed |= other.renamed;
    }
}

/// The change entries an overlay closed at one path, oldest first. C++
/// `SdfChangeList` opens an entry of its own for an add after a removal, and
/// for a removal after an add, so each lifetime of a spec there keeps its
/// writes apart, and a rename carries the latest entry alone.
#[derive(Debug, Default)]
pub(crate) struct History {
    /// The entries before the latest.
    pub(crate) prior: Vec<Entry>,
    /// The latest entry, which the writes the path's patch stages join. An
    /// empty one is the entry C++ leaves where a spec the edit added was
    /// renamed away.
    pub(crate) current: Option<Entry>,
    /// What the last rename in place from the path left there.
    pub(crate) left: Option<sdf::Rename>,
}

impl History {
    /// Each entry, oldest first.
    pub(crate) fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.prior.iter().chain(&self.current)
    }

    /// Starts a change at the path, which opens an entry of its own after an
    /// entry that raised any of `after`, and leaves no rename's mark there.
    fn begin(&mut self, after: sdf::ChangeFlags) {
        self.left = None;
        if self.current.as_ref().is_some_and(|entry| entry.flags.intersects(after))
            && let Some(entry) = self.current.take()
        {
            self.prior.push(entry);
        }
    }

    /// Adds `entry` to the latest entry.
    fn fold(&mut self, entry: Entry) {
        match &mut self.current {
            Some(current) => current.merge(entry),
            None => self.current = Some(entry),
        }
    }
}

/// What a nested overlay did to the change entries of the overlay it commits
/// into, in order ([`AbstractData::absorb`]).
pub struct EditLog(Vec<Effect>);

/// One step of an [`EditLog`].
#[derive(Debug)]
enum Effect {
    /// Writes joined the latest entry at the path.
    Fold(Path, Entry),
    /// A change at the path closed the writes staged there before it, with
    /// the add flag of the spec there as the nested overlay saw it, which
    /// weighs the add of a spec the overlay it commits into authored.
    Close(Path, sdf::ChangeFlags),
    /// The spec at the path is one the nested overlay authored, whose add and
    /// fields its commit leaves to the latest entry.
    Authored(Path),
    /// A spec was added at the path.
    Add(Path),
    /// The spec at the path was removed, with the removal flag.
    Remove(Path, sdf::ChangeFlags),
    /// A namespace move took the spec at the first path to the second.
    Move(Path, Path),
}

/// A staged change to one spec in a [`CowData`] overlay.
///
/// Exposed (with [`CowData::overlay`]) so the change tracker can read what the
/// overlay touched and derive a [`ChangeList`](super::ChangeList) from it; see
/// [`ChangeList::from_overlay`](super::ChangeList::from_overlay).
pub enum Patch {
    /// A spec created (or re-created, replacing a base spec) this transaction.
    /// Holds its whole field set, so reads ignore the base and commit
    /// reproduces it wholesale.
    Created {
        /// The spec's type and every field it holds.
        spec: SpecData,
        /// Fields a write changed from the value the spec held, or an erase
        /// removed, whatever they end holding, once the spec's fields stopped
        /// counting as written ([`implicit`](Patch::Created::implicit)).
        changed: HashSet<String>,
        /// How the change list weighs the removal of the base spec the
        /// create replaces, where it took the place of a tombstone.
        removal: Option<sdf::Removal>,
        /// The shape flags writes to the spec raised as they were staged
        /// ([`sdf::ChangeFlags::CHANGE_VARIANT_SETS`], and the reorder of a
        /// `primChildren` or `propertyChildren` list a write permuted),
        /// which the values they leave cannot tell: C++ raises each for
        /// every such write, whatever the field ends holding.
        raised: sdf::ChangeFlags,
        /// Whether a namespace move installed the spec
        /// ([`AbstractData::install`]): its fields came with it.
        moved: bool,
        /// Whether a namespace move took the base spec the create replaces
        /// ([`AbstractData::uproot`]).
        taken: bool,
        /// Whether the spec's add and every field it holds are the latest
        /// change entry's at the path: a spec the edit authored, until a
        /// change entry closes over it.
        implicit: bool,
    },
    /// A pre-existing base spec erased in the overlay.
    Tombstone {
        /// How the change list weighs the removal.
        removal: sdf::Removal,
        /// Whether a namespace move erased the spec, taking it to its new
        /// path ([`AbstractData::uproot`]).
        carried: bool,
    },
    /// A pre-existing base spec with field-level edits staged over it. Only the
    /// touched fields are stored; untouched fields read through to the base.
    Edited {
        /// Fields set or overwritten this transaction, in first-touch order.
        /// Disjoint from `erased`.
        set: Vec<(String, Value)>,
        /// Fields removed from the base this transaction. Disjoint from `set`.
        erased: HashSet<String>,
        /// Fields a write this transaction changed from the value it staged
        /// over, or an erase removed, whatever they end holding. C++
        /// `SdfLayer::SetField` records a change for each write that changes
        /// a field, so one changed and then put back still reports one. The
        /// first write of a field is compared with the base when the change
        /// entry it joins closes, or at commit
        /// ([`ChangeList::from_overlay`](super::ChangeList::from_overlay)).
        changed: HashSet<String>,
        /// The shape flags writes to the spec raised as they were staged, as
        /// [`Created`](Patch::Created) records them.
        raised: sdf::ChangeFlags,
        /// How many of `set`'s first writes a closed change entry holds; the
        /// rest are the latest entry's.
        sealed: u32,
    },
}

/// A list a [`Patch`] stages in place, with what a write of it records.
struct StagedList<'a> {
    /// The list.
    list: &'a mut Value,
    /// The fields a write of the patch changed.
    changed: &'a mut HashSet<String>,
    /// The shape flags writes to the patch raised.
    raised: &'a mut sdf::ChangeFlags,
}

impl StagedList<'_> {
    /// Records a write that changed the list `field`.
    fn note(&mut self, field: &str) {
        if !self.changed.contains(field) {
            self.changed.insert(field.to_owned());
        }
        *self.raised |= variant_set_flags(is_variant_sets(field));
    }
}

impl Patch {
    /// The list `field` this patch stages, or `None` where the patch leaves
    /// the field to the base or reads it as absent.
    fn list_mut(&mut self, field: &str) -> Option<StagedList<'_>> {
        match self {
            Patch::Created {
                spec, changed, raised, ..
            } => spec.get_mut(field).map(|list| StagedList { list, changed, raised }),
            Patch::Edited {
                set, changed, raised, ..
            } => set
                .iter_mut()
                .find(|(f, _)| f == field)
                .map(|(_, list)| StagedList { list, changed, raised }),
            Patch::Tombstone { .. } => None,
        }
    }

    /// The weight of the base spec's removal this patch carries: a
    /// tombstone's, or that of a create replacing one. An edit carries none.
    pub(crate) fn removal(&self) -> Option<sdf::Removal> {
        match self {
            Patch::Created { removal, .. } => *removal,
            Patch::Tombstone { removal, .. } => Some(*removal),
            Patch::Edited { .. } => None,
        }
    }

    /// The shape flags the writes this patch stages raised.
    pub(super) fn raised(&self) -> sdf::ChangeFlags {
        match self {
            Patch::Created { raised, .. } | Patch::Edited { raised, .. } => *raised,
            Patch::Tombstone { .. } => sdf::ChangeFlags::empty(),
        }
    }

    /// A spec of type `ty` created empty, over the removal `removal` of the
    /// spec it replaces at its path.
    #[inline]
    fn created(ty: SpecType, removal: Option<sdf::Removal>, moved: bool, taken: bool, implicit: bool) -> Self {
        Patch::Created {
            spec: SpecData::new(ty),
            changed: HashSet::new(),
            removal,
            raised: sdf::ChangeFlags::empty(),
            moved,
            taken,
            implicit,
        }
    }

    /// A fresh field-level edit over a pre-existing base spec, with no staged
    /// field writes, the given erased fields, and the fields an erase changed.
    fn edited(erased: HashSet<String>, changed: HashSet<String>) -> Self {
        Patch::Edited {
            set: Vec::new(),
            changed,
            erased,
            raised: sdf::ChangeFlags::empty(),
            sealed: 0,
        }
    }

    /// What this patch makes of `field`: `Some` of the value it stages, or of
    /// `None` when it removes the field, and `None` when it leaves the field
    /// to the base.
    pub fn field(&self, field: &str) -> Option<Option<&Value>> {
        match self {
            Patch::Created { spec, .. } => Some(spec.get(field)),
            Patch::Tombstone { .. } => Some(None),
            Patch::Edited { erased, .. } if erased.contains(field) => Some(None),
            Patch::Edited { set, .. } => set.iter().find(|(f, _)| f == field).map(|(_, value)| Some(value)),
        }
    }

    /// The latest change entry's part this patch stages at `path` over
    /// `base`: the add of a spec the edit authored, weighed as `weight`
    /// says or as the spec stands, with every field it holds but one holding
    /// what the spec reads as without it; and the fields a write changed,
    /// a first write over a base spec counting where it staged a value that
    /// reads otherwise than the base's ([`sdf::reads_alike`]).
    pub(super) fn pending<D: AbstractData + ?Sized>(
        &self,
        base: &D,
        path: &Path,
        weight: Option<sdf::ChangeFlags>,
    ) -> Entry {
        let mut entry = Entry::default();
        match self {
            Patch::Created { changed, raised, .. } | Patch::Edited { changed, raised, .. } => {
                entry.flags = *raised;
                entry.writes.clone_from(changed);
            }
            Patch::Tombstone { .. } => {}
        }
        self.note_staged(&mut entry, base, path, weight);
        entry
    }

    /// Takes the latest change entry's part this patch stages at `path`
    /// over `base`, as [`pending`](Self::pending) reads it, which an entry
    /// then holds.
    fn take_pending<D: AbstractData + ?Sized>(
        &mut self,
        base: &D,
        path: &Path,
        weight: Option<sdf::ChangeFlags>,
    ) -> Entry {
        let mut entry = Entry::default();
        match self {
            Patch::Created { changed, raised, .. } | Patch::Edited { changed, raised, .. } => {
                entry.flags = mem::take(raised);
                entry.writes = mem::take(changed);
            }
            Patch::Tombstone { .. } => {}
        }
        self.note_staged(&mut entry, base, path, weight);
        self.settle();
        entry
    }

    /// Adds to `entry` the latest change entry's part this patch stages
    /// beyond the fields a write changed: the add of a spec the edit
    /// authored, and the first writes over a base spec, as
    /// [`pending`](Self::pending) counts them.
    fn note_staged<D: AbstractData + ?Sized>(
        &self,
        entry: &mut Entry,
        base: &D,
        path: &Path,
        weight: Option<sdf::ChangeFlags>,
    ) {
        match self {
            Patch::Created {
                spec, implicit: true, ..
            } => {
                entry.flags |= weight.unwrap_or_else(|| super::change::add_flag(spec));
                let ty = spec.ty;
                let written = spec
                    .fields
                    .iter()
                    .filter(|(field, value)| sdf::required_fallback(field, || Some(ty)).as_ref() != Some(value));
                entry.writes.extend(written.map(|(field, _)| field.clone()));
            }
            Patch::Edited { set, sealed, .. } => {
                let first = set[*sealed as usize..]
                    .iter()
                    .filter(|(field, value)| match base.try_field(path, field) {
                        Ok(held) => {
                            let fallback = sdf::required_fallback(field, || base.spec_type(path));
                            !sdf::reads_alike(fallback.as_ref(), held.as_deref(), Some(value))
                        }
                        Err(_) => true,
                    });
                entry.writes.extend(first.map(|(field, _)| field.clone()));
            }
            Patch::Created { .. } | Patch::Tombstone { .. } => {}
        }
    }

    /// Drops the latest change entry's part this patch stages, which an
    /// entry now holds.
    fn settle(&mut self) {
        match self {
            Patch::Created {
                changed,
                raised,
                implicit,
                ..
            } => {
                changed.clear();
                *raised = sdf::ChangeFlags::empty();
                *implicit = false;
            }
            Patch::Edited {
                set,
                changed,
                raised,
                sealed,
                ..
            } => {
                changed.clear();
                *raised = sdf::ChangeFlags::empty();
                *sealed = u32::try_from(set.len()).expect("a spec holds fewer than 2^32 fields");
            }
            Patch::Tombstone { .. } => {}
        }
    }
}

impl<T: AbstractData> CowData<T> {
    /// Wrap `base` with an empty overlay.
    pub fn new(base: T) -> Self {
        let log = base.keeps_history().then(Vec::new);
        Self {
            base,
            overlay: PathMap::default(),
            history: PathMap::default(),
            installing: None,
            uprooting: None,
            moves: Vec::new(),
            log,
            absorbing: None,
        }
    }

    /// Whether the overlay holds no staged change, not even a spec it created
    /// and erased again.
    pub fn is_empty(&self) -> bool {
        self.overlay.is_empty() && self.history.is_empty()
    }

    /// Flush every staged patch into `base` and clear the overlay. A
    /// [`Created`](Patch::Created) spec is recreated with its fields, an
    /// [`Edited`](Patch::Edited) spec replays its set and erased fields onto the
    /// base, and a [`Tombstone`](Patch::Tombstone) erases the base spec.
    /// A spec a namespace move installed is installed in the base as one
    /// ([`AbstractData::install`]). A base that records changes of its own
    /// takes the overlay's change entries first, in the order the overlay
    /// made them ([`AbstractData::absorb`]). O(touched fields).
    pub fn commit(&mut self) {
        let handed = match self.log.take() {
            Some(mut log) => {
                // The writes the patches stage end the log, each the latest
                // entry at its path. A spec the overlay authored stays the
                // base's to weigh, its add and fields with it.
                for (path, patch) in &mut self.overlay {
                    if let Patch::Created { implicit, .. } = patch
                        && mem::take(implicit)
                    {
                        log.push(Effect::Authored(path.clone()));
                    }
                    let entry = patch.take_pending(&self.base, path, None);
                    if !entry.is_empty() {
                        log.push(Effect::Fold(path.clone(), entry));
                    }
                }
                self.base.absorb(Some(EditLog(log)));
                self.log = Some(Vec::new());
                true
            }
            None => false,
        };
        for (path, patch) in self.overlay.drain() {
            match patch {
                Patch::Created {
                    spec,
                    removal,
                    moved,
                    taken,
                    ..
                } => {
                    if let Some(removal) = removal {
                        // A base spec a move took goes as the move took it.
                        if taken {
                            self.base.uproot(Some(&path));
                        }
                        self.base.erase_spec_as(&path, removal);
                        if taken {
                            self.base.uproot(None);
                        }
                    }
                    if moved {
                        self.base.install(Some(&path));
                    }
                    self.base.create_spec(path.clone(), spec.ty);
                    for (field, value) in spec.fields {
                        self.base.set_field(&path, &field, value);
                    }
                    if moved {
                        self.base.install(None);
                    }
                }
                Patch::Tombstone { removal, carried } => {
                    if carried {
                        self.base.uproot(Some(&path));
                    }
                    self.base.erase_spec_as(&path, removal);
                    if carried {
                        self.base.uproot(None);
                    }
                }
                Patch::Edited { set, erased, .. } => {
                    for (field, value) in set {
                        self.base.set_field(&path, &field, value);
                    }
                    for field in erased {
                        self.base.erase_field(&path, &field);
                    }
                }
            }
        }
        if handed {
            self.base.absorb(None);
        }
        // A drain or clear empties the whole capacity, so an empty one is
        // left be.
        if !self.history.is_empty() {
            self.history.clear();
        }
        if !self.moves.is_empty() {
            self.moves.clear();
        }
        self.installing = None;
        self.uprooting = None;
    }

    /// Drop the staged patch, restoring the base view. Free — `base` was never
    /// written.
    pub fn rollback(&mut self) {
        self.overlay.clear();
        self.history.clear();
        self.moves.clear();
        if let Some(log) = &mut self.log {
            log.clear();
        }
        self.installing = None;
        self.uprooting = None;
        self.absorbing = None;
    }

    /// Consume the staging layer and return the base backend. Pending staged
    /// edits are discarded; [`commit`](Self::commit) first to keep them.
    pub fn into_inner(self) -> T {
        self.base
    }

    /// Borrow the base backend.
    pub fn base(&self) -> &T {
        &self.base
    }

    /// Mutably borrow the base backend, bypassing the overlay. A caller that
    /// writes through this skips staging entirely; it must keep the overlay
    /// empty (e.g. only write through here when no edit is staged), or a staged
    /// change would shadow the write on reads.
    pub fn base_mut(&mut self) -> &mut T {
        &mut self.base
    }

    /// The staged changes keyed by path, for a consumer that needs to know what
    /// the overlay touched without committing it — notably
    /// [`ChangeList::from_overlay`](super::ChangeList::from_overlay), which
    /// derives a composition-invalidation record by reading each [`Patch`]
    /// against the still-pristine [`base`](Self::base).
    pub fn overlay(&self) -> &PathMap<Patch> {
        &self.overlay
    }

    /// The change entries the overlay closed, keyed by path.
    pub(crate) fn history(&self) -> &PathMap<History> {
        &self.history
    }

    /// The namespace moves the overlay made, each a spec's old path and its
    /// new one, in order.
    pub(crate) fn moves(&self) -> &[(Path, Path)] {
        &self.moves
    }

    /// Closes the latest change entry's part the patch at `path` stages into
    /// the path's history ahead of a change there, the add of a spec the
    /// edit authored weighed as `weight` says or as the spec stands. A log
    /// records the close, with that weight, whatever the patch stages.
    fn seal(&mut self, path: &Path, weight: Option<sdf::ChangeFlags>) {
        if self.log.is_some() {
            let weight = weight.unwrap_or_else(|| super::change::add_flag_at(self, path));
            if let Some(log) = &mut self.log {
                log.push(Effect::Close(path.clone(), weight));
            }
        }
        self.join(path, weight);
    }

    /// Moves the latest change entry's part the patch at `path` stages into
    /// the path's history, the add of a spec the edit authored weighed as
    /// `weight` says or as the spec stands. A log records what it moved.
    fn join(&mut self, path: &Path, weight: Option<sdf::ChangeFlags>) {
        let Some(patch) = self.overlay.get_mut(path) else {
            return;
        };
        let entry = patch.take_pending(&self.base, path, weight);
        if entry.is_empty() {
            return;
        }
        if let Some(log) = &mut self.log {
            log.push(Effect::Fold(path.clone(), entry.clone()));
        }
        self.fold(path, entry);
    }

    /// Adds `entry` to the latest change entry at `path`.
    fn fold(&mut self, path: &Path, entry: Entry) {
        let history = self.history.entry(path.clone()).or_default();
        history.left = None;
        history.fold(entry);
    }

    /// Records the removal a tombstone at `path` stands for, where the
    /// overlay left it to the tombstone alone, ahead of a change that follows
    /// it there.
    fn note_tombstone(&mut self, path: &Path) {
        if self.history.contains_key(path) {
            return;
        }
        let Some(&Patch::Tombstone {
            removal,
            carried: false,
        }) = self.overlay.get(path)
        else {
            return;
        };
        let Some(ty) = self.base.spec_type(path) else {
            return;
        };
        let flag = super::change::remove_flag(&self.base, path, ty, removal);
        if !flag.is_empty() {
            self.note_remove(path, flag);
        }
    }

    /// Records the removal of the spec at `path`, raising `flag`, which opens
    /// an entry of its own after an add (C++ `SdfChangeList::DidRemovePrim`).
    fn note_remove(&mut self, path: &Path, flag: sdf::ChangeFlags) {
        if let Some(log) = &mut self.log {
            log.push(Effect::Remove(path.clone(), flag));
        }
        let history = self.history.entry(path.clone()).or_default();
        history.begin(sdf::ChangeFlags::ADD);
        history.fold(Entry {
            flags: flag,
            ..Entry::default()
        });
    }

    /// Applies `log`, a nested overlay's, to this overlay's change entries,
    /// and returns the specs it authored ([`Effect::Authored`]).
    fn replay(&mut self, log: Vec<Effect>) -> PathSet {
        let mut authored = PathSet::default();
        for effect in log {
            match effect {
                Effect::Fold(path, entry) => {
                    // A spec the nested overlay's move installed over a removal
                    // this overlay records by its tombstone wrote after it.
                    self.note_tombstone(&path);
                    if let Some(log) = &mut self.log {
                        log.push(Effect::Fold(path.clone(), entry.clone()));
                    }
                    self.fold(&path, entry);
                }
                Effect::Close(path, weight) => self.seal(&path, (!weight.is_empty()).then_some(weight)),
                Effect::Add(path) => {
                    self.seal(&path, None);
                    self.note_tombstone(&path);
                    note_add(&mut self.history, &mut self.log, &path);
                }
                Effect::Remove(path, flag) => {
                    self.seal(&path, None);
                    self.note_remove(&path, flag);
                }
                Effect::Move(from, to) => self.note_moved(&from, &to),
                Effect::Authored(path) => {
                    authored.insert(path);
                }
            }
        }
        authored
    }

    /// Where a read of `field` at `path` finds its answer.
    fn staged_field(&self, path: &Path, field: &str) -> Staged<'_> {
        let Some(patch) = self.staged(path) else {
            return Staged::Base;
        };
        match patch.field(field) {
            Some(value) => Staged::Overlay(value),
            None => Staged::Base,
        }
    }

    /// Whether a namespace move is installing the spec at `path`, which it
    /// creates as moved and whose writes record nothing meanwhile.
    fn installs(&self, path: &Path) -> bool {
        self.installing.as_ref().is_some_and(|root| path.has_prefix(root))
    }

    /// Whether the spec at `path` is one the overlay authored whose add the
    /// latest entry has yet to weigh. A nested overlay's commit writes into
    /// it without closing the entry, as the writes to a spec the overlay
    /// authored join its add.
    fn adding(&self, path: &Path) -> bool {
        matches!(self.overlay.get(path), Some(Patch::Created { implicit: true, .. }))
    }

    /// Whether the writes to `path` record no change of their own: those of
    /// a move installing the spec, or of a nested overlay's commit.
    fn quiet(&self, path: &Path) -> bool {
        self.absorbing.is_some() || self.installs(path)
    }

    /// Whether a namespace move is erasing the spec at path, taking it to
    /// its new path.
    fn uproots(&self, path: &Path) -> bool {
        self.uprooting.as_ref().is_some_and(|root| path.has_prefix(root))
    }

    /// `removal` of the base spec at `path`, with an
    /// [`Alone`](sdf::Removal::Alone) weight settled to what the commit would
    /// make of it: inert as the spec is, the children of a prim or variant
    /// set aside, and not inert where it fails to decode.
    fn settled(&self, path: &Path, removal: sdf::Removal) -> sdf::Removal {
        match removal {
            sdf::Removal::Alone => match sdf::is_inert(&self.base, path, self.base.spec_type(path), true) {
                Ok(true) => sdf::Removal::Inert,
                _ => sdf::Removal::NonInert,
            },
            removal => removal,
        }
    }

    /// The staged patch for `path`, or `None` when the read should fall through
    /// to `base` — both when the overlay is entirely empty (the committed steady
    /// state, kept lookup-free) and when this path is simply unstaged.
    //
    // TODO(perf): the empty-overlay fast path here is defeated while a layer
    // holds uncommitted direct edits (those made outside a transaction stay
    // staged until the next flush), so each read pays a `HashMap` lookup until
    // then. Stage-managed layers flush at every transaction, so this only bites
    // a standalone layer edited heavily without committing.
    fn staged(&self, path: &Path) -> Option<&Patch> {
        if self.overlay.is_empty() {
            None
        } else {
            self.overlay.get(path)
        }
    }
}

impl<T: AbstractData> AbstractData for CowData<T> {
    fn has_spec(&self, path: &Path) -> bool {
        match self.staged(path) {
            Some(Patch::Tombstone { .. }) => false,
            // `Edited` exists only over a base spec, so the spec is present.
            Some(_) => true,
            None => self.base.has_spec(path),
        }
    }

    fn has_field(&self, path: &Path, field: &str) -> bool {
        match self.staged_field(path, field) {
            Staged::Overlay(value) => value.is_some(),
            Staged::Base => self.base.has_field(path, field),
        }
    }

    fn spec_type(&self, path: &Path) -> Option<SpecType> {
        match self.staged(path) {
            Some(Patch::Created { spec, .. }) => Some(spec.ty),
            Some(Patch::Tombstone { .. }) => None,
            Some(Patch::Edited { .. }) | None => self.base.spec_type(path),
        }
    }

    fn try_field(&self, path: &Path, field: &str) -> Result<Option<Cow<'_, Value>>, DataError> {
        match self.staged_field(path, field) {
            Staged::Overlay(value) => Ok(value.map(Cow::Borrowed)),
            Staged::Base => self.base.try_field(path, field),
        }
    }

    fn sample_times(&self, path: &Path) -> Result<Vec<f64>, DataError> {
        match self.staged_field(path, FieldKey::TimeSamples.as_str()) {
            Staged::Overlay(_) => field_times(self, path),
            Staged::Base => self.base.sample_times(path),
        }
    }

    fn query_time_sample(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        match self.staged_field(path, FieldKey::TimeSamples.as_str()) {
            Staged::Overlay(_) => field_sample(self, path, time),
            Staged::Base => self.base.query_time_sample(path, time),
        }
    }

    fn time_sample_kind(&self, path: &Path, time: f64) -> Result<Option<vt::ValueKind>, DataError> {
        match self.staged_field(path, FieldKey::TimeSamples.as_str()) {
            Staged::Overlay(_) => Ok(field_sample(self, path, time)?.map(|value| vt::ValueKind::from(value.as_ref()))),
            Staged::Base => self.base.time_sample_kind(path, time),
        }
    }

    fn sample_kinds(&self, path: &Path) -> Result<Vec<vt::ValueKind>, DataError> {
        match self.staged_field(path, FieldKey::TimeSamples.as_str()) {
            Staged::Overlay(_) => field_kinds(self, path),
            Staged::Base => self.base.sample_kinds(path),
        }
    }

    fn bracketing_samples(&self, path: &Path, time: f64) -> Result<Option<Cow<'_, Value>>, DataError> {
        match self.staged_field(path, FieldKey::TimeSamples.as_str()) {
            Staged::Overlay(value) => Ok(value.map(Cow::Borrowed)),
            Staged::Base => self.base.bracketing_samples(path, time),
        }
    }

    fn field_kind(&self, path: &Path, field: &str) -> Result<Option<vt::ValueKind>, DataError> {
        match self.staged_field(path, field) {
            Staged::Overlay(value) => Ok(value.map(vt::ValueKind::from)),
            Staged::Base => self.base.field_kind(path, field),
        }
    }

    /// Asks the base in one query when the overlay stages nothing at `path`.
    fn field_mask(&self, path: &Path, fields: &[&str]) -> u32 {
        match self.staged(path) {
            None => self.base.field_mask(path, fields),
            Some(_) => mask_of(fields, |field| self.has_field(path, field)),
        }
    }

    /// Asks the base when the overlay stages nothing at `path`, or only
    /// writes there.
    fn holds_only(&self, path: &Path, fields: &[&str]) -> bool {
        let within = |field: &String| fields.contains(&field.as_str());
        match self.staged(path) {
            None => self.base.holds_only(path, fields),
            Some(Patch::Tombstone { .. }) => true,
            Some(Patch::Created { spec, .. }) => spec.fields.iter().all(|(field, _)| within(field)),
            Some(Patch::Edited { set, erased, .. }) => {
                set.iter().all(|(field, _)| within(field))
                    && match erased.is_empty() {
                        true => self.base.holds_only(path, fields),
                        false => self
                            .base
                            .list_fields(path)
                            .is_none_or(|held| held.iter().all(|field| erased.contains(field) || within(field))),
                    }
            }
        }
    }

    fn list_fields(&self, path: &Path) -> Option<Vec<String>> {
        match self.staged(path) {
            Some(Patch::Created { spec, .. }) => Some(spec.fields.iter().map(|(k, _)| k.clone()).collect()),
            Some(Patch::Tombstone { .. }) => None,
            Some(Patch::Edited { set, erased, .. }) => {
                // Base fields in authored order minus the erased ones, then the
                // newly-set fields appended — the same order commit reproduces.
                let mut names: Vec<String> = self
                    .base
                    .list_fields(path)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| !erased.contains(f))
                    .collect();
                // TODO(perf): the dedup is `names.iter().any` per staged field,
                // O(base × set). `set` is tiny for a typical edit (a handful of
                // fields), and this only runs while the overlay is dirty; a
                // name set would beat it only for specs edited many-fields-wide.
                for (field, _) in set {
                    if !names.iter().any(|n| n == field) {
                        names.push(field.clone());
                    }
                }
                Some(names)
            }
            None => self.base.list_fields(path),
        }
    }

    fn spec_paths(&self) -> Vec<Path> {
        if self.overlay.is_empty() {
            return self.base.spec_paths();
        }
        // TODO(perf): `base.spec_paths()` is already sorted, but splicing in the
        // staged-created paths forces a full re-sort of the merged list; a sorted
        // merge would avoid it. Only runs mid-transaction, while the overlay is
        // dirty.
        let mut paths: Vec<Path> = self
            .base
            .spec_paths()
            .into_iter()
            .filter(|p| !matches!(self.overlay.get(p), Some(Patch::Tombstone { .. })))
            .collect();
        for (path, patch) in &self.overlay {
            if matches!(patch, Patch::Created { .. }) && !self.base.has_spec(path) {
                paths.push(path.clone());
            }
        }
        paths.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        paths
    }

    fn create_spec(&mut self, path: Path, ty: SpecType) {
        let moved = self.installs(&path);
        // A nested overlay's commit brings the add in its log, and leaves the
        // spec it authored to weigh as one this overlay authored.
        let added = !moved && self.absorbing.is_none();
        let implicit = !moved && self.absorbing.as_mut().is_none_or(|authored| authored.remove(&path));
        // A path the overlay stages nothing at has no writes to seal and no
        // tombstone to record, and its add opens an entry only where the
        // overlay keeps a history or a log.
        let path = match self.overlay.entry(path) {
            hash_map::Entry::Vacant(slot) => {
                if added && (self.log.is_some() || !self.history.is_empty()) {
                    note_add(&mut self.history, &mut self.log, slot.key());
                }
                slot.insert(Patch::created(ty, None, moved, false, implicit));
                return;
            }
            hash_map::Entry::Occupied(slot) => slot.key().clone(),
        };
        self.seal(&path, None);
        self.note_tombstone(&path);
        let old = self.overlay.remove(&path);
        let removal = old.as_ref().and_then(Patch::removal);
        let taken = matches!(
            old,
            Some(Patch::Tombstone { carried: true, .. } | Patch::Created { taken: true, .. })
        );
        if added {
            note_add(&mut self.history, &mut self.log, &path);
        }
        self.overlay
            .insert(path, Patch::created(ty, removal, moved, taken, implicit));
    }

    fn erase_spec_as(&mut self, path: &Path, removal: sdf::Removal) {
        let Some(ty) = self.spec_type(path) else {
            return;
        };
        self.seal(path, None);
        let in_base = self.base.has_spec(path);
        // A spec a move takes away is the move's, which records it, and a
        // nested overlay's commit brings its removal in its log. A base spec
        // removed with no change entry at its path before is recorded by its
        // tombstone alone, until a later change there needs the removal in
        // order (`note_tombstone`). One removed where a move brought a spec
        // over it is noted, since its tombstone stands for the move. An
        // overlay a log records hands every removal on in order.
        let lazy = || {
            self.log.is_none()
                && in_base
                && (self.history.is_empty() || !self.history.contains_key(path))
                && !matches!(self.overlay.get(path), Some(Patch::Created { taken: true, .. }))
        };
        if self.absorbing.is_none() && !self.uproots(path) && !lazy() {
            let flag = super::change::remove_flag(self, path, ty, removal);
            if !flag.is_empty() {
                self.note_remove(path, flag);
            }
        }
        if !in_base {
            // A spec that never reached the base needs no tombstone; dropping
            // the staged entry restores the (absent) base view.
            self.overlay.remove(path);
            return;
        }
        // A spec removed, recreated and removed again keeps the greater weight
        // of its removals. A create over the base spec with no tombstone before
        // it removed that spec too, weighed alone, and a weight left to the
        // commit is settled here to compare.
        // A move that takes a spec created over the base's took only that
        // one: the base's went as its own removal took it.
        let (held, carried) = match self.overlay.remove(path) {
            Some(Patch::Created {
                removal: Some(removal),
                taken,
                ..
            }) => (Some(removal), taken),
            Some(Patch::Created { .. }) => (Some(sdf::Removal::default()), self.uproots(path)),
            Some(patch) => (patch.removal(), self.uproots(path)),
            None => (None, self.uproots(path)),
        };
        let removal = held.map_or(removal, |held| {
            self.settled(path, held).max(self.settled(path, removal))
        });
        self.overlay.insert(path.clone(), Patch::Tombstone { removal, carried });
    }

    fn set_field(&mut self, path: &Path, field: &str, value: Value) {
        // Ensure an overlay entry before the mutating match: a pre-existing base
        // spec gets an empty `Edited` patch on first touch (no field copy), and
        // a write to an absent spec is dropped (matching the eager backends).
        if !self.overlay.contains_key(path) {
            if self.base.has_spec(path) {
                self.overlay
                    .insert(path.clone(), Patch::edited(HashSet::new(), HashSet::new()));
            } else {
                debug_assert!(false, "set_field on absent spec at {path}");
                return;
            }
        }
        let sealing = self.absorbing.is_some() && !self.adding(path);
        if sealing {
            self.join(path, None);
        }
        // A child-name list a write permutes raises a reorder whatever the list
        // ends holding, so its write reads the list it replaces, from the base
        // on a first write. Every other field is compared with the base only
        // at commit.
        let reorder = super::change::children_flag(field);
        // A copy placing the spec it installs back among its siblings
        // permutes its owner's list with no reorder, as C++ copies over a
        // spec of another type without one.
        let placing = |installing: &Option<Path>| {
            installing
                .as_ref()
                .is_some_and(|root| root.parent().as_ref() == Some(path))
        };
        let permutes = sdf::is_ordered_children(field)
            && self.absorbing.is_none()
            && matches!(self.overlay.get(path), Some(Patch::Edited { raised, .. }) if !raised.contains(reorder))
            && !placing(&self.installing)
            && matches!(self.try_field(path, field), Ok(Some(held)) if super::change::permutes(&held, &value));
        // C++ reports each write that changes a prim's variant-set list.
        let flags = variant_set_flags(
            is_variant_sets(field) && !matches!(self.try_field(path, field), Ok(Some(held)) if *held == value),
        );
        let quiet = self.quiet(path);
        match self.overlay.get_mut(path).expect("entry ensured above") {
            Patch::Created {
                spec,
                changed,
                raised,
                implicit,
                ..
            } => {
                // A write counts on a spec whose fields stopped counting as
                // written, a move's once it has installed it, when it changes
                // what the field reads as. A spec the edit authored reports
                // the fields it holds.
                if !quiet {
                    *raised |= flags;
                    // A created spec reorders by a write that permutes a
                    // list it holds.
                    if sdf::is_ordered_children(field)
                        && !raised.contains(reorder)
                        && !placing(&self.installing)
                        && spec
                            .get(field)
                            .is_some_and(|held| super::change::permutes(held, &value))
                    {
                        *raised |= reorder;
                    }
                    if !changed.contains(field) {
                        let writes = match spec.get(field) {
                            Some(held) => *held != value,
                            None => {
                                !*implicit && sdf::required_fallback(field, || Some(spec.ty)).as_ref() != Some(&value)
                            }
                        };
                        if writes {
                            changed.insert(field.to_owned());
                        }
                    }
                }
                spec.add(field, value);
            }
            Patch::Edited {
                set,
                erased,
                changed,
                raised,
                ..
            } => {
                *raised |= flags;
                if permutes {
                    *raised |= reorder;
                }
                erased.remove(field);
                match set.iter_mut().find(|(f, _)| f == field) {
                    Some(slot) => {
                        if !changed.contains(field) && slot.1 != value {
                            changed.insert(field.to_owned());
                        }
                        slot.1 = value;
                    }
                    None => set.push((field.to_owned(), value)),
                }
            }
            Patch::Tombstone { .. } => debug_assert!(false, "set_field on erased spec at {path}"),
        }
        if sealing && let Some(patch) = self.overlay.get_mut(path) {
            patch.settle();
        }
    }

    /// Appends in place to a list the overlay stages; a list the base holds is
    /// copied into the overlay once, on the first append. An append changes
    /// the list it extends, and never permutes it. Only the append that
    /// creates a prim's variant-set list is reported as a change of its
    /// variant sets: C++ `SdfLayer::_PrimPushChild` writes a new list as a
    /// field change, and extends a held one in place.
    fn push_child(&mut self, path: &Path, field: &str, entry: sdf::ChildEntry) -> Result<(), DataError> {
        let flags = variant_set_flags(is_variant_sets(field) && !self.has_field(path, field));
        if !self.overlay.contains_key(path) {
            if !self.base.has_spec(path) {
                debug_assert!(false, "push_child on absent spec at {path}");
                return Ok(());
            }
            // The base list is read before the patch is staged, so a list that
            // fails to decode leaves the overlay as it was.
            let list = pushed(self.base.try_field(path, field)?.map(Cow::into_owned), entry);
            let patch = Patch::Edited {
                set: vec![(field.to_owned(), list)],
                erased: HashSet::new(),
                changed: HashSet::new(),
                raised: flags,
                sealed: 0,
            };
            self.overlay.insert(path.clone(), patch);
            return Ok(());
        }
        let installing = self.installs(path);
        match self.overlay.get_mut(path).expect("entry ensured above") {
            Patch::Created {
                spec,
                changed,
                raised,
                implicit,
                ..
            } => {
                if !installing {
                    *raised |= flags;
                    if !changed.contains(field) && (!*implicit || spec.contains(field)) {
                        changed.insert(field.to_owned());
                    }
                }
                push_entry(spec, field, entry);
            }
            Patch::Edited {
                set,
                erased,
                changed,
                raised,
                ..
            } => {
                *raised |= flags;
                if let Some((_, value)) = set.iter_mut().find(|(f, _)| f == field) {
                    if !changed.contains(field) {
                        changed.insert(field.to_owned());
                    }
                    push_into(value, entry);
                } else {
                    let held = if erased.remove(field) {
                        None
                    } else {
                        self.base.try_field(path, field)?
                    };
                    set.push((field.to_owned(), pushed(held.map(Cow::into_owned), entry)));
                }
            }
            Patch::Tombstone { .. } => debug_assert!(false, "push_child on erased spec at {path}"),
        }
        Ok(())
    }

    /// Removes in place from a list the overlay stages; a list the base holds
    /// is copied into the overlay once, by the write of the shorter list.
    fn remove_child(&mut self, path: &Path, field: &str, at: usize) -> Result<(), DataError> {
        let installing = self.installs(path);
        let Some(mut staged) = self.overlay.get_mut(path).and_then(|patch| patch.list_mut(field)) else {
            let Some(mut list) = self.try_field(path, field)?.map(Cow::into_owned) else {
                return Ok(());
            };
            match remove_entry(&mut list, at) {
                Some(0) => self.erase_field(path, field),
                Some(_) => self.set_field(path, field, list),
                None => {}
            }
            return Ok(());
        };
        let left = remove_entry(staged.list, at);
        if left.is_some() && !installing {
            staged.note(field);
        }
        if left == Some(0) {
            self.erase_field(path, field);
        }
        Ok(())
    }

    /// Replaces in place in a list the overlay stages; a list the base holds
    /// is copied into the overlay once, by the write of the list with the
    /// entry replaced, as C++
    /// `Sdf_ChildrenUtils::MoveChildForBatchNamespaceEdit` writes the list a
    /// rename leaves.
    //
    // TODO: a staged list naming a child twice can be left with the same
    // names in another order, which C++ `_IsOrderChangeOnly` reports as a
    // reorder and this does not. An index of the names a staged list holds
    // would tell without a scan for each rename.
    fn replace_child(&mut self, path: &Path, field: &str, at: usize, entry: sdf::ChildEntry) -> Result<(), DataError> {
        let quiet = self.quiet(path);
        let Some(mut staged) = self.overlay.get_mut(path).and_then(|patch| patch.list_mut(field)) else {
            if let Some(mut list) = self.try_field(path, field)?.map(Cow::into_owned)
                && replace_entry(&mut list, at, entry)
            {
                self.set_field(path, field, list);
            }
            return Ok(());
        };
        if replace_entry(staged.list, at, entry) && !quiet {
            staged.note(field);
        }
        Ok(())
    }

    fn erase_field(&mut self, path: &Path, field: &str) {
        let sealing = self.absorbing.is_some() && !self.adding(path);
        if sealing {
            self.join(path, None);
        }
        // Whether the base holds the field decides if the erase must outlive as a
        // tombstone; read it before borrowing the overlay mutably.
        let base_has_field = self.base.has_field(path, field);
        let reported = is_variant_sets(field) && self.has_field(path, field) && !self.quiet(path);
        self.erase_field_staged(path, field, base_has_field);
        if !sealing && !reported {
            return;
        }
        match self.overlay.get_mut(path) {
            Some(patch) if sealing => patch.settle(),
            Some(Patch::Created { raised, .. } | Patch::Edited { raised, .. }) if reported => {
                *raised |= sdf::ChangeFlags::CHANGE_VARIANT_SETS;
            }
            _ => {}
        }
    }

    /// Records the restored write in the patch at `path`, an empty
    /// [`Edited`](Patch::Edited) one over a base spec the overlay has not
    /// touched: the field among those a write changed, or the reorder or
    /// variant-set change a children list's write raises. A spec the
    /// overlay erased, or one no layer holds, records nothing, as does a
    /// spec a namespace move is installing or a nested overlay's commit
    /// writes, whose log carries the restoration.
    fn restore_field(&mut self, path: &Path, field: &str) {
        if !self.overlay.contains_key(path) {
            if !self.base.has_spec(path) {
                return;
            }
            self.overlay
                .insert(path.clone(), Patch::edited(HashSet::new(), HashSet::new()));
        }
        if self.quiet(path) {
            return;
        }
        let reorder = super::change::children_flag(field);
        let flags = variant_set_flags(is_variant_sets(field));
        let Some(patch) = self.overlay.get_mut(path) else {
            return;
        };
        let changed = match patch {
            Patch::Created { changed, raised, .. } => {
                *raised |= flags | reorder;
                changed
            }
            Patch::Edited { changed, raised, .. } => {
                *raised |= flags;
                *raised |= reorder;
                changed
            }
            Patch::Tombstone { .. } => return,
        };
        if reorder.is_empty() {
            changed.insert(field.to_owned());
        }
    }

    fn install(&mut self, root: Option<&Path>) {
        self.installing = root.cloned();
    }

    fn uproot(&mut self, root: Option<&Path>) {
        self.uprooting = root.cloned();
    }

    /// Records the move of the spec at `from` to `to`, its subtree with it.
    /// A rename in place carries the latest entry at `from` to `to`, as C++
    /// `SdfChangeList::_MoveEntry` does: the entry of a spec the edit added
    /// leaves an empty one behind, any other the entry before it. It opens
    /// an entry of its own at `to` after a removal there. A move to another
    /// parent removes the spec at `from` and adds it at `to`, and a prim's
    /// add remembers where it came from (C++ `Sdf_ChangeManager::DidMoveSpec`).
    fn note_moved(&mut self, from: &Path, to: &Path) {
        // The writes staged at either end close before the move, and a log
        // records them ahead of it.
        self.seal(from, None);
        self.seal(to, None);
        self.note_tombstone(to);
        if let Some(log) = &mut self.log {
            log.push(Effect::Move(from.clone(), to.clone()));
        }
        self.moves.push((from.clone(), to.clone()));
        if from.parent() != to.parent() {
            let prim = !from.is_property();
            let (removed, added) = match prim {
                true => (
                    sdf::ChangeFlags::REMOVE_NON_INERT_PRIM,
                    sdf::ChangeFlags::ADD_NON_INERT_PRIM,
                ),
                false => (sdf::ChangeFlags::REMOVE_PROPERTY, sdf::ChangeFlags::ADD_PROPERTY),
            };
            self.note_remove(from, removed);
            let history = self.history.entry(to.clone()).or_default();
            history.begin(sdf::ChangeFlags::REMOVE);
            history.fold(Entry {
                flags: added,
                old_path: prim.then(|| from.clone()),
                ..Entry::default()
            });
            return;
        }
        let moved = if let Some(history) = self.history.get_mut(from) {
            let moved = history.current.take().or_else(|| history.prior.pop());
            match &moved {
                Some(entry) if entry.flags.intersects(sdf::ChangeFlags::ADD) && entry.old_path.is_none() => {
                    history.current = Some(Entry::default());
                    history.left = Some(sdf::Rename::Marker);
                }
                _ => {
                    history.current = history.prior.pop();
                    history.left = history.current.is_none().then_some(sdf::Rename::Away);
                }
            }
            moved.unwrap_or_default()
        } else {
            self.history.insert(
                from.clone(),
                History {
                    left: Some(sdf::Rename::Away),
                    ..History::default()
                },
            );
            Entry::default()
        };
        let history = self.history.entry(to.clone()).or_default();
        history.begin(sdf::ChangeFlags::REMOVE);
        history.current = Some(Entry {
            renamed: true,
            old_path: Some(moved.old_path.clone().unwrap_or_else(|| from.clone())),
            ..moved
        });
    }

    fn keeps_history(&self) -> bool {
        true
    }

    fn absorb(&mut self, log: Option<EditLog>) {
        self.absorbing = log.map(|EditLog(log)| self.replay(log));
    }
}

impl<T: AbstractData> CowData<T> {
    /// Stages the erase of `field` at `path`, which the base holds as
    /// `base_has_field` says. The erase changes the field where it changes
    /// what the field reads as: a field a spec requires reads alike stored as
    /// its fallback and unstored ([`sdf::reads_alike`]).
    fn erase_field_staged(&mut self, path: &Path, field: &str, base_has_field: bool) {
        let fallback = sdf::required_fallback(field, || self.spec_type(path));
        let unstored = |value: &Value| fallback.as_ref() == Some(value);
        let base_unstored = base_has_field
            && fallback.is_some()
            && matches!(self.base.try_field(path, field), Ok(Some(held)) if unstored(&held));
        if !self.overlay.contains_key(path) {
            // First touch of a pre-existing spec: only a base field needs an
            // erased entry; a staged-only spec has nothing to erase.
            if base_has_field {
                let erased = HashSet::from([field.to_owned()]);
                let changed = if base_unstored { HashSet::new() } else { erased.clone() };
                self.overlay.insert(path.clone(), Patch::edited(erased, changed));
            }
            return;
        }
        let installing = self.installs(path);
        match self.overlay.get_mut(path).expect("entry present") {
            Patch::Created { spec, changed, .. } => {
                if spec.get(field).is_some_and(|held| !unstored(held)) && !installing {
                    changed.insert(field.to_owned());
                }
                spec.remove(field);
            }
            Patch::Tombstone { .. } => {}
            Patch::Edited {
                set,
                erased,
                changed,
                sealed,
                ..
            } => {
                // The erase changes the field when it removes a staged value
                // that reads otherwise than the field unstored, or one the
                // base holds that no earlier erase removed. A staged value
                // the base held otherwise came from a first write, whose
                // change is noted here as the value goes.
                let changes = match set.iter().find(|(f, _)| f == field) {
                    Some((_, staged)) => !unstored(staged) || (base_has_field && !base_unstored),
                    None => base_has_field && !erased.contains(field) && !base_unstored,
                };
                if changes {
                    changed.insert(field.to_owned());
                }
                if let Some(at) = set.iter().position(|(f, _)| f == field) {
                    set.remove(at);
                    if at < *sealed as usize {
                        *sealed -= 1;
                    }
                }
                if base_has_field {
                    erased.insert(field.to_owned());
                }
            }
        }
    }
}

/// Where [`CowData`] reads a field from.
enum Staged<'a> {
    /// The overlay decides: the value it stages, or `None` when it removes
    /// the field.
    Overlay(Option<&'a Value>),
    /// The overlay leaves the field to the base.
    Base,
}

/// Records in `history`, and in `log` when an outer overlay replays it, the
/// add of a spec at `path`, which opens an entry of its own after a removal
/// (C++ `SdfChangeList::DidAddPrim`).
#[inline]
fn note_add(history: &mut PathMap<History>, log: &mut Option<Vec<Effect>>, path: &Path) {
    if let Some(log) = log {
        log.push(Effect::Add(path.clone()));
    }
    if let Some(history) = history.get_mut(path) {
        history.begin(sdf::ChangeFlags::REMOVE);
    }
}

/// Whether `field` is a prim's `variantSetChildren`, the list whose writes
/// raise [`CHANGE_VARIANT_SETS`](sdf::ChangeFlags::CHANGE_VARIANT_SETS) on
/// the overlay.
fn is_variant_sets(field: &str) -> bool {
    field == sdf::ChildrenKey::VariantSetChildren.as_str()
}

/// The shape flags a write raises when it changes a prim's variant sets.
fn variant_set_flags(changes: bool) -> sdf::ChangeFlags {
    match changes {
        true => sdf::ChangeFlags::CHANGE_VARIANT_SETS,
        false => sdf::ChangeFlags::empty(),
    }
}

/// Appends `entry` to the list `field` of `spec`, which becomes the list of
/// `entry` alone where it holds none of its kind.
fn push_entry(spec: &mut SpecData, field: &str, entry: sdf::ChildEntry) {
    match spec.get_mut(field) {
        Some(list) => push_into(list, entry),
        None => spec.add(field, pushed(None, entry)),
    }
}

/// Appends `entry` to `list` in place, or makes `list` the list of `entry`
/// alone when it holds no list of `entry`'s kind.
fn push_into(list: &mut Value, entry: sdf::ChildEntry) {
    match (list, entry) {
        (Value::TokenVec(names), sdf::ChildEntry::Name(name)) => names.make_mut().push(name),
        (Value::PathVec(targets), sdf::ChildEntry::Path(target)) => targets.push(target),
        (list, entry) => *list = pushed(None, entry),
    }
}

/// `list` with `entry` appended, the list of `entry` alone when `list` holds
/// no list of `entry`'s kind.
fn pushed(list: Option<Value>, entry: sdf::ChildEntry) -> Value {
    match (list, entry) {
        (Some(Value::TokenVec(mut names)), sdf::ChildEntry::Name(name)) => {
            names.make_mut().push(name);
            Value::TokenVec(names)
        }
        (Some(Value::PathVec(mut targets)), sdf::ChildEntry::Path(target)) => {
            targets.push(target);
            Value::PathVec(targets)
        }
        (_, sdf::ChildEntry::Name(name)) => Value::TokenVec(vec![name].into()),
        (_, sdf::ChildEntry::Path(target)) => Value::PathVec(vec![target]),
    }
}

/// Removes the entry at `at` of the token or path list `list`, and answers
/// how many entries are left, or `None` when `list` is no list that long.
fn remove_entry(list: &mut Value, at: usize) -> Option<usize> {
    match list {
        Value::TokenVec(names) if at < names.len() => {
            names.make_mut().remove(at);
            Some(names.len())
        }
        Value::PathVec(targets) if at < targets.len() => {
            targets.remove(at);
            Some(targets.len())
        }
        _ => None,
    }
}

/// Replaces the entry at `at` of the token or path list `list` with `entry`,
/// and answers whether that changed the list: `false` when the entry there
/// already is `entry`, or `list` is no list of `entry`'s kind that long.
fn replace_entry(list: &mut Value, at: usize, entry: sdf::ChildEntry) -> bool {
    match (list, entry) {
        (Value::TokenVec(names), sdf::ChildEntry::Name(name)) if names.get(at).is_some_and(|held| *held != name) => {
            names.make_mut()[at] = name;
            true
        }
        (Value::PathVec(targets), sdf::ChildEntry::Path(target))
            if targets.get(at).is_some_and(|held| *held != target) =>
        {
            targets[at] = target;
            true
        }
        _ => false,
    }
}

/// The [`AbstractData::field_mask`] of `fields`, given which one a spec
/// authors.
pub(crate) fn mask_of(fields: &[&str], mut authors: impl FnMut(&str) -> bool) -> u32 {
    fields
        .iter()
        .take(32)
        .enumerate()
        .filter(|&(_, field)| authors(field))
        .fold(0, |mask, (bit, _)| mask | 1 << bit)
}

/// Reads the sample times of the `timeSamples` field at `path`, read whole.
pub(crate) fn field_times<D: AbstractData + ?Sized>(data: &D, path: &Path) -> Result<Vec<f64>, DataError> {
    Ok(match data.try_field(path, FieldKey::TimeSamples.as_str())?.as_deref() {
        Some(Value::TimeSamples(samples)) => samples.iter().map(|(t, _)| *t).collect(),
        _ => Vec::new(),
    })
}

/// The kind of each sample in the `timeSamples` field at `path`, in time
/// order, read whole once.
pub(crate) fn field_kinds<D: AbstractData + ?Sized>(data: &D, path: &Path) -> Result<Vec<vt::ValueKind>, DataError> {
    Ok(match data.try_field(path, FieldKey::TimeSamples.as_str())?.as_deref() {
        Some(Value::TimeSamples(samples)) => samples.iter().map(|(_, value)| vt::ValueKind::from(value)).collect(),
        _ => Vec::new(),
    })
}

/// Finds the sample at exactly `time` in the `timeSamples` field at `path`,
/// read whole.
pub(crate) fn field_sample<'a, D: AbstractData + ?Sized>(
    data: &'a D,
    path: &Path,
    time: f64,
) -> Result<Option<Cow<'a, Value>>, DataError> {
    let find = |samples: &TimeSampleMap| {
        samples
            .binary_search_by(|(t, _)| sdf::compare_sample_times(*t, time))
            .ok()
    };
    Ok(match data.try_field(path, FieldKey::TimeSamples.as_str())? {
        Some(Cow::Borrowed(Value::TimeSamples(samples))) => find(samples).map(|i| Cow::Borrowed(&samples[i].1)),
        Some(Cow::Owned(Value::TimeSamples(mut samples))) => {
            find(&samples).map(|i| Cow::Owned(samples.swap_remove(i).1))
        }
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sdf::path;

    /// Small data gives its specs up to be freed with others'; large data and
    /// data something else shares keep theirs.
    #[test]
    fn take_specs_small_unshared() {
        let holding = |specs: usize| {
            let mut data = Data::rooted();
            for i in 1..specs {
                data.create_spec(path(format!("/P{i}")).unwrap(), SpecType::Prim);
            }
            data
        };
        let mut small: sdf::LayerData = Box::new(holding(ASYNC_DROP_SPECS));
        assert_eq!(small.take_specs().map(|specs| specs.len()), Some(ASYNC_DROP_SPECS));
        assert!(small.spec_paths().is_empty());

        let mut large = holding(ASYNC_DROP_SPECS + 1);
        assert!(large.take_specs().is_none());
        assert_eq!(large.len(), ASYNC_DROP_SPECS + 1);

        let mut shared = Arc::new(holding(2));
        let other = Arc::clone(&shared);
        assert!(shared.take_specs().is_none());
        assert_eq!(other.len(), 2);
        drop(other);
        assert_eq!(shared.take_specs().map(|specs| specs.len()), Some(2));
    }

    /// Removing a child entry drops it in place, erases the emptied list,
    /// and stages over a base list once; a removal out of range does
    /// nothing.
    #[test]
    fn remove_child_entries() -> Result<(), DataError> {
        let owner = path("/A.r").unwrap();
        let field = sdf::ChildrenKey::RelationshipTargetChildren.as_str();
        let listed = Value::PathVec(["/S", "/T", "/U"].map(|p| path(p).unwrap()).to_vec());
        let mut data = Data::rooted();
        data.create_spec(owner.clone(), SpecType::Relationship);
        data.set_field(&owner, field, listed);
        let mut cow = CowData::new(data.clone());
        for backend in [&mut data as &mut dyn AbstractData, &mut cow] {
            backend.remove_child(&owner, field, 1)?;
            let left = backend.field(&owner, field)?.into_owned();
            assert_eq!(left, Value::PathVec(vec![path("/S").unwrap(), path("/U").unwrap()]));
            backend.remove_child(&owner, field, 5)?;
            backend.remove_child(&owner, field, 0)?;
            backend.remove_child(&owner, field, 0)?;
            assert!(!backend.has_field(&owner, field));
        }
        cow.commit();
        assert!(!cow.base().has_field(&owner, field));
        Ok(())
    }

    /// Each write of a prim's `specifier` stores what it is given, flat or
    /// through a nested overlay, and the change list reports a field whose
    /// writes changed what it reads as: `def` written and erased leaves a
    /// stored `over` unstored, and `def` then `over` stores an unstored one,
    /// each reported and each a change of storage. An erase of a stored
    /// `over`, or an `over` written where none is stored, changes storage
    /// alone.
    #[test]
    fn specifier_storage() {
        let field = sdf::FieldKey::Specifier.as_str();
        let over = || Value::Specifier(sdf::Specifier::Over);
        let [stored, unstored, erased, written] = ["/O", "/U", "/E", "/W"].map(|p| path(p).unwrap());
        let mut data = Data::rooted();
        for path in [&stored, &unstored, &erased, &written] {
            data.create_spec(path.clone(), SpecType::Prim);
        }
        data.set_field(&stored, field, over());
        data.set_field(&erased, field, over());
        let edit = |c: &mut dyn AbstractData| {
            c.set_field(&stored, field, Value::Specifier(sdf::Specifier::Def));
            c.erase_field(&stored, field);
            c.set_field(&unstored, field, Value::Specifier(sdf::Specifier::Def));
            c.set_field(&unstored, field, over());
            c.erase_field(&erased, field);
            c.set_field(&written, field, over());
        };
        let check = |changes: &sdf::ChangeList| {
            for path in [&stored, &unstored] {
                let entry = changes.iter().find(|(at, _)| at == path).map(|(_, entry)| entry);
                assert!(
                    entry.is_some_and(|entry| entry.reported_fields().any(|f| f == field)),
                    "{path}"
                );
            }
            for path in [&erased, &written] {
                assert!(changes.iter().all(|(at, _)| at != path), "{path}");
            }
            let mut stored_only: Vec<_> = changes.stored().iter().map(|(path, _)| path.clone()).collect();
            stored_only.sort();
            assert_eq!(
                stored_only,
                [erased.clone(), stored.clone(), unstored.clone(), written.clone()]
            );
        };
        let mut flat = CowData::new(data.clone());
        edit(&mut flat);
        check(&sdf::ChangeList::from_overlay(&flat));
        flat.commit();
        // A nested overlay commits into one that already edits the spec.
        let mut outer = CowData::new(data.clone());
        outer.set_field(&stored, sdf::FieldKey::Kind.as_str(), Value::token("group"));
        let mut inner = CowData::new(&mut outer);
        edit(&mut inner);
        inner.commit();
        drop(inner);
        check(&sdf::ChangeList::from_overlay(&outer));
        outer.commit();
        for committed in [flat.base(), outer.base()] {
            for path in [&stored, &erased] {
                assert!(!committed.has_field(path, field), "{path}");
            }
            for path in [&unstored, &written] {
                let held = committed.try_field(path, field).unwrap().map(Cow::into_owned);
                assert_eq!(held, Some(over()), "{path}");
            }
        }
    }

    #[test]
    fn sample_times_kinds() -> Result<(), DataError> {
        let mut data = Data::new();
        let (x, y) = (path("/A.x").unwrap(), path("/A.y").unwrap());
        for p in [&x, &y] {
            data.create_spec(p.clone(), SpecType::Attribute);
        }
        let samples = vec![(0.0, Value::ValueBlock), (10.0, Value::Double(2.0))];
        data.set_field(&x, "timeSamples", Value::TimeSamples(samples));
        data.set_field(&y, "timeSamples", Value::ValueBlock);

        assert_eq!(data.sample_times(&x)?, [0.0, 10.0]);
        assert_eq!(data.time_sample_kind(&x, 0.0)?, Some(vt::ValueKind::ValueBlock));
        assert_eq!(data.time_sample_kind(&x, 10.0)?, Some(vt::ValueKind::Double));
        assert_eq!(data.time_sample_kind(&x, 5.0)?, None);
        assert_eq!(
            data.sample_kinds(&x)?,
            [vt::ValueKind::ValueBlock, vt::ValueKind::Double]
        );
        assert!(data.sample_times(&y)?.is_empty());
        assert!(data.sample_kinds(&y)?.is_empty());
        Ok(())
    }

    #[test]
    fn time_samples_whole() -> Result<(), DataError> {
        let mut data = Data::new();
        let (x, y, z) = (path("/A.x").unwrap(), path("/A.y").unwrap(), path("/A.z").unwrap());
        for p in [&x, &y, &z] {
            data.create_spec(p.clone(), SpecType::Attribute);
        }
        let samples = vec![(0.0, Value::Double(1.0)), (10.0, Value::Double(2.0))];
        data.set_field(&x, "timeSamples", Value::TimeSamples(samples));
        data.set_field(&y, "timeSamples", Value::ValueBlock);

        assert_eq!(data.bracketing_time_samples(&x, 5.0)?, Some((0.0, 10.0)));
        assert_eq!(data.query_time_sample(&x, 10.0)?.as_deref(), Some(&Value::Double(2.0)));
        assert_eq!(data.query_time_sample(&x, 5.0)?, None);
        assert_eq!(data.bracketing_time_samples(&y, 5.0)?, None);
        assert_eq!(data.bracketing_time_samples(&z, 5.0)?, None);
        assert_eq!(data.query_time_sample(&z, 0.0)?, None);
        // A read at a time is lent the whole field, a block included.
        let whole = data.bracketing_samples(&x, 5.0)?.expect("x is authored");
        assert!(matches!(whole, Cow::Borrowed(Value::TimeSamples(samples)) if samples.len() == 2));
        assert_eq!(data.bracketing_samples(&y, 5.0)?.as_deref(), Some(&Value::ValueBlock));
        assert_eq!(data.bracketing_samples(&z, 5.0)?, None);
        assert_eq!([&x, &y, &z].map(|p| data.num_time_samples(p).unwrap()), [2, 0, 0]);
        Ok(())
    }

    /// Data shared across threads: a layer on each reads it.
    #[test]
    fn data_crosses_threads() {
        fn shared<T: Send + Sync>() {}
        shared::<Data>();
    }

    /// A write to shared data copies it, and leaves the other holder's as
    /// it was.
    #[test]
    fn shared_write_copies() {
        let root = path("/Root").unwrap();
        let mut data = Data::new();
        data.create_spec(root.clone(), SpecType::Prim);
        let original = Arc::new(data);
        let mut copy = Arc::clone(&original);
        copy.set_field(&root, "comment", Value::from("edited"));
        assert!(!Arc::ptr_eq(&original, &copy));
        assert!(!original.has_field(&root, "comment"));
        assert!(copy.has_field(&root, "comment"));
    }

    #[test]
    fn create_and_query_spec() {
        let mut data = Data::new();
        let root = path("/Root").unwrap();
        data.create_spec(root.clone(), SpecType::Prim);
        data.spec_mut(&root)
            .unwrap()
            .add("primChildren", Value::TokenVec(vec!["child".into()].into()));

        assert!(data.has_spec(&root));
        assert_eq!(data.spec_type(&root), Some(SpecType::Prim));
        assert!(data.has_field(&root, "primChildren"));
        assert_eq!(data.list_fields(&root).unwrap(), vec!["primChildren".to_string()]);

        let value = data.field(&root, "primChildren").unwrap().into_owned();
        assert_eq!(value, Value::TokenVec(vec!["child".into()].into()));
    }

    /// Bit `i` of the mask stands for the `i`th field asked about.
    #[test]
    fn field_mask_bits() {
        let mut data = Data::new();
        let root = path("/Root").unwrap();
        data.create_spec(root.clone(), SpecType::Prim);
        data.spec_mut(&root)
            .unwrap()
            .add("references", Value::TokenVec(Vec::new().into()));
        data.spec_mut(&root)
            .unwrap()
            .add("specializes", Value::TokenVec(Vec::new().into()));

        let fields = ["references", "payload", "specializes"];
        assert_eq!(data.field_mask(&root, &fields), 0b101);
        assert_eq!(data.field_mask(&path("/Other").unwrap(), &fields), 0);
    }

    #[test]
    fn erase_spec_removes() {
        let mut data = Data::new();
        let root = path("/Root").unwrap();
        data.create_spec(root.clone(), SpecType::Prim);
        assert!(data.has_spec(&root));

        data.erase_spec(&root);
        assert!(!data.has_spec(&root));
        // Erasing an absent spec is a no-op.
        data.erase_spec(&root);
        assert!(!data.has_spec(&root));
    }

    #[test]
    fn paths_are_sorted() {
        let mut data = Data::new();
        data.create_spec(path("/Zebra").unwrap(), SpecType::Prim);
        data.create_spec(path("/Apple").unwrap(), SpecType::Prim);
        data.create_spec(path("/Mango").unwrap(), SpecType::Prim);

        let paths = data.spec_paths();
        let strs: Vec<&str> = paths.iter().map(|p| p.as_str()).collect();
        assert_eq!(strs, vec!["/Apple", "/Mango", "/Zebra"]);
    }

    #[test]
    fn from_abstract_copies_all_specs() {
        let mut source = Data::new();
        let root = path("/Root").unwrap();
        source.create_spec(root.clone(), SpecType::Prim);
        let root_spec = source.spec_mut(&root).unwrap();
        root_spec.add("primChildren", Value::TokenVec(vec!["child".into()].into()));
        root_spec.add("kind", Value::Token("component".into()));

        let child = path("/Root/child").unwrap();
        source.create_spec(child.clone(), SpecType::Prim);
        source.spec_mut(&child).unwrap().add("specifier", Value::Int(0));

        let copy = Data::from_abstract(&source as &dyn AbstractData).unwrap();

        assert_eq!(copy.len(), 2);
        assert_eq!(copy.list_fields(&root).unwrap(), vec!["primChildren", "kind"]);
        assert_eq!(copy.field(&child, "specifier").unwrap().into_owned(), Value::Int(0));
    }

    /// Reads see the staged-over-base view while the base is left untouched
    /// until commit.
    #[test]
    fn cow_reads_through() {
        let mut base = Data::new();
        let a = path("/A").unwrap();
        base.create_spec(a.clone(), SpecType::Prim);
        base.spec_mut(&a).unwrap().add("kind", Value::Token("group".into()));

        let mut cow = CowData::new(base);
        assert!(cow.is_empty());
        assert!(cow.has_spec(&a));
        assert_eq!(cow.field(&a, "kind").unwrap().into_owned(), Value::token("group"));

        cow.set_field(&a, "kind", Value::token("component"));
        assert!(!cow.is_empty());
        assert_eq!(cow.field(&a, "kind").unwrap().into_owned(), Value::token("component"));
        // The base still holds the original opinion: the write only staged.
        let base = cow.into_inner();
        assert_eq!(base.field(&a, "kind").unwrap().into_owned(), Value::token("group"));
    }

    /// `commit` flushes the staged patch into the base — added specs, modified
    /// fields, and tombstoned removals alike.
    #[test]
    fn cow_commit_flushes() {
        let mut base = Data::new();
        let keep = path("/Keep").unwrap();
        let doomed = path("/Doomed").unwrap();
        base.create_spec(keep.clone(), SpecType::Prim);
        base.create_spec(doomed.clone(), SpecType::Prim);

        let mut cow = CowData::new(base);
        let fresh = path("/Fresh").unwrap();
        cow.create_spec(fresh.clone(), SpecType::Prim);
        cow.set_field(&keep, "kind", Value::token("group"));
        cow.erase_spec(&doomed);
        cow.commit();
        assert!(cow.is_empty());

        let base = cow.into_inner();
        assert!(base.has_spec(&fresh));
        assert!(!base.has_spec(&doomed));
        assert_eq!(base.field(&keep, "kind").unwrap().into_owned(), Value::token("group"));
    }

    /// `rollback` drops the staged patch, leaving the base exactly as it was.
    #[test]
    fn cow_rollback_restores() {
        let mut base = Data::new();
        let a = path("/A").unwrap();
        base.create_spec(a.clone(), SpecType::Prim);

        let mut cow = CowData::new(base);
        cow.create_spec(path("/B").unwrap(), SpecType::Prim);
        cow.erase_spec(&a);
        cow.rollback();

        assert!(cow.is_empty());
        assert!(cow.has_spec(&a));
        assert!(!cow.has_spec(&path("/B").unwrap()));
    }

    /// `spec_paths` is the base specs minus tombstones, plus staged additions,
    /// in sorted order.
    #[test]
    fn cow_spec_paths_merge() {
        let mut base = Data::new();
        base.create_spec(path("/B").unwrap(), SpecType::Prim);
        base.create_spec(path("/D").unwrap(), SpecType::Prim);

        let mut cow = CowData::new(base);
        cow.create_spec(path("/A").unwrap(), SpecType::Prim);
        cow.erase_spec(&path("/D").unwrap());

        let paths = cow.spec_paths();
        let paths: Vec<&str> = paths.iter().map(|p| p.as_str()).collect();
        assert_eq!(paths, vec!["/A", "/B"]);
    }

    /// Editing one field of a pre-existing spec stages only that field;
    /// untouched fields still read through to the base, and `list_fields`
    /// reports the base order with the new field appended. Erasing a base field
    /// hides it from reads while leaving siblings intact.
    #[test]
    fn cow_field_granular() {
        let mut base = Data::new();
        let a = path("/A").unwrap();
        base.create_spec(a.clone(), SpecType::Prim);
        let spec = base.spec_mut(&a).unwrap();
        spec.add("kind", Value::Token("group".into()));
        spec.add("doc", Value::String("hi".into()));

        let mut cow = CowData::new(base);
        cow.set_field(&a, "kind", Value::token("component"));
        cow.set_field(&a, "custom", Value::Bool(true));
        cow.erase_field(&a, "doc");

        // Touched field staged, untouched-but-present field reads through base,
        // erased field hidden, new field visible.
        assert_eq!(cow.field(&a, "kind").unwrap().into_owned(), Value::token("component"));
        assert_eq!(cow.field(&a, "custom").unwrap().into_owned(), Value::Bool(true));
        assert!(!cow.has_field(&a, "doc"));
        assert_eq!(cow.list_fields(&a).unwrap(), vec!["kind", "custom"]);

        cow.commit();
        let base = cow.into_inner();
        assert_eq!(base.field(&a, "kind").unwrap().into_owned(), Value::token("component"));
        assert_eq!(base.field(&a, "custom").unwrap().into_owned(), Value::Bool(true));
        assert!(!base.has_field(&a, "doc"));
        assert_eq!(base.list_fields(&a).unwrap(), vec!["kind", "custom"]);
    }
}
