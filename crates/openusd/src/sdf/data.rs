//! Mutable scene description container.
//!
//! Parallels C++ `SdfData`. A flat map from [`Path`] to [`SpecData`] that can
//! be populated programmatically and then handed to a writer.

use std::{borrow::Cow, collections::HashSet, mem, sync::Arc};

use crate::sdf::{self, FieldKey, Path, PathMap, SpecData, SpecType, TimeSampleMap};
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

    /// Removes `field` from the spec at `path`. Mirrors C++
    /// `SdfAbstractData::EraseField`. No-op if the spec or field is absent.
    fn erase_field(&mut self, path: &Path, field: &str);

    /// Records what the writes made to the spec at `path` did, which a
    /// [`CowData`] staged over this backend reports as it commits them: the
    /// `flags` they raised and the fields they `changed`, one they put back
    /// or that went with the spec among them. A backend that records
    /// changes keeps them for its own commit; the default ignores them.
    fn note_writes(&mut self, path: &Path, flags: sdf::ChangeFlags, changed: HashSet<String>) {
        let _ = (path, flags, changed);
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
    /// subtree, was moved to `to`. A rename, which keeps the parent, carries
    /// the writes made to the spec at `from` to `to`, as C++
    /// `SdfChangeList::_MoveEntry` carries a renamed spec's entry to its new
    /// name, and drops the record of each spec at and beneath `from` the edit
    /// created and erased. A move to another parent leaves both, as C++
    /// records it as a removal and an add. The default ignores it.
    fn note_moved(&mut self, from: &Path, to: &Path) {
        let _ = (from, to);
    }

    /// Records that a namespace move took the spec at `from` to `to` (C++
    /// `Sdf_ChangeManager::DidMoveSpec`). A backend that records changes
    /// keeps its moves in order, which its change list weighs by the roots
    /// they leave; the default ignores them.
    fn record_move(&mut self, from: &Path, to: &Path) {
        let _ = (from, to);
    }

    /// Marks the namespace move of the spec at `from` to `to` as under way,
    /// until a call with `None`: the spec it creates at `to` and the one it
    /// erases at `from` are its own ends, whose change entries C++
    /// `SdfChangeList::DidChangePropertyName` carries from one name to the
    /// other when it renames a property in place. The default ignores it.
    fn moving(&mut self, ends: Option<(&Path, &Path)>) {
        let _ = ends;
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

    fn erase_field(&mut self, path: &Path, field: &str) {
        if let Some(spec) = self.specs.get_mut(path) {
            spec.remove(field);
        }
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

    fn erase_field(&mut self, path: &Path, field: &str) {
        (**self).erase_field(path, field);
    }

    fn note_writes(&mut self, path: &Path, flags: sdf::ChangeFlags, changed: HashSet<String>) {
        (**self).note_writes(path, flags, changed);
    }

    fn install(&mut self, root: Option<&Path>) {
        (**self).install(root);
    }

    fn uproot(&mut self, root: Option<&Path>) {
        (**self).uproot(root);
    }

    fn moving(&mut self, ends: Option<(&Path, &Path)>) {
        (**self).moving(ends);
    }

    fn note_moved(&mut self, from: &Path, to: &Path) {
        (**self).note_moved(from, to);
    }

    fn record_move(&mut self, from: &Path, to: &Path) {
        (**self).record_move(from, to);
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

    fn erase_field(&mut self, path: &Path, field: &str) {
        (**self).erase_field(path, field);
    }

    fn note_writes(&mut self, path: &Path, flags: sdf::ChangeFlags, changed: HashSet<String>) {
        (**self).note_writes(path, flags, changed);
    }

    fn install(&mut self, root: Option<&Path>) {
        (**self).install(root);
    }

    fn uproot(&mut self, root: Option<&Path>) {
        (**self).uproot(root);
    }

    fn moving(&mut self, ends: Option<(&Path, &Path)>) {
        (**self).moving(ends);
    }

    fn note_moved(&mut self, from: &Path, to: &Path) {
        (**self).note_moved(from, to);
    }

    fn record_move(&mut self, from: &Path, to: &Path) {
        (**self).record_move(from, to);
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

    fn erase_field(&mut self, path: &Path, field: &str) {
        if self.has_field(path, field) {
            Arc::make_mut(self).erase_field(path, field);
        }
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
    /// The specs created and erased within the overlay, which leave no
    /// patch, keyed by path.
    transient: PathMap<Transient>,
    /// The root of the subtree a namespace move is installing, whose specs
    /// it creates as moved ([`AbstractData::install`]).
    installing: Option<Path>,
    /// The root of the subtree a namespace move is erasing, the specs it
    /// takes to their new path ([`AbstractData::uproot`]).
    uprooting: Option<Path>,
    /// The namespace moves the overlay made, in order
    /// ([`AbstractData::record_move`]).
    moves: Vec<(Path, Path)>,
    /// What became of the property at each path a rename in place or a
    /// re-create touched, keyed by path; see [`Life`].
    lives: PathMap<Life>,
    /// The record of the prim or variant the edit erased at each path where it
    /// created one since, which C++ `SdfChangeList` keeps on the removal's own
    /// entry (`DidAddPrim`), and a rename of a new prim leaves at the path
    /// (`DidChangePrimName`).
    occupants: PathMap<Transient>,
    /// Whether a namespace move is under way ([`AbstractData::moving`]).
    relocating: bool,
    /// The rename in place of a property under way
    /// ([`AbstractData::moving`]).
    pending: Option<PendingRename>,
}

/// The lifetimes of the properties a [`CowData`] overlay renamed in place or
/// created again at one path, which C++ `SdfChangeList` keeps as separate
/// entries: a rename carries the renamed property's entry to its new name
/// (`DidChangePropertyName`), and leaves the removal of another lifetime at
/// the path where it was.
#[derive(Debug, Default)]
pub(crate) struct Life {
    /// The property at the path is one the base held, reached by renames
    /// in place alone.
    pub(crate) base: bool,
    /// The property at the path arrived by a rename in place (C++ sets the
    /// entry's `oldPath`).
    pub(crate) renamed: bool,
    /// A property the edit removed at the path, and did not take away by a
    /// rename, stays on record beside the one there now.
    pub(crate) genuine: bool,
    /// What the last property to leave the path left of its entry there,
    /// while no property holds it: nothing when a rename in place carried
    /// the entry away ([`Away`](sdf::Rename::Away)), or an empty one
    /// ([`Marker`](sdf::Rename::Marker)). `None` once a property was removed
    /// there, which C++ reports.
    pub(crate) left: Option<sdf::Rename>,
    /// The writes of the properties whose lifetimes ended at the path,
    /// apart from those of the one there now, which a rename carries away.
    pub(crate) prior: HashSet<String>,
}
/// The rename in place of a property under way: its old path, its new one,
/// and what the property at the old path brings.
#[derive(Debug)]
struct PendingRename {
    from: Path,
    to: Path,
    /// The property is one the base held, reached by renames alone.
    base: bool,
    /// The rename created the property at its new name.
    arrived: bool,
    /// The writes the property's lifetime made, and the shape flags they
    /// raised, which the rename carries to its new path.
    departing: Option<(HashSet<String>, sdf::ChangeFlags)>,
    /// The specs beneath the property the overlay created and the rename's
    /// removal erased, which go with the property, but for one that took the
    /// record of a spec erased there before.
    beneath: Vec<Path>,
}

/// A spec a [`CowData`] overlay created and erased again, which the change
/// list reports as C++ `SdfChangeList` keeps an entry for its add and one
/// for its removal.
#[derive(Debug, Default)]
pub(crate) struct Transient {
    /// The add and removal flags of the spec, with the shape flags its
    /// writes raised.
    pub(crate) flags: sdf::ChangeFlags,
    /// Every field a write changed, and every field the spec held but the
    /// `specifier` a prim's create stamped, unless a namespace move
    /// installed the spec with them.
    pub(crate) changed: HashSet<String>,
    /// Whether a namespace move erased the spec, taking it to its new path
    /// ([`AbstractData::uproot`]).
    pub(crate) carried: bool,
}

impl Transient {
    /// Adds `other`, a record made at the same path, to this one.
    fn absorb(&mut self, other: Transient) {
        self.flags |= other.flags;
        self.changed.extend(other.changed);
        self.carried |= other.carried;
    }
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
        /// Fields a write this transaction changed from the value the spec
        /// held, or an erase removed, whatever they end holding, as
        /// [`Edited`](Patch::Edited) records them, those of a spec the
        /// create replaced among them. A prim or property holds its own writes
        /// alone: the overlay keeps those of a spec the create replaced apart,
        /// since a rename of the new one leaves them at the path.
        changed: HashSet<String>,
        /// How the change list weighs the removal of the base spec the
        /// create replaces, where it took the place of a tombstone.
        removal: Option<sdf::Removal>,
        /// The shape flags writes to the spec raised as they were staged
        /// ([`sdf::ChangeFlags::CHANGE_VARIANT_SETS`]), which the values
        /// they leave cannot tell, with the add and removal of a spec the
        /// overlay created and erased at the path before.
        raised: sdf::ChangeFlags,
        /// Whether a namespace move installed the spec
        /// ([`AbstractData::install`]): its fields came with it, and only
        /// those in `changed` were written.
        moved: bool,
        /// Whether the create took the record of a spec the overlay erased at
        /// the path before, whose writes `changed` holds, or for a prim or a
        /// property the overlay keeps apart.
        inherited: bool,
    },
    /// A pre-existing base spec erased in the overlay.
    Tombstone {
        /// Fields a write changed before the erase, as the patch it replaced
        /// recorded them.
        changed: HashSet<String>,
        /// How the change list weighs the removal.
        removal: sdf::Removal,
        /// The shape flags writes raised before the erase, as the patch it
        /// replaced recorded them.
        raised: sdf::ChangeFlags,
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
        /// first write of a field is compared with the base once, at commit
        /// ([`ChangeList::from_overlay`](super::ChangeList::from_overlay)).
        changed: HashSet<String>,
        /// The `primChildren` and `propertyChildren` lists a write this
        /// transaction permuted, the same names in another order, as their
        /// reorder flags: C++ raises a reorder for each such write, whatever
        /// the list ends holding.
        reordered: sdf::ChangeFlags,
        /// The shape flags writes to the spec raised as they were staged, as
        /// [`Created`](Patch::Created) records them.
        raised: sdf::ChangeFlags,
    },
}

impl Patch {
    /// The weight of the base spec's removal this patch carries: a
    /// tombstone's, or that of a create replacing one. An edit carries none.
    pub(crate) fn removal(&self) -> Option<sdf::Removal> {
        match self {
            Patch::Created { removal, .. } => *removal,
            Patch::Tombstone { removal, .. } => Some(*removal),
            Patch::Edited { .. } => None,
        }
    }

    /// The shape flags the writes this patch records raised, which a patch
    /// replacing it carries on.
    pub(super) fn raised(&self) -> sdf::ChangeFlags {
        match self {
            Patch::Created { raised, .. } | Patch::Tombstone { raised, .. } | Patch::Edited { raised, .. } => *raised,
        }
    }

    /// The reorder flags of the child lists an edit's writes permuted.
    fn reordered(&self) -> sdf::ChangeFlags {
        match self {
            Patch::Edited { reordered, .. } => *reordered,
            Patch::Created { .. } | Patch::Tombstone { .. } => sdf::ChangeFlags::empty(),
        }
    }

    /// The fields a write changed while this patch was staged over `base`'s
    /// spec at `path`, which a patch replacing it carries on. A first write
    /// over a base spec, whose change is otherwise found at commit, counts
    /// when it staged a value that reads otherwise than the base's
    /// ([`sdf::reads_alike`]); every field of a created spec was written into
    /// it, but one holding what the spec reads as without it, and those of a
    /// spec a namespace move installed, which came with it.
    fn into_changed<D: AbstractData + ?Sized>(self, base: &D, path: &Path) -> HashSet<String> {
        match self {
            Patch::Created {
                moved: false,
                spec,
                mut changed,
                ..
            } => {
                let ty = spec.ty;
                let written = spec
                    .fields
                    .into_iter()
                    .filter(|(field, value)| sdf::required_fallback(field, || Some(ty)).as_ref() != Some(value));
                changed.extend(written.map(|(field, _)| field));
                changed
            }
            Patch::Created { changed, .. } | Patch::Tombstone { changed, .. } => changed,
            Patch::Edited { set, mut changed, .. } => {
                let moved = set
                    .into_iter()
                    .filter(|(field, value)| match base.try_field(path, field) {
                        Ok(held) => {
                            let fallback = sdf::required_fallback(field, || base.spec_type(path));
                            !sdf::reads_alike(fallback.as_ref(), held.as_deref(), Some(value))
                        }
                        Err(_) => true,
                    });
                changed.extend(moved.map(|(field, _)| field));
                changed
            }
        }
    }

    /// A fresh field-level edit over a pre-existing base spec, with no staged
    /// field writes, the given erased fields, and the fields an erase changed.
    fn edited(erased: HashSet<String>, changed: HashSet<String>) -> Self {
        Patch::Edited {
            set: Vec::new(),
            changed,
            erased,
            reordered: sdf::ChangeFlags::empty(),
            raised: sdf::ChangeFlags::empty(),
        }
    }
}

impl Patch {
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
}

impl<T: AbstractData> CowData<T> {
    /// Wrap `base` with an empty overlay.
    pub fn new(base: T) -> Self {
        Self {
            base,
            overlay: PathMap::default(),
            transient: PathMap::default(),
            installing: None,
            uprooting: None,
            moves: Vec::new(),
            lives: PathMap::default(),
            occupants: PathMap::default(),
            relocating: false,
            pending: None,
        }
    }

    /// Whether the overlay holds no staged change, not even a spec it created
    /// and erased again.
    pub fn is_empty(&self) -> bool {
        self.overlay.is_empty() && self.transient.is_empty()
    }

    /// Flush every staged patch into `base` and clear the overlay. A
    /// [`Created`](Patch::Created) spec is recreated with its fields, an
    /// [`Edited`](Patch::Edited) spec replays its set and erased fields onto the
    /// base, and a [`Tombstone`](Patch::Tombstone) erases the base spec.
    /// A spec a namespace move installed is installed in the base as one
    /// ([`AbstractData::install`]). O(touched fields).
    pub fn commit(&mut self) {
        for (path, patch) in self.overlay.drain() {
            let raised = patch.raised();
            let reordered = patch.reordered();
            let (flags, changed) = match patch {
                Patch::Created {
                    spec,
                    removal,
                    mut changed,
                    moved,
                    inherited,
                    ..
                } => {
                    let life = match self.lives.is_empty() {
                        true => None,
                        false => self.lives.remove(&path),
                    };
                    // A spec a namespace move took from the path leaves the
                    // base its removal as the move's.
                    if let Some(removal) = removal {
                        let carried = !self.occupants.is_empty()
                            && self.occupants.get(&path).is_some_and(|occupant| occupant.carried);
                        if carried {
                            self.base.uproot(Some(&path));
                        }
                        self.base.erase_spec_as(&path, removal);
                        if carried {
                            self.base.uproot(None);
                        }
                    }
                    let structural = sdf::ChangeFlags::ADD | sdf::ChangeFlags::REMOVE;
                    let mut raised = raised;
                    // The specs erased at the path before the one there now
                    // reach the base ahead of it, as the add, removal and
                    // writes they were: the prim erased there and the
                    // properties whose lifetimes ended there, which C++ keeps
                    // on their own entry, or every write a spec of another
                    // kind took on.
                    if !self.occupants.is_empty()
                        && let Some(occupant) = self.occupants.remove(&path)
                    {
                        let flags = (raised & structural) | occupant.flags;
                        replay(&mut self.base, &path, Transient { flags, ..occupant });
                        raised -= structural;
                    }
                    let ended = match (life, inherited) {
                        (Some(life), _) => Some(life.prior),
                        (None, true) if spec.ty.is_prim_or_variant() => Some(HashSet::new()),
                        (None, true) if !matches!(spec.ty, SpecType::Attribute | SpecType::Relationship) => {
                            Some(mem::take(&mut changed))
                        }
                        _ => None,
                    };
                    if let Some(writes) = ended.filter(|writes| !writes.is_empty() || raised.intersects(structural)) {
                        self.base.note_writes(&path, raised & structural, writes);
                        raised -= structural;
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
                    (raised, changed)
                }
                Patch::Tombstone {
                    removal,
                    changed,
                    carried,
                    ..
                } => {
                    // The writes made to the spec reach the base ahead of its
                    // erase, in the same window, so the erase settles how the
                    // spec went.
                    if carried {
                        self.base.uproot(Some(&path));
                    }
                    if !raised.is_empty() || !changed.is_empty() {
                        self.base.note_writes(&path, raised, changed);
                    }
                    self.base.erase_spec_as(&path, removal);
                    if carried {
                        self.base.uproot(None);
                    }
                    continue;
                }
                Patch::Edited {
                    set, erased, changed, ..
                } => {
                    for (field, value) in set {
                        // A variant-set list the overlay only appended to is
                        // appended to in the base too, which reports the
                        // append as the overlay did.
                        let appends = !raised.contains(sdf::ChangeFlags::CHANGE_VARIANT_SETS)
                            && field == sdf::ChildrenKey::VariantSetChildren.as_str();
                        if !(appends && append_tail(&mut self.base, &path, &field, &value)) {
                            self.base.set_field(&path, &field, value);
                        }
                    }
                    for field in erased {
                        self.base.erase_field(&path, &field);
                    }
                    // The lists a write permuted reorder in the base too,
                    // whatever the writes left them holding.
                    (raised | reordered, changed)
                }
            };
            if !flags.is_empty() || !changed.is_empty() {
                self.base.note_writes(&path, flags, changed);
            }
        }
        // A spec created and erased reaches the base as the writes it saw.
        // A drain clears the map's whole capacity, so an empty one is left be.
        if !self.transient.is_empty() {
            for (path, transient) in self.transient.drain() {
                replay(&mut self.base, &path, transient);
            }
        }
        if !self.moves.is_empty() {
            for (from, to) in self.moves.drain(..) {
                self.base.record_move(&from, &to);
            }
        }
        // The base records its own lifetimes from the writes replayed into
        // it, which carry no rename.
        self.lives.clear();
        self.occupants.clear();
        self.installing = None;
        self.uprooting = None;
        self.relocating = false;
        self.pending = None;
    }

    /// Drop the staged patch, restoring the base view. Free — `base` was never
    /// written.
    pub fn rollback(&mut self) {
        self.overlay.clear();
        self.transient.clear();
        self.moves.clear();
        self.lives.clear();
        self.occupants.clear();
        self.installing = None;
        self.uprooting = None;
        self.relocating = false;
        self.pending = None;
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

    /// The specs the overlay created and erased again, keyed by path.
    pub(crate) fn transient(&self) -> &PathMap<Transient> {
        &self.transient
    }

    /// The namespace moves the overlay made, each a spec's old path and its
    /// new one, in order.
    pub(crate) fn moves(&self) -> &[(Path, Path)] {
        &self.moves
    }

    /// What became of the property at `path`, where a rename in place or a
    /// re-create touched it.
    pub(crate) fn life(&self, path: &Path) -> Option<&Life> {
        match self.lives.is_empty() {
            true => None,
            false => self.lives.get(path),
        }
    }

    /// The record of the prim or variant the edit erased at `path` before the
    /// one the overlay created there since.
    pub(crate) fn occupant(&self, path: &Path) -> Option<&Transient> {
        match self.occupants.is_empty() {
            true => None,
            false => self.occupants.get(path),
        }
    }

    /// Stores `record`, that of the prim or variant the edit erased at `path`,
    /// for the one a create makes there. Returns the flags the new spec keeps:
    /// the add and removal of a spec the overlay created and erased there.
    fn occupy(&mut self, path: &Path, record: Transient) -> sdf::ChangeFlags {
        let structural = record.flags & (sdf::ChangeFlags::ADD | sdf::ChangeFlags::REMOVE);
        if !record.changed.is_empty() || !record.flags.is_empty() || record.carried {
            self.occupants.entry(path.clone()).or_default().absorb(record);
        }
        structural
    }

    /// Folds the record of the spec erased at `path` before the one an erase
    /// there removes into `changed` and `raised`, that one's, but for the
    /// prim a namespace move takes away, whose rename carries its own writes
    /// alone ([`note_moved`](AbstractData::note_moved)).
    fn vacate(&mut self, path: &Path, changed: &mut HashSet<String>, raised: &mut sdf::ChangeFlags) {
        if self.occupants.is_empty() || (self.relocating && self.uprooting.as_ref() == Some(path)) {
            return;
        }
        if let Some(occupant) = self.occupants.remove(path) {
            changed.extend(occupant.changed);
            *raised |= occupant.flags;
        }
    }

    /// Puts back at `path` the record of the prim erased there before the
    /// one a namespace move took away: beside the removal the move left, or
    /// as the record of a prim the overlay created and erased.
    fn resettle(&mut self, path: &Path, occupant: Transient) {
        if let Some(Patch::Tombstone { changed, raised, .. }) = self.overlay.get_mut(path) {
            changed.extend(occupant.changed);
            *raised |= occupant.flags;
        } else {
            self.transient.entry(path.clone()).or_default().absorb(occupant);
        }
    }
    /// Whether the erase of the spec at `path` ends a property lifetime the
    /// overlay follows: one it recorded, or one a rename under way reaches.
    /// Any other property's erase removes it, as a prim's does.
    fn tracks(&self, path: &Path) -> bool {
        (!self.lives.is_empty() || self.pending.is_some()) && path.is_property()
    }

    /// Whether the rename under way creates `path`, its new name.
    fn arrives(&self, path: &Path) -> bool {
        self.pending.as_ref().is_some_and(|rename| rename.to == *path) && self.installs(path)
    }

    /// Whether the rename under way erases `path`, its old name.
    fn departs(&self, path: &Path) -> bool {
        self.pending.as_ref().is_some_and(|rename| rename.from == *path) && self.uproots(path)
    }

    /// Begins the lifetime of the property a create makes at `path`, after
    /// writes `prior` made there: those of the lifetimes that ended at the
    /// path, which a rename of the new property leaves there. `departed`
    /// tells whether the create absorbs the record of a spec the edit erased
    /// (`Some(true)`), replaces one the overlay holds (`Some(false)`), or
    /// neither. The new property starts with no writes of its own.
    // Out of line: a create that starts no recorded lifetime returns at
    // once, and the bookkeeping stays out of every `create_spec`.
    #[inline(never)]
    fn arrive(&mut self, path: &Path, mut prior: HashSet<String>, departed: Option<bool>) {
        // A first create, with no rename under way, starts a lifetime with
        // nothing to record.
        if departed.is_none() && self.pending.is_none() && self.lives.is_empty() {
            return;
        }
        let held = self.lives.remove(path);
        // A property removed at the path and not renamed away stays on
        // record beside the new one. A create over a base property with no
        // patch replaced it, which the erase of the new one finds from the
        // base, and only a rename's own create reads it here.
        let genuine = match departed {
            Some(true) => held.as_ref().is_none_or(|life| life.left.is_none()),
            Some(false) => true,
            None => self.arrives(path) && self.base.has_spec(path),
        };
        if let Some(held) = held {
            prior.extend(held.prior);
        }
        let arrives = self.arrives(path);
        let (base, renamed) = match self.pending.as_mut().filter(|_| arrives) {
            Some(rename) => {
                rename.arrived = true;
                (rename.base, true)
            }
            None => (false, false),
        };
        // A create that absorbs the record of an erase keeps what became of
        // the erased property, which the new one's erase reads.
        if genuine || base || renamed || departed == Some(true) || !prior.is_empty() {
            let life = Life {
                base,
                renamed,
                genuine,
                left: None,
                prior,
            };
            self.lives.insert(path.clone(), life);
        }
    }

    /// Ends the lifetime of the property at `path`, which the erase of its
    /// spec closes, holding `life` and having made `writes` raising
    /// `raised`. Returns the writes and flags that stay at the path, and
    /// what the property left of its entry there, for [`leave`](Self::leave).
    /// A rename in place takes the property's own writes to its new name;
    /// any other erase removes the property.
    fn depart(
        &mut self,
        path: &Path,
        life: Life,
        mut writes: HashSet<String>,
        raised: sdf::ChangeFlags,
    ) -> (HashSet<String>, sdf::ChangeFlags, Option<sdf::Rename>) {
        let rename = self.departs(path);
        let left = (rename && !life.genuine).then_some(match life.base || life.renamed {
            true => sdf::Rename::Away,
            false => sdf::Rename::Marker,
        });
        let structural = sdf::ChangeFlags::ADD | sdf::ChangeFlags::REMOVE;
        if !rename {
            writes.extend(life.prior);
            return (writes, raised, left);
        }
        if let Some(pending) = &mut self.pending {
            pending.departing = Some((writes, raised - structural));
        }
        (life.prior, raised & structural, left)
    }

    /// Records `left`, what a property leaving `path` left of its entry
    /// there ([`depart`](Self::depart)), once the erase staged its record.
    fn leave(&mut self, path: &Path, left: Option<sdf::Rename>) {
        if left.is_some() {
            let record = Life {
                left,
                ..Life::default()
            };
            self.lives.insert(path.clone(), record);
        }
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
        // Whether the create absorbs the record of a spec the edit erased,
        // and whether it takes on such a record, held by the patch it absorbs
        // or replaces.
        let (record, removal, departed, inherited) = match self.overlay.remove(&path) {
            Some(patch) => {
                let (removal, raised) = (patch.removal(), patch.raised());
                let departed = matches!(patch, Patch::Tombstone { .. });
                let inherited = matches!(patch, Patch::Tombstone { .. } | Patch::Created { inherited: true, .. });
                let carried = matches!(patch, Patch::Tombstone { carried: true, .. });
                let record = Transient {
                    changed: patch.into_changed(&self.base, &path),
                    flags: raised,
                    carried,
                };
                (record, removal, Some(departed), inherited)
            }
            // A spec created again carries on what its erased history raised
            // and changed.
            None => match self.transient.remove(&path) {
                Some(transient) => (transient, None, Some(true), true),
                None => (Transient::default(), None, None, false),
            },
        };
        let (changed, raised) = match ty {
            SpecType::Attribute | SpecType::Relationship => {
                let raised = record.flags;
                self.arrive(&path, record.changed, departed);
                (HashSet::new(), raised)
            }
            ty if ty.is_prim_or_variant() && inherited => (HashSet::new(), self.occupy(&path, record)),
            _ => (record.changed, record.flags),
        };
        let moved = self.installs(&path);
        self.overlay.insert(
            path,
            Patch::Created {
                spec: SpecData::new(ty),
                changed,
                removal,
                raised,
                moved,
                inherited,
            },
        );
    }

    fn erase_spec_as(&mut self, path: &Path, removal: sdf::Removal) {
        if !self.base.has_spec(path) {
            // A spec that never reached the base needs no tombstone; dropping the
            // staged entry restores the (absent) base view. What it went through
            // stays on record: its add, its removal weighed as the spec stands,
            // and every field it held or a write changed.
            let Some(Patch::Created {
                spec, moved, inherited, ..
            }) = self.overlay.get(path)
            else {
                return;
            };
            let (moved, inherited) = (*moved, *inherited);
            let flags = super::change::add_flag(spec) | super::change::remove_flag(self, path, spec.ty, removal);
            let patch = self.overlay.remove(path).expect("patch read above");
            let mut raised = patch.raised();
            let mut changed = patch.into_changed(&self.base, path);
            self.vacate(path, &mut changed, &mut raised);
            let mut left = None;
            if self.tracks(path) {
                let life = self.lives.remove(path).unwrap_or_default();
                (changed, raised, left) = self.depart(path, life, changed, raised);
            }
            self.note_writes(path, flags | raised, changed);
            self.leave(path, left);
            // The record reads as the last spec created there was made and
            // erased: the fields a move installed are not among its changes,
            // and a removal a move made went with the moved spec.
            // A spec a move installed whose removal reports no entry, beneath
            // a removal that is not inert, went with the moved spec too.
            let carried = self.uproots(path) || (moved && removal == sdf::Removal::Covered);
            if let Some(transient) = self.transient.get_mut(path) {
                transient.carried = carried;
            }
            if let Some(rename) = self.pending.as_mut()
                && !inherited
                && *path != rename.from
                && path.has_prefix(&rename.from)
            {
                rename.beneath.push(path.clone());
            }
            return;
        }
        // A variant the overlay created over the base's, which the erase
        // removes, came and went: its add and its removal, weighed as it
        // stands, stay on record beside the base variant's removal, as C++
        // `SdfChangeList::DidRemovePrim` keeps the removal of an added spec on
        // an entry of its own, which names the variant's owner. A namespace
        // move installed or took no such spec: C++ records the move instead.
        let came = match self.overlay.get(path) {
            // An erased spec is erased already.
            Some(Patch::Tombstone { .. }) => return,
            Some(Patch::Created { spec, moved: false, .. }) if spec.ty == SpecType::Variant && !self.uproots(path) => {
                super::change::add_flag(spec) | super::change::remove_flag(self, path, spec.ty, removal)
            }
            _ => sdf::ChangeFlags::empty(),
        };
        // Whether the overlay created the spec it erases, over the base's.
        let (changed, removal, raised, created) = match self.overlay.remove(path) {
            Some(patch) => {
                // A spec removed, recreated and removed again keeps the
                // greater weight of its removals. A create over the base spec
                // with no tombstone before it removed that spec too, weighed
                // alone, and a weight left to the commit is settled here to
                // compare.
                let held = match &patch {
                    Patch::Created { removal, .. } => Some(removal.unwrap_or_default()),
                    _ => patch.removal(),
                };
                let removal = held.map_or(removal, |held| {
                    self.settled(path, held).max(self.settled(path, removal))
                });
                // A reorder before the erase stands with it, as C++ keeps the
                // reorder on the removal's entry.
                let mut raised = patch.raised() | patch.reordered() | came;
                let created = matches!(patch, Patch::Created { .. });
                let mut changed = patch.into_changed(&self.base, path);
                // Only a prim or variant the overlay created holds the record
                // of one the edit erased at the path before it.
                self.vacate(path, &mut changed, &mut raised);
                (changed, removal, raised, created)
            }
            None => (HashSet::new(), removal, sdf::ChangeFlags::empty(), false),
        };
        // A property with no record is the base's own, or one a create made
        // over it with no patch before, which replaced it.
        let (changed, raised) = match self.tracks(path) {
            true => {
                let life = self.lives.remove(path).unwrap_or(Life {
                    base: !created,
                    genuine: created,
                    ..Life::default()
                });
                let (changed, raised, left) = self.depart(path, life, changed, raised);
                self.leave(path, left);
                (changed, raised)
            }
            false => (changed, raised),
        };
        let patch = Patch::Tombstone {
            changed,
            removal,
            raised,
            carried: self.uproots(path),
        };
        self.overlay.insert(path.clone(), patch);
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
        // A child-name list a write permutes raises a reorder whatever the list
        // ends holding, so its write reads the list it replaces, from the base
        // on a first write. Every other field is compared with the base only
        // at commit.
        //
        // TODO(perf): each write of a child-name list that does not only
        // append hashes both lists until one write permutes it; a batch
        // adding many children one at a time pays it per child.
        let reorder = super::change::children_flag(field);
        // A move placing the spec it installs among its siblings permutes
        // its owner's list as C++ renames a child in place, with no reorder.
        let permutes = sdf::is_ordered_children(field)
            && matches!(self.overlay.get(path), Some(Patch::Edited { reordered, .. }) if !reordered.contains(reorder))
            && self
                .installing
                .as_ref()
                .is_none_or(|root| root.parent().as_ref() != Some(path))
            && matches!(self.try_field(path, field), Ok(Some(held)) if super::change::permutes(field, &held, &value));
        // C++ reports each write that changes a prim's variant-set list.
        let flags = variant_set_flags(
            is_variant_sets(field) && !matches!(self.try_field(path, field), Ok(Some(held)) if *held == value),
        );
        let installing = &self.installing;
        match self.overlay.get_mut(path).expect("entry ensured above") {
            Patch::Created {
                spec,
                changed,
                raised,
                moved,
                ..
            } => {
                // A first write counts on a spec a move installed, whose
                // fields came with it, once the move has installed it, when
                // it changes what the field reads as. Another created spec
                // reports the fields it holds at commit.
                if !installing.as_ref().is_some_and(|root| path.has_prefix(root)) {
                    *raised |= flags;
                    // A created spec reorders by a write that permutes a
                    // list it holds.
                    if sdf::is_ordered_children(field)
                        && !raised.contains(reorder)
                        && installing
                            .as_ref()
                            .is_none_or(|root| root.parent().as_ref() != Some(path))
                        && spec
                            .get(field)
                            .is_some_and(|held| super::change::permutes(field, held, &value))
                    {
                        *raised |= reorder;
                    }
                    if !changed.contains(field) {
                        let writes = match spec.get(field) {
                            Some(held) => *held != value,
                            None => *moved && sdf::required_fallback(field, || Some(spec.ty)).as_ref() != Some(&value),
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
                reordered,
                raised,
            } => {
                *raised |= flags;
                if permutes {
                    *reordered |= reorder;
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
                reordered: sdf::ChangeFlags::empty(),
                raised: flags,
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
                moved,
                ..
            } => {
                if !installing {
                    *raised |= flags;
                    if !changed.contains(field) && (*moved || spec.contains(field)) {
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
        let staged = match self.overlay.get_mut(path) {
            Some(Patch::Created {
                spec, changed, raised, ..
            }) => spec.get_mut(field).map(|list| (list, changed, raised)),
            Some(Patch::Edited {
                set, changed, raised, ..
            }) => set
                .iter_mut()
                .find(|(f, _)| f == field)
                .map(|(_, list)| (list, changed, raised)),
            Some(Patch::Tombstone { .. }) => return Ok(()),
            None => None,
        };
        let Some((list, changed, raised)) = staged else {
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
        let left = remove_entry(list, at);
        if left.is_some() && !installing {
            changed.insert(field.to_owned());
            *raised |= variant_set_flags(is_variant_sets(field));
        }
        if left == Some(0) {
            self.erase_field(path, field);
        }
        Ok(())
    }

    fn erase_field(&mut self, path: &Path, field: &str) {
        // Whether the base holds the field decides if the erase must outlive as a
        // tombstone; read it before borrowing the overlay mutably.
        let base_has_field = self.base.has_field(path, field);
        let reported = is_variant_sets(field) && self.has_field(path, field) && !self.installs(path);
        self.erase_field_staged(path, field, base_has_field);
        if reported {
            self.note_writes(path, sdf::ChangeFlags::CHANGE_VARIANT_SETS, HashSet::new());
        }
    }

    fn install(&mut self, root: Option<&Path>) {
        self.installing = root.cloned();
    }

    fn uproot(&mut self, root: Option<&Path>) {
        self.uprooting = root.cloned();
    }

    fn record_move(&mut self, from: &Path, to: &Path) {
        self.moves.push((from.clone(), to.clone()));
    }

    /// Records the rename in place of a property under way, with whether the
    /// property is one the base held, reached by renames alone. Any other
    /// move adds at its new path and removes at its old one.
    fn moving(&mut self, ends: Option<(&Path, &Path)>) {
        self.relocating = ends.is_some();
        // A rename that failed after it created its new name leaves that name
        // a plain add.
        if let Some(rename) = self.pending.take().filter(|rename| rename.arrived)
            && let Some(life) = self.lives.get_mut(&rename.to)
        {
            life.base = false;
            life.renamed = false;
        }
        self.pending = ends
            .filter(|(from, to)| from.is_property() && from.parent() == to.parent())
            .map(|(from, to)| PendingRename {
                base: match self.overlay.get(from) {
                    Some(Patch::Created { .. }) => self.lives.get(from).is_some_and(|life| life.base),
                    Some(Patch::Tombstone { .. }) => false,
                    Some(Patch::Edited { .. }) | None => self.base.has_spec(from),
                },
                arrived: false,
                beneath: Vec::new(),
                from: from.clone(),
                to: to.clone(),
                departing: None,
            });
    }

    /// Carries a renamed spec's writes to its new name: the fields they
    /// changed and the flags they raised, its removal staying behind. The
    /// records of the specs beneath `from` the overlay created and erased
    /// are dropped, and that of a prim at `from`. A property's own record
    /// stays, with what its rename left of its entry there.
    fn note_moved(&mut self, from: &Path, to: &Path) {
        // A rename in place of a property under way renames in place.
        if let Some(rename) = self.pending.as_mut() {
            let departing = rename.departing.take();
            // The records of the specs the overlay created beneath the
            // property and the rename erased are dropped.
            for path in mem::take(&mut rename.beneath) {
                self.transient.remove(&path);
            }
            if let Some((changed, flags)) =
                departing.filter(|(changed, flags)| !changed.is_empty() || !flags.is_empty())
            {
                self.note_writes(to, flags, changed);
            }
            // The rename is done.
            self.pending = None;
            return;
        }
        // The prim erased at the old name before the one the move took away
        // keeps its record there.
        let occupant = self.occupants.remove(from);
        if from.parent() != to.parent() {
            if let Some(occupant) = occupant {
                self.resettle(from, occupant);
            }
            return;
        }
        let structural = sdf::ChangeFlags::ADD | sdf::ChangeFlags::REMOVE;
        let (changed, flags) = match self.overlay.get_mut(from) {
            Some(Patch::Tombstone { changed, raised, .. }) => {
                let flags = *raised - structural;
                *raised &= structural;
                (mem::take(changed), flags)
            }
            _ => match self.transient.remove(from) {
                Some(transient) => (transient.changed, transient.flags - structural),
                None => (HashSet::new(), sdf::ChangeFlags::empty()),
            },
        };
        // TODO: C++ moves the renamed prim's own entry alone, so a spec the
        // edit created or moved beneath it keeps its entry at its old path,
        // and a prim created and then renamed leaves an empty entry there:
        // the per-path lifetimes `Life` records for a property, extended to
        // a prim's rename.
        // Dropping these records loses both, which a composed notice folds
        // under the renamed spec's resync; keeping them needs the overlay to
        // tell a spec the move installed from one the edit made beneath it.
        if !self.transient.is_empty() {
            self.transient.retain(|path, _| !path.has_prefix(from));
        }
        if let Some(occupant) = occupant {
            self.resettle(from, occupant);
        }
        if !changed.is_empty() || !flags.is_empty() {
            self.note_writes(to, flags, changed);
        }
    }

    /// Raises `flags` on the patch staged at `path`, and counts `changed`
    /// among the fields its writes changed, which the change list reports
    /// at its commit. A base spec with no patch gets one: writes that put
    /// every field back stage nothing else. Writes to a spec neither holds,
    /// one created and erased again, go on its record.
    fn note_writes(&mut self, path: &Path, flags: sdf::ChangeFlags, changed: HashSet<String>) {
        // A removal a nested overlay hands on is no rename's: the property
        // it removed stays on record.
        if flags.intersects(sdf::ChangeFlags::REMOVE)
            && !self.lives.is_empty()
            && let Some(life) = self.lives.get_mut(path)
        {
            life.left = None;
        }
        let Some(patch) = self.overlay.get_mut(path) else {
            if self.base.has_spec(path) {
                self.overlay
                    .insert(path.clone(), Patch::edited(HashSet::new(), HashSet::new()));
                self.note_writes(path, flags, changed);
            } else {
                let carried = self.uproots(path);
                let transient = self.transient.entry(path.clone()).or_default();
                transient.flags |= flags;
                transient.changed.extend(changed);
                transient.carried = carried;
            }
            return;
        };
        let (Patch::Created {
            raised, changed: held, ..
        }
        | Patch::Edited {
            raised, changed: held, ..
        }
        | Patch::Tombstone {
            raised, changed: held, ..
        }) = patch;
        *raised |= flags;
        if held.is_empty() {
            *held = changed;
        } else {
            held.extend(changed);
        }
        // An edited spec settles the reorders its writes made at commit,
        // with the lists they permuted (`Patch::Edited::reordered`).
        if let Patch::Edited { raised, reordered, .. } = patch {
            let reorder = *raised & (sdf::ChangeFlags::REORDER_CHILDREN | sdf::ChangeFlags::REORDER_PROPERTIES);
            *reordered |= reorder;
            *raised -= reorder;
        }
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
                set, erased, changed, ..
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
                set.retain(|(f, _)| f != field);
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

/// Writes `record` into `base` at `path`, inside the uproot window of a
/// record a namespace move made ([`AbstractData::uproot`]), so the base
/// records it as the overlay did.
fn replay<T: AbstractData>(base: &mut T, path: &Path, record: Transient) {
    if record.carried {
        base.uproot(Some(path));
    }
    base.note_writes(path, record.flags, record.changed);
    if record.carried {
        base.uproot(None);
    }
}

/// Appends to `data`'s list `field` at `path` the names `value` holds past
/// it, where `value` extends that list. Returns whether it did.
fn append_tail(data: &mut impl AbstractData, path: &Path, field: &str, value: &Value) -> bool {
    let Value::TokenVec(names) = value else {
        return false;
    };
    let held = match data.try_field(path, field) {
        Ok(Some(held)) => match held.as_ref() {
            Value::TokenVec(held) if held.len() < names.len() && names.starts_with(held) => held.len(),
            _ => return false,
        },
        _ => return false,
    };
    names[held..].iter().all(|name| {
        data.push_child(path, field, sdf::ChildEntry::Name(name.clone()))
            .is_ok()
    })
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
