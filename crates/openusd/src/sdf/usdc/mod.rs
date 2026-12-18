//! Binary file format (`usdc`) implementation.

use std::{borrow::Cow, fmt::Debug, fs, io, mem, path::Path, str};

use layout::{Type, ValueRep};

mod coding;
mod layout;
mod reader;
mod writer;

pub use layout::{Version, version};
pub use reader::CrateFile;
pub use writer::CrateWriter;

use crate::{ar, sdf, tf, vt};

/// USDC binary format magic bytes (`PXR-USDC`).
pub const MAGIC: &[u8] = b"PXR-USDC";

/// How deep a value may nest inside another (a dictionary in a dictionary, an
/// item of an unregistered list op) in a crate file this library reads or
/// writes. The reader refuses a deeper file: a long but acyclic chain over
/// file-controlled data cannot exhaust the stack, which each level of the
/// decoder takes a few kilobytes of in a release build and tens in a debug
/// build. The writer refuses deeper data: a layer it writes always reads
/// back.
pub const MAX_NESTING: usize = 32;

/// The fewest elements a compressed array holds (C++
/// `MinCompressedArraySize`). The writer stores a shorter integer array
/// uncompressed, and the reader takes a shorter array as stored
/// uncompressed whatever its compressed bit says, as the C++ reader does.
const MIN_COMPRESSED_ARRAY_SIZE: usize = 16;

/// Error reading crate data: [`CrateFile::open`], [`CrateData::open`], and the
/// value decoder.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum ReadError {
    /// The bytes violate the crate format (bad magic, an out-of-range index, a
    /// truncated or oversized section, invalid value-rep flags, …).
    #[error("corrupt crate data: {reason}")]
    Corrupt {
        /// The violated invariant.
        reason: Box<str>,
    },

    /// The bytes are well-formed but not supported (a newer file version, an
    /// unimplemented encoding).
    #[error("unsupported crate data: {reason}")]
    Unsupported {
        /// What is not supported.
        reason: Box<str>,
    },

    /// A token in the crate is not valid UTF-8.
    #[error("invalid UTF-8 in crate data")]
    Utf8(#[from] str::Utf8Error),

    /// A path decoded from the crate's PATHS section does not form a valid
    /// `sdf` path. Boxed to keep the enum small, like the assertion below
    /// pins: this error rides the innermost per-value decode loops.
    #[error("invalid path in crate data")]
    Path(#[source] Box<sdf::PathParseError>),

    /// An LZ4-compressed block failed to decompress.
    #[error("failed to decompress crate data")]
    Decompress(#[from] lz4_flex::block::DecompressError),

    /// Locates a failure within a named section or decode operation, keeping
    /// the underlying error as the source.
    #[error(transparent)]
    Context(Box<ReadContext>),
}

/// A failure located within a named section or decode operation
/// ([`ReadError::Context`]). Its own boxed type so the enum stays small — the
/// assertion below pins it, since this error rides the innermost per-value
/// decode loops.
#[derive(Debug, thiserror::Error)]
#[error("failed to read {context}")]
pub struct ReadContext {
    /// The section or operation being read.
    context: Cow<'static, str>,
    /// The underlying failure.
    #[source]
    source: ReadError,
}

const _: () = assert!(mem::size_of::<ReadError>() <= 24);

impl From<sdf::PathParseError> for ReadError {
    fn from(error: sdf::PathParseError) -> Self {
        Self::Path(Box::new(error))
    }
}

impl ReadError {
    /// Wraps a format-violation message.
    pub(crate) fn corrupt(reason: impl Into<Box<str>>) -> Self {
        Self::Corrupt { reason: reason.into() }
    }

    /// Wraps an unsupported-encoding message.
    pub(crate) fn unsupported(reason: impl Into<Box<str>>) -> Self {
        Self::Unsupported { reason: reason.into() }
    }

    /// Wraps this error with the section or operation being read.
    pub(crate) fn in_context(self, context: impl Into<Cow<'static, str>>) -> Self {
        Self::Context(Box::new(ReadContext {
            context: context.into(),
            source: self,
        }))
    }
}

/// Extension adding [`ReadError::in_context`] wrapping to `Result`.
pub(crate) trait ReadResultExt<T> {
    /// Wraps the error with the section or operation being read.
    fn ctx(self, context: impl Into<Cow<'static, str>>) -> Result<T, ReadError>;
}

impl<T, E: Into<ReadError>> ReadResultExt<T> for Result<T, E> {
    fn ctx(self, context: impl Into<Cow<'static, str>>) -> Result<T, ReadError> {
        self.map_err(|error| error.into().in_context(context))
    }
}

/// A spec's type plus where its fields live. The crate stores fields
/// deduplicated and shared across specs, so a spec read from the file keeps only
/// the start of its fieldset; the fields are resolved on demand from the compact
/// [`CrateFile`] arrays rather than expanded into a per-spec list. Fields
/// authored after load are layered in a small overlay, leaving the backend both
/// lazy and writable (C++ `Usd_CrateData` likewise keeps each field as either a
/// `ValueRep` into the crate or an in-memory `VtValue`).
#[derive(Debug)]
struct Spec {
    /// Specifies the type of an object.
    ty: sdf::SpecType,
    /// Start index into the file's `fieldsets` for the fields read from the
    /// crate, or `None` for a spec created in memory.
    fieldset: Option<usize>,
    /// Fields authored after load, layered over the crate fields in authored
    /// order. `Some` sets or overrides a field; `None` tombstones one so it
    /// reads as absent even when the crate holds it.
    authored: Vec<(String, Option<vt::Value>)>,
}

impl Spec {
    /// Returns the authored override for `field`: `Some(&Some(value))` when set,
    /// `Some(&None)` when tombstoned, `None` when the crate fields alone decide.
    fn authored(&self, field: &str) -> Option<&Option<vt::Value>> {
        self.authored.iter().find(|(k, _)| k == field).map(|(_, v)| v)
    }

    /// Sets the authored override for `field`, replacing any prior one.
    fn set_authored(&mut self, field: &str, value: Option<vt::Value>) {
        if let Some(slot) = self.authored.iter_mut().find(|(k, _)| k == field) {
            slot.1 = value;
        } else {
            self.authored.push((field.to_owned(), value));
        }
    }

    /// Drops any authored override for `field`, restoring authored order so a
    /// later set re-appends rather than reusing the old slot.
    fn remove_authored(&mut self, field: &str) {
        self.authored.retain(|(k, _)| k != field);
    }
}

/// High level interface to binary data.
pub struct CrateData {
    file: CrateFile,
    data: sdf::PathMap<Spec>,
}

impl CrateData {
    /// Read binary data from `bytes`, which the data keeps and decodes
    /// values from on demand.
    pub fn open(bytes: impl Into<ar::AssetBuffer>, safe: bool) -> Result<Self, ReadError> {
        Self::from_file(CrateFile::open(bytes)?, safe)
    }

    /// Data over `file`, whose specs are indexed by path; `safe` checks the
    /// file's tables against each other first, which a file read from bytes
    /// the library did not write needs.
    pub fn from_file(mut file: CrateFile, safe: bool) -> Result<Self, ReadError> {
        if safe {
            file.validate()?;
        }

        // Index each spec by its path, recording only its type and the start of
        // its fieldset. The fields themselves stay in the file's compact,
        // deduplicated arrays and are resolved on demand.
        let specs = mem::take(&mut file.specs);
        let mut data = sdf::PathMap::with_capacity_and_hasher(specs.len(), sdf::PathHasher::default());

        for spec in &specs {
            let path = file.paths[spec.path_index].clone();
            data.insert(
                path,
                Spec {
                    ty: spec.spec_type,
                    fieldset: Some(spec.fieldset_index),
                    authored: Vec::new(),
                },
            );
        }

        Ok(Self { file, data })
    }

    /// Reads the `timeSamples` field at `path` as far as a read of single
    /// samples needs: its sample times and where each value is.
    ///
    /// TODO(perf): every call decodes the field's times and reps and checks
    /// their order, so a read at a time costs a copy of both arrays, linear
    /// in the sample count. C++ decodes a field's times once and shares them
    /// (`CrateFile::TimeSamples`). The times and reps are independent per
    /// field, so decoding them once, at open or into what the caller keeps
    /// between reads, would leave a binary search per read.
    fn time_sample_reps(&self, path: &sdf::Path) -> Result<Samples, sdf::DataError> {
        let field = sdf::FieldKey::TimeSamples.as_str();
        let rep = match self.stored(path, field) {
            None => return Ok(Samples::Absent),
            Some(Stored::Authored(_)) => return Ok(Samples::Whole),
            Some(Stored::Crate(rep)) => rep,
        };
        if rep.ty().map_err(decode_error(path, field))? != Type::TimeSamples {
            return Ok(Samples::Whole);
        }
        let (times, reps) = self.file.time_samples(rep).map_err(decode_error(path, field))?;
        // A file a conforming writer produced orders its times; any other is
        // read whole, which orders it.
        if !times.is_sorted_by(|a, b| sdf::compare_sample_times(*a, *b).is_lt()) {
            return Ok(Samples::Whole);
        }
        Ok(Samples::Crate(times, reps))
    }

    /// Where the value of `field` at `path` is stored, or `None` if the field
    /// is not authored.
    fn stored(&self, path: &sdf::Path, field: &str) -> Option<Stored<'_>> {
        let spec = self.data.get(path)?;
        if let Some(authored) = spec.authored(field) {
            return authored.as_ref().map(Stored::Authored);
        }
        crate_fields(&self.file, spec.fieldset?)
            .find(|(name, _)| *name == field)
            .map(|(_, rep)| Stored::Crate(rep))
    }
}

/// The decoded specs are freed off the thread that drops the data, and the
/// file it was read from, a mapping of it included, closes here as the data
/// drops (C++ `Sdf_CrateDataImpl` closes its file and frees its data
/// asynchronously), so the file is free once the layer is.
impl Drop for CrateData {
    fn drop(&mut self) {
        tf::drop_async(&mut self.data);
    }
}

impl sdf::AbstractData for CrateData {
    #[inline]
    fn has_spec(&self, path: &sdf::Path) -> bool {
        self.data.contains_key(path)
    }

    fn has_field(&self, path: &sdf::Path, field: &str) -> bool {
        self.stored(path, field).is_some()
    }

    fn field_mask(&self, path: &sdf::Path, fields: &[&str]) -> u32 {
        let Some(spec) = self.data.get(path) else {
            return 0;
        };
        // One pass over the crate fieldset finds every listed name; an
        // authored override then decides its own field.
        let mut mask = match spec.fieldset {
            Some(start) => {
                let mut mask = 0;
                for (name, _) in crate_fields(&self.file, start) {
                    mask |= sdf::mask_of(fields, |field| field == name);
                }
                mask
            }
            None => 0,
        };
        for (bit, field) in fields.iter().take(32).enumerate() {
            match spec.authored(field) {
                Some(Some(_)) => mask |= 1 << bit,
                Some(None) => mask &= !(1 << bit),
                None => {}
            }
        }
        mask
    }

    #[inline]
    fn spec_type(&self, path: &sdf::Path) -> Option<sdf::SpecType> {
        self.data.get(path).map(|spec| spec.ty)
    }

    fn try_field(&self, path: &sdf::Path, field: &str) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
        let value = match self.stored(path, field) {
            None => return Ok(None),
            Some(Stored::Authored(value)) => Cow::Borrowed(value),
            Some(Stored::Crate(rep)) => Cow::Owned(self.file.value(rep).map_err(decode_error(path, field))?),
        };
        // A `payload` field holding one payload, authored or read from the
        // file, reads as a list op, as every C++ crate field read does.
        Ok(Some(match value {
            value if value.is_payload() && field == sdf::FieldKey::Payload.as_str() => {
                let payload = value.into_owned().try_as_payload().expect("a payload value");
                Cow::Owned(vt::Value::PayloadListOp(legacy_payload(payload)))
            }
            value => value,
        }))
    }

    fn sample_times(&self, path: &sdf::Path) -> Result<Vec<f64>, sdf::DataError> {
        match self.time_sample_reps(path)? {
            Samples::Absent => Ok(Vec::new()),
            Samples::Crate(times, _) => Ok(times),
            Samples::Whole => sdf::field_times(self, path),
        }
    }

    fn query_time_sample(&self, path: &sdf::Path, time: f64) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
        match self.time_sample_reps(path)? {
            Samples::Absent => Ok(None),
            Samples::Crate(times, reps) => {
                let Ok(i) = times.binary_search_by(|t| sdf::compare_sample_times(*t, time)) else {
                    return Ok(None);
                };
                let field = sdf::FieldKey::TimeSamples.as_str();
                let value = self.file.sample_value(reps[i]).map_err(decode_error(path, field))?;
                Ok(Some(Cow::Owned(value)))
            }
            Samples::Whole => sdf::field_sample(self, path, time),
        }
    }

    fn time_sample_kind(&self, path: &sdf::Path, time: f64) -> Result<Option<vt::ValueKind>, sdf::DataError> {
        match self.time_sample_reps(path)? {
            Samples::Absent => Ok(None),
            Samples::Crate(times, reps) => {
                let Ok(i) = times.binary_search_by(|t| sdf::compare_sample_times(*t, time)) else {
                    return Ok(None);
                };
                let field = sdf::FieldKey::TimeSamples.as_str();
                self.file.kind(reps[i]).map(Some).map_err(decode_error(path, field))
            }
            Samples::Whole => Ok(sdf::field_sample(self, path, time)?.map(|value| vt::ValueKind::from(value.as_ref()))),
        }
    }

    fn sample_kinds(&self, path: &sdf::Path) -> Result<Vec<vt::ValueKind>, sdf::DataError> {
        match self.time_sample_reps(path)? {
            Samples::Absent => Ok(Vec::new()),
            Samples::Crate(_, reps) => {
                let field = sdf::FieldKey::TimeSamples.as_str();
                reps.iter()
                    .map(|rep| self.file.kind(*rep).map_err(decode_error(path, field)))
                    .collect()
            }
            Samples::Whole => sdf::field_kinds(self, path),
        }
    }

    fn bracketing_samples(&self, path: &sdf::Path, time: f64) -> Result<Option<Cow<'_, vt::Value>>, sdf::DataError> {
        let field = sdf::FieldKey::TimeSamples.as_str();
        let (times, reps) = match self.time_sample_reps(path)? {
            Samples::Absent => return Ok(None),
            Samples::Crate(times, reps) => (times, reps),
            Samples::Whole => return self.try_field(path, field),
        };
        // A field of no samples is read whole, as the map it is.
        let Some((lower, upper)) = sdf::bracketing_indices(&times, time) else {
            return self.try_field(path, field);
        };
        let sample = |at: usize| {
            Ok((
                times[at],
                self.file.sample_value(reps[at]).map_err(decode_error(path, field))?,
            ))
        };
        // Both samples of a pair are decoded; C++ reads only the lower one
        // under held interpolation, a mode this read is not told.
        let mut samples = vec![sample(lower)?];
        if upper != lower {
            samples.push(sample(upper)?);
        }
        Ok(Some(Cow::Owned(vt::Value::TimeSamples(samples))))
    }

    fn field_kind(&self, path: &sdf::Path, field: &str) -> Result<Option<vt::ValueKind>, sdf::DataError> {
        let kind = match self.stored(path, field) {
            None => return Ok(None),
            Some(Stored::Authored(value)) => vt::ValueKind::from(value),
            Some(Stored::Crate(rep)) => self.file.kind(rep).map_err(decode_error(path, field))?,
        };
        // The kind a `payload` field's read gives (`try_field`).
        Ok(Some(match kind {
            vt::ValueKind::Payload if field == sdf::FieldKey::Payload.as_str() => vt::ValueKind::PayloadListOp,
            kind => kind,
        }))
    }

    fn list_fields(&self, path: &sdf::Path) -> Option<Vec<String>> {
        let spec = self.data.get(path)?;
        let mut names = Vec::new();
        if let Some(start) = spec.fieldset {
            for (name, _) in crate_fields(&self.file, start) {
                // A tombstoned crate field is skipped; an overridden one keeps
                // its crate position and is not duplicated by the overlay pass.
                if !matches!(spec.authored(name), Some(None)) {
                    names.push(name.to_owned());
                }
            }
        }
        for (field, value) in &spec.authored {
            if value.is_some() && !names.iter().any(|n| n == field) {
                names.push(field.clone());
            }
        }
        Some(names)
    }

    fn holds_only(&self, path: &sdf::Path, fields: &[&str]) -> bool {
        let Some(spec) = self.data.get(path) else {
            return true;
        };
        // A tombstoned crate field is held no longer.
        let crate_held = spec.fieldset.is_none_or(|start| {
            crate_fields(&self.file, start)
                .all(|(name, _)| fields.contains(&name) || matches!(spec.authored(name), Some(None)))
        });
        crate_held
            && spec
                .authored
                .iter()
                .all(|(field, value)| value.is_none() || fields.contains(&field.as_str()))
    }

    fn spec_paths(&self) -> Vec<sdf::Path> {
        let mut paths: Vec<sdf::Path> = self.data.keys().cloned().collect();
        paths.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        paths
    }

    fn create_spec(&mut self, path: sdf::Path, ty: sdf::SpecType) {
        self.data.insert(
            path,
            Spec {
                ty,
                fieldset: None,
                authored: Vec::new(),
            },
        );
    }

    fn erase_spec_as(&mut self, path: &sdf::Path, _removal: sdf::Removal) {
        self.data.remove(path);
    }

    fn set_field(&mut self, path: &sdf::Path, field: &str, value: vt::Value) {
        match self.data.get_mut(path) {
            Some(spec) => spec.set_authored(field, Some(value)),
            None => debug_assert!(false, "set_field on absent spec at {path}"),
        }
    }

    fn erase_field(&mut self, path: &sdf::Path, field: &str) {
        let Some(spec) = self.data.get_mut(path) else {
            return;
        };
        // A tombstone is only needed to mask a field the crate holds; for an
        // authored-only or absent field, dropping the overlay entry keeps erase
        // idempotent and lets a later set re-append in authored order.
        let masks_crate = spec
            .fieldset
            .is_some_and(|start| crate_fields(&self.file, start).any(|(name, _)| name == field));
        if masks_crate {
            spec.set_authored(field, None);
        } else {
            spec.remove_authored(field);
        }
    }
}

/// How a crate holds a spec's `timeSamples` field, for reading single samples.
enum Samples {
    /// No such field.
    Absent,
    /// The sample times, ordered, and the rep of each sample's value.
    Crate(Vec<f64>, Vec<ValueRep>),
    /// A field to read whole: authored in memory, holding something other
    /// than samples, or stored out of order.
    Whole,
}

/// Where [`CrateData`] keeps a field's value.
enum Stored<'a> {
    /// A value authored after load.
    Authored(&'a vt::Value),
    /// A value read from the crate on demand.
    Crate(ValueRep),
}

/// Walks a crate spec's fieldset from `start` to its terminator, yielding each
/// field's resolved name and value representation. Names borrow the shared token
/// table, so iterating makes no per-spec copy.
fn crate_fields(file: &CrateFile, start: usize) -> impl Iterator<Item = (&str, ValueRep)> {
    file.fieldsets
        .get(start..)
        .unwrap_or(&[])
        .iter()
        .map_while(|slot| *slot)
        .map(move |index| {
            let field = &file.fields[index];
            (field_name(file, field.token_index), field.value_rep)
        })
}

/// Resolves a crate token index to a field name, translating the crate's
/// internal property-children token to the Sdf `propertyChildren` key the rest
/// of the toolkit uses.
fn field_name(file: &CrateFile, token_index: usize) -> &str {
    let raw = file.tokens[token_index].as_str();
    if raw == CRATE_PROPERTY_CHILDREN {
        sdf::ChildrenKey::PropertyChildren.as_str()
    } else {
        raw
    }
}

/// Read `usdc` data from a file on disk.
pub fn read_file(path: impl AsRef<Path>) -> crate::Result<Box<dyn sdf::AbstractData>> {
    let path = path.as_ref();
    let bytes = fs::read(path)
        .map_err(|error| io::Error::new(error.kind(), format!("unable to open {}: {error}", path.display())))?;
    let data = CrateData::open(bytes, true)?;

    Ok(Box::new(data))
}

/// Binary crate format (`.usdc`) as an [`sdf::FileFormat`], wrapping
/// [`CrateData`] and [`CrateWriter`].
pub struct UsdcFileFormat;

impl sdf::FileFormat for UsdcFileFormat {
    fn format_id(&self) -> tf::Token {
        tf::Token::new("usdc")
    }

    fn extensions(&self) -> &[&str] {
        &["usdc"]
    }

    fn reads_own_bytes(&self) -> bool {
        true
    }

    fn read_bytes(&self, bytes: ar::AssetBuffer, _source_name: &str) -> Result<sdf::LayerData, sdf::FormatError> {
        // Validated: these bytes are a file the caller did not write, and the
        // decoder indexes into them on trust.
        let data = CrateData::open(bytes, true).map_err(|error| sdf::FormatError::Decode(Box::new(error)))?;
        Ok(Box::new(data))
    }

    fn matches_content(&self, prefix: &[u8]) -> bool {
        prefix.starts_with(MAGIC)
    }

    fn write(
        &self,
        data: &dyn sdf::AbstractData,
        mut sink: &mut dyn sdf::WriteSeek,
        _: &sdf::FileFormatArgs,
    ) -> Result<(), sdf::FormatError> {
        CrateWriter::write(data, &mut sink)
    }

    /// The data is built from the writer's own tables over the bytes it
    /// wrote. Nothing is decoded again.
    fn write_bytes(
        &self,
        data: &dyn sdf::AbstractData,
        _: &sdf::FileFormatArgs,
    ) -> Result<sdf::Written, sdf::FormatError> {
        let file = CrateWriter::write_file(data)?;
        let bytes = file.bytes().clone().into_shared();
        let data = CrateData::from_file(file, false).map_err(|error| sdf::FormatError::Decode(Box::new(error)))?;
        Ok(sdf::Written {
            bytes,
            data: Some(Box::new(data)),
        })
    }
}

/// The crate (binary) format names the property-children field "properties",
/// while the rest of the toolkit uses the Sdf token "propertyChildren". The
/// crate reader (`CrateData::open`) and writer translate between the two at that
/// boundary, matching the reference crate implementation.
const CRATE_PROPERTY_CHILDREN: &str = "properties";

/// The list op a `payload` field stored as one payload reads as. Crate files
/// older than payload list ops stored it so, and one with no asset path stood
/// for `payload = None`, the explicitly empty list (C++
/// `Sdf_CrateData::_ToPayloadListOpValue`).
fn legacy_payload(payload: sdf::Payload) -> sdf::PayloadListOp {
    match payload.asset_path.is_empty() {
        true => sdf::PayloadListOp::explicit([]),
        false => sdf::PayloadListOp::explicit([payload]),
    }
}

/// Reports a decode failure of `field` at `path`. The decoder's typed
/// `ReadError` is boxed as the `DataError`'s source: the box is the layering
/// seam that keeps `sdf` below this format.
fn decode_error(path: &sdf::Path, field: &str) -> impl FnOnce(ReadError) -> sdf::DataError {
    move |source| sdf::DataError::Decode {
        path: path.clone(),
        field: field.to_owned(),
        source: Box::new(source),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::Result;
    use crate::gf;
    use crate::sdf::{AbstractData, FileFormat};
    use crate::ts;

    /// Specs at every kind of path element, and a value listing such paths,
    /// read back as written: the path table stores each element's text as
    /// C++ `CrateFile` does.
    #[test]
    fn element_paths_round_trip() -> Result<()> {
        let specs = [
            ("/", sdf::SpecType::PseudoRoot),
            ("/A", sdf::SpecType::Prim),
            ("/A{v=s}", sdf::SpecType::Variant),
            ("/A{v=s}.x", sdf::SpecType::Attribute),
            ("/A.r", sdf::SpecType::Relationship),
            ("/A.r[/T.y]", sdf::SpecType::RelationshipTarget),
            ("/A.r[/T.y].w", sdf::SpecType::Attribute),
            ("/A.r[/T.y].w[../B.z]", sdf::SpecType::Connection),
            ("/A.x", sdf::SpecType::Attribute),
            ("/A.x.mapper[/T.y]", sdf::SpecType::Mapper),
            ("/A.x.mapper[/T.y].k", sdf::SpecType::MapperArg),
            ("/A.x.expression", sdf::SpecType::Expression),
            ("/A.mapper", sdf::SpecType::Relationship),
            ("/A.mapper[/T]", sdf::SpecType::RelationshipTarget),
        ];
        let mut layer = sdf::Data::new();
        for (spec, spec_type) in specs {
            layer.create_spec(sdf::path(spec)?, spec_type);
        }
        let listed = vt::Value::PathVec(vec![
            sdf::path("/A.r[/T.y].w")?,
            sdf::path("/A.x.mapper[/T.y].k")?,
            sdf::path("/A.r[/B.s[/C]]")?,
        ]);
        layer.set_field(&sdf::path("/A.x")?, "connectionPaths", listed.clone());
        let mut bytes = io::Cursor::new(Vec::new());
        CrateWriter::write(&layer, &mut bytes)?;
        let data = CrateData::open(bytes.into_inner(), true)?;
        assert_eq!(data.spec_paths(), layer.spec_paths());
        for (spec, spec_type) in specs {
            assert_eq!(data.spec_type(&sdf::path(spec)?), Some(spec_type), "{spec}");
        }
        let read = data.try_field(&sdf::path("/A.x")?, "connectionPaths")?;
        assert_eq!(read.as_deref(), Some(&listed));
        Ok(())
    }

    /// Paths C++ rejects and `Path::new` accepts, a dotted name after a
    /// property, a relational attribute or a mapper argument and a bracket
    /// after a target, read back as written.
    #[test]
    fn lenient_paths_round_trip() -> Result<()> {
        let mut layer = sdf::Data::new();
        layer.create_spec(sdf::Path::abs_root(), sdf::SpecType::PseudoRoot);
        layer.create_spec(sdf::path("/A.x")?, sdf::SpecType::Attribute);
        let listed = vt::Value::PathVec(
            [
                "/A.foo.bar",
                "/A.r[/T].foo.bar",
                "/A.x.mapper[/T].k.z",
                "/A.x[/T][/U]",
                "/A.r[/T].w[/U].x",
                "/A.foo.expression.bar",
            ]
            .into_iter()
            .map(sdf::path)
            .collect::<Result<Vec<_>, _>>()?,
        );
        layer.set_field(&sdf::path("/A.x")?, "connectionPaths", listed.clone());
        let mut bytes = io::Cursor::new(Vec::new());
        CrateWriter::write(&layer, &mut bytes)?;
        let data = CrateData::open(bytes.into_inner(), true)?;
        assert_eq!(
            data.try_field(&sdf::path("/A.x")?, "connectionPaths")?.as_deref(),
            Some(&listed)
        );
        Ok(())
    }

    /// A crate's samples read one by one agree with its field read whole, at
    /// every kind of time, and an edit made after load is read as authored.
    #[test]
    fn samples_one_by_one() -> Result<()> {
        let mut layer = sdf::Data::new();
        layer.create_spec(sdf::Path::abs_root(), sdf::SpecType::PseudoRoot);
        let (x, y) = (sdf::path("/A.x")?, sdf::path("/A.y")?);
        for p in [&x, &y] {
            layer.create_spec(p.clone(), sdf::SpecType::Attribute);
        }
        let samples = [0.0, 1.0, 2.5, 4.0].map(|t| (t, vt::Value::FloatVec(vec![t as f32; 3].into())));
        layer.set_field(&x, "timeSamples", vt::Value::TimeSamples(samples.to_vec()));
        layer.set_field(&y, "timeSamples", vt::Value::ValueBlock);
        let kinds = sdf::path("/A.kinds")?;
        layer.create_spec(kinds.clone(), sdf::SpecType::Attribute);
        let of_each_kind = vec![
            (0.0, vt::Value::ValueBlock),
            (1.0, vt::Value::Dictionary(vt::Dictionary::default())),
            (2.0, vt::Value::PathExpression(sdf::PathExpression::parse("/a"))),
            (3.0, vt::Value::String("/a".into())),
            (4.0, vt::Value::Token("/a".into())),
        ];
        layer.set_field(&kinds, "timeSamples", vt::Value::TimeSamples(of_each_kind));
        let mut bytes = io::Cursor::new(Vec::new());
        CrateWriter::write(&layer, &mut bytes)?;
        let mut data = CrateData::open(bytes.into_inner(), true)?;

        assert!(matches!(data.time_sample_reps(&x)?, Samples::Crate(..)));
        assert!(matches!(data.time_sample_reps(&y)?, Samples::Whole));
        let absent = sdf::path("/A.z")?;
        for time in [-1.0, 0.0, 1.0, 1.5, 2.5, 3.0, 4.0, 9.0] {
            for p in [&x, &y, &absent] {
                let whole = sdf::field_times(&data, p)?;
                assert_eq!(data.sample_times(p)?, whole, "{p}");
                assert_eq!(
                    data.bracketing_time_samples(p, time)?,
                    sdf::bracketing_time_samples(&whole, time),
                    "{p} at {time}"
                );
                let sample = sdf::field_sample(&data, p, time)?;
                assert_eq!(
                    data.time_sample_kind(p, time)?,
                    sample.as_deref().map(vt::ValueKind::from),
                    "{p} at {time}"
                );
                assert_eq!(data.query_time_sample(p, time)?, sample, "{p} at {time}");
            }
        }
        for p in [&x, &y, &absent] {
            let each: Vec<vt::ValueKind> = data
                .sample_times(p)?
                .into_iter()
                .filter_map(|time| data.time_sample_kind(p, time).transpose())
                .collect::<Result<_, _>>()?;
            assert_eq!(data.sample_kinds(p)?, each, "{p}");
        }
        assert_eq!(data.sample_kinds(&x)?, [vt::ValueKind::FloatVec; 4]);
        // A sample's kind read from its rep is the kind of the value decoded.
        for p in [&x, &kinds] {
            assert_eq!(data.sample_kinds(p)?, sdf::field_kinds(&data, p)?, "{p}");
        }
        assert_eq!(data.sample_kinds(&kinds)?.len(), 5);
        // A read at a time decodes the samples that bracket it and no others.
        for time in [-1.0, 0.0, 1.0, 1.5, 2.5, 3.0, 4.0, 9.0] {
            let (lower, upper) = data.bracketing_time_samples(&x, time)?.expect("x holds samples");
            let mut pair = vec![(lower, vt::Value::FloatVec(vec![lower as f32; 3].into()))];
            if upper != lower {
                pair.push((upper, vt::Value::FloatVec(vec![upper as f32; 3].into())));
            }
            assert_eq!(
                data.bracketing_samples(&x, time)?.as_deref(),
                Some(&vt::Value::TimeSamples(pair)),
                "at {time}"
            );
        }
        assert_eq!(
            data.bracketing_samples(&y, 1.0)?.as_deref(),
            Some(&vt::Value::ValueBlock)
        );
        assert_eq!(data.bracketing_samples(&absent, 1.0)?, None);
        for (p, count) in [(&x, 4), (&y, 0), (&absent, 0)] {
            assert_eq!(data.num_time_samples(p)?, count, "{p}");
        }
        assert_eq!(data.bracketing_time_samples(&x, 1.5)?, Some((1.0, 2.5)));
        assert_eq!(data.query_time_sample(&x, 2.5)?.as_deref(), Some(&samples[2].1));

        let edit = vt::Value::TimeSamples(vec![(7.0, vt::Value::FloatVec(vec![7.0].into()))]);
        data.set_field(&x, "timeSamples", edit);
        assert_eq!(data.bracketing_time_samples(&x, 1.5)?, Some((7.0, 7.0)));
        assert_eq!(
            data.query_time_sample(&x, 7.0)?.as_deref(),
            Some(&vt::Value::FloatVec(vec![7.0].into()))
        );
        Ok(())
    }

    /// Crate data can be shared across threads.
    #[test]
    fn crate_data_shared() {
        fn shared<T: Send + Sync>() {}
        shared::<CrateData>();
    }

    /// A crate layer read from an asset that shares its bytes decodes from
    /// those bytes and keeps a reference to them.
    #[test]
    fn shared_buffer_kept() -> Result<()> {
        let mut layer = sdf::Data::new();
        layer.create_spec(sdf::Path::abs_root(), sdf::SpecType::PseudoRoot);
        let mut bytes = io::Cursor::new(Vec::new());
        CrateWriter::write(&layer, &mut bytes)?;
        let bytes: Arc<[u8]> = bytes.into_inner().into();

        let resolver = ar::tests::TestResolver({
            let bytes = bytes.clone();
            move || -> io::Result<Box<dyn ar::Asset>> {
                Ok(Box::new(io::Cursor::new(ar::AssetBuffer::from(bytes.clone()))))
            }
        });
        let data = UsdcFileFormat
            .read(
                ar::ResolverView::new(&resolver, ar::ResolverContext::empty()),
                &ar::ResolvedPath::new("shared.usdc"),
            )?
            .data;
        assert!(data.has_spec(&sdf::Path::abs_root()));
        assert_eq!(Arc::strong_count(&bytes), 3);
        drop(data);
        assert_eq!(Arc::strong_count(&bytes), 2);
        Ok(())
    }

    /// `field_kind`, read from the stored types, gives the kind decoding
    /// gives, on every field of the fixtures.
    #[test]
    fn kinds_match_decoding() -> Result<()> {
        for name in [
            "fields",
            "sdf_types",
            "timesamples",
            "payload",
            "reference",
            "connection",
            "expressions",
            "ints",
            "int64",
            "integer_compressed_floats",
        ] {
            let data = read_file(format!("fixtures/{name}.usdc"))?;
            for path in data.spec_paths() {
                for field in data.list_fields(&path).unwrap_or_default() {
                    let value = data.field(&path, &field)?;
                    let kind = Some(vt::ValueKind::from(&*value));
                    assert_eq!(data.field_kind(&path, &field)?, kind, "{name} {path} {field}");
                }
            }
        }
        Ok(())
    }

    /// `field_kind` gives the kind decoding gives for a value of every kind
    /// the writer stores, arrays long enough to compress included, and every
    /// array is written aligned.
    #[test]
    fn kinds_of_every_type() -> Result<()> {
        fn many<T: Default + Clone>() -> Vec<T> {
            vec![T::default(); 20]
        }
        let values = vec![
            vt::Value::Bool(true),
            vt::Value::BoolVec(many().into()),
            vt::Value::Uchar(1),
            vt::Value::UcharVec(many().into()),
            // An odd-sized payload, then an integer array too short to compress.
            vt::Value::UcharVec(vec![1, 2, 3].into()),
            vt::Value::IntVec(vec![1, 2, 3].into()),
            vt::Value::Int(1),
            vt::Value::IntVec(many().into()),
            vt::Value::Uint(1),
            vt::Value::UintVec(many().into()),
            vt::Value::Int64(1),
            vt::Value::Int64Vec(many().into()),
            vt::Value::Uint64(1),
            vt::Value::Uint64Vec(many().into()),
            vt::Value::Half(Default::default()),
            vt::Value::HalfVec(many().into()),
            vt::Value::Float(1.5),
            vt::Value::FloatVec(many().into()),
            vt::Value::Double(1.5),
            vt::Value::DoubleVec(many().into()),
            vt::Value::String("s".into()),
            vt::Value::StringVec(vec!["a".into(), "b".into()].into()),
            vt::Value::Token("t".into()),
            vt::Value::TokenVec(vec!["a".into(), "b".into()].into()),
            vt::Value::AssetPath("a.usd".into()),
            vt::Value::AssetPathVec(vec!["a.usd".into(), "b.usd".into()].into()),
            vt::Value::Quath(Default::default()),
            vt::Value::Quatf(Default::default()),
            vt::Value::Quatd(Default::default()),
            vt::Value::QuathVec(many().into()),
            vt::Value::QuatfVec(many().into()),
            vt::Value::QuatdVec(many().into()),
            vt::Value::Vec2h(Default::default()),
            vt::Value::Vec2f(gf::vec2f(1.0, 2.0)),
            vt::Value::Vec2d(gf::vec2d(1.5, 2.5)),
            vt::Value::Vec2i(gf::vec2i(1, 2)),
            vt::Value::Vec2hVec(many().into()),
            vt::Value::Vec2fVec(many().into()),
            vt::Value::Vec2dVec(many().into()),
            vt::Value::Vec2iVec(many().into()),
            vt::Value::Vec3h(Default::default()),
            vt::Value::Vec3f(gf::vec3f(1.0, 2.0, 3.0)),
            vt::Value::Vec3d(gf::vec3d(1.5, 2.5, 3.5)),
            vt::Value::Vec3i(gf::vec3i(1, 2, 3)),
            vt::Value::Vec3hVec(many().into()),
            vt::Value::Vec3fVec(many().into()),
            vt::Value::Vec3dVec(many().into()),
            vt::Value::Vec3iVec(many().into()),
            vt::Value::Vec4h(Default::default()),
            vt::Value::Vec4f(Default::default()),
            vt::Value::Vec4d(Default::default()),
            vt::Value::Vec4i(Default::default()),
            vt::Value::Vec4hVec(many().into()),
            vt::Value::Vec4fVec(many().into()),
            vt::Value::Vec4dVec(many().into()),
            vt::Value::Vec4iVec(many().into()),
            vt::Value::Matrix2d(Default::default()),
            vt::Value::Matrix3d(Default::default()),
            vt::Value::Matrix4d(Default::default()),
            vt::Value::Matrix2dVec(many().into()),
            vt::Value::Matrix3dVec(many().into()),
            vt::Value::Matrix4dVec(many().into()),
            vt::Value::Specifier(sdf::Specifier::Over),
            vt::Value::Permission(sdf::Permission::Private),
            vt::Value::Variability(sdf::Variability::Uniform),
            vt::Value::Dictionary(Default::default()),
            vt::Value::TokenListOp(Default::default()),
            vt::Value::StringListOp(Default::default()),
            vt::Value::PathListOp(Default::default()),
            vt::Value::ReferenceListOp(Default::default()),
            vt::Value::IntListOp(Default::default()),
            vt::Value::Int64ListOp(Default::default()),
            vt::Value::UIntListOp(Default::default()),
            vt::Value::UInt64ListOp(Default::default()),
            vt::Value::PayloadListOp(Default::default()),
            vt::Value::Payload(Default::default()),
            vt::Value::PathVec(vec![sdf::Path::new("/a")?]),
            vt::Value::VariantSelectionMap(Default::default()),
            vt::Value::LayerOffsetVec(many()),
            vt::Value::ValueBlock,
            vt::Value::TimeCode(1.0.into()),
            vt::Value::TimeCodeVec(many().into()),
            vt::Value::Spline(Default::default()),
            vt::Value::PathExpression(sdf::PathExpression::parse("/a")),
            vt::Value::PathExpressionVec(vec![sdf::PathExpression::parse("/a")].into()),
            vt::Value::Relocates(vec![(sdf::Path::new("/a")?, sdf::Path::new("/b")?)]),
            vt::Value::UnregisteredValue("value".into()),
            vt::Value::UnregisteredDictionary(Default::default()),
            vt::Value::UnregisteredValueListOp(Default::default()),
            vt::Value::TimeSamples(vec![
                (1.0, vt::Value::AssetPath("a.usd".into())),
                (2.0, vt::Value::FloatVec(many().into())),
                (3.0, vt::Value::ValueBlock),
            ]),
        ];
        let path = sdf::Path::new("/a")?;
        let mut layer = sdf::Data::rooted();
        layer.create_spec(path.clone(), sdf::SpecType::Prim);
        for (index, value) in values.iter().enumerate() {
            layer.set_field(&path, &format!("field{index}"), value.clone());
        }
        let file = CrateWriter::write_file(&layer)?;
        // Each uncompressed array starts on an 8-byte boundary, as C++ writes
        // one. A reader of the mapped file can then read its elements in place.
        for rep in file.fields.iter().map(|field| field.value_rep) {
            if rep.is_array() && !rep.is_compressed() && !rep.is_inlined() && rep.payload() != 0 {
                assert_eq!(rep.payload() % 8, 0, "{rep:?}");
            }
        }
        let data = CrateData::open(file.bytes().clone(), true)?;
        for (index, written) in values.iter().enumerate() {
            let field = format!("field{index}");
            let value = data.field(&path, &field)?;
            assert_eq!(vt::ValueKind::from(&*value), vt::ValueKind::from(written), "{field}");
            assert_eq!(
                data.field_kind(&path, &field)?,
                Some(vt::ValueKind::from(&*value)),
                "{field}"
            );
        }
        Ok(())
    }

    /// An `int64[]` or `uint64[]` long enough to compress reads back when its
    /// deltas need more than 32 bits, each stored in 8 bytes as C++
    /// `Sdf_IntegerCompression64` stores it. The fixture is written by
    /// OpenUSD.
    #[test]
    fn int64_wide_deltas() -> Result<()> {
        // Each delta is above 2^32 and flips sign.
        let wide = |count: i64| -> Vec<i64> {
            (0..count)
                .map(|i| if i % 2 == 0 { (i << 32) + i } else { -(i << 32) - i })
                .collect()
        };
        let mut extremes = wide(16);
        extremes[3..7].copy_from_slice(&[i64::MIN, i64::MAX, i64::MIN, -1]);
        let mut values = Vec::new();
        for (name, ints) in [
            ("extremes", extremes),
            ("15", wide(15)),
            ("16", wide(16)),
            ("40", wide(40)),
        ] {
            let unsigned = ints.iter().map(|&i| i as u64).collect();
            values.push((format!("uint64_{name}"), vt::Value::Uint64Vec(unsigned)));
            values.push((format!("int64_{name}"), vt::Value::Int64Vec(ints.into())));
        }

        let fixture = read_file("fixtures/int64_wide_deltas.usdc")?;
        let path = sdf::path("/Prim")?;
        let mut layer = sdf::Data::rooted();
        layer.create_spec(path.clone(), sdf::SpecType::Prim);
        for (name, value) in &values {
            let read = fixture.field(&sdf::path(format!("/Prim.{name}"))?, "default")?;
            assert_eq!(&*read, value, "{name}");
            layer.set_field(&path, name, value.clone());
        }

        let file = CrateWriter::write_file(&layer)?;
        let data = CrateData::open(file.bytes().clone(), true)?;
        for (name, value) in &values {
            assert_eq!(&*data.field(&path, name)?, value, "{name}");
        }
        Ok(())
    }

    /// No value type holds a single path, so the writer refuses one.
    #[test]
    fn single_path_refused() -> Result<()> {
        let mut layer = sdf::Data::rooted();
        layer.set_field(&sdf::Path::abs_root(), "field", vt::Value::Path(sdf::Path::new("/a")?));
        let error = CrateWriter::write_file(&layer).expect_err("a single path is refused");
        assert!(matches!(error, sdf::FormatError::Encode { .. }), "{error}");
        Ok(())
    }

    /// A file is written as crate 0.8.0, raised to the version that introduced
    /// the newest value type it holds an element of, at any depth, as C++
    /// `CrateFile` writes a new file.
    #[test]
    fn minimum_writer_version() -> Result<()> {
        let written = |values: Vec<vt::Value>| -> Result<Version> {
            let mut layer = sdf::Data::rooted();
            for (index, value) in values.into_iter().enumerate() {
                layer.set_field(&sdf::Path::abs_root(), &format!("field{index}"), value);
            }
            Ok(CrateWriter::write_file(&layer)?.version())
        };
        let time_code = || vt::Value::TimeCode(sdf::TimeCode(5.0));
        let relocates = || -> Result<vt::Value> {
            Ok(vt::Value::Relocates(vec![(
                sdf::Path::new("/a")?,
                sdf::Path::new("/b")?,
            )]))
        };

        assert_eq!(written(vec![])?, version(0, 8, 0));
        assert_eq!(
            written(vec![vt::Value::Double(1.0), vt::Value::FloatVec(vec![1.0; 32].into())])?,
            version(0, 8, 0)
        );
        assert_eq!(written(vec![time_code()])?, version(0, 9, 0));
        assert_eq!(
            written(vec![vt::Value::TimeCodeVec(vec![sdf::TimeCode(1.0)].into())])?,
            version(0, 9, 0)
        );
        assert_eq!(
            written(vec![vt::Value::TimeSamples(vec![(0.0, time_code())])])?,
            version(0, 9, 0)
        );
        let nested = vt::Value::Dictionary(vt::Dictionary::from([("t".to_owned(), time_code())]));
        assert_eq!(written(vec![nested])?, version(0, 9, 0));
        assert_eq!(
            written(vec![vt::Value::PathExpression(sdf::PathExpression::parse("/a"))])?,
            version(0, 10, 0)
        );
        assert_eq!(written(vec![relocates()?])?, version(0, 11, 0));
        assert_eq!(written(vec![relocates()?, time_code()])?, version(0, 11, 0));

        // A spline, and one whose knot has a tangent algorithm.
        let mut spline = ts::Spline::new(ts::ValueType::Double);
        assert_eq!(written(vec![vt::Value::Spline(spline.clone())])?, version(0, 12, 0));
        let auto_ease = ts::Tangent {
            algorithm: ts::TangentAlgorithm::AutoEase,
            ..ts::Tangent::default()
        };
        let knot = ts::Knot {
            post_tangent: auto_ease,
            custom_data: vt::Dictionary::from([("note".to_owned(), vt::Value::Int(1))]),
            ..ts::Knot::new(1.0, 2.0)
        };
        spline.set_knot(knot).expect("a valid knot");
        assert_eq!(written(vec![vt::Value::Spline(spline.clone())])?, version(0, 13, 0));
        assert_eq!(
            written(vec![relocates()?, vt::Value::Spline(spline)])?,
            version(0, 13, 0)
        );
        assert_eq!(
            written(vec![
                vt::Value::TimeCodeVec(vec![].into()),
                vt::Value::PathExpressionVec(vec![].into()),
                vt::Value::Relocates(vec![]),
            ])?,
            version(0, 8, 0)
        );
        Ok(())
    }

    /// A path expression is written as a string index stored on the heap, as
    /// C++ `CrateFile` packs it: a C++ reader decodes an inlined one as empty.
    #[test]
    fn path_expression_heap() -> Result<()> {
        let mut layer = sdf::Data::rooted();
        let expr = vt::Value::PathExpression(sdf::PathExpression::parse("/World//*"));
        layer.set_field(&sdf::Path::abs_root(), "expr", expr.clone());
        let file = CrateWriter::write_file(&layer)?;
        let rep = file
            .fields
            .iter()
            .map(|field| field.value_rep)
            .find(|rep| matches!(rep.ty(), Ok(layout::Type::PathExpression)))
            .expect("a path expression field");
        assert!(!rep.is_inlined());
        assert_eq!(file.value(rep)?, expr);
        Ok(())
    }

    /// The file the writer returns reads as the file a reader opens from the
    /// same bytes: every spec, field and value agrees.
    #[test]
    fn write_file_matches_open() -> Result<()> {
        let source = read_file("fixtures/fields.usdc")?;
        let file = CrateWriter::write_file(source.as_ref())?;
        let bytes = file.bytes().clone();
        let built = CrateData::from_file(file, false)?;
        let opened = CrateData::open(bytes, true)?;
        let mut paths = built.spec_paths();
        paths.sort();
        let mut other = opened.spec_paths();
        other.sort();
        assert_eq!(paths, other);
        assert!(!paths.is_empty());
        for path in &paths {
            assert_eq!(built.spec_type(path), opened.spec_type(path), "{path}");
            let fields = built.list_fields(path).unwrap_or_default();
            assert_eq!(fields, opened.list_fields(path).unwrap_or_default(), "{path}");
            for field in &fields {
                assert_eq!(
                    built.try_field(path, field)?,
                    opened.try_field(path, field)?,
                    "{path} {field}"
                );
            }
        }
        Ok(())
    }

    /// A value nested `MAX_NESTING` deep writes and reads back; one level
    /// deeper is refused by the writer, as the reader would refuse it.
    #[test]
    fn nesting_limit() -> Result<()> {
        fn nested(depth: usize) -> vt::Value {
            let mut value = vt::Value::Int(1);
            for _ in 0..depth {
                value = vt::Value::Dictionary(vt::Dictionary::from([("inner".to_owned(), value)]));
            }
            value
        }
        let write = |depth| -> Result<Vec<u8>> {
            let mut layer = sdf::Data::new();
            layer
                .create_spec(sdf::Path::abs_root(), sdf::SpecType::PseudoRoot)
                .add("customData", nested(depth));
            let mut bytes = io::Cursor::new(Vec::new());
            CrateWriter::write(&layer, &mut bytes)?;
            Ok(bytes.into_inner())
        };

        let data = CrateData::open(write(MAX_NESTING)?, true)?;
        assert_eq!(
            data.try_field(&sdf::Path::abs_root(), "customData")?
                .expect("the field is authored")
                .into_owned(),
            nested(MAX_NESTING)
        );
        let error = write(MAX_NESTING + 1).expect_err("one level too deep");
        assert!(error.to_string().contains("nested more than"), "{error}");
        Ok(())
    }

    use crate::gf::f16;
    use std::path::Path;

    #[test]
    fn test_crate_hierarchy() -> Result<()> {
        let path = Path::new(concat!(
            env!("CARGO_WORKSPACE_DIR"),
            "vendor/usd-wg-assets/full_assets/ElephantWithMonochord/SoC-ElephantWithMonochord.usdc"
        ));
        if !path.exists() {
            eprintln!(
                "Skipping test_crate_hierarchy: fixture not available at {}",
                path.display()
            );
            return Ok(());
        }

        let data = read_file(path)?;

        let prim_children: Vec<_> = (data
            .field(&sdf::Path::abs_root(), "primChildren")?
            .into_owned()
            .try_as_token_vec()
            .unwrap())
        .into();
        assert_eq!(
            prim_children.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
            ["SoC_ElephantWithMonochord"]
        );

        let elephant: Vec<_> = (data
            .field(&sdf::path("/SoC_ElephantWithMonochord")?, "primChildren")?
            .into_owned()
            .try_as_token_vec()
            .unwrap())
        .into();

        assert_eq!(
            elephant.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
            ["Materials", "Object", "CharacterAudioSource"]
        );

        let materials: Vec<_> = (data
            .field(&sdf::path("/SoC_ElephantWithMonochord/Materials")?, "primChildren")?
            .into_owned()
            .try_as_token_vec()
            .unwrap())
        .into();

        assert_eq!(
            materials.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
            ["Elefant_Mat_68050", "Monochord_Mat_68062"]
        );

        Ok(())
    }

    #[test]
    fn test_read_custom_layer_data() {
        let data = read_file("fixtures/fields.usdc").unwrap();

        let custom_layer_data = data.field(&sdf::Path::abs_root(), "customLayerData").unwrap();

        // customLayerData = {
        //  string test = "Test string"
        // }
        let copyright = custom_layer_data
            .try_as_dictionary_ref()
            .unwrap()
            .get("test")
            .unwrap()
            .try_as_string_ref()
            .unwrap();

        assert_eq!(copyright, "Test string");
    }

    #[test]
    fn erase_then_reauthor_appends() {
        let mut data = read_file("fixtures/fields.usdc").unwrap();
        let path = sdf::path("/erase_order").unwrap();
        data.create_spec(path.clone(), sdf::SpecType::Prim);

        // Erasing an absent field is a no-op, and re-authoring a field appends
        // it in authored order rather than reusing an earlier slot.
        data.erase_field(&path, "alpha");
        data.set_field(&path, "beta", vt::Value::Token("b".into()));
        data.set_field(&path, "alpha", vt::Value::Token("a".into()));

        assert_eq!(data.list_fields(&path).unwrap(), ["beta", "alpha"]);
    }

    #[test]
    fn erase_masks_crate_field() {
        let mut data = read_file("fixtures/fields.usdc").unwrap();
        let root = sdf::Path::abs_root();
        assert!(data.has_field(&root, "customLayerData"));

        // A tombstone hides a field the crate holds.
        data.erase_field(&root, "customLayerData");
        assert!(!data.has_field(&root, "customLayerData"));
        assert!(data.try_field(&root, "customLayerData").unwrap().is_none());
    }

    /// The mask reads the crate's fields with their authored overrides: an
    /// erased crate field drops out and a newly set one counts. A name asked
    /// about twice sets both its bits.
    #[test]
    fn field_mask_overrides() {
        let mut data = read_file("fixtures/fields.usdc").unwrap();
        let root = sdf::Path::abs_root();
        let fields = ["missing", "customLayerData", "added", "customLayerData"];
        assert_eq!(
            data.field_mask(&root, &fields),
            0b1010,
            "a repeated name sets each of its bits"
        );

        data.erase_field(&root, "customLayerData");
        data.set_field(&root, "added", vt::Value::Token("a".into()));
        assert_eq!(data.field_mask(&root, &fields), 0b0100);
        assert_eq!(data.field_mask(&sdf::path("/nowhere").unwrap(), &fields), 0);
    }

    #[test]
    fn test_read_bool() -> Result<()> {
        let data = read_file("fixtures/fields.usdc")?;

        let single = data
            .field(&sdf::path("/World.flipNormals")?, "default")?
            .into_owned()
            .try_as_bool()
            .unwrap();

        assert!(single);

        let bool_array = data
            .field(&sdf::path("/World.boolArray")?, "default")?
            .into_owned()
            .try_as_bool_vec()
            .unwrap();

        assert_eq!(bool_array, vec![true, true, false, false, true, false]);

        Ok(())
    }

    #[test]
    fn test_read_chars() -> Result<()> {
        let data = read_file("fixtures/fields.usdc")?;

        let single_char = data
            .field(&sdf::path("/World.singleChar")?, "default")?
            .into_owned()
            .try_as_uchar()
            .unwrap();

        assert_eq!(single_char, 128);

        let char_array = data
            .field(&sdf::path("/World.chars")?, "default")?
            .into_owned()
            .try_as_uchar_vec()
            .unwrap();

        assert_eq!(char_array, vec![128, 129, 130, 131, 132, 133, 134, 135, 136, 137]);

        Ok(())
    }

    #[test]
    fn test_read_quat_floats() -> Result<()> {
        let data = read_file("fixtures/fields.usdc")?;

        let quat = data
            .field(&sdf::path("/World.quatfSingle")?, "default")?
            .into_owned()
            .try_as_quatf()
            .unwrap();

        // USDC bytes are `[x, y, z, w]` (Pixar GfQuat layout); the
        // reader reorders to `(w, x, y, z)` to match USDA convention.
        assert_eq!(quat, gf::quatf(1.4, 2.9, 8.5, 4.6));

        let quat = data
            .field(&sdf::path("/World.quatfArr")?, "default")?
            .into_owned()
            .try_as_quatf_vec()
            .unwrap();

        assert_eq!(
            quat,
            vec![
                gf::quatf(4.2, 3.5, 2.6, 3.6), // 1
                gf::quatf(2.4, 5.3, 6.3, 5.2), // 2
                gf::quatf(7.1, 4.3, 2.4, 6.4), // 3
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_quat_doubles() -> Result<()> {
        let data = read_file("fixtures/fields.usdc")?;

        let quat = data
            .field(&sdf::path("/World.quatdSingle")?, "default")?
            .into_owned()
            .try_as_quatd()
            .unwrap();

        // USDC bytes are `[x, y, z, w]`; reader returns `(w, x, y, z)`.
        assert_eq!(quat, gf::quatd(2.4, 5.3, 6.3, 5.2));

        let quat = data
            .field(&sdf::path("/World.quatdArr")?, "default")?
            .into_owned()
            .try_as_quatd_vec()
            .unwrap();

        assert_eq!(
            quat,
            vec![
                gf::quatd(4.2, 3.5, 2.6, 3.6), // 1
                gf::quatd(7.1, 4.3, 2.4, 6.4), // 2
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_quat_half() -> Result<()> {
        let data = read_file("fixtures/fields.usdc")?;

        let quat = data
            .field(&sdf::path("/World.quathSingle")?, "default")?
            .into_owned()
            .try_as_quath()
            .unwrap();

        // USDC bytes are `[x, y, z, w]`; reader returns `(w, x, y, z)`.
        assert_eq!(
            quat,
            gf::quath(
                f16::from_f32(3.5),
                f16::from_f32(4.6),
                f16::from_f32(2.5),
                f16::from_f32(7.6)
            )
        );

        let quat = data
            .field(&sdf::path("/World.quathArr")?, "default")?
            .into_owned()
            .try_as_quath_vec()
            .unwrap();

        assert_eq!(
            quat,
            vec![
                gf::quath(
                    f16::from_f32(4.7),
                    f16::from_f32(2.4),
                    f16::from_f32(7.8),
                    f16::from_f32(8.5)
                ), // 1
                gf::quath(
                    f16::from_f32(4.6),
                    f16::from_f32(6.7),
                    f16::from_f32(5.6),
                    f16::from_f32(5.3)
                ), // 2
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_sub_layers() -> Result<()> {
        let data = read_file("fixtures/expressions.usdc")?;

        let sub_layer_offsets = data
            .field(&sdf::path("/")?, "subLayerOffsets")?
            .into_owned()
            .try_as_layer_offset_vec()
            .unwrap()
            .into_iter()
            .next()
            .unwrap();

        assert_eq!(sub_layer_offsets.offset, 0.0);
        assert_eq!(sub_layer_offsets.scale, 1.0);

        let sub_layers = data
            .field(&sdf::path("/")?, "subLayers")?
            .into_owned()
            .try_as_string_vec()
            .unwrap();
        assert_eq!(sub_layers, vec!["`\"render_pass_${RENDER_PASS}.usd\"`"]);

        Ok(())
    }

    #[test]
    fn test_read_variant_selection() -> Result<()> {
        let data = read_file("fixtures/expressions.usdc")?;

        // prepend variantSets = "displayVariantSet"
        let variant_set_names = data
            .field(&sdf::path("/asset1")?, "variantSetNames")?
            .into_owned()
            .try_as_string_list_op()
            .unwrap();
        assert_eq!(variant_set_names.prepended_items(), ["displayVariantSet".to_string()]);

        let variant_selection = data
            .field(&sdf::path("/asset1")?, "variantSelection")?
            .into_owned()
            .try_as_variant_selection_map()
            .unwrap();

        assert_eq!(variant_selection.len(), 1);
        assert_eq!(
            variant_selection.get("displayVariantSet").unwrap(),
            "`${VARIANT_CHOICE}`"
        );

        Ok(())
    }

    #[test]
    fn test_read_connection() -> Result<()> {
        let data = read_file("fixtures/connection.usdc")?;

        let conn = data
            .field(&sdf::path("/boardMat/stReader.inputs:varname")?, "connectionPaths")?
            .into_owned()
            .try_as_path_list_op()
            .unwrap();

        assert!(conn.is_explicit());
        assert_eq!(
            conn.explicit_items(),
            [sdf::path("/TexModel/boardMat.inputs:frame:stPrimvarName")?]
        );

        let conn = data
            .field(&sdf::path("/boardMat.outputs:surface")?, "connectionPaths")?
            .into_owned()
            .try_as_path_list_op()
            .unwrap();

        assert!(conn.is_explicit());
        assert_eq!(
            conn.explicit_items(),
            [sdf::path("/TexModel/boardMat/PBRShader.outputs:surface")?]
        );

        Ok(())
    }

    #[test]
    fn test_read_reference() -> Result<()> {
        let data = read_file("fixtures/reference.usdc")?;

        let references = data
            .field(&sdf::path("/MarbleCollection/Marble_Red")?, "references")?
            .into_owned()
            .try_as_reference_list_op()
            .unwrap();

        assert!(references.appended_items().is_empty());
        assert!(references.deleted_items().is_empty());
        assert!(references.ordered_items().is_empty());

        assert!(references.is_explicit());
        assert_eq!(references.explicit_items().len(), 1);

        assert_eq!(references.explicit_items()[0].asset_path, "Marble.usd");
        assert_eq!(references.explicit_items()[0].prim_path, sdf::path("/Foo/Bar")?);

        Ok(())
    }

    /// A `payload` field holding one payload, written to the file or authored
    /// after load, reads as an explicit list op, and one with no asset path as
    /// the explicitly empty list, as C++ crate reads give `payload = None`.
    #[test]
    fn single_payload_reads_listed() -> Result<()> {
        let (external, internal) = (sdf::path("/External")?, sdf::path("/Internal")?);
        let mut layer = sdf::Data::new();
        layer.create_spec(sdf::Path::abs_root(), sdf::SpecType::PseudoRoot);
        let external_payload = sdf::Payload {
            asset_path: "a.usda".into(),
            ..Default::default()
        };
        for path in [&external, &internal] {
            layer.create_spec(path.clone(), sdf::SpecType::Prim);
        }
        layer.set_field(&external, "payload", vt::Value::Payload(external_payload.clone()));
        let mut bytes = io::Cursor::new(Vec::new());
        CrateWriter::write(&layer, &mut bytes)?;
        let mut data = CrateData::open(bytes.into_inner(), true)?;
        data.set_field(
            &internal,
            "payload",
            vt::Value::Payload(sdf::Payload {
                prim_path: sdf::path("/Target")?,
                ..Default::default()
            }),
        );
        let read = |path| -> Result<sdf::PayloadListOp> {
            Ok(data
                .field(path, "payload")?
                .into_owned()
                .try_as_payload_list_op()
                .expect("a list op"))
        };
        assert_eq!(read(&external)?, sdf::PayloadListOp::explicit([external_payload]));
        assert_eq!(read(&internal)?, sdf::PayloadListOp::explicit([]));
        for path in [&external, &internal] {
            assert_eq!(data.field_kind(path, "payload")?, Some(vt::ValueKind::PayloadListOp));
        }
        Ok(())
    }

    #[test]
    fn test_read_payload() -> Result<()> {
        let data = read_file("fixtures/payload.usdc")?;

        // A single payload reads as the explicit list holding it.
        let payloads = data
            .field(&sdf::path("/MySphere1")?, "payload")?
            .into_owned()
            .try_as_payload_list_op()
            .expect("a payload list op");
        assert!(payloads.is_explicit());
        let [payload] = payloads.explicit_items() else {
            panic!("one payload: {payloads:?}");
        };

        assert_eq!(payload.asset_path, "./payload.usda");
        assert_eq!(payload.prim_path, sdf::path("/MySphere")?);

        assert_eq!(payload.layer_offset, sdf::LayerOffset::IDENTITY);

        let payload_list_op = data
            .field(&sdf::path("/MySphere2")?, "payload")?
            .into_owned()
            .try_as_payload_list_op()
            .unwrap();

        assert!(!payload_list_op.is_explicit());

        assert!(payload_list_op.explicit_items().is_empty());
        assert!(payload_list_op.added_items().is_empty());
        assert!(payload_list_op.appended_items().is_empty());
        assert!(payload_list_op.deleted_items().is_empty());
        assert!(payload_list_op.ordered_items().is_empty());

        assert_eq!(payload_list_op.prepended_items().len(), 1);
        assert_eq!(payload_list_op.prepended_items()[0].asset_path, "./cube_payload.usda");
        assert_eq!(
            payload_list_op.prepended_items()[0].prim_path,
            sdf::path("/PayloadCube")?
        );

        Ok(())
    }

    #[test]
    fn test_read_doubles() -> Result<()> {
        let data = read_file("fixtures/floats.usdc")?;

        let single = data
            .field(&sdf::path("/PrimD.single")?, "default")?
            .into_owned()
            .try_as_double()
            .unwrap();
        assert_eq!(single, 4.3_f64);

        let array = data
            .field(&sdf::path("/PrimD.simple")?, "default")?
            .into_owned()
            .try_as_double_vec()
            .unwrap();
        assert_eq!(array, vec![0.5, 1.7, 2.4, 3.5, 4.9, 5.3, 6.2, 7.8, 8.6, 9.3]);

        let compressed = data
            .field(&sdf::path("/PrimD.copressed")?, "default")?
            .into_owned()
            .try_as_double_vec()
            .unwrap();
        assert_eq!(
            compressed,
            vec![
                0.5, 1.7, 2.4, 3.5, 4.9, 5.3, 6.2, 7.8, 8.6, 9.3, 5.3, 6.2, 7.8, 8.6, 9.3, 0.5, 1.7, 2.4, 3.5, 4.9,
                0.5, 1.7, 2.4, 3.5, 4.9, 5.3, 6.2, 7.8, 8.6, 9.3, 5.3, 6.2, 7.8, 8.6, 9.3, 0.5, 1.7, 2.4, 3.5, 4.9,
                0.5, 1.7, 2.4, 3.5, 4.9, 5.3, 6.2, 7.8, 8.6, 9.3, 5.3, 6.2, 7.8, 8.6, 9.3, 0.5, 1.7, 2.4, 3.5, 4.9,
                0.5, 1.7, 2.4, 3.5, 4.9, 5.3, 6.2, 7.8, 8.6, 9.3, 5.3, 6.2, 7.8, 8.6, 9.3, 0.5, 1.7, 2.4, 3.5, 4.9,
                0.5, 1.7, 2.4, 3.5, 4.9, 5.3, 6.2, 7.8, 8.6, 9.3, 5.3, 6.2, 7.8, 8.6, 9.3, 0.5, 1.7, 2.4, 3.5, 4.9,
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_floats() -> Result<()> {
        let data = read_file("fixtures/floats.usdc")?;

        let single = data
            .field(&sdf::path("/PrimF.single")?, "default")?
            .into_owned()
            .try_as_float()
            .unwrap();
        assert_eq!(single, 3.5);

        let array = data
            .field(&sdf::path("/PrimF.simple")?, "default")?
            .into_owned()
            .try_as_float_vec()
            .unwrap();
        assert_eq!(array, vec![9.1, 2.3, 6.4, 7.4, 3.6, 4.3, 5.3, 5.6, 8.7, 4.7]);

        let compressed = data
            .field(&sdf::path("/PrimF.copressed")?, "default")?
            .into_owned()
            .try_as_float_vec()
            .unwrap();

        assert_eq!(
            compressed,
            vec![
                9.1, 2.3, 6.4, 7.4, 3.6, 4.3, 5.3, 5.6, 8.7, 4.7, 4.7, 9.1, 2.3, 6.4, 7.4, 3.6, 4.3, 5.3, 5.6, 8.7,
                8.7, 4.7, 9.1, 2.3, 6.4, 7.4, 3.6, 4.3, 5.3, 5.6, 5.6, 8.7, 4.7, 9.1, 2.3, 6.4, 7.4, 3.6, 4.3, 5.3,
                5.3, 5.6, 8.7, 4.7, 9.1, 2.3, 6.4, 7.4, 3.6, 4.3,
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_integer_compressed_float_array() -> Result<()> {
        // OpenUSD serialises an all-integral float array with the `i` code:
        // its LZ4 payload still needs Usd_IntegerCompression decoding.
        let data = read_file("fixtures/integer_compressed_floats.usdc")?;
        let weights = data
            .field(&sdf::path("/IntegerCompressedFloats.weights")?, "default")?
            .into_owned()
            .try_as_float_vec()
            .unwrap();

        assert_eq!(
            weights,
            vec![
                1.0, 0.0, 1.0, 0.0, 0.0, 1.0, 0.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0,
            ]
        );
        Ok(())
    }

    #[test]
    fn test_read_halfs() -> Result<()> {
        let data = read_file("fixtures/floats.usdc")?;

        let single = data
            .field(&sdf::path("/PrimH.single")?, "default")?
            .into_owned()
            .try_as_half()
            .unwrap();

        assert_eq!(single, f16::from_f32(2.9));

        let array = data
            .field(&sdf::path("/PrimH.simple")?, "default")?
            .into_owned()
            .try_as_half_vec()
            .unwrap();

        assert_eq!(
            array,
            [4.3, 5.3, 5.6, 8.7, 4.7, 9.1, 2.3, 6.4, 7.4, 3.6]
                .into_iter()
                .map(f16::from_f32)
                .collect::<Vec<_>>()
        );

        let compressed = data
            .field(&sdf::path("/PrimH.copressed")?, "default")?
            .into_owned()
            .try_as_half_vec()
            .unwrap();

        assert_eq!(
            compressed,
            [
                4.3, 5.3, 5.6, 8.7, 4.7, 9.1, 2.3, 6.4, 7.4, 3.6, 3.6, 4.3, 5.3, 5.6, 8.7, 4.7, 9.1, 2.3, 6.4, 7.4,
                7.4, 3.6, 4.3, 5.3, 5.6, 8.7, 4.7, 9.1, 2.3, 6.4, 6.4, 7.4, 3.6, 4.3, 5.3, 5.6, 8.7, 4.7, 9.1, 2.3,
                2.3, 6.4, 7.4, 3.6, 4.3, 5.3, 5.6, 8.7, 4.7, 9.1,
            ]
            .into_iter()
            .map(f16::from_f32)
            .collect::<Vec<_>>()
        );

        Ok(())
    }

    #[test]
    fn test_read_time_series() -> Result<()> {
        let data = read_file("fixtures/timesamples.usdc")?;

        let samples = data
            .field(&sdf::path("/Prim.prop")?, "timeSamples")?
            .into_owned()
            .try_as_time_samples()
            .unwrap();
        assert_eq!(samples.len(), 2);

        let keys = samples.iter().map(|(d, _)| d).copied().collect::<Vec<_>>();
        assert_eq!(keys, vec![4.0, 5.0]);

        assert!(matches!(&samples[0].1, vt::Value::Double(x) if *x == 40.0_f64));
        assert!(matches!(samples[1].1, vt::Value::ValueBlock));

        Ok(())
    }

    /// OpenUSD inlines an `int64` that fits in 32 bits as an `int32`, so a
    /// negative one reads sign-extended. The fixture is written by OpenUSD.
    #[test]
    fn test_read_int64_inline() -> Result<()> {
        let data = read_file("fixtures/int64.usdc")?;

        for (name, expected) in [
            ("minus_one", -1),
            ("minus_five", -5),
            ("plus_five", 5),
            ("int32_min", i64::from(i32::MIN)),
            ("int32_max", i64::from(i32::MAX)),
            ("below_int32_min", i64::from(i32::MIN) - 1),
            ("above_int32_max", i64::from(i32::MAX) + 1),
        ] {
            let value = data
                .field(&sdf::path(format!("/Prim.{name}"))?, "default")?
                .into_owned()
                .try_as_int_64()
                .expect("an int64 default");
            assert_eq!(value, expected, "{name}");
        }

        let samples = data
            .field(&sdf::path("/Prim.animated")?, "timeSamples")?
            .into_owned()
            .try_as_time_samples()
            .expect("time samples");
        let values: Vec<vt::Value> = samples.into_iter().map(|(_, value)| value).collect();
        assert_eq!(values, vec![vt::Value::Int64(-5), vt::Value::Int64(5)]);

        Ok(())
    }

    /// OpenUSD writes an empty value array as a zero payload with no data, and
    /// `string[]`, `asset[]` and `pathExpression[]` arrays read it as empty.
    /// The fixture is written by OpenUSD.
    #[test]
    fn test_read_empty_string_arrays() -> Result<()> {
        let data = read_file("fixtures/empty_string_arrays.usdc")?;
        let field = |name: &str| -> Result<vt::Value> {
            Ok(data
                .field(&sdf::path(format!("/Prim.{name}"))?, "default")?
                .into_owned())
        };

        assert_eq!(field("empty_strings")?, vt::Value::StringVec(Vec::new().into()));
        assert_eq!(
            field("strings")?,
            vt::Value::StringVec(vec!["a".into(), "bc".into()].into())
        );
        assert_eq!(field("empty_assets")?, vt::Value::AssetPathVec(Vec::new().into()));
        assert_eq!(field("assets")?, vt::Value::AssetPathVec(vec!["x.png".into()].into()));
        assert_eq!(
            field("empty_expressions")?,
            vt::Value::PathExpressionVec(Vec::new().into())
        );
        assert_eq!(
            field("expressions")?,
            vt::Value::PathExpressionVec(vec![sdf::PathExpression::parse("/World/*")].into())
        );

        Ok(())
    }

    #[test]
    fn test_read_ints_i32() -> Result<()> {
        let data = read_file("fixtures/ints.usdc")?;

        assert_eq!(
            data.field(&sdf::path("/Prim32.single")?, "default")?
                .into_owned()
                .try_as_int()
                .unwrap(),
            12938
        );

        assert_eq!(
            data.field(&sdf::path("/Prim32.compressed")?, "default")?
                .into_owned()
                .try_as_int_vec()
                .unwrap(),
            vec![
                1, 2, 4, 5, -3, 4, 5, -2, 3, -0, 3, 2, 4, -2, 4, 1, 8, -1, 5, -5, 2, 6, -3, 4, 6, 3, -7, 2, -3, 3, 6,
                2, 6, 6, -4, 2, -4, 6, -2, 4
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_ints_i64() -> Result<()> {
        let data = read_file("fixtures/ints.usdc")?;

        assert_eq!(
            data.field(&sdf::path("/Prim64.single")?, "default")?
                .into_owned()
                .try_as_int_64()
                .unwrap(),
            1234567890
        );

        assert_eq!(
            data.field(&sdf::path("/Prim64.compressed")?, "default")?
                .into_owned()
                .try_as_int_64_vec()
                .unwrap(),
            vec![
                10, 23, 48, 45, -23, 43, 65, -23, 23, -10, 34, 23, 45, -12, 34, 16, 18, -12, 65, -65, 21, 67, -43, 34,
                36, 34, -67, 25, -23, 63, 65, 23, 65, 63, -54, 23, -44, 65, -62, 54
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_ints_u32() -> Result<()> {
        let data = read_file("fixtures/ints.usdc")?;

        assert_eq!(
            data.field(&sdf::path("/PrimU32.single")?, "default")?
                .into_owned()
                .try_as_uint()
                .unwrap(),
            80129
        );

        assert_eq!(
            data.field(&sdf::path("/PrimU32.compressed")?, "default")?
                .into_owned()
                .try_as_uint_vec()
                .unwrap(),
            vec![
                1, 2, 4, 5, 3, 4, 5, 2, 3, 0, 3, 2, 4, 2, 4, 1, 8, 1, 5, 5, 2, 6, 3, 4, 6, 3, 7, 2, 3, 3, 6, 2, 6, 6,
                4, 2, 4, 6, 2, 4
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_ints_u64() -> Result<()> {
        let data = read_file("fixtures/ints.usdc")?;

        assert_eq!(
            data.field(&sdf::path("/PrimU64.single")?, "default")?
                .into_owned()
                .try_as_uint_64()
                .unwrap(),
            432423654
        );

        assert_eq!(
            data.field(&sdf::path("/PrimU64.compressed")?, "default")?
                .into_owned()
                .try_as_uint_64_vec()
                .unwrap(),
            vec![
                34, 23, 45, 12, 34, 16, 18, 12, 65, 65, 10, 23, 48, 45, 23, 43, 65, 23, 23, 10, 65, 23, 65, 63, 54, 23,
                44, 65, 62, 54, 21, 67, 43, 34, 36, 34, 67, 25, 23, 63,
            ]
        );

        Ok(())
    }

    #[test]
    fn test_read_array_fields() -> Result<()> {
        let data = read_file("fixtures/fields.usdc")?;

        // defaultPrim = "World"
        let default_prim = data.field(&sdf::Path::abs_root(), "defaultPrim")?;
        assert_eq!(default_prim.try_as_token_ref().unwrap().as_str(), "World");

        // float4[] clippingPlanes = []
        let clipping_planes = data.field(&sdf::path("/World.clippingPlanes")?, "default")?;
        assert!(clipping_planes.into_owned().try_as_vec_4f_vec().unwrap().is_empty());

        // float2 clippingRange = (1, 10000000)
        let clipping_range = data.field(&sdf::path("/World.clippingRange")?, "default")?;
        assert_eq!(
            clipping_range.into_owned().try_as_vec_2f().unwrap(),
            gf::vec2f(1.0, 10000000.0)
        );

        // float3 diffuseColor = (0.18, 0.18, 0.18)
        let diffuse_color = data.field(&sdf::path("/World.diffuseColor")?, "default")?;
        assert_eq!(
            diffuse_color.into_owned().try_as_vec_3f().unwrap(),
            gf::vec3f(0.18, 0.18, 0.18)
        );

        // int[] faceVertexCounts = [1, 2, 3, 4, 5, 6]
        let face_vertex_counts = data.field(&sdf::path("/World.faceVertexCounts")?, "default")?;
        assert_eq!(
            &face_vertex_counts.into_owned().try_as_int_vec().unwrap(),
            &[1, 2, 3, 4, 5, 6]
        );

        // normal3f[] normals = [(0, 1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 0), (0, 0, 1), (1, 0, 0)]
        let normals = data.field(&sdf::path("/World.normals")?, "default")?;
        assert_eq!(
            normals.try_as_vec_3f_vec_ref().unwrap(),
            &[
                gf::vec3f(0.0, 1.0, 0.0),
                gf::vec3f(1.0, 0.0, 0.0),
                gf::vec3f(0.0, 1.0, 0.0),
                gf::vec3f(0.0, 0.0, 1.0),
                gf::vec3f(0.0, 1.0, 0.0),
                gf::vec3f(0.0, 0.0, 1.0),
                gf::vec3f(1.0, 0.0, 0.0),
            ]
        );

        // double3 xformOp:rotateXYZ = (0, 0, 0)
        let xform_op_rotate_xyz = data.field(&sdf::path("/World.xformOp:rotateXYZ")?, "default")?;
        assert_eq!(
            *xform_op_rotate_xyz.try_as_vec_3d_ref().unwrap(),
            gf::vec3d(0.0, 0.0, 0.0)
        );

        // double3 xformOp:scale = (1, 1, 1)
        let xform_op_scale = data.field(&sdf::path("/World.xformOp:scale")?, "default")?;
        assert_eq!(*xform_op_scale.try_as_vec_3d_ref().unwrap(), gf::vec3d(1.0, 1.0, 1.0));

        // double3 xformOp:translate = (0, 1, 0)
        let xform_op_translate = data.field(&sdf::path("/World.xformOp:translate")?, "default")?;
        assert_eq!(
            *xform_op_translate.try_as_vec_3d_ref().unwrap(),
            gf::vec3d(0.0, 1.0, 0.0)
        );

        Ok(())
    }

    #[test]
    fn test_read_time_code() -> Result<()> {
        let data = read_file("fixtures/sdf_types.usdc")?;

        let time_code = data
            .field(&sdf::path("/World.timeCodeValue")?, "default")?
            .into_owned()
            .try_as_time_code()
            .unwrap();
        assert_eq!(time_code, sdf::TimeCode(24.0));

        let time_code_array = data
            .field(&sdf::path("/World.timeCodeArray")?, "default")?
            .into_owned()
            .try_as_time_code_vec()
            .unwrap();
        assert_eq!(
            time_code_array,
            vec![sdf::TimeCode(1.0), sdf::TimeCode(12.0), sdf::TimeCode(24.0)]
        );

        Ok(())
    }

    #[test]
    fn test_read_target_paths() -> Result<()> {
        let data = read_file("fixtures/sdf_types.usdc")?;

        let targets = data
            .field(&sdf::path("/World.targets")?, "targetPaths")?
            .into_owned()
            .try_as_path_list_op()
            .unwrap();

        assert!(targets.is_explicit());
        assert_eq!(
            targets.explicit_items(),
            [sdf::path("/World/ChildA")?, sdf::path("/World/ChildB")?]
        );

        Ok(())
    }

    /// String arrays should have a readable default value.
    #[test]
    fn test_read_string_array_default() -> Result<()> {
        let data = read_file(concat!(
            env!("CARGO_WORKSPACE_DIR"),
            "vendor/core-spec-supplemental-release_dec2025/file_formats/tests/assets/binary/gen_string.usdc"
        ))?;

        let array = data
            .field(&sdf::path("/root.array")?, "default")?
            .into_owned()
            .try_as_string_vec()
            .unwrap();

        assert_eq!(array, vec!["Hello/World", "Good/Bye"]);

        Ok(())
    }

    /// `gf::Vec2h` single value should read half-floats, not raw integers.
    #[test]
    fn test_read_vec2h_single() -> Result<()> {
        let data = read_file(concat!(
            env!("CARGO_WORKSPACE_DIR"),
            "vendor/core-spec-supplemental-release_dec2025/file_formats/tests/assets/binary/gen_vec2h.usdc"
        ))?;

        let single = data
            .field(&sdf::path("/root.single")?, "default")?
            .into_owned()
            .try_as_vec_2h()
            .unwrap();

        #[allow(clippy::approx_constant)]
        let expected_x = f16::from_f32(3.14);
        assert_eq!(single[0], expected_x);
        assert_eq!(single[1], f16::from_f32(4.824));

        // Inlined value should also read correctly.
        let inlined = data
            .field(&sdf::path("/root.inlined")?, "default")?
            .into_owned()
            .try_as_vec_2h()
            .unwrap();

        assert_eq!(inlined[0], f16::from_f32(0.0));
        assert_eq!(inlined[1], f16::from_f32(1.0));

        Ok(())
    }
}
