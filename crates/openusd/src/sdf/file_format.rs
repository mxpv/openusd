//! Pluggable per-format read/write seam (C++ `SdfFileFormat`).
//!
//! A [`FileFormat`] maps a concrete on-disk encoding (`usda` text, `usdc`
//! binary crate, `usdz` archive) to the shared [`AbstractData`] interface, so
//! [`Layer`](super::Layer) and the loader stay decoupled from any single
//! format. This module is the format abstraction (the trait); the registry that
//! holds the formats a stage reads — the built-in ones and any added with
//! [`add_format`](super::LayerRegistry::add_format) — and looks them up by
//! extension/content lives with [`LayerRegistry`](super::LayerRegistry)
//! (`find_by_extension` / `find_by_id`), mirroring C++
//! `SdfFileFormat::FindByExtension` / `FindById`.

use std::collections::BTreeMap;
use std::io::{self, Seek, Write};
use std::{error, fmt, mem};

use bitflags::bitflags;

use super::{AbstractData, DataError, LayerData, PathParseError, usdz};
use crate::{ar, tf};

/// Error returned by [`FileFormat::read`] and [`FileFormat::write`].
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum FormatError {
    /// Byte I/O against the asset failed (resolver open, read, seek, write).
    #[error(transparent)]
    Io(#[from] io::Error),

    /// The asset's bytes could not be decoded as this format. Transparent:
    /// Display and `source` are the boxed format error's own, so a rich decode
    /// diagnostic (e.g. a `usda` parse error's caret rendering) survives to
    /// the caller and stays downcastable. Boxed so `sdf` stays below the
    /// concrete formats and external [`FileFormat`] implementors can report
    /// their own decode errors.
    #[error(transparent)]
    Decode(Box<dyn error::Error + Send + Sync>),

    /// The data holds something this format cannot encode.
    #[error("cannot encode: {reason}")]
    Encode {
        /// What could not be encoded.
        reason: Box<str>,
    },

    /// Reading a field value out of the layer's data failed while serializing
    /// it (a lazy backend could not decode the authored value). Boxed, with
    /// [`Path`](Self::Path), to keep the enum small — the assertion below
    /// pins it, since this error rides the writers' per-element loops.
    #[error(transparent)]
    Data(Box<DataError>),

    /// A name in the data does not form a valid `sdf` path while walking the
    /// hierarchy for serialization.
    #[error(transparent)]
    Path(Box<PathParseError>),

    /// No registered format recognizes what the bytes begin with, so there is
    /// nothing to decode them with. Boxed, like the errors above, to keep the
    /// enum within the size the assertion below pins.
    #[error("no file format recognizes the content of {0}")]
    Unrecognized(Box<str>),

    /// A [`FileFormatArgs`] entry names a value the format does not take.
    #[error("invalid file format argument: {0}")]
    Argument(Box<str>),
}

const _: () = assert!(mem::size_of::<FormatError>() <= 24);

impl From<DataError> for FormatError {
    fn from(error: DataError) -> Self {
        Self::Data(Box::new(error))
    }
}

impl From<PathParseError> for FormatError {
    fn from(error: PathParseError) -> Self {
        Self::Path(Box::new(error))
    }
}

/// A `Display` implementation failed while formatting a value into text.
/// `fmt::Error` carries no detail, so the message is fixed.
impl From<fmt::Error> for FormatError {
    fn from(_: fmt::Error) -> Self {
        Self::Encode {
            reason: "formatting failed".into(),
        }
    }
}

bitflags! {
    /// The operations a [`FileFormat`] supports, mirroring C++ `SdfFileFormat`'s
    /// `supportsReading` / `supportsWriting` / `supportsEditing` plugInfo flags.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct FileFormatCaps: u8 {
        /// Can deserialize layer data via [`FileFormat::read`]
        /// (`SupportsReading`).
        const READ = 1 << 0;
        /// Can serialize layer data via [`FileFormat::write`]
        /// (`SupportsWriting`).
        const WRITE = 1 << 1;
        /// A layer backed by this format can be edited in place / used as an
        /// edit target (`SupportsEditing`).
        const EDIT = 1 << 2;
    }
}

impl FileFormatCaps {
    /// Whether [`READ`](Self::READ) is set.
    pub fn can_read(self) -> bool {
        self.contains(Self::READ)
    }

    /// Whether [`WRITE`](Self::WRITE) is set.
    pub fn can_write(self) -> bool {
        self.contains(Self::WRITE)
    }

    /// Whether [`EDIT`](Self::EDIT) is set.
    pub fn can_edit(self) -> bool {
        self.contains(Self::EDIT)
    }
}

/// A seekable write sink. `dyn Write + Seek` is not a legal trait object (both
/// are non-auto traits), so this supertrait gives [`FileFormat::write`] a
/// single object-safe sink type. The blanket impl covers every `Write + Seek`
/// type (`std::fs::File`, `Cursor<Vec<u8>>`, …).
pub trait WriteSeek: Write + Seek {}

impl<T: Write + Seek + ?Sized> WriteSeek for T {}

/// The arguments a layer is written with (C++
/// `SdfFileFormat::FileFormatArguments`): options keyed by name, which a
/// format reads to choose how it encodes the layer. A format ignores a key it
/// does not read.
pub type FileFormatArgs = BTreeMap<String, String>;

/// A scene-description file format: the read/write bridge between a concrete
/// encoding and [`AbstractData`].
///
/// `Sync` so a format can live in a `static`, as the built-in ones do. Format
/// objects are stateless; lookup hands out `&'static dyn FileFormat`, and
/// another crate adds one to a registry the same way
/// ([`LayerRegistry::add_format`](super::LayerRegistry::add_format)).
pub trait FileFormat: Sync {
    /// The format's stable identifier token (C++ `SdfFileFormat::GetFormatId`),
    /// e.g. `"usda"`.
    fn format_id(&self) -> tf::Token;

    /// File extensions this format claims, without the leading dot. The first
    /// is the canonical one.
    fn extensions(&self) -> &[&str];

    /// The operations this format supports (C++ `SdfFileFormat`'s
    /// `supportsReading`/`Writing`/`Editing` plugInfo flags). Defaults to all
    /// three; an asymmetric encoding (e.g. an import-only third-party format)
    /// overrides this to drop a flag.
    /// [`Layer::export`](super::Layer::export) rejects a format lacking
    /// [`WRITE`](FileFormatCaps::WRITE).
    fn caps(&self) -> FileFormatCaps {
        FileFormatCaps::all()
    }

    /// Whether a layer of this format is a package holding other assets (C++
    /// `SdfFileFormat::IsPackage`): it opens at its packaged root layer,
    /// and as a dependency it is carried whole. A format is one when it has
    /// a [`package_resolver`](Self::package_resolver).
    fn is_package(&self) -> bool {
        self.package_resolver().is_some()
    }

    /// Whether a reload leaves an anonymous layer of this format as it is
    /// (C++ `SdfFileFormat::ShouldSkipAnonymousReload`). Otherwise the reload
    /// empties it. Defaults to `true`.
    fn skip_anonymous_reload(&self) -> bool {
        true
    }

    /// Whether [`read`](Self::read) decodes the layer's own bytes and nothing
    /// else, so the bytes can be read on one thread and decoded on another.
    /// A format that reads other assets around its bytes, the documents a
    /// layer includes or the package it lies in, leaves this `false`, the
    /// default.
    fn reads_own_bytes(&self) -> bool {
        false
    }

    /// Whether decoding a layer of this format reads all of its bytes, as
    /// parsing text does, so the time it takes grows with the layer's size.
    /// A load with other layers to open does not wait for a large one. A
    /// format that reads on demand, as the crate format reads its values,
    /// leaves this `false`, the default.
    fn decodes_eagerly(&self) -> bool {
        false
    }

    /// Decode a layer's data from `bytes`, already read out of `source_name`.
    ///
    /// `source_name` is where the bytes came from, for diagnostics that quote a
    /// location: the resolved path for a layer read off disk, and whatever
    /// label a caller chooses for bytes that were never there.
    ///
    /// The bytes live as long as the layer because a decoder may keep
    /// reading them: the crate format indexes into the buffer in place,
    /// whether it is compiled into the program, owned, or shared with the
    /// asset it came from (see [`ar::AssetBuffer`]).
    fn read_bytes(&self, bytes: ar::AssetBuffer, source_name: &str) -> Result<LayerData, FormatError>;

    /// Read a layer's data from `resolved`, opening the asset (and any
    /// sibling assets) through `resolver`, under the context the layer is
    /// read under.
    ///
    /// A format that reads nothing but its own bytes needs only
    /// [`read_bytes`](Self::read_bytes); one that reaches for sibling assets
    /// overrides this, resolves them under the view's context, and lists
    /// those its data was built from in [`Read::dependencies`].
    fn read(&self, resolver: ar::ResolverView<'_>, resolved: &ar::ResolvedPath) -> Result<Read, FormatError> {
        let bytes = resolver.resolver.open_asset(resolved)?.into_buffer()?;
        Ok(self.read_bytes(bytes, &resolved.to_string())?.into())
    }

    /// Resolves the real path of the layer to open at `resolved` — the location
    /// it physically loads from and anchors its relative asset paths against
    /// (C++ `SdfLayer::GetRealPath`) — or `None` if this format cannot read it
    /// there.
    ///
    /// An ordinary layer loads from the location it resolved to. A package
    /// opens at its root layer, followed into a package nested as its root
    /// (`pkg.usdz` → `pkg.usdz[root.usd]`), so the package composes as an
    /// ordinary layer stack and the paths authored inside it anchor
    /// in-package. The default asks this format's
    /// [`package_resolver`](Self::package_resolver), then the reader
    /// `resolver` has for each nested level, for the
    /// [`root`](ar::PackageFiles::root) it lists. A package with no listing or
    /// no root, or a chain nested deeper than [`usdz::MAX_NESTING`], opens at
    /// the level reached, whose read reports the failure. Opening the asset
    /// goes through `resolver` so a host-provided byte source is honored.
    fn resolve_layer(&self, resolver: &dyn ar::Resolver, resolved: &ar::ResolvedPath) -> Option<ar::ResolvedPath> {
        let Some(mut reader) = self.package_resolver() else {
            return Some(resolved.clone());
        };
        let mut package = resolved.clone();
        for _ in 0..=usdz::MAX_NESTING {
            let Some(root) = reader.files(resolver, &package).and_then(|files| files.root) else {
                return Some(package);
            };
            let nested = ar::ResolvedPath::new(ar::join_package_relative_path(package.as_str(), &root));
            let Some(next) = resolver.package(nested.as_str()) else {
                return Some(nested);
            };
            (package, reader) = (nested, next);
        }
        Some(resolved.clone())
    }

    /// The reader of this format's packages, through which their assets are
    /// resolved, opened and listed (C++ `ArPackageResolver`, which a package
    /// format's plugin pairs with its `SdfFileFormat`), or `None` for a format
    /// that is no package. It serves the extensions the format claims.
    fn package_resolver(&self) -> Option<&'static dyn ar::PackageResolver> {
        None
    }

    /// Whether this format can read an asset whose leading bytes are `prefix`
    /// (C++ `SdfFileFormat::CanRead`), which tells the format of bytes that
    /// came with no extension. The default has no content signature; a format
    /// with one overrides it to match its magic.
    fn matches_content(&self, _prefix: &[u8]) -> bool {
        false
    }

    /// The format a layer of this one whose leading bytes are `prefix` is
    /// read and saved in, for a format standing for others (C++
    /// `SdfUsdFileFormat`, a `.usd` layer in the crate or text encoding), or
    /// `None` for a format that reads its layers itself, the default. A load
    /// that reads the layer's bytes before decoding them asks it, and the
    /// layer records the format named here as the one it was read in.
    fn delegate(&self, _prefix: &[u8]) -> Option<&'static dyn FileFormat> {
        None
    }

    /// Serialize `data` to `sink` in this format, under `args`.
    fn write(
        &self,
        data: &dyn AbstractData,
        sink: &mut dyn WriteSeek,
        args: &FileFormatArgs,
    ) -> Result<(), FormatError>;

    /// Serializes `data` into memory for a layer that rebinds to what it
    /// writes. A format whose data decodes from its bytes on demand builds
    /// that data from what its writer already knows, and no structural
    /// decode runs. The default serializes through [`write`](Self::write)
    /// and returns no data.
    fn write_bytes(&self, data: &dyn AbstractData, args: &FileFormatArgs) -> Result<Written, FormatError> {
        let mut sink = io::Cursor::new(Vec::new());
        self.write(data, &mut sink, args)?;
        Ok(Written {
            bytes: ar::SharedBuffer::new(sink.into_inner()),
            data: None,
        })
    }
}

/// What [`FileFormat::read`] reads of a layer.
pub struct Read {
    /// The layer's data.
    pub data: LayerData,
    /// The resolved paths of the assets other than the layer's own that its
    /// data was read from, such as the documents it includes (C++
    /// `SdfFileFormat::GetExternalAssetDependencies`). A
    /// [reload](super::Layer::reload) reads the layer again when one of them
    /// changed. The layers a layer composes, its sublayers, references and
    /// payloads, are not among them.
    pub dependencies: Vec<ar::ResolvedPath>,
}

impl From<LayerData> for Read {
    /// `data`, read from the layer's own asset alone.
    fn from(data: LayerData) -> Self {
        Self {
            data,
            dependencies: Vec::new(),
        }
    }
}

/// What [`FileFormat::write_bytes`] produces: the serialized bytes and, for
/// a format whose data decodes from its bytes on demand, that data over them.
pub struct Written {
    /// The layer, serialized.
    pub bytes: ar::SharedBuffer,
    /// Data reading from `bytes`, for a layer to rebind to; `None` when the
    /// format's data copies everything out of its bytes and a layer keeps
    /// the data it has.
    pub data: Option<LayerData>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ar::{DefaultResolver, Resolver};
    use crate::sdf::usda::UsdaFileFormat;
    use crate::sdf::usdc::UsdcFileFormat;
    use crate::sdf::usdz::UsdzFileFormat;
    use crate::sdf::{self, SpecType};
    use crate::vt;

    /// Build a one-prim layer's data for write/read round-tripping.
    fn sample_data() -> sdf::Data {
        let mut data = sdf::Data::new();
        let ps = data.create_spec(sdf::Path::abs_root(), SpecType::PseudoRoot);
        ps.add("primChildren", vt::Value::TokenVec(vec!["Foo".into()].into()));
        let foo = sdf::path("/Foo").unwrap();
        let sp = data.create_spec(foo, SpecType::Prim);
        sp.add("specifier", vt::Value::Specifier(sdf::Specifier::Def));
        sp.add("typeName", vt::Value::Token("Xform".into()));
        data
    }

    fn roundtrip(format: &dyn FileFormat, ext: &str) {
        let data = sample_data();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(format!("rt.{ext}"));

        let mut file = std::fs::File::create(&path).unwrap();
        format.write(&data, &mut file, &FileFormatArgs::new()).unwrap();
        drop(file);

        let resolver = DefaultResolver::new();
        let resolved = resolver
            .resolve(path.to_str().unwrap(), ar::ResolverContext::empty())
            .unwrap();
        let read = format
            .read(
                ar::ResolverView::new(&resolver, ar::ResolverContext::empty()),
                &resolved,
            )
            .unwrap()
            .data;

        let foo = sdf::path("/Foo").unwrap();
        assert_eq!(read.spec_type(&foo), Some(SpecType::Prim));
        assert_eq!(
            read.field(&foo, "typeName").unwrap().into_owned(),
            vt::Value::Token("Xform".into())
        );
    }

    #[test]
    fn roundtrip_usda() {
        roundtrip(&UsdaFileFormat, "usda");
    }

    #[test]
    fn roundtrip_usdc() {
        roundtrip(&UsdcFileFormat, "usdc");
    }

    #[test]
    fn roundtrip_usdz() {
        roundtrip(&UsdzFileFormat, "usdz");
    }
}
