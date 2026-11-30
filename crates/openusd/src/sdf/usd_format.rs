//! The `.usd` format, a layer in either native encoding.

use super::usda::UsdaFileFormat;
use super::usdc::UsdcFileFormat;
use super::{AbstractData, FileFormat, FileFormatArgs, FormatError, LayerData, WriteSeek, Written, layer_registry};
use crate::{ar, tf};

/// The `.usd` format (C++ `SdfUsdFileFormat`): a layer in either native
/// encoding, the binary crate or text, as its content tells.
///
/// Its layers are read and saved in the encoding their bytes are in, which
/// [`delegate`](FileFormat::delegate) names, so a text `.usd` stays text. A
/// layer written as a new `.usd` file is in the encoding its
/// [`FORMAT_ARG`](Self::FORMAT_ARG) argument names, `usda` or `usdc`, and
/// without one a crate, the default encoding of C++
/// `USD_DEFAULT_FILE_FORMAT`.
pub struct UsdFileFormat;

impl UsdFileFormat {
    /// The [`FileFormatArgs`] key naming the encoding a `.usd` layer is
    /// written in (C++ `SdfUsdFileFormatTokens->FormatArg`).
    pub const FORMAT_ARG: &str = "format";
}

/// The encodings a `.usd` layer may be in, in the order its content is
/// matched against them.
const ENCODINGS: [&dyn FileFormat; 2] = [&UsdcFileFormat, &UsdaFileFormat];

/// The encoding a new `.usd` layer is written in.
const DEFAULT: &dyn FileFormat = &UsdcFileFormat;

impl FileFormat for UsdFileFormat {
    fn format_id(&self) -> tf::Token {
        tf::Token::new("usd")
    }

    fn extensions(&self) -> &[&str] {
        &["usd"]
    }

    fn reads_own_bytes(&self) -> bool {
        true
    }

    /// Whether the layer may decode eagerly, which a text `.usd` does: the
    /// encoding is not known until its bytes are read.
    fn decodes_eagerly(&self) -> bool {
        true
    }

    fn delegate(&self, prefix: &[u8]) -> Option<&'static dyn FileFormat> {
        layer_registry::content_match(&ENCODINGS, prefix)
    }

    fn read_bytes(&self, bytes: ar::AssetBuffer, source_name: &str) -> Result<LayerData, FormatError> {
        layer_registry::read_bytes_in(&ENCODINGS, bytes, source_name).map(|(data, _)| data)
    }

    /// Whether either encoding claims `prefix` (C++ `SdfUsdFileFormat::CanRead`).
    fn matches_content(&self, prefix: &[u8]) -> bool {
        self.delegate(prefix).is_some()
    }

    fn write(
        &self,
        data: &dyn AbstractData,
        sink: &mut dyn WriteSeek,
        args: &FileFormatArgs,
    ) -> Result<(), FormatError> {
        encoding(args)?.write(data, sink, args)
    }

    fn write_bytes(&self, data: &dyn AbstractData, args: &FileFormatArgs) -> Result<Written, FormatError> {
        encoding(args)?.write_bytes(data, args)
    }
}

/// The encoding the [`FORMAT_ARG`](UsdFileFormat::FORMAT_ARG) entry of
/// `args` names (C++ `_GetFileFormatForArguments`), else the default. A value
/// naming neither encoding is [`FormatError::Argument`], where C++ reports a
/// coding error and writes the default.
fn encoding(args: &FileFormatArgs) -> Result<&'static dyn FileFormat, FormatError> {
    let Some(id) = args.get(UsdFileFormat::FORMAT_ARG) else {
        return Ok(DEFAULT);
    };
    layer_registry::by_id(&ENCODINGS, id)
        .ok_or_else(|| FormatError::Argument(format!("unknown .usd format '{id}'").into()))
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;
    use crate::sdf::{self, usda, usdc};

    #[test]
    fn delegate_by_content() {
        let crate_format = UsdFileFormat.delegate(usdc::MAGIC).expect("a crate is a usd layer");
        assert_eq!(crate_format.format_id(), "usdc");
        let text = UsdFileFormat.delegate(b"\n#usda 1.0\n").expect("text is a usd layer");
        assert_eq!(text.format_id(), "usda");
        assert!(UsdFileFormat.delegate(b"nothing claims this").is_none());
        assert!(UsdFileFormat.matches_content(usda::MAGIC));
    }

    #[test]
    fn unrecognized_refused() {
        let read = UsdFileFormat.read_bytes(b"nothing claims this".as_slice().into(), "mystery.usd");
        assert!(matches!(read, Err(FormatError::Unrecognized(_))));
    }

    #[test]
    fn writes_crate() -> crate::Result<()> {
        let written = UsdFileFormat.write_bytes(&sdf::Data::rooted(), &FileFormatArgs::new())?;
        assert!(written.bytes.starts_with(usdc::MAGIC));
        Ok(())
    }

    /// Arguments naming the `.usd` encoding `id`.
    fn format(id: &str) -> FileFormatArgs {
        FileFormatArgs::from([(UsdFileFormat::FORMAT_ARG.to_owned(), id.to_owned())])
    }

    #[test]
    fn format_arg_crate() -> crate::Result<()> {
        let written = UsdFileFormat.write_bytes(&sdf::Data::rooted(), &format("usdc"))?;
        assert!(written.bytes.starts_with(usdc::MAGIC));
        Ok(())
    }

    #[test]
    fn format_arg_refused() {
        let written = UsdFileFormat.write_bytes(&sdf::Data::rooted(), &format("usdz"));
        assert!(matches!(written, Err(FormatError::Argument(_))));
    }

    #[test]
    fn export_with_text() -> crate::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("text.usd");
        let path = path.to_str().expect("a UTF-8 temporary path");
        sdf::Layer::new_anonymous("text").export_with(path, &format("usda"))?;
        assert!(fs::read(path)?.starts_with(usda::MAGIC));
        Ok(())
    }
}
