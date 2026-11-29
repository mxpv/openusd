//! The `.usd` format, a layer in either native encoding.

use super::usda::UsdaFileFormat;
use super::usdc::UsdcFileFormat;
use super::{AbstractData, FileFormat, FormatError, LayerData, WriteSeek, Written, layer_registry};
use crate::{ar, tf};

/// The `.usd` format (C++ `SdfUsdFileFormat`): a layer in either native
/// encoding, the binary crate or text, as its content tells.
///
/// Its layers are read and saved in the encoding their bytes are in, which
/// [`delegate`](FileFormat::delegate) names, so a text `.usd` stays text. A
/// layer written as a new `.usd` file is a crate, the default encoding of C++
/// `USD_DEFAULT_FILE_FORMAT`.
pub struct UsdFileFormat;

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

    fn write(&self, data: &dyn AbstractData, sink: &mut dyn WriteSeek) -> Result<(), FormatError> {
        DEFAULT.write(data, sink)
    }

    fn write_bytes(&self, data: &dyn AbstractData) -> Result<Written, FormatError> {
        DEFAULT.write_bytes(data)
    }
}

#[cfg(test)]
mod tests {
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
        let written = UsdFileFormat.write_bytes(&sdf::Data::rooted())?;
        assert!(written.bytes.starts_with(usdc::MAGIC));
        Ok(())
    }
}
