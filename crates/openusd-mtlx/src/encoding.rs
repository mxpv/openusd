//! The text of a document's bytes, in the encoding MaterialX's XML reader
//! (pugixml, `get_buffer_encoding`) finds for them: UTF-8, UTF-16 or UTF-32
//! by a byte order mark or the zeros around the opening `<`, or Latin-1 by
//! the XML declaration's `encoding`.

use std::borrow::Cow;
use std::str;

/// The encodings a document is read in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Encoding {
    /// UTF-8, with or without a byte order mark.
    Utf8,
    /// UTF-16, little-endian.
    Utf16Le,
    /// UTF-16, big-endian.
    Utf16Be,
    /// UTF-32, little-endian.
    Utf32Le,
    /// UTF-32, big-endian.
    Utf32Be,
    /// ISO-8859-1, each byte a character.
    Latin1,
}

/// The text of `bytes`, and whether a byte sequence UTF-8 does not hold
/// was read as U+FFFD: MaterialX keeps such bytes as they are, which a Rust
/// string cannot. A UTF-16 or UTF-32 code unit that is no character, and
/// bytes past the last whole unit, are dropped, as pugixml drops them. A
/// byte order mark stays at the start of the text, where the XML parser
/// skips it.
pub(crate) fn decode(bytes: &[u8]) -> (Cow<'_, str>, bool) {
    match encoding(bytes) {
        Encoding::Utf8 => {
            let text = String::from_utf8_lossy(bytes);
            let replaced = matches!(text, Cow::Owned(_));
            (text, replaced)
        }
        Encoding::Utf16Le => (Cow::Owned(utf16(bytes, u16::from_le_bytes)), false),
        Encoding::Utf16Be => (Cow::Owned(utf16(bytes, u16::from_be_bytes)), false),
        Encoding::Utf32Le => (Cow::Owned(utf32(bytes, u32::from_le_bytes)), false),
        Encoding::Utf32Be => (Cow::Owned(utf32(bytes, u32::from_be_bytes)), false),
        Encoding::Latin1 => match str::from_utf8(bytes) {
            Ok(text) if bytes.is_ascii() => (Cow::Borrowed(text), false),
            _ => (Cow::Owned(bytes.iter().copied().map(char::from).collect()), false),
        },
    }
}

/// The encoding of `bytes` (pugixml `guess_buffer_encoding`): the one its
/// byte order mark names, else the one an opening `<` or `<?` reads in by
/// where its zero bytes fall, else Latin-1 where the XML declaration names
/// `ISO-8859-1` or `latin1`, else UTF-8, as is any text of fewer than four
/// bytes.
fn encoding(bytes: &[u8]) -> Encoding {
    if bytes.len() < 4 {
        return Encoding::Utf8;
    }
    match bytes {
        [0, 0, 0xfe, 0xff, ..] | [0, 0, 0, b'<', ..] => Encoding::Utf32Be,
        [0xff, 0xfe, 0, 0, ..] | [b'<', 0, 0, 0, ..] => Encoding::Utf32Le,
        [0xfe, 0xff, ..] | [0, b'<', ..] => Encoding::Utf16Be,
        [0xff, 0xfe, ..] | [b'<', 0, ..] => Encoding::Utf16Le,
        [0xef, 0xbb, 0xbf, ..] => Encoding::Utf8,
        _ => match declared(bytes) {
            Some(name) if name.eq_ignore_ascii_case(b"iso-8859-1") || name.eq_ignore_ascii_case(b"latin1") => {
                Encoding::Latin1
            }
            _ => Encoding::Utf8,
        },
    }
}

/// The `encoding` the XML declaration `bytes` open with names, where they
/// open with one (pugixml `parse_declaration_encoding`).
fn declared(bytes: &[u8]) -> Option<&[u8]> {
    const KEY: &[u8] = b"encoding";
    // `<?xml` and whitespace, which another processing instruction
    // (`<?xml-stylesheet`) has not.
    let declaration = bytes
        .strip_prefix(b"<?xml")
        .filter(|rest| rest.first().is_some_and(u8::is_ascii_whitespace))?;
    // Up to its first `?`, where pugixml stops looking.
    let end = declaration.iter().position(|&b| b == b'?')?;
    let declaration = &declaration[..end];
    let at = declaration.windows(KEY.len()).position(|w| w == KEY)?;
    let rest = declaration[at + KEY.len()..]
        .trim_ascii_start()
        .strip_prefix(b"=")?
        .trim_ascii_start();
    let (&quote, rest) = rest.split_first()?;
    if !matches!(quote, b'"' | b'\'') {
        return None;
    }
    let end = rest.iter().position(|&b| b == quote)?;
    Some(&rest[..end])
}

/// The text of `bytes` as UTF-16 code units, each read by `unit`.
fn utf16(bytes: &[u8], unit: fn([u8; 2]) -> u16) -> String {
    let (units, _) = bytes.as_chunks::<2>();
    char::decode_utf16(units.iter().map(|&b| unit(b)))
        .filter_map(Result::ok)
        .collect()
}

/// The text of `bytes` as UTF-32 code units, each read by `unit`.
fn utf32(bytes: &[u8], unit: fn([u8; 4]) -> u32) -> String {
    let (units, _) = bytes.as_chunks::<4>();
    units.iter().filter_map(|&b| char::from_u32(unit(b))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "<?xml version=\"1.0\"?><materialx doc=\"caf\u{e9}\" />";
    const LATIN1: &str = "<?xml version=\"1.0\" encoding=\"Latin1\"?><materialx doc=\"caf\u{e9}\" />";

    /// Each encoding pugixml detects reads back the same text, a byte order
    /// mark kept at its start.
    #[test]
    fn encodings_read() {
        let utf16 = |be: bool| -> Vec<u8> {
            TEXT.encode_utf16()
                .flat_map(|u| if be { u.to_be_bytes() } else { u.to_le_bytes() })
                .collect()
        };
        let utf32 = |be: bool| -> Vec<u8> {
            TEXT.chars()
                .flat_map(|c| {
                    if be {
                        u32::from(c).to_be_bytes()
                    } else {
                        u32::from(c).to_le_bytes()
                    }
                })
                .collect()
        };
        let latin1: Vec<u8> = LATIN1.chars().map(|c| u8::try_from(c).expect("latin-1")).collect();
        let bom16 = [&[0xff, 0xfe][..], &utf16(false)].concat();
        let with_bom = format!("\u{feff}{TEXT}");
        for (bytes, expected) in [
            (TEXT.as_bytes().to_vec(), TEXT),
            (utf16(false), TEXT),
            (utf16(true), TEXT),
            (bom16, with_bom.as_str()),
            (utf32(false), TEXT),
            (utf32(true), TEXT),
            (latin1, LATIN1),
        ] {
            let (text, replaced) = decode(&bytes);
            assert_eq!((text.as_ref(), replaced), (expected, false));
        }
    }

    /// A processing instruction other than the XML declaration names no
    /// encoding, nor does a declaration past its first `?`, and text of
    /// fewer than four bytes is UTF-8.
    #[test]
    fn declaration_only() {
        assert_eq!(
            encoding(b"<?xml version=\"1.?0\" encoding=\"latin1\"?><a/>"),
            Encoding::Utf8
        );
        assert_eq!(encoding(b"<?xml-stylesheet encoding=\"latin1\"?><a/>"), Encoding::Utf8);
        assert_eq!(
            encoding(b"<?xml version=\"1.0\" encoding=\"latin1\"?><a/>"),
            Encoding::Latin1
        );
        assert_eq!(encoding(&[0xff, 0xfe]), Encoding::Utf8);
    }

    /// A UTF-16 unit that is no character, and a byte past the last whole
    /// unit, are dropped.
    #[test]
    fn invalid_units_dropped() {
        let mut bytes: Vec<u8> = [u16::from(b'<'), u16::from(b'a'), 0xd800, u16::from(b'b')]
            .iter()
            .flat_map(|u| u.to_le_bytes())
            .collect();
        bytes.push(b'c');
        assert_eq!(decode(&bytes), (Cow::Borrowed("<ab"), false));
    }

    /// A byte UTF-8 does not hold reads as U+FFFD, and is reported.
    #[test]
    fn invalid_replaced() {
        let (text, replaced) = decode(b"<a doc=\"caf\xe9\" />");
        assert_eq!((text.as_ref(), replaced), ("<a doc=\"caf\u{fffd}\" />", true));
    }
}
