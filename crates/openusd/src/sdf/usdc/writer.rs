//! Binary crate file writer.
//!
//! Inverse of [`CrateFile`]: walks an [`AbstractData`] layer,
//! interns tokens/strings/paths/fields/fieldsets, and emits the six
//! structural sections (`TOKENS`, `STRINGS`, `FIELDS`, `FIELDSETS`, `PATHS`,
//! `SPECS`) followed by the table of contents, then rewrites the bootstrap
//! header at offset 0 with the final TOC offset.

use std::collections::HashMap;
use std::hash::Hash;
use std::io::{Cursor, Seek, SeekFrom, Write};
use std::path::Path as FsPath;

use crate::gf::f16;
use bytemuck::{Pod, bytes_of};
use num_traits::{AsPrimitive, PrimInt};

use crate::{
    ar, gf, sdf,
    sdf::{AbstractData, FormatError, LayerOffset, ListOp, Path, PathElement, Payload, Reference},
    tf, ts,
    vt::Value,
};

use super::coding;
use super::layout::{
    Bootstrap, Field, ListOpHeader, PATH_EXPRESSION_VERSION, RELOCATES_VERSION, SPLINE_VERSION, Section,
    Spec as FileSpec, TANGENT_ALGORITHM_VERSION, TIME_CODE_VERSION, Type, ValueRep, Version, version,
};
use super::reader::CrateFile;

/// The crate version a file is written as when it holds no newer value type:
/// the default of C++ `USD_WRITE_NEW_USDC_FILES_AS_VERSION`. A reader older
/// than a file's version refuses the file. A file is stamped no newer than its
/// values need, as C++ `CrateFile` stamps a new file: it requests a
/// write-version upgrade (`RequestWriteVersionUpgrade`) only for a value that
/// needs one.
const BASE_VERSION: Version = version(0, 8, 0);

/// The token a crate file holds at index 0, as C++ `CrateFile::StartPacking`
/// writes it. A property's element is written as the negated index of its
/// name, and `-0` reads as `0`, so index 0 holds a token no property names.
const INDEX_ZERO_TOKEN: &str = ";-)";

/// The compressed-paths encoding of the interned path table: per-entry path
/// indices, element token indices, and sibling jumps.
type EncodedPaths = (Vec<u32>, Vec<i32>, Vec<i32>);

/// Emits `.usdc` binary from an [`AbstractData`].
pub struct CrateWriter;

impl CrateWriter {
    /// Write the layer to a file on disk, which it replaces only once the
    /// whole layer is written.
    pub fn write_to_file(data: &dyn AbstractData, path: impl AsRef<FsPath>) -> Result<(), FormatError> {
        let mut file = tf::SafeOutputFile::create(path.as_ref())?;
        Self::write(data, file.file())?;
        file.persist()?;
        Ok(())
    }

    /// Write the layer to any seekable writer.
    pub fn write<W: Write + Seek>(data: &dyn AbstractData, out: &mut W) -> Result<(), FormatError> {
        let mut packer = Packer::new(out);
        packer.pack(data)?;
        packer.finish()?;
        Ok(())
    }

    /// Writes the layer into memory and returns the file over those bytes,
    /// its tables the ones the writer built. A reader of it decodes no
    /// structural section.
    pub fn write_file(data: &dyn AbstractData) -> Result<CrateFile, FormatError> {
        let mut out = Cursor::new(Vec::new());
        let mut packer = Packer::new(&mut out);
        packer.pack(data)?;
        let (bootstrap, sections) = packer.finish()?;
        let Packer {
            tokens,
            strings,
            paths,
            fields,
            fieldsets,
            specs,
            ..
        } = packer;
        Ok(CrateFile {
            bytes: ar::AssetBuffer::Shared(ar::SharedBuffer::new(out.into_inner())),
            bootstrap,
            sections,
            tokens: tokens.items,
            strings: strings.items.into_iter().map(|token| token as usize).collect(),
            fields: fields
                .items
                .into_iter()
                .map(|(token, rep)| Field::new(token, rep))
                .collect(),
            fieldsets: fieldsets
                .into_iter()
                .map(|index| index.map(|index| index as usize))
                .collect(),
            paths: paths.items,
            specs,
        })
    }
}

// ---------------------------------------------------------------------------
// Packer
// ---------------------------------------------------------------------------

struct Packer<'w, W: Write + Seek> {
    out: &'w mut W,

    // Interning tables.
    tokens: Interner<String>,
    /// Each entry is an index into `tokens`.
    strings: Interner<u32>,
    paths: Interner<Path>,
    /// The token index of the element of each path in `paths`, at the same
    /// index, negated for a property element.
    elements: Vec<i32>,
    /// Fields are keyed by `(token_idx, value_rep_raw)` — `ValueRep` has no
    /// `Hash` impl so we hash the underlying `u64`.
    fields: Interner<(u32, u64)>,

    /// Flat, None-terminated sequence of field indices (one run per spec).
    fieldsets: Vec<Option<u32>>,
    specs: Vec<FileSpec>,

    /// Accumulated section offsets (for TOC).
    sections_written: Vec<(String, u64, u64)>,

    /// How many nested values enclose the one being written, bounded by
    /// [`MAX_NESTING`](super::MAX_NESTING) as the reader bounds its decode.
    depth: usize,

    /// The version the file is stamped with: [`BASE_VERSION`], raised by each
    /// value written that holds an element of a type a newer version
    /// introduced.
    version: Version,
}

impl<'w, W: Write + Seek> Packer<'w, W> {
    fn new(out: &'w mut W) -> Self {
        let mut tokens = Interner::new();
        tokens.intern(INDEX_ZERO_TOKEN.to_owned());
        Self {
            out,
            tokens,
            strings: Interner::new(),
            paths: Interner::new(),
            elements: Vec::new(),
            fields: Interner::new(),
            fieldsets: Vec::new(),
            specs: Vec::new(),
            sections_written: Vec::new(),
            depth: 0,
            version: BASE_VERSION,
        }
    }

    /// Raises the stamped version to `needed`, the version that introduced a
    /// value type, for a value that holds `elements` of that type. A value
    /// with none leaves the version as it is, as C++ asks for the upgrade once
    /// per element written.
    fn require_version(&mut self, needed: Version, elements: usize) {
        if elements > 0 {
            self.version = self.version.max(needed);
        }
    }

    /// Build the in-memory tables and write out-of-line values to the file.
    fn pack(&mut self, data: &dyn AbstractData) -> Result<(), FormatError> {
        // Reserve bootstrap header; heap data starts immediately after.
        self.out
            .seek(SeekFrom::Start(std::mem::size_of::<Bootstrap>() as u64))?;

        // Pre-intern the root path at index 0 (always `/`). Interning must run
        // in every build, so the call sits outside the assert.
        let root = Path::abs_root();
        let root_index = self.intern_path(root.clone());
        debug_assert_eq!(root_index, 0);

        // Intern every path referenced by the data in one sweep. This seeds
        // `paths` before any field that may reference paths is serialized.
        let paths = data.spec_paths();
        for path in &paths {
            self.intern_path(path.clone());
        }

        // Walk specs and build the fieldsets + specs tables.
        for path in &paths {
            let ty = data.spec_type(path).ok_or_else(|| FormatError::Encode {
                reason: format!("path {path} reported by paths() has no spec").into(),
            })?;
            let path_idx = self.intern_path(path.clone());

            let fieldset_idx = self.fieldsets.len() as u32;
            if let Some(field_names) = data.list_fields(path) {
                for name in field_names {
                    let value = data.field(path, &name)?.into_owned();
                    let rep = self.write_field_value(&name, &value)?;
                    let token = if name == sdf::ChildrenKey::PropertyChildren.as_str() {
                        super::CRATE_PROPERTY_CHILDREN.to_owned()
                    } else {
                        name
                    };
                    let token_idx = self.tokens.intern(token);
                    let field_idx = self.fields.intern((token_idx, rep.0));
                    self.fieldsets.push(Some(field_idx));
                }
            }
            self.fieldsets.push(None);

            self.specs.push(FileSpec {
                path_index: path_idx as usize,
                fieldset_index: fieldset_idx as usize,
                spec_type: ty,
            });
        }

        Ok(())
    }

    /// Intern a path and all its ancestors so the path tree is complete by the
    /// time [`encode_paths`](Self::encode_paths) DFSes from the root, with each one's element
    /// token and its entry in `elements`.
    fn intern_path(&mut self, path: Path) -> u32 {
        if let Some(&index) = self.paths.index.get(&path) {
            return index;
        }
        if let Some(parent) = path.parent() {
            self.intern_path(parent);
        }
        // The element's token goes in with the path (C++ `_AddPath`).
        let (segment, is_prop) = path_element_token(&path);
        let element = self.tokens.intern(segment) as i32;
        self.elements.push(if is_prop { -element } else { element });
        self.paths.intern(path)
    }

    /// Emit all sections then the TOC then the bootstrap header, returning
    /// the header and the section table as written.
    fn finish(&mut self) -> Result<(Bootstrap, Vec<Section>), FormatError> {
        self.write_tokens_section()?;
        self.write_strings_section()?;
        self.write_fields_section()?;
        self.write_fieldsets_section()?;
        self.write_paths_section()?;
        self.write_specs_section()?;

        let toc_offset = self.pos()?;
        let sections = self.write_toc()?;

        let bootstrap = self.write_bootstrap(toc_offset)?;
        Ok((bootstrap, sections))
    }

    // -----------------------------------------------------------------
    // Low-level positioning
    // -----------------------------------------------------------------

    fn pos(&mut self) -> Result<u64, FormatError> {
        Ok(self.out.stream_position()?)
    }

    /// Pads the stream to an 8-byte boundary and returns that offset, where
    /// an uncompressed array begins: its elements then sit aligned to any
    /// element type, which lets a reader of the mapped file read them in
    /// place (C++ `_WriteUncompressedArray`).
    fn array_start(&mut self) -> Result<u64, FormatError> {
        let pos = self.pos()?;
        let padding = pos.next_multiple_of(8) - pos;
        self.write_bytes(&[0; 8][..padding as usize])?;
        Ok(pos + padding)
    }

    fn write_pod<T: Pod>(&mut self, v: &T) -> Result<(), FormatError> {
        self.out.write_all(bytes_of(v))?;
        Ok(())
    }

    fn write_count(&mut self, n: u64) -> Result<(), FormatError> {
        self.write_pod(&n)
    }

    fn write_bytes(&mut self, b: &[u8]) -> Result<(), FormatError> {
        self.out.write_all(b)?;
        Ok(())
    }

    // -----------------------------------------------------------------
    // Sections
    // -----------------------------------------------------------------

    fn begin_section(&mut self, name: &str) -> Result<u64, FormatError> {
        let start = self.pos()?;
        self.sections_written.push((name.to_owned(), start, 0));
        Ok(start)
    }

    fn end_section(&mut self) -> Result<(), FormatError> {
        let end = self.pos()?;
        if let Some(last) = self.sections_written.last_mut() {
            last.2 = end - last.1;
        }
        Ok(())
    }

    fn write_tokens_section(&mut self) -> Result<(), FormatError> {
        self.begin_section(Section::TOKENS)?;
        self.write_count(self.tokens.items.len() as u64)?;

        // Concatenate tokens with null terminators, plus trailing null.
        let mut buf = Vec::new();
        for t in &self.tokens.items {
            buf.extend_from_slice(t.as_bytes());
            buf.push(b'\0');
        }
        // `buffer.last() == Some(b'\0')` is enforced by the reader — that's
        // already the case because every token ends with a `\0`.

        self.write_count(buf.len() as u64)?;
        self.write_lz4_compressed(&buf)?;
        self.end_section()
    }

    fn write_strings_section(&mut self) -> Result<(), FormatError> {
        self.begin_section(Section::STRINGS)?;
        let n = self.strings.items.len();
        self.write_count(n as u64)?;
        for i in 0..n {
            let idx = self.strings.items[i];
            self.write_pod(&idx)?;
        }
        self.end_section()
    }

    fn write_fields_section(&mut self) -> Result<(), FormatError> {
        self.begin_section(Section::FIELDS)?;
        let field_count = self.fields.items.len();
        self.write_count(field_count as u64)?;

        // Compressed token-index array.
        let indexes: Vec<u32> = self.fields.items.iter().map(|(tok, _)| *tok).collect();
        let encoded = coding::encode_ints(&indexes);
        self.write_lz4_compressed(&encoded)?;

        // Compressed value-rep array (raw LZ4 over the bytes).
        let mut reps_buf = Vec::with_capacity(field_count * 8);
        for (_, rep) in &self.fields.items {
            reps_buf.extend_from_slice(&rep.to_le_bytes());
        }
        self.write_lz4_compressed(&reps_buf)?;

        self.end_section()
    }

    fn write_fieldsets_section(&mut self) -> Result<(), FormatError> {
        self.begin_section(Section::FIELDSETS)?;
        self.write_count(self.fieldsets.len() as u64)?;

        let vec: Vec<u32> = self.fieldsets.iter().map(|o| o.unwrap_or(u32::MAX)).collect();
        let encoded = coding::encode_ints(&vec);
        self.write_lz4_compressed(&encoded)?;
        self.end_section()
    }

    fn write_paths_section(&mut self) -> Result<(), FormatError> {
        self.begin_section(Section::PATHS)?;
        let path_count = self.paths.items.len();
        self.write_count(path_count as u64)?;

        let (path_indexes, element_token_indexes, jumps) = self.encode_paths()?;

        self.write_count(path_indexes.len() as u64)?;
        self.write_lz4_compressed(&coding::encode_ints(&path_indexes))?;
        self.write_lz4_compressed(&coding::encode_ints(&element_token_indexes))?;
        self.write_lz4_compressed(&coding::encode_ints(&jumps))?;

        self.end_section()
    }

    fn write_specs_section(&mut self) -> Result<(), FormatError> {
        self.begin_section(Section::SPECS)?;
        let n = self.specs.len();
        self.write_count(n as u64)?;

        let path_ids: Vec<u32> = self.specs.iter().map(|s| s.path_index as u32).collect();
        let fs_ids: Vec<u32> = self.specs.iter().map(|s| s.fieldset_index as u32).collect();
        let type_ids: Vec<u32> = self.specs.iter().map(|s| s.spec_type as u32).collect();

        self.write_lz4_compressed(&coding::encode_ints(&path_ids))?;
        self.write_lz4_compressed(&coding::encode_ints(&fs_ids))?;
        self.write_lz4_compressed(&coding::encode_ints(&type_ids))?;

        self.end_section()
    }

    /// Writes the section table and returns it.
    fn write_toc(&mut self) -> Result<Vec<Section>, FormatError> {
        let sections: Vec<Section> = self
            .sections_written
            .iter()
            .map(|(name, start, size)| Section::new(name, *start, *size))
            .collect();
        self.write_count(sections.len() as u64)?;
        for section in &sections {
            self.write_pod(section)?;
        }
        Ok(sections)
    }

    /// Writes the header at the start of the file and returns it.
    fn write_bootstrap(&mut self, toc_offset: u64) -> Result<Bootstrap, FormatError> {
        let mut boot = Bootstrap::default();
        boot.ident = *b"PXR-USDC";
        boot.version[0] = self.version.major;
        boot.version[1] = self.version.minor;
        boot.version[2] = self.version.patch;
        boot.toc_offset = toc_offset;

        self.out.seek(SeekFrom::Start(0))?;
        self.write_pod(&boot)?;
        Ok(boot)
    }

    // -----------------------------------------------------------------
    // Paths — DFS over the prim/property tree.
    // -----------------------------------------------------------------

    fn encode_paths(&self) -> Result<EncodedPaths, FormatError> {
        // Build parent → children map. Skip empty paths — they can appear in
        // list-op items as placeholders (e.g. internal payload paths) and are
        // represented by the reader as the default empty slot in the paths
        // array.
        let mut children = sdf::PathMap::<Vec<Path>>::default();
        for p in &self.paths.items {
            if p.as_str() == "/" || p.is_empty() {
                continue;
            }
            let parent = p.parent().ok_or_else(|| FormatError::Encode {
                reason: format!("path {p} has no parent but is not root").into(),
            })?;
            children.entry(parent).or_default().push(p.clone());
        }
        for list in children.values_mut() {
            list.sort();
        }

        let root = Path::abs_root();
        let len = self.paths.items.len();
        let mut path_indexes = Vec::with_capacity(len);
        let mut tokens = Vec::with_capacity(len);
        let mut jumps = Vec::with_capacity(len);

        self.emit_path_node(&root, &children, &mut path_indexes, &mut tokens, &mut jumps)?;

        Ok((path_indexes, tokens, jumps))
    }

    fn emit_path_node(
        &self,
        node: &Path,
        children_map: &sdf::PathMap<Vec<Path>>,
        path_indexes: &mut Vec<u32>,
        tokens: &mut Vec<i32>,
        jumps: &mut Vec<i32>,
    ) -> Result<(), FormatError> {
        let this_idx = path_indexes.len();

        let path_index = *self.paths.index.get(node).ok_or_else(|| FormatError::Encode {
            reason: format!("path {node} not interned").into(),
        })?;
        path_indexes.push(path_index);
        tokens.push(self.elements[path_index as usize]);

        // Placeholder; will be set after subtree is emitted.
        jumps.push(0);

        let empty = Vec::new();
        let kids = children_map.get(node).unwrap_or(&empty);
        let has_child = !kids.is_empty();

        // Emit each child in order. Each child takes responsibility for
        // emitting its own subtree and its own sibling (via recursion).
        for (i, kid) in kids.iter().enumerate() {
            let kid_start = path_indexes.len() as i32;
            self.emit_path_node(kid, children_map, path_indexes, tokens, jumps)?;

            // Patch the kid's jump to point at the next sibling if there is one.
            let end = path_indexes.len() as i32;
            let has_sibling = i + 1 < kids.len();
            let kid_jump_slot = kid_start as usize;
            // Determine what `jump` the child should have. `emit_path_node`
            // wrote a provisional value based on its own children; we must
            // combine with sibling info here.
            let kid_has_child = kid_had_child(&jumps[kid_jump_slot]);
            jumps[kid_jump_slot] = compute_jump(kid_has_child, has_sibling, end - kid_start);
        }

        // Root (node=`/`): its own jump depends only on children, no siblings.
        // Non-root with siblings gets patched by the caller; non-root leaves
        // need the right final value now.
        jumps[this_idx] = compute_jump(has_child, false, 0);

        Ok(())
    }

    // -----------------------------------------------------------------
    // Value encoding
    // -----------------------------------------------------------------

    /// Serialize the value of the field named `name`.
    ///
    /// A vector and an array of the same element share a [`Value`] variant but
    /// not a type code, so the field is what tells them apart
    /// ([`sdf::is_vector_field`]). Everything else needs no name.
    ///
    /// Getting this wrong is quiet rather than loud: a reader that wants a
    /// `TfTokenVector` and finds a `token[]` yields nothing, so a layer opens
    /// with its children missing. Checked against usd-core 26.8, which reads
    /// the result back with its namespace intact.
    fn write_field_value(&mut self, name: &str, value: &Value) -> Result<ValueRep, FormatError> {
        if sdf::is_vector_field(name) {
            match value {
                Value::TokenVec(v) => return self.write_token_vec(Type::TokenVector, false, v),
                Value::StringVec(v) => return self.write_string_vec(Type::StringVector, false, v),
                _ => {}
            }
        }
        self.write_value(value)
    }

    // TODO(perf): C++ `CrateFile` writes each distinct out-of-line value once
    // (`_valueDedup`, `_arrayDedup`) and shares its rep; this writer writes a
    // value each time a field holds it. A map from value to rep, per type,
    // would share them.
    fn write_value(&mut self, value: &Value) -> Result<ValueRep, FormatError> {
        match value {
            // `Value::None` represents an absent opinion and has no crate
            // representation — `Type::Invalid` would fail validation on read.
            Value::None => Err(FormatError::Encode {
                reason: "Value::None cannot be serialized to USDC".into(),
            }),
            Value::ValueBlock => Ok(rep_inline(Type::ValueBlock, 0)),
            Value::Value => Ok(rep_inline(Type::Value, 0)),

            Value::Bool(b) => Ok(rep_inline(Type::Bool, if *b { 1 } else { 0 })),
            Value::Uchar(v) => Ok(rep_inline(Type::Uchar, *v as u64)),
            Value::Int(v) => Ok(rep_inline(Type::Int, *v as u32 as u64)),
            Value::Uint(v) => Ok(rep_inline(Type::Uint, *v as u64)),
            Value::Float(f) => Ok(rep_inline(Type::Float, f.to_bits() as u64)),
            Value::Half(h) => Ok(rep_inline(Type::Half, h.to_bits() as u64)),

            Value::Specifier(s) => Ok(rep_inline(Type::Specifier, *s as u32 as u64)),
            Value::Permission(p) => Ok(rep_inline(Type::Permission, *p as u32 as u64)),
            Value::Variability(v) => Ok(rep_inline(Type::Variability, *v as u32 as u64)),

            Value::Token(s) => {
                let idx = self.tokens.intern(s.to_string());
                Ok(rep_inline(Type::Token, idx as u64))
            }
            Value::AssetPath(s) => {
                let idx = self.tokens.intern(s.authored_path.clone());
                Ok(rep_inline(Type::AssetPath, idx as u64))
            }
            Value::String(s) => self.write_string_rep(s),

            // Out-of-line scalars
            Value::Int64(v) => self.write_pod_out(Type::Int64, v),
            Value::Uint64(v) => self.write_pod_out(Type::Uint64, v),
            Value::Double(v) => self.write_pod_out(Type::Double, v),
            Value::TimeCode(v) => {
                self.require_version(TIME_CODE_VERSION, 1);
                self.write_pod_out(Type::TimeCode, &v.0)
            }

            // Inline vectors when all components fit in i8.
            Value::Vec2h(a) => self.write_pod_out(Type::Vec2h, a),
            Value::Vec3h(a) => self.write_pod_out(Type::Vec3h, a),
            Value::Vec4h(a) => self.write_pod_out(Type::Vec4h, a),
            // openusd-rs stores `Value::Quat*` as `(w, x, y, z)`; Pixar's
            // `GfQuat` lays out `(x, y, z, w)` on disk (see USDC reader
            // for the symmetric reorder). Reorder before writing so
            // round-trips with Pixar tools remain semantically correct
            // and `write → read` round-trips here are identity.
            Value::Quath(a) => {
                let pixar = [a.x, a.y, a.z, a.w];
                self.write_pod_out(Type::Quath, &pixar)
            }

            Value::Vec2f(a) => self.write_pod_out(Type::Vec2f, a),
            Value::Vec3f(a) => self.write_pod_out(Type::Vec3f, a),
            Value::Vec4f(a) => self.write_pod_out(Type::Vec4f, a),
            Value::Quatf(a) => {
                let pixar = [a.x, a.y, a.z, a.w];
                self.write_pod_out(Type::Quatf, &pixar)
            }

            Value::Vec2d(a) => self.write_pod_out(Type::Vec2d, a),
            Value::Vec3d(a) => self.write_pod_out(Type::Vec3d, a),
            Value::Vec4d(a) => self.write_pod_out(Type::Vec4d, a),
            Value::Quatd(a) => {
                let pixar = [a.x, a.y, a.z, a.w];
                self.write_pod_out(Type::Quatd, &pixar)
            }

            Value::Vec2i(a) => self.write_pod_out(Type::Vec2i, a),
            Value::Vec3i(a) => self.write_pod_out(Type::Vec3i, a),
            Value::Vec4i(a) => self.write_pod_out(Type::Vec4i, a),

            Value::Matrix2d(a) => self.write_pod_out(Type::Matrix2d, a),
            Value::Matrix3d(a) => self.write_pod_out(Type::Matrix3d, a),
            Value::Matrix4d(a) => self.write_pod_out(Type::Matrix4d, a),

            // Arrays — all out-of-line, uncompressed.
            Value::BoolVec(v) => {
                let bytes: Vec<u8> = v.iter().map(|b| if *b { 1 } else { 0 }).collect();
                self.write_array(Type::Bool, v.len(), &bytes)
            }
            Value::UcharVec(v) => self.write_array(Type::Uchar, v.len(), v),
            Value::IntVec(v) => self.write_array_ints::<i32>(Type::Int, v),
            Value::UintVec(v) => self.write_array_ints::<u32>(Type::Uint, v),
            Value::Int64Vec(v) => self.write_array_ints::<i64>(Type::Int64, v),
            Value::Uint64Vec(v) => self.write_array_ints::<u64>(Type::Uint64, v),
            Value::HalfVec(v) => self.write_array_le_half(v),
            Value::FloatVec(v) => self.write_array_f32(v),
            Value::DoubleVec(v) => self.write_array_f64_type(Type::Double, v.len(), v.iter().copied()),

            Value::Vec2hVec(v) => self.write_array(Type::Vec2h, v.len(), v),
            Value::Vec3hVec(v) => self.write_array(Type::Vec3h, v.len(), v),
            Value::Vec4hVec(v) => self.write_array(Type::Vec4h, v.len(), v),
            Value::QuathVec(v) => self.write_gf_quat_half_wxyz(Type::Quath, v),
            Value::Vec2fVec(v) => self.write_array(Type::Vec2f, v.len(), v),
            Value::Vec3fVec(v) => self.write_array(Type::Vec3f, v.len(), v),
            Value::Vec4fVec(v) => self.write_array(Type::Vec4f, v.len(), v),
            Value::QuatfVec(v) => self.write_gf_quat_f32_wxyz(Type::Quatf, v),
            Value::Vec2dVec(v) => self.write_array(Type::Vec2d, v.len(), v),
            Value::Vec3dVec(v) => self.write_array(Type::Vec3d, v.len(), v),
            Value::Vec4dVec(v) => self.write_array(Type::Vec4d, v.len(), v),
            Value::QuatdVec(v) => self.write_gf_quat_f64_wxyz(Type::Quatd, v),
            Value::Vec2iVec(v) => self.write_array(Type::Vec2i, v.len(), v),
            Value::Vec3iVec(v) => self.write_array(Type::Vec3i, v.len(), v),
            Value::Vec4iVec(v) => self.write_array(Type::Vec4i, v.len(), v),
            Value::Matrix2dVec(v) => self.write_array(Type::Matrix2d, v.len(), v),
            Value::Matrix3dVec(v) => self.write_array(Type::Matrix3d, v.len(), v),
            Value::Matrix4dVec(v) => self.write_array(Type::Matrix4d, v.len(), v),
            Value::TimeCodeVec(v) => {
                self.require_version(TIME_CODE_VERSION, v.len());
                self.write_array_f64_type(Type::TimeCode, v.len(), v.iter().map(|t| t.0))
            }

            // Strings stored in their own arrays (StringVec also via token lookup).
            Value::StringVec(v) => self.write_string_vec(Type::String, true, v),
            Value::AssetPathVec(v) => self.write_string_vec(Type::AssetPath, true, v),
            Value::TokenVec(v) => self.write_token_vec(Type::Token, true, v),

            // Complex heap types.
            Value::Dictionary(d) => self.write_dictionary(d),
            Value::PathVec(v) => self.write_path_vec(v),
            Value::LayerOffsetVec(v) => self.write_layer_offset_vec(v),
            Value::VariantSelectionMap(m) => self.write_variant_selection_map(m),
            Value::Relocates(v) => {
                self.require_version(RELOCATES_VERSION, v.len());
                self.write_relocates(v)
            }

            Value::Payload(p) => self.write_payload(p),

            Value::TokenListOp(op) => self.write_listop(Type::TokenListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for t in items {
                    let idx = w.tokens.intern(t.as_str().to_string());
                    w.write_pod(&idx)?;
                }
                Ok(())
            }),
            Value::StringListOp(op) => self.write_listop(Type::StringListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for t in items {
                    let sidx = w.intern_string(t);
                    w.write_pod(&sidx)?;
                }
                Ok(())
            }),
            Value::PathListOp(op) => self.write_listop(Type::PathListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for p in items {
                    let idx = w.intern_path(p.clone());
                    w.write_pod(&idx)?;
                }
                Ok(())
            }),
            Value::ReferenceListOp(op) => self.write_listop(Type::ReferenceListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for r in items {
                    w.write_reference(r)?;
                }
                Ok(())
            }),
            Value::PayloadListOp(op) => self.write_listop(Type::PayloadListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for p in items {
                    w.write_payload_inline(p)?;
                }
                Ok(())
            }),
            Value::IntListOp(op) => self.write_listop(Type::IntListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for v in items {
                    w.write_pod(v)?;
                }
                Ok(())
            }),
            Value::Int64ListOp(op) => self.write_listop(Type::Int64ListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for v in items {
                    w.write_pod(v)?;
                }
                Ok(())
            }),
            Value::UIntListOp(op) => self.write_listop(Type::UIntListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for v in items {
                    w.write_pod(v)?;
                }
                Ok(())
            }),
            Value::UInt64ListOp(op) => self.write_listop(Type::UInt64ListOp, op, |w, items| {
                w.write_count(items.len() as u64)?;
                for v in items {
                    w.write_pod(v)?;
                }
                Ok(())
            }),
            Value::TimeSamples(samples) => self.write_time_samples(samples),

            // Nothing declares the field these hold, so each is wrapped the
            // way C++ wraps it: one `SdfUnregisteredValue` whose body is a
            // nested, self-describing value - a string, a dictionary, or a
            // list op of recorded bodies (`Write(SdfUnregisteredValue const&)`).
            Value::UnregisteredValue(s) => self.write_unregistered(|w| w.write_string_rep(s)),
            Value::UnregisteredDictionary(d) => self.write_unregistered(|w| w.write_dictionary(d)),
            Value::UnregisteredValueListOp(op) => self.write_unregistered(|w| w.write_unregistered_listop(op)),
            // C++ never inlines a path expression: its text is a string index
            // stored on the heap.
            Value::PathExpression(expr) => {
                self.require_version(PATH_EXPRESSION_VERSION, 1);
                let idx = self.intern_string(expr.to_string());
                self.write_pod_out(Type::PathExpression, &idx)
            }
            Value::PathExpressionVec(v) => {
                self.require_version(PATH_EXPRESSION_VERSION, v.len());
                let texts: Vec<String> = v.iter().map(|expr| expr.to_string()).collect();
                self.write_string_vec(Type::PathExpression, true, &texts)
            }

            Value::Opaque => Err(FormatError::Encode {
                reason: "an opaque value is never serialized".into(),
            }),
            Value::Path(_) => Err(FormatError::Encode {
                reason: "no value type holds a single path; a layer holds a path vector".into(),
            }),

            Value::Spline(spline) => {
                let needed = match spline.has_tangent_algorithms() {
                    true => TANGENT_ALGORITHM_VERSION,
                    false => SPLINE_VERSION,
                };
                self.require_version(needed, 1);
                self.write_spline(spline)
            }

            // The USDC binary format has no representation for a
            // heterogeneous array.
            Value::ValueVec(_) => Err(FormatError::Encode {
                reason:
                    "Value::ValueVec cannot be serialized to USDC (the binary format lacks a heterogeneous-array type)"
                        .into(),
            }),
        }
    }

    // -----------------------------------------------------------------
    // Heap helpers
    // -----------------------------------------------------------------

    fn intern_string(&mut self, s: impl Into<String>) -> u32 {
        let tok = self.tokens.intern(s.into());
        self.strings.intern(tok)
    }

    /// Write a POD value at the current position and return a heap `ValueRep`.
    fn write_pod_out<T: Pod>(&mut self, ty: Type, v: &T) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_pod(v)?;
        Ok(rep_heap(ty, off, false))
    }

    fn write_array<T>(&mut self, ty: Type, count: usize, bytes: &[T]) -> Result<ValueRep, FormatError>
    where
        T: Pod,
    {
        let off = self.array_start()?;
        self.write_count(count as u64)?;
        self.write_bytes(bytemuck::cast_slice(bytes))?;
        Ok(rep_heap(ty, off, true))
    }

    /// Write an integer array, applying the crate format's integer-coding +
    /// LZ4 compression when the array is large enough for the reader to treat
    /// it as compressed (see [`MIN_COMPRESSED_ARRAY_SIZE`](super::MIN_COMPRESSED_ARRAY_SIZE)).
    fn write_array_ints<T>(&mut self, ty: Type, v: &[T]) -> Result<ValueRep, FormatError>
    where
        T: Pod + PrimInt + 'static + AsPrimitive<i64>,
    {
        let compressed = v.len() >= super::MIN_COMPRESSED_ARRAY_SIZE;
        let off = if compressed { self.pos()? } else { self.array_start()? };
        self.write_count(v.len() as u64)?;
        if compressed {
            let encoded = coding::encode_ints(v);
            self.write_lz4_compressed(&encoded)?;
            Ok(rep_heap_compressed(ty, off))
        } else {
            for item in v {
                self.write_pod(item)?;
            }
            Ok(rep_heap(ty, off, true))
        }
    }

    fn write_array_le_half(&mut self, v: &[f16]) -> Result<ValueRep, FormatError> {
        let off = self.array_start()?;
        self.write_count(v.len() as u64)?;
        for h in v {
            self.write_pod(&h.to_bits())?;
        }
        Ok(rep_heap(Type::Half, off, true))
    }

    fn write_array_f32(&mut self, v: &[f32]) -> Result<ValueRep, FormatError> {
        let off = self.array_start()?;
        self.write_count(v.len() as u64)?;
        for f in v {
            self.write_pod(f)?;
        }
        Ok(rep_heap(Type::Float, off, true))
    }

    fn write_array_f64_type(
        &mut self,
        ty: Type,
        len: usize,
        values: impl Iterator<Item = f64>,
    ) -> Result<ValueRep, FormatError> {
        let off = self.array_start()?;
        self.write_count(len as u64)?;
        for f in values {
            self.write_pod(&f)?;
        }
        Ok(rep_heap(ty, off, true))
    }

    /// Write a quat array reordering each element from internal `(w, x, y, z)`
    /// to Pixar's on-disk `[x, y, z, w]` layout.
    fn write_gf_quat_f32_wxyz(&mut self, ty: Type, v: &[gf::Quatf]) -> Result<ValueRep, FormatError> {
        let off = self.array_start()?;
        self.write_count(v.len() as u64)?;
        for q in v {
            self.write_pod(&q.x)?;
            self.write_pod(&q.y)?;
            self.write_pod(&q.z)?;
            self.write_pod(&q.w)?;
        }
        Ok(rep_heap(ty, off, true))
    }

    /// Write a quat array reordering each element from internal `(w, x, y, z)`
    /// to Pixar's on-disk `[x, y, z, w]` layout.
    fn write_gf_quat_f64_wxyz(&mut self, ty: Type, v: &[gf::Quatd]) -> Result<ValueRep, FormatError> {
        let off = self.array_start()?;
        self.write_count(v.len() as u64)?;
        for q in v {
            self.write_pod(&q.x)?;
            self.write_pod(&q.y)?;
            self.write_pod(&q.z)?;
            self.write_pod(&q.w)?;
        }
        Ok(rep_heap(ty, off, true))
    }

    /// Write a quat array reordering each element from internal `(w, x, y, z)`
    /// to Pixar's on-disk `[x, y, z, w]` layout.
    fn write_gf_quat_half_wxyz(&mut self, ty: Type, v: &[gf::Quath]) -> Result<ValueRep, FormatError> {
        let off = self.array_start()?;
        self.write_count(v.len() as u64)?;
        for q in v {
            self.write_pod(&q.x.to_bits())?;
            self.write_pod(&q.y.to_bits())?;
            self.write_pod(&q.z.to_bits())?;
            self.write_pod(&q.w.to_bits())?;
        }
        Ok(rep_heap(ty, off, true))
    }

    /// Serialize a run of tokens as a count and its interned indices, under
    /// `ty` and flagged `array` — the payload is the same either way, and only
    /// the rep says whether this is `token[]` or a `TfTokenVector`.
    fn write_token_vec(&mut self, ty: Type, array: bool, v: &[tf::Token]) -> Result<ValueRep, FormatError> {
        let off = if array { self.array_start()? } else { self.pos()? };
        self.write_count(v.len() as u64)?;
        for t in v {
            let idx = self.tokens.intern(t.to_string());
            self.write_pod(&idx)?;
        }
        Ok(rep_heap(ty, off, array))
    }

    /// The same for strings, telling `string[]` from a vector of strings.
    fn write_string_vec<S: AsRef<str>>(&mut self, ty: Type, array: bool, v: &[S]) -> Result<ValueRep, FormatError> {
        let off = if array { self.array_start()? } else { self.pos()? };
        self.write_count(v.len() as u64)?;
        for s in v {
            let sidx = self.intern_string(s.as_ref());
            self.write_pod(&sidx)?;
        }
        Ok(rep_heap(ty, off, array))
    }

    fn write_dictionary(&mut self, d: &HashMap<String, Value>) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_dictionary_entries(d)?;
        Ok(rep_heap(Type::Dictionary, off, false))
    }

    /// Serialize a dictionary payload: `count (u64)` followed by
    /// `(string_idx (u32), recursive_offset (i64), ValueRep)` per entry in
    /// sorted key order. Used both for standalone dictionaries and inlined
    /// under a reference's `customData`.
    fn write_dictionary_entries(&mut self, d: &HashMap<String, Value>) -> Result<(), FormatError> {
        self.write_count(d.len() as u64)?;

        // Stable order for determinism (HashMap is unordered).
        let mut keys: Vec<&String> = d.keys().collect();
        keys.sort();

        for k in keys {
            let sidx = self.intern_string(k);
            self.write_pod(&sidx)?;

            let value = &d[k.as_str()];
            self.write_nested(|w| w.write_value(value))?;
        }

        Ok(())
    }

    /// Serialize a nested, self-describing value: a forward offset to where
    /// its `ValueRep` lands, the body `write_body` emits, then that rep
    /// (C++ `Write(VtValue const &)`). A value nested deeper than
    /// [`MAX_NESTING`](super::MAX_NESTING) is refused, since the reader
    /// refuses to decode one.
    ///
    /// The reader does `seek(Current(offset - 8))` after consuming the
    /// offset, so the offset is measured from its own slot rather than from
    /// past it.
    fn write_nested<F>(&mut self, write_body: F) -> Result<(), FormatError>
    where
        F: FnOnce(&mut Self) -> Result<ValueRep, FormatError>,
    {
        let offset_slot = self.pos()?;
        self.write_pod(&0_i64)?; // placeholder

        let rep = self.nested(write_body)?;

        let pre_rep = self.pos()?;
        self.write_pod(&rep.0)?;

        let end = self.pos()?;
        let recursive_offset = (pre_rep as i64) - (offset_slot as i64);
        self.out.seek(SeekFrom::Start(offset_slot))?;
        self.write_pod(&recursive_offset)?;
        self.out.seek(SeekFrom::Start(end))?;
        Ok(())
    }

    /// Runs `write` one nesting level down, refusing a level past
    /// [`MAX_NESTING`](super::MAX_NESTING) as the reader refuses to decode
    /// one. Every value the reader decodes as nested in another is written
    /// through here: a dictionary entry, an unregistered value or list-op
    /// item, a time-samples times array and each sample value.
    fn nested<T>(&mut self, write: impl FnOnce(&mut Self) -> Result<T, FormatError>) -> Result<T, FormatError> {
        if self.depth >= super::MAX_NESTING {
            return Err(FormatError::Encode {
                reason: format!("values nested more than {} deep", super::MAX_NESTING).into(),
            });
        }
        self.depth += 1;
        let written = write(self);
        self.depth -= 1;
        written
    }

    /// Serialize the wrapper an unregistered field's value is carried in: the
    /// body `write_body` emits as a nested value, addressed by one rep of
    /// [`Type::UnregisteredValue`].
    fn write_unregistered<F>(&mut self, write_body: F) -> Result<ValueRep, FormatError>
    where
        F: FnOnce(&mut Self) -> Result<ValueRep, FormatError>,
    {
        let off = self.pos()?;
        self.write_nested(write_body)?;
        Ok(rep_heap(Type::UnregisteredValue, off, false))
    }

    /// A string, interned into the string table and addressed inline.
    fn write_string_rep(&mut self, text: &str) -> Result<ValueRep, FormatError> {
        let sidx = self.intern_string(text);
        Ok(rep_inline(Type::String, sidx as u64))
    }

    /// Serialize an unregistered field's list op, whose element type is
    /// itself an `SdfUnregisteredValue`: every item is a nested value holding
    /// the body it was recorded as.
    fn write_unregistered_listop(&mut self, op: &ListOp<String>) -> Result<ValueRep, FormatError> {
        self.write_listop(Type::UnregisteredValueListOp, op, |w, items| {
            w.write_count(items.len() as u64)?;
            for item in items {
                w.write_nested(|w| w.write_string_rep(item))?;
            }
            Ok(())
        })
    }

    fn write_path_vec(&mut self, v: &[Path]) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_count(v.len() as u64)?;
        for p in v {
            let idx = self.intern_path(p.clone());
            self.write_pod(&idx)?;
        }
        Ok(rep_heap(Type::PathVector, off, false))
    }

    fn write_layer_offset_vec(&mut self, v: &[LayerOffset]) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_count(v.len() as u64)?;
        for o in v {
            self.write_pod(o)?;
        }
        Ok(rep_heap(Type::LayerOffsetVector, off, false))
    }

    fn write_variant_selection_map(&mut self, m: &HashMap<String, String>) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_count(m.len() as u64)?;
        let mut keys: Vec<&String> = m.keys().collect();
        keys.sort();
        for k in keys {
            let ki = self.intern_string(k);
            let vi = self.intern_string(&m[k.as_str()]);
            self.write_pod(&ki)?;
            self.write_pod(&vi)?;
        }
        Ok(rep_heap(Type::VariantSelectionMap, off, false))
    }

    fn write_relocates(&mut self, v: &[(Path, Path)]) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_count(v.len() as u64)?;
        for (src, tgt) in v {
            let sidx = self.intern_path(src.clone());
            let tidx = self.intern_path(tgt.clone());
            self.write_pod(&sidx)?;
            self.write_pod(&tidx)?;
        }
        Ok(rep_heap(Type::Relocates, off, false))
    }

    /// Serialize a spline: the bytes of its binary encoding, counted, then
    /// the custom data of each knot that has any, keyed by the knot's time
    /// (C++ `CrateFile::_Writer::Write(const TsSpline &)`).
    fn write_spline(&mut self, spline: &ts::Spline) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        let bytes = spline.to_binary();
        self.write_count(bytes.len() as u64)?;
        self.write_bytes(&bytes)?;

        let with_data = || spline.knots().iter().filter(|knot| !knot.custom_data.is_empty());
        self.write_count(with_data().count() as u64)?;
        for knot in with_data() {
            self.write_pod(&knot.time)?;
            self.write_dictionary_entries(&knot.custom_data)?;
        }
        Ok(rep_heap(Type::Spline, off, false))
    }

    fn write_payload(&mut self, p: &Payload) -> Result<ValueRep, FormatError> {
        let off = self.pos()?;
        self.write_payload_inline(p)?;
        Ok(rep_heap(Type::Payload, off, false))
    }

    fn write_payload_inline(&mut self, p: &Payload) -> Result<(), FormatError> {
        let asset_idx = self.intern_string(&p.asset_path);
        self.write_pod(&asset_idx)?;
        let prim_idx = self.intern_path(p.prim_path.clone());
        self.write_pod(&prim_idx)?;
        self.write_pod(&p.layer_offset)?;
        Ok(())
    }

    fn write_reference(&mut self, r: &Reference) -> Result<(), FormatError> {
        let asset_idx = self.intern_string(&r.asset_path);
        self.write_pod(&asset_idx)?;
        let prim_idx = self.intern_path(r.prim_path.clone());
        self.write_pod(&prim_idx)?;
        self.write_pod(&r.layer_offset)?;
        self.write_dictionary_entries(&r.custom_data)
    }

    fn write_listop<T, F>(&mut self, ty: Type, op: &ListOp<T>, mut write_items: F) -> Result<ValueRep, FormatError>
    where
        T: Clone + PartialEq + Hash,
        F: FnMut(&mut Self, &[T]) -> Result<(), FormatError>,
    {
        let off = self.pos()?;

        let mut bits: u8 = 0;
        if op.is_explicit() {
            bits |= ListOpHeader::IS_EXPLICIT;
        }
        for list in sdf::ListOpType::ALL {
            if !op.items(list).is_empty() {
                bits |= ListOpHeader::flag(list);
            }
        }
        self.write_pod(&bits)?;

        for list in sdf::ListOpType::ALL {
            let items = op.items(list);
            if !items.is_empty() {
                write_items(self, items)?;
            }
        }

        Ok(rep_heap(ty, off, false))
    }

    fn write_time_samples(&mut self, samples: &[(f64, Value)]) -> Result<ValueRep, FormatError> {
        // Layout (matches reader/crateFile.cpp):
        //   [i64 rel1]                         — relative offset to times_rep
        //   ...                                — intervening heap for the times array
        //   [ValueRep times_rep]               — ValueRep of the times double array
        //   [i64 rel2]                         — relative offset to the values block
        //   ...                                — intervening heap for sample values
        //   [u64 count] [ValueRep * count]     — values block
        let off = self.pos()?;

        let rel1_slot = self.pos()?;
        self.write_pod(&0_i64)?;

        // Write the times array heap and capture its ValueRep.
        let times_rep =
            self.nested(|w| w.write_array_f64_type(Type::Double, samples.len(), samples.iter().map(|(t, _)| *t)))?;

        // Inline ValueRep for the times array, reachable by rel1.
        let times_rep_pos = self.pos()?;
        self.write_pod(&times_rep.0)?;

        // rel2 sits immediately after the times_rep.
        let rel2_slot = self.pos()?;
        self.write_pod(&0_i64)?;

        // Values block: count followed by ValueRep per sample. Reserve the rep
        // slots first, then write heap data, then overwrite the slots.
        let values_block_pos = self.pos()?;
        self.write_count(samples.len() as u64)?;
        let reps_start = self.pos()?;
        for _ in samples {
            self.write_pod(&0_u64)?;
        }

        let mut reps = Vec::with_capacity(samples.len());
        for (_, v) in samples {
            reps.push(self.nested(|w| w.write_value(v))?);
        }
        let heap_end = self.pos()?;

        self.out.seek(SeekFrom::Start(reps_start))?;
        for rep in &reps {
            self.write_pod(&rep.0)?;
        }
        self.out.seek(SeekFrom::Start(heap_end))?;

        let rel1 = (times_rep_pos as i64) - (rel1_slot as i64);
        let rel2 = (values_block_pos as i64) - (rel2_slot as i64);
        self.out.seek(SeekFrom::Start(rel1_slot))?;
        self.write_pod(&rel1)?;
        self.out.seek(SeekFrom::Start(rel2_slot))?;
        self.write_pod(&rel2)?;
        self.out.seek(SeekFrom::Start(heap_end))?;

        Ok(rep_heap(Type::TimeSamples, off, false))
    }

    // -----------------------------------------------------------------
    // LZ4 wrapper
    // -----------------------------------------------------------------

    fn write_lz4_compressed(&mut self, input: &[u8]) -> Result<(), FormatError> {
        let compressed = lz4_compress_single_chunk(input);
        self.write_count(compressed.len() as u64)?;
        self.write_bytes(&compressed)?;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Free helpers
// ---------------------------------------------------------------------------

struct Interner<T: Clone + Eq + std::hash::Hash> {
    items: Vec<T>,
    index: HashMap<T, u32>,
}

impl<T: Clone + Eq + std::hash::Hash> Interner<T> {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            index: HashMap::new(),
        }
    }

    fn intern(&mut self, v: T) -> u32 {
        if let Some(&i) = self.index.get(&v) {
            return i;
        }
        let i = self.items.len() as u32;
        self.index.insert(v.clone(), i);
        self.items.push(v);
        i
    }
}

fn rep_inline(ty: Type, payload: u64) -> ValueRep {
    let ty_bits = ((ty as u64) & 0xFF) << 48;
    let inlined = 1_u64 << 62;
    ValueRep(ty_bits | inlined | (payload & ((1 << 48) - 1)))
}

fn rep_heap(ty: Type, offset: u64, is_array: bool) -> ValueRep {
    let ty_bits = ((ty as u64) & 0xFF) << 48;
    let array_bit = if is_array { 1_u64 << 63 } else { 0 };
    ValueRep(ty_bits | array_bit | (offset & ((1 << 48) - 1)))
}

/// Heap array value with the compressed bit set. Used for integer arrays
/// large enough to hit [`MIN_COMPRESSED_ARRAY_SIZE`](super::MIN_COMPRESSED_ARRAY_SIZE).
fn rep_heap_compressed(ty: Type, offset: u64) -> ValueRep {
    let ty_bits = ((ty as u64) & 0xFF) << 48;
    let array_bit = 1_u64 << 63;
    let compressed_bit = 1_u64 << 61;
    ValueRep(ty_bits | array_bit | compressed_bit | (offset & ((1 << 48) - 1)))
}

fn compute_jump(has_child: bool, has_sibling: bool, sibling_offset: i32) -> i32 {
    match (has_child, has_sibling) {
        (true, true) => sibling_offset,
        (true, false) => -1,
        (false, true) => 0,
        (false, false) => -2,
    }
}

fn kid_had_child(existing: &i32) -> bool {
    // A slot that was left with default (0) or jump==-2 had no children;
    // anything else indicates a child was recorded.
    *existing == -1 || *existing > 0
}

/// The path table stores each spec as `(parent, element-token, is-property)`.
/// Returns the interned-token string for a path's final element and whether it
/// is a prim property, as C++ `CrateFile::_AddPath` writes them: a prim
/// property's name, encoded as a negative token index that the reader appends
/// as a property, and otherwise the element's text
/// ([`Path::element_text`]), which the reader appends as C++
/// `SdfPath::AppendElementToken` does.
fn path_element_token(path: &Path) -> (String, bool) {
    match path.last_element() {
        Some(PathElement::Property(name)) => (name.to_owned(), true),
        _ => (path.element_text().to_owned(), false),
    }
}

fn lz4_compress_single_chunk(input: &[u8]) -> Vec<u8> {
    // Single-chunk framing: leading byte = 0 chunk count, then raw LZ4.
    let mut out = Vec::with_capacity(1 + input.len());
    out.push(0_u8);
    out.extend_from_slice(&lz4_flex::compress(input));
    out
}
