use std::collections::HashMap;
use std::collections::hash_map::Entry;

use crate::gf::f16;

use super::Array;
use strum::{Display, EnumDiscriminants, EnumIs, EnumIter, EnumTryAs, IntoStaticStr};

use crate::gf;
use crate::tf;
use crate::ts;

use crate::sdf::{
    AssetPath, Int64ListOp, IntListOp, LayerOffset, Path, PathExpression, PathListOp, Payload, PayloadListOp,
    Permission, ReferenceListOp, RelocateList, Specifier, StringListOp, TimeCode, TimeSampleMap, TokenListOp,
    Uint64ListOp, UintListOp, Variability,
};

/// A type-erased container for scene description data loaded from a USD file.
///
/// This is the Rust equivalent of USD's [`VtValue`](https://openusd.org/dev/api/class_vt_value.html),
/// representing any value that can appear in a scene description layer. Each variant corresponds
/// to a USD data type.
///
/// Vector and matrix variant suffixes indicate the element type:
/// - `d` — `f64` (double)
/// - `f` — `f32` (float)
/// - `h` — `f16` (half)
/// - `i` — `i32` (int)
///
/// Type-safe extraction is supported via [`TryFrom<Value>`] implementations for common Rust
/// types (e.g. `f32`, `String`, `gf::Vec3f`).
#[derive(Debug, Clone, PartialEq, EnumIs, EnumTryAs, IntoStaticStr, EnumDiscriminants, derive_more::From)]
#[strum_discriminants(
    name(ValueKind),
    vis(pub),
    derive(Hash, Display, IntoStaticStr, EnumIter),
    doc = "The variant a [`Value`] holds, without its payload — the Rust analog of the C++ type a `VtValue` \
           carries. One kind per variant, so a scene-description value type (`float3`, `float3[]`) maps to \
           exactly one kind, which [`ValueTypeName::kind`](crate::sdf::ValueTypeName::kind) names. Generated from \
           [`Value`] by strum, so the two can never disagree; `ValueKind::from(&value)` reads a value's kind."
)]
pub enum Value {
    /// None value, only produced by expressions (not directly assignable).
    #[from(skip)]
    None,

    Bool(bool),
    BoolVec(Array<bool>),

    Uchar(u8),
    UcharVec(Array<u8>),

    Int(i32),
    IntVec(Array<i32>),

    Uint(u32),
    UintVec(Array<u32>),

    Int64(i64),
    Int64Vec(Array<i64>),

    Uint64(u64),
    Uint64Vec(Array<u64>),

    Half(f16),
    HalfVec(Array<f16>),

    Float(f32),
    FloatVec(Array<f32>),

    Double(f64),
    DoubleVec(Array<f64>),

    String(String),
    StringVec(Array<String>),

    Token(tf::Token),
    TokenVec(Array<tf::Token>),

    AssetPath(AssetPath),
    AssetPathVec(Array<AssetPath>),

    /// The value of an `opaque` or `group` attribute (C++ `SdfOpaqueValue`).
    /// Such an attribute never authors a value: this variant exists so the
    /// type has a kind and a default, and every authoring tier rejects it.
    /// It is never serialized; each writer reports an error for it.
    #[from(skip)]
    Opaque,

    Quath(gf::Quath),
    Quatf(gf::Quatf),
    Quatd(gf::Quatd),
    QuathVec(Array<gf::Quath>),
    QuatfVec(Array<gf::Quatf>),
    QuatdVec(Array<gf::Quatd>),

    Vec2h(gf::Vec2h),
    Vec2f(gf::Vec2f),
    Vec2d(gf::Vec2d),
    Vec2i(gf::Vec2i),
    Vec2hVec(Array<gf::Vec2h>),
    Vec2fVec(Array<gf::Vec2f>),
    Vec2dVec(Array<gf::Vec2d>),
    Vec2iVec(Array<gf::Vec2i>),

    Vec3h(gf::Vec3h),
    Vec3f(gf::Vec3f),
    Vec3d(gf::Vec3d),
    Vec3i(gf::Vec3i),
    Vec3hVec(Array<gf::Vec3h>),
    Vec3fVec(Array<gf::Vec3f>),
    Vec3dVec(Array<gf::Vec3d>),
    Vec3iVec(Array<gf::Vec3i>),

    Vec4h(gf::Vec4h),
    Vec4f(gf::Vec4f),
    Vec4d(gf::Vec4d),
    Vec4i(gf::Vec4i),
    Vec4hVec(Array<gf::Vec4h>),
    Vec4fVec(Array<gf::Vec4f>),
    Vec4dVec(Array<gf::Vec4d>),
    Vec4iVec(Array<gf::Vec4i>),

    Matrix2d(gf::Mat2d),
    Matrix3d(gf::Mat3d),
    Matrix4d(gf::Mat4d),
    Matrix2dVec(Array<gf::Mat2d>),
    Matrix3dVec(Array<gf::Mat3d>),
    Matrix4dVec(Array<gf::Mat4d>),

    Specifier(Specifier),
    Permission(Permission),
    Variability(Variability),

    Dictionary(Dictionary),

    TokenListOp(TokenListOp),
    StringListOp(StringListOp),
    PathListOp(PathListOp),
    ReferenceListOp(ReferenceListOp),
    IntListOp(IntListOp),
    Int64ListOp(Int64ListOp),
    UIntListOp(UintListOp),
    UInt64ListOp(Uint64ListOp),
    PayloadListOp(PayloadListOp),

    Payload(Payload),
    /// One path, as a C++ `VtValue` holding an `SdfPath`. No value type
    /// names a single path, so neither file format this crate writes holds
    /// one, and a bare [`Path`] does not convert into one implicitly.
    #[from(skip)]
    Path(Path),
    PathVec(Vec<Path>),
    /// Layer-level relocates: `(source, target)` path pairs for namespace remapping.
    Relocates(RelocateList),
    VariantSelectionMap(HashMap<String, String>),
    /// A sample map, ordered as a
    /// [`TimeSampleMap`] is.
    TimeSamples(TimeSampleMap),
    /// A spline: what an attribute's `spline` field holds.
    Spline(ts::Spline),

    LayerOffsetVec(Vec<LayerOffset>),

    #[from(skip)]
    ValueBlock,
    #[from(skip)]
    Value,

    /// Heterogeneous array (C++ `std::vector<VtValue>`). Each element is a
    /// `Value`.
    ValueVec(Vec<Value>),

    #[from(skip)]
    UnregisteredValue(String),
    #[from(skip)]
    UnregisteredValueListOp(StringListOp),
    /// A dictionary authored under a field nothing declares.
    ///
    /// Apart from [`Dictionary`](Self::Dictionary) because the field is what
    /// is unregistered, not the value: a dictionary spells its own types, so
    /// it survives as one, and this is what remembers that no schema asked
    /// for it (C++ wraps the same thing in `SdfUnregisteredValue`).
    #[from(skip)]
    UnregisteredDictionary(Dictionary),

    TimeCode(TimeCode),
    TimeCodeVec(Array<TimeCode>),
    PathExpression(PathExpression),
    PathExpressionVec(Array<PathExpression>),
}

#[cfg(feature = "serde")]
impl serde::Serialize for Value {
    // One arm per variant, grouped and ordered to mirror the `Value` declaration
    // so a new variant has an obvious home. Folding the textually identical arms
    // together would scatter that correspondence.
    #[allow(clippy::match_same_arms)]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{Error, SerializeMap};

        match self {
            Value::None | Value::ValueBlock | Value::Value => serializer.serialize_none(),
            Value::Opaque => Err(S::Error::custom("an opaque value is never serialized")),

            Value::Bool(v) => v.serialize(serializer),
            Value::BoolVec(v) => v.serialize(serializer),
            Value::Uchar(v) => v.serialize(serializer),
            Value::UcharVec(v) => v.serialize(serializer),
            Value::Int(v) => v.serialize(serializer),
            Value::IntVec(v) => v.serialize(serializer),
            Value::Uint(v) => v.serialize(serializer),
            Value::UintVec(v) => v.serialize(serializer),
            Value::Int64(v) => v.serialize(serializer),
            Value::Int64Vec(v) => v.serialize(serializer),
            Value::Uint64(v) => v.serialize(serializer),
            Value::Uint64Vec(v) => v.serialize(serializer),
            Value::Half(v) => v.serialize(serializer),
            Value::HalfVec(v) => v.serialize(serializer),
            Value::Float(v) => v.serialize(serializer),
            Value::FloatVec(v) => v.serialize(serializer),
            Value::Double(v) => v.serialize(serializer),
            Value::DoubleVec(v) => v.serialize(serializer),
            Value::TimeCode(v) => v.serialize(serializer),
            Value::TimeCodeVec(v) => v.serialize(serializer),

            Value::String(v) => v.serialize(serializer),
            Value::PathExpression(v) => v.to_string().serialize(serializer),
            Value::PathExpressionVec(v) => {
                let texts: Vec<String> = v.iter().map(|e| e.to_string()).collect();
                texts.serialize(serializer)
            }
            Value::Token(v) => v.serialize(serializer),
            Value::AssetPath(v) => v.serialize(serializer),
            Value::StringVec(v) => v.serialize(serializer),
            Value::TokenVec(v) => v.serialize(serializer),
            Value::AssetPathVec(v) => v.serialize(serializer),

            Value::Vec2h(v) => v.serialize(serializer),
            Value::Vec3h(v) => v.serialize(serializer),
            Value::Vec4h(v) => v.serialize(serializer),
            Value::Quath(v) => v.serialize(serializer),
            Value::Vec2f(v) => v.serialize(serializer),
            Value::Vec3f(v) => v.serialize(serializer),
            Value::Vec4f(v) => v.serialize(serializer),
            Value::Quatf(v) => v.serialize(serializer),
            Value::Vec2d(v) => v.serialize(serializer),
            Value::Vec3d(v) => v.serialize(serializer),
            Value::Vec4d(v) => v.serialize(serializer),
            Value::Quatd(v) => v.serialize(serializer),
            Value::Vec2i(v) => v.serialize(serializer),
            Value::Vec3i(v) => v.serialize(serializer),
            Value::Vec4i(v) => v.serialize(serializer),

            Value::Vec2hVec(v) => v.serialize(serializer),
            Value::Vec3hVec(v) => v.serialize(serializer),
            Value::Vec4hVec(v) => v.serialize(serializer),
            Value::QuathVec(v) => v.serialize(serializer),
            Value::Vec2fVec(v) => v.serialize(serializer),
            Value::Vec3fVec(v) => v.serialize(serializer),
            Value::Vec4fVec(v) => v.serialize(serializer),
            Value::QuatfVec(v) => v.serialize(serializer),
            Value::Vec2dVec(v) => v.serialize(serializer),
            Value::Vec3dVec(v) => v.serialize(serializer),
            Value::Vec4dVec(v) => v.serialize(serializer),
            Value::QuatdVec(v) => v.serialize(serializer),
            Value::Vec2iVec(v) => v.serialize(serializer),
            Value::Vec3iVec(v) => v.serialize(serializer),
            Value::Vec4iVec(v) => v.serialize(serializer),

            Value::Matrix2d(m) => m.0.chunks(2).collect::<Vec<_>>().serialize(serializer),
            Value::Matrix3d(m) => m.0.chunks(3).collect::<Vec<_>>().serialize(serializer),
            Value::Matrix4d(m) => m.0.chunks(4).collect::<Vec<_>>().serialize(serializer),
            Value::Matrix2dVec(v) => v
                .iter()
                .map(|m| m.0.chunks(2).collect::<Vec<_>>())
                .collect::<Vec<_>>()
                .serialize(serializer),
            Value::Matrix3dVec(v) => v
                .iter()
                .map(|m| m.0.chunks(3).collect::<Vec<_>>())
                .collect::<Vec<_>>()
                .serialize(serializer),
            Value::Matrix4dVec(v) => v
                .iter()
                .map(|m| m.0.chunks(4).collect::<Vec<_>>())
                .collect::<Vec<_>>()
                .serialize(serializer),

            Value::Specifier(v) => v.serialize(serializer),
            Value::Permission(v) => v.serialize(serializer),
            Value::Variability(v) => v.serialize(serializer),
            Value::Dictionary(v) => v.serialize(serializer),

            Value::TokenListOp(v) => v.serialize(serializer),
            Value::StringListOp(v) => v.serialize(serializer),
            Value::PathListOp(v) => v.serialize(serializer),
            Value::ReferenceListOp(v) => v.serialize(serializer),
            Value::IntListOp(v) => v.serialize(serializer),
            Value::Int64ListOp(v) => v.serialize(serializer),
            Value::UIntListOp(v) => v.serialize(serializer),
            Value::UInt64ListOp(v) => v.serialize(serializer),
            Value::PayloadListOp(v) => v.serialize(serializer),

            Value::Payload(v) => v.serialize(serializer),
            Value::Path(v) => v.serialize(serializer),
            Value::PathVec(v) => v.serialize(serializer),
            Value::Relocates(v) => {
                let mut map = serializer.serialize_map(Some(v.len()))?;
                for (src, tgt) in v {
                    map.serialize_entry(src.as_str(), tgt.as_str())?;
                }
                map.end()
            }
            Value::VariantSelectionMap(v) => v.serialize(serializer),
            Value::LayerOffsetVec(v) => v.serialize(serializer),

            Value::ValueVec(v) => v.serialize(serializer),

            Value::UnregisteredValue(v) => v.serialize(serializer),
            Value::UnregisteredValueListOp(v) => v.serialize(serializer),
            Value::UnregisteredDictionary(v) => v.serialize(serializer),

            Value::Spline(v) => v.serialize(serializer),

            // Time samples serialize as a map with string keys.
            Value::TimeSamples(v) => {
                let mut map = serializer.serialize_map(Some(v.len()))?;
                for (time, value) in v {
                    let key = if time.fract() == 0.0 && time.is_finite() {
                        format!("{}", *time as i64)
                    } else {
                        format!("{time}")
                    };
                    map.serialize_entry(&key, value)?;
                }
                map.end()
            }
        }
    }
}

impl Value {
    /// Extracts the payload as `T` if this holds the matching variant, else
    /// `None`. A typed view over the `try_as_*` accessors and the
    /// [`TryFrom<Value>`] impls — e.g. `value.get::<tf::Token>()`. `T = Value`
    /// returns the value unchanged.
    pub fn get<T: TryFrom<Value>>(self) -> Option<T> {
        T::try_from(self).ok()
    }

    /// Whether this holds a type that composes over a weaker value (C++
    /// `VtValue::CanComposeOver`, the types `VtRegisterComposeOver` names):
    /// a dictionary, a path expression, a list op or a time-sample map. A
    /// type question, so a path expression answers `true` whether or not it
    /// references a weaker value.
    pub fn can_compose_over(&self) -> bool {
        matches!(
            self,
            Value::Dictionary(_)
                | Value::PathExpression(_)
                | Value::TokenListOp(_)
                | Value::StringListOp(_)
                | Value::PathListOp(_)
                | Value::ReferenceListOp(_)
                | Value::IntListOp(_)
                | Value::Int64ListOp(_)
                | Value::UIntListOp(_)
                | Value::UInt64ListOp(_)
                | Value::PayloadListOp(_)
                | Value::UnregisteredValueListOp(_)
                | Value::TimeSamples(_)
        )
    }

    /// How many elements this holds, where it holds an array, and `None`
    /// where it holds a single value (C++ `VtValue::GetArraySize`, which
    /// answers zero for both).
    ///
    /// A dictionary answers `None` too: what it holds is named rather than
    /// counted.
    pub fn array_len(&self) -> Option<usize> {
        match self {
            // The arrays no attribute holds, which the scalar/array table has
            // no row for: these carry metadata rather than a value's elements.
            Value::PathVec(items) => Some(items.len()),
            Value::LayerOffsetVec(items) => Some(items.len()),
            Value::ValueVec(items) => Some(items.len()),
            value => value.attribute_array_len(),
        }
    }

    /// This value with `f` applied to it and to every value it holds, or
    /// `None` where nothing changed (C++ `VtValueTryTransform`).
    ///
    /// `f` is asked about this value first, a container included: `Some`
    /// replaces it, and `None` walks into a container's values or leaves any
    /// other value as it stands. The containers walked are a dictionary, a
    /// heterogeneous array and a time-sample map, whose values are walked and
    /// whose times are left alone; a container is rebuilt only where one of
    /// its values changed. The walk reaches a heterogeneous array's elements,
    /// where C++, which registers no transform for a `std::vector<VtValue>`,
    /// does not. An [`UnregisteredDictionary`](Self::UnregisteredDictionary)
    /// is a value like any other, as an `SdfUnregisteredValue` is in C++.
    pub fn try_transform(&self, f: &mut impl FnMut(&Value) -> Option<Value>) -> Option<Value> {
        if let Some(value) = f(self) {
            return Some(value);
        }
        match self {
            Value::Dictionary(entries) => {
                // TODO(perf): the first change clones every entry, the ones
                // about to be replaced included.
                let mut changed: Option<Dictionary> = None;
                for (key, value) in entries.iter() {
                    if let Some(value) = value.try_transform(f) {
                        changed
                            .get_or_insert_with(|| entries.clone())
                            .insert(key.clone(), value);
                    }
                }
                changed.map(Value::Dictionary)
            }
            Value::ValueVec(values) => {
                try_transform_each(values, f, |value| value, |_, value| value).map(Value::ValueVec)
            }
            Value::TimeSamples(samples) => {
                try_transform_each(samples, f, |(_, value)| value, |(time, _), value| (*time, value))
                    .map(Value::TimeSamples)
            }
            _ => None,
        }
    }
}

// Exact extraction: owned conversions that move data out of `Value` without
// cloning, each requiring the exact held variant, which is also the one kind
// the type's `FromValue` accepts. Cross-type coercion (`token` → `string`,
// numeric and vector precision) is the separate, opt-in `Value::cast` tier.

macro_rules! impl_try_from_value {
    // Exact: unwrap the matching variant.
    ($target:ty, $kind:ident, $label:literal) => {
        impl_try_from_value!($target, $kind, $label, |v| v);
    };
    // Unwrap the matching variant, then convert each element via `Into` — used
    // by the `gf`-vector-array conversions (`Vec<Vec3f>` → `Vec<[f32; 3]>`).
    ($target:ty, $kind:ident, $label:literal, map_into) => {
        impl_try_from_value!($target, $kind, $label, |v: Array<_>| v
            .iter()
            .copied()
            .map(Into::into)
            .collect());
    };
    // Unwrap the matching variant, then map it through `$transform` — used by
    // the `gf`-vector-to-fixed-array conversions (`Vec3f` → `[f32; 3]`).
    ($target:ty, $kind:ident, $label:literal, $transform:expr) => {
        impl TryFrom<Value> for $target {
            type Error = CastError;

            fn try_from(value: Value) -> Result<Self, Self::Error> {
                match value {
                    Value::$kind(v) => Ok(($transform)(v)),
                    other => Err(CastError::TypeMismatch {
                        target: $label,
                        actual: (&other).into(),
                    }),
                }
            }
        }

        impl FromValue for $target {
            fn accepts_kind(kind: ValueKind) -> bool {
                kind == ValueKind::$kind
            }
        }
    };
}

/// An attribute array's conversions: into a [`Value`] from a vector, and out
/// of one as an [`Array`] or, copied out where it is shared or a view, as a
/// vector.
macro_rules! impl_array_value {
    ($elem:ty, $kind:ident, $label:literal) => {
        impl From<Vec<$elem>> for Value {
            fn from(items: Vec<$elem>) -> Self {
                Value::$kind(items.into())
            }
        }

        impl_try_from_value!(Array<$elem>, $kind, $label);
        impl_try_from_value!(Vec<$elem>, $kind, $label, Array::into_vec);
    };
}

impl_try_from_value!(bool, Bool, "Bool");
impl_try_from_value!(i32, Int, "Int");
impl_try_from_value!(u32, Uint, "Uint");
impl_try_from_value!(i64, Int64, "Int64");
impl_try_from_value!(u64, Uint64, "Uint64");
impl_try_from_value!(f32, Float, "Float");
impl_try_from_value!(f64, Double, "Double");
impl_try_from_value!(u8, Uchar, "Uchar");
impl_try_from_value!(f16, Half, "Half");
impl_try_from_value!(TimeCode, TimeCode, "TimeCode");
impl_try_from_value!(ts::Spline, Spline, "ts::Spline");
impl_try_from_value!(Path, Path, "Path");
impl_try_from_value!(PathExpression, PathExpression, "PathExpression");
impl_try_from_value!(Specifier, Specifier, "Specifier");
impl_try_from_value!(Variability, Variability, "Variability");
impl_try_from_value!(ReferenceListOp, ReferenceListOp, "ReferenceListOp");
impl_try_from_value!(PayloadListOp, PayloadListOp, "PayloadListOp");
impl_try_from_value!(PathListOp, PathListOp, "PathListOp");
impl_try_from_value!(StringListOp, StringListOp, "StringListOp");
impl_try_from_value!(HashMap<String, String>, VariantSelectionMap, "VariantSelectionMap");

// gf scalar types — trivially unwrap the matching variant.
impl_try_from_value!(gf::Vec2f, Vec2f, "gf::Vec2f");
impl_try_from_value!(gf::Vec2d, Vec2d, "gf::Vec2d");
impl_try_from_value!(gf::Vec2i, Vec2i, "gf::Vec2i");
impl_try_from_value!(gf::Vec2h, Vec2h, "gf::Vec2h");
impl_try_from_value!(gf::Vec3f, Vec3f, "gf::Vec3f");
impl_try_from_value!(gf::Vec3d, Vec3d, "gf::Vec3d");
impl_try_from_value!(gf::Vec3i, Vec3i, "gf::Vec3i");
impl_try_from_value!(gf::Vec3h, Vec3h, "gf::Vec3h");
impl_try_from_value!(gf::Vec4f, Vec4f, "gf::Vec4f");
impl_try_from_value!(gf::Vec4d, Vec4d, "gf::Vec4d");
impl_try_from_value!(gf::Vec4i, Vec4i, "gf::Vec4i");
impl_try_from_value!(gf::Vec4h, Vec4h, "gf::Vec4h");
impl_try_from_value!(gf::Quatf, Quatf, "gf::Quatf");
impl_try_from_value!(gf::Quatd, Quatd, "gf::Quatd");
impl_try_from_value!(gf::Quath, Quath, "gf::Quath");
impl_try_from_value!(gf::Mat2d, Matrix2d, "gf::Mat2d");
impl_try_from_value!(gf::Mat3d, Matrix3d, "gf::Mat3d");
impl_try_from_value!(gf::Mat4d, Matrix4d, "gf::Mat4d");

// gf array types.
impl_array_value!(gf::Vec2f, Vec2fVec, "Vec2fVec");
impl_array_value!(gf::Vec2d, Vec2dVec, "Vec2dVec");
impl_array_value!(gf::Vec2i, Vec2iVec, "Vec2iVec");
impl_array_value!(gf::Vec2h, Vec2hVec, "Vec2hVec");
impl_array_value!(gf::Vec3f, Vec3fVec, "Vec3fVec");
impl_array_value!(gf::Vec3d, Vec3dVec, "Vec3dVec");
impl_array_value!(gf::Vec3i, Vec3iVec, "Vec3iVec");
impl_array_value!(gf::Vec3h, Vec3hVec, "Vec3hVec");
impl_array_value!(gf::Vec4f, Vec4fVec, "Vec4fVec");
impl_array_value!(gf::Vec4d, Vec4dVec, "Vec4dVec");
impl_array_value!(gf::Vec4i, Vec4iVec, "Vec4iVec");
impl_array_value!(gf::Vec4h, Vec4hVec, "Vec4hVec");
impl_array_value!(gf::Quatf, QuatfVec, "QuatfVec");
impl_array_value!(gf::Quatd, QuatdVec, "QuatdVec");
impl_array_value!(gf::Quath, QuathVec, "QuathVec");
impl_array_value!(gf::Mat2d, Matrix2dVec, "Matrix2dVec");
impl_array_value!(gf::Mat3d, Matrix3dVec, "Matrix3dVec");
impl_array_value!(gf::Mat4d, Matrix4dVec, "Matrix4dVec");

// Single-variant string and asset extraction. Coercing `token` → `string`
// is [`Value::cast`]'s job.
impl_try_from_value!(String, String, "String");
impl_try_from_value!(tf::Token, Token, "Token");
impl_array_value!(tf::Token, TokenVec, "TokenVec");
impl_array_value!(String, StringVec, "StringVec");
impl_try_from_value!(AssetPath, AssetPath, "AssetPath");
impl_array_value!(AssetPath, AssetPathVec, "AssetPathVec");

// List ops, relocations, time samples, and layer offsets — composite payloads
// read through the typed spec accessors.
impl_try_from_value!(TokenListOp, TokenListOp, "TokenListOp");
impl_try_from_value!(RelocateList, Relocates, "Relocates");
impl_try_from_value!(TimeSampleMap, TimeSamples, "TimeSamples");
impl_try_from_value!(Vec<LayerOffset>, LayerOffsetVec, "LayerOffsetVec");

// Exact scalar arrays (`float[]`, `int[]`, …). Flattening a single vector
// into a scalar array is a coercion, so it lives in [`Value::cast`].
impl_array_value!(bool, BoolVec, "BoolVec");
impl_array_value!(u8, UcharVec, "UcharVec");
impl_array_value!(i32, IntVec, "IntVec");
impl_array_value!(u32, UintVec, "UintVec");
impl_array_value!(i64, Int64Vec, "Int64Vec");
impl_array_value!(u64, Uint64Vec, "Uint64Vec");
impl_array_value!(f16, HalfVec, "HalfVec");
impl_array_value!(f32, FloatVec, "FloatVec");
impl_array_value!(f64, DoubleVec, "DoubleVec");
impl_array_value!(TimeCode, TimeCodeVec, "TimeCodeVec");
impl_array_value!(PathExpression, PathExpressionVec, "PathExpressionVec");

// `gf` vector/quaternion variants as fixed-size arrays, via the type's `Into`.
// Coercing across element precisions is [`Value::cast`]'s job.
impl_try_from_value!([f32; 2], Vec2f, "gf::Vec2f", Into::into);
impl_try_from_value!([f32; 3], Vec3f, "gf::Vec3f", Into::into);
impl_try_from_value!([f32; 4], Vec4f, "gf::Vec4f", Into::into);
impl_try_from_value!([f64; 2], Vec2d, "gf::Vec2d", Into::into);
impl_try_from_value!([f64; 3], Vec3d, "gf::Vec3d", Into::into);
impl_try_from_value!([f64; 4], Vec4d, "gf::Vec4d", Into::into);

// `gf` vector arrays as arrays of fixed-size arrays.
impl_try_from_value!(Vec<[f32; 2]>, Vec2fVec, "Vec2fVec", map_into);
impl_try_from_value!(Vec<[f32; 3]>, Vec3fVec, "Vec3fVec", map_into);
impl_try_from_value!(Vec<[f32; 4]>, Vec4fVec, "Vec4fVec", map_into);

/// Convert from `&str` to `Value`.
///
/// Used a lot in text parser since all tokens are basically strings.
impl<'a> From<&'a str> for Value {
    fn from(value: &'a str) -> Self {
        Value::String(value.to_string())
    }
}

impl From<[f32; 2]> for Value {
    fn from(v: [f32; 2]) -> Self {
        Value::Vec2f(v.into())
    }
}
impl From<[f32; 3]> for Value {
    fn from(v: [f32; 3]) -> Self {
        Value::Vec3f(v.into())
    }
}
impl From<[f64; 2]> for Value {
    fn from(v: [f64; 2]) -> Self {
        Value::Vec2d(v.into())
    }
}
impl From<[f64; 3]> for Value {
    fn from(v: [f64; 3]) -> Self {
        Value::Vec3d(v.into())
    }
}
impl From<[i32; 2]> for Value {
    fn from(v: [i32; 2]) -> Self {
        Value::Vec2i(v.into())
    }
}
impl From<[i32; 3]> for Value {
    fn from(v: [i32; 3]) -> Self {
        Value::Vec3i(v.into())
    }
}
impl From<[i32; 4]> for Value {
    fn from(v: [i32; 4]) -> Self {
        Value::Vec4i(v.into())
    }
}
impl From<[f64; 16]> for Value {
    fn from(v: [f64; 16]) -> Self {
        Value::Matrix4d(gf::Mat4d(v))
    }
}

// Shorthand constructors for the gf vector and quaternion variants,
// mirroring the `gf::vec3f(x, y, z)` free-function convention.
impl Value {
    pub fn vec2f(x: f32, y: f32) -> Self {
        Self::Vec2f(gf::vec2f(x, y))
    }
    pub fn vec3f(x: f32, y: f32, z: f32) -> Self {
        Self::Vec3f(gf::vec3f(x, y, z))
    }
    pub fn vec4f(x: f32, y: f32, z: f32, w: f32) -> Self {
        Self::Vec4f(gf::vec4f(x, y, z, w))
    }
    pub fn vec2d(x: f64, y: f64) -> Self {
        Self::Vec2d(gf::vec2d(x, y))
    }
    pub fn vec3d(x: f64, y: f64, z: f64) -> Self {
        Self::Vec3d(gf::vec3d(x, y, z))
    }
    pub fn vec4d(x: f64, y: f64, z: f64, w: f64) -> Self {
        Self::Vec4d(gf::vec4d(x, y, z, w))
    }
    pub fn vec2i(x: i32, y: i32) -> Self {
        Self::Vec2i(gf::vec2i(x, y))
    }
    pub fn vec3i(x: i32, y: i32, z: i32) -> Self {
        Self::Vec3i(gf::vec3i(x, y, z))
    }
    pub fn vec4i(x: i32, y: i32, z: i32, w: i32) -> Self {
        Self::Vec4i(gf::vec4i(x, y, z, w))
    }
    pub fn vec2h(x: f16, y: f16) -> Self {
        Self::Vec2h(gf::vec2h(x, y))
    }
    pub fn vec3h(x: f16, y: f16, z: f16) -> Self {
        Self::Vec3h(gf::vec3h(x, y, z))
    }
    pub fn vec4h(x: f16, y: f16, z: f16, w: f16) -> Self {
        Self::Vec4h(gf::vec4h(x, y, z, w))
    }
    pub fn quatf(w: f32, x: f32, y: f32, z: f32) -> Self {
        Self::Quatf(gf::quatf(w, x, y, z))
    }
    pub fn quatd(w: f64, x: f64, y: f64, z: f64) -> Self {
        Self::Quatd(gf::quatd(w, x, y, z))
    }
    pub fn quath(w: f16, x: f16, y: f16, z: f16) -> Self {
        Self::Quath(gf::quath(w, x, y, z))
    }

    /// Builds a [`Value::Token`] from any string-like value, so callers need not
    /// name [`tf::Token`] at the construction site (`Value::token("Mesh")`).
    pub fn token(name: impl Into<tf::Token>) -> Self {
        Self::Token(name.into())
    }

    /// Builds a [`Value::TokenVec`] from any iterator of string-like items —
    /// the counterpart of [`Value::token`] for name lists such as
    /// `primChildren` and `allowedTokens`.
    pub fn token_vec(items: impl IntoIterator<Item = impl Into<tf::Token>>) -> Self {
        Self::TokenVec(items.into_iter().map(Into::into).collect())
    }

    /// Borrows the inner string of a string-like scalar — `asset`, `string`,
    /// or `token` — and `None` for any other variant.
    ///
    /// An asset path may be authored as a plain string or token, so reading
    /// one coerces across all three (the borrowing counterpart to the owned
    /// [`TryFrom<Value>`] for [`String`]). For an `asset` this is the authored
    /// text; its evaluated and resolved paths are on the [`AssetPath`] itself.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::String(s) => Some(s),
            Value::Token(s) => Some(s.as_str()),
            Value::AssetPath(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Coerces this value to `T` through the registered casts, mirroring C++
    /// `VtValue::Cast`: numeric scalars cross-convert (range-checked), `string`
    /// ↔ `token`, and same-dimension vectors/quaternions change precision.
    ///
    /// Unlike `T::try_from` / [`Attribute::get`](crate::usd::Attribute::get),
    /// which require the exact held variant, `cast` is the coercing tier — read
    /// the raw value and cast when the authored type may differ from the wanted
    /// one: `attr.get::<Value>()?.map(|v| v.cast::<f32>()).transpose()?`.
    pub fn cast<T: FromValueCast>(self) -> Result<T, CastError> {
        T::cast_from(self)
    }
}

/// A type that [`Value::cast`] can coerce a [`Value`] into — the Rust side of
/// C++ `VtValue`'s registered cast set. Takes the value by move so a
/// same-variant cast (e.g. `StringVec` to `Vec<String>`) reuses its buffer
/// rather than cloning, matching the owned [`TryFrom<Value>`] it complements.
///
/// The implemented targets are demand-driven — the scalar, string/token, and
/// the specific array/vector shapes current callers read. The set is not the
/// full precision×dimension matrix: a missing target (e.g. `cast::<gf::Vec2f>`)
/// is a compile error, signalling "add the impl when a caller needs it" rather
/// than a silent gap. Add new targets here as the need arises.
pub trait FromValueCast: Sized {
    /// Coerces `value` to `Self`, or reports why it cannot.
    fn cast_from(value: Value) -> Result<Self, CastError>;
}

/// A type an attribute value decodes into exactly, the counterpart of
/// [`FromValueCast`]'s coercions.
///
/// A typed attribute read ([`Attribute::get_at`](crate::usd::Attribute::get_at))
/// asks [`accepts_kind`](Self::accepts_kind) to choose among opinions before
/// converting anything. At the default time an opinion of a kind the type
/// does not accept is passed over, as C++ `UsdAttribute::Get<T>` passes over
/// a value it does not hold, and a winning value of such a kind reads as no
/// value. Conversion, with any validation `try_from` does, runs only on the
/// value that won.
///
/// The crate's own decode types implement it, as do token enums through
/// [`impl_token_value!`](crate::vt::impl_token_value). A downstream type
/// implements it next to its `TryFrom<Value>`.
pub trait FromValue: TryFrom<Value> {
    /// Whether this type accepts a value stored as `kind`.
    ///
    /// Conversion may still reject the value's contents.
    fn accepts_kind(kind: ValueKind) -> bool;
}

/// A raw value accepts every kind.
impl FromValue for Value {
    fn accepts_kind(_kind: ValueKind) -> bool {
        true
    }
}

/// Error returned by [`Value::cast`] and the exact-variant `TryFrom<Value>`
/// conversions.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CastError {
    /// The held variant has no registered cast to the target type.
    #[error("cannot cast {actual} to {target}")]
    TypeMismatch {
        /// The requested target type.
        target: &'static str,
        /// The actual held variant.
        actual: &'static str,
    },
    /// The numeric value is outside the target type's representable range
    /// (faithful to C++ `numeric_cast`).
    #[error("{actual} value is out of range for {target}")]
    OutOfRange {
        /// The requested target type.
        target: &'static str,
        /// The actual held variant.
        actual: &'static str,
    },
}

impl CastError {
    fn mismatch<T>(actual: &'static str) -> Self {
        Self::TypeMismatch {
            target: std::any::type_name::<T>(),
            actual,
        }
    }

    pub(super) fn out_of_range<T>(actual: &'static str) -> Self {
        Self::OutOfRange {
            target: std::any::type_name::<T>(),
            actual,
        }
    }
}

/// Range-checked numeric coercion shared by every scalar `FromValueCast` target.
/// `num_traits::NumCast` is `boost::numeric_cast`: it returns `None` when an
/// integer target overflows, which maps to [`CastError::OutOfRange`].
///
/// Narrowing float conversions (`f64` → `f32`/`f16`) are not range-checked by
/// `NumCast` — they saturate to infinity instead of returning `None` — so a
/// finite source that produces a non-finite result is reported as out of range
/// too. An already-infinite source legitimately stays infinite.
pub(super) fn cast_numeric<T: num_traits::NumCast>(value: Value) -> Result<T, CastError> {
    use num_traits::NumCast;
    let actual: &'static str = (&value).into();
    let src_finite = match &value {
        Value::Half(v) => v.is_finite(),
        Value::Float(v) => v.is_finite(),
        Value::Double(v) => v.is_finite(),
        _ => true,
    };
    let out: Option<T> = match value {
        Value::Uchar(v) => NumCast::from(v),
        Value::Int(v) => NumCast::from(v),
        Value::Uint(v) => NumCast::from(v),
        Value::Int64(v) => NumCast::from(v),
        Value::Uint64(v) => NumCast::from(v),
        Value::Half(v) => NumCast::from(v),
        Value::Float(v) => NumCast::from(v),
        Value::Double(v) => NumCast::from(v),
        Value::Bool(v) => NumCast::from(v as u8),
        _ => return Err(CastError::mismatch::<T>(actual)),
    };
    finite_checked(out, src_finite, actual)
}

/// The tail of every range-checked numeric cast: a `None` from `NumCast` is
/// out of range, and so is a finite source that came out non-finite, since a
/// narrowing float conversion saturates to infinity instead of failing.
pub(super) fn finite_checked<T: num_traits::ToPrimitive>(
    out: Option<T>,
    src_finite: bool,
    actual: &'static str,
) -> Result<T, CastError> {
    let out = out.ok_or_else(|| CastError::out_of_range::<T>(actual))?;
    if src_finite && out.to_f64().is_some_and(|f| !f.is_finite()) {
        return Err(CastError::out_of_range::<T>(actual));
    }
    Ok(out)
}

macro_rules! impl_cast_numeric {
    ($($t:ty),+ $(,)?) => {$(
        impl FromValueCast for $t {
            fn cast_from(value: Value) -> Result<Self, CastError> {
                cast_numeric(value)
            }
        }
    )+};
}

impl_cast_numeric!(u8, i32, u32, i64, u64, f16, f32, f64);

impl FromValueCast for bool {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::Bool(b) => Ok(b),
            other => Err(CastError::mismatch::<bool>((&other).into())),
        }
    }
}

impl FromValueCast for String {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::String(s) => Ok(s),
            Value::Token(t) => Ok(t.into()),
            Value::AssetPath(a) => Ok(a.authored_path),
            other => Err(CastError::mismatch::<String>((&other).into())),
        }
    }
}

impl FromValueCast for tf::Token {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::Token(t) => Ok(t),
            Value::String(s) => Ok(tf::Token::from(s)),
            other => Err(CastError::mismatch::<tf::Token>((&other).into())),
        }
    }
}

impl FromValueCast for Vec<String> {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::StringVec(v) => Ok(v.into_vec()),
            Value::TokenVec(v) => Ok(v.iter().map(|t| t.as_str().to_owned()).collect()),
            Value::AssetPathVec(v) => Ok(v.iter().map(|a| a.authored_path.clone()).collect()),
            other => Err(CastError::mismatch::<Vec<String>>((&other).into())),
        }
    }
}

/// Lifts a `Value`-inspecting helper's `Option` into a cast result, reporting a
/// type mismatch against `R` (the cast's target type) when no conversion applied.
fn require<R, U>(value: &Value, converted: Option<U>) -> Result<U, CastError> {
    converted.ok_or_else(|| CastError::mismatch::<R>(value.into()))
}

/// Widens a vector's components to `f64`, lossless for every element type.
pub(super) fn widen<S: Into<f64>, const N: usize>(components: [S; N]) -> [f64; N] {
    components.map(Into::into)
}

/// Widens a 2-component vector (`i`/`h`/`f`/`d`) to `[f64; 2]`.
pub(super) fn vec2_as_f64(value: &Value) -> Option<[f64; 2]> {
    Some(match value {
        Value::Vec2i(v) => widen(<[i32; 2]>::from(*v)),
        Value::Vec2h(v) => widen(<[f16; 2]>::from(*v)),
        Value::Vec2f(v) => widen(<[f32; 2]>::from(*v)),
        Value::Vec2d(v) => (*v).into(),
        _ => return None,
    })
}

/// Widens a 3-component vector (`i`/`h`/`f`/`d`) to `[f64; 3]`.
pub(super) fn vec3_as_f64(value: &Value) -> Option<[f64; 3]> {
    Some(match value {
        Value::Vec3i(v) => widen(<[i32; 3]>::from(*v)),
        Value::Vec3h(v) => widen(<[f16; 3]>::from(*v)),
        Value::Vec3f(v) => widen(<[f32; 3]>::from(*v)),
        Value::Vec3d(v) => (*v).into(),
        _ => return None,
    })
}

/// Widens a 4-component vector or quaternion to `[f64; 4]`. Quaternions extract
/// in `(w, x, y, z)` order, which gf's `Into<[f64; 4]>` encodes for `Quatf` /
/// `Quatd`; `Quath` widens component by component in that same order.
pub(super) fn vec4_as_f64(value: &Value) -> Option<[f64; 4]> {
    Some(match value {
        Value::Vec4i(v) => widen(<[i32; 4]>::from(*v)),
        Value::Vec4h(v) => widen(<[f16; 4]>::from(*v)),
        Value::Vec4f(v) => widen(<[f32; 4]>::from(*v)),
        Value::Vec4d(v) => (*v).into(),
        Value::Quatf(q) => (*q).into(),
        Value::Quatd(q) => (*q).into(),
        Value::Quath(q) => widen([q.w, q.x, q.y, q.z]),
        _ => return None,
    })
}

impl FromValueCast for [f64; 3] {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        require::<Self, _>(&value, vec3_as_f64(&value))
    }
}

impl FromValueCast for [f64; 4] {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        require::<Self, _>(&value, vec4_as_f64(&value))
    }
}

impl FromValueCast for [f32; 4] {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        let a = require::<Self, _>(&value, vec4_as_f64(&value))?;
        Ok([a[0] as f32, a[1] as f32, a[2] as f32, a[3] as f32])
    }
}

impl FromValueCast for gf::Vec3f {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        let [x, y, z] = require::<Self, _>(&value, vec3_as_f64(&value))?;
        Ok(gf::vec3f(x as f32, y as f32, z as f32))
    }
}

impl FromValueCast for Vec<f32> {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::FloatVec(v) => Ok(v.into_vec()),
            Value::DoubleVec(v) => Ok(v.iter().map(|&d| d as f32).collect()),
            Value::HalfVec(v) => Ok(v.iter().map(|&h| f32::from(h)).collect()),
            Value::Vec2f(v) => Ok(vec![v.x, v.y]),
            Value::Vec3f(v) => Ok(vec![v.x, v.y, v.z]),
            Value::Vec4f(v) => Ok(vec![v.x, v.y, v.z, v.w]),
            other => Err(CastError::mismatch::<Vec<f32>>((&other).into())),
        }
    }
}

impl FromValueCast for Vec<gf::Vec3f> {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::Vec3fVec(v) => Ok(v.into_vec()),
            Value::Vec3dVec(v) => Ok(v
                .iter()
                .map(|&d| gf::vec3f(d.x as f32, d.y as f32, d.z as f32))
                .collect()),
            Value::Vec3hVec(v) => Ok(v
                .iter()
                .map(|&h| gf::vec3f(f32::from(h.x), f32::from(h.y), f32::from(h.z)))
                .collect()),
            other => Err(CastError::mismatch::<Vec<gf::Vec3f>>((&other).into())),
        }
    }
}

impl FromValueCast for Vec<gf::Quatf> {
    fn cast_from(value: Value) -> Result<Self, CastError> {
        match value {
            Value::QuatfVec(v) => Ok(v.into_vec()),
            Value::QuatdVec(v) => Ok(v.iter().map(|&q| q.to_f32()).collect()),
            Value::QuathVec(v) => Ok(v
                .iter()
                .map(|&h| gf::quatf(f32::from(h.w), f32::from(h.x), f32::from(h.y), f32::from(h.z)))
                .collect()),
            other => Err(CastError::mismatch::<Vec<gf::Quatf>>((&other).into())),
        }
    }
}

/// A USD dictionary value (C++ `VtDictionary`): values keyed by name, the
/// payload of [`Value::Dictionary`]. It reads and edits as the map it holds.
///
/// A key path names a value through nested dictionaries, its keys
/// `:`-separated (`render:quality`). Its keys split as C++ `TfStringSplit`
/// splits them, an empty key among them (`a:` names the empty key under
/// `a`), and an empty path names no value.
#[derive(
    Debug, Clone, Default, PartialEq, derive_more::Deref, derive_more::DerefMut, derive_more::From, derive_more::Into,
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize), serde(transparent))]
pub struct Dictionary(HashMap<String, Value>);

impl Dictionary {
    /// An empty dictionary.
    pub fn new() -> Self {
        Self::default()
    }

    /// The value at `key_path`, or `None` where a key is missing or a step
    /// on the way holds no dictionary (C++ `VtDictionary::GetValueAtPath`).
    pub fn get_at(&self, key_path: &str) -> Option<&Value> {
        if key_path.is_empty() {
            return None;
        }
        let mut keys = key_path.split(':');
        let last = keys.next_back()?;
        keys.try_fold(self, |dict, key| dict.get(key)?.try_as_dictionary_ref())?
            .get(last)
    }

    /// Puts `value` at `key_path`, making a dictionary of each step on the
    /// way that does not hold one (C++ `VtDictionary::SetValueAtPath`).
    pub fn set_at(&mut self, key_path: &str, value: Value) {
        if !key_path.is_empty() {
            self.set_keys(&key_path.split(':').collect::<Vec<_>>(), value);
        }
    }

    /// Drops the value at `key_path`, and each dictionary on the way that it
    /// leaves empty (C++ `VtDictionary::EraseValueAtPath`). Returns whether
    /// a value was there.
    pub fn erase_at(&mut self, key_path: &str) -> bool {
        !key_path.is_empty() && self.erase_keys(&key_path.split(':').collect::<Vec<_>>())
    }

    /// Composes `self` over `weaker` in place (C++
    /// `VtDictionaryOverRecursive`): keys `self` holds win, and where both
    /// hold a dictionary at a key, the two are composed recursively. This is
    /// the dictionary combining rule of core spec §12.2.5, shared by value
    /// resolution and by schema prim-definition composition.
    pub fn over(&mut self, weaker: Dictionary) {
        for (key, weaker_value) in weaker.0 {
            match self.0.entry(key) {
                Entry::Occupied(mut entry) => {
                    if let (Value::Dictionary(strong_dict), Value::Dictionary(weak_dict)) =
                        (entry.get_mut(), weaker_value)
                    {
                        strong_dict.over(weak_dict);
                    }
                }
                Entry::Vacant(entry) => {
                    entry.insert(weaker_value);
                }
            }
        }
    }

    /// [`set_at`](Self::set_at) over the keys of a path, at least one.
    fn set_keys(&mut self, keys: &[&str], value: Value) {
        let [key, rest @ ..] = keys else {
            return;
        };
        if rest.is_empty() {
            self.0.insert((*key).to_owned(), value);
            return;
        }
        let entry = self
            .0
            .entry((*key).to_owned())
            .or_insert(Value::Dictionary(Dictionary::new()));
        if !entry.is_dictionary() {
            *entry = Value::Dictionary(Dictionary::new());
        }
        if let Value::Dictionary(nested) = entry {
            nested.set_keys(rest, value);
        }
    }

    /// [`erase_at`](Self::erase_at) over the keys of a path, at least one.
    fn erase_keys(&mut self, keys: &[&str]) -> bool {
        let [key, rest @ ..] = keys else {
            return false;
        };
        if rest.is_empty() {
            return self.0.remove(*key).is_some();
        }
        let Some(Value::Dictionary(nested)) = self.0.get_mut(*key) else {
            return false;
        };
        let erased = nested.erase_keys(rest);
        if nested.is_empty() {
            self.0.remove(*key);
        }
        erased
    }
}

impl<const N: usize> From<[(String, Value); N]> for Dictionary {
    fn from(entries: [(String, Value); N]) -> Self {
        Self(HashMap::from(entries))
    }
}

impl FromIterator<(String, Value)> for Dictionary {
    fn from_iter<I: IntoIterator<Item = (String, Value)>>(entries: I) -> Self {
        Self(entries.into_iter().collect())
    }
}

impl IntoIterator for Dictionary {
    type Item = (String, Value);
    type IntoIter = std::collections::hash_map::IntoIter<String, Value>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a> IntoIterator for &'a Dictionary {
    type Item = (&'a String, &'a Value);
    type IntoIter = std::collections::hash_map::Iter<'a, String, Value>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// `items` with the value each holds transformed through `f`, or `None`
/// where none changed: the walk [`Value::try_transform`] makes over an array
/// of values or of time samples. `value` reaches the value an item holds, and
/// `with` makes the item that holds another value in its place.
fn try_transform_each<T: Clone>(
    items: &[T],
    f: &mut impl FnMut(&Value) -> Option<Value>,
    value: impl Fn(&T) -> &Value,
    with: impl Fn(&T, Value) -> T,
) -> Option<Vec<T>> {
    let mut changed: Option<Vec<T>> = None;
    for (at, item) in items.iter().enumerate() {
        let transformed = value(item).try_transform(f);
        match (&mut changed, transformed) {
            (None, None) => {}
            (None, Some(transformed)) => {
                let mut rebuilt = Vec::with_capacity(items.len());
                rebuilt.extend_from_slice(&items[..at]);
                rebuilt.push(with(item, transformed));
                changed = Some(rebuilt);
            }
            (Some(rebuilt), transformed) => {
                rebuilt.push(transformed.map_or_else(|| item.clone(), |transformed| with(item, transformed)));
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A transform reaches through dictionaries, heterogeneous arrays and
    /// sample maps, rebuilds only the containers on the way to a change, and
    /// answers `None` where nothing changed.
    #[test]
    fn transform_reach() {
        let nested = Value::Dictionary(Dictionary::from([
            (
                "k".to_string(),
                Value::ValueVec(vec![Value::Int(1), Value::TimeSamples(vec![(0.0, Value::Int(2))])]),
            ),
            ("other".to_string(), Value::Float(1.5)),
        ]));
        let double = &mut |value: &Value| match value {
            Value::Int(n) => Some(Value::Int(n * 2)),
            _ => None,
        };
        let expected = Value::Dictionary(Dictionary::from([
            (
                "k".to_string(),
                Value::ValueVec(vec![Value::Int(2), Value::TimeSamples(vec![(0.0, Value::Int(4))])]),
            ),
            ("other".to_string(), Value::Float(1.5)),
        ]));
        assert_eq!(nested.try_transform(double), Some(expected));
        assert_eq!(Value::Float(1.0).try_transform(double), None);
        assert_eq!(nested.try_transform(&mut |_| None), None);

        // A change after the first element keeps the elements before it.
        let late = Value::ValueVec(vec![Value::Float(0.5), Value::Int(3)]);
        assert_eq!(
            late.try_transform(double),
            Some(Value::ValueVec(vec![Value::Float(0.5), Value::Int(6)]))
        );
    }

    /// `f` is asked about a container before what it holds, and a container
    /// it answers for is not walked.
    #[test]
    fn transform_container_first() {
        let dict = Value::Dictionary(Dictionary::from([("t".to_string(), Value::Int(1))]));
        let replaced = dict.try_transform(&mut |value| match value {
            Value::Dictionary(_) => Some(Value::Bool(true)),
            Value::Int(_) => Some(Value::Int(0)),
            _ => None,
        });
        assert_eq!(replaced, Some(Value::Bool(true)));

        // An unregistered dictionary is a value, not a container to walk.
        let unregistered = Value::UnregisteredDictionary(Dictionary::from([("t".to_string(), Value::Int(1))]));
        let ints = &mut |value: &Value| value.is_int().then_some(Value::Int(0));
        assert_eq!(unregistered.try_transform(ints), None);
    }

    /// A key path walks nested dictionaries: a set makes the steps it needs,
    /// replacing a value that is not a dictionary, an erase drops the
    /// dictionaries it empties, an empty key is a key like any other, and an
    /// empty path names nothing.
    #[test]
    fn dictionary_key_paths() {
        let mut dict = Dictionary::new();
        dict.set_at("a:b:c", Value::Int(1));
        dict.set_at("a:d", Value::Int(2));
        assert_eq!(dict.get_at("a:b:c"), Some(&Value::Int(1)));
        assert_eq!(dict.get_at("a:d"), Some(&Value::Int(2)));
        assert_eq!(dict.get_at("a:d:e"), None);

        dict.set_at("a:d:e", Value::Int(3));
        assert_eq!(dict.get_at("a:d:e"), Some(&Value::Int(3)));
        dict.set_at("a::f", Value::Int(4));
        assert_eq!(dict.get_at("a::f"), Some(&Value::Int(4)));
        dict.set_at("", Value::Int(5));
        assert_eq!(dict.get_at(""), None);
        dict.set_at("g:", Value::Int(6));
        assert_eq!(dict.get_at("g:"), Some(&Value::Int(6)));
        assert!(dict.erase_at("g:"));

        assert!(dict.erase_at("a:b:c"));
        assert!(!dict.erase_at("a:b:c"));
        assert_eq!(dict.get_at("a:b"), None);
        assert!(dict.erase_at("a:d:e") && dict.erase_at("a::f"));
        assert!(dict.is_empty());
    }

    /// An array answers how many elements it holds; a single value answers
    /// that it is not an array at all.
    #[test]
    fn len_of_arrays() {
        assert_eq!(Value::FloatVec(vec![1.0, 2.0].into()).array_len(), Some(2));
        assert_eq!(Value::Vec3fVec(Vec::new().into()).array_len(), Some(0));
        assert_eq!(Value::TokenVec(vec![tf::Token::from("a")].into()).array_len(), Some(1));
        // An array no attribute holds still answers, the table it is missing
        // from being about attribute values.
        assert_eq!(Value::PathVec(vec![Path::abs_root()]).array_len(), Some(1));
        assert_eq!(Value::Float(1.0).array_len(), None);
        assert_eq!(Value::None.array_len(), None);
        assert_eq!(
            Value::Dictionary(Dictionary::new()).array_len(),
            None,
            "a dictionary is named, not counted"
        );
    }

    #[test]
    fn kind_of_value() {
        assert_eq!(ValueKind::from(&Value::Float(1.0)), ValueKind::Float);
        assert_eq!(
            ValueKind::from(&Value::Vec3fVec(Vec::new().into())),
            ValueKind::Vec3fVec
        );
        assert_eq!(ValueKind::from(&Value::Opaque), ValueKind::Opaque);
        assert_eq!(<&'static str>::from(ValueKind::Vec3f), "Vec3f");
        assert_eq!(ValueKind::Opaque.to_string(), "Opaque");
    }

    #[test]
    fn test_is() {
        // Basic sanity checks
        assert!(Value::Bool(true).is_bool());
        assert!(!Value::Bool(true).is_bool_vec());

        assert!(Value::Float(1.44).is_float());
        assert!(!Value::Float(1.44).is_bool());
        assert!(!Value::Float(1.44).is_float_vec());

        assert!(Value::PayloadListOp(Default::default()).is_payload_list_op());
        assert!(Value::UnregisteredValue(String::new()).is_unregistered_value());
    }

    #[test]
    fn remap_paths_rewrites_embedded() {
        let p = |s: &str| crate::sdf::path(s).unwrap();
        let remap = |path: &Path| path.replace_prefix(&p("/A"), &p("/B")).unwrap_or_else(|| path.clone());

        // PathListOp: an in-subtree path re-roots, an outside path is untouched.
        let op = Value::PathListOp(PathListOp::explicit([p("/A/Child"), p("/Other")]));
        let items: Vec<String> = op
            .remap_paths(remap)
            .try_as_path_list_op()
            .unwrap()
            .explicit_items()
            .iter()
            .map(|p| p.as_str().to_owned())
            .collect();
        assert_eq!(items, vec!["/B/Child", "/Other"]);

        // A single path is a value, not a field's targets: C++ copies remap
        // by field (`SdfShouldCopyValue`), and no field holds one.
        let path = Value::Path(p("/A/X"));
        assert!(!path.has_embedded_paths());
        assert_eq!(path.remap_paths(remap), path);

        // A PathVec and both endpoints of a Relocates remap.
        let pv = Value::PathVec(vec![p("/A/X")]).remap_paths(remap);
        assert_eq!(pv.try_as_path_vec().unwrap()[0].as_str(), "/B/X");
        let relocates = Value::Relocates(vec![(p("/A/From"), p("/A/To"))]).remap_paths(remap);
        let pairs = relocates.try_as_relocates().unwrap();
        assert_eq!((pairs[0].0.as_str(), pairs[0].1.as_str()), ("/B/From", "/B/To"));

        // A value with no embedded paths is returned unchanged.
        assert_eq!(Value::Int(7).remap_paths(remap), Value::Int(7));
    }

    #[test]
    fn remap_paths_expression() {
        use crate::sdf;

        let p = |s: &str| sdf::path(s).unwrap();
        let remap = |path: &Path| path.replace_prefix(&p("/A"), &p("/B")).unwrap_or_else(|| path.clone());

        // Pattern prefixes and reference paths re-root with the namespace.
        let expr = Value::PathExpression(sdf::PathExpression::parse("/A/Kids// %/A/Sets:heroes"));
        assert!(expr.has_embedded_paths());
        assert_eq!(
            expr.remap_paths(remap).try_as_path_expression().unwrap().to_string(),
            "/B/Kids// %/B/Sets:heroes"
        );

        let vec = Value::PathExpressionVec(vec![sdf::PathExpression::parse("/A/X")].into());
        assert!(vec.has_embedded_paths());
        assert_eq!(
            vec.remap_paths(remap).try_as_path_expression_vec().unwrap()[0].to_string(),
            "/B/X"
        );

        // A dropped path collapses the atom to the empty expression.
        let dropped = Value::PathExpression(sdf::PathExpression::parse("/A/Kids//"))
            .filter_map_paths(|_| None)
            .try_as_path_expression()
            .unwrap();
        assert!(dropped.is_empty());
    }

    #[test]
    fn try_from_scalars() {
        assert!(bool::try_from(Value::Bool(true)).unwrap());
        assert_eq!(i32::try_from(Value::Int(42)).unwrap(), 42);
        assert_eq!(f32::try_from(Value::Float(1.5)).unwrap(), 1.5);
        assert_eq!(f64::try_from(Value::Double(2.5)).unwrap(), 2.5);
        assert_eq!(String::try_from(Value::String("hello".into())).unwrap(), "hello");
        assert_eq!(u8::try_from(Value::Uchar(7)).unwrap(), 7);
        let half = f16::from_f32(0.5);
        assert_eq!(f16::try_from(Value::Half(half)).unwrap(), half);
        assert_eq!(
            TimeCode::try_from(Value::TimeCode(TimeCode(2.0))).unwrap(),
            TimeCode(2.0)
        );
        // Exact extraction does not coerce a token to a string — that is `cast`.
        assert!(String::try_from(Value::Token("tok".into())).is_err());
        // A time code is retimed by layer offsets, so it is not a plain double.
        assert!(f64::try_from(Value::TimeCode(TimeCode(2.0))).is_err());
    }

    #[test]
    fn try_from_gf_types() {
        let v3 = gf::vec3f(1.0, 2.0, 3.0);
        assert_eq!(gf::Vec3f::try_from(Value::Vec3f(v3)).unwrap(), v3);

        let q = gf::quatf(1.0, 0.0, 0.0, 0.0);
        assert_eq!(gf::Quatf::try_from(Value::Quatf(q)).unwrap(), q);

        let m = gf::Mat4d::IDENTITY;
        assert_eq!(gf::Mat4d::try_from(Value::Matrix4d(m)).unwrap(), m);
    }

    #[test]
    fn try_from_fixed_arrays() {
        let v = gf::vec2f(1.0, 2.0);
        assert_eq!(<[f32; 2]>::try_from(Value::Vec2f(v)).unwrap(), [1.0, 2.0]);

        let v = gf::vec3f(1.0, 2.0, 3.0);
        assert_eq!(<[f32; 3]>::try_from(Value::Vec3f(v)).unwrap(), [1.0, 2.0, 3.0]);

        let v = gf::vec4f(1.0, 2.0, 3.0, 4.0);
        assert_eq!(<[f32; 4]>::try_from(Value::Vec4f(v)).unwrap(), [1.0, 2.0, 3.0, 4.0]);

        let v = gf::vec3d(1.0, 2.0, 3.0);
        assert_eq!(<[f64; 3]>::try_from(Value::Vec3d(v)).unwrap(), [1.0, 2.0, 3.0]);
    }

    #[test]
    fn try_from_vec() {
        // Exact extraction takes the array variant only; flattening a single
        // vector into a scalar array is `cast`, not `try_from`.
        assert_eq!(
            Vec::<f32>::try_from(Value::FloatVec(vec![1.0].into())).unwrap(),
            vec![1.0]
        );
        assert!(Vec::<f32>::try_from(Value::Vec3f(gf::vec3f(1.0, 2.0, 3.0))).is_err());

        assert_eq!(
            Vec::<f64>::try_from(Value::DoubleVec(vec![1.0].into())).unwrap(),
            vec![1.0]
        );
        assert!(Vec::<f64>::try_from(Value::Vec2d(gf::vec2d(1.0, 2.0))).is_err());

        assert_eq!(
            Vec::<i32>::try_from(Value::IntVec(vec![1, 2].into())).unwrap(),
            vec![1, 2]
        );
        assert_eq!(Vec::<u32>::try_from(Value::UintVec(vec![3].into())).unwrap(), vec![3]);
        assert_eq!(
            Vec::<i64>::try_from(Value::Int64Vec(vec![-4].into())).unwrap(),
            vec![-4]
        );
        assert_eq!(Vec::<u64>::try_from(Value::Uint64Vec(vec![5].into())).unwrap(), vec![5]);
        assert_eq!(Vec::<u8>::try_from(Value::UcharVec(vec![6].into())).unwrap(), vec![6]);
        assert_eq!(
            Vec::<bool>::try_from(Value::BoolVec(vec![true].into())).unwrap(),
            vec![true]
        );
        let half = f16::from_f32(0.5);
        assert_eq!(
            Vec::<f16>::try_from(Value::HalfVec(vec![half].into())).unwrap(),
            vec![half]
        );
        assert_eq!(
            Vec::<TimeCode>::try_from(Value::TimeCodeVec(vec![TimeCode(3.0)].into())).unwrap(),
            vec![TimeCode(3.0)]
        );

        // The coercing tier still flattens.
        assert_eq!(
            Value::Vec3f(gf::vec3f(1.0, 2.0, 3.0)).cast::<Vec<f32>>().unwrap(),
            vec![1.0, 2.0, 3.0]
        );
    }

    #[test]
    fn try_from_asset_path() {
        let scalar = AssetPath::try_from(Value::AssetPath("./tex.png".into())).unwrap();
        assert_eq!(scalar, AssetPath::new("./tex.png"));

        let array =
            Vec::<AssetPath>::try_from(Value::AssetPathVec(vec!["a.png".into(), "b.png".into()].into())).unwrap();
        assert_eq!(array, vec![AssetPath::new("a.png"), AssetPath::new("b.png")]);

        // A plain string is not an asset path.
        assert!(AssetPath::try_from(Value::String("a.png".into())).is_err());

        // Round-trips back through the authoring `From` impls.
        assert_eq!(Value::from(scalar), Value::AssetPath("./tex.png".into()));
        assert_eq!(
            Value::from(array),
            Value::AssetPathVec(vec!["a.png".into(), "b.png".into()].into())
        );
    }

    #[test]
    fn try_from_wrong_variant() {
        let err = f32::try_from(Value::Int(1)).unwrap_err();
        assert_eq!(err.to_string(), "cannot cast Int to Float");

        let err = gf::Vec3f::try_from(Value::Bool(true)).unwrap_err();
        assert_eq!(err.to_string(), "cannot cast Bool to gf::Vec3f");
    }

    #[test]
    fn cast_numeric_widen_narrow() {
        // Cross-type numeric coercion, both widening and narrowing.
        assert_eq!(Value::Int(42).cast::<f64>().unwrap(), 42.0);
        assert_eq!(Value::Double(2.0).cast::<i32>().unwrap(), 2);
        assert_eq!(Value::Uchar(255).cast::<i32>().unwrap(), 255);
        assert_eq!(Value::Half(f16::from_f32(1.5)).cast::<f32>().unwrap(), 1.5);
    }

    #[test]
    fn cast_out_of_range() {
        // A double beyond i32's range is a range error, not a type error.
        assert!(matches!(
            Value::Double(1e40).cast::<i32>(),
            Err(CastError::OutOfRange { .. })
        ));
        // Narrowing a finite double past f32/f16's range saturates to infinity
        // in `NumCast`; we report it as out of range, not a silent infinity.
        assert!(matches!(
            Value::Double(f64::MAX).cast::<f32>(),
            Err(CastError::OutOfRange { .. })
        ));
        assert!(matches!(
            Value::Float(f32::MAX).cast::<f16>(),
            Err(CastError::OutOfRange { .. })
        ));
        // An already-infinite source stays infinite — that is not an overflow.
        assert_eq!(Value::Double(f64::INFINITY).cast::<f32>().unwrap(), f32::INFINITY);
        // A non-numeric variant is a type mismatch.
        assert!(matches!(
            Value::Bool(true).cast::<gf::Vec3f>(),
            Err(CastError::TypeMismatch { .. })
        ));
    }

    #[test]
    fn cast_string_token() {
        assert_eq!(Value::Token("t".into()).cast::<String>().unwrap(), "t");
        assert_eq!(
            Value::String("s".into()).cast::<tf::Token>().unwrap(),
            tf::Token::new("s")
        );
        assert_eq!(
            Value::TokenVec(vec!["a".into(), "b".into()].into())
                .cast::<Vec<String>>()
                .unwrap(),
            vec!["a".to_string(), "b".to_string()]
        );
    }

    #[test]
    fn cast_vec_precision() {
        // Same-dimension precision cast: a double vector reads as Vec3f.
        assert_eq!(
            Value::Vec3d(gf::vec3d(1.0, 2.0, 3.0)).cast::<gf::Vec3f>().unwrap(),
            gf::vec3f(1.0, 2.0, 3.0)
        );
        // [f64; 3] widens a float vector.
        assert_eq!(
            Value::Vec3f(gf::vec3f(1.0, 2.0, 3.0)).cast::<[f64; 3]>().unwrap(),
            [1.0, 2.0, 3.0]
        );
    }

    #[test]
    fn cast_quat_wxyz_order() {
        // [f64; 4] from a quaternion is (w, x, y, z).
        let q = gf::quatf(1.0, 2.0, 3.0, 4.0);
        assert_eq!(Value::Quatf(q).cast::<[f64; 4]>().unwrap(), [1.0, 2.0, 3.0, 4.0]);
    }

    #[test]
    fn cast_quat_array_precision() {
        // A quaternion array reads as Vec<Quatf> from either other precision,
        // component order kept, and a non-quaternion array does not.
        let doubles = vec![gf::quatd(1.0, 2.0, 3.0, 4.0)];
        assert_eq!(
            Value::QuatdVec(doubles.into()).cast::<Vec<gf::Quatf>>().unwrap(),
            vec![gf::quatf(1.0, 2.0, 3.0, 4.0)]
        );
        let halves = vec![gf::quath(gf::f16::ONE, gf::f16::ZERO, gf::f16::ZERO, gf::f16::ZERO)];
        assert_eq!(
            Value::QuathVec(halves.into()).cast::<Vec<gf::Quatf>>().unwrap(),
            vec![gf::quatf(1.0, 0.0, 0.0, 0.0)]
        );
        assert!(Value::FloatVec(vec![1.0].into()).cast::<Vec<gf::Quatf>>().is_err());
    }

    #[test]
    fn from_gf_roundtrip() {
        let v = gf::vec3f(1.0, 2.0, 3.0);
        assert_eq!(Value::from(v), Value::Vec3f(v));

        let m = gf::Mat4d::IDENTITY;
        assert_eq!(Value::from(m), Value::Matrix4d(m));
    }

    #[test]
    fn path_expression_round_trip() {
        use crate::sdf;

        let expr = sdf::PathExpression::parse("/World//");
        let value = Value::from(expr.clone());
        assert_eq!(value, Value::PathExpression(expr.clone()));
        assert_eq!(sdf::PathExpression::try_from(value).unwrap(), expr);

        let exprs = vec![expr];
        let value = Value::from(exprs.clone());
        assert_eq!(Vec::<sdf::PathExpression>::try_from(value).unwrap(), exprs);
    }
}
