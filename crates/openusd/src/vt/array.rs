//! The scalar/array pairing of the attribute value kinds (C++ `VtIsArray`,
//! `VtArray::ElementType`), and what it answers about a [`Value`].

use bytemuck::Zeroable;

use super::{Value, ValueKind};
use crate::gf::{self, f16};
use crate::{sdf, tf};

/// The scalar/array pairing of the attribute kinds, written once.
macro_rules! array_pairs {
    ($($scalar:ident => $array:ident),* $(,)?) => {
        impl ValueKind {
            /// The kind of an array of this scalar kind; `None` for `Opaque`,
            /// for an array kind, and for every kind no attribute holds.
            pub const fn array_kind(self) -> Option<ValueKind> {
                match self {
                    $(ValueKind::$scalar => Some(ValueKind::$array),)*
                    _ => None,
                }
            }

            /// The element kind of this array kind; `None` for a scalar and for
            /// every kind that is not an attribute array (`PathVec`, `ValueVec`
            /// and `LayerOffsetVec` hold metadata, not attribute values).
            pub const fn element_kind(self) -> Option<ValueKind> {
                match self {
                    $(ValueKind::$array => Some(ValueKind::$scalar),)*
                    _ => None,
                }
            }

            /// Whether a value of this kind is one of C++ `VT_VALUE_TYPES`,
            /// the types `VtVisitValue` dispatches on, or an array of one.
            /// The kinds Sdf defines (`SdfTimeCode`, `SdfAssetPath`,
            /// `SdfPathExpression`, paths, list ops) and the metadata kinds
            /// are not.
            pub const fn is_vt_value_type(self) -> bool {
                let element = match self.element_kind() {
                    Some(element) => element,
                    None => self,
                };
                !matches!(element, ValueKind::TimeCode | ValueKind::AssetPath | ValueKind::PathExpression)
                    && element.array_kind().is_some()
            }

            /// The empty array of an array kind.
            pub(crate) fn empty_array(self) -> Option<Value> {
                match self {
                    $(ValueKind::$array => Some(Value::$array(Vec::new())),)*
                    _ => None,
                }
            }
        }

        impl Value {
            /// How many elements an attribute array holds, which
            /// [`array_len`](Value::array_len) answers for every array.
            pub(super) fn attribute_array_len(&self) -> Option<usize> {
                match self {
                    $(Value::$array(items) => Some(items.len()),)*
                    _ => None,
                }
            }

            /// The attribute array made of this one's elements at `positions`,
            /// in the order given, a position repeated as often as it is
            /// named.
            ///
            /// `None` when this value is not an attribute array, or when a
            /// position lies past its end.
            ///
            // TODO(perf): collecting through `Option` hides the iterator's
            // length, so the output grows by doubling. A caller that knows
            // every position is in range could gather into a vector sized
            // up front.
            pub fn gather(&self, positions: impl IntoIterator<Item = usize>) -> Option<Value> {
                match self {
                    $(Value::$array(items) => positions
                        .into_iter()
                        .map(|at| items.get(at).cloned())
                        .collect::<Option<Vec<_>>>()
                        .map(Value::$array),)*
                    _ => None,
                }
            }

            /// The attribute array made of this one's elements at `positions`,
            /// as [`gather`](Value::gather) makes it, with the element type's
            /// value-initialized element (C++ `T()`) at a position past the
            /// end: zero for a number, vector, quaternion or matrix, empty for
            /// a string, token or asset path.
            ///
            /// `None` when this value is not an attribute array.
            pub fn gather_or_init(&self, positions: impl IntoIterator<Item = usize>) -> Option<Value> {
                match self {
                    $(Value::$array(items) => Some(Value::$array(
                        positions
                            .into_iter()
                            .map(|at| items.get(at).cloned().unwrap_or_else(ValueInit::value_init))
                            .collect(),
                    )),)*
                    _ => None,
                }
            }
        }
    };
}

array_pairs! {
    Bool => BoolVec,
    Uchar => UcharVec,
    Int => IntVec,
    Uint => UintVec,
    Int64 => Int64Vec,
    Uint64 => Uint64Vec,
    Half => HalfVec,
    Float => FloatVec,
    Double => DoubleVec,
    TimeCode => TimeCodeVec,
    String => StringVec,
    Token => TokenVec,
    AssetPath => AssetPathVec,
    PathExpression => PathExpressionVec,
    Vec2i => Vec2iVec,
    Vec2h => Vec2hVec,
    Vec2f => Vec2fVec,
    Vec2d => Vec2dVec,
    Vec3i => Vec3iVec,
    Vec3h => Vec3hVec,
    Vec3f => Vec3fVec,
    Vec3d => Vec3dVec,
    Vec4i => Vec4iVec,
    Vec4h => Vec4hVec,
    Vec4f => Vec4fVec,
    Vec4d => Vec4dVec,
    Quath => QuathVec,
    Quatf => QuatfVec,
    Quatd => QuatdVec,
    Matrix2d => Matrix2dVec,
    Matrix3d => Matrix3dVec,
    Matrix4d => Matrix4dVec,
}

/// An array element type's value-initialized element, as C++ `T()` makes it.
trait ValueInit {
    fn value_init() -> Self;
}

/// The element types whose [`Default`] is their value-initialized element.
macro_rules! value_init_default {
    ($($ty:ty),* $(,)?) => {
        $(impl ValueInit for $ty {
            fn value_init() -> Self {
                Self::default()
            }
        })*
    };
}

value_init_default! {
    bool, u8, i32, u32, i64, u64, f16, f32, f64, String, tf::Token, sdf::AssetPath, sdf::TimeCode,
    sdf::PathExpression, gf::Vec2i, gf::Vec2h, gf::Vec2f, gf::Vec2d, gf::Vec3i, gf::Vec3h, gf::Vec3f, gf::Vec3d,
    gf::Vec4i, gf::Vec4h, gf::Vec4f, gf::Vec4d, gf::Quath, gf::Quatf, gf::Quatd,
}

/// The matrices, whose [`Default`] is the identity: a `GfMatrix`'s defaulted
/// constructor value-initializes it to zero.
macro_rules! value_init_zeroed {
    ($($ty:ty),* $(,)?) => {
        $(impl ValueInit for $ty {
            fn value_init() -> Self {
                Self::zeroed()
            }
        })*
    };
}

value_init_zeroed! { gf::Mat2d, gf::Mat3d, gf::Mat4d }

#[cfg(test)]
mod tests {
    use strum::IntoEnumIterator;

    use super::*;
    use crate::tf;

    /// Positions are read in the order given, and one named twice is read
    /// twice.
    #[test]
    fn gather_repeats_elements() {
        let values = Value::IntVec(vec![10, 20, 30]);
        assert_eq!(values.gather([2, 0, 0, 1]), Some(Value::IntVec(vec![30, 10, 10, 20])));
        assert_eq!(values.gather([]), Some(Value::IntVec(Vec::new())));
    }

    /// One position past the end fails the whole gather.
    #[test]
    fn gather_out_of_range() {
        let values = Value::FloatVec(vec![1.0, 2.0]);
        assert_eq!(values.gather([0, 2]), None);
        assert_eq!(Value::FloatVec(Vec::new()).gather([0]), None);
    }

    /// A position past the end reads the element type's default, and the
    /// other positions read as `gather` reads them.
    #[test]
    fn gather_or_init_fills() {
        let values = Value::TokenVec(vec![tf::Token::new("a"), tf::Token::new("b")]);
        assert_eq!(
            values.gather_or_init([1, 2, 0]),
            Some(Value::TokenVec(vec![
                tf::Token::new("b"),
                tf::Token::default(),
                tf::Token::new("a")
            ]))
        );
        assert_eq!(Value::Int(1).gather_or_init([0]), None);
    }

    /// A matrix past the end reads zero, as C++ value-initializes a
    /// `GfMatrix`, not the identity its `Default` is.
    #[test]
    fn gather_or_init_matrix_zero() {
        let values = Value::Matrix4dVec(vec![gf::Mat4d::default()]);
        assert_eq!(
            values.gather_or_init([1, 0]),
            Some(Value::Matrix4dVec(vec![gf::Mat4d::zeroed(), gf::Mat4d::default()]))
        );
    }

    /// A scalar holds no elements to gather, and neither does an array no
    /// attribute holds.
    #[test]
    fn gather_non_array() {
        assert_eq!(Value::Int(1).gather([0]), None);
        assert_eq!(Value::PathVec(Vec::new()).gather([]), None);
    }

    /// Every attribute array kind gathers, and into an array of its own kind.
    #[test]
    fn gather_every_kind() {
        let arrays: Vec<Value> = ValueKind::iter().filter_map(ValueKind::empty_array).collect();
        assert_eq!(arrays.len(), 32);
        for array in arrays {
            let gathered = array.gather([]).expect("an attribute array gathers");
            assert_eq!(ValueKind::from(&gathered), ValueKind::from(&array));
        }
    }

    /// The Vt kinds and their arrays are Vt value types; the Sdf kinds and
    /// the metadata kinds are not.
    #[test]
    fn vt_value_types() {
        assert!(ValueKind::Float.is_vt_value_type());
        assert!(ValueKind::Matrix4dVec.is_vt_value_type());
        assert!(ValueKind::TokenVec.is_vt_value_type());
        assert!(!ValueKind::TimeCodeVec.is_vt_value_type());
        assert!(!ValueKind::AssetPath.is_vt_value_type());
        assert!(!ValueKind::PathExpressionVec.is_vt_value_type());
        assert!(!ValueKind::PathVec.is_vt_value_type());
        assert!(!ValueKind::Dictionary.is_vt_value_type());
    }
}
