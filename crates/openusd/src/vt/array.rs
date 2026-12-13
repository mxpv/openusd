//! [`Array`] (C++ `VtArray`), the array an attribute value holds, and the
//! scalar/array pairing of the attribute value kinds (C++ `VtIsArray`,
//! `VtArray::ElementType`), with what it answers about a [`Value`].

use std::borrow::Borrow;
use std::fmt;
use std::ops::Deref;
use std::slice;
use std::sync::Arc;
use std::vec;

use bytemuck::{Pod, Zeroable};

use super::{Value, ValueKind};
use crate::gf::{self, f16};
use crate::{ar, sdf, tf};

/// The array an attribute value holds (C++ `VtArray`): a slice of `T` that
/// clones without copying its elements.
///
/// The elements are either held by the array, shared between its clones
/// until one of them changes them ([`make_mut`](Self::make_mut) copies them
/// out first, as C++ `VtArray` detaches), or read in place from bytes a
/// [`ar::SharedBuffer`] views ([`view`](Self::view)), such as the elements a
/// mapped `usdc` layer stores. A view keeps its bytes alive.
pub struct Array<T>(Repr<T>);

/// Where an [`Array`]'s elements live.
enum Repr<T> {
    /// Elements the array holds, shared between its clones.
    Owned(Arc<Vec<T>>),
    /// Elements read from `bytes` in place, through `cast`, which
    /// [`Array::view`] checked succeeds on them.
    View {
        bytes: ar::SharedBuffer,
        cast: fn(&[u8]) -> &[T],
    },
}

impl<T> Array<T> {
    /// An empty array.
    pub fn new() -> Self {
        Array(Repr::Owned(Arc::default()))
    }

    /// The elements as a slice.
    pub fn as_slice(&self) -> &[T] {
        match &self.0 {
            Repr::Owned(items) => items,
            Repr::View { bytes, cast } => cast(bytes),
        }
    }

    /// Whether the elements are read in place from a [`ar::SharedBuffer`].
    pub fn is_view(&self) -> bool {
        matches!(self.0, Repr::View { .. })
    }

    /// The array of `f` applied to each element. When this array holds its
    /// elements alone, the result takes over their storage where `U` has the
    /// size and alignment of `T`; otherwise the elements are read in place.
    pub fn map<U>(self, mut f: impl FnMut(&T) -> U) -> Array<U> {
        match self.0 {
            Repr::Owned(items) => match Arc::try_unwrap(items) {
                Ok(items) => items.into_iter().map(|item| f(&item)).collect(),
                Err(shared) => shared.iter().map(f).collect(),
            },
            Repr::View { bytes, cast } => cast(&bytes).iter().map(f).collect(),
        }
    }
}

impl<T: Pod> Array<T> {
    /// The elements `bytes` holds, read in place: `None` when the bytes are
    /// not aligned to `T` or are not a whole number of elements.
    pub fn view(bytes: ar::SharedBuffer) -> Option<Self> {
        bytemuck::try_cast_slice::<u8, T>(&bytes).ok()?;
        Some(Array(Repr::View {
            bytes,
            cast: bytemuck::cast_slice::<u8, T>,
        }))
    }
}

impl<T: Clone> Array<T> {
    /// The elements to change in place, held by this array alone: copied
    /// out of a view or out of the storage clones share first (C++
    /// `VtArray::_DetachIfNotUnique`).
    pub fn make_mut(&mut self) -> &mut Vec<T> {
        if let Repr::View { .. } = self.0 {
            self.0 = Repr::Owned(Arc::new(self.as_slice().to_vec()));
        }
        match &mut self.0 {
            Repr::Owned(items) => Arc::make_mut(items),
            Repr::View { .. } => unreachable!("a view was copied out above"),
        }
    }

    /// The elements as a vector, moved out when this array holds them alone
    /// and copied otherwise.
    pub fn into_vec(self) -> Vec<T> {
        match self.0 {
            Repr::Owned(items) => Arc::try_unwrap(items).unwrap_or_else(|shared| (*shared).clone()),
            Repr::View { bytes, cast } => cast(&bytes).to_vec(),
        }
    }
}

impl<T> Deref for Array<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> AsRef<[T]> for Array<T> {
    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T> Borrow<[T]> for Array<T> {
    fn borrow(&self) -> &[T] {
        self
    }
}

impl<T> Clone for Array<T> {
    fn clone(&self) -> Self {
        Array(match &self.0 {
            Repr::Owned(items) => Repr::Owned(Arc::clone(items)),
            Repr::View { bytes, cast } => Repr::View {
                bytes: bytes.clone(),
                cast: *cast,
            },
        })
    }
}

impl<T> Default for Array<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: fmt::Debug> fmt::Debug for Array<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T> From<Vec<T>> for Array<T> {
    fn from(items: Vec<T>) -> Self {
        Array(Repr::Owned(Arc::new(items)))
    }
}

impl<T: Clone> From<&[T]> for Array<T> {
    fn from(items: &[T]) -> Self {
        items.to_vec().into()
    }
}

impl<T, const N: usize> From<[T; N]> for Array<T> {
    fn from(items: [T; N]) -> Self {
        Vec::from(items).into()
    }
}

impl<T: Clone> From<Array<T>> for Vec<T> {
    fn from(array: Array<T>) -> Self {
        array.into_vec()
    }
}

impl<T> FromIterator<T> for Array<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        items.into_iter().collect::<Vec<_>>().into()
    }
}

impl<'a, T> IntoIterator for &'a Array<T> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<T: Clone> IntoIterator for Array<T> {
    type Item = T;
    type IntoIter = vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<T: PartialEq<U>, U> PartialEq<Array<U>> for Array<T> {
    fn eq(&self, other: &Array<U>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Array<T> {}

impl<T: PartialEq<U>, U> PartialEq<Vec<U>> for Array<T> {
    fn eq(&self, other: &Vec<U>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U> PartialEq<[U]> for Array<T> {
    fn eq(&self, other: &[U]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq<U>, U> PartialEq<&[U]> for Array<T> {
    fn eq(&self, other: &&[U]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq<U>, U, const N: usize> PartialEq<[U; N]> for Array<T> {
    fn eq(&self, other: &[U; N]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq<U>, U> PartialEq<Array<U>> for Vec<T> {
    fn eq(&self, other: &Array<U>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

#[cfg(feature = "serde")]
impl<T: serde::Serialize> serde::Serialize for Array<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.as_slice().serialize(serializer)
    }
}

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
                    $(ValueKind::$array => Some(Value::$array(Array::new())),)*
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
            pub fn gather(&self, positions: impl IntoIterator<Item = usize>) -> Option<Value> {
                match self {
                    $(Value::$array(items) => {
                        let items = items.as_slice();
                        let positions = positions.into_iter();
                        // Reserves at most the source length: an unbounded
                        // range reports `usize::MAX` as its lower bound.
                        let mut gathered = Vec::with_capacity(positions.size_hint().0.min(items.len()));
                        for at in positions {
                            gathered.push(items.get(at)?.clone());
                        }
                        Some(Value::$array(gathered.into()))
                    })*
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
                    $(Value::$array(items) => {
                        let items = items.as_slice();
                        Some(Value::$array(
                            positions
                                .into_iter()
                                .map(|at| items.get(at).cloned().unwrap_or_else(ValueInit::value_init))
                                .collect(),
                        ))
                    })*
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
    use std::ptr;

    use strum::IntoEnumIterator;

    use super::*;
    use crate::tf;

    /// The bytes of `values` behind a buffer.
    fn buffer(values: &[f32]) -> ar::SharedBuffer {
        ar::tests::recording_source(bytemuck::cast_slice(values).to_vec(), true).0
    }

    /// A view reads the elements in place. Changing one copies them out and
    /// leaves the clone taken before the change as it was.
    #[test]
    fn view_detaches_on_change() {
        let mut array = Array::<f32>::view(buffer(&[1.0, 2.0, 3.0])).expect("aligned");
        assert!(array.is_view());
        let before = array.clone();
        array.make_mut()[0] = 9.0;
        assert!(!array.is_view());
        assert_eq!(array, [9.0, 2.0, 3.0]);
        assert_eq!(before, [1.0, 2.0, 3.0]);
    }

    /// Bytes not aligned to the element, or not a whole number of elements,
    /// are refused.
    #[test]
    fn view_refuses_misfit() {
        let bytes = buffer(&[1.0, 2.0, 3.0]);
        assert!(Array::<f32>::view(bytes.slice(1..9).expect("in range")).is_none());
        assert!(Array::<f32>::view(bytes.slice(0..6).expect("in range")).is_none());
    }

    /// `map` reads the same elements from a held array, a shared one and a
    /// view, and leaves a shared array's other clone as it was.
    #[test]
    fn map_each_storage() {
        let held = Array::from(vec![1_u32, 2, 3]);
        assert_eq!(held.map(|&v| v as i32 * 2), [2, 4, 6]);

        let shared = Array::from(vec![1_u32, 2, 3]);
        let other = shared.clone();
        assert_eq!(shared.map(|&v| v + 1), [2, 3, 4]);
        assert_eq!(other, [1, 2, 3]);

        let view = Array::<f32>::view(buffer(&[1.0, 2.0])).expect("aligned");
        assert_eq!(view.map(|&v| v as f64), [1.0, 2.0]);
    }

    /// A clone of a held array shares its elements until one of them changes.
    #[test]
    fn clone_shares_until_change() {
        let mut array = Array::from(vec![1, 2, 3]);
        let shared = array.clone();
        assert!(ptr::eq(array.as_slice(), shared.as_slice()));
        array.make_mut().push(4);
        assert_eq!(shared, [1, 2, 3]);
        assert_eq!(array, [1, 2, 3, 4]);
    }

    /// Positions are read in the order given, and one named twice is read
    /// twice.
    #[test]
    fn gather_repeats_elements() {
        let values = Value::IntVec(vec![10, 20, 30].into());
        assert_eq!(
            values.gather([2, 0, 0, 1]),
            Some(Value::IntVec(vec![30, 10, 10, 20].into()))
        );
        assert_eq!(values.gather([]), Some(Value::IntVec(Vec::new().into())));
    }

    /// One position past the end fails the whole gather.
    #[test]
    fn gather_out_of_range() {
        let values = Value::FloatVec(vec![1.0, 2.0].into());
        assert_eq!(values.gather([0, 2]), None);
        assert_eq!(values.gather(0..), None);
        assert_eq!(Value::FloatVec(Vec::new().into()).gather([0]), None);
    }

    /// A position past the end reads the element type's default, and the
    /// other positions read as `gather` reads them.
    #[test]
    fn gather_or_init_fills() {
        let values = Value::TokenVec(vec![tf::Token::new("a"), tf::Token::new("b")].into());
        assert_eq!(
            values.gather_or_init([1, 2, 0]),
            Some(Value::TokenVec(
                vec![tf::Token::new("b"), tf::Token::default(), tf::Token::new("a")].into()
            ))
        );
        assert_eq!(Value::Int(1).gather_or_init([0]), None);
    }

    /// A matrix past the end reads zero, as C++ value-initializes a
    /// `GfMatrix`, not the identity its `Default` is.
    #[test]
    fn gather_or_init_matrix_zero() {
        let values = Value::Matrix4dVec(vec![gf::Mat4d::default()].into());
        assert_eq!(
            values.gather_or_init([1, 0]),
            Some(Value::Matrix4dVec(
                vec![gf::Mat4d::zeroed(), gf::Mat4d::default()].into()
            ))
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
