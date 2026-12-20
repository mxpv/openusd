//! `GfQuat` — unit-quaternion rotation types.
//!
//! Quaternions are stored as `(w, x, y, z)` with `w` the real (scalar)
//! part — matching `GfQuatf`'s constructor order and the layout USD uses
//! in `Quatf`, `Quatd`, and `Quath` attribute values.
//!
//! `From<[T; 4]>` and `From<Quat*> for [T; 4]` bridge to the raw array
//! representation used by `vt::Value`.

use std::ops::Mul;

use derive_more::{Add, AddAssign, Sub};

use super::f16;
use super::{MIN_VECTOR_LENGTH, Vec3d};

/// Single-precision quaternion (`GfQuatf`). Layout: `(w, x, y, z)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, bytemuck::Pod, bytemuck::Zeroable)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(from = "[f32; 4]", into = "[f32; 4]"))]
pub struct Quatf {
    pub w: f32,
    pub x: f32,
    pub y: f32,
    pub z: f32,
}

impl Quatf {
    pub const IDENTITY: Quatf = Quatf {
        w: 1.0,
        x: 0.0,
        y: 0.0,
        z: 0.0,
    };

    /// Returns a normalized copy, or the identity quaternion if the
    /// magnitude is below [`MIN_VECTOR_LENGTH`] (C++ `GetNormalized`).
    ///
    /// The arithmetic is C++'s. The length is taken in single precision,
    /// summing the imaginary components before the real one, so a component
    /// whose square leaves the `f32` range takes the length to zero or
    /// infinity. The real part is divided by the length and the imaginary
    /// part scaled by its double-precision reciprocal.
    pub fn normalize(self) -> Self {
        let length = (self.x * self.x + self.y * self.y + self.z * self.z + self.w * self.w).sqrt();
        if length < MIN_VECTOR_LENGTH as f32 {
            return Self::IDENTITY;
        }
        let reciprocal = 1.0 / f64::from(length);
        let scale = |c: f32| (f64::from(c) * reciprocal) as f32;
        Self {
            w: self.w / length,
            x: scale(self.x),
            y: scale(self.y),
            z: scale(self.z),
        }
    }

    /// Spherical linear interpolation toward `other` at parameter `t`, as
    /// C++ `GfSlerp(double, GfQuatf, GfQuatf)` computes it.
    ///
    /// Takes the shorter arc, toward `-other` when the dot product is
    /// negative. Like C++, the angle is held in single precision and each
    /// weight is narrowed to `f32` before it scales a quaternion. At `t = 0`
    /// and `t = 1` the result can differ from the endpoint by that rounding.
    pub fn slerp(self, other: Self, t: f64) -> Self {
        let dot = self.x * other.x + self.y * other.y + self.z * other.z;
        let (s0, s1) = slerp_weights(f64::from(dot + self.w * other.w), t, |cos| {
            let theta = cos.acos() as f32;
            (f64::from(theta), f64::from(theta.sin()))
        });
        let (s0, s1) = (s0 as f32, s1 as f32);
        Self {
            w: s0 * self.w + s1 * other.w,
            x: s0 * self.x + s1 * other.x,
            y: s0 * self.y + s1 * other.y,
            z: s0 * self.z + s1 * other.z,
        }
    }
}

impl From<[f32; 4]> for Quatf {
    #[inline]
    fn from([w, x, y, z]: [f32; 4]) -> Self {
        Self { w, x, y, z }
    }
}

impl From<Quatf> for [f32; 4] {
    #[inline]
    fn from(q: Quatf) -> Self {
        [q.w, q.x, q.y, q.z]
    }
}

/// Double-precision quaternion (`GfQuatd`). Layout: `(w, x, y, z)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Add, AddAssign, Sub, bytemuck::Pod, bytemuck::Zeroable)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(from = "[f64; 4]", into = "[f64; 4]"))]
pub struct Quatd {
    pub w: f64,
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

impl Quatd {
    pub const IDENTITY: Quatd = Quatd {
        w: 1.0,
        x: 0.0,
        y: 0.0,
        z: 0.0,
    };

    /// The quaternion with every component zero (C++ `GetZero`).
    pub const ZERO: Quatd = Quatd {
        w: 0.0,
        x: 0.0,
        y: 0.0,
        z: 0.0,
    };

    /// The quaternion with real part `real` and imaginary part `imaginary`.
    pub fn new(real: f64, imaginary: Vec3d) -> Self {
        Self {
            w: real,
            x: imaginary.x,
            y: imaginary.y,
            z: imaginary.z,
        }
    }

    /// The imaginary part, `(x, y, z)` (C++ `GetImaginary`).
    pub fn imaginary(self) -> Vec3d {
        Vec3d {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    /// The dot product of the two quaternions' four components (C++
    /// `GfDot`).
    pub fn dot(self, other: Self) -> f64 {
        self.w * other.w + self.imaginary().dot(other.imaginary())
    }

    /// The length (C++ `GetLength`).
    pub fn length(self) -> f64 {
        self.dot(self).sqrt()
    }

    /// The quaternion with its imaginary part negated (C++ `GetConjugate`).
    pub fn conjugate(self) -> Self {
        Self::new(self.w, -self.imaginary())
    }

    /// `point` rotated by the quaternion, `q · (0, point) · q⁻¹` (C++
    /// `Transform`). A quaternion of any nonzero length rotates without
    /// scaling: the result is divided by its squared length.
    pub fn transform(self, point: Vec3d) -> Vec3d {
        let imaginary = self.imaginary();
        let dot = imaginary.dot(imaginary);
        let square = self.w * self.w;
        (imaginary * (2.0 * imaginary.dot(point)) + point * (square - dot) + imaginary.cross(point) * (2.0 * self.w))
            * (1.0 / (square + dot))
    }

    /// Returns a normalized copy, or the identity quaternion if the
    /// magnitude is below [`MIN_VECTOR_LENGTH`] (C++ `GetNormalized`).
    ///
    /// The arithmetic is C++'s: the squared length sums the imaginary
    /// components before the real one, the real part is divided by the length
    /// and the imaginary part scaled by its reciprocal.
    pub fn normalize(self) -> Self {
        let length = (self.x * self.x + self.y * self.y + self.z * self.z + self.w * self.w).sqrt();
        if length < MIN_VECTOR_LENGTH {
            return Self::IDENTITY;
        }
        let reciprocal = 1.0 / length;
        Self {
            w: self.w / length,
            x: self.x * reciprocal,
            y: self.y * reciprocal,
            z: self.z * reciprocal,
        }
    }

    /// Spherical linear interpolation toward `other` at parameter `t`, as
    /// C++ `GfSlerp(double, GfQuatd, GfQuatd)` computes it.
    pub fn slerp(self, other: Self, t: f64) -> Self {
        let dot = self.x * other.x + self.y * other.y + self.z * other.z;
        let (s0, s1) = slerp_weights(dot + self.w * other.w, t, |cos| {
            let theta = cos.acos();
            (theta, theta.sin())
        });
        Self {
            w: s0 * self.w + s1 * other.w,
            x: s0 * self.x + s1 * other.x,
            y: s0 * self.y + s1 * other.y,
            z: s0 * self.z + s1 * other.z,
        }
    }

    /// The quaternion in single precision, each component rounded to the
    /// nearest `f32`.
    pub fn to_f32(self) -> Quatf {
        Quatf {
            w: self.w as f32,
            x: self.x as f32,
            y: self.y as f32,
            z: self.z as f32,
        }
    }
}

impl From<[f64; 4]> for Quatd {
    #[inline]
    fn from([w, x, y, z]: [f64; 4]) -> Self {
        Self { w, x, y, z }
    }
}

impl From<Quatd> for [f64; 4] {
    #[inline]
    fn from(q: Quatd) -> Self {
        [q.w, q.x, q.y, q.z]
    }
}

impl From<Quatf> for Quatd {
    #[inline]
    fn from(q: Quatf) -> Self {
        <[f64; 4]>::from(q).into()
    }
}

/// The Hamilton product (C++ `GfQuatd::operator*`): rotating by the product
/// rotates by `other` and then by `self`.
impl Mul for Quatd {
    type Output = Quatd;

    fn mul(self, other: Quatd) -> Quatd {
        let (i1, i2) = (self.imaginary(), other.imaginary());
        Quatd::new(self.w * other.w - i1.dot(i2), i2 * self.w + i1 * other.w + i1.cross(i2))
    }
}

impl Mul<f64> for Quatd {
    type Output = Quatd;

    fn mul(self, s: f64) -> Quatd {
        Quatd::new(self.w * s, self.imaginary() * s)
    }
}

/// Half-precision quaternion (`GfQuath`). Layout: `(w, x, y, z)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, bytemuck::Pod, bytemuck::Zeroable)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(from = "[f16; 4]", into = "[f16; 4]"))]
pub struct Quath {
    pub w: f16,
    pub x: f16,
    pub y: f16,
    pub z: f16,
}

impl Quath {
    /// The identity rotation, `(1, 0, 0, 0)`.
    pub const IDENTITY: Quath = Quath {
        w: f16::ONE,
        x: f16::ZERO,
        y: f16::ZERO,
        z: f16::ZERO,
    };

    /// Returns a normalized copy, or the identity quaternion if the
    /// magnitude is zero.
    pub fn normalize(self) -> Self {
        let n = normalize([
            self.w.to_f32() as f64,
            self.x.to_f32() as f64,
            self.y.to_f32() as f64,
            self.z.to_f32() as f64,
        ]);
        Self {
            w: f16::from_f32(n[0] as f32),
            x: f16::from_f32(n[1] as f32),
            y: f16::from_f32(n[2] as f32),
            z: f16::from_f32(n[3] as f32),
        }
    }

    /// Spherical linear interpolation toward `other` at parameter `t`, as
    /// C++ `GfSlerp(double, GfQuath, GfQuath)` computes it: the imaginary
    /// dot product and the angle are rounded to half precision, and each
    /// product and sum is rounded to half as `GfHalf` arithmetic does.
    pub fn slerp(self, other: Self, t: f64) -> Self {
        let f = f16::to_f32;
        let dot = f16::from_f32(f(self.x) * f(other.x) + f(self.y) * f(other.y) + f(self.z) * f(other.z));
        let cos = f64::from(f(dot) + f(self.w) * f(other.w));
        let (s0, s1) = slerp_weights(cos, t, |cos| {
            let theta = f16::from_f32(cos.acos() as f32);
            (f64::from(f(theta)), f64::from(f(f16::from_f32(f(theta).sin()))))
        });
        let (s0, s1) = (f(f16::from_f32(s0 as f32)), f(f16::from_f32(s1 as f32)));
        let mix = |a: f16, b: f16| f16::from_f32(f(f16::from_f32(f(a) * s0)) + f(f16::from_f32(f(b) * s1)));
        Self {
            w: mix(self.w, other.w),
            x: mix(self.x, other.x),
            y: mix(self.y, other.y),
            z: mix(self.z, other.z),
        }
    }
}

impl From<[f16; 4]> for Quath {
    #[inline]
    fn from([w, x, y, z]: [f16; 4]) -> Self {
        Self { w, x, y, z }
    }
}

impl From<Quath> for [f16; 4] {
    #[inline]
    fn from(q: Quath) -> Self {
        [q.w, q.x, q.y, q.z]
    }
}

/// Normalise a `(w, x, y, z)` quaternion stored as `[f64; 4]`. Returns
/// the identity `[1, 0, 0, 0]` when the magnitude is zero.
fn normalize(q: [f64; 4]) -> [f64; 4] {
    let mag = (q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]).sqrt();
    if mag == 0.0 {
        return [1.0, 0.0, 0.0, 0.0];
    }
    [q[0] / mag, q[1] / mag, q[2] / mag, q[3] / mag]
}

/// The two weights of C++ `GfSlerp`, from the dot product `cos` of the
/// quaternions. `angle` returns the angle and its sine at the precision of
/// the quaternion type. At or below `1 - cos = 1e-5` the weights are the
/// linear `1 - t` and `t`. A negative dot product negates the second weight
/// to take the shorter arc.
fn slerp_weights(cos: f64, t: f64, angle: impl Fn(f64) -> (f64, f64)) -> (f64, f64) {
    let flip = cos < 0.0;
    let cos = cos.abs();
    let (s0, s1) = if 1.0 - cos > 0.00001 {
        let (theta, sin_theta) = angle(cos);
        (((1.0 - t) * theta).sin() / sin_theta, (t * theta).sin() / sin_theta)
    } else {
        (1.0 - t, t)
    };
    (s0, if flip { -s1 } else { s1 })
}

#[cfg(test)]
mod tests {
    use std::f64::consts::FRAC_PI_2;

    use super::*;
    use crate::gf::Mat4d;

    /// A single-precision quaternion widens component by component.
    #[test]
    fn quatf_widens() {
        let q = Quatd::from(Quatf::from([0.5_f32, -1.0, 2.0, 0.25]));
        assert_eq!(<[f64; 4]>::from(q), [0.5, -1.0, 2.0, 0.25]);
    }

    #[test]
    fn slerp_90deg() {
        // Identity → 180° about +X. At t=0.5 the result should be 90°
        // about +X: (w=cos(45°), x=sin(45°), 0, 0).
        let id = Quatf::IDENTITY;
        let half_turn = Quatf {
            w: 0.0,
            x: 1.0,
            y: 0.0,
            z: 0.0,
        };
        let out = id.slerp(half_turn, 0.5);
        let expected_w = std::f32::consts::FRAC_PI_4.cos();
        let expected_x = std::f32::consts::FRAC_PI_4.sin();
        assert!((out.w - expected_w).abs() < 1e-5, "w: {out:?}");
        assert!((out.x - expected_x).abs() < 1e-5, "x: {out:?}");
        assert!(out.y.abs() < 1e-5);
        assert!(out.z.abs() < 1e-5);
    }

    /// `GfSlerp` results computed by OpenUSD 26.11 (`usd-core`): `q0` is a
    /// 17° turn, `q1` adds 3° (slerp) or 0.3° (linear weights, not
    /// renormalised) about another axis. Bits must match exactly.
    #[test]
    fn slerp_matches_gf_slerp() {
        let f = |b: [u32; 4]| Quatf::from(b.map(f32::from_bits));
        let q0 = f([0x3f7d3025, 0x3cdd1221, 0x3e0a2b54, 0xbd5d1221]);
        let out = q0.slerp(f([0x3f7c4488, 0x3d04423c, 0x3e239b04, 0xbd47aec5]), 0.3);
        assert_eq!(out, f([0x3f7cee1e, 0x3cea1f40, 0x3e11cf95, 0xbd56ab6c]));
        let out = q0.slerp(f([0x3f7d1a94, 0x3ce16c3c, 0x3e0cb7aa, 0xbd5af046]), 0.7);
        assert_eq!(out, f([0x3f7d210c, 0x3ce01e00, 0x3e0bf3f6, 0xbd5b9408]));
        // The weights' mixed precision leaves even `t = 0` an ulp off `self`.
        let out = Quatf::IDENTITY.slerp(Quatf::from([0.5, 0.866_025_4, 0.0, 0.0]), 0.0);
        assert_eq!(out, f([0x3f7fffff, 0, 0, 0]));

        let d = |b: [u64; 4]| Quatd::from(b.map(f64::from_bits));
        let q0 = d([
            0x3fefa604988bab1c,
            0x3f9ba24413eca845,
            0x3fc1456a8c73e92b,
            0xbfaba24413eca845,
        ]);
        let out = q0.slerp(
            d([
                0x3fef889100cd695e,
                0x3fa0884786d21d1b,
                0x3fc473607dc5e554,
                0xbfa8f5d8a1226bea,
            ]),
            0.3,
        );
        assert_eq!(
            out,
            d([
                0x3fef9dc3c24285d8,
                0x3f9d43e802bac48a,
                0x3fc239f2b152511d,
                0xbfaad56d84d983dc
            ])
        );
        let out = q0.slerp(
            d([
                0x3fefa35286bac793,
                0x3f9c2d8775d9b559,
                0x3fc196f5363c5704,
                0xbfab5e08cf9f2742,
            ]),
            0.7,
        );
        assert_eq!(
            out,
            d([
                0x3fefa4218c130bd6,
                0x3f9c03c00bac316d,
                0x3fc17e7ed019cfa9,
                0xbfab7280fdb66790
            ])
        );

        let h = |b: [u16; 4]| Quath::from(b.map(f16::from_bits));
        let q0 = h([0x3bea, 0x26e9, 0x3051, 0xaae9]);
        let out = q0.slerp(h([0x3be2, 0x2822, 0x311d, 0xaa3d]), 0.3);
        assert_eq!(out, h([0x3be8, 0x2752, 0x308e, 0xaab6]));
        let out = q0.slerp(h([0x3be9, 0x270b, 0x3066, 0xaad8]), 0.7);
        assert_eq!(out, h([0x3bea, 0x2701, 0x3060, 0xaade]));
        // Rounding each product to half before the sum ties `w` down to even.
        let q = h([0x3bff, 0x2800, 0, 0]);
        assert_eq!(q.slerp(q, 0.625), h([0x3bfe, 0x2800, 0, 0]));
    }

    #[test]
    fn slerp_shorter_arc() {
        // q and -q represent the same rotation; slerp must detect the
        // sign flip and take the short arc, producing a result near identity.
        let id = Quatd::IDENTITY;
        let neg_id = Quatd {
            w: -1.0,
            x: 0.0,
            y: 0.0,
            z: 0.0,
        };
        let out = id.slerp(neg_id, 0.5);
        assert!((out.w.abs() - 1.0).abs() < 1e-9);
    }

    fn quatf(w: f32, x: f32, y: f32, z: f32) -> Quatf {
        Quatf { w, x, y, z }
    }

    fn quatd(w: f64, x: f64, y: f64, z: f64) -> Quatd {
        Quatd { w, x, y, z }
    }

    /// `Quatf::normalize` gives the bits of C++ `GfQuatf::GetNormalized`
    /// (OpenUSD 26.08); only IEEE-exact operations are involved.
    #[test]
    fn quatf_normalize_cpp_bits() {
        let cases = [
            (
                quatf(0.9511514, 0.04662174, -0.28952447, 0.096504346),
                [0x3f737ea8, 0x3d3ef670, 0xbe943c8d, 0x3dc5a412],
            ),
            (
                quatf(0.5, 1.0, 0.25, -0.75),
                [0x3ebaf4ba, 0x3f3af4ba, 0x3e3af4ba, 0xbf0c378b],
            ),
            (
                quatf(3.0, -7.0, 11.0, 2.0),
                [0x3e6316ba, 0xbf0477ed, 0x3f502a2b, 0x3e17647c],
            ),
            (
                quatf(300.0, 1.0, 2.0, 3.0),
                [0x3f7ffae7, 0x3b5a6fb4, 0x3bda6fb4, 0x3c23d3c7],
            ),
            (
                quatf(0.001, 0.002, -0.003, 0.004),
                [0x3e3af4ba, 0x3ebaf4ba, 0xbf0c378b, 0x3f3af4ba],
            ),
            (
                quatf(100.0, 200.0, -50.0, 25.0),
                [0x3ede2304, 0x3f5e2304, 0xbe5e2304, 0x3dde2304],
            ),
        ];
        for (q, want) in cases {
            let n = q.normalize();
            assert_eq!([n.w, n.x, n.y, n.z].map(f32::to_bits), want, "{q:?}");
        }
    }

    /// The `f32` length decides the outcome at the edges, as in C++: below
    /// the threshold, or with squares that underflow, the identity; at the
    /// threshold, a unit quaternion; with squares that overflow, zero.
    #[test]
    fn quatf_normalize_edges() {
        assert_eq!(quatf(0.0, 0.0, 0.0, 0.0).normalize(), Quatf::IDENTITY);
        assert_eq!(quatf(4e-11, 4e-11, 4e-11, 4e-11).normalize(), Quatf::IDENTITY);
        assert_eq!(quatf(1e-25, 1e-25, 0.0, 0.0).normalize(), Quatf::IDENTITY);
        assert_eq!(quatf(5e-11, 5e-11, 5e-11, 5e-11).normalize(), quatf(0.5, 0.5, 0.5, 0.5));
        assert_eq!(quatf(2e-10, 0.0, 0.0, 0.0).normalize(), Quatf::IDENTITY);
        assert_eq!(quatf(1e20, 1e20, 1e20, 1e20).normalize(), quatf(0.0, 0.0, 0.0, 0.0));
    }

    /// `Quatd::normalize` gives the bits of C++ `GfQuatd::GetNormalized`
    /// (OpenUSD 26.08); only IEEE-exact operations are involved.
    #[test]
    fn quatd_normalize_cpp_bits() {
        let cases: [(Quatd, [u64; 4]); 3] = [
            (
                quatd(0.5, 1.0, 0.25, -0.75),
                [
                    0x3fd75e9746a0b098,
                    0x3fe75e9746a0b098,
                    0x3fc75e9746a0b098,
                    0xbfe186f174f88472,
                ],
            ),
            (
                quatd(3.0, -7.0, 11.0, 2.0),
                [
                    0x3fcc62d73d7d15fd,
                    0xbfe08efd8e88f77e,
                    0x3fea05454db2a97d,
                    0x3fc2ec8f7e5363fe,
                ],
            ),
            (
                quatd(0.001, 0.002, -0.003, 0.004),
                [
                    0x3fc75e9746a0b098,
                    0x3fd75e9746a0b099,
                    0xbfe186f174f88473,
                    0x3fe75e9746a0b099,
                ],
            ),
        ];
        for (q, want) in cases {
            let n = q.normalize();
            assert_eq!([n.w, n.x, n.y, n.z].map(f64::to_bits), want, "{q:?}");
        }
        assert_eq!(quatd(4e-11, 4e-11, 4e-11, 4e-11).normalize(), Quatd::IDENTITY);
        assert_eq!(quatd(5e-11, 5e-11, 5e-11, 5e-11).normalize(), quatd(0.5, 0.5, 0.5, 0.5));
    }

    #[test]
    fn quatd_rotates_like_matrix() {
        // The quarter turn about z a matrix extracts rotates as the matrix
        // does, and a product rotates by its right operand first.
        let matrix = Mat4d::rotation_z(FRAC_PI_2);
        let quarter = matrix.extract_rotation_quat();
        let x = Vec3d::X_AXIS;
        assert!((quarter.transform(x) - matrix.transform_dir(x)).length() < 1e-12);
        let half = quarter * quarter;
        assert!((half.transform(x) + x).length() < 1e-12);
        let tilt = Mat4d::rotation_x(0.3).extract_rotation_quat();
        let point = Vec3d { x: 1.0, y: 2.0, z: 3.0 };
        assert!(((quarter * tilt).transform(point) - quarter.transform(tilt.transform(point))).length() < 1e-12);
        // A scaled quaternion rotates the same.
        assert!(((quarter * 3.0).transform(point) - quarter.transform(point)).length() < 1e-12);
        let unit = quarter * quarter.conjugate();
        assert!((unit.w - 1.0).abs() < 1e-12 && unit.imaginary().length() < 1e-12);
        assert_eq!(quarter.dot(Quatd::ZERO), 0.0);
        assert!((quarter.length() - 1.0).abs() < 1e-12);
    }
}
