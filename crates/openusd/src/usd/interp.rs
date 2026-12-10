//! Stage-level time-sample interpolation.
//!
//! Implements §12.5 of the AOUSD Core Specification — the universal
//! evaluator that turns a sorted `Vec<(timeCode, Value)>` and a
//! query time into a single resolved [`Value`]. Mirrors the C++
//! `UsdAttribute::Get(time)` surface: one entry point, one set of
//! type-aware rules, used by every consumer that wants a value at a
//! specific point in time.
//!
//! Two stage-level modes exist (spec §12.5):
//!
//! - [`InterpolationType::Held`]: the value of the nearest *previous*
//!   authored sample. Held at both ends (queries before the first
//!   sample return the first value; queries after the last return
//!   the last).
//! - [`InterpolationType::Linear`]: component-wise lerp for the
//!   numeric, matrix, and vector types in AOUSD §12.5.2 and their
//!   `VtArray` variants. Quaternion types (`Quath` / `Quatf` /
//!   `Quatd`) interpolate via spherical linear interpolation per
//!   the spec. Past the last sample, or for types that don't support
//!   linear (e.g. tokens, strings, arrays whose bracketing lengths
//!   differ), behaviour falls back to held.
//!
//! A query answers from the sample at its time, from the end sample when it
//! falls outside the sampled range, or else from the earlier sample of the
//! pair bracketing it. When that sample is a [`Value::ValueBlock`] or
//! [`Value::None`], evaluation returns `None`. A block as the later sample of
//! the pair, or a pair less than `1e-6` apart, holds the earlier value.

use std::borrow::Cow;

use crate::pcp::value_resolve::is_block;
use crate::vt::Value;
use crate::{gf, pcp, sdf};

/// Stage-level interpolation mode for time-sampled attributes.
///
/// Per AOUSD §12.5: when no mode is specified at the stage level,
/// the default is [`InterpolationType::Linear`]. C++ OpenUSD ships
/// the equivalent default through `UsdStage::SetInterpolationType`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum InterpolationType {
    /// Held interpolation — value of the nearest previous authored
    /// sample, held at both ends.
    Held,
    /// Linear interpolation for spec-supported types; held otherwise.
    #[default]
    Linear,
}

impl pcp::Interp for InterpolationType {
    fn evaluate(&self, samples: Cow<'_, [(f64, Value)]>, time: f64, offset: sdf::LayerOffset) -> Option<Value> {
        let local_time = if offset.is_identity() {
            time
        } else {
            offset.inverse().apply(time)
        };
        let (at, next) = bracket(&samples, local_time)?;
        let (t_lo, lower) = &samples[at];
        if is_block(lower) {
            return None;
        }
        if *self == Self::Linear
            && let Some((t_hi, upper)) = next.map(|i| &samples[i])
            && !is_block(upper)
            && let Some(t) = weight(*t_lo, *t_hi, time, offset)
            && let Some(value) = lerp_value(lower, upper, t, offset)
        {
            return Some(value);
        }
        Some(offset.apply_to_value(lower).unwrap_or_else(|| match samples {
            Cow::Borrowed(samples) => samples[at].1.clone(),
            Cow::Owned(mut samples) => samples.swap_remove(at).1,
        }))
    }
}

/// The position of the sample a query at `time` answers from in `samples`,
/// ordered as a [`sdf::TimeSampleMap`], with the position of the later sample
/// of the pair when `time` falls between two. `None` when there are no
/// samples. A positive NaN selects the last sample and a negative NaN the first.
fn bracket(samples: &[(f64, Value)], time: f64) -> Option<(usize, Option<usize>)> {
    let last = samples.len().checked_sub(1)?;
    if sdf::compare_sample_times(time, samples[0].0).is_le() {
        return Some((0, None));
    }
    if sdf::compare_sample_times(time, samples[last].0).is_ge() {
        return Some((last, None));
    }
    Some(
        match samples.binary_search_by(|(t, _)| sdf::compare_sample_times(*t, time)) {
            Ok(at) => (at, None),
            Err(next) => (next - 1, Some(next)),
        },
    )
}

/// USD tests the sample spacing in layer time and computes the weight in
/// stage time. A pair that maps to one stage time holds its lower value.
fn weight(lo: f64, hi: f64, time: f64, offset: sdf::LayerOffset) -> Option<f64> {
    if hi - lo < 1e-6 {
        return None;
    }
    let (lo, hi) = if offset.is_identity() {
        (lo, hi)
    } else {
        (offset.apply(lo), offset.apply(hi))
    };
    if lo >= hi {
        return None;
    }
    let t = (time - lo) / (hi - lo);
    (t != 0.0).then_some(t)
}

/// Component-wise lerp between two authored samples. Returns `None`
/// when `(a, b)` aren't the same linear-interpolatable type — the
/// caller then falls back to held. The local alias `V` avoids
/// `use Value::*` (which would shadow `Option::None` with the
/// `Value::None` variant in `match` arms).
fn lerp_value(a: &Value, b: &Value, t: f64, offset: sdf::LayerOffset) -> Option<Value> {
    use crate::vt::Value as V;
    let lerp_time = |a: sdf::TimeCode, b: sdf::TimeCode| gf::lerp(offset.apply(a.0), offset.apply(b.0), t).into();
    Some(match (a, b) {
        (V::Half(x), V::Half(y)) => V::Half(gf::lerp_half(*x, *y, t)),
        (V::Float(x), V::Float(y)) => V::Float(gf::lerp(*x, *y, t)),
        (V::Double(x), V::Double(y)) => V::Double(gf::lerp(*x, *y, t)),
        (V::TimeCode(x), V::TimeCode(y)) => V::TimeCode(lerp_time(*x, *y)),

        (V::Matrix2d(x), V::Matrix2d(y)) => V::Matrix2d(x.lerp(*y, t)),
        (V::Matrix3d(x), V::Matrix3d(y)) => V::Matrix3d(x.lerp(*y, t)),
        (V::Matrix4d(x), V::Matrix4d(y)) => V::Matrix4d(x.lerp(*y, t)),

        (V::Vec2h(x), V::Vec2h(y)) => V::Vec2h(x.lerp(*y, t)),
        (V::Vec2f(x), V::Vec2f(y)) => V::Vec2f(x.lerp(*y, t)),
        (V::Vec2d(x), V::Vec2d(y)) => V::Vec2d(x.lerp(*y, t)),
        (V::Vec3h(x), V::Vec3h(y)) => V::Vec3h(x.lerp(*y, t)),
        (V::Vec3f(x), V::Vec3f(y)) => V::Vec3f(x.lerp(*y, t)),
        (V::Vec3d(x), V::Vec3d(y)) => V::Vec3d(x.lerp(*y, t)),
        (V::Vec4h(x), V::Vec4h(y)) => V::Vec4h(x.lerp(*y, t)),
        (V::Vec4f(x), V::Vec4f(y)) => V::Vec4f(x.lerp(*y, t)),
        (V::Vec4d(x), V::Vec4d(y)) => V::Vec4d(x.lerp(*y, t)),

        (V::Quath(x), V::Quath(y)) => V::Quath(x.slerp(*y, t)),
        (V::Quatf(x), V::Quatf(y)) => V::Quatf(x.slerp(*y, t)),
        (V::Quatd(x), V::Quatd(y)) => V::Quatd(x.slerp(*y, t)),

        // Array (VtArray) variants. Per C++: bracketing samples must
        // agree on length, otherwise fall back to held.
        (V::HalfVec(x), V::HalfVec(y)) if x.len() == y.len() => {
            V::HalfVec(x.iter().zip(y).map(|(a, b)| gf::lerp_half(*a, *b, t)).collect())
        }
        (V::FloatVec(x), V::FloatVec(y)) if x.len() == y.len() => {
            V::FloatVec(x.iter().zip(y).map(|(a, b)| gf::lerp(*a, *b, t)).collect())
        }
        (V::DoubleVec(x), V::DoubleVec(y)) if x.len() == y.len() => {
            V::DoubleVec(x.iter().zip(y).map(|(a, b)| gf::lerp(*a, *b, t)).collect())
        }
        (V::TimeCodeVec(x), V::TimeCodeVec(y)) if x.len() == y.len() => {
            V::TimeCodeVec(x.iter().zip(y).map(|(a, b)| lerp_time(*a, *b)).collect())
        }

        (V::Matrix2dVec(x), V::Matrix2dVec(y)) if x.len() == y.len() => {
            V::Matrix2dVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Matrix3dVec(x), V::Matrix3dVec(y)) if x.len() == y.len() => {
            V::Matrix3dVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Matrix4dVec(x), V::Matrix4dVec(y)) if x.len() == y.len() => {
            V::Matrix4dVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }

        (V::Vec2hVec(x), V::Vec2hVec(y)) if x.len() == y.len() => {
            V::Vec2hVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec2fVec(x), V::Vec2fVec(y)) if x.len() == y.len() => {
            V::Vec2fVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec2dVec(x), V::Vec2dVec(y)) if x.len() == y.len() => {
            V::Vec2dVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec3hVec(x), V::Vec3hVec(y)) if x.len() == y.len() => {
            V::Vec3hVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec3fVec(x), V::Vec3fVec(y)) if x.len() == y.len() => {
            V::Vec3fVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec3dVec(x), V::Vec3dVec(y)) if x.len() == y.len() => {
            V::Vec3dVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec4hVec(x), V::Vec4hVec(y)) if x.len() == y.len() => {
            V::Vec4hVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec4fVec(x), V::Vec4fVec(y)) if x.len() == y.len() => {
            V::Vec4fVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }
        (V::Vec4dVec(x), V::Vec4dVec(y)) if x.len() == y.len() => {
            V::Vec4dVec(x.iter().zip(y).map(|(a, b)| a.lerp(*b, t)).collect())
        }

        (V::QuathVec(x), V::QuathVec(y)) if x.len() == y.len() => {
            V::QuathVec(x.iter().zip(y).map(|(a, b)| a.slerp(*b, t)).collect())
        }
        (V::QuatfVec(x), V::QuatfVec(y)) if x.len() == y.len() => {
            V::QuatfVec(x.iter().zip(y).map(|(a, b)| a.slerp(*b, t)).collect())
        }
        (V::QuatdVec(x), V::QuatdVec(y)) if x.len() == y.len() => {
            V::QuatdVec(x.iter().zip(y).map(|(a, b)| a.slerp(*b, t)).collect())
        }

        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcp::Interp as _;

    fn evaluate<'a>(samples: impl Into<Cow<'a, [(f64, Value)]>>, time: f64, mode: InterpolationType) -> Option<Value> {
        mode.evaluate(samples.into(), time, sdf::LayerOffset::IDENTITY)
    }

    fn samples_f64(pairs: &[(f64, f64)]) -> Vec<(f64, Value)> {
        pairs.iter().map(|(t, v)| (*t, Value::Double(*v))).collect()
    }

    #[test]
    fn nan_query_clamps() {
        let samples = samples_f64(&[(0.0, 1.0), (10.0, 3.0)]);
        assert_eq!(
            evaluate(&samples, f64::NAN, InterpolationType::Linear),
            Some(Value::Double(3.0)),
            "a positive NaN orders past every time"
        );
        assert_eq!(
            evaluate(&samples, -f64::NAN, InterpolationType::Linear),
            Some(Value::Double(1.0)),
            "a negative NaN orders before every time"
        );
        assert_eq!(sdf::bracketing_time_samples(&[0.0, 10.0], f64::NAN), Some((10.0, 10.0)));
        assert_eq!(sdf::bracketing_time_samples(&[0.0, 10.0], -f64::NAN), Some((0.0, 0.0)));
        assert_eq!(
            evaluate(&samples, -0.0, InterpolationType::Linear),
            Some(Value::Double(1.0)),
            "the two zeros are one time"
        );
    }

    #[test]
    fn empty_samples_return_none() {
        assert!(evaluate(&[], 0.0, InterpolationType::Linear).is_none());
        assert!(evaluate(&[], 0.0, InterpolationType::Held).is_none());
    }

    #[test]
    fn before_first_clamps_to_first() {
        let s = samples_f64(&[(10.0, 1.0), (20.0, 2.0)]);
        assert_eq!(evaluate(&s, 0.0, InterpolationType::Linear), Some(Value::Double(1.0)));
        assert_eq!(evaluate(&s, 0.0, InterpolationType::Held), Some(Value::Double(1.0)));
    }

    #[test]
    fn after_last_clamps_to_last() {
        let s = samples_f64(&[(10.0, 1.0), (20.0, 2.0)]);
        assert_eq!(evaluate(&s, 100.0, InterpolationType::Linear), Some(Value::Double(2.0)));
        assert_eq!(evaluate(&s, 100.0, InterpolationType::Held), Some(Value::Double(2.0)));
    }

    #[test]
    fn linear_double_lerps() {
        let s = samples_f64(&[(0.0, 0.0), (10.0, 20.0)]);
        assert_eq!(evaluate(&s, 5.0, InterpolationType::Linear), Some(Value::Double(10.0)));
    }

    #[test]
    fn weighted_scalar_rounding() {
        let s = samples_f64(&[(0.0, 1.0), (10.0, 0.5)]);
        assert_eq!(
            evaluate(s, 1.0, InterpolationType::Linear),
            Some(Value::Double(0.9500000000000001))
        );

        let floats = vec![
            (0.0, Value::FloatVec(vec![-1.0].into())),
            (1.0, Value::FloatVec(vec![1.0].into())),
        ];
        let halves = vec![(0.0, Value::Half(gf::f16::NEG_ONE)), (1.0, Value::Half(gf::f16::ONE))];
        let time = 0.50000002;
        assert_eq!(
            evaluate(floats, time, InterpolationType::Linear),
            Some(Value::FloatVec(vec![4e-8].into()))
        );
        assert_eq!(
            evaluate(halves, time, InterpolationType::Linear),
            Some(Value::Half(gf::f16::from_bits(1)))
        );
    }

    #[test]
    fn half_vector_rounding() {
        let a = gf::f16::ONE;
        let b = gf::f16::from_f32(0.5);
        let samples = vec![
            (0.0, Value::Vec2hVec(vec![[a, a].into()].into())),
            (10.0, Value::Vec2hVec(vec![[b, b].into()].into())),
        ];
        let expected = gf::f16::from_f32(0.94970703);
        assert_eq!(
            evaluate(samples, 1.0, InterpolationType::Linear),
            Some(Value::Vec2hVec(vec![[expected, expected].into()].into()))
        );
    }

    #[test]
    fn held_returns_previous_sample() {
        let s = samples_f64(&[(0.0, 0.0), (10.0, 20.0)]);
        // At t=5 in Held mode, we get the value at t=0.
        assert_eq!(evaluate(&s, 5.0, InterpolationType::Held), Some(Value::Double(0.0)));
    }

    #[test]
    fn linear_unsupported_type_falls_back_to_held() {
        // String is not in the linear-supported set per §12.5.2.
        let s = vec![(0.0, Value::String("a".into())), (10.0, Value::String("b".into()))];
        assert_eq!(
            evaluate(&s, 5.0, InterpolationType::Linear),
            Some(Value::String("a".into()))
        );
    }

    #[test]
    fn block_holds_until_next() {
        let s = vec![
            (0.0, Value::Double(1.0)),
            (10.0, Value::ValueBlock),
            (20.0, Value::Double(3.0)),
        ];
        for mode in [InterpolationType::Linear, InterpolationType::Held] {
            assert_eq!(evaluate(&s, 5.0, mode), Some(Value::Double(1.0)));
            assert_eq!(evaluate(&s, 10.0, mode), None);
            assert_eq!(evaluate(&s, 15.0, mode), None);
            assert_eq!(evaluate(&s, 20.0, mode), Some(Value::Double(3.0)));
        }
    }

    #[test]
    fn close_pair_holds() {
        let s = vec![(1.0, Value::Double(1.0)), (1.0 + 1e-7, Value::Double(3.0))];
        assert_eq!(
            evaluate(&s, 1.0 + 5e-8, InterpolationType::Linear),
            Some(Value::Double(1.0))
        );
    }

    #[test]
    fn linear_vec3f_lerps_componentwise() {
        let s = vec![
            (0.0, Value::vec3f(0.0_f32, 0.0, 0.0)),
            (10.0, Value::vec3f(10.0_f32, 20.0, 30.0)),
        ];
        assert_eq!(
            evaluate(&s, 5.0, InterpolationType::Linear),
            Some(Value::vec3f(5.0_f32, 10.0, 15.0))
        );
    }

    #[test]
    fn linear_matrix4d_lerps_componentwise() {
        let a = gf::Mat4d::IDENTITY;
        let b = gf::Mat4d::IDENTITY * 0.5;
        let s = vec![(0.0, Value::Matrix4d(a)), (10.0, Value::Matrix4d(b))];
        assert_eq!(
            evaluate(s, 1.0, InterpolationType::Linear),
            Some(Value::Matrix4d(gf::Mat4d::IDENTITY * 0.9500000000000001))
        );
    }

    #[test]
    fn retimed_timecode_array() {
        let samples = vec![
            (0.0, Value::TimeCodeVec(vec![sdf::TimeCode(1.0)].into())),
            (10.0, Value::TimeCodeVec(vec![sdf::TimeCode(0.5)].into())),
        ];
        assert_eq!(
            InterpolationType::Linear.evaluate(samples.into(), 0.2, sdf::LayerOffset::new(0.1, 0.1)),
            Some(Value::TimeCodeVec(vec![sdf::TimeCode(0.19500000000000003)].into()))
        );
    }

    #[test]
    fn linear_vec3f_array_lerps_per_element() {
        let s = vec![
            (
                0.0,
                Value::Vec3fVec(vec![gf::vec3f(0.0, 0.0, 0.0), gf::vec3f(10.0, 0.0, 0.0)].into()),
            ),
            (
                10.0,
                Value::Vec3fVec(vec![gf::vec3f(10.0, 0.0, 0.0), gf::vec3f(10.0, 20.0, 0.0)].into()),
            ),
        ];
        let out = evaluate(&s, 5.0, InterpolationType::Linear).unwrap();
        assert_eq!(
            out,
            Value::Vec3fVec(vec![gf::vec3f(5.0, 0.0, 0.0), gf::vec3f(10.0, 10.0, 0.0)].into())
        );
    }

    #[test]
    fn linear_quatf_array_slerps_per_element() {
        let s = vec![
            (0.0, Value::QuatfVec(vec![gf::quatf(1.0, 0.0, 0.0, 0.0)].into())),
            (10.0, Value::QuatfVec(vec![gf::quatf(0.0, 1.0, 0.0, 0.0)].into())),
        ];
        let out = evaluate(&s, 5.0, InterpolationType::Linear).unwrap();
        if let Value::QuatfVec(v) = out {
            let expected_w = std::f32::consts::FRAC_PI_4.cos();
            let expected_x = std::f32::consts::FRAC_PI_4.sin();
            assert!((v[0].w - expected_w).abs() < 1e-5);
            assert!((v[0].x - expected_x).abs() < 1e-5);
        } else {
            panic!("expected QuatfVec, got {out:?}");
        }
    }

    #[test]
    fn linear_array_length_mismatch_falls_back_to_held() {
        // Spec: when bracketing arrays differ in length, linear is
        // undefined; behaviour matches Held (return the previous sample).
        let s = vec![
            (0.0, Value::FloatVec(vec![1.0, 2.0, 3.0].into())),
            (10.0, Value::FloatVec(vec![4.0, 5.0].into())),
        ];
        let out = evaluate(&s, 5.0, InterpolationType::Linear).unwrap();
        assert_eq!(out, Value::FloatVec(vec![1.0, 2.0, 3.0].into()));
    }

    #[test]
    fn middle_bracket() {
        // Three samples means binary_search_by lands inside the list
        // rather than at an edge. At t=15 the bracketing pair is the
        // middle one (10→20), so we expect 25.0 (midpoint of 20 and 30).
        let s = samples_f64(&[(0.0, 0.0), (10.0, 20.0), (20.0, 30.0)]);
        assert_eq!(evaluate(&s, 15.0, InterpolationType::Linear), Some(Value::Double(25.0)));
        // And held mode returns the lower bracket of that pair.
        assert_eq!(evaluate(&s, 15.0, InterpolationType::Held), Some(Value::Double(20.0)));
    }

    #[test]
    fn exact_time_hit() {
        // Querying at an interior sample time hits binary_search_by's
        // `Ok(i)` branch — should return that sample exactly, not lerp.
        let s = samples_f64(&[(0.0, 0.0), (10.0, 20.0), (20.0, 30.0)]);
        assert_eq!(evaluate(&s, 10.0, InterpolationType::Linear), Some(Value::Double(20.0)));
        assert_eq!(evaluate(&s, 10.0, InterpolationType::Held), Some(Value::Double(20.0)));
    }
}
