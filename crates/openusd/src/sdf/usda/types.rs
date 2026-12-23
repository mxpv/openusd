//! USDA value productions: the type table and the parsers that decode a
//! complete value from the token stream.
//!
//! These read from a [`Cursor`] and nothing else. Building specs, registering
//! children, and anchoring paths against the current prim stay in
//! [`super::parser`].

use std::{any::type_name, borrow::Cow, collections::HashMap, fmt::Debug, str::FromStr};

use super::error::{Ctx, RawError, bail, ensure};

use crate::{gf, sdf, ts, vt};

use super::cursor::Cursor;
use super::token::Token;

/// Tries to parse a type declaration: an identifier optionally followed by
/// `[]`.
///
/// Returns `Ok(None)` if the next token is not an identifier (without
/// consuming it). A spelling the type table does not know is carried as an
/// unregistered [`sdf::ValueTypeName`], so it reaches the `typeName` field
/// verbatim; a registered spelling with `[]` resolves to its array type, and
/// `opaque[]`, which has none, stays unregistered.
pub(super) fn parse_type(cursor: &mut Cursor<'_>) -> Result<Option<sdf::ValueTypeName>, RawError> {
    let Some(Token::Identifier(base)) = cursor.peek()? else {
        return Ok(None);
    };
    let base = *base;
    cursor.bump()?;

    if !cursor.at_punctuation('[')? {
        return Ok(Some(sdf::ValueTypeName::from(base)));
    }
    cursor.bump()?;
    cursor.expect_punctuation(']')?;
    Ok(Some(sdf::ValueTypeName::from(format!("{base}[]"))))
}

/// The source text of one value, consumed without knowing its type.
///
/// A value is either one token or a bracketed run of them, so the shape is
/// followed by depth alone: `[`, `(` and `{` open, their partners close, and
/// the value ends when the depth returns to zero. A string or an asset
/// reference is a single token however many brackets it spells, so nothing
/// inside one is counted. A leading `-` or `+` signs the token after it
/// (`-inf`), so the two are taken together.
///
/// An unbalanced opener runs to the end of the token stream and fails there,
/// which is the diagnostic a malformed value should give.
pub(super) fn record_literal<'source>(cursor: &mut Cursor<'source>) -> Result<&'source str, RawError> {
    let start = cursor.next_offset();
    let mut depth = 0usize;
    loop {
        match cursor.bump()? {
            Token::Punctuation('[' | '(' | '{') => depth += 1,
            Token::Punctuation(closing @ (']' | ')' | '}')) => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| RawError::new(format!("Unexpected `{closing}` in a value")))?;
            }
            Token::Punctuation('-' | '+') if depth == 0 => {
                cursor.bump()?;
            }
            _ => {}
        }
        if depth == 0 {
            break;
        }
    }
    Ok(&cursor.source()[start..cursor.consumed_end()])
}

/// Decode a value of the declared type `ty`, dispatching on the
/// [`vt::ValueKind`] the type table assigns it.
///
/// `None` is a value block whatever the type. A registered type's literal
/// must have the type's shape (§16.2.16.6 of the core spec); an unregistered
/// type and an `opaque` type have no value to parse.
pub(super) fn parse_value(cursor: &mut Cursor<'_>, ty: &sdf::ValueTypeName) -> Result<vt::Value, RawError> {
    // None means "value block" (explicitly unset) regardless of type.
    if cursor.eat(&Token::None)? {
        return Ok(vt::Value::ValueBlock);
    }

    // A type the table does not know has no shape to read the literal by, so
    // the literal itself is what is kept (C++ `Sdf_ParserValueContext::
    // ProduceValue` records the string when the type name is not valid). The
    // writer emits it back as it came in.
    let Some(kind) = ty.kind() else {
        return Ok(vt::Value::UnregisteredValue(record_literal(cursor)?.to_owned()));
    };
    ensure!(kind != vt::ValueKind::Opaque, "`{ty}` attributes cannot have a value");
    check_shape(cursor, ty)?;

    let value = match kind {
        vt::ValueKind::Bool => vt::Value::Bool(parse_bool(cursor)?),
        vt::ValueKind::BoolVec => vt::Value::BoolVec(parse_array_with(cursor, parse_bool)?.into()),

        vt::ValueKind::AssetPath => vt::Value::AssetPath(parse_asset_path(cursor)?),
        vt::ValueKind::AssetPathVec => vt::Value::AssetPathVec(parse_array_with(cursor, parse_asset_path)?.into()),

        vt::ValueKind::TimeCode => vt::Value::TimeCode(parse_token::<f64>(cursor)?.into()),
        vt::ValueKind::TimeCodeVec => vt::Value::TimeCodeVec(
            parse_array::<f64>(cursor)?
                .into_iter()
                .map(sdf::TimeCode::from)
                .collect(),
        ),

        vt::ValueKind::Uchar => vt::Value::Uchar(parse_token(cursor)?),
        vt::ValueKind::UcharVec => vt::Value::UcharVec(parse_array(cursor)?.into()),

        vt::ValueKind::Int => vt::Value::Int(parse_token(cursor)?),
        vt::ValueKind::IntVec => vt::Value::IntVec(parse_array(cursor)?.into()),
        vt::ValueKind::Vec2i => vt::Value::Vec2i(parse_gf::<i32, _, 2>(cursor)?),
        vt::ValueKind::Vec2iVec => vt::Value::Vec2iVec(parse_gf_array::<i32, _, 2>(cursor)?.into()),
        vt::ValueKind::Vec3i => vt::Value::Vec3i(parse_gf::<i32, _, 3>(cursor)?),
        vt::ValueKind::Vec3iVec => vt::Value::Vec3iVec(parse_gf_array::<i32, _, 3>(cursor)?.into()),
        vt::ValueKind::Vec4i => vt::Value::Vec4i(parse_gf::<i32, _, 4>(cursor)?),
        vt::ValueKind::Vec4iVec => vt::Value::Vec4iVec(parse_gf_array::<i32, _, 4>(cursor)?.into()),
        vt::ValueKind::Uint => vt::Value::Uint(parse_token(cursor)?),
        vt::ValueKind::UintVec => vt::Value::UintVec(parse_array(cursor)?.into()),
        vt::ValueKind::Int64 => vt::Value::Int64(parse_token(cursor)?),
        vt::ValueKind::Int64Vec => vt::Value::Int64Vec(parse_array(cursor)?.into()),
        vt::ValueKind::Uint64 => vt::Value::Uint64(parse_token(cursor)?),
        vt::ValueKind::Uint64Vec => vt::Value::Uint64Vec(parse_array(cursor)?.into()),

        vt::ValueKind::Half => vt::Value::Half(parse_token(cursor)?),
        vt::ValueKind::HalfVec => vt::Value::HalfVec(parse_array(cursor)?.into()),
        vt::ValueKind::Vec2h => vt::Value::Vec2h(parse_gf::<gf::f16, _, 2>(cursor)?),
        vt::ValueKind::Vec2hVec => vt::Value::Vec2hVec(parse_gf_array::<gf::f16, _, 2>(cursor)?.into()),
        vt::ValueKind::Vec3h => vt::Value::Vec3h(parse_gf::<gf::f16, _, 3>(cursor)?),
        vt::ValueKind::Vec3hVec => vt::Value::Vec3hVec(parse_gf_array::<gf::f16, _, 3>(cursor)?.into()),
        vt::ValueKind::Vec4h => vt::Value::Vec4h(parse_gf::<gf::f16, _, 4>(cursor)?),
        vt::ValueKind::Vec4hVec => vt::Value::Vec4hVec(parse_gf_array::<gf::f16, _, 4>(cursor)?.into()),

        vt::ValueKind::Float => vt::Value::Float(parse_token(cursor)?),
        vt::ValueKind::FloatVec => vt::Value::FloatVec(parse_array(cursor)?.into()),
        vt::ValueKind::Vec2f => vt::Value::Vec2f(parse_gf::<f32, _, 2>(cursor)?),
        vt::ValueKind::Vec2fVec => vt::Value::Vec2fVec(parse_gf_array::<f32, _, 2>(cursor)?.into()),
        vt::ValueKind::Vec3f => vt::Value::Vec3f(parse_gf::<f32, _, 3>(cursor)?),
        vt::ValueKind::Vec3fVec => vt::Value::Vec3fVec(parse_gf_array::<f32, _, 3>(cursor)?.into()),
        vt::ValueKind::Vec4f => vt::Value::Vec4f(parse_gf::<f32, _, 4>(cursor)?),
        vt::ValueKind::Vec4fVec => vt::Value::Vec4fVec(parse_gf_array::<f32, _, 4>(cursor)?.into()),

        vt::ValueKind::Double => vt::Value::Double(parse_token(cursor)?),
        vt::ValueKind::DoubleVec => vt::Value::DoubleVec(parse_array(cursor)?.into()),
        vt::ValueKind::Vec2d => vt::Value::Vec2d(parse_gf::<f64, _, 2>(cursor)?),
        vt::ValueKind::Vec2dVec => vt::Value::Vec2dVec(parse_gf_array::<f64, _, 2>(cursor)?.into()),
        vt::ValueKind::Vec3d => vt::Value::Vec3d(parse_gf::<f64, _, 3>(cursor)?),
        vt::ValueKind::Vec3dVec => vt::Value::Vec3dVec(parse_gf_array::<f64, _, 3>(cursor)?.into()),
        vt::ValueKind::Vec4d => vt::Value::Vec4d(parse_gf::<f64, _, 4>(cursor)?),
        vt::ValueKind::Vec4dVec => vt::Value::Vec4dVec(parse_gf_array::<f64, _, 4>(cursor)?.into()),

        // Quaternion fields in USDA are (w, x, y, z) — same as gf::Quat* field order.
        vt::ValueKind::Quath => vt::Value::Quath(parse_gf::<gf::f16, _, 4>(cursor)?),
        vt::ValueKind::Quatf => vt::Value::Quatf(parse_gf::<f32, _, 4>(cursor)?),
        vt::ValueKind::Quatd => vt::Value::Quatd(parse_gf::<f64, _, 4>(cursor)?),
        vt::ValueKind::QuathVec => vt::Value::QuathVec(parse_gf_array::<gf::f16, _, 4>(cursor)?.into()),
        vt::ValueKind::QuatfVec => vt::Value::QuatfVec(parse_gf_array::<f32, _, 4>(cursor)?.into()),
        vt::ValueKind::QuatdVec => vt::Value::QuatdVec(parse_gf_array::<f64, _, 4>(cursor)?.into()),

        vt::ValueKind::String => vt::Value::String(cursor.expect_string()?.into_owned()),
        vt::ValueKind::StringVec => vt::Value::StringVec(parse_array(cursor)?.into()),
        vt::ValueKind::Token => vt::Value::token(cursor.expect_string()?.as_ref()),
        vt::ValueKind::TokenVec => vt::Value::token_vec(parse_array::<String>(cursor)?),

        vt::ValueKind::PathExpression => {
            vt::Value::PathExpression(sdf::PathExpression::parse(cursor.expect_string()?.as_ref()))
        }
        vt::ValueKind::PathExpressionVec => vt::Value::PathExpressionVec(
            parse_array::<String>(cursor)?
                .iter()
                .map(|text| sdf::PathExpression::parse(text))
                .collect(),
        ),

        vt::ValueKind::Matrix2d => vt::Value::Matrix2d(gf::Mat2d(parse_matrix::<2, 4>(cursor)?)),
        vt::ValueKind::Matrix3d => vt::Value::Matrix3d(gf::Mat3d(parse_matrix::<3, 9>(cursor)?)),
        vt::ValueKind::Matrix4d => vt::Value::Matrix4d(gf::Mat4d(parse_matrix::<4, 16>(cursor)?)),
        vt::ValueKind::Matrix2dVec => {
            vt::Value::Matrix2dVec(parse_matrix_array::<2, 4>(cursor)?.into_iter().map(gf::Mat2d).collect())
        }
        vt::ValueKind::Matrix3dVec => {
            vt::Value::Matrix3dVec(parse_matrix_array::<3, 9>(cursor)?.into_iter().map(gf::Mat3d).collect())
        }
        vt::ValueKind::Matrix4dVec => vt::Value::Matrix4dVec(
            parse_matrix_array::<4, 16>(cursor)?
                .into_iter()
                .map(gf::Mat4d)
                .collect(),
        ),

        // The table never assigns a metadata-only kind to an attribute type.
        other => bail!("`{ty}` ({other}) is not an attribute value type"),
    };

    Ok(value)
}

/// Checks that the literal about to be parsed opens with the shape `ty`
/// requires (§16.2.16.6 of the core spec): a `[` for an array type, a `(`
/// for a tuple or matrix type, neither for a scalar. Arity inside the
/// literal is checked by the tuple and matrix parsers.
fn check_shape(cursor: &mut Cursor<'_>, ty: &sdf::ValueTypeName) -> Result<(), RawError> {
    let opens_list = cursor.at_punctuation('[')?;
    let opens_tuple = cursor.at_punctuation('(')?;
    if ty.is_array() {
        ensure!(
            opens_list,
            "`{ty}` is an array type, so its value must be a `[...]` list"
        );
    } else if ty.dimensions() != Some(sdf::Dimensions::Scalar) {
        ensure!(
            opens_tuple,
            "`{ty}` is a tuple type, so its value must be a `(...)` tuple"
        );
    } else {
        ensure!(
            !opens_list && !opens_tuple,
            "`{ty}` is a scalar type, so its value can be neither a list nor a tuple"
        );
    }
    Ok(())
}

/// Parse a single attribute metadata value (scalar or array) from within a metadata block.
pub(super) fn parse_untyped_value(cursor: &mut Cursor<'_>) -> Result<vt::Value, RawError> {
    // Handle array case: parse each element as a scalar, then collect into
    // the most specific Vec variant that fits all elements. An array holds no
    // array, as a `VtArray` holds none.
    if cursor.at_punctuation('[')? {
        let values = parse_array_with(cursor, |c| {
            ensure!(
                !c.at_punctuation('[')? && !c.at_punctuation('{')?,
                "An untyped array cannot hold an array or a dictionary"
            );
            parse_untyped_scalar(c)
        })?;

        // An array of numbers is a double array where any of them is
        // fractional, and an integer array otherwise.
        let mut fractional = false;
        let numeric = values.iter().all(|v| match v {
            vt::Value::Int64(_) => true,
            vt::Value::Double(_) => {
                fractional = true;
                true
            }
            _ => false,
        });
        if numeric && !values.is_empty() {
            if fractional {
                return Ok(vt::Value::DoubleVec(
                    values
                        .into_iter()
                        .map(|v| match v {
                            vt::Value::Int64(int) => int as f64,
                            other => other.try_as_double().unwrap_or_default(),
                        })
                        .collect(),
                ));
            }
            return Ok(vt::Value::Int64Vec(
                values
                    .into_iter()
                    .map(|v| v.try_as_int_64().unwrap_or_default())
                    .collect(),
            ));
        }

        // Infer any other array's type from its first element.
        return Ok(match values.first() {
            Some(vt::Value::AssetPath(_)) => vt::Value::AssetPathVec(
                values
                    .into_iter()
                    .map(|v| v.try_as_asset_path().unwrap_or_default())
                    .collect(),
            ),
            _ => vt::Value::StringVec(
                values
                    .into_iter()
                    .map(|v| match v {
                        vt::Value::String(s) => s,
                        vt::Value::Token(s) => s.into(),
                        vt::Value::Int64(int) => int.to_string(),
                        vt::Value::Double(double) => double.to_string(),
                        other => format!("{other:?}"),
                    })
                    .collect(),
            ),
        });
    }

    // Handle dictionary case by peeking, so parse_dictionary can consume the '{'
    if cursor.at_punctuation('{')? {
        return Ok(vt::Value::Dictionary(parse_dictionary(cursor)?.into()));
    }

    parse_untyped_scalar(cursor)
}

/// Parse an untyped value that is a single token.
fn parse_untyped_scalar(cursor: &mut Cursor<'_>) -> Result<vt::Value, RawError> {
    let token = cursor.bump()?;
    match token {
        Token::None => Ok(vt::Value::ValueBlock),
        Token::String(value) => Ok(vt::Value::String(value.into_owned())),
        Token::AssetRef(asset_path) => Ok(vt::Value::AssetPath(sdf::AssetPath::new(asset_path))),
        Token::Identifier(value) | Token::NamespacedIdentifier(value) => Ok(vt::Value::token(value)),
        Token::Number(raw) => {
            if let Ok(int) = raw.parse::<i64>() {
                Ok(vt::Value::Int64(int))
            } else if let Ok(float) = raw.parse::<f64>() {
                Ok(vt::Value::Double(float))
            } else {
                bail!("Unable to parse numeric metadata value: {raw}");
            }
        }
        other => bail!("Unsupported property metadata value token: {other:?}"),
    }
}

/// Parse a dictionary value from `{` to `}`.
pub(super) fn parse_dictionary(cursor: &mut Cursor<'_>) -> Result<HashMap<String, vt::Value>, RawError> {
    cursor.enter()?;
    let mut dict = HashMap::new();

    parse_block(cursor, '{', '}', |c| {
        // A nested dictionary is introduced by the `dictionary` keyword (a
        // keyword in the grammar, not a value type); any other entry declares
        // a value type, then the key.
        let nested = c.eat(&Token::Dictionary)?;
        let type_hint = if nested { None } else { parse_type(c)? };

        let key_token = c.bump()?;
        let key = match key_token {
            Token::Identifier(s) | Token::NamespacedIdentifier(s) => s.to_owned(),
            Token::String(s) => s.into_owned(),
            other => other
                .keyword_lexeme()
                .map(str::to_owned)
                .ok_or_else(|| RawError::new(format!("Expected identifier as dictionary key, got: {other:?}")))?,
        };

        c.expect_punctuation('=')?;

        let value = if nested {
            vt::Value::Dictionary(parse_dictionary(c)?.into())
        } else if let Some(ty) = type_hint {
            // An entry spells its own type, and a dictionary keeps no room to
            // record one alongside a literal, so an unregistered spelling
            // could not be written back out. Upstream refuses it here for the
            // same reason (`Unrecognized value typename ... for dictionary`).
            ensure!(ty.is_registered(), "Unrecognized value typename `{ty}` for dictionary");
            parse_value(c, &ty)?
        } else {
            parse_untyped_value(c)?
        };
        dict.insert(key, value);
        Ok(())
    })?;
    cursor.leave();

    Ok(dict)
}

/// Parse a time sample map: `{ time : value, time : value, ... }`.
///
/// Every sample is decoded under the property's declared type through
/// [`parse_value`], so a `float` sample written `4` lands as `Float`, a
/// `token` sample as `Token`, a `None` as a value block, and a literal of
/// the wrong shape is an error (§16.2.16.6 of the core spec).
pub(super) fn parse_time_samples(
    cursor: &mut Cursor<'_>,
    ty: &sdf::ValueTypeName,
) -> Result<sdf::TimeSampleMap, RawError> {
    let mut samples = Vec::new();
    parse_block(cursor, '{', '}', |c| {
        let time_str = c.bump()?;
        let time: f64 = match time_str {
            Token::Number(s) => s.parse()?,
            other => bail!("Expected time value, got {other:?}"),
        };
        c.expect_punctuation(':')?;
        let value = parse_value(c, ty)?;
        samples.push((time, value));
        Ok(())
    })?;
    Ok(sdf::normalize_time_samples(samples))
}

/// Parse the spline of an attribute of type `ty`: `{ curveType, pre: mode,
/// post: mode, loop: (...), time: value; ..., }` (C++ `SplineValue`).
///
/// The knots are set as C++ sets them on read: of two at one time the first
/// is kept (`TsKnotMap::insert`), no tangent is shortened for making its
/// segment regress, and what a C++ knot setter refuses is dropped
/// ([`ts::ValueType::sanitize`]).
pub(super) fn parse_spline(cursor: &mut Cursor<'_>, ty: &sdf::ValueTypeName) -> Result<ts::Spline, RawError> {
    let Some((value_type, time_valued)) = ty.spline_type() else {
        bail!("A `{ty}` attribute cannot hold a spline");
    };
    let mut spline = ts::Spline::new(value_type);
    spline.set_time_valued(time_valued);
    let mut knots: Vec<ts::Knot> = Vec::new();

    parse_block(cursor, '{', '}', |c| {
        let token = c.bump()?;
        // `pre`, `post`, and `loop` introduce a keyed entry (`pre : mode`); a
        // bare identifier with no `:` after it names the curve type.
        let keyed = matches!(token, Token::Identifier(_)) && c.at_punctuation(':')?;
        match token {
            Token::Identifier(name) if !keyed => {
                let Ok(curve_type) = name.parse::<ts::CurveType>() else {
                    bail!("Unknown spline curve type: {name}");
                };
                spline.set_curve_type(curve_type);
            }
            // `pre : mode`. With no space before the colon the tokenizer
            // produces one namespaced identifier: `pre:`, or `pre:linear`
            // where the mode follows with no space either.
            _ if spline_side(&token).is_some() => {
                let (pre, mode) = spline_side(&token).unwrap_or_default();
                if matches!(token, Token::Identifier(_)) {
                    c.expect_punctuation(':')?;
                }
                let extrapolation = parse_extrapolation(c, mode)?;
                match pre {
                    true => spline.set_pre_extrapolation(extrapolation),
                    false => spline.set_post_extrapolation(extrapolation),
                }
            }
            Token::Identifier("loop") | Token::NamespacedIdentifier("loop:") => {
                if matches!(token, Token::Identifier(_)) {
                    c.expect_punctuation(':')?;
                }
                let [proto_start, proto_end, pre_loops, post_loops, value_offset] = parse_tuple::<f64, 5>(c)?;
                ensure!(
                    pre_loops.fract() == 0.0 && post_loops.fract() == 0.0,
                    "A spline loop count must be a whole number"
                );
                // A count past the range of an `i32` saturates.
                #[allow(clippy::cast_possible_truncation)]
                spline.set_loop_params(ts::LoopParams {
                    proto_start,
                    proto_end,
                    num_pre_loops: pre_loops as i32,
                    num_post_loops: post_loops as i32,
                    value_offset,
                });
            }
            // Knot: `time : [preValue &] value [; pre (...)] [; post mode [(...)]] [; { customData }]`
            Token::Number(time) => {
                let mut knot = ts::Knot::new(time.parse()?, 0.0);
                ensure!(knot.time.is_finite(), "A spline knot time must be finite");
                c.expect_punctuation(':')?;
                let first: f64 = parse_token(c)?;
                if c.eat_punctuation('&')? {
                    knot.pre_value = Some(first);
                    knot.value = parse_token(c)?;
                } else {
                    knot.value = first;
                }

                while c.eat_punctuation(';')? {
                    if c.at_punctuation('{')? {
                        knot.custom_data = parse_dictionary(c)?.into();
                        continue;
                    }
                    match c.expect_identifier()? {
                        "pre" => knot.pre_tangent = parse_tangent(c)?,
                        "post" => {
                            let mode = c.expect_identifier()?;
                            let Ok(next_interp) = mode.parse::<ts::InterpMode>() else {
                                bail!("Unknown spline interpolation mode: {mode}");
                            };
                            knot.next_interp = next_interp;
                            if c.at_punctuation('(')? {
                                knot.post_tangent = parse_tangent(c)?;
                            }
                        }
                        other => bail!("Unexpected knot attribute: {other}"),
                    }
                }
                knots.push(value_type.sanitize(knot));
            }
            other => bail!("Unexpected spline token: {other:?}"),
        }
        Ok(())
    })?;

    // A spline keeps the last knot given at a time, which read backwards is
    // the first the text holds.
    spline.set_knots_with(knots.into_iter().rev(), ts::AntiRegression::None)?;
    Ok(spline)
}

/// Parses a single `<...>` path reference token into an `sdf::Path`.
pub(super) fn parse_path_reference(cursor: &mut Cursor<'_>) -> Result<sdf::Path, RawError> {
    path_ref_to_path(cursor.expect_path_ref()?)
}

/// Parse one reference entry, including optional target prim path and layer offset.
pub(super) fn parse_reference(cursor: &mut Cursor<'_>) -> Result<sdf::Reference, RawError> {
    let mut reference = sdf::Reference::default();

    match cursor.bump()? {
        Token::AssetRef(asset_path) => {
            reference.asset_path = asset_path.to_string();
            if matches!(cursor.peek()?, Some(Token::PathRef(_))) {
                reference.prim_path = path_ref_to_path(cursor.expect_path_ref()?)?;
            }
        }
        Token::PathRef(path) => {
            reference.prim_path = path_ref_to_path(path)?;
        }
        token => {
            bail!("Expected asset reference (@...@) or path reference (<...>), got {token:?}");
        }
    }
    reject_variant_selection_in_path(&reference.prim_path, "Reference")?;

    if cursor.at_punctuation('(')? {
        let (offset, custom_data) =
            parse_reference_layer_offset(cursor).context("Unable to parse reference layer offset")?;
        reference.layer_offset = offset;
        reference.custom_data = custom_data.into();
    }

    Ok(reference)
}

/// Parse one payload entry, including optional target prim path and layer offset.
pub(super) fn parse_payload(cursor: &mut Cursor<'_>) -> Result<sdf::Payload, RawError> {
    let mut payload = sdf::Payload::default();

    match cursor.bump()? {
        Token::AssetRef(asset_path) => {
            payload.asset_path = asset_path.to_string();
            if matches!(cursor.peek()?, Some(Token::PathRef(_))) {
                payload.prim_path = path_ref_to_path(cursor.expect_path_ref()?)?;
            }
        }
        Token::PathRef(path) => {
            payload.prim_path = path_ref_to_path(path)?;
        }
        token => {
            bail!("Expected asset reference (@...@) or path reference (<...>), got {token:?}");
        }
    }
    reject_variant_selection_in_path(&payload.prim_path, "Payload")?;

    if cursor.at_punctuation('(')? {
        let (offset, _custom_data) =
            parse_reference_layer_offset(cursor).context("Unable to parse payload layer offset")?;
        payload.layer_offset = offset;
    }

    Ok(payload)
}

/// Parses a relocates dictionary: `{ <source>: <target>, ... }`.
///
/// Both paths of a pair are made absolute against `anchor`, the prim or the
/// layer's root that holds them, as C++ reads them; an empty target stays
/// empty, and a path that climbs above the pseudo-root becomes empty.
pub(super) fn parse_relocates(
    cursor: &mut Cursor<'_>,
    anchor: &sdf::Path,
) -> Result<Vec<(sdf::Path, sdf::Path)>, RawError> {
    let mut pairs = Vec::new();
    parse_block(cursor, '{', '}', |c| {
        let src = c.expect_path_ref().context("Expected relocate source path")?;
        c.expect_punctuation(':')
            .context("Expected ':' between relocate source and target")?;
        let tgt = c.expect_path_ref().context("Expected relocate target path")?;
        // An empty target (`<>`) deletes the source. Every other path names a
        // prim.
        let src_path = sdf::Path::new(src)?;
        let tgt_path = path_ref_to_path(tgt)?;
        reject_variant_selection_in_path(&src_path, "Relocate source")?;
        reject_variant_selection_in_path(&tgt_path, "Relocate target")?;
        ensure!(src_path.is_prim(), "Relocate source must be a prim path: <{src_path}>");
        ensure!(
            tgt_path.is_empty() || tgt_path.is_prim(),
            "Relocate target must be a prim path: <{tgt_path}>"
        );
        pairs.push((anchor.make_absolute(&src_path), anchor.make_absolute(&tgt_path)));
        Ok(())
    })?;
    Ok(pairs)
}

/// Parse `subLayers` entries along with their optional `(offset/scale)` metadata.
pub(super) fn parse_sublayers(cursor: &mut Cursor<'_>) -> Result<(Vec<String>, Vec<sdf::LayerOffset>), RawError> {
    let mut sublayers = Vec::new();
    let mut sublayer_offsets = Vec::new();

    parse_block(cursor, '[', ']', |c| {
        sublayers.push(c.expect_asset_ref()?.to_string());

        let mut layer_offset = sdf::LayerOffset::default();
        if c.at_punctuation('(')? {
            let mut offset = None;
            let mut scale = None;

            parse_block(c, '(', ')', |entry| {
                let token = entry.bump()?;
                entry.expect_punctuation('=')?;
                let value = parse_value(entry, &sdf::ValueTypeName::DOUBLE)?;
                match token {
                    Token::Offset => {
                        offset = Some(value);
                    }
                    Token::Scale => {
                        scale = Some(value);
                    }
                    _ => bail!("Unexpected token type: {token:?}"),
                }
                Ok(())
            })?;

            if let Some(offset) = offset {
                layer_offset.offset = offset.try_as_double().context("Unexpected offset type, want double")?;
            }
            if let Some(scale) = scale {
                layer_offset.scale = scale.try_as_double().context("Unexpected scale type, want double")?;
            }
        }
        sublayer_offsets.push(layer_offset);
        Ok(())
    })?;

    debug_assert_eq!(sublayers.len(), sublayer_offsets.len());

    Ok((sublayers, sublayer_offsets))
}

/// Rejects a composition-arc target path that contains a variant selection.
/// Inherit, specialize, reference, payload, and relocate paths address prims,
/// not variant selections, so a `{set=sel}` element anywhere in the path is a
/// parse error (C++ `Sdf_TextFileFormatParser` raises the same error, e.g.
/// "Inherit paths cannot contain variant selections"). `arc` names the field.
pub(super) fn reject_variant_selection_in_path(path: &sdf::Path, arc: &str) -> Result<(), RawError> {
    ensure!(
        !path.has_variant_selection(),
        "{arc} paths cannot contain variant selections: <{path}>"
    );
    Ok(())
}

/// Reads the token that opens a spline's extrapolation entry: whether it
/// is the `pre` one, and the mode where the token holds it (`pre:linear`).
/// `None` for any other token.
fn spline_side<'a>(token: &Token<'a>) -> Option<(bool, Option<&'a str>)> {
    match token {
        Token::Identifier("pre") => Some((true, None)),
        Token::Identifier("post") => Some((false, None)),
        Token::NamespacedIdentifier(entry) => {
            let (side, mode) = entry.split_once(':')?;
            let pre = match side {
                "pre" => true,
                "post" => false,
                _ => return None,
            };
            Some((pre, Some(mode).filter(|mode| !mode.is_empty())))
        }
        _ => None,
    }
}

/// Parse a knot tangent: `(width, slope)`, or the `(slope)` a Hermite
/// tangent is written as, either followed by the algorithm that computes the
/// tangent, `custom` or `autoEase` (C++ `SplineTangent`).
fn parse_tangent(cursor: &mut Cursor<'_>) -> Result<ts::Tangent, RawError> {
    cursor.expect_punctuation('(')?;
    // One number is a slope, and two a width and a slope.
    let (mut width, mut slope) = (0.0, parse_token::<f64>(cursor)?);
    let mut numbers = 1;
    let mut algorithm = ts::TangentAlgorithm::None;
    while algorithm == ts::TangentAlgorithm::None && cursor.eat_punctuation(',')? {
        match cursor.peek()? {
            Some(Token::Custom) => algorithm = ts::TangentAlgorithm::Custom,
            Some(Token::Identifier("autoEase")) => algorithm = ts::TangentAlgorithm::AutoEase,
            // A second number, read as the first is: `inf` and `nan` are
            // numbers here too.
            _ if numbers < 2 => {
                (width, slope) = (slope, parse_token::<f64>(cursor)?);
                numbers += 1;
                continue;
            }
            other => bail!("Unexpected token in a spline tangent: {other:?}"),
        }
        cursor.bump()?;
    }
    cursor.expect_punctuation(')')?;

    Ok(ts::Tangent {
        width,
        slope,
        algorithm,
    })
}

/// Parse an extrapolation: `none`, `held`, `linear`, `sloped(slope)`, or
/// `loop` followed by `repeat`, `reset` or `oscillate` (C++
/// `SplineExtrapolationType`).
///
/// `mode` is the first word where the caller has read it already.
fn parse_extrapolation(cursor: &mut Cursor<'_>, mode: Option<&str>) -> Result<ts::Extrapolation, RawError> {
    let mode = match mode {
        Some(mode) => mode,
        None => cursor.expect_identifier()?,
    };
    Ok(match mode {
        "none" => ts::Extrapolation::ValueBlock,
        "held" => ts::Extrapolation::Held,
        "linear" => ts::Extrapolation::Linear,
        "sloped" => {
            cursor.expect_punctuation('(')?;
            let slope = parse_token::<f64>(cursor)?;
            cursor.expect_punctuation(')')?;
            ts::Extrapolation::Sloped(slope)
        }
        "loop" => match cursor.expect_identifier()? {
            "repeat" => ts::Extrapolation::LoopRepeat,
            "reset" => ts::Extrapolation::LoopReset,
            "oscillate" => ts::Extrapolation::LoopOscillate,
            kind => bail!("`loop {kind}` is not an extrapolation mode"),
        },
        mode => bail!("Unknown spline extrapolation mode: {mode}"),
    })
}

/// Parse `(offset = ...; scale = ...; customData = {...})` blocks attached to
/// references or sublayers.
fn parse_reference_layer_offset(
    cursor: &mut Cursor<'_>,
) -> Result<(sdf::LayerOffset, HashMap<String, vt::Value>), RawError> {
    let mut layer_offset = sdf::LayerOffset::default();
    let mut custom_data = HashMap::new();

    parse_block(cursor, '(', ')', |c| {
        let token = c.bump()?;
        c.expect_punctuation('=')?;

        match token {
            Token::Offset => {
                let value = parse_value(c, &sdf::ValueTypeName::DOUBLE)?;
                layer_offset.offset = value.try_as_double().context("Expected double for offset")?;
            }
            Token::Scale => {
                let value = parse_value(c, &sdf::ValueTypeName::DOUBLE)?;
                layer_offset.scale = value.try_as_double().context("Expected double for scale")?;
            }
            Token::CustomData => {
                custom_data = parse_dictionary(c)?;
            }
            unexpected => bail!("Unexpected token in layer offset: {unexpected:?}"),
        }

        Ok(())
    })?;

    Ok((layer_offset, custom_data))
}

/// Parses a delimited block: `open` ... entries ... `close`.
///
/// Calls `entry` for each item. Commas between entries are consumed automatically.
/// Handles empty blocks and trailing commas.
fn parse_block<'source>(
    cursor: &mut Cursor<'source>,
    open: char,
    close: char,
    mut entry: impl FnMut(&mut Cursor<'source>) -> Result<(), RawError>,
) -> Result<(), RawError> {
    cursor.expect_punctuation(open)?;
    loop {
        if cursor.eat_punctuation(close)? {
            break;
        }
        entry(cursor)?;
        while cursor.eat_punctuation(',')? || cursor.eat_punctuation(';')? {}
    }
    Ok(())
}

/// Parse a `[...]` array, using `parse_element` for each item.
pub(super) fn parse_array_with<'source, T>(
    cursor: &mut Cursor<'source>,
    mut parse_element: impl FnMut(&mut Cursor<'source>) -> Result<T, RawError>,
) -> Result<Vec<T>, RawError> {
    let mut out = Vec::new();
    parse_block(cursor, '[', ']', |c| {
        out.push(parse_element(c)?);
        Ok(())
    })?;
    Ok(out)
}

/// Parse single token as `T` which can be deserialized from string (such as `int`, `float`, etc).
pub(super) fn parse_token<T: FromStr>(cursor: &mut Cursor<'_>) -> Result<T, RawError>
where
    <T as FromStr>::Err: Debug,
{
    let token = cursor.bump()?;
    let value_str = match token {
        Token::Number(s) | Token::Identifier(s) | Token::NamespacedIdentifier(s) => Cow::Borrowed(s),
        Token::String(s) => s,
        Token::Inf => Cow::Borrowed("inf"),
        Token::Punctuation('-') => {
            // Handle negative inf
            let next = cursor.bump()?;
            if matches!(next, Token::Inf) {
                Cow::Borrowed("-inf")
            } else {
                bail!("Expected number after '-', got {next:?}")
            }
        }
        Token::Punctuation('+') => {
            // Handle positive inf
            let next = cursor.bump()?;
            if matches!(next, Token::Inf) {
                Cow::Borrowed("inf")
            } else {
                bail!("Expected number after '+', got {next:?}")
            }
        }
        _ => bail!("Expected a number, identifier, or string, got {token:?}"),
    };
    let value = T::from_str(&value_str).map_err(|err| {
        RawError::new(format!(
            "Failed to parse {} from '{}': {:?}",
            type_name::<T>(),
            value_str,
            err
        ))
    })?;

    Ok(value)
}

/// Parse USD's flexible boolean literal forms (identifiers, numeric, or string).
/// A `true` / `false` word, however it was spelled — bare, namespaced, or
/// quoted.
pub(super) fn parse_bool(cursor: &mut Cursor<'_>) -> Result<bool, RawError> {
    let token = cursor.bump()?;
    match token {
        Token::Identifier(value) | Token::NamespacedIdentifier(value) => parse_bool_word(value),
        Token::String(value) => parse_bool_word(&value),
        Token::Number(value) => {
            let parsed = value.parse::<f64>().context("Unable to parse numeric bool")?;
            if parsed == 0.0 {
                Ok(false)
            } else if parsed == 1.0 {
                Ok(true)
            } else {
                bail!("Numeric bool literals must be 0 or 1, got {value}");
            }
        }
        other => bail!("Unexpected token for bool literal: {other:?}"),
    }
}

/// Parse an `asset` literal: an asset reference, or a quoted string, which
/// C++ `Sdf_ParserHelpers` reads as the same asset path.
fn parse_asset_path(cursor: &mut Cursor<'_>) -> Result<sdf::AssetPath, RawError> {
    match cursor.bump()? {
        Token::AssetRef(asset_path) => Ok(asset_path.into()),
        Token::String(asset_path) => Ok(asset_path.into_owned().into()),
        other => bail!("Asset reference expected, got {other:?}"),
    }
}

/// Whether `word` is the boolean `true` or `false`, case-insensitively.
fn parse_bool_word(word: &str) -> Result<bool, RawError> {
    if word.eq_ignore_ascii_case("true") {
        Ok(true)
    } else if word.eq_ignore_ascii_case("false") {
        Ok(false)
    } else {
        bail!("Unexpected value for bool literal: {word}")
    }
}

/// Parse fixed-size tuples, preserving order and surfacing contextual errors.
fn parse_tuple<T, const N: usize>(cursor: &mut Cursor<'_>) -> Result<[T; N], RawError>
where
    T: FromStr + Default + Copy,
    <T as FromStr>::Err: Debug,
{
    let mut values = [T::default(); N];
    let mut len = 0;
    parse_block(cursor, '(', ')', |c| {
        ensure!(len < N, "tuple has too many elements (expected {N})");
        values[len] = parse_token::<T>(c)?;
        len += 1;
        Ok(())
    })?;
    ensure!(len == N, "tuple has too few elements (expected {N}, got {len})");
    Ok(values)
}

/// Parse a `[scalar, ...]` array of `FromStr` values.
fn parse_array<T>(cursor: &mut Cursor<'_>) -> Result<Vec<T>, RawError>
where
    T: FromStr,
    <T as FromStr>::Err: Debug,
{
    parse_array_with(cursor, parse_token)
}

/// Parse a single matrix literal `((row), (row), ...)`, flattening rows in
/// row-major order.
fn parse_matrix<const N: usize, const M: usize>(cursor: &mut Cursor<'_>) -> Result<[f64; M], RawError> {
    let mut values = [0_f64; M];
    let mut idx = 0;
    parse_block(cursor, '(', ')', |c| {
        let row = parse_tuple::<f64, N>(c)?;
        for v in row {
            ensure!(idx < M, "matrix{N}d literal has too many elements");
            values[idx] = v;
            idx += 1;
        }
        Ok(())
    })?;
    ensure!(idx == M, "matrix{N}d literal must contain {N} rows");
    Ok(values)
}

/// Parse `[ matrix, matrix, ... ]`.
fn parse_matrix_array<const N: usize, const M: usize>(cursor: &mut Cursor<'_>) -> Result<Vec<[f64; M]>, RawError> {
    parse_array_with(cursor, parse_matrix::<N, M>)
}

// Parse a tuple and convert it to a gf type via `From<[E; N]>`.
fn parse_gf<E, T, const N: usize>(cursor: &mut Cursor<'_>) -> Result<T, RawError>
where
    E: FromStr + Default + Copy,
    <E as FromStr>::Err: Debug,
    T: From<[E; N]>,
{
    Ok(T::from(parse_tuple::<E, N>(cursor)?))
}

// Parse an array of tuples and convert each element to a gf type via `From<[E; N]>`.
fn parse_gf_array<E, T, const N: usize>(cursor: &mut Cursor<'_>) -> Result<Vec<T>, RawError>
where
    E: FromStr + Default + Copy,
    <E as FromStr>::Err: Debug,
    T: From<[E; N]>,
{
    parse_array_with(cursor, parse_gf::<E, T, N>)
}

/// Converts the text of a `<...>` path-reference token into a path. `<>`
/// carries the empty path (e.g. a reference resolving to the target layer's
/// defaultPrim), as in C++.
fn path_ref_to_path(text: &str) -> Result<sdf::Path, RawError> {
    if text.is_empty() {
        return Ok(sdf::Path::default());
    }
    Ok(sdf::Path::new(text)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_array() {
        let mut cursor = Cursor::new("[]");
        let array = parse_array::<u32>(&mut cursor).unwrap();
        assert!(array.is_empty());
    }

    #[test]
    fn tuple_literal() {
        let mut cursor = Cursor::new("(1, 2, 3)");
        let result = parse_tuple::<u32, 3>(&mut cursor).unwrap();
        assert_eq!(result, [1_u32, 2, 3]);
    }

    #[test]
    fn array_literal() {
        let mut cursor = Cursor::new("[1, 2, 3]");
        let result = parse_array::<u32>(&mut cursor).unwrap();
        assert_eq!(result, vec![1_u32, 2, 3]);
    }

    #[test]
    fn asset_from_string() {
        let mut cursor = Cursor::new(r#"["", @a.png@, "b.png"]"#);
        let paths = parse_array_with(&mut cursor, parse_asset_path).unwrap();
        assert_eq!(paths, vec![sdf::AssetPath::from(""), "a.png".into(), "b.png".into()]);
    }

    #[test]
    fn array_of_tuples() {
        let mut cursor = Cursor::new("[(1, 2), (3, 4)]");
        let result = parse_array_with(&mut cursor, parse_tuple::<u32, 2>).unwrap();
        assert_eq!(result, vec![[1_u32, 2], [3, 4]]);
    }

    #[test]
    fn type_scalar() {
        let mut cursor = Cursor::new("float x");
        let ty = parse_type(&mut cursor).unwrap().unwrap();
        assert_eq!(ty, sdf::ValueTypeName::FLOAT);
        assert_eq!(ty.as_str(), "float");
        assert!(ty.is_scalar());
        assert!(matches!(cursor.peek().unwrap(), Some(Token::Identifier("x"))));
    }

    #[test]
    fn type_array() {
        // `float[]` lexes as three tokens: float [ ]; a space before `[]` is
        // the same declaration.
        for text in ["float[] x", "float [] x"] {
            let mut cursor = Cursor::new(text);
            let ty = parse_type(&mut cursor).unwrap().unwrap();
            assert_eq!(ty, sdf::ValueTypeName::FLOAT_ARRAY);
            assert_eq!(ty.as_str(), "float[]");
            assert!(ty.is_array());
        }
        let mut cursor = Cursor::new("matrix4d[] x");
        let ty = parse_type(&mut cursor).unwrap().unwrap();
        assert_eq!(ty, sdf::ValueTypeName::MATRIX4D_ARRAY);
        assert_eq!(ty.dimensions(), Some(sdf::Dimensions::Matrix(4, 4)));
    }

    #[test]
    fn type_alias() {
        let mut cursor = Cursor::new("point3f x");
        let ty = parse_type(&mut cursor).unwrap().unwrap();
        assert_eq!(ty, sdf::ValueTypeName::POINT3F);
        assert_eq!(ty.kind(), Some(vt::ValueKind::Vec3f));
        assert_eq!(ty.role(), Some(sdf::Role::Point));
        assert_eq!(ty.as_str(), "point3f");
        let mut cursor = Cursor::new("Color x");
        let legacy = parse_type(&mut cursor).unwrap().unwrap();
        assert_eq!(legacy, sdf::ValueTypeName::COLOR3D);
        assert_eq!(legacy.as_str(), "Color");
    }

    #[test]
    fn dictionary_not_type() {
        let mut cursor = Cursor::new("dictionary x");
        assert!(parse_type(&mut cursor).unwrap().is_none());
        assert!(matches!(cursor.peek().unwrap(), Some(Token::Dictionary)));

        let mut cursor = Cursor::new("{ dictionary sub = { int a = 1 }, string s = \"x\" }");
        let dict = parse_dictionary(&mut cursor).unwrap();
        let sub = dict["sub"].clone().try_as_dictionary().unwrap();
        assert_eq!(sub["a"], vt::Value::Int(1));
        assert_eq!(dict["s"], vt::Value::String("x".into()));
    }

    #[test]
    fn type_unknown() {
        for (text, spelling) in [
            ("foobar x", "foobar"),
            ("foobar[] x", "foobar[]"),
            ("opaque[] x", "opaque[]"),
        ] {
            let mut cursor = Cursor::new(text);
            let ty = parse_type(&mut cursor).unwrap().unwrap();
            assert!(!ty.is_registered(), "{spelling}");
            assert_eq!(ty.as_str(), spelling);
        }
    }

    #[test]
    fn reference_asset_only() {
        let mut cursor = Cursor::new("@./model.usda@");
        let reference = parse_reference(&mut cursor).unwrap();
        assert_eq!(reference.asset_path, "./model.usda");
        assert_eq!(reference.prim_path, sdf::Path::default());
    }

    #[test]
    fn reference_with_prim_path() {
        let mut cursor = Cursor::new("@./model.usda@</Root>");
        let reference = parse_reference(&mut cursor).unwrap();
        assert_eq!(reference.asset_path, "./model.usda");
        assert_eq!(reference.prim_path.as_str(), "/Root");
    }

    #[test]
    fn reference_path_only() {
        let mut cursor = Cursor::new("</Foo>");
        let reference = parse_reference(&mut cursor).unwrap();
        assert!(reference.asset_path.is_empty());
        assert_eq!(reference.prim_path.as_str(), "/Foo");
    }

    /// An untyped array of numbers is a double array where any element is
    /// fractional, whichever comes first, and keeps every element.
    #[test]
    fn untyped_numbers_promote() {
        for (text, expected) in [("[1.5, 2]", [1.5, 2.0]), ("[2, 1.5]", [2.0, 1.5])] {
            let value = parse_untyped_value(&mut Cursor::new(text)).unwrap();
            assert_eq!(value.try_as_double_vec().expect("a double array"), expected, "{text}");
        }
        let value = parse_untyped_value(&mut Cursor::new("[1, 2]")).unwrap();
        assert_eq!(value.try_as_int_64_vec().expect("an integer array"), [1, 2]);
    }

    #[test]
    fn reference_invalid_token() {
        let mut cursor = Cursor::new("123");
        assert!(parse_reference(&mut cursor).is_err());
    }

    #[test]
    // Validates sublayer parsing captures offsets, scales, and defaults when missing.
    fn layer_offsets() {
        let mut cursor = Cursor::new(
            r#"
[
    @./someAnimation.usd@ (offset = 10; scale = 0.5),
    @./another.usd@
]
            "#,
        );

        let (sublayers, offsets) = parse_sublayers(&mut cursor).unwrap();

        assert_eq!(
            sublayers,
            vec!["./someAnimation.usd".to_string(), "./another.usd".to_string()]
        );

        assert_eq!(offsets[0].offset, 10.0);
        assert_eq!(offsets[0].scale, 0.5);

        // Default one
        assert_eq!(offsets[1].offset, 0.0);
        assert_eq!(offsets[1].scale, 1.0);
    }

    /// The relocate paths C++ 26.08 reads and refuses in a layer's metadata. A
    /// path that climbs above the pseudo-root reads as the empty path.
    #[test]
    fn relocate_paths_as_cpp() {
        let read = |pair: &str| {
            let text = format!("{{ {pair} }}");
            parse_relocates(&mut Cursor::new(&text), &sdf::Path::abs_root()).map(|pairs| {
                let (source, target) = pairs.into_iter().next().expect("one pair");
                (source.as_str().to_owned(), target.as_str().to_owned())
            })
        };
        for (path, expected) in [("/K/G", "/K/G"), ("K/G", "/K/G"), ("..", ""), ("../K/G", "")] {
            let source = read(&format!("<{path}>: </K/Z>")).expect("source reads");
            assert_eq!(source, (expected.to_owned(), "/K/Z".to_owned()));
            let target = read(&format!("</K/Q>: <{path}>")).expect("target reads");
            assert_eq!(target, ("/K/Q".to_owned(), expected.to_owned()));
        }
        for path in ["/K/G.x", ".foo", "/", "../K/G.x", "../.foo", "/K/G{v=s}", "/K{v=s}G"] {
            assert!(read(&format!("<{path}>: </K/Z>")).is_err(), "source {path}");
            assert!(read(&format!("</K/Q>: <{path}>")).is_err(), "target {path}");
        }
        assert!(read("<>: </K/Z>").is_err());
        assert_eq!(read("</K/Q>: <>").expect("deletes"), ("/K/Q".to_owned(), String::new()));
    }
}
