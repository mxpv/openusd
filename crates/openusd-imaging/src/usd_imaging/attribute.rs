//! Sampled data sources over openusd attributes, read at the index's time.

use std::path::Path;
use std::rc::Rc;

use openusd::{ar, sdf, usd, vt};

use crate::hd::data_source::{DataSource, Sampled};
use crate::hd::locator::Locator;
use crate::usd_imaging::{Globals, PrimContext};

/// An attribute's resolved value, read at the index's time plus an offset.
// TODO(perf): C++ holds a `UsdAttributeQuery`, whose resolved source is
// kept across reads; holding `usd::AttributeQuery` here would save
// resolving the value's source again on every sample.
pub struct AttributeValue {
    attribute: usd::Attribute,
    globals: Rc<Globals>,
    /// Whether an attribute with no value answers its type's zero value
    /// (Hydra's schemas) rather than nothing (the generic data).
    typed: bool,
}

impl AttributeValue {
    /// The value of `attribute`, as a data source at `locator` on the prim
    /// `ctx` names. If the value may vary over time, the locator is flagged
    /// time-varying, so a time change dirties it.
    pub fn data_source(attribute: usd::Attribute, ctx: &PrimContext, locator: Locator) -> DataSource {
        Self::flagged(attribute, ctx, locator, true)
    }

    /// The value of `attribute` as [`data_source`](Self::data_source) gives
    /// it, but answering nothing when the attribute has no value: the
    /// generic data's `value`, which tells an unauthored attribute apart.
    pub fn untyped(attribute: usd::Attribute, ctx: &PrimContext, locator: Locator) -> DataSource {
        Self::flagged(attribute, ctx, locator, false)
    }

    /// The value of `attribute`, never flagged time-varying (UsdImaging's
    /// attribute data source built without a locator).
    pub fn unflagged(attribute: usd::Attribute, ctx: &PrimContext) -> DataSource {
        DataSource::Sampled(Rc::new(Self::new(attribute, ctx, true)))
    }

    fn flagged(attribute: usd::Attribute, ctx: &PrimContext, locator: Locator, typed: bool) -> DataSource {
        ctx.flag_if_varying(&attribute, locator);
        DataSource::Sampled(Rc::new(Self::new(attribute, ctx, typed)))
    }

    /// The source over `attribute`; one whose value is an asset path is
    /// recorded as depending on how asset paths resolve
    /// (`UsdImagingDataSourceAttribute_RecordObjectInStageGlobals`).
    fn new(attribute: usd::Attribute, ctx: &PrimContext, typed: bool) -> Self {
        let asset = attribute
            .type_name()
            .ok()
            .flatten()
            .is_some_and(|t| t.kind() == Some(vt::ValueKind::AssetPath));
        if asset {
            ctx.globals.flag_asset_dependent(attribute.path());
        }
        Self {
            attribute,
            globals: ctx.globals.clone(),
            typed,
        }
    }

    /// A UDIM set in resolved form, which value resolution leaves unresolved:
    /// resolved beside the first layer whose spec authors a value for the
    /// attribute at `time` (`UsdImagingDataSourceAssetPathAttribute`, finding
    /// the layer as `_FindLayerHandle` does). The set is read from the path
    /// an expression evaluates to. A value no layer authors (a schema
    /// fallback) resolves through the root layer when it is absolute, as C++
    /// resolves it without a layer, and stays unresolved when relative,
    /// which only the process's working directory would anchor. Any other
    /// value as it is.
    fn resolve_udim(&self, value: vt::Value, time: usd::TimeCode) -> vt::Value {
        let vt::Value::AssetPath(mut asset) = value else {
            return value;
        };
        let Some(udim) = ar::UdimPath::parse(asset.asset_path()) else {
            return vt::Value::AssetPath(asset);
        };
        let authoring = self.attribute.property_stack_at(time).ok().and_then(|stack| {
            stack.into_iter().find(|site| {
                let layer = site.layer.borrow();
                let data = layer.data();
                data.has_field(&site.path, sdf::FieldKey::Default.as_str())
                    || data.sample_times(&site.path).is_ok_and(|times| !times.is_empty())
            })
        });
        let layer = match authoring {
            Some(site) => Some(site.layer),
            None if Path::new(asset.asset_path()).is_absolute() => Some(self.attribute.stage().root_layer()),
            None => None,
        };
        if let Some(resolved) = layer.and_then(|layer| layer.borrow().resolve_udim(&udim)) {
            asset.set_resolved_path(resolved);
        }
        vt::Value::AssetPath(asset)
    }
}

impl Sampled for AttributeValue {
    /// The resolved value, else (nothing authored and no schema fallback,
    /// or a value of another type than the attribute's) the zero or empty
    /// value of the attribute's type, as
    /// `UsdImagingDataSourceAttribute::GetTypedValue` returns its
    /// value-initialized `T` when `UsdAttributeQuery::Get<T>` fails. The
    /// type is the schema's for an attribute a schema declares: a mesh's
    /// `normals` authored as `color3d[]` reads as an empty `normal3f[]`.
    fn value(&self, offset: f32) -> Option<vt::Value> {
        let time = self.globals.time_at(offset);
        let value = self.attribute.get_at::<vt::Value>(time).ok().flatten();
        if !self.typed {
            return value.map(|value| self.resolve_udim(value, time));
        }
        let zero = self
            .attribute
            .type_name()
            .ok()
            .flatten()
            .and_then(|type_name| type_name.default_value());
        match (value, zero) {
            (Some(value), Some(zero)) if std::mem::discriminant(&value) != std::mem::discriminant(&zero) => Some(zero),
            (Some(value), _) => Some(self.resolve_udim(value, time)),
            (None, zero) => zero,
        }
    }

    /// The samples within the shutter, with the one bracketing each of its
    /// edges from outside, or the edge itself when no sample lies beyond
    /// it; `None` unless the value may vary and that makes two times or
    /// more (`UsdImagingDataSourceAttribute::GetContributingSampleTimesForInterval`).
    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        if !self.attribute.might_be_time_varying().unwrap_or(false) {
            return None;
        }
        let now = self.globals.time().value();
        let (min, max) = (now + f64::from(start), now + f64::from(end));
        let all = self.attribute.time_sample_times().ok()?;
        let first = match sdf::bracketing_time_samples(&all, min) {
            Some((lower, upper)) if lower != upper => lower,
            _ => min,
        };
        let last = match sdf::bracketing_time_samples(&all, max) {
            Some((lower, upper)) if lower != upper => upper,
            _ => max,
        };
        let mut times: Vec<f64> = all.into_iter().filter(|t| (min..=max).contains(t)).collect();
        if times.first().is_none_or(|&t| first < t) {
            times.insert(0, first);
        }
        if times.last().is_some_and(|&t| last > t) {
            times.push(last);
        }
        (times.len() > 1).then(|| offsets(&times, now))
    }
}

/// An attribute's value passed through a mapping, read like
/// [`AttributeValue`].
pub struct MappedAttributeValue {
    inner: AttributeValue,
    map: Box<dyn Fn(vt::Value) -> Option<vt::Value>>,
}

impl MappedAttributeValue {
    /// The value of `attribute` mapped by `map`, as a data source at
    /// `locator` (flagged time-varying as [`AttributeValue`] is).
    pub fn data_source(
        attribute: usd::Attribute,
        ctx: &PrimContext,
        locator: Locator,
        map: impl Fn(vt::Value) -> Option<vt::Value> + 'static,
    ) -> DataSource {
        ctx.flag_if_varying(&attribute, locator);
        Self::unflagged(attribute, ctx, map)
    }

    /// The value of `attribute` mapped by `map`, never flagged time-varying
    /// (UsdImaging's attribute data source built without a locator).
    pub fn unflagged(
        attribute: usd::Attribute,
        ctx: &PrimContext,
        map: impl Fn(vt::Value) -> Option<vt::Value> + 'static,
    ) -> DataSource {
        DataSource::Sampled(Rc::new(Self {
            inner: AttributeValue::new(attribute, ctx, true),
            map: Box::new(map),
        }))
    }
}

impl Sampled for MappedAttributeValue {
    fn value(&self, offset: f32) -> Option<vt::Value> {
        self.inner.value(offset).and_then(&self.map)
    }

    fn sample_times(&self, start: f32, end: f32) -> Option<Vec<f32>> {
        self.inner.sample_times(start, end)
    }
}

/// `times` as offsets from `now`, as Hydra samples them.
pub(crate) fn offsets(times: &[f64], now: f64) -> Vec<f32> {
    // Offsets are relative to the index's time; f32 holds them exactly
    // enough for frame-relative sampling.
    #[allow(clippy::cast_possible_truncation)]
    times.iter().map(|t| (t - now) as f32).collect()
}
