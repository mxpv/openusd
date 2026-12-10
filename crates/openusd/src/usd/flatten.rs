//! Materializing a composed stage as a single layer (C++ `UsdStage::Flatten`).
//!
//! Composition answers what a prim holds by consulting many layers; flattening
//! writes those answers down once, so the result stands alone. Every arc is
//! resolved rather than copied: a reference, an inherit, a variant selection
//! and a sublayer all disappear, and what they contributed is written where it
//! landed. The one arc written is the internal reference each instance carries
//! to the prototype holding its contents.
//!
//! What survives is what a reader would still ask for — the tree of active
//! prims, each prim's metadata, and each property's declaration, value and
//! targets.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::usd::{
    Attribute, DefProperty, Prim, PrimDefinition, PrimPredicate, PrimStatus, PrimTypeInfo, SpecSite, Stage,
};
use crate::{Result, pcp, sdf, tf, ts, vt};

/// Fields flattening does not copy.
///
/// The first group says how a prim composes rather than what it holds:
/// flattening has already applied them, and an arc copied into the flattened
/// layer would be composed again by whoever opened it. The internal reference
/// an instance carries to its prototype is written on its own. The second is
/// written from the composed answer instead, so copying it too would write it
/// twice. The clip fields are in the second group: the samples a clip
/// supplies are written into the attribute's own `timeSamples`, and a clip's
/// schedule cannot survive a layer that no longer has the arcs it was
/// scheduled over.
// TODO: `sdf` half-owns this vocabulary already — `FieldKey::folds_list_ops`,
// `is_children_field`, `pcp::clip::CLIP_FIELDS` and
// `SchemaRegistry::is_disallowed_field` each spell a piece of it. Classifying a
// field on `FieldKey` itself would let all five ask one question.
const NOT_COPIED: &[sdf::FieldKey] = &[
    sdf::FieldKey::References,
    sdf::FieldKey::Payload,
    sdf::FieldKey::InheritPaths,
    sdf::FieldKey::Specializes,
    sdf::FieldKey::VariantSetNames,
    sdf::FieldKey::VariantSelection,
    sdf::FieldKey::Relocates,
    sdf::FieldKey::TypeName,
    sdf::FieldKey::ApiSchemas,
    sdf::FieldKey::Default,
    sdf::FieldKey::TimeSamples,
    sdf::FieldKey::Spline,
    sdf::FieldKey::TargetPaths,
    sdf::FieldKey::ConnectionPaths,
    sdf::FieldKey::Variability,
    sdf::FieldKey::Custom,
    sdf::FieldKey::Clips,
    sdf::FieldKey::ClipSets,
];

/// How many properties of a prim are read under one composition borrow,
/// which bounds the reads held before they are written.
const PROPERTY_BATCH: usize = 64;

/// Fields the layer stack owned, which only its pseudo-root could carry.
const STACK_FIELDS: &[sdf::FieldKey] = &[
    sdf::FieldKey::SubLayers,
    sdf::FieldKey::SubLayerOffsets,
    sdf::FieldKey::LayerRelocates,
    sdf::FieldKey::ExpressionVariables,
];

/// What flattening writes for an `asset` path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlattenAssets {
    /// Anchored beside the layer that authored it, without being resolved,
    /// so it names the same asset wherever the flattened layer is read (C++
    /// `UsdStage::Flatten`). Its expression, if any, is evaluated first, and
    /// a path nested in a dictionary is anchored too.
    Anchored,
    /// As authored, its expression evaluated, for a reader that anchors the
    /// paths itself, such as a schema generator writing a fallback into code
    /// (C++ `UsdFlattenLayerStack` takes this choice as its
    /// `resolveAssetPathFn`).
    Authored,
}

impl FlattenAssets {
    /// The value-resolution mode that reads asset paths this way.
    fn mode(self) -> pcp::AssetMode {
        match self {
            Self::Anchored => pcp::AssetMode::Anchor,
            Self::Authored => pcp::AssetMode::Authored,
        }
    }
}

impl Stage {
    /// The composed stage written into one layer (C++ `UsdStage::Flatten`),
    /// with each `asset` path [anchored](FlattenAssets::Anchored).
    ///
    /// The result is an anonymous layer, which anchors nothing, so an asset
    /// path it carries is anchored beside the layer that authored it.
    pub fn flatten(&self) -> Result<sdf::Layer> {
        self.flatten_with(FlattenAssets::Anchored)
    }

    /// The composed stage written into one layer, with each `asset` path as
    /// `assets` says; [`flatten`](Self::flatten) anchors them.
    ///
    /// A deactivated prim is left out with its subtree (C++
    /// `UsdStage::Flatten` prunes it). A target, a connection or a
    /// `defaultPrim` that names it is written as composed.
    ///
    /// Instancing survives. Each prototype is written once, at a root of its
    /// own named `/Flattened_Prototype_N`, and each instance reaches the
    /// prototype's contents through an internal reference to that root.
    ///
    /// What a value clip supplies is written as time samples, at each time
    /// the clip set lists, with a block where a set that owns the attribute
    /// supplies nothing (C++ `MakeTimeSampleMapForFlatten`).
    pub fn flatten_with(&self, assets: FlattenAssets) -> Result<sdf::Layer> {
        self.settle()?;
        let assets = assets.mode();
        let root = sdf::Path::abs_root();
        let mut data = sdf::Data::rooted();
        write_fields(&mut data, &root, stage_fields(self, assets)?);

        // Every active prim, whatever its other status: abstract, undefined
        // and unloaded prims are written too. A schema library is nothing but
        // abstract class prims. Neither walk descends into an instance, whose
        // contents its prototype holds.
        let active = PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::empty());
        let prototypes = Prototypes::name(self)?;

        // Each parent's `primChildren`, in the order the walks write its
        // children, written once both walks are done.
        let mut children: sdf::PathMap<Vec<tf::Token>> = sdf::PathMap::default();
        let mut list = |dest: &sdf::Path| {
            let (Some(parent), Some(name)) = (dest.parent(), dest.name()) else {
                unreachable!("a prim path below the root has a parent and a name");
            };
            children.entry(parent).or_default().push(name.into());
        };

        // The prototypes go first, grouped at the top of the layer as C++
        // writes them.
        // TODO(rayon): each prototype's subtree, and each prim of the main
        // walk, is written independently of every other, and the child lists
        // are written once both walks are done, so the order specs land in
        // does not matter. The composed reads need `Stage` shared across
        // threads, which its caches' cells prevent; with them split out, each
        // worker would read its prims into spec batches one thread inserts.
        for (prototype, flattened) in &prototypes.flattened {
            for prim in self.prim(prototype)?.filtered_subtree(active)? {
                let prim = prim?;
                let dest = prim
                    .path()
                    .replace_prefix(prototype, flattened)
                    .expect("a prim of the prototype's subtree");
                write_prim(&mut data, &prim, &dest, &prototypes, assets)?;
                list(&dest);
            }
        }
        for prim in self.prim(&root)?.filtered_descendants(active)? {
            let prim = prim?;
            write_prim(&mut data, &prim, prim.path(), &prototypes, assets)?;
            list(prim.path());
        }
        for (parent, names) in children {
            sdf::AbstractData::set_field(
                &mut data,
                &parent,
                sdf::ChildrenKey::PrimChildren.as_str(),
                vt::Value::TokenVec(names.into()),
            );
        }

        let tag = format!("flattened {}", self.root_layer().identifier());
        Ok(sdf::Layer::new(sdf::Layer::anonymous_identifier(tag), Box::new(data)))
    }
}

/// Where each of a stage's prototypes is written in its flattened layer: the
/// `/Flattened_Prototype_N` root that stands for each `/__Prototype_N` root
/// (C++ `_GenerateFlattenedPrototypePath`).
///
/// A `__Prototype_N` name means a prototype only to the stage that minted
/// it. The flattened layer gives each a name of its own.
struct Prototypes {
    /// The root each prototype root is written at, sorted by path, the order
    /// [`Stage::prototypes`] lists them in and [`Prototypes::name`] numbers
    /// them in.
    flattened: BTreeMap<sdf::Path, sdf::Path>,
}

impl Prototypes {
    /// Numbers the stage's prototypes in the order it lists them, skipping a
    /// name a prim of the stage already holds.
    // TODO(perf): `Stage::prototypes` discovers instances by walking the whole
    // stage, which the flatten walk then walks again, even where no prim is
    // instanced. A stage that knew it held no instanceable prim could skip
    // the discovery.
    fn name(stage: &Stage) -> Result<Self> {
        let mut flattened = BTreeMap::new();
        let mut number = 0;
        for root in stage.prototypes()? {
            let path = loop {
                number += 1;
                let path = sdf::path(format!("/Flattened_Prototype_{number}"))?;
                if !stage.prim(&path)?.is_valid()? {
                    break path;
                }
            };
            flattened.insert(root, path);
        }
        Ok(Self { flattened })
    }

    /// Composed targets or connections as the flattened layer states them:
    /// one in a prototype's namespace moved under the root standing for that
    /// prototype, and one naming a prototype the stage does not hold dropped,
    /// since no prim stands there (C++ `_RemapTargetPaths` and
    /// `_RemovePrototypeTargetPaths`).
    fn targets(&self, paths: Vec<sdf::Path>) -> Vec<sdf::Path> {
        paths
            .into_iter()
            .filter_map(|path| {
                if !pcp::is_prototype_namespace(&path) {
                    return Some(path);
                }
                let root = path.root_prim()?;
                path.replace_prefix(&root, self.flattened.get(&root)?)
            })
            .collect()
    }
}

/// Writes one composed prim, and every property it carries, at `dest`.
/// `prototypes` names the root each instance refers to and translates the
/// targets and connections. The caller lists `dest` in its parent's
/// `primChildren`.
fn write_prim(
    data: &mut dyn sdf::AbstractData,
    prim: &Prim,
    dest: &sdf::Path,
    prototypes: &Prototypes,
    assets: pcp::AssetMode,
) -> Result<()> {
    let stage = prim.stage();
    // A spec starts as an `over`, as C++ creates it, and takes the composed
    // specifier with the other fields its sites author.
    let type_name = prim.type_name()?.unwrap_or_default();
    sdf::declare_prim(data, dest, sdf::Specifier::Over, type_name.as_str());
    write_fields(
        data,
        dest,
        spec_fields(
            site_fields(&prim.prim_stack()?)?,
            &[],
            composed(stage, prim.path(), assets),
        )?,
    );

    // The composed list is what the prim has applied, however the layers said
    // so, and an explicit list is how a single layer says it.
    let applied = prim.api_schemas()?;
    if !applied.is_empty() {
        let list_op = sdf::TokenListOp::explicit(applied);
        data.set_field(dest, sdf::FieldKey::ApiSchemas.as_str(), list_op.into());
    }

    // An instance refers to its prototype, which holds its contents. C++
    // adds the reference to the legacy `add` list. A stage with no prototype
    // has no instance to ask about.
    if !prototypes.flattened.is_empty()
        && let Some(prototype) = prim.prototype()?
    {
        let flattened = prototypes.flattened.get(&prototype);
        debug_assert!(flattened.is_some(), "`Stage::prototypes` lists {prototype}");
        if let Some(flattened) = flattened {
            let reference = sdf::Reference {
                prim_path: flattened.clone(),
                ..Default::default()
            };
            let list_op = sdf::ReferenceListOp::added([reference]);
            data.set_field(dest, sdf::FieldKey::References.as_str(), list_op.into());
        }
    }

    // Whether clip metadata reaches the prim, so a value clip may answer for
    // its attributes.
    let path = prim.path();
    let clips = stage.masked_opinions(path, |g, cache| cache.prim_may_have_clips(g, path))?;
    let names = written_properties(prim, clips)?;
    // Loading a clip layer for an attribute's samples runs user code, which
    // may edit a layer. Where clips reach the prim, each property is read
    // once the one before it is written.
    let batch = match clips {
        true => 1,
        false => PROPERTY_BATCH,
    };
    let mut properties = Vec::new();
    for names in names.chunks(batch) {
        let schema = stage.prim_type_info_composed(path)?;
        let reads = read_properties(prim, names, &schema, clips, assets)?;
        for (name, reads) in names.iter().zip(reads) {
            if write_property(data, prim, dest, name, &schema, reads, clips, prototypes, assets)? {
                properties.push(name.clone());
            }
        }
    }
    if !properties.is_empty() {
        data.set_field(
            dest,
            sdf::ChildrenKey::PropertyChildren.as_str(),
            vt::Value::TokenVec(properties.into()),
        );
    }
    Ok(())
}

/// The properties of `prim` a flattened layer writes, in the prim's order:
/// each one a layer authors, and each one its schema declares that a value
/// clip set owns (C++ `_CopyPrim` copies a property with an authored value as
/// well as an authored one, and C++ counts a value from a clip set that owns
/// the property even where the set blocks it). Only a prim clip metadata
/// reaches, as `clips` says, can hold the second kind.
fn written_properties(prim: &Prim, clips: bool) -> Result<Vec<tf::Token>> {
    if !clips {
        return prim.authored_property_names();
    }
    let authored: HashSet<tf::Token> = prim.authored_property_names()?.into_iter().collect();
    let mut names = Vec::new();
    // TODO(perf): each declared property no layer authors is resolved to learn
    // whether a clip set owns it, and resolved again when written. The
    // attributes the prim's clip manifests declare are the only candidates.
    for name in prim.property_names()? {
        if authored.contains(&name) || prim.attribute(name.clone()).resolve_info()?.clips_own() {
            names.push(name);
        }
    }
    Ok(names)
}

/// What composition gives one property of a prim, read with the prim's
/// other properties ([`read_properties`]). A prim the stage's population does
/// not reach, or a prototype root, reads as nothing at all.
#[derive(Default)]
struct Reads {
    /// The type of its strongest spec.
    spec_type: Option<sdf::SpecType>,
    /// Which value opinions the specs hold.
    values: Values,
    /// The composed `typeName`, `variability` and `custom`, each read where
    /// a spec authors it and the property's schema leaves it to composition.
    type_name: Option<tf::Token>,
    variability: Option<sdf::Variability>,
    custom: Option<bool>,
    /// The other fields, as [`spec_fields`] keeps them.
    fields: Vec<(String, vt::Value)>,
    /// The composed `default`, where a spec holds one and no clip metadata
    /// reaches the prim, before the schema tier closes it.
    default: Option<pcp::TimedValue>,
    /// The composed samples, where the strongest value opinion is a sample
    /// map and no clip metadata reaches the prim.
    samples: Option<sdf::TimeSampleMap>,
    /// The composed connections of an attribute, or targets of a
    /// relationship.
    paths: Vec<sdf::Path>,
}

/// Which value opinions the specs of an attribute hold, strongest first.
///
/// The strongest spec holding samples, a spline or a `default` answers at a
/// numeric time, and there are samples to write where it holds samples. The
/// specs are looked at down to the strongest `default`.
#[derive(Default, Clone, Copy)]
struct Values {
    /// Whether the strongest value opinion at a numeric time is a sample
    /// map.
    samples_win: bool,
    /// Whether a spec holds a `default`.
    default: bool,
    /// Whether a spec holds a spline.
    spline: bool,
}

impl Values {
    /// The value opinions `specs` hold.
    fn of(specs: &[pcp::OutlinedFields]) -> Self {
        let mut values = Self::default();
        let mut numeric_found = false;
        for spec in specs {
            let has_samples = spec.has(sdf::FieldKey::TimeSamples);
            let has_spline = spec.has(sdf::FieldKey::Spline);
            let has_default = spec.has(sdf::FieldKey::Default);
            values.default |= has_default;
            values.spline |= has_spline;
            if !numeric_found && (has_samples || has_spline || has_default) {
                numeric_found = true;
                values.samples_win = has_samples;
            }
            if numeric_found && has_default {
                break;
            }
        }
        values
    }
}

/// Reads what composition gives each property of `prim` in `names`, in
/// order, under one composition borrow. `schema` is the prim's, and `clips`
/// is whether clip metadata reaches it, in which case the samples are left
/// for [`held`] to read and the `default` for [`write_property`] to read
/// after it.
fn read_properties(
    prim: &Prim,
    names: &[tf::Token],
    schema: &PrimTypeInfo,
    clips: bool,
    assets: pcp::AssetMode,
) -> Result<Vec<Reads>> {
    if names.is_empty() {
        return Ok(Vec::new());
    }
    let stage = prim.stage();
    let sources = names
        .iter()
        .map(|name| prim.path().append_property(name.as_str()))
        .collect::<Result<Vec<_>, _>>()?;
    let interp = stage.interpolation();
    let reads = stage.masked_opinions(prim.path(), |g, c| {
        let indexed = c.composing_prim(g, prim.path())?;
        let reads = names
            .iter()
            .zip(&sources)
            .map(|(name, source)| read_property(g, c, &indexed, schema, name, source, clips, assets, &interp));
        reads.collect::<Result<Vec<_>, _>>().map(Some)
    })?;
    // A prim the population does not reach reads as nothing, and its
    // properties are what its schema alone declares.
    Ok(reads.unwrap_or_else(|| names.iter().map(|_| Reads::default()).collect()))
}

/// The composed reads [`write_property`] writes the property at `source`
/// from, `name` on a prim whose schema is `schema` and which `prim`
/// composes. A read is skipped where no spec authors the field it would
/// compose, which then composes to nothing.
#[allow(clippy::too_many_arguments)] // The prim's shared reads, passed down whole.
fn read_property(
    g: &pcp::LayerView<'_>,
    c: &mut pcp::IndexCache,
    prim: &pcp::IndexedPrim,
    schema: &PrimTypeInfo,
    name: &tf::Token,
    source: &sdf::Path,
    clips: bool,
    assets: pcp::AssetMode,
    interp: &dyn pcp::Interp,
) -> Result<Reads, pcp::QueryError> {
    let suffix = source.property_suffix();
    let declared = schema.prim_definition().property(name);
    let declared_type = declared.as_ref().map(|property| property.spec_type());
    let composed_type = declared_type_name(declared.as_ref()).is_none();
    // A schema that declares the property declares its variability, and
    // makes it no custom property.
    let undeclared = declared.is_none();
    // The declaration fields composition answers for, judged by the kind
    // the schema declares. Where the specs author the other kind, a field
    // that kind needs beyond these is read on its own.
    let folds = pcp::OutlinedFields::default()
        .with(sdf::FieldKey::TypeName, composed_type)
        .with(
            sdf::FieldKey::Variability,
            undeclared || declared_type == Some(sdf::SpecType::Relationship),
        )
        .with(sdf::FieldKey::Custom, undeclared);
    let outline = c.property_outline(g, prim, suffix, folds)?;
    // A declared attribute no layer authors, which a value clip set owns,
    // takes the spec type its schema declares.
    let spec_type = outline.spec_type.or(declared_type);
    if !matches!(spec_type, Some(sdf::SpecType::Attribute | sdf::SpecType::Relationship)) {
        return Ok(Reads {
            spec_type: outline.spec_type,
            ..Reads::default()
        });
    }
    let authored = outline.authored;
    let values = Values::of(&outline.specs);
    let mut reads = Reads {
        spec_type: outline.spec_type,
        values,
        fields: spec_fields(outline.fields, &[], |key| {
            c.field_in(g, prim, Some(suffix), key, assets)
        })?,
        ..Reads::default()
    };
    if undeclared {
        reads.custom = cast_custom(outline.custom?);
    }
    // A composed `variability` that is no variability, a block the spec that
    // answers stores, is refused as C++ `SdfSpec::SetInfo` refuses it, which
    // leaves the flattened spec `varying`.
    if spec_type == Some(sdf::SpecType::Relationship) {
        let variability = sdf::FieldKey::Variability;
        let composed = match (folds.has(variability), authored.has(variability)) {
            (true, _) => outline.variability?,
            (false, true) => c.field_in(g, prim, Some(suffix), variability.as_str(), pcp::AssetMode::Resolve)?,
            (false, false) => None,
        };
        reads.variability = composed.and_then(vt::Value::try_as_variability);
        if authored.has(sdf::FieldKey::TargetPaths) {
            reads.paths = c.relationship_targets(g, source)?;
        }
        return Ok(reads);
    }

    if composed_type {
        // A strongest opinion that holds no token composes to no token
        // either, as a field read composes it.
        reads.type_name = outline.type_name?.and_then(vt::Value::try_as_token);
    }
    if undeclared {
        reads.variability = outline.variability?.and_then(vt::Value::try_as_variability);
    }
    if reads.values.default && !clips {
        let read = pcp::ValueRead {
            assets,
            ..pcp::ValueRead::default()
        };
        reads.default = Some(c.value_in(g, prim, suffix, None, interp, read)?);
    }
    // TODO(perf): `time_samples`, `connection_paths` and
    // `relationship_targets` take the property's path, and each looks up the
    // prim's index again. Forms that take `prim` would skip the lookup.
    if reads.values.samples_win && !clips {
        reads.samples = c.time_samples(g, source, assets, true)?;
    }
    if authored.has(sdf::FieldKey::ConnectionPaths) {
        reads.paths = c.connection_paths(g, source)?;
    }
    Ok(reads)
}

/// The `custom` a flattened spec states for the composed `custom` metadata
/// `composed`, cast to a bool as C++ `SdfSpec::SetInfo` casts the value it
/// sets: a nonzero number is `true`. A value that does not cast, a block
/// included, is refused, which leaves the flattened spec not custom.
fn cast_custom(composed: Option<vt::Value>) -> Option<bool> {
    composed?
        .coerce_to_kind(vt::ValueKind::Bool)
        .ok()
        .and_then(vt::Value::try_as_bool)
}

/// The type the schema declares for a property, where it declares the
/// property, as `declared`, and a type for it.
fn declared_type_name<'a>(declared: Option<&DefProperty<'a>>) -> Option<&'a vt::Value> {
    declared.and_then(|property| property.field(sdf::FieldKey::TypeName.as_str()))
}

/// The variability the prim definition declares for the property `name`,
/// where it declares the property at all.
fn declared_variability(definition: &PrimDefinition, name: &tf::Token) -> Option<sdf::Variability> {
    match definition.has_property(name) {
        true => definition.property(name).map(|property| property.variability()),
        false => None,
    }
}

/// Writes one composed property of `prim`, which is written at `dest`, from
/// what `reads` holds of it: its declaration, the fields around it, and
/// what it holds. `schema` is the prim's, and `clips` is whether clip
/// metadata reaches the prim. Returns whether it wrote a spec, which the
/// caller lists in the prim's `propertyChildren`.
#[allow(clippy::too_many_arguments)] // The prim's shared reads, passed down whole.
fn write_property(
    data: &mut dyn sdf::AbstractData,
    prim: &Prim,
    dest: &sdf::Path,
    name: &tf::Token,
    schema: &PrimTypeInfo,
    reads: Reads,
    clips: bool,
    prototypes: &Prototypes,
    assets: pcp::AssetMode,
) -> Result<bool> {
    let path = dest.append_property(name.as_str())?;
    let definition = schema.prim_definition();
    let declared = definition.property(name);
    let declared_type = declared.as_ref().map(|property| property.spec_type());
    // A property a schema declares is never custom, and its reads leave
    // `custom` unread.
    let custom = reads.custom.unwrap_or(false);
    // A declared attribute no layer authors, which a value clip set owns,
    // takes the spec type its schema declares.
    match reads.spec_type.or(declared_type) {
        Some(sdf::SpecType::Attribute) => {
            let attribute = prim.attribute(name.clone());
            // A schema that declares the attribute declares its type and
            // variability outright.
            let type_name = match declared_type_name(declared.as_ref()) {
                Some(declared) => declared.clone().try_as_token(),
                None => reads.type_name,
            };
            let type_name = type_name
                .and_then(|token| sdf::ValueTypeName::find(token.as_str()))
                .unwrap_or(sdf::ValueTypeName::TOKEN);
            let variability = match declared_variability(definition, name) {
                Some(declared) => declared,
                None => reads.variability.unwrap_or_default(),
            };
            sdf::declare_property(
                data,
                &path,
                sdf::SpecType::Attribute,
                Some(type_name.clone()),
                variability,
                custom,
            );
            write_fields(data, &path, reads.fields);

            let held = held(&attribute, reads.values, reads.default, reads.samples, clips, assets)?;
            if let Some(value) = held.default {
                data.set_field(&path, sdf::FieldKey::Default.as_str(), value);
            }
            if let Some(samples) = held.samples {
                data.set_field(
                    &path,
                    sdf::FieldKey::TimeSamples.as_str(),
                    vt::Value::TimeSamples(samples),
                );
            }
            if let Some(spline) = held.spline {
                // A spline the composed type does not take is one the stage
                // reads and no layer can declare: a stronger site redeclared
                // the attribute.
                // TODO: an asset path in a knot's custom data is written as
                // its layer holds it, as C++ writes it. Anchoring it takes
                // the flatten asset policy applied to each knot's dictionary
                // with the site the spline was read from.
                type_name.validate_spline(&spline).map_err(sdf::AuthoringError::from)?;
                data.set_field(&path, sdf::FieldKey::Spline.as_str(), vt::Value::Spline(spline));
            }
            // Connections are composed paths on the stage. Only those into a
            // prototype need translating, and an explicit list is how one
            // layer states them.
            write_targets(data, &path, sdf::FieldKey::ConnectionPaths, reads.paths, prototypes);
        }
        Some(sdf::SpecType::Relationship) => {
            // A relationship carries the field only where it is uniform, that
            // being the spelling `rel` and the reverse of how an attribute
            // reads, so an unauthored one is the `varying rel` a schema wrote.
            let variability = reads.variability.unwrap_or_default();
            sdf::declare_property(data, &path, sdf::SpecType::Relationship, None, variability, custom);
            write_fields(data, &path, reads.fields);
            write_targets(data, &path, sdf::FieldKey::TargetPaths, reads.paths, prototypes);
        }
        // A property a schema declares but nothing gives a value has nothing
        // to write; its fallback belongs to the schema, not to this layer.
        _ => return Ok(false),
    }
    Ok(true)
}

/// The stage metadata a standalone layer still carries: the composed
/// pseudo-root metadata of the session and root layers, less the fields that
/// describe the layer stack it came from (C++ `UsdStage::Flatten`, through
/// `_ListPseudoRootMetadataFieldsImpl`). A session layer's `defaultPrim` is
/// written over the root layer's, as C++ writes it.
///
/// C++ keeps `expressionVariables`. A flattened layer holds every expression
/// already evaluated, so here it is dropped with the other stack fields.
fn stage_fields(stage: &Stage, assets: pcp::AssetMode) -> Result<Vec<(String, vt::Value)>> {
    let names = {
        let root = sdf::Path::abs_root();
        let layers = stage.layer_view()?;
        layers
            .stage_metadata_layers()
            .flat_map(|id| layers.layer(id).data().list_fields(&root).unwrap_or_default())
            .collect()
    };
    spec_fields(names, STACK_FIELDS, |name| stage.stage_metadata_with(name, assets))
}

/// The field names every site in `sites` authors.
fn site_fields(sites: &[SpecSite]) -> Result<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    for site in sites {
        let layer = site.layer.try_borrow()?;
        names.extend(layer.data().list_fields(&site.path).unwrap_or_default());
    }
    Ok(names)
}

/// The fields one composed spec carries, less what flattening resolved and
/// what is written from a composed answer instead.
///
/// The names are what any site of the spec authors, and the values come from
/// `read`, the stage's composed answer, because a per-site value is not the
/// composed one — strongest wins, dictionaries merge, and `variability` takes
/// the weakest opinion.
fn spec_fields<E>(
    names: BTreeSet<String>,
    also_dropped: &[sdf::FieldKey],
    mut read: impl FnMut(&str) -> Result<Option<vt::Value>, E>,
) -> Result<Vec<(String, vt::Value)>, E> {
    let mut fields = Vec::with_capacity(names.len());
    for name in names {
        if !copied(&name, also_dropped) {
            continue;
        }
        if let Some(value) = read(&name)? {
            fields.push((name, value));
        }
    }
    Ok(fields)
}

/// The reader [`spec_fields`] takes for the composed field of the spec at
/// `path`.
fn composed<'a>(
    stage: &'a Stage,
    path: &'a sdf::Path,
    assets: pcp::AssetMode,
) -> impl Fn(&str) -> Result<Option<vt::Value>> + 'a {
    move |name| Ok(stage.field_with(path, name, assets)?)
}

/// What an attribute holds, as the one site that answers for it.
struct Held {
    default: Option<vt::Value>,
    samples: Option<sdf::TimeSampleMap>,
    /// The spline that answers at a numeric time, in stage time (C++
    /// `UsdStage::Flatten` writes the spline a resolve info names).
    spline: Option<ts::Spline>,
}

/// What an attribute holds, from the specs that answer for it.
///
/// The two opinions resolve by different walks, so they are asked for
/// separately. A numeric time takes the strongest site holding samples, a
/// spline or a `default`, and reads its samples — so a stronger `default` or
/// spline hides weaker samples entirely.
/// The default time skips samples altogether, so the strongest `default` is
/// the answer wherever it sits, even under a site whose samples won above.
/// Writing both is what lets one layer answer the way the stage did.
///
/// Each is taken from composition rather than from the layer, since
/// composition is what applies a layer offset to a time code, maps a path
/// expression into stage namespace, and anchors an asset path. A `default`
/// that resolves to no value is written as a block, which hides the weaker
/// opinions as the stage did, and the samples keep their blocks (C++
/// `UsdStage::Flatten` writes `SdfValueBlock` where `Get` fails).
///
/// `values` says which value opinions the specs hold, and `default` and
/// `samples` are the composed ones [`read_property`] read. `clips` is whether
/// clip metadata reaches the attribute's prim, whose `default` and samples
/// are read here instead, each by a read that may load a clip layer. Where a
/// clip set owns the attribute, the samples are what the set supplies, and a
/// block where it supplies nothing (C++ names the set the source either way).
fn held(
    attribute: &Attribute,
    values: Values,
    default: Option<pcp::TimedValue>,
    samples: Option<sdf::TimeSampleMap>,
    clips: bool,
    assets: pcp::AssetMode,
) -> Result<Held> {
    // TODO(perf): the resolve walk answers whether a clip set owns the
    // attribute, which the composed reads walk the sites again to learn.
    let clips_own = clips && attribute.resolve_info()?.clips_own();
    let samples = match clips_own {
        // A clip set that owns the attribute answers for the samples instead.
        true => Some(clip_samples(attribute, assets)?),
        false if clips && values.samples_win => attribute.stage().time_samples_with(attribute.path(), assets, true)?,
        false => samples,
    };

    let default = match default {
        Some(value) => Some(attribute.finish_composition(value)?),
        None if clips && values.default => Some(attribute.value_with(None, assets)?),
        None => None,
    }
    .map(|value| value.unwrap_or(vt::Value::ValueBlock));

    // Whether a spline answers is the resolve walk's to say: a site's empty
    // sample map does not hide its spline. The walk is asked only where a
    // site holds a spline at all.
    let spline = match values.spline && !clips_own {
        true => attribute.spline()?,
        false => None,
    };

    Ok(Held {
        default,
        samples,
        spline,
    })
}

/// The samples a value-clip set supplies for `attribute`, baked into one map
/// (C++ `_TimeSampleMapResolver::ProcessClips`): at each time the set lists,
/// the value the stage reads there, and a block where it reads none.
// TODO(perf): each time resolves the attribute afresh, and copies the sample
// it decoded out of the clip. The clip set, queried once for every time,
// would answer them all and move each decoded sample into the map.
fn clip_samples(attribute: &Attribute, assets: pcp::AssetMode) -> Result<sdf::TimeSampleMap> {
    attribute
        .time_sample_times()?
        .into_iter()
        .map(|time| {
            let value = attribute.value_with(Some(time), assets)?;
            Ok((time, value.unwrap_or(vt::Value::ValueBlock)))
        })
        .collect()
}

/// Whether a field is one flattening writes down rather than resolves away.
///
/// `also_dropped` is what only one kind of spec sheds: the pseudo-root loses
/// the fields its layer stack owned, which no other spec carries.
fn copied(name: &str, also_dropped: &[sdf::FieldKey]) -> bool {
    !sdf::is_children_field(name) && !NOT_COPIED.iter().chain(also_dropped).any(|key| key.as_str() == name)
}

/// Writes composed targets or connections as the explicit list op one layer
/// states them with, as `prototypes` translates them. A list left empty is
/// not written, as C++ assigns no items to it.
fn write_targets(
    data: &mut dyn sdf::AbstractData,
    path: &sdf::Path,
    key: sdf::FieldKey,
    paths: Vec<sdf::Path>,
    prototypes: &Prototypes,
) {
    let paths = prototypes.targets(paths);
    if paths.is_empty() {
        return;
    }
    data.set_field(path, key.as_str(), sdf::PathListOp::explicit(paths).into());
}

/// Writes every field composition left on a spec.
fn write_fields(data: &mut dyn sdf::AbstractData, path: &sdf::Path, fields: Vec<(String, vt::Value)>) {
    for (key, value) in fields {
        data.set_field(path, &key, value);
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path as FsPath;

    use super::*;
    use crate::usd::Property;
    use crate::usd::stage::tests::MakeStage;
    use crate::{pcp, usd};

    /// Flattening inside an edit of the stage's layers fails with `Busy`.
    #[test]
    fn flatten_inside_edit_busy() -> Result<()> {
        let stage = Stage::builder().make_stage(vec![size_layer("root.usda", 1.0)], 0, pcp::Diagnostics::default());
        let flattened = sdf::layer_store::tests::inside_edit(&stage.root_layer(), || stage.flatten());
        assert!(
            matches!(&flattened, Err(crate::Error::Query(error)) if error.is_busy()),
            "{flattened:?}"
        );
        assert!(stage.flatten().is_ok(), "outside the edit, the stage flattens");
        Ok(())
    }

    /// Authors one layer, since every test here builds its input by hand.
    fn layer(name: &str, author: impl FnOnce(&mut dyn sdf::AbstractData)) -> sdf::Layer {
        let mut layer = sdf::Layer::new_in_memory(name);
        layer
            .edit(|edit| {
                author(edit.data_mut());
                Ok(())
            })
            .expect("authored");
        layer
    }

    /// Declares `/Prim.size` with a default.
    fn size_layer(name: &str, size: f64) -> sdf::Layer {
        layer(name, |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.size",
                sdf::ValueTypeName::DOUBLE,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &sdf::Path::new("/Prim.size").expect("path"),
                "default",
                vt::Value::Double(size),
            );
        })
    }

    /// The answer composition gives is the one written down, once.
    #[test]
    fn strongest_value_written() {
        let stage = Stage::builder().make_stage(
            vec![size_layer("strong.usda", 2.0), size_layer("weak.usda", 1.0)],
            0,
            pcp::Diagnostics::default(),
        );

        let flattened = stage.flatten().expect("flattens");
        let value = flattened
            .attribute("/Prim.size")
            .expect("a path")
            .expect("the attribute")
            .get::<vt::Value>("default")
            .expect("a default");
        assert_eq!(value, vt::Value::Double(2.0), "the weaker layer is not consulted again");
    }

    /// An arc is resolved, not copied: what it contributed is written where it
    /// landed, and the arc itself is gone.
    #[test]
    fn arcs_resolved_not_copied() {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Class", sdf::Specifier::Class, "").expect("class");
            sdf::AttributeSpec::new(
                data,
                "/Class.color",
                sdf::ValueTypeName::DOUBLE,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &sdf::Path::new("/Class.color").expect("path"),
                "default",
                vt::Value::Double(7.0),
            );

            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            let inherits = sdf::PathListOp::explicit([sdf::Path::new("/Class").expect("path")]);
            data.set_field(
                &sdf::Path::new("/Prim").expect("path"),
                sdf::FieldKey::InheritPaths.as_str(),
                vt::Value::PathListOp(inherits),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let prim = flattened.prim("/Prim").expect("a path").expect("the prim");
        assert!(
            !prim.has_field(sdf::FieldKey::InheritPaths.as_str()),
            "the inherit would compose a second time"
        );
        let value = flattened
            .attribute("/Prim.color")
            .expect("a path")
            .expect("the inherited attribute is written where it landed")
            .get::<vt::Value>("default");
        assert_eq!(value, Some(vt::Value::Double(7.0)));
    }

    /// A relationship keeps its composed targets.
    #[test]
    fn targets_survive() {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Target", sdf::Specifier::Def, "").expect("target");
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::RelationshipSpec::new(data, "/Prim.rel", sdf::Variability::Uniform, false).expect("rel");
            let targets = sdf::PathListOp::explicit([sdf::Path::new("/Target").expect("path")]);
            data.set_field(
                &sdf::Path::new("/Prim.rel").expect("path"),
                sdf::FieldKey::TargetPaths.as_str(),
                vt::Value::PathListOp(targets),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let targets = flattened
            .relationship("/Prim.rel")
            .expect("a path")
            .expect("the relationship")
            .get::<sdf::PathListOp>(sdf::FieldKey::TargetPaths.as_str())
            .expect("targets");
        assert_eq!(targets.explicit_items(), vec![sdf::Path::new("/Target").expect("path")]);
    }

    /// A relationship keeps the variability it was declared with, either way.
    ///
    /// The field is authored only where it is uniform — the `rel` spelling —
    /// so an unauthored one is a `varying rel` and not an absent opinion.
    #[test]
    fn rel_variability_survives() {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::RelationshipSpec::new(data, "/Prim.plain", sdf::Variability::Uniform, false).expect("uniform");
            sdf::RelationshipSpec::new(data, "/Prim.loose", sdf::Variability::Varying, false).expect("varying");
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let variability = |path: &str| {
            flattened
                .relationship(path)
                .expect("a path")
                .expect("the relationship")
                .get::<sdf::Variability>(sdf::FieldKey::Variability.as_str())
        };
        assert_eq!(variability("/Prim.plain"), Some(sdf::Variability::Uniform));
        assert_eq!(
            variability("/Prim.loose"),
            None,
            "varying is what an absent field means"
        );
    }

    /// A block in `variability` or `custom` is no opinion: the weakest
    /// variability under it still wins, and a `true` under it still makes
    /// the attribute custom, read on the stage and flattened alike.
    #[test]
    fn declaration_block_skipped() -> Result<()> {
        let opinion = |name: &str, sublayers: &[&str], variability: vt::Value, custom: vt::Value| {
            layer(name, |data| {
                if !sublayers.is_empty() {
                    let sublayers = sublayers.iter().map(|&sublayer| sublayer.to_owned()).collect();
                    data.set_field(
                        &sdf::Path::abs_root(),
                        sdf::FieldKey::SubLayers.as_str(),
                        vt::Value::StringVec(sublayers),
                    );
                }
                sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
                sdf::AttributeSpec::new(
                    data,
                    "/Prim.x",
                    sdf::ValueTypeName::DOUBLE,
                    sdf::Variability::Varying,
                    false,
                )
                .expect("attribute");
                let path = sdf::Path::new("/Prim.x").expect("path");
                data.set_field(&path, sdf::FieldKey::Variability.as_str(), variability);
                data.set_field(&path, sdf::FieldKey::Custom.as_str(), custom);
            })
        };
        let stage = Stage::builder().make_stage(
            vec![
                opinion(
                    "strong.usda",
                    &["block.usda", "weak.usda"],
                    vt::Value::Variability(sdf::Variability::Uniform),
                    vt::Value::Bool(false),
                ),
                opinion("block.usda", &[], vt::Value::ValueBlock, vt::Value::ValueBlock),
                opinion(
                    "weak.usda",
                    &[],
                    vt::Value::Variability(sdf::Variability::Varying),
                    vt::Value::Bool(true),
                ),
            ],
            0,
            pcp::Diagnostics::default(),
        );

        let attribute = stage.attribute("/Prim.x")?;
        assert_eq!(attribute.variability()?, Some(sdf::Variability::Varying));
        assert!(attribute.is_custom()?);

        let flattened = stage.flatten()?;
        let spec = flattened.attribute("/Prim.x")?.expect("the attribute");
        assert_eq!(
            spec.get::<sdf::Variability>(sdf::FieldKey::Variability.as_str())
                .unwrap_or_default(),
            sdf::Variability::Varying
        );
        assert_eq!(spec.get::<bool>(sdf::FieldKey::Custom.as_str()), Some(true));
        Ok(())
    }

    /// A stage whose `/Prim.x` is a property of `kind` with one spec per
    /// entry of `opinions`, strongest first, each storing its `field` or,
    /// where `None`, none. The layer `broken` names fails to decode `field`.
    fn property_stage(
        kind: sdf::SpecType,
        field: sdf::FieldKey,
        opinions: &[Option<vt::Value>],
        broken: Option<usize>,
    ) -> Stage {
        let names: Vec<String> = (0..opinions.len()).map(|i| format!("layer{i}.usda")).collect();
        let author = |i: usize, data: &mut dyn sdf::AbstractData| {
            if i == 0 && names.len() > 1 {
                data.set_field(
                    &sdf::Path::abs_root(),
                    sdf::FieldKey::SubLayers.as_str(),
                    vt::Value::StringVec(names[1..].to_vec().into()),
                );
            }
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            match kind {
                sdf::SpecType::Relationship => {
                    sdf::RelationshipSpec::new(data, "/Prim.x", sdf::Variability::Varying, false)
                        .expect("relationship");
                }
                _ => {
                    sdf::AttributeSpec::new(
                        data,
                        "/Prim.x",
                        sdf::ValueTypeName::DOUBLE,
                        sdf::Variability::Varying,
                        false,
                    )
                    .expect("attribute");
                }
            }
            let path = sdf::Path::new("/Prim.x").expect("path");
            match &opinions[i] {
                Some(value) => data.set_field(&path, field.as_str(), value.clone()),
                None => data.erase_field(&path, field.as_str()),
            }
        };
        let layers = (0..opinions.len())
            .map(|i| {
                if broken != Some(i) {
                    return layer(&names[i], |data| author(i, data));
                }
                let mut data = sdf::Data::rooted();
                author(i, &mut data);
                let broken = crate::sdf::layer::tests::Broken {
                    data,
                    field: field.as_str(),
                };
                sdf::Layer::new(names[i].clone(), Box::new(broken))
            })
            .collect();
        Stage::builder().make_stage(layers, 0, pcp::Diagnostics::default())
    }

    /// The `key` the flattened `/Prim.x` stores.
    fn flattened_field(stage: &Stage, key: sdf::FieldKey) -> Result<Option<vt::Value>> {
        let flattened = stage.flatten()?;
        let path = sdf::Path::new("/Prim.x")?;
        let data = flattened.data();
        assert!(data.spec_type(&path).is_some(), "the flattened property");
        Ok(data.try_field(&path, key.as_str())?.map(|value| value.into_owned()))
    }

    /// The variability the flattened `/Prim.x` stores, `varying` where it
    /// stores none.
    fn flattened_variability(stage: &Stage) -> Result<sdf::Variability> {
        Ok(
            flattened_field(stage, sdf::FieldKey::Variability)?.map_or(sdf::Variability::Varying, |value| {
                value.try_as_variability().expect("a variability")
            }),
        )
    }

    const UNIFORM: Option<vt::Value> = Some(vt::Value::Variability(sdf::Variability::Uniform));
    const BLOCK: Option<vt::Value> = Some(vt::Value::ValueBlock);

    /// An attribute's variability is its weakest spec's, and a spec that
    /// stores none is `varying` (C++ `_GetAttrVariabilityImpl` over
    /// `SdfLayer::HasField`, which answers a required field's fallback).
    #[test]
    fn attr_weakest_spec() -> Result<()> {
        let stage = property_stage(
            sdf::SpecType::Attribute,
            sdf::FieldKey::Variability,
            &[UNIFORM, None],
            None,
        );
        let attribute = stage.attribute("/Prim.x")?;
        assert_eq!(attribute.variability()?, Some(sdf::Variability::Varying));
        assert_eq!(
            attribute.metadata::<sdf::Variability>(sdf::FieldKey::Variability.as_str())?,
            Some(sdf::Variability::Varying)
        );
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Varying);

        let stage = property_stage(
            sdf::SpecType::Attribute,
            sdf::FieldKey::Variability,
            &[None, UNIFORM],
            None,
        );
        assert_eq!(
            stage.attribute("/Prim.x")?.variability()?,
            Some(sdf::Variability::Uniform)
        );
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Uniform);
        Ok(())
    }

    /// A relationship's variability is its strongest spec's, as any other
    /// metadata field's is, and a spec that stores none is `varying`.
    #[test]
    fn rel_strongest_spec() -> Result<()> {
        let field = sdf::FieldKey::Variability.as_str();
        let stage = property_stage(
            sdf::SpecType::Relationship,
            sdf::FieldKey::Variability,
            &[None, UNIFORM],
            None,
        );
        let relationship = stage.relationship("/Prim.x")?;
        assert_eq!(
            relationship.metadata::<sdf::Variability>(field)?,
            Some(sdf::Variability::Varying)
        );
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Varying);

        let stage = property_stage(
            sdf::SpecType::Relationship,
            sdf::FieldKey::Variability,
            &[UNIFORM, None],
            None,
        );
        let relationship = stage.relationship("/Prim.x")?;
        assert_eq!(
            relationship.metadata::<sdf::Variability>(field)?,
            Some(sdf::Variability::Uniform)
        );
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Uniform);
        Ok(())
    }

    /// A block the answering spec stores is the metadata value as stored.
    /// The typed attribute read passes over it, to `varying` where every spec
    /// stores one, and flattening refuses it as C++ `SetInfo` does, which
    /// leaves the flattened spec `varying`.
    #[test]
    fn winning_block() -> Result<()> {
        let field = sdf::FieldKey::Variability.as_str();
        let stage = property_stage(
            sdf::SpecType::Attribute,
            sdf::FieldKey::Variability,
            &[UNIFORM, BLOCK],
            None,
        );
        let attribute = stage.attribute("/Prim.x")?;
        assert_eq!(attribute.variability()?, Some(sdf::Variability::Uniform));
        assert_eq!(attribute.metadata::<vt::Value>(field)?, BLOCK);
        assert_eq!(attribute.metadata::<sdf::Variability>(field)?, None);
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Varying);

        let stage = property_stage(
            sdf::SpecType::Attribute,
            sdf::FieldKey::Variability,
            &[BLOCK, BLOCK],
            None,
        );
        let attribute = stage.attribute("/Prim.x")?;
        assert_eq!(attribute.variability()?, Some(sdf::Variability::Varying));
        assert_eq!(attribute.metadata::<vt::Value>(field)?, BLOCK);

        let stage = property_stage(
            sdf::SpecType::Relationship,
            sdf::FieldKey::Variability,
            &[BLOCK, UNIFORM],
            None,
        );
        assert_eq!(stage.relationship("/Prim.x")?.metadata::<vt::Value>(field)?, BLOCK);
        assert_eq!(stage.field::<sdf::Variability>("/Prim.x", field)?, None);
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Varying);
        Ok(())
    }

    /// The `custom` the flattened `/Prim.x` stores, `false` where it stores
    /// none.
    fn flattened_custom(stage: &Stage) -> Result<bool> {
        Ok(flattened_field(stage, sdf::FieldKey::Custom)?.is_some_and(|value| value.try_as_bool().expect("a bool")))
    }

    /// The `custom` metadata of the property `/Prim.x` of `kind` on `stage`.
    fn custom_metadata<T>(stage: &Stage, kind: sdf::SpecType) -> Result<Option<T>>
    where
        T: TryFrom<vt::Value>,
        T::Error: Into<crate::Error>,
    {
        let field = sdf::FieldKey::Custom.as_str();
        match kind {
            sdf::SpecType::Attribute => stage.attribute("/Prim.x")?.metadata(field),
            _ => stage.relationship("/Prim.x")?.metadata(field),
        }
    }

    const TRUE: Option<vt::Value> = Some(vt::Value::Bool(true));
    const FALSE: Option<vt::Value> = Some(vt::Value::Bool(false));

    /// `is_custom` and the field read are `true` where any spec states
    /// `true` (spec 12.2.4, C++ `UsdProperty::IsCustom`). The `custom`
    /// metadata, and the flattened spec with it, are the weakest spec's,
    /// `false` where it stores none (C++ `_GetPropCustomImpl` over
    /// `SdfLayer::HasField`).
    #[test]
    fn custom_weakest_spec() -> Result<()> {
        let field = sdf::FieldKey::Custom;
        // Each case: the specs' opinions, strongest first, then `is_custom`,
        // the field read, the metadata and the flattened spec.
        let cases = [
            (vec![TRUE, FALSE], (true, Some(true), Some(false), false)),
            (vec![TRUE, None], (true, Some(true), Some(false), false)),
            (vec![FALSE, TRUE], (true, Some(true), Some(true), true)),
            (vec![None, TRUE], (true, Some(true), Some(true), true)),
            (vec![None], (false, None, Some(false), false)),
        ];
        for (opinions, expected) in cases {
            for kind in [sdf::SpecType::Attribute, sdf::SpecType::Relationship] {
                let stage = property_stage(kind, field, &opinions, None);
                let is_custom = match kind {
                    sdf::SpecType::Attribute => stage.attribute("/Prim.x")?.is_custom()?,
                    _ => stage.relationship("/Prim.x")?.is_custom()?,
                };
                let reads = (
                    is_custom,
                    stage.field::<bool>("/Prim.x", field)?,
                    custom_metadata::<bool>(&stage, kind)?,
                    flattened_custom(&stage)?,
                );
                assert_eq!(reads, expected, "{kind:?} {opinions:?}");
            }
        }
        Ok(())
    }

    /// A block the weakest spec stores is the `custom` metadata as stored,
    /// and no value to a typed read; flattening refuses it, which leaves the
    /// flattened spec not custom. A value of another type casts as C++
    /// `SetInfo` casts it.
    #[test]
    fn custom_weakest_cast() -> Result<()> {
        let field = sdf::FieldKey::Custom;
        for kind in [sdf::SpecType::Attribute, sdf::SpecType::Relationship] {
            let stage = property_stage(kind, field, &[TRUE, BLOCK], None);
            assert_eq!(stage.field::<bool>("/Prim.x", field)?, Some(true));
            assert_eq!(custom_metadata::<vt::Value>(&stage, kind)?, BLOCK);
            assert_eq!(custom_metadata::<bool>(&stage, kind)?, None);
            assert!(!flattened_custom(&stage)?);

            let stage = property_stage(kind, field, &[FALSE, Some(vt::Value::Int(2))], None);
            assert!(flattened_custom(&stage)?);
        }
        Ok(())
    }

    /// A read fails only where the spec that answers it fails to decode: the
    /// specs past it are never read.
    #[test]
    fn unread_spec_failure() -> Result<()> {
        let field = sdf::FieldKey::Variability.as_str();
        let stage = property_stage(
            sdf::SpecType::Relationship,
            sdf::FieldKey::Variability,
            &[UNIFORM, None],
            Some(1),
        );
        let relationship = stage.relationship("/Prim.x")?;
        assert_eq!(
            relationship.metadata::<sdf::Variability>(field)?,
            Some(sdf::Variability::Uniform)
        );
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Uniform);
        let stage = property_stage(
            sdf::SpecType::Relationship,
            sdf::FieldKey::Variability,
            &[UNIFORM, None],
            Some(0),
        );
        assert!(
            stage
                .relationship("/Prim.x")?
                .metadata::<sdf::Variability>(field)
                .is_err()
        );
        assert!(stage.flatten().is_err());

        let stage = property_stage(
            sdf::SpecType::Attribute,
            sdf::FieldKey::Variability,
            &[UNIFORM, None],
            Some(0),
        );
        assert_eq!(
            stage.attribute("/Prim.x")?.variability()?,
            Some(sdf::Variability::Varying)
        );
        assert_eq!(flattened_variability(&stage)?, sdf::Variability::Varying);
        let stage = property_stage(
            sdf::SpecType::Attribute,
            sdf::FieldKey::Variability,
            &[UNIFORM, None],
            Some(1),
        );
        assert!(stage.attribute("/Prim.x")?.variability().is_err());
        assert!(stage.flatten().is_err());
        Ok(())
    }

    /// A class prim is abstract, and a schema library is nothing else. The
    /// default traversal predicate skips every one of them.
    #[test]
    fn class_prims_survive() {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Schema", sdf::Specifier::Class, "").expect("class");
            sdf::AttributeSpec::new(
                data,
                "/Schema.size",
                sdf::ValueTypeName::DOUBLE,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &sdf::Path::new("/Schema.size").expect("path"),
                "default",
                vt::Value::Double(3.0),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let prim = flattened.prim("/Schema").expect("a path").expect("the class prim");
        assert_eq!(prim.specifier(), Some(sdf::Specifier::Class));
        assert_eq!(
            flattened
                .attribute("/Schema.size")
                .expect("a path")
                .expect("its attribute")
                .get::<vt::Value>("default"),
            Some(vt::Value::Double(3.0))
        );
    }

    /// A connected attribute stays connected: nothing else writes the composed
    /// connections back.
    #[test]
    fn connections_survive() {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            for name in ["/Prim.source", "/Prim.sink"] {
                sdf::AttributeSpec::new(data, name, sdf::ValueTypeName::DOUBLE, sdf::Variability::Varying, false)
                    .expect("attribute");
            }
            let connections = sdf::PathListOp::explicit([sdf::Path::new("/Prim.source").expect("path")]);
            data.set_field(
                &sdf::Path::new("/Prim.sink").expect("path"),
                sdf::FieldKey::ConnectionPaths.as_str(),
                vt::Value::PathListOp(connections),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let connections = flattened
            .attribute("/Prim.sink")
            .expect("a path")
            .expect("the attribute")
            .get::<sdf::PathListOp>(sdf::FieldKey::ConnectionPaths.as_str())
            .expect("connections");
        assert_eq!(
            connections.explicit_items(),
            vec![sdf::Path::new("/Prim.source").expect("path")]
        );
    }

    /// A relative asset path is anchored beside the layer that authored it
    /// whether or not the file exists, and one nested in a dictionary is
    /// reached, the root layer's own metadata included. Flattened as
    /// authored, a path keeps its spelling.
    #[test]
    fn unresolved_nested_anchored() {
        let directory = tempfile::tempdir().expect("tempdir");
        let root_path = directory.path().join("root.usda");
        let nested = |name: &str| {
            vt::Value::Dictionary(vt::Dictionary::from([(
                "tex".to_string(),
                vt::Value::AssetPath(sdf::AssetPath::new(name)),
            )]))
        };
        let path = |text: &str| sdf::Path::new(text).expect("path");
        let root = layer(&root_path.to_string_lossy(), |data| {
            data.set_field(&sdf::Path::abs_root(), "customLayerData", nested("./layer.png"));
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            data.set_field(&path("/Prim"), "customData", nested("./custom.png"));
            sdf::AttributeSpec::new(
                data,
                "/Prim.file",
                sdf::ValueTypeName::ASSET,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &path("/Prim.file"),
                "default",
                vt::Value::AssetPath(sdf::AssetPath::new("./missing.png")),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let field = |at: &str, key: &str| {
            flattened
                .data()
                .try_field(&path(at), key)
                .expect("a read")
                .expect("the field")
                .into_owned()
        };
        let in_dictionary = |value: vt::Value| {
            let entry = value.try_as_dictionary_ref().expect("a dictionary").get("tex").cloned();
            entry.expect("the entry")
        };
        let anchored = |value: vt::Value, name: &str| {
            let asset = value.try_as_asset_path().expect("an asset value");
            assert!(
                FsPath::new(asset.as_str()).is_absolute() && asset.as_str().ends_with(name),
                "{name} is anchored beside the layer: {}",
                asset.as_str()
            );
        };
        anchored(field("/Prim.file", "default"), "missing.png");
        anchored(in_dictionary(field("/Prim", "customData")), "custom.png");
        anchored(in_dictionary(field("/", "customLayerData")), "layer.png");

        // Flattened as authored, a path keeps its spelling.
        let authored = stage.flatten_with(usd::FlattenAssets::Authored).expect("flattens");
        let default = authored
            .data()
            .try_field(&path("/Prim.file"), "default")
            .expect("a read")
            .expect("the default")
            .into_owned();
        assert_eq!(default.try_as_asset_path().expect("an asset").as_str(), "./missing.png");
    }

    /// Stage metadata is the session layer's over the root layer's, their
    /// dictionaries merged, `defaultPrim` included.
    #[test]
    fn session_metadata_composed() {
        let custom =
            |key: &str| vt::Value::Dictionary(vt::Dictionary::from([(key.to_string(), vt::Value::from("set"))]));
        let session = layer("session.usda", |data| {
            data.set_field(&sdf::Path::abs_root(), "customLayerData", custom("session"));
            data.set_field(&sdf::Path::abs_root(), "comment", vt::Value::from("from the session"));
            data.set_field(
                &sdf::Path::abs_root(),
                "defaultPrim",
                vt::Value::Token("Session".into()),
            );
        });
        let root = layer("root.usda", |data| {
            data.set_field(&sdf::Path::abs_root(), "customLayerData", custom("root"));
            data.set_field(&sdf::Path::abs_root(), "comment", vt::Value::from("from the root"));
            data.set_field(&sdf::Path::abs_root(), "defaultPrim", vt::Value::Token("Root".into()));
        });
        let session_sub = layer("session_sub.usda", |data| {
            data.set_field(
                &sdf::Path::abs_root(),
                "documentation",
                vt::Value::from("from a session sublayer"),
            );
        });
        let stage = Stage::builder().make_stage(vec![session, session_sub, root], 2, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        // A session sublayer holds no stage metadata.
        assert!(
            flattened
                .data()
                .try_field(&sdf::Path::abs_root(), "documentation")
                .expect("a read")
                .is_none()
        );
        let field = |key: &str| {
            let value = flattened.data().try_field(&sdf::Path::abs_root(), key).expect("a read");
            value.expect("the field").into_owned()
        };
        assert_eq!(field("comment"), vt::Value::from("from the session"));
        // C++ writes the composed `defaultPrim`, though the stage's own
        // `default_prim` reads the root layer's.
        assert_eq!(stage.default_prim(), Some("Root".into()));
        assert_eq!(field("defaultPrim"), vt::Value::Token("Session".into()));
        let data = field("customLayerData");
        let mut keys: Vec<_> = data
            .try_as_dictionary_ref()
            .expect("a dictionary")
            .keys()
            .cloned()
            .collect();
        keys.sort();
        assert_eq!(keys, ["root", "session"]);
    }

    /// An asset path in the session layer's stage metadata is resolved, and
    /// flattened, beside the session layer.
    #[test]
    fn session_metadata_asset() {
        let directory = tempfile::tempdir().expect("tempdir");
        fs::create_dir(directory.path().join("session")).expect("mkdir");
        fs::write(directory.path().join("session").join("tex.png"), "").expect("write");
        let session = layer(
            &directory.path().join("session").join("s.usda").to_string_lossy(),
            |data| {
                data.set_field(
                    &sdf::Path::abs_root(),
                    "texture",
                    vt::Value::AssetPath(sdf::AssetPath::new("./tex.png")),
                );
            },
        );
        let root = layer(&directory.path().join("root.usda").to_string_lossy(), |_| {});
        let stage = Stage::builder().make_stage(vec![session, root], 1, pcp::Diagnostics::default());
        let beside_session = |path: &str| {
            assert!(
                FsPath::new(path).ends_with(FsPath::new("session").join("tex.png")),
                "beside the session layer: {path}"
            );
        };

        let read = stage.stage_metadata("texture").expect("reads").expect("a value");
        beside_session(
            read.try_as_asset_path_ref()
                .and_then(sdf::AssetPath::resolved_path)
                .expect("resolved"),
        );

        let flattened = stage.flatten().expect("flattens");
        let written = flattened
            .data()
            .try_field(&sdf::Path::abs_root(), "texture")
            .expect("a read")
            .expect("the field")
            .into_owned();
        beside_session(written.try_as_asset_path_ref().expect("an asset").as_str());
    }

    /// Each entry of a dictionary composed across layers is anchored beside
    /// the layer that authored it.
    #[test]
    fn merged_dictionary_anchored() {
        let directory = tempfile::tempdir().expect("tempdir");
        fs::create_dir(directory.path().join("weak")).expect("mkdir");
        fs::write(
            directory.path().join("weak").join("weak.usda"),
            "#usda 1.0\n\ndef \"Prim\" (\n    customData = { asset weak = @./weak.png@ }\n)\n{\n}\n",
        )
        .expect("write");
        let root_path = directory.path().join("root.usda");
        fs::write(
            &root_path,
            "#usda 1.0\n(\n    subLayers = [@./weak/weak.usda@]\n)\n\n\
             over \"Prim\" (\n    customData = { asset strong = @./strong.png@ }\n)\n{\n}\n",
        )
        .expect("write");
        let stage = Stage::open(root_path.to_string_lossy()).expect("opens");

        let flattened = stage.flatten().expect("flattens");
        let custom = flattened
            .data()
            .try_field(&sdf::Path::new("/Prim").expect("path"), "customData")
            .expect("a read")
            .expect("the field")
            .into_owned();
        let custom = custom.try_as_dictionary().expect("a dictionary");
        let entry = |key: &str| {
            let value = custom.get(key).cloned().expect("the entry");
            FsPath::new(value.try_as_asset_path().expect("an asset").as_str()).to_path_buf()
        };
        let root_name = directory.path().file_name().expect("a name");
        assert!(entry("strong").ends_with(FsPath::new(root_name).join("strong.png")));
        assert!(entry("weak").ends_with(FsPath::new(root_name).join("weak").join("weak.png")));
    }

    /// Flattened as authored, an expression in the root layer's metadata is
    /// evaluated, since the flattened layer keeps none of the variables it
    /// names.
    #[test]
    fn authored_root_expression_evaluated() {
        let directory = tempfile::tempdir().expect("tempdir");
        let root_path = directory.path().join("root.usda");
        fs::write(
            &root_path,
            "#usda 1.0\n(\n    expressionVariables = { string NAME = \"tex\" }\n\
             customLayerData = { asset file = @`\"./${NAME}.png\"`@ }\n)\n",
        )
        .expect("write");
        let stage = Stage::open(root_path.to_string_lossy()).expect("opens");

        let flattened = stage.flatten_with(usd::FlattenAssets::Authored).expect("flattens");
        let data = flattened
            .data()
            .try_field(&sdf::Path::abs_root(), "customLayerData")
            .expect("a read")
            .expect("the field")
            .into_owned();
        let file = data.try_as_dictionary().expect("a dictionary").get("file").cloned();
        let file = file.expect("the entry");
        assert_eq!(file.try_as_asset_path().expect("an asset").as_str(), "./tex.png");
    }

    /// An asset path to a file that exists is anchored beside the layer that
    /// authored it, since the flattened layer anchors nothing and a relative
    /// path in it would mean something else wherever it was read.
    #[test]
    fn asset_paths_anchored() {
        let directory = tempfile::tempdir().expect("tempdir");
        let target = directory.path().join("texture.png");
        fs::write(&target, "").expect("write");
        let root_path = directory.path().join("root.usda");

        let root = layer(&root_path.to_string_lossy(), |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.file",
                sdf::ValueTypeName::ASSET,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &sdf::Path::new("/Prim.file").expect("path"),
                "default",
                vt::Value::AssetPath(sdf::AssetPath::new("./texture.png")),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let value = flattened
            .attribute("/Prim.file")
            .expect("a path")
            .expect("the attribute")
            .get::<vt::Value>("default")
            .expect("a default");
        let vt::Value::AssetPath(asset) = value else {
            panic!("an asset value");
        };
        assert!(
            !asset.asset_path().starts_with("./"),
            "a relative path resolves against whatever opens the layer: {}",
            asset.asset_path()
        );
    }

    /// An asset expression that evaluates to the empty path is written as the
    /// empty path.
    #[test]
    fn empty_expression_asset() {
        let root = layer("root.usda", |data| {
            data.set_field(
                &sdf::Path::abs_root(),
                sdf::FieldKey::ExpressionVariables.as_str(),
                vt::Value::Dictionary(vt::Dictionary::from([("A".to_string(), vt::Value::from(""))])),
            );
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.file",
                sdf::ValueTypeName::ASSET,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &sdf::Path::new("/Prim.file").expect("path"),
                "default",
                vt::Value::AssetPath(sdf::AssetPath::new("`${A}`")),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let value = flattened
            .attribute("/Prim.file")
            .expect("a path")
            .expect("the attribute")
            .get::<vt::Value>("default")
            .expect("a default");
        let asset = value.try_as_asset_path().expect("an asset value");
        assert_eq!(asset.as_str(), "");
    }

    /// A sample map of nothing but blocks is kept.
    ///
    /// Blocks supply no value, so a read reports no samples at all; taking that
    /// as "none authored" would write the default and let it answer at times
    /// the blocks were hiding it from.
    #[test]
    fn blocked_samples_survive() {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.size",
                sdf::ValueTypeName::DOUBLE,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            let path = sdf::Path::new("/Prim.size").expect("path");
            data.set_field(&path, "default", vt::Value::Double(1.0));
            let samples: sdf::TimeSampleMap = vec![(0.0, vt::Value::ValueBlock)];
            data.set_field(&path, "timeSamples", vt::Value::TimeSamples(samples));
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let reopened = Stage::builder().make_stage(vec![flattened], 0, pcp::Diagnostics::default());
        let value = reopened
            .prim("/Prim")
            .expect("the prim")
            .attribute("size")
            .get_at::<f64>(usd::TimeCode::from(0.0))
            .expect("a read");
        assert_eq!(value, None, "the block still hides the default at that time");
    }

    /// An asset path inside a sample is anchored beside the layer that
    /// authored it, like any other.
    #[test]
    fn sampled_asset_paths_anchored() {
        let directory = tempfile::tempdir().expect("tempdir");
        fs::write(directory.path().join("texture.png"), "").expect("write");
        let root_path = directory.path().join("root.usda");

        let root = layer(&root_path.to_string_lossy(), |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.file",
                sdf::ValueTypeName::ASSET,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            let samples: sdf::TimeSampleMap = vec![(0.0, vt::Value::AssetPath(sdf::AssetPath::new("./texture.png")))];
            data.set_field(
                &sdf::Path::new("/Prim.file").expect("path"),
                "timeSamples",
                vt::Value::TimeSamples(samples),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let flattened = stage.flatten().expect("flattens");
        let samples = flattened
            .attribute("/Prim.file")
            .expect("a path")
            .expect("the attribute")
            .get::<sdf::TimeSampleMap>("timeSamples")
            .expect("samples");
        let vt::Value::AssetPath(asset) = &samples[0].1 else {
            panic!("an asset sample");
        };
        assert!(
            !asset.asset_path().starts_with("./"),
            "a relative path resolves against whatever opens the layer: {}",
            asset.asset_path()
        );
    }

    /// Authors a two-layer stack: `root.usda` sublayering `sub.usda`.
    fn stack(root: impl FnOnce(&mut dyn sdf::AbstractData), sub: impl FnOnce(&mut dyn sdf::AbstractData)) -> Stage {
        let sublayer = layer("sub.usda", sub);
        let root = layer("root.usda", |data| {
            data.set_field(
                &sdf::Path::abs_root(),
                sdf::FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".to_owned()].into()),
            );
            root(data);
        });
        Stage::builder().make_stage(vec![root, sublayer], 0, pcp::Diagnostics::default())
    }

    /// Declares `/Prim.size` and authors `field` on it.
    fn size_opinion(field: &'static str, value: vt::Value) -> impl FnOnce(&mut dyn sdf::AbstractData) {
        move |data: &mut dyn sdf::AbstractData| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.size",
                sdf::ValueTypeName::DOUBLE,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(&sdf::Path::new("/Prim.size").expect("path"), field, value);
        }
    }

    /// The two value opinions resolve by different walks, and a flattened
    /// layer has to answer both the way the stage did.
    ///
    /// A numeric time takes the strongest site holding either opinion, so a
    /// stronger `default` hides weaker samples. The default time skips samples
    /// altogether, so a weaker `default` still answers under stronger samples.
    #[test]
    fn both_value_opinions_answer() {
        let hidden = stack(
            size_opinion("default", vt::Value::Double(1.0)),
            size_opinion(
                "timeSamples",
                vt::Value::TimeSamples(vec![(0.0, vt::Value::Double(9.0))]),
            ),
        );
        let flattened = hidden.flatten().expect("flattens");
        let reopened = Stage::builder().make_stage(vec![flattened], 0, pcp::Diagnostics::default());
        assert_eq!(
            reopened
                .prim("/Prim")
                .expect("the prim")
                .attribute("size")
                .get_at::<f64>(usd::TimeCode::from(0.0))
                .expect("a read"),
            Some(1.0),
            "the stronger default hides the weaker samples at every time"
        );

        let both = stack(
            size_opinion(
                "timeSamples",
                vt::Value::TimeSamples(vec![(0.0, vt::Value::Double(9.0))]),
            ),
            size_opinion("default", vt::Value::Double(1.0)),
        );
        let flattened = both.flatten().expect("flattens");
        let reopened = Stage::builder().make_stage(vec![flattened], 0, pcp::Diagnostics::default());
        let attribute = reopened.prim("/Prim").expect("the prim").attribute("size");
        assert_eq!(
            attribute.get_at::<f64>(usd::TimeCode::from(0.0)).expect("a read"),
            Some(9.0),
            "the stronger samples answer a numeric time"
        );
        assert_eq!(
            attribute.get::<f64>().expect("a read"),
            Some(1.0),
            "and the weaker default still answers the default time"
        );
    }

    /// A value is written as composition resolved it, not as its layer wrote
    /// it: an offset retimes a time code on the way through.
    #[test]
    fn defaults_are_composed() {
        let sublayer = layer("sub.usda", |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::AttributeSpec::new(
                data,
                "/Prim.frame",
                sdf::ValueTypeName::TIME_CODE,
                sdf::Variability::Varying,
                false,
            )
            .expect("attribute");
            data.set_field(
                &sdf::Path::new("/Prim.frame").expect("path"),
                "default",
                vt::Value::TimeCode(sdf::TimeCode::from(1.0)),
            );
        });
        let root = layer("root.usda", |data| {
            data.set_field(
                &sdf::Path::abs_root(),
                sdf::FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".to_owned()].into()),
            );
            data.set_field(
                &sdf::Path::abs_root(),
                sdf::FieldKey::SubLayerOffsets.as_str(),
                vt::Value::LayerOffsetVec(vec![sdf::LayerOffset::new(10.0, 1.0)]),
            );
        });
        let stage = Stage::builder().make_stage(vec![root, sublayer], 0, pcp::Diagnostics::default());

        let composed = stage
            .prim("/Prim")
            .expect("the prim")
            .attribute("frame")
            .get::<sdf::TimeCode>()
            .expect("a read")
            .expect("a value");

        let flattened = stage.flatten().expect("flattens");
        let written = flattened
            .attribute("/Prim.frame")
            .expect("a path")
            .expect("the attribute")
            .get::<sdf::TimeCode>("default")
            .expect("a default");
        assert_eq!(written, composed, "the offset is applied once, by composition");
    }

    /// The flattened layer stands alone: opened by itself it answers what the
    /// stage it came from answered.
    #[test]
    fn stands_alone() {
        let stage = Stage::builder().make_stage(
            vec![size_layer("strong.usda", 2.0), size_layer("weak.usda", 1.0)],
            0,
            pcp::Diagnostics::default(),
        );
        let flattened = stage.flatten().expect("flattens");

        let reopened = Stage::builder().make_stage(vec![flattened], 0, pcp::Diagnostics::default());
        let value = reopened
            .prim("/Prim")
            .expect("the prim")
            .attribute("size")
            .get::<f64>()
            .expect("a read");
        assert_eq!(value, Some(2.0));
    }

    /// A target naming a prototype's namespace, where the flattened layer
    /// holds no prim, is dropped, and a list it leaves empty is not written.
    #[test]
    fn prototype_targets_dropped() -> Result<()> {
        let root = layer("root.usda", |data| {
            sdf::PrimSpec::new(data, "/Prim", sdf::Specifier::Def, "").expect("prim");
            sdf::RelationshipSpec::new(data, "/Prim.rel", sdf::Variability::Uniform, false).expect("rel");
            let targets = sdf::PathListOp::explicit([sdf::path("/__Prototype_9/X").expect("path")]);
            data.set_field(
                &sdf::path("/Prim.rel").expect("path"),
                sdf::FieldKey::TargetPaths.as_str(),
                targets.into(),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        let targets = stage
            .flatten()?
            .relationship("/Prim.rel")?
            .expect("the relationship")
            .get::<sdf::PathListOp>(sdf::FieldKey::TargetPaths.as_str());
        assert!(targets.is_none(), "{targets:?}");
        Ok(())
    }

    /// Instances stay instances of one prototype, whose root takes the next
    /// free name where a prim of the stage holds the first.
    #[test]
    fn instances_share_prototype() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("asset.usda"),
            "#usda 1.0\ndef \"Asset\" {\n    def \"Geom\" {}\n}\n",
        )?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            concat!(
                "#usda 1.0\n",
                "def \"Flattened_Prototype_1\" {}\n",
                "def \"A\" (instanceable = true\n    references = @./asset.usda@</Asset>) {}\n",
                "def \"B\" (instanceable = true\n    references = @./asset.usda@</Asset>) {}\n",
            ),
        )?;
        let stage = Stage::open(root.to_str().expect("utf-8 path"))?;

        let flattened = stage.flatten()?;
        assert!(
            flattened.prim("/Flattened_Prototype_2/Geom")?.is_some(),
            "the prototype's contents"
        );
        assert!(flattened.prim("/A/Geom")?.is_none(), "an instance holds none of them");
        let held = flattened.prim("/Flattened_Prototype_1")?.expect("the stage's own prim");
        assert_eq!(held.specifier(), Some(sdf::Specifier::Def));

        let reopened = Stage::builder().open_layer(flattened)?;
        let (a, b) = (reopened.prim("/A")?, reopened.prim("/B")?);
        assert!(a.is_instance()? && b.is_instance()?);
        assert_eq!(a.prototype()?, b.prototype()?, "one prototype");
        assert!(reopened.prim("/A/Geom")?.is_valid()?);
        Ok(())
    }

    /// A deactivated prim takes its subtree with it, wherever the opinion that
    /// deactivates it sits: in a weaker sublayer, or inside the prototype an
    /// instance's contents come from, where an override authored on the
    /// instance is ignored. A target naming a pruned prim is kept.
    #[test]
    fn inactive_subtrees_pruned() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("sub.usda"),
            "#usda 1.0\nover \"Weak\" (active = false) {}\nover \"Strong\" (active = false) {}\n",
        )?;
        fs::write(
            dir.path().join("asset.usda"),
            "#usda 1.0\ndef \"Asset\" {\n    def \"On\" {}\n    def \"Off\" (active = false) {\n        def \"Deep\" {}\n    }\n}\n",
        )?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            concat!(
                "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\n",
                "def \"Kept\" {\n    rel off = </Off>\n}\n",
                "def \"Off\" (active = false) {\n    def \"Child\" {}\n}\n",
                "def \"Weak\" {}\n",
                "def \"Strong\" (active = true) {}\n",
                "def \"Inst\" (instanceable = true\n    references = @./asset.usda@</Asset>) {\n    over \"Off\" (active = true) {}\n}\n",
            ),
        )?;
        let stage = Stage::open(root.to_str().expect("utf-8 path"))?;

        let flattened = stage.flatten()?;
        let targets = flattened
            .relationship("/Kept.off")?
            .expect("the relationship")
            .get::<sdf::PathListOp>(sdf::FieldKey::TargetPaths.as_str())
            .expect("targets");
        assert_eq!(
            targets.explicit_items(),
            vec![sdf::path("/Off")?],
            "a target to a pruned prim stays"
        );

        // The instance's contents compose from the prototype it refers to.
        let reopened = Stage::builder().open_layer(flattened)?;
        let present = |path: &str| -> Result<bool> { reopened.prim(path)?.is_valid() };
        for kept in ["/Kept", "/Strong", "/Inst", "/Inst/On"] {
            assert!(present(kept)?, "{kept} is active");
        }
        for pruned in ["/Off", "/Off/Child", "/Weak", "/Inst/Off", "/Inst/Off/Deep"] {
            assert!(!present(pruned)?, "{pruned} is pruned");
        }
        Ok(())
    }

    /// A stage over a `Widget` prim `/W` of `family`, which one value clip
    /// reaches. `clip` is the body of the clip's `/W`, and `manifest` the body
    /// of an explicit manifest's, where the set authors one. The returned
    /// directory holds the layers, and has to outlive the stage's reads.
    fn clipped_widget(
        family: &'static usd::SchemaFamily<'static>,
        clip: &str,
        manifest: Option<&str>,
    ) -> Result<(tempfile::TempDir, Stage)> {
        let directory = tempfile::tempdir().expect("tempdir");
        let write = |name: &str, text: String| fs::write(directory.path().join(name), text).expect("write");
        write(
            "clip.usda",
            format!(
                "#usda 1.0
def \"W\"
{{
{clip}}}
"
            ),
        );
        let manifest_path = match manifest {
            Some(body) => {
                write(
                    "manifest.usda",
                    format!(
                        "#usda 1.0
over \"W\"
{{
{body}}}
"
                    ),
                );
                "            asset manifestAssetPath = @./manifest.usda@
"
            }
            None => "",
        };
        write(
            "root.usda",
            format!(
                r#"#usda 1.0
def Widget "W" (
    clips = {{
        dictionary default = {{
            double2[] active = [(0, 0)]
            asset[] assetPaths = [@./clip.usda@]
{manifest_path}            string primPath = "/W"
        }}
    }}
)
{{
}}
"#
            ),
        );
        let root = directory.path().join("root.usda");
        let stage = Stage::builder()
            .schema_registry(usd::SchemaRegistry::builder().register(family).build()?)
            .open(root.to_string_lossy())?;
        Ok((directory, stage))
    }

    /// The `timeSamples` a flattened layer writes for `/W.size`.
    fn flat_size_samples(flattened: &sdf::Layer) -> Result<sdf::TimeSampleMap> {
        let attribute = flattened.attribute("/W.size")?.expect("the clip's attribute");
        Ok(attribute
            .get::<vt::Value>(sdf::FieldKey::TimeSamples.as_str())
            .and_then(vt::Value::try_as_time_samples)
            .expect("the clip's samples"))
    }

    /// A property a schema declares, which only a value clip gives a value,
    /// is written with the samples the clip supplies (C++ `_CopyPrim` copies
    /// a property with an authored value as well as an authored one).
    #[test]
    fn clip_only_property() -> Result<()> {
        static SITE: &usd::SchemaFamily<'_> = &usd::SchemaFamily::new(
            "site",
            &[usd::SchemaDecl::new("Widget", usd::SchemaKind::ConcreteTyped)
                .bases(&["Typed"])
                .properties(&[usd::PropertyDecl::attribute("size", "double")])],
        );
        let (_directory, stage) = clipped_widget(
            SITE,
            "    double size.timeSamples = {
        1: 10,
        2: 20,
    }
",
            None,
        )?;

        let expected: sdf::TimeSampleMap = vec![
            (0.0, vt::Value::Double(10.0)),
            (1.0, vt::Value::Double(10.0)),
            (2.0, vt::Value::Double(20.0)),
        ];
        assert_eq!(flat_size_samples(&stage.flatten()?)?, expected);
        Ok(())
    }

    /// A property a schema declares, which a clip set owns and supplies no
    /// value for, is written with the set's blocks, so its fallback stays
    /// hidden in the flattened layer (C++ `GetResolveInfo` names the clip set
    /// as the source, and `MakeTimeSampleMapForFlatten` writes a block where
    /// the set supplies nothing).
    #[test]
    fn clip_blocked_property() -> Result<()> {
        static SITE: &usd::SchemaFamily<'_> = &usd::SchemaFamily::new(
            "site",
            &[usd::SchemaDecl::new("Widget", usd::SchemaKind::ConcreteTyped)
                .bases(&["Typed"])
                .properties(&[usd::PropertyDecl::attribute("size", "double")
                    .fields(&[usd::Field::new("default", || 4.0_f64.into())])])],
        );
        let (_directory, stage) = clipped_widget(
            SITE,
            "    double other.timeSamples = {
        1: 10,
    }
",
            Some(
                "    double size
",
            ),
        )?;
        // The set's block hides the fallback at a numeric time, as it does in
        // C++, and the flattened layer has to keep it hidden.
        let size = stage.attribute("/W.size")?;
        assert_eq!(size.get_at::<f64>(usd::TimeCode::new(1.0))?, None);
        assert_eq!(size.get::<f64>()?, Some(4.0));
        // A numeric read withholds the fallback, and so does resolve info at
        // a time; the default-time read still has it.
        assert_eq!(
            size.resolve_info_at(usd::TimeCode::new(1.0))?.source(),
            usd::ResolveInfoSource::None
        );
        assert!(size.has_value()?);

        let flattened = stage.flatten()?;
        let expected: sdf::TimeSampleMap = vec![(0.0, vt::Value::ValueBlock)];
        assert_eq!(flat_size_samples(&flattened)?, expected);
        let attribute = flattened.attribute("/W.size")?.expect("the clip's attribute");
        assert!(attribute.get::<vt::Value>(sdf::FieldKey::Default.as_str()).is_none());
        Ok(())
    }
}
