//! The translation of a document's `<look>`s, as C++ `UsdMtlxRead` makes it
//! after its `ReadMaterials`: the variants the looks select on the
//! materials, the `<collection>`s they assign materials to, and a prim for
//! each look, which `/ModelRoot` references as a variant of its
//! `LookVariant` set.
//!
//! C++ reads these back through the stage it authors on: the materials an
//! inherited look already holds, and the property order it composes. The
//! translation keeps them for each look it reads, as a [`Composed`].

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ptr;

use openusd::sdf;

use super::{Context, ROOT, input_name, make_name, split};
use crate::document::{Collection, Document, Look, MaterialAssign, ReadError, Variant, VariantSet, qualified};

/// The prim the looks are variants of (C++ `UsdMtlxRead`'s default
/// `externalPath`).
const MODEL_ROOT: &str = "/ModelRoot";

/// The variant set of [`MODEL_ROOT`] that selects a look.
const LOOK_VARIANT: &str = "LookVariant";

/// What a look's prim composes once the look is read, which a look
/// inheriting it reads back.
struct Composed {
    /// The names of the prims under its `Materials`, its own and inherited.
    materials: HashSet<String>,
    /// The `propertyOrder` it composes: its own bindings followed by the
    /// order it inherits.
    order: Vec<String>,
}

/// The collections of the layer: where they go, and the one each material
/// assign binds its material to.
struct Collections<'d> {
    path: sdf::Path,
    /// `<collection>` name → its `CollectionAPI` instance name.
    named: HashMap<&'d str, String>,
    /// The `geom` of a material assign, its paths sorted and joined → the
    /// instance name of the collection made for it.
    geoms: HashMap<String, String>,
    /// The number the next collection made for a `geom` tries first.
    next_geom: u32,
    /// `(look, material assign)` → the instance name of the collection the
    /// assign binds to, `None` for one that binds to the look's prim.
    assigned: HashMap<(&'d str, &'d str), Option<String>>,
}

impl<'d> Context<'d> {
    /// The looks of the document, with what they need: the material
    /// variants and the collections. A document with no look translates
    /// none of its `<variantset>`s or `<collection>`s, as in C++, and
    /// reports them.
    ///
    /// A look that inherits from another is read after it. As in C++, a look
    /// read already is skipped only where its prim holds a reference: where
    /// it inherits, or the document has a `<collection>`. Any other look is
    /// read again for each look inheriting it, and the second read adds a
    /// prim for each material assign under a new name and binds that one.
    pub(super) fn looks(&mut self) -> Result<(), ReadError> {
        let doc = self.doc;
        if doc.looks.is_empty() {
            let unread = [
                ("variantset", doc.variant_sets.is_empty()),
                ("collection", doc.collections.is_empty()),
            ];
            for (tag, none) in unread {
                if !none {
                    self.warn(format!(
                        "<{tag}> elements are not translated in a document with no <look>"
                    ));
                }
            }
            return Ok(());
        }
        let root = sdf::Path::new(ROOT)?;
        let collections = self.collections(root.append_child("Collections")?)?;
        self.material_variants();
        let looks = root.append_child("Looks")?;
        let model = sdf::Path::new(MODEL_ROOT)?;
        self.prim(&model, "")
            .variant_sets
            .append_to(sdf::ListOpType::Prepended, LOOK_VARIANT.to_owned());
        let mut read: HashMap<sdf::Path, Composed> = HashMap::new();
        for derived in &doc.looks {
            for look in inheritance(&doc.looks, derived)? {
                let path = looks.append_child(make_name(&look.name))?;
                if !self.claim(&path, &look.name) {
                    continue;
                }
                let referencing = look.inherit.is_some() || bound(doc);
                if referencing && read.contains_key(&path) {
                    continue;
                }
                let done = self.look(look, &path, &looks, &collections, &read)?;
                read.insert(path.clone(), done);
                let variant = model.append_variant_selection(LOOK_VARIANT, make_name(&look.name))?;
                self.prim(&variant, "").reference(path);
            }
        }
        Ok(())
    }

    /// The collections of the document and those its material assigns name
    /// by `geom`, all on the prim at `path` (C++ `ReadCollections`).
    fn collections(&mut self, path: sdf::Path) -> Result<Collections<'d>, ReadError> {
        let doc = self.doc;
        let mut collections = Collections {
            path,
            named: HashMap::new(),
            geoms: HashMap::new(),
            next_geom: 1,
            assigned: HashMap::new(),
        };
        for collection in &doc.collections {
            self.collection(collection, &mut collections, &mut HashSet::new())?;
        }
        for look in &doc.looks {
            for assign in &look.assigns {
                let instance = match (&assign.collection, &assign.geom) {
                    (Some(name), _) => {
                        let instance = collections.named.get(name.as_str()).cloned();
                        if instance.is_none() {
                            self.warn(format!("{}/{}: no collection {name}", look.name, assign.name));
                        }
                        instance
                    }
                    (None, Some(geom)) => Some(self.geom(look, assign, geom, &mut collections)?),
                    (None, None) => None,
                };
                collections.assigned.insert((&look.name, &assign.name), instance);
            }
        }
        Ok(collections)
    }

    /// `collection` as a `CollectionAPI` instance, with the collections it
    /// includes (C++ `_Context::_AddCollection`). A collection `visited`
    /// holds already closes a cycle: it is reported and gives no instance.
    fn collection(
        &mut self,
        collection: &'d Collection,
        collections: &mut Collections<'d>,
        visited: &mut HashSet<&'d str>,
    ) -> Result<Option<String>, ReadError> {
        let doc = self.doc;
        if !visited.insert(&collection.name) {
            self.warn(format!("{}: the collection includes itself", collection.name));
            return Ok(None);
        }
        let instance = make_name(&collection.name);
        let owner = collections
            .named
            .iter()
            .find(|(name, taken)| **taken == instance && **name != collection.name);
        if let Some((owner, _)) = owner {
            self.collides(&collection.name, owner);
            return Ok(None);
        }
        self.apply_collection(&collections.path, &instance);
        collections.named.insert(&collection.name, instance.clone());
        let includes = format!("collection:{instance}:includes");
        let path = collections.path.clone();
        self.rel(&path, &includes).doc.clone_from(&collection.doc);
        for name in split(collection.include_collection.as_deref().unwrap_or_default()) {
            let Some(child) = doc.collections.iter().find(|c| c.name == name) else {
                self.warn(format!("{}: no collection {name} to include", collection.name));
                continue;
            };
            if let Some(child) = self.collection(child, collections, visited)? {
                let target = path.append_property(format!("collection:{child}"))?;
                self.rel(&path, &includes)
                    .targets
                    .append_to(sdf::ListOpType::Prepended, target);
            }
        }
        let prefix = collection
            .geom_prefix
            .as_deref()
            .or(doc.geom_prefix.as_deref())
            .unwrap_or_default();
        for geom in split(collection.include_geom.as_deref().unwrap_or_default()) {
            self.add_geom(&path, &includes, &format!("{prefix}{geom}"));
        }
        let excludes = format!("collection:{instance}:excludes");
        for geom in split(collection.exclude_geom.as_deref().unwrap_or_default()) {
            self.add_geom(&path, &excludes, &format!("{prefix}{geom}"));
        }
        Ok(Some(instance))
    }

    /// The `CollectionAPI` instance for the paths `geom` lists, the `geom`
    /// of `assign` in `look` (C++ `_Context::_AddGeomExpr`). An earlier
    /// assign listing the same paths shares its instance, whatever its
    /// `geomprefix`; otherwise the instance is a new `geom_N`.
    fn geom(
        &mut self,
        look: &Look,
        assign: &MaterialAssign,
        geom: &str,
        collections: &mut Collections<'d>,
    ) -> Result<String, ReadError> {
        let doc = self.doc;
        let mut paths: Vec<&str> = split(geom).collect();
        paths.sort_unstable();
        paths.dedup();
        let key = paths.join(",");
        if let Some(instance) = collections.geoms.get(&key) {
            return Ok(instance.clone());
        }
        let path = collections.path.clone();
        let instance = loop {
            let candidate = format!("geom_{}", collections.next_geom);
            let mut taken = collections.named.values().chain(collections.geoms.values());
            if !taken.any(|instance| *instance == candidate) {
                break candidate;
            }
            collections.next_geom += 1;
        };
        self.apply_collection(&path, &instance);
        collections.geoms.insert(key, instance.clone());
        let prefix = assign
            .geom_prefix
            .as_deref()
            .or(look.geom_prefix.as_deref())
            .or(doc.geom_prefix.as_deref())
            .unwrap_or_default();
        let includes = format!("collection:{instance}:includes");
        for geom in paths {
            self.add_geom(&path, &includes, &format!("{prefix}{geom}"));
        }
        Ok(instance)
    }

    /// Applies the `CollectionAPI` instance `instance` to the prim at
    /// `path`.
    fn apply_collection(&mut self, path: &sdf::Path, instance: &str) {
        self.prim(path, "").apply(format!("CollectionAPI:{instance}"));
    }

    /// Adds `geom`, a MaterialX path, to the relationship `rel` of the
    /// collections' prim at `prim`, re-rooted under that prim (C++
    /// `_Context::_AddGeom`). A path USD cannot hold, such as a wildcard, is
    /// reported and left out.
    fn add_geom(&mut self, prim: &sdf::Path, rel: &str, geom: &str) {
        let target = sdf::Path::new(geom).ok().and_then(|path| match path.is_abs() {
            true => path.replace_prefix(&sdf::Path::abs_root(), prim),
            false => Some(prim.make_absolute(&path)).filter(|path| !path.is_empty()),
        });
        let entry = self.rel(prim, rel);
        match target {
            Some(target) => entry.targets.append_to(sdf::ListOpType::Prepended, target),
            None => self.warn(format!("{rel}: {geom} is not a USD path, and is left out")),
        }
    }

    /// The relationship `name` of the prim at `path`.
    fn rel(&mut self, path: &sdf::Path, name: &str) -> &mut super::Rel {
        self.prim(path, "").rels.entry(name.to_owned()).or_default()
    }

    /// The variants the material assigns select, each authored on the
    /// material it assigns (C++ `AddMaterialVariants`).
    ///
    /// As in C++, an assign selects a variant by its name alone: one
    /// selecting `x` of one set gives its material the variant `x` of every
    /// set that has one.
    fn material_variants(&mut self) {
        let doc = self.doc;
        // The variant sets with a variant holding a value, in document
        // order (C++ `_Context::AddVariants`).
        let sets: Vec<&VariantSet> = doc
            .variant_sets
            .iter()
            .filter(|set| set.variants.iter().any(|v| !v.inputs.is_empty()))
            .collect();
        for look in &doc.looks {
            for assign in &look.assigns {
                let Some(material) = &assign.material else {
                    continue;
                };
                for set in &sets {
                    for variant in assign.variants.values() {
                        let found = set.variants.iter().find(|v| v.name == *variant && !v.inputs.is_empty());
                        if let Some(found) = found
                            && let Err(error) = self.material_variant(material, set, found)
                        {
                            self.warn(format!("{}: {error}", assign.name));
                        }
                    }
                }
            }
        }
    }

    /// Authors the variant `variant` of `set` on the material called
    /// `material`, with the variant's values as the material's inputs
    /// inside it (C++ `_Context::AddMaterialVariant`).
    fn material_variant(&mut self, material: &str, set: &VariantSet, variant: &'d Variant) -> Result<(), ReadError> {
        let Some(path) = self.material_path(material)? else {
            return Ok(());
        };
        let inside = path.append_variant_selection(&set.name, &variant.name)?;
        // C++ adds the variant set again for each variant, which moves it
        // last among those the material prepends.
        self.prim(&path, "")
            .variant_sets
            .append_to(sdf::ListOpType::Prepended, set.name.clone());
        self.prim(&inside, "");
        let mut inputs = self.ports(Some(&variant.name), &variant.inputs, |input| &input.name);
        inputs.sort_by(|a, b| a.name.cmp(&b.name));
        let outer_prefix = variant.file_prefix.as_deref().or(set.file_prefix.as_deref());
        let outer_space = variant.color_space.as_deref().or(set.color_space.as_deref());
        for input in inputs {
            if !self.claim(&path.append_property(input_name(&input.name))?, &input.name) {
                continue;
            }
            let value = input
                .value
                .as_deref()
                .and_then(|text| self.value_text(text, input, outer_prefix));
            let samples = self.samples(input);
            let color_space = self.color_space(input, outer_space, None);
            let attr = self.attr(&inside, &input_name(&input.name), &input.type_name);
            attr.value = value.or(attr.value.take());
            if !samples.is_empty() {
                attr.samples = samples;
            }
            attr.color_space = color_space.or(attr.color_space.take());
        }
        Ok(())
    }

    /// The variant `assign` selects in each variant set it names. A
    /// selection naming no set or no variant selects nothing, as in C++, and
    /// one whose names USD cannot hold is reported and left out.
    fn selections(&mut self, assign: &MaterialAssign) -> BTreeMap<String, String> {
        let mut selections = BTreeMap::new();
        for (set, variant) in &assign.variants {
            if set.is_empty() || variant.is_empty() {
                continue;
            }
            let valid = |name: &str| sdf::Path::is_valid_variant_identifier(name);
            if !valid(set) || !valid(variant) {
                self.warn(format!(
                    "{}: the selection of {variant} in {set} is not a USD variant selection, and is left out",
                    assign.name
                ));
                continue;
            }
            selections.insert(set.clone(), variant.clone());
        }
        selections
    }

    /// Reads `look` into its prim at `path` under `looks` (C++ `ReadLook`).
    /// The prim references the look it inherits and the collections. Under
    /// its `Materials` it holds a prim for each material assign, which
    /// references the material with the assign's variant selections and is
    /// bound to the look's prim or to the assign's collection. `read` holds
    /// the looks read so far, and holds this one too when it is read again.
    fn look(
        &mut self,
        look: &'d Look,
        path: &sdf::Path,
        looks: &sdf::Path,
        collections: &Collections<'d>,
        read: &HashMap<sdf::Path, Composed>,
    ) -> Result<Composed, ReadError> {
        let bound = bound(self.doc);
        let prim = self.prim(path, "");
        prim.doc.clone_from(&look.doc);
        let base = match &look.inherit {
            Some(inherit) => {
                let name = base_of(&self.doc.looks, look).map_or(inherit.as_str(), |base| &base.name);
                let base = looks.append_child(make_name(name))?;
                self.prim(path, "").reference(base.clone());
                read.get(&base)
            }
            // A look read again holds the prims and the order of its first
            // read, as C++ composes them.
            None => read.get(path),
        };
        if bound {
            self.prim(path, "").reference(collections.path.clone());
        }
        let materials = path.append_child("Materials")?;
        // An inherited look's `Materials` composes defined through the
        // reference. It has a spec here only once a material assign adds a
        // prim under it.
        if base.is_none() {
            self.prim(&materials, "");
        }
        let mut composed = base.map(|b| b.materials.clone()).unwrap_or_default();
        // A name is free (0) where the look's own assigns take it, and
        // otherwise taken (1) where an inherited look's prim has it: the
        // number its next prim tries.
        let mut names: HashMap<String, u32> = look.assigns.iter().map(|a| (make_name(&a.name), 0)).collect();
        names.extend(composed.iter().map(|name| (name.clone(), 1)));
        self.prim(path, "").apply("MaterialBindingAPI".to_owned());
        let mut order = Vec::new();
        for assign in &look.assigns {
            let Some(material) = &assign.material else {
                continue;
            };
            let Some(material_path) = self.material_path(material)? else {
                continue;
            };
            let wanted = make_name(&assign.name);
            let n = names.entry(wanted.clone()).or_insert(0);
            let name = if *n == 0 {
                *n = 1;
                wanted
            } else {
                loop {
                    let candidate = format!("{wanted}_{n}");
                    *n += 1;
                    if !composed.contains(&candidate) {
                        break candidate;
                    }
                }
            };
            composed.insert(name.clone());
            if !self.index.contains_key(&materials) {
                self.prim(&materials, "").specifier = sdf::Specifier::Over;
            }
            let prim_path = materials.append_child(&name)?;
            let prim = self.prim(&prim_path, "");
            prim.doc.clone_from(&assign.doc);
            prim.reference(material_path);
            let selections = self.selections(assign);
            self.prim(&prim_path, "").selections = selections;
            let collection = collections
                .assigned
                .get(&(look.name.as_str(), assign.name.as_str()))
                .and_then(Option::as_ref)
                .filter(|_| bound);
            let (rel, targets) = match collection {
                Some(instance) => (
                    format!("material:binding:collection:{name}"),
                    vec![path.append_property(format!("collection:{instance}"))?, prim_path],
                ),
                None => ("material:binding".to_owned(), vec![prim_path]),
            };
            self.rel(path, &rel).targets = sdf::ListOp::explicit(targets);
            order.push(rel);
        }
        let inherited = base.map(|b| b.order.clone()).unwrap_or_default();
        if order.is_empty() {
            order = inherited;
        } else {
            order.extend(inherited);
            self.prim(path, "").property_order.clone_from(&order);
        }
        Ok(Composed {
            materials: composed,
            order,
        })
    }
}

/// The looks `look` inherits from, the most derived last, ending at `look`
/// (C++ `_GetInheritanceStack`): each one's `inherit` names the one before
/// it, up to a look that inherits from none, or from no look of `looks`.
fn inheritance<'d>(looks: &'d [Look], look: &'d Look) -> Result<Vec<&'d Look>, ReadError> {
    let mut stack = vec![look];
    let mut at = look;
    while let Some(base) = base_of(looks, at) {
        if stack.iter().any(|l| ptr::eq(*l, base)) {
            return Err(ReadError::LookCycle {
                look: base.name.clone(),
            });
        }
        stack.push(base);
        at = base;
    }
    stack.reverse();
    Ok(stack)
}

/// The look of `looks` that `look` inherits from (MaterialX
/// `getInheritsFrom`): the one its `inherit` names, qualified by the look's
/// namespace first.
fn base_of<'d>(looks: &'d [Look], look: &Look) -> Option<&'d Look> {
    let name = look.inherit.as_deref()?;
    let namespaced = qualified(look.namespace.as_deref(), name);
    let find = |name: &str| looks.iter().find(|l| l.name == name);
    find(&namespaced).or_else(|| find(name))
}

/// Whether a look binds its materials to collections: C++ binds through
/// the look's reference to the collections, which it adds only for a
/// document with a `<collection>`. A look of a document with none binds to
/// its own prim.
fn bound(doc: &Document) -> bool {
    !doc.collections.is_empty()
}
