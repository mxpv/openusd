use super::error::{Ctx, RawError, bail, ensure};
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

use crate::sdf::{
    self,
    schema::{ChildrenKey, FieldKey},
};
use crate::{tf, vt};

use super::cursor::Cursor;
use super::error::ParseError;
use super::token::Token;
use super::types;

/// Parser translates a list of tokens into structured data.
pub struct Parser<'a> {
    cursor: Cursor<'a>,
}

/// The names a prim or variant body declares: child prims, properties, and
/// variant sets, in authored order.
type PrimBodyNames = (Vec<String>, PropertyNames, Vec<String>);

/// The property names a prim or variant body declares, each once, in the
/// order it first appears.
#[derive(Default)]
struct PropertyNames {
    order: Vec<tf::Token>,
    seen: HashSet<tf::Token>,
}

impl<'a> Parser<'a> {
    pub fn new(data: &'a str) -> Self {
        Self {
            cursor: Cursor::new(data),
        }
    }

    /// Consumes and returns an identifier or keyword-as-name token.
    ///
    /// Keyword tokens (e.g. `rel`, `kind`) are accepted through
    /// `keyword_lexeme`, so they may be used as property or relationship names.
    fn expect_name(&mut self) -> Result<&'a str, RawError> {
        let token = self.cursor.bump()?;
        match token {
            Token::Identifier(s) | Token::NamespacedIdentifier(s) => Ok(s),
            other => other
                .keyword_lexeme()
                .ok_or_else(|| RawError::new(format!("expected name, got {other:?}"))),
        }
    }

    /// Tries to consume a list-op keyword (`add`, `append`, `prepend`, `delete`, `reorder`).
    fn try_list_op(&mut self) -> Result<Option<Token<'a>>, RawError> {
        if matches!(
            self.cursor.peek()?,
            Some(Token::Add | Token::Append | Token::Prepend | Token::Delete | Token::Reorder)
        ) {
            return Ok(Some(self.cursor.bump()?));
        }
        Ok(None)
    }

    /// Parses a single item or a bracketed array of items.
    fn parse_one_or_list<T>(
        &mut self,
        mut parse: impl FnMut(&mut Cursor<'a>) -> Result<T, RawError>,
    ) -> Result<Vec<T>, RawError> {
        if self.cursor.eat(&Token::None)? {
            return Ok(Vec::new());
        }
        if self.cursor.at_punctuation('[')? {
            return types::parse_array_with(&mut self.cursor, parse);
        }
        Ok(vec![parse(&mut self.cursor)?])
    }

    /// Runs `entry` over each item of a delimited block, tolerating `,` and `;`
    /// separators between items.
    fn parse_block(
        &mut self,
        open: char,
        close: char,
        mut entry: impl FnMut(&mut Self) -> Result<(), RawError>,
    ) -> Result<(), RawError> {
        self.cursor.expect_punctuation(open)?;
        loop {
            if self.cursor.eat_punctuation(close)? {
                break;
            }
            entry(self)?;
            while self.cursor.eat_punctuation(',')? || self.cursor.eat_punctuation(';')? {}
        }
        Ok(())
    }

    /// Parse tokens to specs, locating any failure in the source text.
    pub fn parse(mut self) -> Result<sdf::PathMap<sdf::SpecData>, ParseError> {
        self.parse_impl()
            .map_err(|cause| ParseError::new(cause, self.cursor.source(), self.cursor.diagnostic_span()))
    }

    /// Walks the entire token stream, seeding the pseudo root and recursing through every prim.
    fn parse_impl(&mut self) -> Result<sdf::PathMap<sdf::SpecData>, RawError> {
        let mut data = sdf::PathMap::default();
        let current_path = sdf::Path::abs_root();

        // Read pseudo root.
        let mut pseudo_root_spec = self.read_pseudo_root().context("Unable to parse pseudo root")?;
        let mut root_children = Vec::new();

        // Read root defs and any layer-level `reorder rootPrims` statements.
        while let Some(token) = self.cursor.peek()? {
            if matches!(token, Token::Reorder) {
                self.cursor.bump()?;
                self.read_reorder(&mut pseudo_root_spec)?;
            } else {
                self.read_prim(&current_path, &mut root_children, &mut data)?;
            }
        }

        if !root_children.is_empty() {
            pseudo_root_spec.add(ChildrenKey::PrimChildren, vt::Value::token_vec(root_children));
        }
        data.insert(current_path.clone(), pseudo_root_spec);
        Ok(data)
    }

    /// Parse the file header/pseudo-root to populate layer-level metadata before prim traversal.
    fn read_pseudo_root(&mut self) -> Result<sdf::SpecData, RawError> {
        // Make sure text file starts with #usda...
        let version = match self.cursor.bump()? {
            Token::Magic(version) => version,
            other => bail!("Text file must start with magic token, got {other:?}"),
        };
        // 1.1 added tangent algorithms to spline knots. 1.2 added array edits,
        // which this crate does not read.
        let mut parts = version.split('.');
        ensure!(
            parts.next() == Some("1") && matches!(parts.next(), Some("0" | "1")),
            "Unsupported USDA version: {version:?}"
        );

        let mut root = sdf::SpecData::new(sdf::SpecType::PseudoRoot);

        if !self.cursor.at_punctuation('(')? {
            return Ok(root);
        }

        self.parse_block('(', ')', |this| {
            let list_op = this.try_list_op()?;
            let next = this
                .cursor
                .bump()
                .context("Unable to fetch next pseudo root property")?;

            match next {
                // Only a field named by an identifier takes an operation.
                other if list_op.is_some() && !matches!(other, Token::Identifier(_)) => {
                    bail!("Unexpected token {other:?} after a list op keyword")
                }
                Token::String(str) => {
                    root.add(FieldKey::Comment, vt::Value::String(str.into_owned()));
                }
                Token::Doc => {
                    this.cursor.expect_punctuation('=')?;
                    let value = this.cursor.expect_string()?;
                    root.add(FieldKey::Documentation, vt::Value::String(value.into_owned()));
                }
                Token::SubLayers => {
                    this.cursor.expect_punctuation('=')?;
                    let (sublayers, offsets) =
                        types::parse_sublayers(&mut this.cursor).context("Unable to parse subLayers")?;
                    // An empty list authors nothing, as in C++.
                    if !sublayers.is_empty() {
                        root.add(FieldKey::SubLayers, vt::Value::StringVec(sublayers.into()));
                        root.add(FieldKey::SubLayerOffsets, vt::Value::LayerOffsetVec(offsets));
                    }
                }
                Token::Relocates => {
                    this.cursor.expect_punctuation('=')?;
                    let pairs = types::parse_relocates(&mut this.cursor, &sdf::Path::abs_root())
                        .context("Unable to parse relocates")?;
                    root.add(FieldKey::LayerRelocates, vt::Value::Relocates(pairs));
                }
                Token::Identifier(name) => {
                    this.cursor.expect_punctuation('=')?;
                    if let Some(declared) = sdf::registered_field_type(name) {
                        this.read_registered_metadata(&mut root, name, &declared, list_op)
                            .with_context(|| format!("Unable to parse pseudo root metadata value for {name}"))?;
                    } else {
                        record_unregistered_metadata(&mut this.cursor, &mut root, name, list_op.as_ref())
                            .with_context(|| format!("Unable to record pseudo root metadata value for {name}"))?;
                    }
                }
                _ => bail!("Unexpected token {next:?}"),
            }
            Ok(())
        })?;

        Ok(root)
    }

    /// Parse a prim declaration, capture its metadata, and recursively traverse nested prims/props.
    fn read_prim(
        &mut self,
        current_path: &sdf::Path,
        parent_children: &mut Vec<String>,
        data: &mut sdf::PathMap<sdf::SpecData>,
    ) -> Result<(), RawError> {
        let mut spec = sdf::SpecData::new(sdf::SpecType::Prim);

        let specifier = {
            let specifier_token = self.cursor.bump().context("Unable to read prim specifier")?;
            match specifier_token {
                Token::Def => sdf::Specifier::Def,
                Token::Over => sdf::Specifier::Over,
                Token::Class => sdf::Specifier::Class,
                _ => bail!("Unexpected prim specifier: {specifier_token:?}"),
            }
        };

        let mut name_token = self.cursor.bump()?;
        if let Token::Identifier(prim_type) = name_token {
            spec.add(FieldKey::TypeName, vt::Value::token(prim_type));
            name_token = self.cursor.bump()?;
        }

        let Token::String(name) = name_token else {
            bail!("Expected prim name string, got {name_token:?}");
        };
        parent_children.push(name.to_string());
        let prim_path = current_path.append_child(name.as_ref())?;

        // Optional metadata block.
        if self.cursor.at_punctuation('(')? {
            self.parse_block('(', ')', |this| {
                this.read_prim_metadata_entry(&prim_path, &mut spec)
                    .context("Unable to parse prim metadata entry")
            })?;
        }

        let (children, properties, variant_sets) = self.read_prim_body(&prim_path, &mut spec, data)?;
        if !children.is_empty() {
            spec.add(ChildrenKey::PrimChildren, vt::Value::token_vec(children));
        }

        spec.add(FieldKey::Specifier, vt::Value::Specifier(specifier));
        if !properties.order.is_empty() {
            spec.add(
                ChildrenKey::PropertyChildren,
                vt::Value::TokenVec(properties.order.into()),
            );
        }
        if !variant_sets.is_empty() {
            spec.add(ChildrenKey::VariantSetChildren, vt::Value::token_vec(variant_sets));
        }
        data.insert(prim_path, spec);

        Ok(())
    }

    /// Parse the body of a prim or variant (`{ ... }`).
    ///
    /// Returns the child prim names, property names, and variant-set names
    /// found in the body ([`PrimBodyNames`]). `owner_spec` is the in-progress
    /// prim/variant spec that owns this body; `reorder` statements write
    /// `primOrder`/`propertyOrder` directly into it.
    fn read_prim_body(
        &mut self,
        path: &sdf::Path,
        owner_spec: &mut sdf::SpecData,
        data: &mut sdf::PathMap<sdf::SpecData>,
    ) -> Result<PrimBodyNames, RawError> {
        self.cursor.enter()?;
        let mut children = Vec::new();
        let mut properties = PropertyNames::default();
        let mut variant_sets = Vec::new();

        self.parse_block('{', '}', |this| {
            match this.cursor.peek()?.context("Unexpected end of prim body")? {
                Token::Def | Token::Over | Token::Class => {
                    this.read_prim(path, &mut children, data)?;
                }
                Token::VariantSet => {
                    let name = this.read_variant_set(path, data)?;
                    variant_sets.push(name);
                }
                Token::Rel => {
                    this.cursor.bump()?;
                    this.read_relationship(path, false, sdf::Variability::Uniform, &mut properties, data, None)?;
                }
                Token::Reorder => {
                    let op = this.cursor.bump()?;
                    // `reorder` also opens a target or connection list op
                    // statement (`reorder rel r = [...]`), as in C++.
                    match this.cursor.peek()? {
                        Some(Token::NameChildren | Token::Properties) => this.read_reorder(owner_spec)?,
                        _ => this.read_attribute(path, &mut properties, data, Some(op))?,
                    }
                }
                _ => {
                    let op = this.try_list_op()?;
                    this.read_attribute(path, &mut properties, data, op)?;
                }
            }
            Ok(())
        })?;
        self.cursor.leave();

        Ok((children, properties, variant_sets))
    }

    /// Parse `nameChildren = [...]`, `properties = [...]`, or the layer-level
    /// `rootPrims = [...]`, after the `reorder` that opens the statement.
    ///
    /// These statements set the `primOrder` or `propertyOrder` fields on the
    /// owning prim/variant spec, controlling child/property display order;
    /// `rootPrims` sets `primOrder` on the pseudo-root.
    fn read_reorder(&mut self, owner_spec: &mut sdf::SpecData) -> Result<(), RawError> {
        let token = self
            .cursor
            .bump()
            .context("Expected 'nameChildren' or 'properties' after 'reorder'")?;
        let field_key = match token {
            Token::NameChildren | Token::RootPrims => FieldKey::PrimOrder,
            Token::Properties => FieldKey::PropertyOrder,
            other => bail!("Unsupported reorder target: {other:?}"),
        };

        self.cursor.expect_punctuation('=')?;

        let names = self.parse_one_or_list(|c| Ok(c.expect_string()?.into_owned()))?;
        owner_spec.add(field_key, vt::Value::token_vec(names));

        Ok(())
    }

    /// Parse a `variantSet "name" = { "variant1" (...) { ... } ... }` block.
    ///
    /// Each variant inside the set is represented as a child prim under a variant set
    /// spec in the scene hierarchy: `/{prim}{vset=name}{variant}`.
    fn read_variant_set(
        &mut self,
        prim_path: &sdf::Path,
        data: &mut sdf::PathMap<sdf::SpecData>,
    ) -> Result<String, RawError> {
        self.cursor.bump()?; // consume `variantSet`

        let name = self
            .cursor
            .expect_string()
            .context("Expected variant set name")?
            .to_string();
        self.cursor.expect_punctuation('=')?;

        // Create the variant set spec.
        let vset_path = prim_path.append_variant_selection(&name, "")?;
        let mut vset_spec = sdf::SpecData::new(sdf::SpecType::VariantSet);
        let mut variant_children = Vec::new();

        // Parse each variant: "VariantName" (...) { ... }
        self.parse_block('{', '}', |this| {
            let variant_name = this
                .cursor
                .expect_string()
                .context("Expected variant name")?
                .to_string();

            variant_children.push(variant_name.clone());

            let variant_path = prim_path.append_variant_selection(&name, &variant_name)?;
            let mut variant_spec = sdf::SpecData::new(sdf::SpecType::Variant);

            // Optional metadata block.
            if this.cursor.at_punctuation('(')? {
                this.parse_block('(', ')', |this| {
                    this.read_prim_metadata_entry(&variant_path, &mut variant_spec)
                        .context("Unable to parse variant metadata entry")
                })?;
            }

            // Variant body.
            let (children, properties, variant_sets) = this.read_prim_body(&variant_path, &mut variant_spec, data)?;
            if !children.is_empty() {
                variant_spec.add(ChildrenKey::PrimChildren, vt::Value::token_vec(children));
            }
            if !properties.order.is_empty() {
                variant_spec.add(
                    ChildrenKey::PropertyChildren,
                    vt::Value::TokenVec(properties.order.into()),
                );
            }
            if !variant_sets.is_empty() {
                variant_spec.add(ChildrenKey::VariantSetChildren, vt::Value::token_vec(variant_sets));
            }
            data.insert(variant_path, variant_spec);
            Ok(())
        })?;

        vset_spec.add(ChildrenKey::VariantChildren, vt::Value::token_vec(variant_children));
        data.insert(vset_path, vset_spec);

        Ok(name)
    }

    /// Merge a spec's fields into an existing spec at the given path, or insert
    /// it, and return the spec at that path.
    fn merge_spec(data: &mut sdf::PathMap<sdf::SpecData>, path: sdf::Path, spec: sdf::SpecData) -> &mut sdf::SpecData {
        use std::collections::hash_map::Entry;
        match data.entry(path) {
            Entry::Occupied(e) => {
                let merged = e.into_mut();
                merged.extend_from(spec);
                merged
            }
            Entry::Vacant(e) => e.insert(spec),
        }
    }

    /// Checks that the spline an attribute spec holds is one its declared
    /// type takes. The statements of one attribute each spell a type, and the
    /// spec is written back as the last of them.
    fn check_spline_type(spec: &sdf::SpecData) -> Result<(), RawError> {
        if let Some(vt::Value::Spline(spline)) = spec.get(FieldKey::Spline.as_str())
            && let Some(vt::Value::Token(declared)) = spec.get(FieldKey::TypeName.as_str())
        {
            sdf::ValueTypeName::from(declared.clone()).validate_spline(spline)?;
        }
        Ok(())
    }

    /// Create an attribute spec with the standard type/custom/variability
    /// fields. The `typeName` keeps the declared spelling (`Color`,
    /// `double3d[]`), as C++ stores it.
    fn make_attribute_spec(
        type_name: &sdf::ValueTypeName,
        custom: bool,
        variability: sdf::Variability,
    ) -> sdf::SpecData {
        let mut spec = sdf::SpecData::new(sdf::SpecType::Attribute);
        spec.add(FieldKey::TypeName, vt::Value::Token(type_name.as_token()));
        if custom {
            spec.add(FieldKey::Custom, vt::Value::Bool(true));
        }
        if variability != sdf::Variability::default() {
            spec.add(FieldKey::Variability, vt::Value::Variability(variability));
        }
        spec
    }

    /// Parse an attribute/property declaration, including variability, metadata, and default value.
    /// `list_op` is the keyword that opened the statement (`add`, `reorder`, ...), already read.
    fn read_attribute(
        &mut self,
        current_path: &sdf::Path,
        properties: &mut PropertyNames,
        data: &mut sdf::PathMap<sdf::SpecData>,
        list_op: Option<Token<'a>>,
    ) -> Result<(), RawError> {
        let mut custom = false;

        if self.cursor.eat(&Token::Custom)? {
            custom = true;
        }

        // `varying` precedes `rel` for a varying relationship, and precedes the
        // type name for an attribute, so it is consumed before either.
        let varying = self.cursor.eat(&Token::Varying)?;
        if self.cursor.eat(&Token::Rel)? {
            let variability = match varying {
                true => sdf::Variability::Varying,
                false => sdf::Variability::Uniform,
            };
            return self.read_relationship(current_path, custom, variability, properties, data, list_op);
        }

        let mut spec = sdf::SpecData::new(sdf::SpecType::Attribute);
        let mut variability = sdf::Variability::Varying;
        if !varying && self.cursor.eat(&Token::Uniform)? {
            variability = sdf::Variability::Uniform;
        }

        let type_name = types::parse_type(&mut self.cursor)?.context("attribute type expected")?;

        let name = self.expect_name().context("attribute name expected")?;

        // Read optional `.suffix` (e.g. `.connect`, `.timeSamples`, `.spline`).
        let suffix = if self.cursor.eat_punctuation('.')? {
            Some(self.cursor.bump()?)
        } else {
            None
        };
        // A list op keyword opens an attribute statement only when it lists
        // connections, as in C++.
        if let Some(op) = &list_op
            && !matches!(suffix, Some(Token::Connect))
        {
            bail!("{op:?} applies only to relationship targets or attribute connections");
        }

        // Check for metadata before checking for assignment. A suffixed
        // statement takes none, as in C++.
        if suffix.is_none() && self.cursor.at_punctuation('(')? {
            self.parse_property_metadata(&mut spec)
                .context("Unable to parse attribute metadata")?;
        }

        if matches!(suffix, Some(Token::Connect)) {
            properties.push(name);
            self.cursor.expect_punctuation('=')?;
            let list_op = match list_op {
                Some(op) => Some(op),
                None => self.try_list_op()?,
            };
            // Connection targets are anchored to the owning prim, like
            // relationship targets, so a relative path (`<../sibling>`) is
            // stored absolute.
            let targets = anchored(
                current_path,
                self.parse_one_or_list(|c| types::parse_path_reference(c).context("Connection path expected"))
                    .context("Unable to parse connection targets")?,
            )?;
            let path = current_path.append_property(name)?;

            let spec = data
                .entry(path)
                .or_insert_with(|| Self::make_attribute_spec(&type_name, custom, variability));

            let (ty, list_op) = apply_list_op(list_op, targets).context("Unable to build connection listOp")?;
            spec.add_list_op(FieldKey::ConnectionPaths, ty, vt::Value::PathListOp(list_op));
            return Ok(());
        }

        if matches!(suffix, Some(Token::TimeSamples)) {
            properties.push(name);
            self.cursor.expect_punctuation('=')?;
            let samples = types::parse_time_samples(&mut self.cursor, &type_name)?;
            let path = current_path.append_property(name)?;

            let spec = data
                .entry(path)
                .or_insert_with(|| Self::make_attribute_spec(&type_name, custom, variability));
            spec.add(FieldKey::TimeSamples, vt::Value::TimeSamples(samples));
            return Ok(());
        }

        if matches!(suffix, Some(Token::Spline)) {
            properties.push(name);
            self.cursor.expect_punctuation('=')?;
            let spline = types::parse_spline(&mut self.cursor, &type_name)?;
            let path = current_path.append_property(name)?;

            let spec = data
                .entry(path)
                .or_insert_with(|| Self::make_attribute_spec(&type_name, custom, variability));
            spec.add(FieldKey::Spline, vt::Value::Spline(spline));
            Self::check_spline_type(spec)?;
            return Ok(());
        }

        if let Some(tok) = suffix {
            bail!("Unsupported attribute suffix: {tok:?}");
        }

        // Check if there's an assignment
        if !self.cursor.at_punctuation('=')? {
            let path = current_path.append_property(name)?;
            properties.push(name);

            let mut base = Self::make_attribute_spec(&type_name, custom, variability);
            base.extend_from(spec);
            Self::check_spline_type(Self::merge_spec(data, path, base))?;
            return Ok(());
        }

        self.cursor.expect_punctuation('=')?;
        // A path expression default is anchored at the nearest prim, as C++
        // `_SetDefault` anchors it, so `.//` reads as `/Prim//`, and `.//`
        // in a variant of `/Prim` reads as `/Prim//` too.
        let value = types::parse_value(&mut self.cursor, &type_name)?.anchor_path_expressions(current_path);
        let path = current_path.append_property(name)?;

        if self.cursor.at_punctuation('(')? {
            self.parse_property_metadata(&mut spec)
                .context("Unable to parse attribute metadata")?;
        }

        properties.push(name);

        let mut base = Self::make_attribute_spec(&type_name, custom, variability);
        base.extend_from(spec);
        base.add(FieldKey::Default, value);
        Self::check_spline_type(Self::merge_spec(data, path, base))?;

        Ok(())
    }

    /// Parse the metadata block attached to a property and stash entries on the spec.
    fn parse_property_metadata(&mut self, spec: &mut sdf::SpecData) -> Result<(), RawError> {
        self.parse_block('(', ')', |this| {
            let list_op = this.try_list_op()?;

            let name_token = this.cursor.bump()?;
            let name = match name_token {
                // Bare string in property metadata is a comment.
                Token::String(s) => {
                    spec.add(FieldKey::Comment, vt::Value::String(s.into_owned()));
                    return Ok(());
                }
                Token::Identifier(s) | Token::NamespacedIdentifier(s) => s.to_owned(),
                Token::CustomData => "customData".to_owned(),
                Token::Doc => FieldKey::Documentation.as_str().to_owned(),
                other => other
                    .keyword_lexeme()
                    .map(str::to_owned)
                    .ok_or_else(|| RawError::new(format!("Unexpected attribute metadata name token: {other:?}")))?,
            };

            this.cursor.expect_punctuation('=')?;

            if name == FieldKey::Permission.as_str() {
                ensure!(list_op.is_none(), "permission does not support list ops");
                return this.read_permission(spec);
            }
            if name == FieldKey::SymmetryFunction.as_str() {
                ensure!(list_op.is_none(), "symmetryFunction does not support list ops");
                return this.read_symmetry_function(spec);
            }

            let Some(declared) = sdf::registered_field_type(&name) else {
                return record_unregistered_metadata(&mut this.cursor, spec, &name, list_op.as_ref())
                    .with_context(|| format!("Unable to record attribute metadata value for {name}"));
            };

            this.read_registered_metadata(spec, &name, &declared, list_op)
                .with_context(|| format!("Unable to parse attribute metadata value for {name}"))?;

            // A display unit is one of the names a unit category uses. C++
            // rejects any other rather than carrying it, so a typo is caught
            // where it was written instead of silently measuring in metres.
            if name == FieldKey::DisplayUnit.as_str() {
                let Some(spelling) = spec.get(&name).and_then(vt::Value::try_as_token_ref) else {
                    bail!("A display unit is spelled by name, as `displayUnit = mm`");
                };
                ensure!(
                    sdf::Unit::from_name(spelling.as_str()).is_some(),
                    "`{spelling}` is not a valid display unit"
                );
            }
            Ok(())
        })?;

        Ok(())
    }

    /// `permission`'s value, the bare `public` or `private` (C++
    /// `PermissionMetadata`).
    fn read_permission(&mut self, spec: &mut sdf::SpecData) -> Result<(), RawError> {
        let permission = match self.cursor.expect_identifier().context("Unable to parse permission")? {
            "public" => sdf::Permission::Public,
            "private" => sdf::Permission::Private,
            other => bail!("Invalid permission value: {other}"),
        };
        spec.add(FieldKey::Permission, vt::Value::Permission(permission));
        Ok(())
    }

    /// `symmetryFunction`'s value, a bare identifier that may be left out
    /// (C++ `SymmetryFunctionMetadata`'s `opt<Identifier>`), which authors an
    /// empty function. The function ends at the line, so an empty one never
    /// takes the next field's name.
    fn read_symmetry_function(&mut self, spec: &mut sdf::SpecData) -> Result<(), RawError> {
        let same_line = !self.cursor.source()[self.cursor.consumed_end()..self.cursor.next_offset()].contains('\n');
        let function = match self.cursor.peek()? {
            Some(Token::Identifier(name) | Token::NamespacedIdentifier(name)) if same_line => {
                let name = *name;
                self.cursor.bump()?;
                name
            }
            _ => "",
        };
        spec.add(FieldKey::SymmetryFunction, vt::Value::token(function));
        Ok(())
    }

    fn read_relationship(
        &mut self,
        current_path: &sdf::Path,
        custom: bool,
        variability: sdf::Variability,
        properties: &mut PropertyNames,
        data: &mut sdf::PathMap<sdf::SpecData>,
        outer_list_op: Option<Token<'a>>,
    ) -> Result<(), RawError> {
        let name = self.expect_name().context("relationship name expected")?;

        let mut spec = sdf::SpecData::new(sdf::SpecType::Relationship);
        if custom {
            spec.add(FieldKey::Custom, vt::Value::Bool(true));
        }
        // `variability` falls back to varying, so only a uniform relationship —
        // the plain `rel` spelling — carries the field. A later statement's
        // variability replaces an earlier one's, as in C++, so a `varying`
        // statement also clears the field a plain one set.
        if variability == sdf::Variability::Uniform {
            spec.add(FieldKey::Variability, vt::Value::Variability(variability));
        } else if let Some(earlier) = data.get_mut(&current_path.append_property(name)?) {
            earlier.remove(FieldKey::Variability.as_str());
        }

        // Check for metadata before or instead of assignment
        if self.cursor.at_punctuation('(')? {
            self.parse_property_metadata(&mut spec)
                .context("Unable to parse relationship metadata")?;
        }

        let path = current_path.append_property(name)?;
        properties.push(name);

        // Check if there's an assignment
        if !self.cursor.at_punctuation('=')? {
            Self::merge_spec(data, path, spec);
            return Ok(());
        }

        self.cursor.expect_punctuation('=')?;
        let list_op = match outer_list_op {
            Some(op) => Some(op),
            None => self.try_list_op()?,
        };
        let targets = anchored(
            &path,
            self.parse_one_or_list(types::parse_path_reference)
                .context("Unable to parse relationship targets")?,
        )?;

        let (ty, list_op) = apply_list_op(list_op, targets).context("Unable to build relationship targets listOp")?;

        if self.cursor.at_punctuation('(')? {
            self.parse_property_metadata(&mut spec)
                .context("Unable to parse relationship metadata")?;
        }

        // Each statement sets its list of targets on those of the
        // relationship's earlier statements (`delete rel r = ...` then
        // `add rel r = ...`), as a connection's do.
        Self::merge_spec(data, path, spec).add_list_op(FieldKey::TargetPaths, ty, vt::Value::PathListOp(list_op));
        Ok(())
    }

    /// Parse an inherits or specializes list, each path anchored at the prim
    /// `anchor` and stripped of the variant selections that brings, for the
    /// namespace composition maps a class arc in; `arc` names the arc in a
    /// diagnostic. An arc path addresses a prim, so a variant selection is
    /// refused here, where the path production shared with relationship targets
    /// and connections admits one. C++ refuses the selection an arc authored
    /// under a variant carries once anchored.
    fn parse_arc_paths(&mut self, anchor: &sdf::Path, arc: &str) -> Result<Vec<sdf::Path>, RawError> {
        let paths = self.parse_one_or_list(types::parse_path_reference)?;
        for p in &paths {
            types::reject_variant_selection_in_path(p, arc)?;
        }
        let mut paths = anchored(anchor, paths)?;
        for path in &mut paths {
            if path.has_variant_selection() {
                *path = path.strip_variant_selections();
            }
        }
        Ok(paths)
    }

    /// Parse prim metadata contained either within parentheses or directly after the prim
    /// declaration (until `{` is encountered).
    /// Parse a single prim metadata assignment, honoring list ops for
    /// supported fields; an inherits or specializes path is anchored at the
    /// prim `anchor` as `parse_arc_paths` anchors one.
    fn read_prim_metadata_entry(&mut self, anchor: &sdf::Path, spec: &mut sdf::SpecData) -> Result<(), RawError> {
        let list_op = self.try_list_op()?;
        let name_token = self.cursor.bump()?;

        let name = match name_token {
            // Bare string in metadata is a comment.
            Token::String(s) => {
                spec.add(FieldKey::Comment, vt::Value::String(s.into_owned()));
                return Ok(());
            }
            Token::Identifier(s) | Token::NamespacedIdentifier(s) => s,
            Token::Kind => FieldKey::Kind.as_str(),
            Token::References => FieldKey::References.as_str(),
            Token::Payload => FieldKey::Payload.as_str(),
            Token::Inherits => FieldKey::InheritPaths.as_str(),
            Token::Specializes => FieldKey::Specializes.as_str(),
            Token::Variants => FieldKey::VariantSelection.as_str(),
            Token::VariantSets => FieldKey::VariantSetNames.as_str(),
            Token::Relocates => FieldKey::Relocates.as_str(),
            Token::CustomData => "customData",
            Token::Doc => FieldKey::Documentation.as_str(),
            Token::Permission => FieldKey::Permission.as_str(),
            Token::SymmetryFunction => FieldKey::SymmetryFunction.as_str(),
            other => bail!("Unexpected metadata name token: {other:?}"),
        };

        self.cursor.expect_punctuation('=')?;

        match name {
            "apiSchemas" => {
                let values = self
                    .parse_one_or_list(types::parse_token::<tf::Token>)
                    .context("Unable to parse apiSchemas list")?;
                let (ty, list_op) = apply_list_op(list_op, values).context("Unable to build apiSchemas listOp")?;
                spec.add_list_op("apiSchemas", ty, vt::Value::TokenListOp(list_op));
            }
            n if n == FieldKey::References.as_str() => {
                let references = self
                    .parse_one_or_list(types::parse_reference)
                    .context("Unable to parse references")?;
                let (ty, list_op) = apply_list_op(list_op, references).context("Unable to build references listOp")?;
                spec.add_list_op(FieldKey::References, ty, vt::Value::ReferenceListOp(list_op));
            }
            n if n == FieldKey::Payload.as_str() => {
                let payloads = self
                    .parse_one_or_list(types::parse_payload)
                    .context("Unable to parse payloads")?;
                let (ty, list_op) = apply_list_op(list_op, payloads).context("Unable to build payload listOp")?;
                spec.add_list_op(FieldKey::Payload, ty, vt::Value::PayloadListOp(list_op));
            }
            n if n == FieldKey::InheritPaths.as_str() => {
                let paths = self.parse_arc_paths(anchor, "Inherit")?;
                let (ty, list_op) = apply_list_op(list_op, paths).context("Unable to build inherits listOp")?;
                spec.add_list_op(FieldKey::InheritPaths, ty, vt::Value::PathListOp(list_op));
            }
            "customData" => {
                ensure!(list_op.is_none(), "customData metadata does not support list ops");
                let value =
                    types::parse_untyped_value(&mut self.cursor).context("Unable to parse customData dictionary")?;
                spec.add("customData", value);
            }
            n if n == FieldKey::AssetInfo.as_str() => {
                ensure!(list_op.is_none(), "assetInfo does not support list ops");
                let value = types::parse_dictionary(&mut self.cursor).context("Unable to parse assetInfo")?;
                spec.add(FieldKey::AssetInfo, vt::Value::Dictionary(value.into()));
            }
            n if n == FieldKey::VariantSelection.as_str() => {
                ensure!(list_op.is_none(), "variants does not support list ops");
                let map = types::parse_dictionary(&mut self.cursor).context("Unable to parse variants")?;
                let selections: HashMap<String, String> = map
                    .into_iter()
                    .filter_map(|(k, v)| v.try_as_string().map(|s| (k, s)))
                    .collect();
                spec.add(FieldKey::VariantSelection, vt::Value::VariantSelectionMap(selections));
            }
            n if n == FieldKey::VariantSetNames.as_str() => {
                // Names, not tokens: C++ registers the field as an
                // `SdfStringListOp`, which is also what the crate format
                // carries it as.
                let values = self
                    .parse_one_or_list(types::parse_token::<String>)
                    .context("Unable to parse variantSets")?;
                let (ty, list_op) = apply_list_op(list_op, values).context("Unable to build variantSets listOp")?;
                spec.add_list_op(FieldKey::VariantSetNames, ty, vt::Value::StringListOp(list_op));
            }
            n if n == FieldKey::Specializes.as_str() => {
                let paths = self.parse_arc_paths(anchor, "Specializes")?;
                let (ty, list_op) = apply_list_op(list_op, paths).context("Unable to build specializes listOp")?;
                spec.add_list_op(FieldKey::Specializes, ty, vt::Value::PathListOp(list_op));
            }
            n if n == FieldKey::Relocates.as_str() => {
                ensure!(list_op.is_none(), "relocates does not support list ops");
                let pairs = types::parse_relocates(&mut self.cursor, anchor).context("Unable to parse relocates")?;
                spec.add(FieldKey::Relocates, vt::Value::Relocates(pairs));
            }
            n if n == FieldKey::Permission.as_str() => {
                ensure!(list_op.is_none(), "permission does not support list ops");
                self.read_permission(spec)?;
            }
            n if n == FieldKey::SymmetryFunction.as_str() => {
                ensure!(list_op.is_none(), "symmetryFunction does not support list ops");
                self.read_symmetry_function(spec)?;
            }
            n if n == FieldKey::Clips.as_str() => {
                ensure!(list_op.is_none(), "clips metadata does not support list ops");
                let value = types::parse_dictionary(&mut self.cursor).context("Unable to parse clips dictionary")?;
                spec.add(FieldKey::Clips, vt::Value::Dictionary(value.into()));
            }
            n if n == FieldKey::ClipSets.as_str() => {
                let values = self
                    .parse_one_or_list(|c| Ok(c.expect_string()?.into_owned()))
                    .context("Unable to parse clipSets list")?;
                let (ty, list_op) = apply_list_op(list_op, values).context("Unable to build clipSets listOp")?;
                spec.add_list_op(FieldKey::ClipSets, ty, vt::Value::StringListOp(list_op));
            }
            other => match sdf::registered_field_type(other) {
                // A registered field none of the productions above claims.
                Some(declared) => self
                    .read_registered_metadata(spec, other, &declared, list_op)
                    .with_context(|| format!("Unable to parse prim metadata value for {other}"))?,
                // A field no schema declares - DCC hints like
                // `hide_in_stage_window` or `no_delete`. The Sdf grammar
                // accepts any identifier in a metadata block, so the layer
                // still loads and the field passes through to whatever it is
                // saved as.
                None => record_unregistered_metadata(&mut self.cursor, spec, other, list_op.as_ref())
                    .with_context(|| format!("Unable to record prim metadata value for {other}"))?,
            },
        }

        Ok(())
    }

    /// Parse the value of the registered metadata field `name`, which holds
    /// what `declared` says, and store it on `spec`. `list_op` is the
    /// operation keyword the value was authored under, where one was.
    ///
    /// A field declared with a value type is read as that type, as an
    /// attribute's value is: `elementSize` as an `int`, `irIsInvertible` as a
    /// `bool`, `payloadAssetDependencies` as an `asset[]`, empty or not. An
    /// untyped field is read by the shape of its literal. Neither takes an
    /// operation keyword.
    ///
    /// A field declared a list op, as `inactiveIds` is an `int64listop`, is
    /// read as `None`, one item or a bracketed list of them, each in the
    /// declared element type, and joins the operations `spec` already holds
    /// for the field.
    fn read_registered_metadata(
        &mut self,
        spec: &mut sdf::SpecData,
        name: &str,
        declared: &sdf::FieldType,
        list_op: Option<Token<'a>>,
    ) -> Result<(), RawError> {
        use vt::{Value, ValueKind};

        let element = match declared {
            sdf::FieldType::ListOp(element) => element,
            sdf::FieldType::Value(ty) => {
                ensure!(list_op.is_none(), "{name} metadata does not support list ops");
                spec.add(name, types::parse_value(&mut self.cursor, ty)?);
                return Ok(());
            }
            sdf::FieldType::Untyped => {
                ensure!(list_op.is_none(), "{name} metadata does not support list ops");
                spec.add(name, types::parse_untyped_value(&mut self.cursor)?);
                return Ok(());
            }
        };
        let (ty, value) = match element.kind() {
            Some(ValueKind::Int) => self.read_list_op(list_op, types::parse_token::<i32>, Value::IntListOp)?,
            Some(ValueKind::Int64) => self.read_list_op(list_op, types::parse_token::<i64>, Value::Int64ListOp)?,
            Some(ValueKind::Uint) => self.read_list_op(list_op, types::parse_token::<u32>, Value::UIntListOp)?,
            Some(ValueKind::Uint64) => self.read_list_op(list_op, types::parse_token::<u64>, Value::UInt64ListOp)?,
            Some(ValueKind::Token) => {
                self.read_list_op(list_op, types::parse_token::<tf::Token>, Value::TokenListOp)?
            }
            Some(ValueKind::String) => {
                let string = |cursor: &mut Cursor<'a>| Ok(cursor.expect_string()?.into_owned());
                self.read_list_op(list_op, string, Value::StringListOp)?
            }
            _ => bail!("{name} is declared a list op of an element type the text format has no list for"),
        };
        spec.add_list_op(name, ty, value);
        Ok(())
    }

    /// Parse `None`, one item or a bracketed list of them, each read by
    /// `parse`, as the list op the `op` keyword names, or an explicit one
    /// where no keyword was authored, and `wrap` it as a value beside the
    /// list it authors.
    fn read_list_op<T: Clone + PartialEq + Hash>(
        &mut self,
        op: Option<Token<'a>>,
        parse: impl FnMut(&mut Cursor<'a>) -> Result<T, RawError>,
        wrap: fn(sdf::ListOp<T>) -> vt::Value,
    ) -> Result<(sdf::ListOpType, vt::Value), RawError> {
        let items = self.parse_one_or_list(parse)?;
        let (ty, list_op) = apply_list_op(op, items)?;
        Ok((ty, wrap(list_op)))
    }
}

impl PropertyNames {
    /// Records `name` unless the body has already declared it.
    fn push(&mut self, name: &str) {
        if !self.seen.contains(name) {
            let name = tf::Token::from(name);
            self.seen.insert(name.clone());
            self.order.push(name);
        }
    }
}

/// Each of `paths` made absolute against the nearest prim at or above
/// `anchor`, as C++ anchors a target, connection, inherits or specializes
/// path at `GetPrimPath()`, so a target written in a variant of `/P` resolves
/// against `/P`. A relative path that climbs above the pseudo-root is an error,
/// as in C++. One otherwise left empty, the empty path included, is dropped
/// where C++ refuses the file. An absolute path with a bracketed target that
/// has no absolute form stays as written.
fn anchored(anchor: &sdf::Path, mut paths: Vec<sdf::Path>) -> Result<Vec<sdf::Path>, RawError> {
    let anchor = anchor.nearest_prim_path();
    for path in &mut paths {
        *path = match anchor.try_make_absolute(path) {
            Ok(absolute) => absolute,
            Err(_) if path.is_abs() => continue,
            Err(sdf::Unanchored::AboveRoot) => bail!("<{path}> climbs above the root from <{anchor}>"),
            Err(sdf::Unanchored::Unrepresentable) => sdf::Path::default(),
        };
    }
    paths.retain(|path| !path.is_empty());
    Ok(paths)
}

/// Wrap `items` in the list op the `op` keyword names, or an explicit list when
/// no keyword was authored, beside the list they fill.
fn apply_list_op<T: Clone + PartialEq + Hash>(
    op: Option<Token<'_>>,
    items: Vec<T>,
) -> Result<(sdf::ListOpType, sdf::ListOp<T>), RawError> {
    let ty = match op {
        Some(op) => list_op_type(&op)?,
        None => sdf::ListOpType::Explicit,
    };
    Ok((ty, sdf::ListOp::default().with(ty, items)))
}

/// Store a metadata field no schema declares as the text it was authored
/// with, so it passes through loading and saving unchanged.
///
/// Nothing gives the literal a type, so nothing can parse it into a value.
/// A dictionary is the exception: it spells the type of every entry, so it
/// survives as one, and only the field around it is unregistered.
///
/// The rules are C++'s (`Sdf_TextParserHelpers`' generic-metadata path). An
/// assignment with no operation keyword replaces whatever was stored, since
/// its list-op status is unknown. An operation stores the whole body as one
/// recorded item and replaces that operation's items rather than adding to
/// them, so a repeated `prepend` keeps the last. An operation arriving after
/// a value that is not a list op is dropped, leaving the earlier value: only
/// a hand edit produces that, and the first value is as good an answer as any.
fn record_unregistered_metadata(
    cursor: &mut Cursor<'_>,
    spec: &mut sdf::SpecData,
    name: &str,
    list_op: Option<&Token<'_>>,
) -> Result<(), RawError> {
    if cursor.at_punctuation('{')? {
        let entries = types::parse_dictionary(cursor)?;
        spec.add(name, vt::Value::UnregisteredDictionary(entries.into()));
        return Ok(());
    }

    let literal = types::record_literal(cursor)?;

    let Some(op) = list_op else {
        spec.add(name, vt::Value::UnregisteredValue(literal.to_owned()));
        return Ok(());
    };

    // The enclosing brackets come off so the writer does not emit a second
    // pair around the body; `None` records no items at all.
    let items = match literal {
        "None" => Vec::new(),
        body => {
            let body = body.strip_prefix('[').unwrap_or(body);
            vec![body.strip_suffix(']').unwrap_or(body).to_owned()]
        }
    };

    match spec.get_mut(name) {
        Some(vt::Value::UnregisteredValueListOp(stored)) => stored.set_items(list_op_type(op)?, items),
        Some(_) => {}
        None => {
            let stored = sdf::ListOp::default().with(list_op_type(op)?, items);
            spec.add(name, vt::Value::UnregisteredValueListOp(stored));
        }
    }
    Ok(())
}

/// The list of a list op the operation keyword `op` names.
fn list_op_type(op: &Token<'_>) -> Result<sdf::ListOpType, RawError> {
    Ok(match op {
        Token::Prepend => sdf::ListOpType::Prepended,
        Token::Append => sdf::ListOpType::Appended,
        Token::Add => sdf::ListOpType::Added,
        Token::Delete => sdf::ListOpType::Deleted,
        Token::Reorder => sdf::ListOpType::Ordered,
        other => bail!("Unsupported list op: {other:?}"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf;
    use crate::sdf::usda;
    use crate::ts;
    use std::error::Error as StdError;
    use std::fs;
    use std::path::PathBuf;

    #[test]
    fn relationship_variability() {
        let data = usda::parse(
            r#"#usda 1.0

def "Mesh"
{
    rel plain
    varying rel moving
    custom varying rel both
    custom rel owned
}
"#,
        )
        .expect("parses");
        let variability = |path: &str| {
            data.spec(&sdf::Path::new(path).unwrap())
                .expect("spec")
                .fields
                .iter()
                .find(|(key, _)| key == FieldKey::Variability.as_str())
                .map(|(_, value)| value.clone())
        };

        // A relationship is uniform unless it spells `varying`, the reverse of
        // an attribute, and only the uniform case carries the field.
        let uniform = Some(vt::Value::Variability(sdf::Variability::Uniform));
        assert_eq!(variability("/Mesh.plain"), uniform);
        assert_eq!(variability("/Mesh.owned"), uniform);
        assert_eq!(variability("/Mesh.moving"), None);
        assert_eq!(variability("/Mesh.both"), None);
    }

    #[test]
    // Verifies pseudo-root parsing captures doc strings and layer metadata from the header.
    fn parse_pseudo_root() {
        let mut parser = Parser::new(
            r#"
            #usda 1.0
            (
                doc = """test string"""

                upAxis = "Y"
                metersPerUnit = 0.01
                framePrecision = 6

                defaultPrim = "World"
            )
            "#,
        );

        let pseudo_root = parser.read_pseudo_root().unwrap();

        assert!(
            pseudo_root
                .get(FieldKey::Documentation.as_str())
                .and_then(|v| v.try_as_string_ref())
                .unwrap()
                .eq("test string")
        );

        assert!(
            pseudo_root
                .get("upAxis")
                .and_then(|v| v.try_as_token_ref())
                .unwrap()
                .as_str()
                == "Y"
        );

        // `framePrecision` is an int field — it must decode to `Value::Int`,
        // not the type-blind fallback's `Value::Int64`, so `frame_precision()`
        // reads it back.
        assert_eq!(
            pseudo_root
                .get(FieldKey::FramePrecision.as_str())
                .and_then(|v| v.try_as_int_ref())
                .copied(),
            Some(6)
        );
    }

    #[test]
    // Accepts quoted dictionary keys that include namespace separators.
    fn parse_dictionary_with_quoted_namespace_keys() {
        let mut parser = Parser::new(
            r#"
#usda 1.0
(
    customLayerData = {
        dictionary renderSettings = {
            bool "rtx:raytracing:fractionalCutoutOpacity" = 1
            token "rtx:rendermode" = "PathTracing"
        }
    }
)
"#,
        );

        let pseudo_root = parser.read_pseudo_root().unwrap();
        let custom_layer_data = pseudo_root
            .get("customLayerData")
            .expect("customLayerData metadata present");
        let dict = match custom_layer_data {
            vt::Value::Dictionary(dict) => dict,
            other => panic!("customLayerData parsed as unexpected value: {other:?}"),
        };

        let render_settings = match dict.get("renderSettings") {
            Some(vt::Value::Dictionary(d)) => d,
            other => panic!("renderSettings parsed as unexpected value: {other:?}"),
        };

        assert!(render_settings.contains_key("rtx:raytracing:fractionalCutoutOpacity"));
        assert!(render_settings.contains_key("rtx:rendermode"));
    }

    #[test]
    // Ensures pseudo-root parsing preserves dictionary-valued metadata entries.
    fn parse_pseudo_root_dictionary_metadata() {
        let mut parser = Parser::new(
            r#"
#usda 1.0
(
    customLayerData = {
        dictionary cameraSettings = {
            dictionary Front = {
                double3 position = (5, 0, 0)
                double radius = 5
            }
        }
        string boundCamera = "/OmniverseKit_Persp"
    }
)
"#,
        );

        let pseudo_root = parser.read_pseudo_root().unwrap();

        let custom_layer_data = pseudo_root
            .get("customLayerData")
            .expect("customLayerData metadata present");

        let dict = match custom_layer_data {
            vt::Value::Dictionary(dict) => dict,
            other => panic!("customLayerData parsed as unexpected value: {other:?}"),
        };

        let camera_settings = dict.get("cameraSettings").expect("cameraSettings dictionary entry");
        let camera_dict = match camera_settings {
            vt::Value::Dictionary(dict) => dict,
            other => panic!("cameraSettings parsed as unexpected value: {other:?}"),
        };

        let front = camera_dict.get("Front").expect("Front entry");
        let front_dict = match front {
            vt::Value::Dictionary(dict) => dict,
            other => panic!("Front stored as unexpected value: {other:?}"),
        };

        let position = front_dict.get("position").expect("Front.position entry");
        match position {
            vt::Value::Vec3d(values) => assert_eq!(*values, gf::vec3d(5.0, 0.0, 0.0)),
            other => panic!("Front.position stored as unexpected value: {other:?}"),
        }

        let radius = front_dict.get("radius").expect("Front.radius entry");
        match radius {
            vt::Value::Double(value) => assert_eq!(*value, 5.0),
            other => panic!("Front.radius stored as unexpected value: {other:?}"),
        }

        let bound_camera = dict.get("boundCamera").expect("boundCamera entry");
        match bound_camera {
            vt::Value::String(value) => assert_eq!(value, "/OmniverseKit_Persp"),
            vt::Value::Token(value) => assert_eq!(value.as_str(), "/OmniverseKit_Persp"),
            other => panic!("boundCamera stored as unexpected value: {other:?}"),
        }
    }

    #[test]
    // Verifies parsing of expressionVariables metadata field with typed values.
    fn parse_expression_variables() {
        let mut parser = Parser::new(
            r#"
#usda 1.0
(
    expressionVariables = {
        string ASSET_PATH = "/models/characters"
        bool USE_HIGH_RES = true
        int64 LOD_LEVEL = 2
    }
)
"#,
        );

        let pseudo_root = parser.read_pseudo_root().unwrap();

        let expr_vars = pseudo_root
            .get("expressionVariables")
            .expect("expressionVariables metadata present");

        let dict = match expr_vars {
            vt::Value::Dictionary(dict) => dict,
            other => panic!("expressionVariables parsed as unexpected value: {other:?}"),
        };

        let asset_path = dict.get("ASSET_PATH").expect("ASSET_PATH entry");
        match asset_path {
            vt::Value::String(value) => assert_eq!(value, "/models/characters"),
            other => panic!("ASSET_PATH stored as unexpected value: {other:?}"),
        }

        let use_high_res = dict.get("USE_HIGH_RES").expect("USE_HIGH_RES entry");
        match use_high_res {
            vt::Value::Bool(value) => assert!(*value),
            other => panic!("USE_HIGH_RES stored as unexpected value: {other:?}"),
        }

        let lod_level = dict.get("LOD_LEVEL").expect("LOD_LEVEL entry");
        match lod_level {
            vt::Value::Int64(value) => assert_eq!(*value, 2),
            other => panic!("LOD_LEVEL stored as unexpected value: {other:?}"),
        }
    }

    #[test]
    // Verifies parsing of expressionVariables with array types.
    fn parse_expression_variables_arrays() {
        let mut parser = Parser::new(
            r#"
#usda 1.0
(
    expressionVariables = {
        string[] RENDER_PASSES = ["beauty", "shadow", "reflection"]
        int64[] FRAME_RANGE = [1, 100]
        bool[] FLAGS = [true, false, true]
    }
)
"#,
        );

        let pseudo_root = parser.read_pseudo_root().unwrap();

        let expr_vars = pseudo_root
            .get("expressionVariables")
            .expect("expressionVariables metadata present");

        let dict = match expr_vars {
            vt::Value::Dictionary(dict) => dict,
            other => panic!("expressionVariables parsed as unexpected value: {other:?}"),
        };

        let render_passes = dict
            .get("RENDER_PASSES")
            .expect("RENDER_PASSES entry")
            .try_as_string_vec_ref()
            .expect("string[] entry");
        assert_eq!(render_passes, &["beauty", "shadow", "reflection"]);

        let frame_range = dict.get("FRAME_RANGE").expect("FRAME_RANGE entry");
        match frame_range {
            vt::Value::Int64Vec(values) => assert_eq!(values, &[1, 100]),
            other => panic!("FRAME_RANGE stored as unexpected value: {other:?}"),
        }

        let flags = dict.get("FLAGS").expect("FLAGS entry");
        match flags {
            vt::Value::BoolVec(values) => assert_eq!(values, &[true, false, true]),
            other => panic!("FLAGS stored as unexpected value: {other:?}"),
        }
    }

    #[test]
    // Confirms nested prim traversal builds the expected child hierarchy.
    fn parse_nested_prims() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Xform "Forest_set"
{
    def Xform "Outskirts"
    {
        # More deeply nested groups, bottoming out at references to other assemblies and components
    }

    def Xform "Glade"
    {
        # More deeply nested groups, bottoming out at references to other assemblies and components
    }
}
            "#,
        );

        let data = parser.parse().unwrap();

        assert!(data.contains_key(&sdf::Path::abs_root()));

        let pseudo_root = data.get(&sdf::path("/").unwrap()).unwrap();
        assert_eq!(pseudo_root.ty, sdf::SpecType::PseudoRoot);
        let prim_children = pseudo_root.get("primChildren").unwrap().to_owned();
        assert_eq!(
            prim_children
                .try_as_token_vec()
                .unwrap()
                .into_iter()
                .map(String::from)
                .collect::<Vec<_>>(),
            vec![String::from("Forest_set")]
        );

        let forest_set_prim = data.get(&sdf::path("/Forest_set").unwrap()).unwrap();
        let prim_children = forest_set_prim.get("primChildren").unwrap().to_owned();
        assert_eq!(
            prim_children
                .try_as_token_vec()
                .unwrap()
                .into_iter()
                .map(String::from)
                .collect::<Vec<_>>(),
            vec![String::from("Outskirts"), String::from("Glade")]
        );

        assert!(data.contains_key(&sdf::path("/Forest_set/Outskirts").unwrap()));
        assert!(data.contains_key(&sdf::path("/Forest_set/Glade").unwrap()));
    }

    #[test]
    // Ensures attribute metadata blocks are captured on the owning spec.
    fn parse_attribute_metadata_interpolation() {
        let parser = Parser::new(
            r#"
#usda 1.0


def Mesh "M"
{
    normal3f[] normals = [(0, 0, 1)] (
        interpolation = "faceVarying"
    )
}
            "#,
        );

        let data = parser.parse().unwrap();
        let normals = data.get(&sdf::path("/M.normals").unwrap()).unwrap();

        let interpolation = normals
            .get("interpolation")
            .expect("missing interpolation metadata")
            .try_as_token_ref()
            .expect("interpolation metadata must be a token");

        assert_eq!(interpolation.as_str(), "faceVarying");
    }

    /// A metadata field a schema declares holds its value as the declared
    /// type, on a property, a prim and the layer alike: an `int` is no
    /// `int64`, a `float` no `double`, and a `double` written whole is one.
    #[test]
    fn schema_metadata_typed() {
        let parser = Parser::new(
            r#"#usda 1.0
(
    metersPerUnit = 1
    upAxis = "Y"
)

def Mesh "M"
{
    float[] primvars:w = [1] (
        elementSize = 3
        unauthoredValuesIndex = -1
        weight = 0.5
        irIsInvertible = true
        payloadAssetDependencies = []
    )
    float[] primvars:v = [1] (
        irIsInvertible = 0
        payloadAssetDependencies = [@a.usd@, @b.usd@]
        weight = 1
    )
}
"#,
        );
        let data = parser.parse().unwrap();

        let primvar = data.get(&sdf::path("/M.primvars:w").unwrap()).unwrap();
        assert_eq!(primvar.get("elementSize"), Some(&vt::Value::Int(3)));
        assert_eq!(primvar.get("unauthoredValuesIndex"), Some(&vt::Value::Int(-1)));
        assert_eq!(primvar.get("weight"), Some(&vt::Value::Float(0.5)));
        assert_eq!(primvar.get("irIsInvertible"), Some(&vt::Value::Bool(true)));
        assert_eq!(
            primvar.get("payloadAssetDependencies"),
            Some(&vt::Value::AssetPathVec(Vec::new().into()))
        );

        let other = data.get(&sdf::path("/M.primvars:v").unwrap()).unwrap();
        assert_eq!(other.get("irIsInvertible"), Some(&vt::Value::Bool(false)));
        assert_eq!(other.get("weight"), Some(&vt::Value::Float(1.0)));
        let dependencies = other.get("payloadAssetDependencies").unwrap();
        assert_eq!(dependencies.array_len(), Some(2));
        assert!(dependencies.is_asset_valued());

        let root = data.get(&sdf::Path::abs_root()).unwrap();
        assert_eq!(root.get("metersPerUnit"), Some(&vt::Value::Double(1.0)));
        assert_eq!(root.get("upAxis"), Some(&vt::Value::token("Y")));
    }

    /// A literal the declared type cannot hold fails the parse, naming the
    /// field.
    #[test]
    fn schema_metadata_mistyped() {
        for metadata in [
            "elementSize = \"three\"",
            "elementSize = 4294967296",
            "interpolation = 3",
        ] {
            let text = format!("#usda 1.0\ndef \"M\"\n{{\n    float[] x = [1] (\n        {metadata}\n    )\n}}\n");
            let error = Parser::new(&text).parse().expect_err(metadata);
            let field = metadata.split(' ').next().unwrap();
            assert!(error.to_string().contains(field), "{metadata}: {error}");
        }
    }

    #[test]
    // Verifies the parser tolerates custom/asset/connect syntax and records connection props.
    fn parse_unsanitized_attributes() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Shader "Image_Texture"
{
    custom token info:id = "UsdUVTexture"
    uniform bool doubleSided = 1
    asset inputs:file = @./texture.png@
    token outputs:surface.connect = </Image_Texture.outputs:surface>
    token outputs:surface
}
            "#,
        );

        let data = parser.parse().unwrap();
        let shader = data.get(&sdf::path("/Image_Texture").unwrap()).unwrap();

        let double_sided = data.get(&sdf::path("/Image_Texture.doubleSided").unwrap()).unwrap();
        assert!(matches!(
            double_sided.get(FieldKey::Default.as_str()),
            Some(vt::Value::Bool(true))
        ));

        let info_spec = data.get(&sdf::path("/Image_Texture.info:id").unwrap()).unwrap();
        assert!(matches!(
            info_spec.get(FieldKey::Custom.as_str()),
            Some(vt::Value::Bool(true))
        ));

        let file_spec = data.get(&sdf::path("/Image_Texture.inputs:file").unwrap()).unwrap();
        assert!(matches!(
            file_spec
                .get(FieldKey::Default.as_str()),
            Some(vt::Value::AssetPath(path)) if path == "./texture.png"
        ));

        let output_spec = data
            .get(&sdf::path("/Image_Texture.outputs:surface").unwrap())
            .expect("missing outputs:surface spec");
        assert!(matches!(
            output_spec
                .get(FieldKey::TypeName.as_str()),
            Some(vt::Value::Token(t)) if t.as_str() == "token"
        ));

        // Connection paths are stored on the same spec (not a separate `.connect` spec).
        assert!(matches!(
            output_spec
                .get(FieldKey::ConnectionPaths.as_str()),
            Some(vt::Value::PathListOp(op)) if op.explicit_items().len() == 1
        ));

        let props = shader
            .get(sdf::schema::ChildrenKey::PropertyChildren.as_str())
            .and_then(|value| match value {
                vt::Value::TokenVec(tokens) => Some(tokens.iter().map(|t| t.to_string()).collect::<Vec<String>>()),
                _ => None,
            })
            .unwrap_or_default();
        assert!(props.contains(&"info:id".to_string()));
        assert!(props.contains(&"doubleSided".to_string()));
        assert!(props.contains(&"inputs:file".to_string()));
        assert!(props.contains(&"outputs:surface".to_string()));
    }

    #[test]
    // Ensures matrix4d scalar attributes parse into row-major data.
    fn parse_matrix4d_attribute() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Xform "X" {
    matrix4d xformOp:transform = ( (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1) )
}
            "#,
        );

        let data = parser.parse().unwrap();
        let transform = data
            .get(&sdf::path("/X.xformOp:transform").unwrap())
            .expect("transform spec missing");
        let matrix = transform
            .get(FieldKey::Default.as_str())
            .expect("matrix default missing");

        match matrix {
            vt::Value::Matrix4d(m) => {
                assert_eq!(m.0.len(), 16);
                assert_eq!(m[(0, 0)], 1.0);
                assert_eq!(m[(1, 1)], 1.0);
                assert_eq!(m[(2, 2)], 1.0);
                assert_eq!(m[(3, 3)], 1.0);
            }
            other => panic!("expected gf::Mat4d, got {other:?}"),
        }
    }

    #[test]
    // Ensures matrix4d array attributes parse into contiguous row-major data.
    fn parse_matrix4d_array_attribute() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Scope "Root" {
    matrix4d[] transforms = [
        ( (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1) ),
        ( (2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2) )
    ]
}
            "#,
        );

        let data = parser.parse().unwrap();
        let transforms = data
            .get(&sdf::path("/Root.transforms").unwrap())
            .expect("transforms spec missing");
        let matrix = transforms
            .get(FieldKey::Default.as_str())
            .expect("matrix default missing");

        match matrix {
            vt::Value::Matrix4dVec(values) => {
                assert_eq!(values.len(), 2);
                assert_eq!(values[0][0], 1.0);
                assert_eq!(values[0][15], 1.0);
                assert_eq!(values[1][0], 2.0);
                assert_eq!(values[1][15], 2.0);
            }
            other => panic!("expected Matrix4dVec, got {other:?}"),
        }
    }

    #[test]
    // Every array element type decodes into its own value variant: the unsigned
    // integers carry arrays like their signed counterparts, and `string[]` stays
    // distinct from `token[]` rather than collapsing onto the interned one.
    fn parse_array_element_types() {
        let data = usda::parse(
            r#"#usda 1.0

def "Root"
{
    uint[] small = [1, 2, 4294967295]
    uint64[] big = [1000, 18446744073709551615]
    string[] names = ["a b", "c"]
    token[] ids = ["a b", "c"]
}
"#,
        )
        .expect("parses");

        let value = |name: &str| {
            data.spec(&sdf::path(format!("/Root.{name}")).unwrap())
                .expect("spec")
                .get(FieldKey::Default.as_str())
                .expect("default")
                .clone()
        };

        assert_eq!(value("small").try_as_uint_vec().expect("uint[]"), vec![1, 2, u32::MAX]);
        assert_eq!(
            value("big").try_as_uint_64_vec().expect("uint64[]"),
            vec![1000, u64::MAX]
        );
        assert_eq!(
            value("names").try_as_string_vec().expect("string[]"),
            vec!["a b".to_string(), "c".to_string()]
        );
        assert_eq!(
            value("ids").try_as_token_vec().expect("token[]"),
            vec![tf::Token::from("a b"), tf::Token::from("c")]
        );
    }

    #[test]
    // Validates output declarations and connection attributes produce specs with connection paths.
    fn parse_material_output_connections() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Material "Mat"
{
    token outputs:surface.connect = </Mat/Preview.outputs:surface>
    token outputs:surface

    def Shader "Preview"
    {
        uniform token info:id = "UsdPreviewSurface"
        token outputs:surface
    }
}
            "#,
        );

        let data = parser.parse().unwrap();
        let mat = data.get(&sdf::path("/Mat").unwrap()).unwrap();

        let props = mat
            .get(sdf::schema::ChildrenKey::PropertyChildren.as_str())
            // Clone because try_as_token_vec consumes the Value.
            .and_then(|value| value.clone().try_as_token_vec())
            .unwrap_or_default();
        assert!(props.iter().any(|t| t.as_str() == "outputs:surface"));

        let output = data
            .get(&sdf::path("/Mat.outputs:surface").unwrap())
            .expect("missing outputs:surface spec");
        assert!(matches!(
            output.get(FieldKey::TypeName.as_str()),
            Some(vt::Value::Token(t)) if t.as_str() == "token"
        ));

        // Connection paths are stored on the same spec (not a separate `.connect` spec).
        match output.get(FieldKey::ConnectionPaths.as_str()) {
            Some(vt::Value::PathListOp(op)) => {
                assert_eq!(op.explicit_items().len(), 1);
                assert_eq!(op.explicit_items()[0].as_str(), "/Mat/Preview.outputs:surface");
            }
            other => panic!("unexpected connection paths value: {other:?}"),
        }
    }

    #[test]
    // Verifies relationships are parsed with targets in the raw spec map.
    fn parse_relationship_specs() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Scope "Root"
{
    rel material:binding = </Mat>
}
            "#,
        );

        let data = parser.parse().unwrap();
        let rel_spec = data
            .get(&sdf::path("/Root.material:binding").unwrap())
            .expect("missing relationship spec");
        let targets = rel_spec
            .get(FieldKey::TargetPaths.as_str())
            .and_then(|v| v.try_as_path_list_op_ref())
            .expect("missing targets on relationship");
        assert_eq!(targets.explicit_items().len(), 1);
        assert_eq!(targets.explicit_items()[0].as_str(), "/Mat");
    }

    #[test]
    fn error_span_pseudo_root() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let fixture_path = manifest_dir.join("fixtures/invalid_pseudo_root.usda");
        let data = fs::read_to_string(&fixture_path).expect("read invalid pseudo-root fixture content");

        let error = Parser::new(&data)
            .parse()
            .expect_err("parser should fail for malformed pseudo-root");

        assert_eq!(error.line(), 4, "unexpected error line");
        assert_eq!(error.column(), 5, "unexpected error column");
        assert!(
            error.snippet().trim_start().starts_with('='),
            "snippet should hold the offending line, got: {:?}",
            error.snippet()
        );

        let message = error.to_string();
        assert!(
            message.contains("Unable to parse pseudo root"),
            "error should mention pseudo-root parse failure, got: {message}"
        );
        assert!(message.contains(" --> 4:5"), "got: {message}");
        assert!(
            message.ends_with("4 |     =\n  |     ^"),
            "caret should align with the offending token, got: {message}"
        );
    }

    #[test]
    fn error_renders_caret() {
        let error = Parser::new("#usda 1.0\ndef Scope \"A\"\n{\n    float x = =\n}\n")
            .parse()
            .expect_err("`=` is not a value");

        assert!(
            error
                .to_string()
                .ends_with("  |\n4 |     float x = =\n  |               ^"),
            "caret should sit under the offending token, got: {error}"
        );
    }

    #[test]
    fn error_chain_exposes_cause() {
        let error = Parser::new(
            "#usda 1.0
def Scope \"A\"
{
    rel r = </Bad..Path>
}
",
        )
        .parse()
        .expect_err("malformed target path");

        // The wrapper must not truncate the chain: the typed root error stays
        // reachable through `std::error::Error::source`.
        let mut link: Option<&(dyn StdError + 'static)> = Some(&error);
        let mut found = false;
        while let Some(current) = link {
            if current.downcast_ref::<sdf::PathParseError>().is_some() {
                found = true;
                break;
            }
            link = current.source();
        }
        assert!(found, "typed path error should survive the wrapper, got: {error}");
    }

    #[test]
    fn error_names_source() {
        let error = Parser::new("nope\n")
            .parse()
            .expect_err("missing magic token")
            .with_source_name("scene.usda");

        assert!(error.to_string().contains(" --> scene.usda:1:1"), "got: {error}");
    }

    #[test]
    fn error_at_eof() {
        // The prim body is never closed, so the failure lands at end of input.
        let input = "#usda 1.0\ndef Scope \"A\"\n{\n";
        let error = Parser::new(input).parse().expect_err("unterminated prim body");

        // The last line of the file, not the empty one past its final newline.
        assert_eq!(error.line(), 3);
        assert_eq!(error.snippet(), "{");
    }

    #[test]
    fn error_at_lex_failure() {
        let error = Parser::new("#usda 1.0\ndef Scope \"A\"\n{\n    float x = %\n}\n")
            .parse()
            .expect_err("`%` does not lex");

        // The location points at the invalid lexeme.
        assert_eq!(error.line(), 4);
        assert_eq!(error.column(), 15);
    }

    /// A failure whose offending token spans lines — a triple-quoted string
    /// where a scalar was expected — renders both ends of the token, so the
    /// reader sees the construct's extent rather than its opening fragment.
    #[test]
    fn error_spans_multiline_token() {
        let source = "#usda 1.0\ndef Scope \"A\"\n{\n    float x = \"\"\"a\nb\"\"\"\n}\n";
        let error = Parser::new(source).parse().expect_err("a string is not a float");
        let rendered = error.to_string();

        assert_eq!(error.line(), 4, "{rendered}");
        let lines: Vec<_> = rendered.lines().collect();
        assert!(lines.iter().any(|l| l.starts_with("4 | ")), "{rendered}");
        assert!(
            lines.iter().any(|l| l.starts_with("5 | ")),
            "the closing line is rendered: {rendered}"
        );
    }

    #[test]
    fn error_tab_alignment() {
        let error = Parser::new("#usda 1.0\ndef Scope \"A\"\n{\n\tfloat x = =\n}\n")
            .parse()
            .expect_err("`=` is not a value");

        let rendered = error.to_string();
        // The caret under the line the span opens on.
        let caret = rendered.lines().nth(4).expect("caret line");
        assert!(caret.starts_with("  | \t"), "tabs must be preserved, got: {caret:?}");
    }

    #[test]
    fn parse_crlf_line_endings() {
        // Simulate Windows line endings (\r\n) throughout the file.
        let input = "#usda 1.0\r\n(\r\n    defaultPrim = \"World\"\r\n)\r\n\r\ndef Scope \"World\"\r\n{\r\n}\r\n";
        let parser = Parser::new(input);
        let data = parser.parse().unwrap();

        let root = data.get(&sdf::Path::abs_root()).unwrap();
        assert_eq!(root.ty, sdf::SpecType::PseudoRoot);
    }

    #[test]
    // Exercises a wide set of attribute types to validate scalar/array decoding.
    fn parse_attributes() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Xform "World"
{
    bool flipNormals = true
    bool[] boolArray = [true, true, false, false, true, false]

    uchar singleChar = 128
    uchar[] chars = [128, 129, 130, 131, 132, 133, 134, 135, 136, 137]

    float2 clippingRange = (1, 10000000)
    float3 diffuseColor = (0.18, 0.18, 0.18)
    float4[] clippingPlanes = []

    int[] faceVertexCounts = [1, 2, 3, 4, 5, 6]
    point3f[] points = [(1.0, -2.0, 3.0), (3.0, 5.0, 6.0)]

    normal3f[] normals = [(0, 1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 0), (0, 0, 1), (1, 0, 0)]

    double3 xformOp:rotateXYZ = (0, 0, 0)
	double3 xformOp:scale = (1, 1, 1)
    double3 xformOp:translate = (0, 1, 0)

    uniform token[] xformOpOrder = ["xformOp:translate", "xformOp:rotateXYZ"]
}
            "#,
        );

        let data = parser.parse().unwrap();

        let world = data.get(&sdf::path("/World").unwrap()).unwrap();

        let props = world
            .get(ChildrenKey::PropertyChildren.as_str())
            .unwrap()
            .to_owned()
            .try_as_token_vec()
            .unwrap();

        assert_eq!(
            props.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
            [
                "flipNormals",
                "boolArray",
                "singleChar",
                "chars",
                "clippingRange",
                "diffuseColor",
                "clippingPlanes",
                "faceVertexCounts",
                "points",
                "normals",
                "xformOp:rotateXYZ",
                "xformOp:scale",
                "xformOp:translate",
                "xformOpOrder"
            ]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>()
        );

        let normals = data.get(&sdf::path("/World.normals").unwrap()).unwrap();
        let value = normals.get("default").unwrap();

        assert_eq!(
            value.try_as_vec_3f_vec_ref().unwrap(),
            &[
                gf::vec3f(0.0, 1.0, 0.0),
                gf::vec3f(1.0, 0.0, 0.0),
                gf::vec3f(0.0, 1.0, 0.0),
                gf::vec3f(0.0, 0.0, 1.0),
                gf::vec3f(0.0, 1.0, 0.0),
                gf::vec3f(0.0, 0.0, 1.0),
                gf::vec3f(1.0, 0.0, 0.0),
            ]
        );

        let order = data.get(&sdf::path("/World.xformOpOrder").unwrap()).unwrap();

        assert_eq!(
            order
                .get("default")
                .unwrap()
                .to_owned()
                .try_as_token_vec()
                .unwrap()
                .into_iter()
                .map(String::from)
                .collect::<Vec<_>>(),
            vec![String::from("xformOp:translate"), String::from("xformOp:rotateXYZ")]
        );
    }

    #[test]
    // Ensures pseudo-root parsing records sublayer paths and their offsets.
    fn test_parse_sublayers_in_pseudo_root() {
        let parser = Parser::new(
            r#"
#usda 1.0
(
    subLayers = [
        @./someAnimation.usd@ (offset = 10; scale = 0.5),
        @./another.usd@
    ]
)
            "#,
        );

        let data = parser.parse().unwrap();
        let pseudo_root = data.get(&sdf::Path::abs_root()).unwrap();

        let sublayers = pseudo_root
            .get(FieldKey::SubLayers.as_str())
            .unwrap()
            .clone()
            .try_as_string_vec()
            .unwrap();
        assert_eq!(
            sublayers,
            vec!["./someAnimation.usd".to_string(), "./another.usd".to_string()]
        );

        let offsets = pseudo_root
            .get(FieldKey::SubLayerOffsets.as_str())
            .unwrap()
            .clone()
            .try_as_layer_offset_vec()
            .unwrap();

        assert_eq!(offsets[0].offset, 10.0);
        assert_eq!(offsets[0].scale, 0.5);

        // Default one
        assert_eq!(offsets[1].offset, 0.0);
        assert_eq!(offsets[1].scale, 1.0);
    }

    #[test]
    // Checks prim metadata list ops for apiSchemas and the active flag.
    fn parse_prim_metadata_api_schemas() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Mesh "Mesh_001" (
    active = true
    prepend apiSchemas = ["MaterialBindingAPI"]
)
{
}
            "#,
        );

        let data = parser.parse().unwrap();
        let mesh = data.get(&sdf::path("/Mesh_001").unwrap()).unwrap();

        assert!(
            mesh.get(FieldKey::Active.as_str())
                .unwrap()
                .to_owned()
                .try_as_bool()
                .unwrap()
        );

        let api = mesh
            .get("apiSchemas")
            .unwrap()
            .to_owned()
            .try_as_token_list_op()
            .unwrap();

        assert!(api.explicit_items().is_empty());
        assert_eq!(api.prepended_items(), [tf::Token::from("MaterialBindingAPI")]);
    }

    #[test]
    // Ensures prim reference metadata is parsed with asset/prim path and default offsets.
    fn parse_prim_metadata_references() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Mesh "visual" (
    references = @./visual.usd@</visual>
)
{
}
            "#,
        );

        let data = parser.parse().unwrap();
        let mesh = data.get(&sdf::path("/visual").unwrap()).unwrap();

        let references = mesh
            .get(FieldKey::References.as_str())
            .unwrap()
            .to_owned()
            .try_as_reference_list_op()
            .unwrap();

        assert!(references.is_explicit());
        assert_eq!(references.explicit_items().len(), 1);

        let reference = &references.explicit_items()[0];
        assert_eq!(reference.asset_path, "./visual.usd");
        assert_eq!(reference.prim_path.as_str(), "/visual");
        assert_eq!(reference.layer_offset.offset, 0.0);
        assert_eq!(reference.layer_offset.scale, 1.0);
    }

    /// A relative inherits or specializes path is anchored at the prim, as a
    /// relationship target is, and an empty one is dropped.
    #[test]
    fn arc_paths_anchored() {
        let parser = Parser::new(
            "#usda 1.0\n\ndef \"A\"\n{\n    def \"B\" (\n        inherits = [<>, <../C>]\n        specializes = <D>\n    )\n    {\n    }\n}\n",
        );
        let data = parser.parse().unwrap();
        let prim = data.get(&sdf::path("/A/B").unwrap()).unwrap();
        let arcs = |field: FieldKey| {
            prim.get(field.as_str())
                .unwrap()
                .to_owned()
                .try_as_path_list_op()
                .unwrap()
        };
        assert_eq!(
            arcs(FieldKey::InheritPaths).explicit_items(),
            [sdf::path("/A/C").unwrap()]
        );
        assert_eq!(
            arcs(FieldKey::Specializes).explicit_items(),
            [sdf::path("/A/B/D").unwrap()]
        );
    }

    /// An absolute target keeps a bracketed path that climbs above the
    /// pseudo-root, as in C++ 26.08.
    #[test]
    fn climbing_bracket_kept() {
        let text = "#usda 1.0\ndef \"A\"\n{\n    rel r = </A.r[../../B].w>\n}\n";
        let paths = field(text, "/A.r", FieldKey::TargetPaths.as_str())
            .and_then(vt::Value::try_as_path_list_op)
            .expect("targets");
        assert_eq!(paths.explicit_items(), [sdf::path("/A.r[../../B].w").unwrap()]);
    }

    /// A class path in a variant climbs through the selection, one step for the
    /// variant and one for its prim, as in C++ 26.08, and is stripped of a
    /// selection it lands under, which C++ refuses.
    #[test]
    fn variant_arc_path_climbs() {
        for (inherits, expected) in [("../../../C", "/C"), ("../../D", "/A/D"), ("../D", "/A/D")] {
            let text = format!(
                r#"#usda 1.0
def "A" (
    variantSets = "v"
) {{
    variantSet "v" = {{
        "s" {{
            def "B" (
                inherits = <{inherits}>
            ) {{
            }}
        }}
    }}
}}
"#
            );
            let paths = field(&text, "/A{v=s}B", FieldKey::InheritPaths.as_str())
                .and_then(vt::Value::try_as_path_list_op)
                .expect("inherits");
            assert_eq!(paths.explicit_items(), [sdf::path(expected).unwrap()], "{inherits}");
        }
    }

    /// A target or class path that climbs above the pseudo-root refuses the
    /// file, as in C++ 26.08.
    #[test]
    fn climbing_paths_refused() {
        for (metadata, property) in [
            ("inherits = <../../B>", ""),
            ("specializes = <../../B>", ""),
            ("", "rel r = <../../B>"),
            ("", "rel r = <.q[../../B].w>"),
            ("", "delete rel r = <../../B>"),
            ("", "int x.connect = <../../B.y>"),
        ] {
            let text = format!("#usda 1.0\ndef \"A\" (\n    {metadata}\n)\n{{\n    {property}\n}}\n");
            assert!(Parser::new(&text).parse().is_err(), "{metadata}{property}");
        }
    }

    #[test]
    fn prim_metadata_inherits_merge_operators() {
        let parser = Parser::new(
            r#"
#usda 1.0

def "A" (
    prepend inherits = </Pre>
    append inherits = </Post>
)
{
}
            "#,
        );

        let data = parser.parse().unwrap();
        let prim = data.get(&sdf::path("/A").unwrap()).unwrap();
        let inherits = prim
            .get(FieldKey::InheritPaths.as_str())
            .unwrap()
            .to_owned()
            .try_as_path_list_op()
            .unwrap();

        // The second operator statement must not overwrite the first.
        assert_eq!(inherits.prepended_items(), [sdf::path("/Pre").unwrap()]);
        assert_eq!(inherits.appended_items(), [sdf::path("/Post").unwrap()]);
    }

    #[test]
    fn test_inf_value() {
        let data = r#"#usda 1.0

def "Test" {
    float value = -inf
}
"#;
        assert_eq!(
            field(data, "/Test.value", FieldKey::Default.as_str()),
            Some(vt::Value::Float(f32::NEG_INFINITY))
        );
    }

    #[test]
    fn test_customdata_parsing() {
        let data = r#"#usda 1.0

over "GLOBAL" (
    customData = {
        string libraryName = "test"
    }
)
{
}
"#;
        let parser = Parser::new(data);
        let result = parser.parse();
        assert!(result.is_ok(), "Parse failed: {:?}", result.err());
        let data = result.unwrap();
        assert_ne!(data.len(), 0);
    }

    #[test]
    fn parse_schema_issue14() {
        let data = std::fs::read_to_string("fixtures/usdPhysics_schema.usda").unwrap();
        let parser = Parser::new(&data);

        let specs = parser.parse().unwrap();

        // Basic sanity checks
        assert_ne!(specs.len(), 0, "Should have parsed some specs");

        // Check that GLOBAL prim exists and has customData
        let global_path = sdf::Path::new("/GLOBAL").unwrap();
        assert!(specs.contains_key(&global_path), "Should have /GLOBAL prim");

        let global_spec = &specs[&global_path];
        assert!(global_spec.contains("customData"), "GLOBAL should have customData");

        // Check that PhysicsScene class exists
        let physics_scene_path = sdf::Path::new("/PhysicsScene").unwrap();
        assert!(
            specs.contains_key(&physics_scene_path),
            "Should have /PhysicsScene class"
        );

        let physics_scene_spec = &specs[&physics_scene_path];
        assert!(
            physics_scene_spec.contains("customData"),
            "PhysicsScene should have customData"
        );

        // Check that attributes were parsed (e.g., physics:gravityDirection)
        let gravity_attr_path = sdf::Path::new("/PhysicsScene.physics:gravityDirection").unwrap();
        assert!(
            specs.contains_key(&gravity_attr_path),
            "Should have physics:gravityDirection attribute"
        );

        // Check that the attribute has customData in its metadata
        let gravity_spec = &specs[&gravity_attr_path];
        assert!(
            gravity_spec.contains("customData"),
            "gravity attribute should have customData"
        );

        println!("Successfully parsed {} specs", specs.len());
    }

    #[test]
    // Ensures relationship metadata is parsed correctly.
    fn parse_relationship_metadata() {
        let parser = Parser::new(
            r#"
#usda 1.0
def Xform "root" {
    def Mesh "mesh" (
        prepend apiSchemas = ["MaterialBindingAPI"]
    )
    {
        rel material:binding:physics = </root/Physics/PhysicsMaterial> (
            bindMaterialAs = "weakerThanDescendants"
        )
    }
}
"#,
        );

        let specs = parser.parse().expect("stage parsed");

        let relationship_path = sdf::Path::new("/root/mesh.material:binding:physics").expect("relationship path valid");
        let relationship_spec = specs.get(&relationship_path).expect("relationship spec present");

        let bind_material_as = relationship_spec
            .get("bindMaterialAs")
            .expect("bindMaterialAs metadata present");
        // UsdShade declares the field `token`, so that is what it stores.
        assert_eq!(
            bind_material_as
                .try_as_token_ref()
                .expect("bindMaterialAs stored as token")
                .as_str(),
            "weakerThanDescendants"
        );

        let targets = relationship_spec
            .get(FieldKey::TargetPaths.as_str())
            .expect("relationship targets present");
        let list_op = targets
            .try_as_path_list_op_ref()
            .expect("relationship targets stored as path listOp");
        assert_eq!(
            list_op
                .explicit_items()
                .first()
                .expect("relationship target present")
                .as_str(),
            "/root/Physics/PhysicsMaterial"
        );
    }

    /// An `asset` value inside `.timeSamples = { ... }` parses as an
    /// `AssetPath`, scalar and array alike. The type-blind per-time parser had
    /// no `@...@` arm, so an asset-valued sample failed to parse at all.
    #[test]
    fn parse_asset_time_samples() {
        let parser = Parser::new(
            r#"#usda 1.0
def Material "M"
{
    asset inputs:file.timeSamples = {
        0: @./a.png@,
    }
    asset[] inputs:files.timeSamples = {
        0: [@./a.png@, @./b.png@],
    }
}
"#,
        );
        let specs = parser.parse().expect("asset timeSamples parsed");

        let sample = |path: &str| {
            let value = specs
                .get(&sdf::Path::new(path).unwrap())
                .and_then(|s| s.get(FieldKey::TimeSamples.as_str()))
                .expect("timeSamples present");
            match value {
                vt::Value::TimeSamples(s) => s[0].1.clone(),
                other => panic!("expected TimeSamples, got {other:?}"),
            }
        };
        match sample("/M.inputs:file") {
            vt::Value::AssetPath(a) => assert_eq!(a.as_str(), "./a.png"),
            other => panic!("expected AssetPath, got {other:?}"),
        }
        match sample("/M.inputs:files") {
            vt::Value::AssetPathVec(v) => {
                assert_eq!(v.len(), 2);
                assert_eq!(v[1].as_str(), "./b.png");
            }
            other => panic!("expected AssetPathVec, got {other:?}"),
        }
    }

    /// Regression: per-time values inside `.timeSamples = { ... }` must be
    /// parsed under the property's declared type so typed-tuple forms
    /// (`(w, x, y, z)` for `quatf[]`, `(r, g, b)` for `float3[]`,
    /// matrix rows for `matrix4d`) round-trip into the matching
    /// `Value::QuatfVec` / `Vec3fVec` / `gf::Mat4d` variants. Pixar's
    /// `UsdSkelExamples/HumanFemale.walk.usd` is the canonical example
    /// — its rotation samples are arrays of quaternion tuples and
    /// failed with `Unsupported property metadata value token: Punctuation('(')`
    /// before the type-aware dispatch landed.
    #[test]
    fn parse_typed_tuple_time_samples() {
        let parser = Parser::new(
            r#"#usda 1.0
def Xform "Anim"
{
    quatf[] rotations.timeSamples = {
        0: [(1, 0, 0, 0), (0.7071, 0, 0.7071, 0)],
        1: [(0.7071, 0, 0.7071, 0), (0, 0, 1, 0)],
    }
    float3[] translations.timeSamples = {
        0: [(0, 0, 0), (1, 2, 3)],
    }
    matrix4d xformOp:transform.timeSamples = {
        0: ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)),
    }
}
"#,
        );
        let specs = parser.parse().expect("typed timeSamples parsed");

        let rotations = specs
            .get(&sdf::Path::new("/Anim.rotations").unwrap())
            .and_then(|s| s.get(FieldKey::TimeSamples.as_str()))
            .expect("rotations.timeSamples present");
        let samples = match rotations {
            vt::Value::TimeSamples(s) => s,
            other => panic!("expected TimeSamples, got {other:?}"),
        };
        assert_eq!(samples.len(), 2);
        match &samples[0].1 {
            vt::Value::QuatfVec(v) => {
                assert_eq!(v.len(), 2);
                assert_eq!(v[0], gf::quatf(1.0, 0.0, 0.0, 0.0));
            }
            other => panic!("expected QuatfVec for quatf[] sample, got {other:?}"),
        }

        let translations = specs
            .get(&sdf::Path::new("/Anim.translations").unwrap())
            .and_then(|s| s.get(FieldKey::TimeSamples.as_str()))
            .expect("translations.timeSamples present");
        let samples = match translations {
            vt::Value::TimeSamples(s) => s,
            other => panic!("expected TimeSamples, got {other:?}"),
        };
        match &samples[0].1 {
            vt::Value::Vec3fVec(v) => {
                assert_eq!(v.len(), 2);
                assert_eq!(v[1], gf::vec3f(1.0, 2.0, 3.0));
            }
            other => panic!("expected Vec3fVec for float3[] sample, got {other:?}"),
        }

        let xform = specs
            .get(&sdf::Path::new("/Anim.xformOp:transform").unwrap())
            .and_then(|s| s.get(FieldKey::TimeSamples.as_str()))
            .expect("xformOp:transform.timeSamples present");
        let samples = match xform {
            vt::Value::TimeSamples(s) => s,
            other => panic!("expected TimeSamples, got {other:?}"),
        };
        match &samples[0].1 {
            vt::Value::Matrix4d(m) => {
                assert_eq!(m[0], 1.0);
                assert_eq!(m[5], 1.0);
                assert_eq!(m[10], 1.0);
                assert_eq!(m[15], 1.0);
            }
            other => panic!("expected gf::Mat4d for matrix4d sample, got {other:?}"),
        }
    }

    /// Regression: per-time values authored as scalar arrays against a
    /// typed `T[]` property must land in the precise typed `Vec`
    /// variant, not the type-blind `Int64Vec` / `DoubleVec` /
    /// `StringVec` fallbacks that `types::parse_untyped_value`
    /// produces.
    #[test]
    fn parse_typed_scalar_array_time_samples() {
        let parser = Parser::new(
            r#"#usda 1.0
def Xform "Anim"
{
    int[] indices.timeSamples = {
        0: [1, 2, 3],
    }
    float[] weights.timeSamples = {
        0: [0.25, 0.5, 0.25],
    }
    token[] joints.timeSamples = {
        0: ["Root", "Hip", "Knee"],
    }
    bool[] flags.timeSamples = {
        0: [true, false, true],
    }
}
"#,
        );
        let specs = parser.parse().expect("typed scalar-array timeSamples parsed");

        let take = |path: &str| {
            let value = specs
                .get(&sdf::Path::new(path).unwrap())
                .and_then(|s| s.get(FieldKey::TimeSamples.as_str()))
                .unwrap_or_else(|| panic!("{path}.timeSamples present"));
            match value {
                vt::Value::TimeSamples(s) => s.clone(),
                other => panic!("expected TimeSamples for {path}, got {other:?}"),
            }
        };

        match &take("/Anim.indices")[0].1 {
            vt::Value::IntVec(v) => assert_eq!(v, &[1, 2, 3]),
            other => panic!("expected IntVec for int[] sample, got {other:?}"),
        }
        match &take("/Anim.weights")[0].1 {
            vt::Value::FloatVec(v) => assert_eq!(v, &[0.25, 0.5, 0.25]),
            other => panic!("expected FloatVec for float[] sample, got {other:?}"),
        }
        match &take("/Anim.joints")[0].1 {
            vt::Value::TokenVec(v) => assert_eq!(
                v.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
                ["Root", "Hip", "Knee"]
            ),
            other => panic!("expected TokenVec for token[] sample, got {other:?}"),
        }
        match &take("/Anim.flags")[0].1 {
            vt::Value::BoolVec(v) => assert_eq!(v, &[true, false, true]),
            other => panic!("expected BoolVec for bool[] sample, got {other:?}"),
        }
    }

    /// One field of one parsed spec.
    fn field(text: &str, path: &str, key: &str) -> Option<vt::Value> {
        let specs = Parser::new(text).parse().expect("parses");
        specs
            .get(&sdf::Path::new(path).unwrap())
            .and_then(|s| s.get(key))
            .cloned()
    }

    /// The rendered error of a rejected layer.
    fn parse_error(text: &str) -> String {
        format!("{:#}", Parser::new(text).parse().expect_err("rejected"))
    }

    #[test]
    fn legacy_color_parses() {
        let text = "#usda 1.0\ndef \"P\" {\n    Color c = (1, 2, 3)\n    Vec3f v = (1, 2, 3)\n}\n";
        assert_eq!(
            field(text, "/P.c", FieldKey::Default.as_str()),
            Some(vt::Value::vec3d(1.0, 2.0, 3.0))
        );
        assert_eq!(
            field(text, "/P.c", FieldKey::TypeName.as_str()),
            Some(vt::Value::token("Color"))
        );
        assert_eq!(
            field(text, "/P.v", FieldKey::Default.as_str()),
            Some(vt::Value::vec3f(1.0, 2.0, 3.0))
        );
    }

    #[test]
    fn opaque_no_value() {
        let text = "#usda 1.0\ndef \"P\" {\n    opaque o\n    group g\n    opaque blocked = None\n}\n";
        assert_eq!(
            field(text, "/P.o", FieldKey::TypeName.as_str()),
            Some(vt::Value::token("opaque"))
        );
        assert_eq!(field(text, "/P.o", FieldKey::Default.as_str()), None);
        assert_eq!(
            field(text, "/P.g", FieldKey::TypeName.as_str()),
            Some(vt::Value::token("group"))
        );
        // A block is the one value an opaque attribute takes.
        assert_eq!(
            field(text, "/P.blocked", FieldKey::Default.as_str()),
            Some(vt::Value::ValueBlock)
        );
    }

    #[test]
    fn opaque_value_rejected() {
        assert!(parse_error("#usda 1.0\ndef \"P\" {\n    opaque o = 1\n}\n").contains("opaque"));
    }

    #[test]
    fn array_given_scalar() {
        assert!(parse_error("#usda 1.0\ndef \"P\" {\n    int[] x = 3\n}\n").contains("array type"));
    }

    #[test]
    fn tuple_arity_rejected() {
        let text = "#usda 1.0\ndef \"P\" {\n    double4 zero = (0.0, 0.0, 0.0)\n}\n";
        assert!(parse_error(text).contains("too few"));
    }

    #[test]
    fn matrix_list_rejected() {
        let text =
            "#usda 1.0\ndef \"P\" {\n    matrix4d m = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]\n}\n";
        assert!(parse_error(text).contains("tuple type"));
    }

    #[test]
    fn scalar_coerces() {
        let text = "#usda 1.0\ndef \"P\" {\n    float f = 4\n    double d = 4\n    half h = 4\n}\n";
        assert_eq!(
            field(text, "/P.f", FieldKey::Default.as_str()),
            Some(vt::Value::Float(4.0))
        );
        assert_eq!(
            field(text, "/P.d", FieldKey::Default.as_str()),
            Some(vt::Value::Double(4.0))
        );
        assert_eq!(
            field(text, "/P.h", FieldKey::Default.as_str()),
            Some(vt::Value::Half(gf::f16::from_f32(4.0)))
        );
    }

    /// A type the table does not know has no shape to read a literal by, so
    /// the literal is kept as it was written and the layer still loads — the
    /// layers C++ accepts, we accept (C++ `Sdf_ParserValueContext`).
    #[test]
    fn unregistered_records_literal() {
        for literal in [
            "7",
            "(1, 2, 3)",
            "[1, 2]",
            "[(1, 2), (3, 4)]",
            "\"a]b\"",
            "@a/b.usd@",
            "</P>",
        ] {
            let text = format!("#usda 1.0\ndef \"P\" {{\n    custom myType x = {literal}\n}}\n");
            assert_eq!(
                field(&text, "/P.x", FieldKey::Default.as_str()),
                Some(vt::Value::UnregisteredValue(literal.to_owned())),
                "{literal}"
            );
        }
    }

    /// `None` is a value block whatever the type, so an unregistered one does
    /// not record the word.
    #[test]
    fn unregistered_none_blocks() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom myType x = None\n}\n";
        assert_eq!(
            field(text, "/P.x", FieldKey::Default.as_str()),
            Some(vt::Value::ValueBlock)
        );
    }

    /// The literal ends where the value does: what follows it is the
    /// attribute's metadata, not part of what was recorded.
    #[test]
    fn literal_stops_at_value() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom myType x = 7 (\n        doc = \"note\"\n    )\n}\n";
        assert_eq!(
            field(text, "/P.x", FieldKey::Default.as_str()),
            Some(vt::Value::UnregisteredValue("7".to_owned()))
        );
        assert_eq!(
            field(text, "/P.x", FieldKey::Documentation.as_str()),
            Some(vt::Value::String("note".to_owned()))
        );
    }

    /// A sign and the word it signs lex as two tokens, so a recorded literal
    /// has to take both or it stops halfway through the value.
    #[test]
    fn literal_records_signed_inf() {
        for literal in ["-inf", "inf", "-1.5", "(-inf, inf)"] {
            let text = format!("#usda 1.0\ndef \"P\" {{\n    custom myType x = {literal}\n}}\n");
            assert_eq!(
                field(&text, "/P.x", FieldKey::Default.as_str()),
                Some(vt::Value::UnregisteredValue(literal.to_owned())),
                "{literal}"
            );
        }

        let metadata = "#usda 1.0\ndef \"P\" (\n    madeUpField = -inf\n)\n{\n}\n";
        assert_eq!(
            field(metadata, "/P", "madeUpField"),
            Some(vt::Value::UnregisteredValue("-inf".to_owned()))
        );
    }

    /// A comment sits between tokens, so it lands inside the recorded text
    /// and the literal still re-parses as what it was.
    #[test]
    fn literal_keeps_comments() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom myType x = [1, # note\n        2]\n}\n";
        assert_eq!(
            field(text, "/P.x", FieldKey::Default.as_str()),
            Some(vt::Value::UnregisteredValue("[1, # note\n        2]".to_owned()))
        );
    }

    /// Every sample of an unregistered type records its own literal; the map
    /// around them is read as a map like any other.
    #[test]
    fn unregistered_time_samples() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom myType x.timeSamples = {\n        1: (2, 3),\n        2: None,\n    }\n}\n";
        let samples = field(text, "/P.x", FieldKey::TimeSamples.as_str())
            .expect("samples")
            .try_as_time_samples()
            .expect("a sample map");
        assert_eq!(
            samples,
            vec![
                (1.0, vt::Value::UnregisteredValue("(2, 3)".to_owned())),
                (2.0, vt::Value::ValueBlock),
            ]
        );
    }

    /// An unbalanced value is a parse error rather than a literal that eats
    /// the rest of the file.
    #[test]
    fn unbalanced_value_rejected() {
        assert!(!parse_error("#usda 1.0\ndef \"P\" {\n    custom myType x = [1, 2\n}\n").is_empty());
    }

    #[test]
    fn unregistered_declaration() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom double3d[] baz\n}\n";
        assert_eq!(
            field(text, "/P.baz", FieldKey::TypeName.as_str()),
            Some(vt::Value::token("double3d[]"))
        );
        assert_eq!(
            field(text, "/P.baz", FieldKey::Custom.as_str()),
            Some(vt::Value::Bool(true))
        );
    }

    #[test]
    fn vector_scalar_sample_rejected() {
        let text = "#usda 1.0\ndef \"P\" {\n    vector3f v.timeSamples = {\n        3: 5.67,\n    }\n}\n";
        assert!(parse_error(text).contains("vector3f"));
    }

    #[test]
    fn unsorted_samples_sorted() {
        let text = "#usda 1.0\ndef \"P\" {\n    double x.timeSamples = { 10: 1, 0: 2, 10: 5 }\n}\n";
        let samples = field(text, "/P.x", FieldKey::TimeSamples.as_str())
            .expect("samples")
            .try_as_time_samples()
            .expect("a sample map");
        assert_eq!(
            samples,
            vec![(0.0, vt::Value::Double(2.0)), (10.0, vt::Value::Double(5.0))],
            "sorted, and the last value of a repeated time wins"
        );
    }

    #[test]
    fn scalar_samples_typed() {
        let text = "#usda 1.0\ndef \"P\" {\n    float f.timeSamples = { 1: 4, 2: None }\n    token t.timeSamples = { 1: \"on\" }\n    int[] i.timeSamples = { 1: [3] }\n}\n";
        let samples = |path: &str| {
            field(text, path, FieldKey::TimeSamples.as_str())
                .expect("samples")
                .try_as_time_samples()
                .expect("a sample map")
        };
        assert_eq!(
            samples("/P.f"),
            vec![(1.0, vt::Value::Float(4.0)), (2.0, vt::Value::ValueBlock)]
        );
        assert_eq!(samples("/P.t"), vec![(1.0, vt::Value::token("on"))]);
        assert_eq!(samples("/P.i"), vec![(1.0, vt::Value::IntVec(vec![3].into()))]);
        assert!(parse_error("#usda 1.0\ndef \"P\" {\n    int[] i.timeSamples = { 1: 3 }\n}\n").contains("array type"));
    }

    #[test]
    fn connect_none() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom uniform vector3f a.connect = None\n}\n";
        let op = field(text, "/P.a", FieldKey::ConnectionPaths.as_str())
            .expect("connectionPaths authored")
            .try_as_path_list_op()
            .expect("a path list op");
        assert!(op.is_explicit() && op.explicit_items().is_empty());
        assert_eq!(
            field(text, "/P.a", FieldKey::TypeName.as_str()),
            Some(vt::Value::token("vector3f"))
        );
        assert_eq!(
            field(text, "/P.a", FieldKey::Custom.as_str()),
            Some(vt::Value::Bool(true))
        );
        assert_eq!(
            field(text, "/P.a", FieldKey::Variability.as_str()),
            Some(vt::Value::Variability(sdf::Variability::Uniform))
        );
    }

    #[test]
    fn delete_connect() {
        let text =
            "#usda 1.0\ndef \"P\" {\n    color4f a.connect = [</x>, </y>]\n    delete color4f a.connect = None\n}\n";
        assert!(matches!(
            field(text, "/P.a", FieldKey::ConnectionPaths.as_str()),
            Some(vt::Value::PathListOp(_))
        ));
        assert_eq!(
            field(text, "/P.a", FieldKey::TypeName.as_str()),
            Some(vt::Value::token("color4f"))
        );
    }

    #[test]
    fn default_none_block() {
        let text = "#usda 1.0\ndef \"P\" {\n    float a = None\n    float[] b = None\n}\n";
        assert_eq!(
            field(text, "/P.a", FieldKey::Default.as_str()),
            Some(vt::Value::ValueBlock)
        );
        assert_eq!(
            field(text, "/P.b", FieldKey::Default.as_str()),
            Some(vt::Value::ValueBlock)
        );
    }

    /// A composition-arc target path containing a variant selection is rejected
    /// at parse time, mirroring C++ `Sdf_TextFileFormatParser`. The selection
    /// may sit anywhere in the path, not only as the final element.
    #[test]
    fn arc_path_variant_selection_rejected() {
        let arc = |meta: &str| {
            let text = format!("#usda 1.0\ndef \"A\" (\n{meta}\n)\n{{\n}}\n");
            Parser::new(&text).parse()
        };
        assert!(arc("    inherits = </Class{vset=sel}_class>").is_err(), "inherit");
        assert!(arc("    specializes = </Base{vset=sel}Sub>").is_err(), "specializes");
        assert!(
            arc("    references = @./r.usd@</Group{v=x}Model>").is_err(),
            "reference"
        );
        assert!(arc("    payload = @./p.usd@</Group{v=x}Model>").is_err(), "payload");
        assert!(
            arc("    relocates = { </A{v=x}B>: </A/C> }").is_err(),
            "relocate source"
        );
        assert!(
            arc("    relocates = { </A/B>: </A{v=x}C> }").is_err(),
            "relocate target"
        );
    }

    /// Valid arc paths without variant selections still parse, and a variant
    /// selection in a `variants` opinion (which is not a path) is unaffected.
    #[test]
    fn arc_path_without_variant_selection_ok() {
        let text = "#usda 1.0\ndef \"A\" (\n    inherits = </Class>\n    references = @./r.usd@</Model>\n    variants = { string v = \"x\" }\n)\n{\n}\n";
        assert!(Parser::new(text).parse().is_ok());
    }

    /// Layer-level `reorder rootPrims` sets `primOrder` on the pseudo-root,
    /// the same field `reorder nameChildren` uses inside a prim body.
    #[test]
    fn reorder_root_prims() {
        let text = "#usda 1.0\nreorder rootPrims = [\"B\", \"A\"]\ndef \"A\" {}\ndef \"B\" {}\n";
        let data = Parser::new(text).parse().expect("reorder rootPrims parses");
        let order = data
            .get(&sdf::Path::abs_root())
            .unwrap()
            .get(FieldKey::PrimOrder.as_str())
            .expect("primOrder on pseudo-root")
            .clone()
            .try_as_token_vec()
            .expect("primOrder is a token vec");
        assert_eq!(
            order.into_iter().map(String::from).collect::<Vec<_>>(),
            vec!["B".to_string(), "A".to_string()]
        );
    }

    /// Array type with space between type name and `[]` parses correctly in a full attribute.
    #[test]
    fn parse_attribute_array_type_with_space() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Scope "Root" {
    int [] myList = [5, 6, 7]
}
"#,
        );
        let data = parser.parse().unwrap();
        let path = sdf::path("/Root").unwrap().append_property("myList").unwrap();
        let spec = data.get(&path).expect("myList spec not found");
        assert_eq!(
            spec.get(FieldKey::TypeName.as_str()),
            Some(&vt::Value::Token("int[]".into()))
        );
        assert_eq!(spec.get("default"), Some(&vt::Value::IntVec(vec![5, 6, 7].into())));
    }

    /// `over` with a type name should parse the type and prim name.
    #[test]
    fn parse_over_with_type_name() {
        let parser = Parser::new(
            r#"
#usda 1.0

over MfScope "TestOver"
{
}
"#,
        );
        let data = parser.parse().unwrap();
        let path = sdf::path("/TestOver").unwrap();
        let spec = data.get(&path).expect("TestOver not found");
        assert_eq!(
            spec.get(FieldKey::Specifier.as_str()),
            Some(&vt::Value::Specifier(sdf::Specifier::Over))
        );
        assert_eq!(
            spec.get(FieldKey::TypeName.as_str()),
            Some(&vt::Value::Token("MfScope".into()))
        );
    }

    /// `timecode` / `timecode[]` attributes parse to `Value::TimeCode(Vec)`.
    #[test]
    fn parse_timecode_attribute() {
        let parser = Parser::new(
            r#"#usda 1.0
def "P" {
    uniform timecode startTime = 24
    timecode[] beats = [0, 12, 24]
}
"#,
        );
        let data = parser.parse().unwrap();
        assert_eq!(
            data.get(&sdf::path("/P.startTime").unwrap()).unwrap().get("default"),
            Some(&vt::Value::TimeCode(sdf::TimeCode(24.0))),
        );
        assert_eq!(
            data.get(&sdf::path("/P.beats").unwrap()).unwrap().get("default"),
            Some(&vt::Value::TimeCodeVec(
                vec![sdf::TimeCode(0.0), sdf::TimeCode(12.0), sdf::TimeCode(24.0)].into()
            )),
        );
    }

    /// Scalar `timecode` time samples resolve to `Value::TimeCode` per
    /// sample rather than the type-blind path's `Int64` / `Double`.
    #[test]
    fn parse_timecode_time_samples() {
        let parser = Parser::new(
            r#"#usda 1.0
def "P" {
    timecode cue.timeSamples = {
        0: 24,
        1: 48.5,
    }
}
"#,
        );
        let data = parser.parse().unwrap();
        let cue = data
            .get(&sdf::path("/P.cue").unwrap())
            .unwrap()
            .get(sdf::FieldKey::TimeSamples.as_str())
            .expect("cue.timeSamples present");
        let samples = cue.try_as_time_samples_ref().expect("TimeSamples");
        assert_eq!(samples[0].1, vt::Value::TimeCode(sdf::TimeCode(24.0)));
        assert_eq!(samples[1].1, vt::Value::TimeCode(sdf::TimeCode(48.5)));
    }

    /// Prim metadata `displayName` should be parsed as a string.
    #[test]
    fn parse_prim_display_name() {
        let parser = Parser::new(
            r#"
#usda 1.0

def Scope "Root" (
    displayName = "My Root"
)
{
}
"#,
        );
        let data = parser.parse().unwrap();
        let path = sdf::path("/Root").unwrap();
        let spec = data.get(&path).unwrap();
        assert_eq!(spec.get("displayName"), Some(&vt::Value::String("My Root".into())));
    }

    /// Variant-set names are strings, which is what upstream registers the
    /// field as and what the crate format carries.
    #[test]
    fn variant_sets_are_strings() {
        let text = "#usda 1.0
def \"P\" (
    prepend variantSets = \"v\"
)
{
}
";
        let names = field(text, "/P", FieldKey::VariantSetNames.as_str())
            .expect("variantSets")
            .try_as_string_list_op()
            .expect("a string list op");
        assert_eq!(names.prepended_items(), ["v".to_owned()]);
    }

    /// A display unit is written by name, and one no category uses is
    /// rejected where it was written rather than carried.
    #[test]
    fn display_unit_parses() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom double a = 1 (\n        displayUnit = mm\n    )\n}\n";
        assert_eq!(
            field(text, "/P.a", FieldKey::DisplayUnit.as_str()),
            Some(vt::Value::token("mm"))
        );

        let bad = "#usda 1.0\ndef \"P\" {\n    custom double a = 1 (\n        displayUnit = furlong\n    )\n}\n";
        assert!(parse_error(bad).contains("not a valid display unit"));
    }

    /// Metadata no schema declares - DCC hints and the like - loads, and
    /// keeps the text it was authored with so it survives being saved again.
    #[test]
    fn unknown_prim_metadata_recorded() {
        let text = r#"#usda 1.0

def Xform "Root" (
    hide_in_stage_window = false
    custom_label = "hi"
    custom_rank = 5
)
{
}
"#;
        for (name, literal) in [
            ("hide_in_stage_window", "false"),
            ("custom_label", "\"hi\""),
            ("custom_rank", "5"),
        ] {
            assert_eq!(
                field(text, "/Root", name),
                Some(vt::Value::UnregisteredValue(literal.to_owned())),
                "{name}"
            );
        }
    }

    /// Nothing types the literal, so nothing normalizes it either: `1.50`
    /// comes back as it was written, not as `1.5`.
    #[test]
    fn unknown_metadata_keeps_spelling() {
        let text = "#usda 1.0\ndef \"P\" (\n    madeUpField = 1.50\n)\n{\n}\n";
        assert_eq!(
            field(text, "/P", "madeUpField"),
            Some(vt::Value::UnregisteredValue("1.50".to_owned()))
        );
    }

    /// A registered field none of the productions above claims still parses
    /// into a value; only unregistered ones turn opaque.
    #[test]
    fn registered_metadata_stays_typed() {
        let text = "#usda 1.0\ndef \"P\" (\n    hidden = true\n)\n{\n}\n";
        assert_eq!(field(text, "/P", "hidden"), Some(vt::Value::Bool(true)));
    }

    /// A field its schema declares as a list op reads as one, each operation
    /// in its own bucket, and an assignment as the explicit list.
    #[test]
    fn schema_list_op_metadata() {
        let text = "#usda 1.0
def \"P\" (
    delete inactiveIds = [4, -1]
    append inactiveIds = 7
)
{
}
                    def \"Q\" (
    inactiveIds = [1, 2]
)
{
}
def \"R\" (
    inactiveIds = None
)
{
}
";
        let edited = sdf::Int64ListOp::deleted([4, -1]).with(sdf::ListOpType::Appended, [7]);
        assert_eq!(field(text, "/P", "inactiveIds"), Some(vt::Value::Int64ListOp(edited)));
        assert_eq!(
            field(text, "/Q", "inactiveIds"),
            Some(vt::Value::Int64ListOp(sdf::ListOp::explicit([1, 2])))
        );
        assert_eq!(
            field(text, "/R", "inactiveIds"),
            Some(vt::Value::Int64ListOp(sdf::ListOp::explicit([])))
        );
    }

    /// A schema list op survives write → re-parse with each operation still
    /// its own statement.
    #[test]
    fn schema_list_op_roundtrip() {
        let source = "#usda 1.0
def \"P\" (
    delete inactiveIds = [4, -1]
    append inactiveIds = [7, 9]
)
{
}
def \"Q\" (
    inactiveIds = [1, 2]
)
{
}
";
        let data = usda::parse(source).expect("parses");
        let text = usda::TextWriter::write_to_string(&data as &dyn sdf::AbstractData).expect("writes");
        assert!(text.contains("delete inactiveIds = [4, -1]"), "{text}");
        assert!(text.contains("append inactiveIds = [7, 9]"), "{text}");

        for path in ["/P", "/Q"] {
            let authored = field(source, path, "inactiveIds");
            assert!(authored.as_ref().is_some_and(vt::Value::is_int_64_list_op), "{path}");
            assert_eq!(field(&text, path, "inactiveIds"), authored, "{path}");
        }
    }

    /// Layer metadata reads a list-op field as prim metadata does, and
    /// records an operation on a field no schema declares.
    #[test]
    fn layer_list_op_metadata() {
        let text = "#usda 1.0
(
    delete inactiveIds = [4]
    append inactiveIds = 7
    prepend made_up = [1, 2]
)
";
        let edited = sdf::Int64ListOp::deleted([4]).with(sdf::ListOpType::Appended, [7]);
        assert_eq!(field(text, "/", "inactiveIds"), Some(vt::Value::Int64ListOp(edited)));
        assert_eq!(
            field(text, "/", "made_up"),
            Some(vt::Value::UnregisteredValueListOp(sdf::ListOp::prepended([
                "1, 2".to_owned()
            ])))
        );

        for rejected in ["append upAxis = \"Y\"", "delete \"a comment\"", "add subLayers = []"] {
            let error = parse_error(&format!("#usda 1.0\n(\n    {rejected}\n)\n"));
            assert!(error.contains("list op"), "{rejected}: {error}");
        }
    }

    /// An operation stores the whole body as one recorded item, brackets
    /// stripped, since the writer puts them back around it.
    #[test]
    fn unknown_metadata_list_ops() {
        let text = "#usda 1.0\ndef \"P\" (\n    prepend madeUpList = [1, 2]\n    delete madeUpList = 3\n)\n{\n}\n";
        let expected =
            sdf::ListOp::<String>::prepended(["1, 2".to_owned()]).with(sdf::ListOpType::Deleted, ["3".to_owned()]);
        assert_eq!(
            field(text, "/P", "madeUpList"),
            Some(vt::Value::UnregisteredValueListOp(expected))
        );
    }

    /// An operation replaces its own items rather than adding to them, so the
    /// last statement of a kind is the one that stands.
    #[test]
    fn repeated_prepend_replaces() {
        let text = "#usda 1.0\ndef \"P\" (\n    prepend madeUpList = [1]\n    prepend madeUpList = [2]\n)\n{\n}\n";
        let expected = sdf::ListOp::<String>::prepended(vec!["2".to_owned()]);
        assert_eq!(
            field(text, "/P", "madeUpList"),
            Some(vt::Value::UnregisteredValueListOp(expected))
        );
    }

    /// An assignment carries no operation keyword, so its list-op status is
    /// unknown and it replaces whatever was stored.
    #[test]
    fn list_op_then_assignment() {
        let text = "#usda 1.0\ndef \"P\" (\n    prepend madeUpList = [1]\n    madeUpList = 2\n)\n{\n}\n";
        assert_eq!(
            field(text, "/P", "madeUpList"),
            Some(vt::Value::UnregisteredValue("2".to_owned()))
        );
    }

    /// The other order drops the operation: only a hand edit writes one
    /// against a field already holding a plain value, and the first value
    /// stands.
    #[test]
    fn assignment_then_list_op() {
        let text = "#usda 1.0\ndef \"P\" (\n    madeUpList = 2\n    prepend madeUpList = [1]\n)\n{\n}\n";
        assert_eq!(
            field(text, "/P", "madeUpList"),
            Some(vt::Value::UnregisteredValue("2".to_owned()))
        );
    }

    /// `None` records no items at all, while `[]` records one item holding an
    /// empty body - two different stored values that spell themselves back.
    #[test]
    fn none_vs_empty_list() {
        let none = "#usda 1.0\ndef \"P\" (\n    prepend madeUpList = None\n)\n{\n}\n";
        assert_eq!(
            field(none, "/P", "madeUpList"),
            Some(vt::Value::UnregisteredValueListOp(sdf::ListOp::default()))
        );

        let empty = "#usda 1.0\ndef \"P\" (\n    prepend madeUpList = []\n)\n{\n}\n";
        let expected = sdf::ListOp::<String>::prepended(vec![String::new()]);
        assert_eq!(
            field(empty, "/P", "madeUpList"),
            Some(vt::Value::UnregisteredValueListOp(expected))
        );
    }

    /// A dictionary entry names its own type, and nothing in a dictionary can
    /// hold a literal whose type went unrecorded, so an unknown one is
    /// refused rather than written back out as something else.
    #[test]
    fn dict_entry_type_rejected() {
        let text = "#usda 1.0\ndef \"P\" (\n    madeUpDict = {\n        myType a = (1, 2)\n    }\n)\n{\n}\n";
        assert!(parse_error(text).contains("Unrecognized value typename"));
    }

    /// A dictionary spells the type of every entry, so it survives as one and
    /// only the field around it is unregistered.
    #[test]
    fn unknown_dictionary_wrapped() {
        let text = "#usda 1.0\ndef \"P\" (\n    madeUpDict = {\n        int a = 1\n    }\n)\n{\n}\n";
        let entries = field(text, "/P", "madeUpDict")
            .expect("a value")
            .try_as_unregistered_dictionary()
            .expect("a wrapped dictionary");
        assert_eq!(entries["a"], vt::Value::Int(1));
    }

    /// Property metadata follows the same rule as a prim's.
    #[test]
    fn unknown_property_metadata() {
        let text = "#usda 1.0\ndef \"P\" {\n    custom int x = 1 (\n        madeUpField = 2\n    )\n}\n";
        assert_eq!(
            field(text, "/P.x", "madeUpField"),
            Some(vt::Value::UnregisteredValue("2".to_owned()))
        );
    }

    /// So does a layer's.
    #[test]
    fn unknown_layer_metadata() {
        let text = "#usda 1.0\n(\n    madeUpField = 2\n)\n";
        assert_eq!(
            field(text, "/", "madeUpField"),
            Some(vt::Value::UnregisteredValue("2".to_owned()))
        );
    }

    #[test]
    fn parse_prim_display_name_utf8() {
        let input = "#usda 1.0\ndef Scope \"R\" (\n    displayName = \"\u{1F680}\"\n)\n{\n}\n";
        let parser = Parser::new(input);
        let data = parser.parse().unwrap();
        let spec = data.get(&sdf::path("/R").unwrap()).unwrap();
        assert_eq!(spec.get("displayName"), Some(&vt::Value::String("\u{1F680}".into())));
    }

    /// The spline authored on `/p.x` of `text`.
    fn spline_of(text: &str) -> ts::Spline {
        let data = Parser::new(text).parse().expect("a layer that parses");
        data.get(&sdf::path("/p.x").unwrap())
            .and_then(|spec| spec.get(FieldKey::Spline.as_str()))
            .and_then(|value| value.try_as_spline_ref())
            .expect("a spline on /p.x")
            .clone()
    }

    #[test]
    fn parse_spline_empty() {
        let spline = spline_of("#usda 1.0\ndef \"p\" { float x.spline = {} }\n");
        assert_eq!(spline, ts::Spline::new(ts::ValueType::Float));
        assert_eq!(spline.pre_extrapolation(), ts::Extrapolation::Held);
    }

    /// A tangent is a width and a slope. A Hermite tangent is written as its
    /// slope alone, and its width follows from the segment it faces.
    #[test]
    fn parse_spline_knot_with_tangents() {
        let spline = spline_of(
            r#"#usda 1.0
def "p" {
    float x.spline = {
        bezier,
        10 : 5.0 ; pre (1.0, 2.0) ; post curve (3.0, 4.0, autoEase),
        20 : 6 ; pre (0.5, 1, custom) ; post none
    }
}
"#,
        );
        assert_eq!(spline.value_type(), ts::ValueType::Float);
        let [first, second] = spline.knots() else {
            panic!("two knots")
        };
        assert_eq!((first.time, first.value), (10.0, 5.0));
        assert_eq!(first.pre_tangent, ts::Tangent::new(1.0, 2.0));
        assert_eq!(first.next_interp, ts::InterpMode::Curve);
        // The algorithm owns the tangent: flat, and a third of the segment.
        assert_eq!(first.post_tangent.algorithm, ts::TangentAlgorithm::AutoEase);
        assert_eq!((first.post_tangent.width, first.post_tangent.slope), (10.0 / 3.0, 0.0));
        assert_eq!(second.pre_tangent.algorithm, ts::TangentAlgorithm::Custom);
        assert_eq!(second.next_interp, ts::InterpMode::ValueBlock);

        let hermite = spline_of(
            "#usda 1.0\ndef \"p\" { double x.spline = { hermite, 1: 8; pre (0); post curve (4), 7: 20; pre (2) } }\n",
        );
        assert_eq!(hermite.curve_type(), ts::CurveType::Hermite);
        let [first, second] = hermite.knots() else {
            panic!("two knots")
        };
        assert_eq!(first.post_tangent, ts::Tangent::new(2.0, 4.0));
        assert_eq!(second.pre_tangent, ts::Tangent::new(2.0, 2.0));
    }

    #[test]
    fn parse_spline_extrapolation_and_loop() {
        let spline = spline_of(
            r#"#usda 1.0
def "p" {
    double x.spline = {
        pre: sloped (2.5),
        post : loop reset,
        loop: (1.0, 10.0, 0, 3, 0.5),
        5 : 1.0 & 9.0
    }
}
"#,
        );
        assert_eq!(spline.pre_extrapolation(), ts::Extrapolation::Sloped(2.5));
        assert_eq!(spline.post_extrapolation(), ts::Extrapolation::LoopReset);
        assert_eq!(
            spline.loop_params(),
            ts::LoopParams {
                proto_start: 1.0,
                proto_end: 10.0,
                num_pre_loops: 0,
                num_post_loops: 3,
                value_offset: 0.5,
            }
        );
        // `5 : 1.0 & 9.0`: the pre-value is 1.0, the value 9.0.
        let knot = &spline.knots()[0];
        assert_eq!((knot.pre_value, knot.value), (Some(1.0), 9.0));
    }

    /// A `timecode` attribute's spline holds doubles that are times, and a
    /// type with no spline form is refused.
    #[test]
    fn parse_spline_value_types() {
        let timed = spline_of("#usda 1.0\ndef \"p\" { timecode x.spline = { 1: 2 } }\n");
        assert!(timed.is_time_valued());
        assert_eq!(timed.value_type(), ts::ValueType::Double);

        let half = spline_of("#usda 1.0\ndef \"p\" { half x.spline = { 1: 0.1 } }\n");
        assert_eq!(half.knots()[0].value, gf::f16::from_f64(0.1).to_f64());

        let error = Parser::new("#usda 1.0\ndef \"p\" { int x.spline = { 1: 2 } }\n")
            .parse()
            .expect_err("no spline of ints");
        assert!(error.to_string().contains("cannot hold a spline"), "{error}");
        // Nor a spline of doubles on an attribute declared an int, whichever
        // statement comes first.
        for body in [
            "int x = 2\n    double x.spline = { 1: 2 }",
            "double x.spline = { 1: 2 }\n    int x = 2",
            "double x.spline = { 1: 2 }\n    int x",
        ] {
            Parser::new(&format!("#usda 1.0\ndef \"p\" {{\n    {body}\n}}\n"))
                .parse()
                .expect_err("a spline the declaration does not take");
        }

        // The colon of an extrapolation may touch the mode it introduces.
        let compact = spline_of("#usda 1.0\ndef \"p\" { double x.spline = { pre:linear, post:sloped(2), 1: 2 } }\n");
        assert_eq!(compact.pre_extrapolation(), ts::Extrapolation::Linear);
        assert_eq!(compact.post_extrapolation(), ts::Extrapolation::Sloped(2.0));
        let looping = spline_of("#usda 1.0\ndef \"p\" { double x.spline = { post:loop reset, 1: 2 } }\n");
        assert_eq!(looping.post_extrapolation(), ts::Extrapolation::LoopReset);
    }

    /// What C++ drops on read is dropped here: the later of two knots at one
    /// time, a negative tangent width, and a value the type cannot hold.
    #[test]
    fn parse_spline_dropped_input() {
        let spline = spline_of(
            "#usda 1.0\ndef \"p\" { float x.spline = { 1: 2; pre (-3, 4), 1: 5, 2: 1 & 1e40; post linear } }\n",
        );
        let [first, second] = spline.knots() else {
            panic!("two knots")
        };
        assert_eq!(first.value, 2.0);
        assert_eq!(first.pre_tangent, ts::Tangent::new(0.0, 4.0));
        assert_eq!((second.pre_value, second.value), (Some(1.0), 0.0));

        // A second tangent number may be spelled `inf`, and is dropped too.
        let infinite = spline_of("#usda 1.0\ndef \"p\" { double x.spline = { 1: 2; pre (0.5, inf) } }\n");
        assert_eq!(infinite.knots()[0].pre_tangent, ts::Tangent::new(0.5, 0.0));

        // The first of two knots at one time is kept wherever the second is.
        let unordered = spline_of("#usda 1.0\ndef \"p\" { double x.spline = { 2: 20, 1: 10, 2: 99 } }\n");
        let values: Vec<_> = unordered.knots().iter().map(|knot| knot.value).collect();
        assert_eq!(values, [10.0, 20.0]);
    }

    /// A layer may say it is version 1.1, the version that added tangent
    /// algorithms, and no later one.
    #[test]
    fn usda_versions() {
        Parser::new("#usda 1.1\n").parse().expect("version 1.1");
        Parser::new("#usda 1.2\n").parse().expect_err("version 1.2");
        Parser::new("#usda 1.10\n").parse().expect_err("version 1.10");
    }

    /// A property declared only by a suffixed statement keeps its place among
    /// the others, as C++ records properties in the order they first appear.
    #[test]
    fn suffixed_property_order() {
        let text = "#usda 1.0
def \"p\" {
    token a = \"x\"
    float3 b.connect = </q.out>
                        double c.timeSamples = { 1: 2 }
    float d = 1
}
";
        let names = field(text, "/p", ChildrenKey::PropertyChildren.as_str()).unwrap();
        let names: Vec<&str> = names
            .try_as_token_vec_ref()
            .unwrap()
            .iter()
            .map(|t| t.as_str())
            .collect();
        assert_eq!(names, ["a", "b", "c", "d"]);
    }

    /// Each statement of a relationship adds its list op to the others', as
    /// each statement of a connection does.
    #[test]
    fn relationship_list_ops_accumulate() {
        let text = "#usda 1.0
def \"P\" {
    rel m (doc = \"m\")
    delete rel m = </k>
    add rel m = </j>
}
";
        let op = field(text, "/P.m", FieldKey::TargetPaths.as_str())
            .unwrap()
            .try_as_path_list_op()
            .unwrap();
        assert_eq!(op.deleted_items(), [sdf::path("/k").unwrap()]);
        assert_eq!(op.added_items(), [sdf::path("/j").unwrap()]);
    }

    /// `reorder` opens a target or connection statement too, and joins the
    /// statements before it. The expected list ops are what OpenUSD 26.11
    /// reads from the same text.
    #[test]
    fn reorder_list_ops() {
        let text = "#usda 1.0
def \"P\" {
    add rel r = </a>
    reorder rel r = [</b>, </a>]
                        add float c.connect = </x.y>
    reorder float c.connect = [</y.z>, </x.y>]
}
";
        let op = |path: &str, key: FieldKey| field(text, path, key.as_str()).unwrap().try_as_path_list_op().unwrap();
        let paths = |paths: &[&str]| paths.iter().map(|p| sdf::path(p).unwrap()).collect::<Vec<_>>();
        let targets = op("/P.r", FieldKey::TargetPaths);
        assert_eq!(targets.added_items(), paths(&["/a"]));
        assert_eq!(targets.ordered_items(), paths(&["/b", "/a"]));
        let connections = op("/P.c", FieldKey::ConnectionPaths);
        assert_eq!(connections.added_items(), paths(&["/x.y"]));
        assert_eq!(connections.ordered_items(), paths(&["/y.z", "/x.y"]));
    }

    /// A repeated operator assigned an empty list empties that operator's
    /// items and leaves the others, as C++ `SdfListOp::SetItems` sets them.
    #[test]
    fn empty_list_op_statement() {
        let text = "#usda 1.0
def \"P\" (
    prepend references = </R>
    prepend references = []
                        delete references = </D>
)
{
    add rel r = </A>
    delete rel r = </B>
                        add rel r = []
    add float c.connect = </x.y>
    add float c.connect = []
}
";
        let op = |path: &str, key: FieldKey| field(text, path, key.as_str()).unwrap();
        let targets = op("/P.r", FieldKey::TargetPaths).try_as_path_list_op().unwrap();
        assert!(targets.added_items().is_empty());
        assert_eq!(targets.deleted_items(), [sdf::path("/B").unwrap()]);
        let connections = op("/P.c", FieldKey::ConnectionPaths).try_as_path_list_op().unwrap();
        assert!(connections.added_items().is_empty());
        let references = op("/P", FieldKey::References).try_as_reference_list_op().unwrap();
        assert!(references.prepended_items().is_empty());
        assert_eq!(references.deleted_items().len(), 1);
    }

    /// A list op keyword opens only a target or connection statement, and a
    /// suffixed statement needs its assignment and takes no metadata, as the
    /// C++ grammar has it.
    #[test]
    fn list_op_statements_rejected() {
        for body in [
            "add float x = 1",
            "reorder token t = \"a\"",
            "float c.connect",
            "float c.connect (doc = \"d\") = </x>",
            "double t.timeSamples (doc = \"d\") = { 1: 2 }",
        ] {
            parse_error(&format!(
                "#usda 1.0
def \"P\" {{
    {body}
}}
"
            ));
        }
    }

    /// A relative path in a variant is anchored at the nearest prim, as C++
    /// anchors at `GetPrimPath()`: a property of the variant `/P{v=one}`
    /// anchors at `/P`; one on the prim `/P{v=one}D` anchors there, where a
    /// pattern with match components cannot take the variant `/P{v=one}` as
    /// its prefix and stays relative (`SdfPathPattern::SetPrefix`).
    #[test]
    fn variant_paths_anchor() {
        let text = r#"#usda 1.0
def "P" (
    variantSets = "v"
)
{
    variantSet "v" = {
        "one" {
            pathExpression m = ".//"
            rel r = <../Q>
            add rel s = <Child>
            float c.connect = <Child.out>

            def "D"
            {
                pathExpression n = "..//X"
            }
        }
    }
}
"#;
        let expression = |path: &str| {
            field(text, path, FieldKey::Default.as_str())
                .unwrap()
                .try_as_path_expression()
                .unwrap()
                .to_string()
        };
        assert_eq!(expression("/P{v=one}.m"), "/P//");
        assert_eq!(expression("/P{v=one}D.n"), "..//X");

        let targets =
            |path: &str, key: FieldKey| field(text, path, key.as_str()).unwrap().try_as_path_list_op().unwrap();
        assert_eq!(
            targets("/P{v=one}.r", FieldKey::TargetPaths).explicit_items(),
            [sdf::path("/Q").unwrap()]
        );
        assert_eq!(
            targets("/P{v=one}.s", FieldKey::TargetPaths).added_items(),
            [sdf::path("/P/Child").unwrap()]
        );
        assert_eq!(
            targets("/P{v=one}.c", FieldKey::ConnectionPaths).explicit_items(),
            [sdf::path("/P/Child.out").unwrap()]
        );
    }
}
