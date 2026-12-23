//! The translation of a [`Document`] into `UsdShade` specs (C++ `usdMtlx`'s
//! `reader.cpp`).
//!
//! Prims and properties are collected first, as the reader's `_Context`
//! creates them, and authored once at the end, so each attribute is declared
//! with its type, value, metadata and connection together.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ptr;
use std::str::FromStr;

use openusd::{gf, sdf, tf, vt};

use crate::document::{self, Document, Graph, Implementation, Input, Node, Output, ReadError, qualified};
use crate::node_defs::{self, Library, Match, NodeDef};

mod looks;

/// Where the layer roots everything (C++ `usdMtlx`'s internal path).
const ROOT: &str = "/MaterialX";

/// The shader types, each with the output a shader of the type has and the
/// material output that one drives, in the order C++ tries them for an
/// output (`_AddShaderOutput` and the end of `_Context::AddShaderNode`).
const SHADER_TYPES: &[(&str, &str, &str)] = &[
    ("surfaceshader", "surface", "mtlx:surface"),
    ("displacementshader", "displacement", "mtlx:displacement"),
    ("volumeshader", "volume", "mtlx:volume"),
    ("lightshader", "light", "light"),
];

/// The types of the shader nodes a material reads, in the order C++ reads
/// them (`_TranslateShaderNodes`).
const MATERIAL_SHADERS: [&str; 4] = ["surfaceshader", "volumeshader", "displacementshader", "lightshader"];

/// The layer `doc` translates into.
pub(crate) fn translate(doc: &Document) -> Result<sdf::Data, ReadError> {
    let root = sdf::Path::new(ROOT)?;
    let local = Library::local(doc.node_defs.clone());
    let mut cx = Context {
        doc,
        local: &local,
        materials: root.append_child("Materials")?,
        shaders: root.append_child("Shaders")?,
        node_graphs: root.append_child("NodeGraphs")?,
        prims: Vec::new(),
        index: sdf::PathMap::default(),
        graphs: HashMap::new(),
        custom: HashSet::new(),
        named: sdf::PathMap::default(),
        warnings: doc.skipped.clone(),
    };
    // Each node graph implementing a nodedef of the document is a custom
    // node's, translated first (C++ `ReadNodeGraphsWithDefs`).
    cx.custom = cx.custom_nodes();
    for graph in &doc.graphs {
        if cx.implemented(graph).is_some() {
            cx.graph(Some(graph))?;
        }
    }
    let materials = || doc.nodes.iter().filter(|n| n.type_name == "material");
    for material in materials() {
        cx.material(material)?;
    }
    // A material's base may come after it. Every material has its prim by
    // the time the bases are read.
    for material in materials() {
        cx.inherit(material)?;
    }
    cx.looks()?;
    cx.author()
}

/// The prims collected so far, in creation order, and the state the
/// translation keeps across materials.
struct Context<'d> {
    doc: &'d Document,
    /// The document's own nodedefs.
    local: &'d Library,
    /// Where the materials go.
    materials: sdf::Path,
    /// Where the shader nodes' implementations go.
    shaders: sdf::Path,
    /// The node graph of the document's own nodes, and where the
    /// `<nodegraph>`s go.
    node_graphs: sdf::Path,
    prims: Vec<Prim>,
    /// Prim path → its index in `prims`.
    index: sdf::PathMap<usize>,
    /// Node graph (`None` for the document's own nodes) → what it is built
    /// as, once built.
    graphs: HashMap<Option<&'d str>, Built<'d>>,
    /// The names of the document's nodedefs whose first implementation is a
    /// node graph: the custom nodes.
    custom: HashSet<&'d str>,
    /// Prim path → the MaterialX name of the element it is made for.
    named: sdf::PathMap<&'d str>,
    warnings: Vec<String>,
}

/// A node graph as it is built.
struct Built<'d> {
    /// Its prim.
    path: sdf::Path,
    /// Its nodes that have a prim.
    nodes: Vec<&'d Node>,
    /// The names of its interface inputs.
    interface: Vec<&'d str>,
}

/// A prim to author, or a variant: a path whose leaf is a variant selection
/// is the variant's spec, with no specifier.
#[derive(Debug)]
struct Prim {
    path: sdf::Path,
    specifier: sdf::Specifier,
    type_name: &'static str,
    api_schemas: Vec<String>,
    /// The prims it internally references.
    references: sdf::ReferenceListOp,
    /// The prim it specializes.
    specializes: Option<sdf::Path>,
    /// The variant sets it names.
    variant_sets: sdf::StringListOp,
    /// Variant set → the variant it selects.
    selections: BTreeMap<String, String>,
    /// The `propertyOrder` it authors.
    property_order: Vec<String>,
    doc: Option<String>,
    /// Property name → the attribute, authored in name order.
    attrs: BTreeMap<String, Attr>,
    /// Property name → the relationship, authored in name order.
    rels: BTreeMap<String, Rel>,
}

/// An attribute to author.
#[derive(Debug, Default)]
struct Attr {
    type_name: &'static str,
    uniform: bool,
    value: Option<vt::Value>,
    /// Its time samples, as `(frame, value)`.
    samples: Vec<(f64, vt::Value)>,
    connect: Option<sdf::Path>,
    /// The MaterialX type of a value USD has no type for (`BSDF`).
    render_type: Option<String>,
    color_space: Option<String>,
    doc: Option<String>,
    display_name: Option<String>,
    display_group: Option<String>,
    allowed_tokens: Vec<String>,
}

/// A relationship to author.
#[derive(Debug, Default)]
struct Rel {
    targets: sdf::PathListOp,
    doc: Option<String>,
}

impl<'d> Context<'d> {
    /// The prim at `path`, created as a `def` of `type_name` if it is not
    /// yet, under untyped `def`s for the ancestors it lacks; an untyped prim
    /// takes a type given later.
    fn prim(&mut self, path: &sdf::Path, type_name: &'static str) -> &mut Prim {
        let i = if let Some(&i) = self.index.get(path) {
            i
        } else {
            if let Some(parent) = path.parent().filter(|parent| !parent.is_abs_root()) {
                self.prim(&parent, "");
            }
            self.prims.push(Prim {
                path: path.clone(),
                specifier: sdf::Specifier::Def,
                type_name: "",
                api_schemas: Vec::new(),
                references: sdf::ListOp::default(),
                specializes: None,
                variant_sets: sdf::ListOp::default(),
                selections: BTreeMap::new(),
                property_order: Vec::new(),
                doc: None,
                attrs: BTreeMap::new(),
                rels: BTreeMap::new(),
            });
            self.index.insert(path.clone(), self.prims.len() - 1);
            self.prims.len() - 1
        };
        let prim = &mut self.prims[i];
        if prim.type_name.is_empty() {
            prim.type_name = type_name;
        }
        prim
    }

    /// Whether the element called `name` gets the prim at `path`: no element
    /// of another name has it, two MaterialX names having one USD name
    /// (`ns:a` and `ns__a`). Warns where one has.
    fn claim(&mut self, path: &sdf::Path, name: &'d str) -> bool {
        let owner = *self.named.entry(path.clone()).or_insert(name);
        if owner != name {
            self.collides(name, owner);
        }
        owner == name
    }

    /// The ports of the element called `element` (`None` for the document)
    /// that are translated, in order: each but one whose USD name an earlier
    /// port of another name has (`ns__gain` after `ns:gain`), which is
    /// reported. A connection naming such a port finds none.
    fn ports<'a, T>(&mut self, element: Option<&str>, ports: &'a [T], name: impl Fn(&'a T) -> &'a str) -> Vec<&'a T> {
        let at = element.map_or_else(String::new, |element| format!("{element}."));
        let mut first: HashMap<String, &str> = HashMap::new();
        let mut kept = Vec::new();
        for port in ports {
            let own = name(port);
            let owner = *first.entry(make_name(own)).or_insert(own);
            if owner == own {
                kept.push(port);
            } else {
                self.collides(&format!("{at}{own}"), &format!("{at}{owner}"));
            }
        }
        kept
    }

    /// Reports the element called `name` as not translated, `owner` having
    /// its USD name.
    fn collides(&mut self, name: &str, owner: &str) {
        self.warn(format!("{name}: not translated, its USD name is that of {owner}"));
    }

    /// The attribute `name` of the prim at `path`, declared with the
    /// MaterialX type `mtype` unless it already is.
    fn attr(&mut self, path: &sdf::Path, name: &str, mtype: &str) -> &mut Attr {
        let (type_name, render_type) = usd_type(mtype);
        self.declare(path, name, type_name, render_type)
    }

    /// The attribute `name` of the prim at `path`, declared a `token` unless
    /// it is declared already: an attribute USD defines, or a port of a
    /// shader type (C++ `_AddShaderOutput`).
    fn token(&mut self, path: &sdf::Path, name: &str) -> &mut Attr {
        self.declare(path, name, "token", None)
    }

    fn declare(
        &mut self,
        path: &sdf::Path,
        name: &str,
        type_name: &'static str,
        render_type: Option<String>,
    ) -> &mut Attr {
        self.prim(path, "")
            .attrs
            .entry(name.to_owned())
            .or_insert_with(|| Attr {
                type_name,
                render_type,
                ..Attr::default()
            })
    }

    fn warn(&mut self, warning: String) {
        if !self.warnings.contains(&warning) {
            self.warnings.push(warning);
        }
    }

    /// The nodedef `node` instantiates, with a warning where none matches
    /// exactly. `without` is what becomes of a node no nodedef matches at
    /// all, for that warning.
    fn node_def(&mut self, node: &Node, without: &str) -> Option<&'d NodeDef> {
        let (def, exact) = match node_defs::find(self.local, node) {
            Some(Match::Exact(def)) => (def, true),
            Some(Match::Closest(def)) => (def, false),
            None => {
                self.warn(format!(
                    "{}: no {} nodedef of type {}; {without}",
                    node.name, node.category, node.type_name
                ));
                return None;
            }
        };
        if !exact {
            let wrong: Vec<String> = node
                .inputs
                .iter()
                .filter(|i| def.input_type(&i.name) != Some(i.type_name.as_str()))
                .map(|i| format!("{} ({})", i.name, i.type_name))
                .collect();
            self.warn(format!(
                "{}: no {} nodedef takes {}; written as {}",
                node.name,
                node.category,
                wrong.join(", "),
                def.name
            ));
        }
        Some(def)
    }

    /// The output of `node` a connection naming `output` reads (C++
    /// `_NodeGraphBuilder::_ConnectPorts`): the node's only output whatever
    /// the connection names, or the one of several it names. `None` for a
    /// node with no nodedef, which has no outputs, and where the connection
    /// names none of several.
    fn output_of(&mut self, node: &Node, output: Option<&str>) -> Option<&'d str> {
        let (Match::Exact(def) | Match::Closest(def)) = node_defs::find(self.local, node)?;
        match def.outputs.as_slice() {
            [(only, _)] => Some(only),
            outputs => self
                .ports(Some(&def.name), outputs, |(name, _)| name)
                .into_iter()
                .map(|(name, _)| name.as_str())
                .find(|name| Some(*name) == output),
        }
    }

    /// The attribute a connection reads `output` through, of the node
    /// called `nodename` among those of `graph` that have a prim, which is
    /// the child of `parent` named for it. Warns, naming the reader `from`,
    /// where there is no such node or it has no such output.
    fn source(
        &mut self,
        parent: &sdf::Path,
        graph: Option<&'d Graph>,
        node_name: &str,
        output: Option<&str>,
        from: &str,
    ) -> Result<Option<sdf::Path>, ReadError> {
        let upstream = self
            .graphs
            .get(&graph.map(|g| g.name.as_str()))
            .and_then(|built| built.nodes.iter().copied().find(|node| node.name == node_name));
        let Some(upstream) = upstream else {
            self.warn(format!("{from}: no node {node_name}"));
            return Ok(None);
        };
        let Some(output) = self.output_of(upstream, output) else {
            self.warn(format!("{from}: {} has no output to read", upstream.name));
            return Ok(None);
        };
        let prim = parent.append_child(make_name(&upstream.name))?;
        Ok(Some(prim.append_property(output_name(output))?))
    }

    /// A material node: its `Material` and the shader nodes its inputs read
    /// (C++ `_Context::BeginMaterial` and `_TranslateShaderNodes`).
    fn material(&mut self, material: &'d Node) -> Result<(), ReadError> {
        let doc = self.doc;
        let path = self.materials.append_child(make_name(&material.name))?;
        if !self.claim(&path, &material.name) {
            return Ok(());
        }
        let prim = self.prim(&path, "Material");
        prim.apply("MaterialXConfigAPI".to_owned());
        prim.doc.clone_from(&material.doc);
        self.attr(&path, "config:mtlx:version", "string").value = Some(vt::Value::String(doc.version.clone()));
        for input in &material.inputs {
            if let Some(node_name) = &input.node_name
                && doc.node(node_name).is_none()
            {
                self.warn(format!("{}.{}: no node {node_name}", material.name, input.name));
            }
            if let Some(graph) = &input.node_graph
                && doc.graph(graph).is_none()
            {
                self.warn(format!("{}.{}: no node graph {graph}", material.name, input.name));
            }
        }
        // The nodes each input reads, in the order of the inputs.
        let read: Vec<&Node> = material.inputs.iter().filter_map(|i| read_node(doc, i)).collect();
        for shader_type in MATERIAL_SHADERS {
            let mut seen: Vec<&Node> = Vec::new();
            for &node in &read {
                if node.type_name == shader_type && !seen.iter().any(|s| ptr::eq(*s, node)) {
                    seen.push(node);
                    self.shader_node(&path, node)?;
                }
            }
        }
        Ok(())
    }

    /// The base a material node inherits from, which its `Material`
    /// specializes (C++ `ReadMaterials`).
    fn inherit(&mut self, material: &Node) -> Result<(), ReadError> {
        let Some(base) = &material.inherit else {
            return Ok(());
        };
        let Some(path) = self.material_path(&material.name)? else {
            return Ok(());
        };
        match self.material_path(base)? {
            Some(base_path) => self.prim(&path, "").specializes = Some(base_path),
            None => self.warn(format!("{}: no material {base} to inherit from", material.name)),
        }
        Ok(())
    }

    /// The prim of the material called `name`, `None` where it has none: a
    /// material left out for its USD name has no prim of its own.
    fn material_path(&self, name: &str) -> Result<Option<sdf::Path>, ReadError> {
        let path = self.materials.append_child(make_name(name))?;
        Ok((self.named.get(&path).copied() == Some(name)).then_some(path))
    }

    /// A shader node of the material at `mat` (C++ `_Context::AddShaderNode`).
    fn shader_node(&mut self, mat: &sdf::Path, node: &'d Node) -> Result<(), ReadError> {
        let doc = self.doc;
        let Some(def) = self.node_def(node, "not translated") else {
            return Ok(());
        };
        let name = make_name(&node.name);
        let implementation = self.shaders.append_child(&name)?;
        if !self.claim(&implementation, &node.name) {
            return Ok(());
        }
        // Each shader output, with the material output it drives.
        let outputs: BTreeSet<(&str, &str)> = self
            .ports(Some(&def.name), &def.outputs, |(name, _)| name)
            .into_iter()
            .filter_map(|(_, ty)| self.shader_output(ty, Some(def)))
            .collect();
        let id = vt::Value::token(def.name.clone());
        if !self.index.contains_key(&implementation) {
            self.prim(&implementation, "Shader").doc.clone_from(&node.doc);
            self.token(&implementation, "info:id").uniform_value(id);
            for (output, _) in &outputs {
                self.token(&implementation, &output_name(output));
            }
        } else if let Some(held) = self.prims[self.index[&implementation]]
            .attrs
            .get("info:id")
            .and_then(|a| a.value.as_ref())
            && *held != id
        {
            // Another node of the name, in another node graph, holds the
            // implementation, as C++ shares it.
            self.warn(format!(
                "{}: shares the implementation of another shader node of its name, of another nodedef, as in usdMtlx",
                node.name
            ));
        }
        let shader = mat.append_child(&name)?;
        if !self.claim(&shader, &node.name) {
            return Ok(());
        }
        self.prim(&shader, "Shader").reference(implementation);
        self.custom_node(&shader, def);
        // A shader node of a node graph reads the document's own nodes, as
        // C++ reads them.
        let in_graph = !doc.nodes.as_ptr_range().contains(&ptr::from_ref(node));
        // Every nodedef input is an interface input of the material, which
        // the shader's input reads. Of the inputs of the material's shader
        // nodes, their nodedefs and its variants whose names make one USD
        // name, the first has the material's input.
        for (input, ty) in self.ports(Some(&def.name), &def.inputs, |(name, _)| name) {
            let name = input_name(input);
            let interface = mat.append_property(&name)?;
            if self.claim(&interface, input) {
                self.attr(mat, &name, ty);
                self.attr(&shader, &name, ty).connect = Some(interface);
            }
        }
        for input in self.ports(Some(&node.name), &node.inputs, |input| &input.name) {
            if !self.claim(&mat.append_property(input_name(&input.name))?, &input.name) {
                continue;
            }
            self.input(mat, Some(node), input, Some(def), None);
            let source = match (&input.node_graph, &input.output, &input.node_name) {
                (Some(graph), Some(_), _) => {
                    // An input naming a node graph the document lacks reads
                    // the document's own nodes, as in C++.
                    let read = doc.graph(graph);
                    if read.is_none() {
                        self.warn(format!(
                            "{}.{}: no node graph {graph}; the document's own nodes are read",
                            node.name, input.name
                        ));
                    }
                    self.bind(mat, read, input)?
                }
                (None, Some(_), _) | (_, None, Some(_)) => {
                    if in_graph
                        && let Some(upstream) = &input.node_name
                        && doc.node(upstream).is_some()
                    {
                        self.warn(format!(
                            "{}.{}: reads the node {upstream} of the document's own nodes, not of its node graph, as in usdMtlx",
                            node.name, input.name
                        ));
                    }
                    self.bind(mat, None, input)?
                }
                (Some(graph), None, None) => {
                    self.warn(format!(
                        "{}.{}: reads the node graph {graph} without naming an output of it",
                        node.name, input.name
                    ));
                    None
                }
                (None, None, None) => None,
            };
            if let Some(source) = source {
                let attr = self.attr(&shader, &input_name(&input.name), &input.type_name);
                attr.connect = Some(source);
                attr.doc.clone_from(&input.doc);
            }
        }
        // A token is a string primvar of the material.
        for (token, value) in &node.tokens {
            self.attr(mat, &format!("primvars:{}", make_name(token)), "string")
                .value = Some(vt::Value::String(value.clone()));
        }
        for (output, terminal) in outputs {
            self.token(mat, &format!("outputs:{terminal}")).connect =
                Some(shader.append_property(output_name(output))?);
        }
        Ok(())
    }

    /// Brings `graph` (the document's own nodes for `None`) under the
    /// material at `mat` and returns the output `input` reads of it (C++
    /// `_Context::_BindNodeGraph`).
    fn bind(
        &mut self,
        mat: &sdf::Path,
        graph: Option<&'d Graph>,
        input: &Input,
    ) -> Result<Option<sdf::Path>, ReadError> {
        let doc = self.doc;
        let Some(graph_path) = self.graph(graph)? else {
            return Ok(None);
        };
        let referencing = mat.append_child(graph_path.name().unwrap_or_default())?;
        // A shader node of the material may have the name already.
        if !self.claim(&referencing, graph.map_or("the document's node graph", |g| &g.name)) {
            return Ok(None);
        }
        self.prim(&referencing, "").reference(graph_path);
        let outputs = self.ports(graph.map(|g| g.name.as_str()), outputs_of(doc, graph), |o| &o.name);
        if let Some(output) = graph_output(&outputs, input) {
            return Ok(Some(referencing.append_property(output_name(output))?));
        }
        let Some(node_name) = input.node_name.as_deref() else {
            self.warn(format!(
                "{}: no output {} to read",
                input.name,
                input.output.as_deref().unwrap_or_default()
            ));
            return Ok(None);
        };
        self.source(&referencing, graph, node_name, input.output.as_deref(), &input.name)
    }

    /// The prim path of `graph` (the document's own nodes for `None`), built
    /// on first use (C++ `_NodeGraphBuilder::Build`), or `None` for a node
    /// graph whose USD name another has.
    fn graph(&mut self, graph: Option<&'d Graph>) -> Result<Option<sdf::Path>, ReadError> {
        let doc = self.doc;
        let key = graph.map(|g| g.name.as_str());
        if let Some(built) = self.graphs.get(&key) {
            return Ok(Some(built.path.clone()));
        }
        let implemented = graph.and_then(|g| self.implemented(g));
        let path = match graph {
            Some(g) => {
                // A custom node's graph is named for its nodedef.
                let name = implemented.map_or(g.name.as_str(), |def| def.name.as_str());
                let path = self.node_graphs.append_child(make_name(name))?;
                if !self.claim(&path, &g.name) {
                    return Ok(None);
                }
                path
            }
            None => self.node_graphs.clone(),
        };
        self.prim(&path, "NodeGraph");
        // A node whose USD name an earlier one has is left out before any
        // connection is made. A connection naming it then finds no node,
        // where it would have read the earlier one.
        let mut nodes = Vec::new();
        for node in nodes_of(doc, graph) {
            // A custom node's graph leaves out a node with no nodedef, as in
            // C++.
            if let Some(def) = implemented
                && !matches!(node_defs::find(self.local, node), Some(Match::Exact(_)))
            {
                self.warn(format!(
                    "{}: no nodedef, so it is left out of the node graph implementing {}",
                    node.name, def.name
                ));
                continue;
            }
            if self.claim(&path.append_child(make_name(&node.name))?, &node.name) {
                nodes.push(node);
            }
        }
        // A custom node's graph has the inputs of its nodedef, and of the
        // nodedefs of the document it inherits from, as its interface before
        // its own (C++ `_NodeGraphBuilder::Build`).
        let defs = implemented.map(|def| self.inheritance(def)).unwrap_or_default();
        let mut interface: Vec<(Option<&'d NodeDef>, &'d Input)> = Vec::new();
        for def in defs {
            let inputs = self.ports(Some(&def.name), &def.interface, |input| &input.name);
            interface.extend(inputs.into_iter().map(|input| (Some(def), input)));
        }
        interface.extend(graph.iter().flat_map(|g| &g.inputs).map(|input| (None, input)));
        let interface = self.ports(key, &interface, |(_, input)| &input.name);
        let names = interface.iter().map(|(_, input)| input.name.as_str()).collect();
        let built = Built {
            path: path.clone(),
            nodes: nodes.clone(),
            interface: names,
        };
        self.graphs.insert(key, built);
        if let Some(g) = graph {
            self.prim(&path, "").doc.clone_from(&g.doc);
        }
        // A nodedef's input is read with its nodedef, as the node it
        // declares.
        for &(def, input) in interface {
            self.input(&path, None, input, def, graph);
            self.ui(&path, input);
        }
        for node in nodes {
            self.graph_node(&path, node, graph)?;
        }
        for output in self.ports(key, outputs_of(doc, graph), |o| &o.name) {
            if let Some(channels) = &output.channels {
                self.warn(format!("{}: its channels {channels} is not translated", output.name));
            }
            let source = match output.node_name.as_deref() {
                Some(upstream) => self.source(&path, graph, upstream, output.output.as_deref(), &output.name)?,
                None => None,
            };
            let attr = self.output(&path, &output.name, &output.type_name, None);
            attr.connect = source;
            attr.doc.clone_from(&output.doc);
        }
        Ok(Some(path))
    }

    /// A node of `graph` (the document's own nodes for `None`), whose prim
    /// is at `parent` (C++ `_NodeGraphBuilder::_AddNode`).
    fn graph_node(&mut self, parent: &sdf::Path, node: &'d Node, graph: Option<&'d Graph>) -> Result<(), ReadError> {
        let path = parent.append_child(make_name(&node.name))?;
        let def = self.node_def(node, "written with no info:id");
        self.prim(&path, "Shader").doc.clone_from(&node.doc);
        if let Some(def) = def {
            self.token(&path, "info:id")
                .uniform_value(vt::Value::token(def.name.clone()));
            self.custom_node(&path, def);
        }
        for input in self.ports(Some(&node.name), &node.inputs, |input| &input.name) {
            self.input(&path, Some(node), input, def, graph);
            self.ui(&path, input);
            let from = format!("{}.{}", node.name, input.name);
            let source = if let Some(read) = &input.node_graph {
                self.graph_source(graph, read, input, &from)?
            } else if let Some(interface) = &input.interface_name {
                let key = graph.map(|g| g.name.as_str());
                let names = self.graphs.get(&key).map(|built| built.interface.as_slice());
                if names.unwrap_or_default().contains(&interface.as_str()) {
                    Some(parent.append_property(input_name(interface))?)
                } else {
                    self.warn(format!("{from}: no interface input {interface}"));
                    None
                }
            } else if let Some(upstream) = &input.node_name {
                self.source(parent, graph, upstream, input.output.as_deref(), &from)?
            } else {
                None
            };
            if source.is_some() {
                self.attr(&path, &input_name(&input.name), &input.type_name).connect = source;
            }
        }
        if let Some(def) = def {
            for (output, ty) in self.ports(Some(&def.name), &def.outputs, |(name, _)| name) {
                self.output(&path, output, ty, Some(def));
            }
        }
        Ok(())
    }

    /// The attribute `input`, an input of a node of `graph`, connects to: the
    /// output of the node graph called `name` it names. A node of the
    /// document's own nodes connects to it, the graph being a prim of the
    /// document's node graph (`usdMtlx` leaves the input unconnected); a
    /// node of another node graph does not.
    fn graph_source(
        &mut self,
        graph: Option<&'d Graph>,
        name: &str,
        input: &Input,
        from: &str,
    ) -> Result<Option<sdf::Path>, ReadError> {
        let doc = self.doc;
        if graph.is_some() {
            self.warn(format!(
                "{from}: a node graph ({name}) read inside a node graph is not translated"
            ));
            return Ok(None);
        }
        let Some(read) = doc.graph(name) else {
            self.warn(format!("{from}: no node graph {name}"));
            return Ok(None);
        };
        let outputs = self.ports(Some(name), &read.outputs, |o| &o.name);
        let Some(output) = graph_output(&outputs, input) else {
            match &input.output {
                Some(output) => self.warn(format!("{from}: no output {output} of the node graph {name}")),
                None => self.warn(format!(
                    "{from}: reads the node graph {name} without naming an output of it"
                )),
            }
            return Ok(None);
        };
        let Some(path) = self.graph(Some(read))? else {
            self.warn(format!(
                "{from}: the node graph {name} is not translated, so it is not read"
            ));
            return Ok(None);
        };
        Ok(Some(path.append_property(output_name(output))?))
    }

    /// The output the MaterialX element at `path` calls `name`, declared
    /// with the type `mtype` unless it already is: a `token` for a shader
    /// type (C++ `_NodeGraphBuilder::_AddOutput`). The output is one of
    /// `def`, or of the document's own for `None`.
    fn output(&mut self, path: &sdf::Path, name: &str, mtype: &str, def: Option<&NodeDef>) -> &mut Attr {
        let name = output_name(name);
        if self.shader_output(mtype, def).is_some() {
            self.token(path, &name)
        } else {
            self.attr(path, &name, mtype)
        }
    }

    /// Whether `def` is one of the document's own nodedefs, declared in it or
    /// in a document it includes, where a standard one is not.
    fn declares(&self, def: &NodeDef) -> bool {
        self.local.by_name(&def.name).is_some_and(|own| ptr::eq(own, def))
    }

    /// The nodedef of the document that `graph` implements (C++
    /// `NodeGraph::getNodeDef`), which makes it a custom node's graph: the
    /// one its `nodedef` names, qualified by the graph's namespace first, or
    /// else the one of an `<implementation>` naming the graph.
    fn implemented(&self, graph: &Graph) -> Option<&'d NodeDef> {
        let doc = self.doc;
        // The last `<implementation>` naming the graph, as C++ reads all.
        self.graph_def(graph).or_else(|| {
            doc.implementations
                .iter()
                .rev()
                .filter(|i| self.implementation_graph(i).is_some_and(|g| ptr::eq(g, graph)))
                .find_map(|i| self.implementation_def(i))
        })
    }

    /// The nodedef of the document that the `nodedef` of `graph` names,
    /// qualified by the graph's namespace first.
    fn graph_def(&self, graph: &Graph) -> Option<&'d NodeDef> {
        let name = graph.node_def.as_deref()?;
        let namespaced = self.local.by_name(&qualified(graph.namespace.as_deref(), name));
        namespaced.or_else(|| self.local.by_name(name))
    }

    /// The nodedef of the document that `implementation` implements, its
    /// name qualified by the implementation's namespace first.
    fn implementation_def(&self, implementation: &Implementation) -> Option<&'d NodeDef> {
        let name = implementation.node_def.as_deref()?;
        let namespaced = self
            .local
            .by_name(&qualified(implementation.namespace.as_deref(), name));
        namespaced.or_else(|| self.local.by_name(name))
    }

    /// The node graph `implementation` names, its name qualified by the
    /// implementation's namespace first.
    fn implementation_graph(&self, implementation: &Implementation) -> Option<&'d Graph> {
        let doc = self.doc;
        let name = implementation.node_graph.as_deref()?;
        let namespaced = doc.graph(&qualified(implementation.namespace.as_deref(), name));
        namespaced.or_else(|| doc.graph(name))
    }

    /// The names of the document's nodedefs whose implementation is a node
    /// graph: the custom nodes (C++ `_IsLocalCustomNode`). A nodedef's
    /// implementation is the first in document order of the node graphs and
    /// `<implementation>`s that implement it (MaterialX
    /// `NodeDef::getImplementation`); one of source code makes it none.
    fn custom_nodes(&self) -> HashSet<&'d str> {
        let doc = self.doc;
        // Each implementation, at its position, and whether a node graph is
        // the implementation.
        let graphs = doc
            .graphs
            .iter()
            .filter_map(|g| Some((self.graph_def(g)?, g.position, true)));
        let implementations = doc.implementations.iter().filter_map(|i| {
            let by_graph = self.implementation_graph(i).is_some();
            Some((self.implementation_def(i)?, i.position, by_graph))
        });
        let mut all: Vec<_> = graphs.chain(implementations).collect();
        all.sort_unstable_by_key(|&(_, position, _)| position);
        let mut seen = HashSet::new();
        all.into_iter()
            .filter(|(def, ..)| seen.insert(def.name.as_str()))
            .filter_map(|(def, _, by_graph)| by_graph.then_some(def.name.as_str()))
            .collect()
    }

    /// The nodedefs of the document that `def` inherits from, the most
    /// basic first and ending at `def` (C++ `_GetInheritanceStack`), each
    /// found by its plain name; a cycle ends the chain where it repeats.
    fn inheritance(&self, def: &'d NodeDef) -> Vec<&'d NodeDef> {
        let mut chain = vec![def];
        while let Some(base) = chain
            .last()
            .and_then(|d| d.inherit.as_deref())
            .and_then(|n| self.local.by_name(n))
        {
            if chain.iter().any(|d| ptr::eq(*d, base)) {
                break;
            }
            chain.push(base);
        }
        chain.reverse();
        chain
    }

    /// Marks the shader at `path`, an instance of the nodedef `def`, as a
    /// custom node where `def` is one of the document's own (C++
    /// `_IsLocalCustomNode`): its implementation is the `sourceAsset` of the
    /// document declaring `def`, the nodedef's name its `subIdentifier`.
    /// Only a custom node a node graph implements is marked, as in C++.
    fn custom_node(&mut self, path: &sdf::Path, def: &NodeDef) {
        if !self.declares(def) || !self.custom.contains(def.name.as_str()) {
            return;
        }
        let source = def.source.as_deref().unwrap_or_default();
        self.token(path, "info:implementationSource")
            .uniform_value(vt::Value::token("sourceAsset"));
        self.declare(path, "info:mtlx:sourceAsset", "asset", None)
            .uniform_value(vt::Value::AssetPath(sdf::AssetPath::new(source)));
        self.token(path, "info:mtlx:sourceAsset:subIdentifier")
            .uniform_value(vt::Value::token(def.name.clone()));
    }

    /// The name of the output a shader has for an output of the MaterialX
    /// type `mtype`, and the name of the material output that one drives
    /// (C++ `_AddShaderOutput`), `None` where the type is not a shader
    /// type. The output is one of `def`, or of the document's own for
    /// `None`.
    ///
    /// A shader type is one of [`SHADER_TYPES`], or a type a `<typedef>`
    /// gives the `shader` semantic in the document declaring the output, as
    /// C++ looks it up. That is the document read for its own outputs and
    /// nodedefs; a standard nodedef's is the standard library, whose shader
    /// types are those of [`SHADER_TYPES`]. The output is named for what it
    /// shades: `surface`, `displacement`, `volume` or `light`, the
    /// typedef's `context` or the type's own, and otherwise for the type
    /// itself, as is the material output it drives.
    fn shader_output<'a>(&self, mtype: &'a str, def: Option<&NodeDef>) -> Option<(&'a str, &'a str)> {
        let context = def
            .is_none_or(|def| self.declares(def))
            .then(|| self.doc.shader_context(mtype))
            .flatten();
        SHADER_TYPES
            .iter()
            .find(|&&(shader_type, output, _)| context == Some(output) || mtype == shader_type)
            .map(|&(_, output, terminal)| (output, terminal))
            .or_else(|| context.filter(|context| !context.is_empty()).map(|_| (mtype, mtype)))
    }

    /// Declares `input` on the prim at `path`, with the value it authors,
    /// its colour space where that is to be written, and its documentation
    /// (C++ `_Context::_AddInputWithValue`). `node` is the node the input is
    /// on, `None` for a node graph's interface input, and `graph` the node
    /// graph it is in. A value that is none
    /// of the type the attribute is declared with, which the nodedef of a
    /// shader node decides, is left out. Its `channels` and `member` have no
    /// counterpart, which C++ warns of where it connects the input.
    fn input(
        &mut self,
        path: &sdf::Path,
        node: Option<&Node>,
        input: &Input,
        def: Option<&NodeDef>,
        graph: Option<&Graph>,
    ) {
        let dropped = [("channels", &input.channels), ("member", &input.member)];
        for (what, dropped) in dropped {
            if let Some(dropped) = dropped {
                self.warn(format!("{}: its {what} {dropped} is not translated", input.name));
            }
        }
        let outer = node
            .and_then(|n| n.file_prefix.as_deref())
            .or_else(|| graph.and_then(|g| g.file_prefix.as_deref()));
        let value = input
            .value
            .as_deref()
            .and_then(|text| self.value_text(text, input, outer));
        let samples = self.samples(input);
        let outer_space = node
            .and_then(|n| n.color_space.as_deref())
            .or_else(|| graph.and_then(|g| g.color_space.as_deref()));
        let color_space = self.color_space(input, outer_space, def);
        let attr = self.attr(path, &input_name(&input.name), &input.type_name);
        let declared = attr.type_name;
        if declared != usd_type(&input.type_name).0 {
            if value.is_some() || !samples.is_empty() {
                self.warn(format!(
                    "{}: its {} value is left out of an input declared {declared}",
                    input.name, input.type_name
                ));
            }
            return;
        }
        if value.is_some() {
            attr.value = value;
        }
        // A sample of a frame replaces the one held for it, as C++ sets
        // each frame's.
        for (frame, value) in samples {
            match attr.samples.iter_mut().find(|(held, _)| *held == frame) {
                Some(held) => held.1 = value,
                None => attr.samples.push((frame, value)),
            }
        }
        attr.samples.sort_by(|a, b| a.0.total_cmp(&b.0));
        if color_space.is_some() {
            attr.color_space = color_space;
        }
        if input.doc.is_some() {
            attr.doc.clone_from(&input.doc);
        }
    }

    /// The metadata an interface shows `input` with, on its attribute of the
    /// prim at `path` (C++ `_SetUIAttributes`): its `helptext` as the
    /// documentation where it has no `doc`, its `enum` as the allowed
    /// tokens, its `uifolder` as the display group and its `uiname` as the
    /// display name.
    fn ui(&mut self, path: &sdf::Path, input: &Input) {
        let attr = self.attr(path, &input_name(&input.name), &input.type_name);
        if attr.doc.is_none() {
            attr.doc.clone_from(&input.help_text);
        }
        if !input.enums.is_empty() {
            attr.allowed_tokens.clone_from(&input.enums);
        }
        if let Some(folder) = &input.ui_folder {
            attr.display_group = Some(folder.replace('/', ":"));
        }
        if input.ui_name.is_some() {
            attr.display_name.clone_from(&input.ui_name);
        }
    }

    /// The value `text` that `input` authors, a `filename` with its
    /// effective `fileprefix` folded in (MaterialX `flattenFilenames`): its
    /// own, or `outer`, that of the nearest element around it that sets one,
    /// or the document's.
    fn value_text(&mut self, text: &str, input: &Input, outer: Option<&str>) -> Option<vt::Value> {
        let doc = self.doc;
        let mtype = input.type_name.as_str();
        let prefixed;
        let text = if mtype == "filename" {
            let prefix = input
                .file_prefix
                .as_deref()
                .or(outer)
                .or(doc.file_prefix.as_deref())
                .unwrap_or_default();
            prefixed = document::with_prefix(prefix, text);
            prefixed.as_str()
        } else {
            text
        };
        let value = parse_value(text, mtype);
        if value.is_none() && !text.is_empty() {
            self.warn(format!("{}: {text:?} is not a {mtype} value", input.name));
        }
        value
    }

    /// The time samples `input` authors: one value of its `valuecurve` for
    /// each frame of its `valuerange`, the first and last frame (C++
    /// `_CopyValue`). The curve's values are set apart by commas. As in C++,
    /// a value of a type that holds several numbers, a vector or an array,
    /// does not read. A curve that does not read, or does not fit its range,
    /// is reported and left out.
    fn samples(&mut self, input: &Input) -> Vec<(f64, vt::Value)> {
        let (Some(curve), Some(range)) = (&input.value_curve, &input.value_range) else {
            return Vec::new();
        };
        let mtype = input.type_name.as_str();
        let values: Option<Vec<vt::Value>> = match mtype.ends_with("array") {
            true => None,
            false => curve.split(',').map(|value| parse_value(value.trim(), mtype)).collect(),
        };
        let Some(values) = values.filter(|values| !values.is_empty()) else {
            self.warn(format!("{}: its valuecurve {curve} does not read", input.name));
            return Vec::new();
        };
        let frames: Option<Vec<i32>> = range.split(',').map(|frame| leading_int(frame.trim())).collect();
        let warning = match frames.as_deref() {
            Some(&[first, last]) if last < first => format!("its valuerange {range} ends before it starts"),
            Some(&[first, last])
                if usize::try_from(i64::from(last) - i64::from(first) + 1).ok() != Some(values.len()) =>
            {
                format!("its valuerange {range} does not fit its {} values", values.len())
            }
            Some(&[first, _]) => {
                return (first..).map(f64::from).zip(values).collect();
            }
            _ => format!("its valuerange {range} is not two frames"),
        };
        self.warn(format!("{}: {warning}; its valuecurve is left out", input.name));
        Vec::new()
    }

    /// The colour space to write on `input`: its effective one, where that
    /// differs from the document's (C++ `_SetColorSpace`). The effective one
    /// is its own, or `outer`, that of the nearest element around it that
    /// sets one, or the document's. Only the inputs that carry one have it:
    /// colours, and the file of an image whose nodedef `def` has a colour
    /// output (C++ `_TypeSupportsColorSpace`).
    fn color_space(&self, input: &Input, outer: Option<&str>, def: Option<&NodeDef>) -> Option<String> {
        let colour = |t: &str| t == "color3" || t == "color4";
        let carries = colour(&input.type_name)
            || (input.type_name == "filename" && def.is_some_and(|d| d.outputs.iter().any(|(_, t)| colour(t))));
        if !carries {
            return None;
        }
        let document = self.doc.color_space.as_deref();
        input
            .color_space
            .as_deref()
            .or(outer)
            .or(document)
            .filter(|space| !space.is_empty() && Some(*space) != document)
            .map(str::to_owned)
    }

    /// The collected prims as layer data.
    fn author(self) -> Result<sdf::Data, ReadError> {
        let doc = self.doc;
        let mut data = sdf::Data::rooted();
        let root = sdf::Path::abs_root();
        let filled = |text: &'d Option<String>| text.as_deref().filter(|text| !text.is_empty());
        if let Some(cms) = filled(&doc.cms) {
            sdf::AbstractData::set_field(
                &mut data,
                &root,
                sdf::FieldKey::ColorManagementSystem.as_str(),
                vt::Value::token(cms),
            );
        }
        if let Some(config) = filled(&doc.cms_config) {
            sdf::AbstractData::set_field(
                &mut data,
                &root,
                sdf::FieldKey::ColorConfiguration.as_str(),
                vt::Value::AssetPath(sdf::AssetPath::new(config)),
            );
        }
        let mut entries = Vec::new();
        if let Some(space) = filled(&doc.color_space) {
            entries.push(("colorSpace".to_owned(), vt::Value::String(space.to_owned())));
        }
        if !self.warnings.is_empty() {
            let mtlx: vt::Dictionary = [("warnings".to_owned(), vt::Value::StringVec(self.warnings.into()))].into();
            entries.push(("mtlx".to_owned(), vt::Value::Dictionary(mtlx)));
        }
        if !entries.is_empty() {
            let layer_data: vt::Dictionary = entries.into_iter().collect();
            sdf::AbstractData::set_field(
                &mut data,
                &root,
                sdf::FieldKey::CustomLayerData.as_str(),
                vt::Value::Dictionary(layer_data),
            );
        }
        for prim in &self.prims {
            let mut spec = match prim.path.is_variant_selection() {
                true => sdf::PrimSpec::over(&mut data, &prim.path)?,
                false => sdf::PrimSpec::new(&mut data, &prim.path, prim.specifier, prim.type_name)?,
            };
            for schema in &prim.api_schemas {
                spec.add_applied_schema(schema.as_str())?;
            }
            if let Some(doc) = &prim.doc {
                spec.set(sdf::FieldKey::Documentation.as_str(), vt::Value::String(doc.clone()));
            }
            if !prim.references.is_empty() {
                spec.edit_list(sdf::FieldKey::References, |op| op.clone_from(&prim.references))?;
            }
            if let Some(base) = &prim.specializes {
                spec.edit_specializes().prepend(base)?;
            }
            if !prim.variant_sets.is_empty() {
                spec.edit_list(sdf::FieldKey::VariantSetNames, |op| op.clone_from(&prim.variant_sets))?;
            }
            for (set, variant) in &prim.selections {
                spec.set_variant_selection(set, variant)?;
            }
            if !prim.property_order.is_empty() {
                let order = prim.property_order.iter().map(tf::Token::from).collect();
                spec.set(sdf::FieldKey::PropertyOrder.as_str(), vt::Value::TokenVec(order));
            }
            for (name, rel) in &prim.rels {
                let path = prim.path.append_property(name)?;
                let mut spec = sdf::RelationshipSpec::new(&mut data, &path, sdf::Variability::Uniform, false)?;
                if let Some(doc) = &rel.doc {
                    spec.set(sdf::FieldKey::Documentation.as_str(), vt::Value::String(doc.clone()));
                }
                if !rel.targets.is_empty() {
                    spec.edit_list(sdf::FieldKey::TargetPaths, |op| op.clone_from(&rel.targets))?;
                }
            }
            for (name, attr) in &prim.attrs {
                let variability = match attr.uniform {
                    true => sdf::Variability::Uniform,
                    false => sdf::Variability::Varying,
                };
                let path = prim.path.append_property(name)?;
                let mut spec = sdf::AttributeSpec::new(&mut data, &path, attr.type_name, variability, false)?;
                if let Some(value) = &attr.value {
                    spec.set_default(value.clone())?;
                }
                for (frame, value) in &attr.samples {
                    spec.set_time_sample(*frame, value.clone())?;
                }
                if let Some(space) = &attr.color_space {
                    spec.set_color_space(space.as_str());
                }
                if let Some(render_type) = &attr.render_type {
                    spec.set("renderType", vt::Value::token(render_type.as_str()));
                }
                let text = [
                    (sdf::FieldKey::Documentation, &attr.doc),
                    (sdf::FieldKey::DisplayName, &attr.display_name),
                    (sdf::FieldKey::DisplayGroup, &attr.display_group),
                ];
                for (key, text) in text {
                    if let Some(text) = text {
                        spec.set(key.as_str(), vt::Value::String(text.clone()));
                    }
                }
                if !attr.allowed_tokens.is_empty() {
                    spec.set_allowed_tokens(&attr.allowed_tokens);
                }
                if let Some(source) = &attr.connect {
                    spec.edit_connections().set([source])?;
                }
            }
        }
        Ok(data)
    }
}

impl Prim {
    /// Adds an internal reference to `target`, last among those prepended
    /// (C++ `UsdReferences::AddInternalReference`), moving it there where
    /// the prim references it already.
    fn reference(&mut self, target: sdf::Path) {
        let reference = sdf::Reference {
            prim_path: target,
            ..sdf::Reference::default()
        };
        self.references.append_to(sdf::ListOpType::Prepended, reference);
    }

    /// Applies the API schema `schema` where the prim has not yet (C++
    /// `UsdPrim::ApplyAPI`).
    fn apply(&mut self, schema: String) {
        if !self.api_schemas.contains(&schema) {
            self.api_schemas.push(schema);
        }
    }
}

impl Attr {
    /// A uniform attribute holding `value`.
    fn uniform_value(&mut self, value: vt::Value) {
        self.uniform = true;
        self.value = Some(value);
    }
}

/// The property name of the input a MaterialX element calls `name`.
fn input_name(name: &str) -> String {
    format!("inputs:{}", make_name(name))
}

/// The property name of the output a MaterialX element calls `name`.
fn output_name(name: &str) -> String {
    format!("outputs:{}", make_name(name))
}

/// The USD value type of the MaterialX type `mtype` (C++
/// `UsdMtlxGetUsdType`), and the MaterialX type as the render type where USD
/// has none and the attribute is a `token`.
fn usd_type(mtype: &str) -> (&'static str, Option<String>) {
    let ty = match mtype {
        "boolean" => "bool",
        "integer" => "int",
        "float" => "float",
        "string" | "geomname" => "string",
        "filename" => "asset",
        "color3" => "color3f",
        "color4" => "color4f",
        "vector2" => "float2",
        "vector3" => "float3",
        "vector4" => "float4",
        "matrix33" => "matrix3d",
        "matrix44" => "matrix4d",
        "integerarray" => "int[]",
        "floatarray" => "float[]",
        "stringarray" | "geomnamearray" => "string[]",
        "color3array" => "color3f[]",
        "color4array" => "color4f[]",
        "vector2array" => "float2[]",
        "vector3array" => "float3[]",
        "vector4array" => "float4[]",
        "surfaceshader" => "token",
        other => return ("token", Some(other.to_owned())),
    };
    (ty, None)
}

/// The node the material input `input` reads, a shader node of the
/// material where it is of a shader type (MaterialX `getShaderNodes`,
/// through `Input::getConnectedNode`). That is the node behind the output
/// of the node graph the input names, the graph's first where it names no
/// output; else the node it names; else the node behind the document's own
/// output it names. An output whose USD name an earlier output has is not
/// translated, and the input reads no node through it.
fn read_node<'d>(doc: &'d Document, input: &Input) -> Option<&'d Node> {
    let named = |outputs: &'d [Output], name: &str| {
        let usd = make_name(name);
        outputs
            .iter()
            .find(|o| make_name(&o.name) == usd)
            .filter(|o| o.name == name)
    };
    let (graph, output) = if let Some(name) = input.node_graph.as_deref() {
        let graph = doc.graph(name)?;
        let output = match &input.output {
            Some(output) => named(&graph.outputs, output)?,
            None => graph.outputs.first()?,
        };
        (Some(graph), output)
    } else if let Some(name) = &input.node_name {
        return doc.node(name);
    } else {
        (None, named(&doc.outputs, input.output.as_deref()?)?)
    };
    let name = output.node_name.as_deref()?;
    graph.map_or(&doc.nodes, |g| &g.nodes).iter().find(|n| n.name == name)
}

/// The output of `outputs` that `input` names.
fn graph_output<'a>(outputs: &[&Output], input: &'a Input) -> Option<&'a str> {
    input.output.as_deref().filter(|o| outputs.iter().any(|x| x.name == *o))
}

/// The nodes of `graph`, or for `None` those of the document's own node
/// graph: the nodes at its level but for its materials and surface shaders,
/// which a material translates itself.
fn nodes_of<'d>(doc: &'d Document, graph: Option<&'d Graph>) -> Vec<&'d Node> {
    match graph {
        Some(graph) => graph.nodes.iter().collect(),
        None => doc
            .nodes
            .iter()
            .filter(|n| n.type_name != "material" && n.type_name != "surfaceshader")
            .collect(),
    }
}

/// The outputs of `graph`, or for `None` those at the document's own level.
fn outputs_of<'d>(doc: &'d Document, graph: Option<&'d Graph>) -> &'d [Output] {
    match graph {
        Some(graph) => &graph.outputs,
        None => &doc.outputs,
    }
}

/// The number `text` starts with, after any spaces, as a C++ stream
/// extracts one: whatever follows the number is left unread.
fn leading<T: FromStr>(text: &str) -> Option<T> {
    let text = text.trim_start();
    let numeric = |c: char| c.is_ascii_digit() || matches!(c, '+' | '-' | '.' | 'e' | 'E');
    let end = text.find(|c| !numeric(c)).unwrap_or(text.len());
    (1..=end).rev().find_map(|len| text[..len].parse().ok())
}

/// The integer `text` starts with, after any spaces: a sign and the digits
/// that follow it, whatever comes after left unread. `None` for one an
/// `int` cannot hold.
fn leading_int(text: &str) -> Option<i32> {
    let text = text.trim_start();
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    let end = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
    text[..text.len() - digits.len() + end].parse().ok()
}

/// The comma-separated names of a MaterialX string array, each trimmed
/// (C++ `UsdMtlxSplitStringArray`): an empty one between two commas is left
/// out, one of spaces alone is kept empty.
fn split(text: &str) -> impl Iterator<Item = &str> + Clone {
    text.split(',').filter(|name| !name.is_empty()).map(str::trim)
}

/// `text` as a value of the MaterialX type `mtype`, or `None` when it is not
/// one (MaterialX `fromValueString`): the components of a vector or matrix
/// are set apart by commas or spaces, the elements of an array by commas.
fn parse_value(text: &str, mtype: &str) -> Option<vt::Value> {
    /// The `N` components `text` holds, and no other number of them.
    fn components<const N: usize>(text: &str) -> Option<[f32; N]> {
        let v: Vec<f32> = text
            .split([',', ' '])
            .filter(|s| !s.is_empty())
            .map(leading)
            .collect::<Option<_>>()?;
        v.try_into().ok()
    }
    let elements = || split(text);
    let floats = || -> Option<Vec<f32>> { elements().map(leading).collect() };
    /// `floats` as elements of `N` components each, none left over.
    fn chunks<const N: usize, T: From<[f32; N]>>(floats: Vec<f32>) -> Option<Vec<T>> {
        let (chunks, rest) = floats.as_chunks::<N>();
        rest.is_empty()
            .then(|| chunks.iter().map(|&chunk| T::from(chunk)).collect())
    }
    Some(match mtype {
        "float" => vt::Value::Float(leading(text)?),
        "integer" => vt::Value::Int(leading_int(text)?),
        "boolean" => vt::Value::Bool(match text.trim() {
            "true" => true,
            "false" => false,
            _ => return None,
        }),
        "string" | "geomname" => vt::Value::String(text.to_owned()),
        "filename" => vt::Value::AssetPath(sdf::AssetPath::new(text)),
        "color3" | "vector3" => vt::Value::Vec3f(components::<3>(text)?.into()),
        "color4" | "vector4" => vt::Value::Vec4f(components::<4>(text)?.into()),
        "vector2" => vt::Value::Vec2f(components::<2>(text)?.into()),
        // A matrix is read in single precision, as MaterialX holds one, and
        // widened for the `matrix3d` or `matrix4d` C++ writes.
        "matrix33" => vt::Value::Matrix3d(gf::Mat3d(components::<9>(text)?.map(f64::from))),
        "matrix44" => vt::Value::Matrix4d(gf::Mat4d(components::<16>(text)?.map(f64::from))),
        "floatarray" => vt::Value::FloatVec(floats()?.into()),
        "integerarray" => vt::Value::IntVec(elements().map(leading_int).collect::<Option<_>>()?),
        "stringarray" | "geomnamearray" => vt::Value::StringVec(elements().map(str::to_owned).collect()),
        "color3array" | "vector3array" => vt::Value::Vec3fVec(chunks::<3, _>(floats()?)?.into()),
        "color4array" | "vector4array" => vt::Value::Vec4fVec(chunks::<4, _>(floats()?)?.into()),
        "vector2array" => vt::Value::Vec2fVec(chunks::<2, _>(floats()?)?.into()),
        _ => return None,
    })
}

/// A MaterialX element name as a USD name (C++ `_MakeName`): the colon
/// after a MaterialX namespace as `__`. A name that is still no identifier
/// has each character an identifier cannot hold, and a leading digit, as an
/// underscore, where C++ fails to create the prim.
fn make_name(name: &str) -> String {
    let name = name.replace(':', "__");
    if sdf::Path::is_valid_identifier(&name) {
        return name;
    }
    let mut out: String = name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    out
}

#[cfg(test)]
mod tests {
    use openusd::sdf::usda;

    use super::*;

    /// The layer `text` translates into, as `usda`.
    fn translated(text: &str) -> String {
        let doc = document::parse(text, "t", &mut |_| Ok(document::Included::Unfound)).expect("parses");
        let data = translate(&doc).expect("translates");
        let mut out = Vec::new();
        usda::TextWriter::write(&data, &mut out).expect("writes");
        String::from_utf8(out).expect("utf-8")
    }

    #[test]
    fn values_parse() {
        assert_eq!(parse_value("0.5", "float"), Some(vt::Value::Float(0.5)));
        assert_eq!(
            parse_value("1, 0, 0.25", "color3"),
            Some(vt::Value::Vec3f(gf::Vec3f::from([1.0, 0.0, 0.25])))
        );
        assert_eq!(parse_value("true", "boolean"), Some(vt::Value::Bool(true)));
        assert_eq!(parse_value("fast", "float"), None);
        // A matrix component is a single-precision number, widened.
        assert_eq!(
            parse_value("0.1, 0, 0, 0, 1, 0, 0, 0, 1", "matrix33"),
            Some(vt::Value::Matrix3d(gf::Mat3d([
                f64::from(0.1f32),
                0.0,
                0.0,
                0.0,
                1.0,
                0.0,
                0.0,
                0.0,
                1.0
            ])))
        );
        // Spaces set components apart as commas do, and a number ends where
        // it stops being one.
        assert_eq!(
            parse_value("0.5 0.5", "vector2"),
            Some(vt::Value::Vec2f(gf::Vec2f::from([0.5, 0.5])))
        );
        assert_eq!(
            parse_value("1,2,3,", "vector3"),
            Some(vt::Value::Vec3f(gf::Vec3f::from([1.0, 2.0, 3.0])))
        );
        assert_eq!(parse_value("1.5f", "float"), Some(vt::Value::Float(1.5)));
        assert_eq!(parse_value("7.5", "integer"), Some(vt::Value::Int(7)));
        assert_eq!(parse_value("-2147483648", "integer"), Some(vt::Value::Int(i32::MIN)));
        assert_eq!(parse_value("2147483648", "integer"), None);
        assert_eq!(
            parse_value("a b, c", "stringarray"),
            Some(vt::Value::StringVec(vec!["a b".into(), "c".into()].into()))
        );
        assert_eq!(parse_value("1, 2", "vector3"), None);
    }

    #[test]
    fn names_made_valid() {
        assert_eq!(make_name("node_1"), "node_1");
        assert_eq!(make_name("ns:node"), "ns__node");
        assert_eq!(make_name("1node"), "_1node");
        assert_eq!(make_name("a-b.c"), "a_b_c");
    }

    #[test]
    fn closures_are_render_types() {
        assert_eq!(usd_type("BSDF"), ("token", Some("BSDF".to_owned())));
        assert_eq!(usd_type("surfaceshader"), ("token", None));
        assert_eq!(
            usd_type("displacementshader"),
            ("token", Some("displacementshader".to_owned()))
        );
        assert_eq!(usd_type("vector2"), ("float2", None));
    }

    /// A value of another type than the nodedef's input opens the layer
    /// without it, an empty value is no value, and a surface shader read by
    /// another is no node of the document's graph: each is reported.
    #[test]
    fn mismatches_reported() {
        let text = translated(
            r#"<materialx version="1.39" fileprefix="textures/">
                 <standard_surface name="under" type="surfaceshader" />
                 <image name="i" type="color3"><input name="file" type="filename" value="" /></image>
                 <open_pbr_surface name="s" type="surfaceshader">
                   <input name="geometry_opacity" type="color3" value="1, 1, 1" />
                   <input name="base_color" type="color3" nodename="i" />
                   <input name="geometry_coat_normal" type="vector3" nodename="under" />
                 </open_pbr_surface>
                 <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
               </materialx>"#,
        );
        assert!(
            text.contains(
                "float inputs:geometry_opacity
"
            ),
            "{text}"
        );
        assert!(
            text.contains(
                "asset inputs:file
"
            ),
            "{text}"
        );
        assert!(!text.contains("NodeGraphs/under"), "{text}");
        for warning in [
            "geometry_opacity: its color3 value is left out of an input declared float",
            "geometry_coat_normal: no node under",
        ] {
            assert!(
                text.contains(warning),
                "no {warning} in:
{text}"
            );
        }
    }

    /// Two nodes whose names make one USD name are one prim, the first
    /// node's, and the second is reported.
    #[test]
    fn name_collision_reported() {
        let text = translated(
            r#"<materialx version="1.39">
                 <nodegraph name="g">
                   <constant name="ns:c" type="float"><input name="value" type="float" value="1" /></constant>
                   <constant name="ns__c" type="float"><input name="value" type="float" value="2" /></constant>
                   <output name="out" type="float" nodename="ns:c" />
                   <output name="other" type="float" nodename="ns__c" />
                 </nodegraph>
                 <standard_surface name="s" type="surfaceshader"><input name="base" type="float" nodegraph="g" output="out" /></standard_surface>
                 <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
               </materialx>"#,
        );
        assert!(text.contains("float inputs:value = 1"), "{text}");
        assert!(!text.contains("float inputs:value = 2"), "{text}");
        // The output naming the node left out reads nothing.
        assert!(text.contains("float outputs:other\n"), "{text}");
        assert!(text.contains("other: no node ns__c"), "{text}");
        assert!(
            text.contains("ns__c: not translated, its USD name is that of ns:c"),
            "{text}"
        );
    }

    /// Of two ports of one element whose names make one USD name, the first
    /// is translated and the second is reported; a connection naming the
    /// second finds no port.
    #[test]
    fn port_collision_reported() {
        let text = translated(
            r#"<materialx version="1.39">
                 <nodegraph name="g">
                   <input name="ns:gain" type="float" value="1" />
                   <input name="ns__gain" type="float" value="2" />
                   <constant name="c" type="float">
                     <input name="value" type="float" interfacename="ns__gain" />
                     <input name="ns:x" type="float" value="3" />
                     <input name="ns__x" type="float" value="4" />
                   </constant>
                   <output name="ns:o" type="float" nodename="c" />
                   <output name="ns__o" type="float" nodename="c" />
                 </nodegraph>
                 <standard_surface name="s" type="surfaceshader"><input name="base" type="float" nodegraph="g" output="ns__o" /></standard_surface>
                 <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s" /></surfacematerial>
               </materialx>"#,
        );
        assert!(text.contains("float inputs:ns__gain = 1"), "{text}");
        assert!(text.contains("float inputs:ns__x = 3"), "{text}");
        assert!(!text.contains("= 2") && !text.contains("= 4"), "{text}");
        for warning in [
            "g.ns__gain: not translated, its USD name is that of g.ns:gain",
            "c.ns__x: not translated, its USD name is that of c.ns:x",
            "g.ns__o: not translated, its USD name is that of g.ns:o",
            "c.value: no interface input ns__gain",
            "base: no output ns__o to read",
        ] {
            assert!(text.contains(warning), "no {warning} in:\n{text}");
        }
        assert!(!text.contains("inputs:value.connect"), "{text}");
        assert!(
            !text.contains("inputs:base.connect = </MaterialX/Materials/m/g"),
            "{text}"
        );
    }

    /// A material's input is that of the first of its shader nodes' inputs
    /// and their nodedefs' inputs whose names make its USD name. An output a
    /// nodedef or a node graph leaves out drives no material output and
    /// selects no shader node.
    #[test]
    fn port_collision_material() {
        let text = translated(
            r#"<materialx version="1.39">
                 <nodedef name="ND_s" node="s">
                   <input name="ns:gain" type="float" value="1" />
                   <input name="ns__gain" type="float" value="2" />
                   <output name="ns:o" type="surfaceshader" />
                   <output name="ns__o" type="displacementshader" />
                 </nodedef>
                 <s name="n" type="surfaceshader" nodedef="ND_s"><input name="ns__gain" type="float" value="7" /></s>
                 <surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="n" /></surfacematerial>
                 <nodegraph name="g">
                   <standard_surface name="a" type="surfaceshader" />
                   <standard_surface name="b" type="surfaceshader" />
                   <output name="ns:o" type="surfaceshader" nodename="a" />
                   <output name="ns__o" type="surfaceshader" nodename="b" />
                 </nodegraph>
                 <surfacematerial name="m2" type="material"><input name="surfaceshader" type="surfaceshader" nodegraph="g" output="ns__o" /></surfacematerial>
               </materialx>"#,
        );
        assert!(text.contains("float inputs:ns__gain\n"), "{text}");
        assert!(!text.contains("= 7"), "{text}");
        assert!(text.contains("outputs:mtlx:surface"), "{text}");
        assert!(!text.contains("outputs:mtlx:displacement"), "{text}");
        assert!(!text.contains("Shader \"b\""), "{text}");
        for warning in [
            "ND_s.ns__gain: not translated, its USD name is that of ND_s.ns:gain",
            "ND_s.ns__o: not translated, its USD name is that of ND_s.ns:o",
            "ns__gain: not translated, its USD name is that of ns:gain",
        ] {
            assert!(text.contains(warning), "no {warning} in:\n{text}");
        }
    }

    /// A variant's input whose USD name an input of the material's nodedef
    /// has, by another name, is reported and left out.
    #[test]
    fn port_collision_variant() {
        let text = translated(
            r#"<materialx version="1.39">
                 <nodedef name="nd" node="lgt"><input name="ns:gain" type="float" /><output name="out" type="lightshader" /></nodedef>
                 <lgt name="s" type="lightshader" />
                 <surfacematerial name="m" type="material"><input name="lightshader" type="lightshader" nodename="s" /></surfacematerial>
                 <variantset name="a"><variant name="x"><input name="ns__gain" type="float" value="5" /></variant></variantset>
                 <look name="l"><materialassign name="m1" material="m"><variantassign name="v" variantset="a" variant="x" /></materialassign></look>
               </materialx>"#,
        );
        assert!(text.contains(r#"prepend variantSets = "a""#), "{text}");
        assert!(!text.contains("= 5"), "{text}");
        assert!(
            text.contains("ns__gain: not translated, its USD name is that of ns:gain"),
            "{text}"
        );
    }

    /// A custom node's graph has the inputs of its nodedef's chain as its
    /// interface: a derived nodedef's input keeps what its base sets and the
    /// derived one does not, and its samples replace the base's frame by
    /// frame. A node of the graph no nodedef matches exactly is left out.
    #[test]
    fn custom_interface() {
        let text = translated(
            r#"<materialx version="1.39">
                 <nodedef name="ND_base" node="base">
                   <input name="g" type="float" uiname="Gain" valuerange="1,3" valuecurve="1,2,3" />
                   <output name="out" type="float" />
                 </nodedef>
                 <nodedef name="ND_c" node="c" inherit="ND_base">
                   <input name="g" type="float" valuerange="2,2" valuecurve="5" />
                   <output name="out" type="float" />
                 </nodedef>
                 <nodegraph name="NG_c" nodedef="ND_c">
                   <add name="a" type="float"><input name="in1" type="float" interfacename="g" /><input name="bogus" type="float" /></add>
                   <constant name="k" type="float"><input name="value" type="float" value="1" /></constant>
                   <output name="out" type="float" nodename="k" />
                 </nodegraph>
               </materialx>"#,
        );
        assert!(text.contains("def NodeGraph \"ND_c\""), "{text}");
        assert!(text.contains("displayName = \"Gain\""), "{text}");
        assert!(
            text.contains("1: 1,\n                2: 5,\n                3: 3,"),
            "{text}"
        );
        assert!(!text.contains("def Shader \"a\""), "{text}");
        assert!(text.contains("def Shader \"k\""), "{text}");
    }

    /// Shader nodes of node graphs read as C++ reads them are reported where
    /// that misleads: one sharing the implementation of another of its
    /// name, and one whose input reads a node of the document's own.
    #[test]
    fn graph_shaders_reported() {
        let text = translated(
            r#"<materialx version="1.39">
                 <constant name="c" type="color3"><input name="value" type="color3" value="0, 0, 1" /></constant>
                 <nodegraph name="g1">
                   <constant name="c" type="color3"><input name="value" type="color3" value="1, 0, 0" /></constant>
                   <standard_surface name="sr" type="surfaceshader"><input name="base_color" type="color3" nodename="c" /></standard_surface>
                   <output name="o" type="surfaceshader" nodename="sr" />
                 </nodegraph>
                 <nodegraph name="g2">
                   <UsdPreviewSurface name="sr" type="surfaceshader" />
                   <output name="o" type="surfaceshader" nodename="sr" />
                 </nodegraph>
                 <surfacematerial name="m1" type="material"><input name="surfaceshader" type="surfaceshader" nodegraph="g1" output="o" /></surfacematerial>
                 <surfacematerial name="m2" type="material"><input name="surfaceshader" type="surfaceshader" nodegraph="g2" output="o" /></surfacematerial>
               </materialx>"#,
        );
        for warning in [
            "sr.base_color: reads the node c of the document's own nodes, not of its node graph, as in usdMtlx",
            "sr: shares the implementation of another shader node of its name, of another nodedef, as in usdMtlx",
        ] {
            assert!(text.contains(warning), "no {warning} in:\n{text}");
        }
    }

    /// Looks and collections whose names make one USD name, an include of no
    /// collection, and collections of a document with no look are reported.
    #[test]
    fn looks_reported() {
        let text = translated(&light(
            "",
            r#"<collection name="c.x" includegeom="/a, ../../../b" includecollection="missing" />
               <collection name="c_x" includegeom="/b" />
               <look name="l.a"><materialassign name="ma" material="m" collection="c.x" /></look>
               <look name="l_a"><materialassign name="mb" material="m" /></look>"#,
        ));
        assert!(
            text.contains("prepend rel collection:c_x:includes = </MaterialX/Collections/a>"),
            "{text}"
        );
        assert!(!text.contains("/MaterialX/Collections/b"), "{text}");
        assert!(!text.contains("def \"mb\""), "{text}");
        for warning in [
            "collection:c_x:includes: ../../../b is not a USD path, and is left out",
            "c.x: no collection missing to include",
            "c_x: not translated, its USD name is that of c.x",
            "l_a: not translated, its USD name is that of l.a",
        ] {
            assert!(text.contains(warning), "no {warning} in:\n{text}");
        }
        let text = translated(&light("", r#"<collection name="c" includegeom="/a" />"#));
        assert!(
            text.contains("<collection> elements are not translated in a document with no <look>"),
            "{text}"
        );
    }

    /// A light shader node of a material, with `inputs`, as a document with
    /// `rest` after it.
    fn light(inputs: &str, rest: &str) -> String {
        format!(
            r#"<materialx version="1.39">
                 <nodedef name="nd" node="lgt"><input name="gain" type="float" /><output name="out" type="lightshader" /></nodedef>
                 <lgt name="s" type="lightshader">{inputs}</lgt>
                 <surfacematerial name="m" type="material"><input name="lightshader" type="lightshader" nodename="s" /></surfacematerial>
                 {rest}
               </materialx>"#
        )
    }

    /// A curve that does not fit its range, or holds no number, is
    /// reported and left out.
    #[test]
    fn curves_checked() {
        for (attrs, warning) in [
            (
                r#"valuerange="1,3" valuecurve="1,2""#,
                "gain: its valuerange 1,3 does not fit its 2 values; its valuecurve is left out",
            ),
            (
                r#"valuerange="3,1" valuecurve="1,2,3""#,
                "gain: its valuerange 3,1 ends before it starts; its valuecurve is left out",
            ),
            (
                r#"valuerange="1" valuecurve="1""#,
                "gain: its valuerange 1 is not two frames; its valuecurve is left out",
            ),
            (
                r#"valuerange="1,2" valuecurve="a,b""#,
                "gain: its valuecurve a,b does not read",
            ),
        ] {
            let text = translated(&light(&format!(r#"<input name="gain" type="float" {attrs} />"#), ""));
            assert!(!text.contains("timeSamples"), "{text}");
            assert!(text.contains(warning), "no {warning} in:\n{text}");
        }
    }

    /// A look that inherits from itself fails the read.
    #[test]
    fn look_cycle_fails() {
        let text = light("", r#"<look name="a" inherit="b" /><look name="b" inherit="a" />"#);
        let doc = document::parse(&text, "t", &mut |_| Ok(document::Included::Unfound)).expect("parses");
        assert!(matches!(translate(&doc), Err(ReadError::LookCycle { .. })));
    }

    /// A variant set is listed on a material once, last for the variant
    /// added last, and a selection names a variant of any set with one of
    /// its name.
    #[test]
    fn variant_sets_reordered() {
        let text = translated(&light(
            "",
            r#"<variantset name="a"><variant name="x"><input name="gain" type="float" value="1" /></variant></variantset>
               <variantset name="b"><variant name="x"><input name="gain" type="float" value="2" /></variant>
                                     <variant name="y"><input name="gain" type="float" value="3" /></variant></variantset>
               <look name="l">
                 <materialassign name="m1" material="m"><variantassign name="v" variantset="b" variant="y" /></materialassign>
                 <materialassign name="m2" material="m"><variantassign name="v" variantset="a" variant="x" /></materialassign>
               </look>"#,
        ));
        assert!(text.contains(r#"prepend variantSets = ["a", "b"]"#), "{text}");
        for value in ["= 1", "= 2", "= 3"] {
            assert!(text.contains(&format!("float inputs:gain {value}")), "{text}");
        }
    }

    /// A document with no material is a layer with no prim.
    #[test]
    fn empty_document() {
        let text = translated(r#"<materialx version="1.39"><constant name="c" type="float" /></materialx>"#);
        assert!(!text.contains("def "), "{text}");
    }
}
