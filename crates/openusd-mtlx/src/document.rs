//! A MaterialX document as the translation reads it: its nodes, node graphs
//! and outputs, with the attributes `usdMtlx` carries into USD.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashSet};
use std::io;
use std::str::Utf8Error;

use openusd::sdf;

use crate::node_defs::NodeDef;

mod upgrade;

/// A parsed `.mtlx` document.
#[derive(Debug, Default)]
pub(crate) struct Document {
    /// The `version` the document declares.
    pub version: String,
    /// The document's `colorspace`.
    pub color_space: Option<String>,
    /// The document's `fileprefix`.
    pub file_prefix: Option<String>,
    /// The document's `cms`, its colour management system.
    pub cms: Option<String>,
    /// The document's `cmsconfig`, the configuration of its `cms`.
    pub cms_config: Option<String>,
    /// The document's `geomprefix`.
    pub geom_prefix: Option<String>,
    /// The document's `namespace`, which qualifies the names of its elements
    /// in a document including it.
    pub namespace: Option<String>,
    /// The nodes at the document's own level, in document order.
    pub nodes: Vec<Node>,
    /// The `<nodegraph>`s.
    pub graphs: Vec<Graph>,
    /// The `<output>`s at the document's own level.
    pub outputs: Vec<Output>,
    /// The `<nodedef>`s the document declares.
    pub node_defs: Vec<NodeDef>,
    /// The `<typedef>`s the document declares.
    pub type_defs: Vec<TypeDef>,
    /// The `<implementation>`s the document declares.
    pub implementations: Vec<Implementation>,
    /// The position the next node graph or implementation takes in
    /// document order.
    pub next_position: usize,
    /// The `<variantset>`s.
    pub variant_sets: Vec<VariantSet>,
    /// The `<collection>`s.
    pub collections: Vec<Collection>,
    /// The `<look>`s.
    pub looks: Vec<Look>,
    /// What the read left out: one entry per kind of element the
    /// translation has no counterpart for (`<propertyset>`, …), and one per
    /// element skipped, for the layer's warnings.
    pub skipped: Vec<String>,
}

/// A `<typedef>`: a type a document declares.
#[derive(Debug)]
pub(crate) struct TypeDef {
    pub name: String,
    /// What its values are (`shader`, `color`).
    pub semantic: Option<String>,
    /// For a shader type, what it shades (`surface`, `volume`).
    pub context: Option<String>,
}

/// An `<implementation>`: how a nodedef is implemented, by a node graph or
/// by source code of a target.
#[derive(Debug, Default)]
pub(crate) struct Implementation {
    pub name: String,
    /// The nodedef it implements.
    pub node_def: Option<String>,
    /// The node graph implementing the nodedef, where it names one.
    pub node_graph: Option<String>,
    /// Its own `namespace`, or that of the document it is read from, which
    /// qualifies the names of its nodedef and node graph where they are
    /// looked up.
    pub namespace: Option<String>,
    /// Its place in document order among the node graphs and
    /// implementations, which decides the nodedef's implementation.
    pub position: usize,
}

/// A `<nodegraph>`.
#[derive(Debug, Default)]
pub(crate) struct Graph {
    pub name: String,
    /// Its place in document order among the node graphs and
    /// implementations, which decides a nodedef's implementation.
    pub position: usize,
    /// The nodedef the graph implements, for a custom node's graph.
    pub node_def: Option<String>,
    /// The namespace of the document it is read from, which qualifies the
    /// name of its nodedef where that is looked up.
    pub namespace: Option<String>,
    pub color_space: Option<String>,
    pub file_prefix: Option<String>,
    pub doc: Option<String>,
    /// The graph's interface inputs.
    pub inputs: Vec<Input>,
    pub nodes: Vec<Node>,
    pub outputs: Vec<Output>,
}

/// A node: an element whose tag is its category.
#[derive(Debug, Default)]
pub(crate) struct Node {
    pub category: String,
    pub name: String,
    /// The `type` it is instantiated with (`color3`, `BSDF`, `multioutput`).
    pub type_name: String,
    pub version: Option<String>,
    /// The `nodedef` it names, when it names one.
    pub node_def: Option<String>,
    /// The targets it is written for, set apart by commas or spaces: the
    /// nodedef it instantiates shares one where both name any.
    pub target: Option<String>,
    /// The namespace of the document it is read from, which qualifies its
    /// category where a nodedef is looked up for it.
    pub namespace: Option<String>,
    /// The node it inherits from, for a material node.
    pub inherit: Option<String>,
    pub color_space: Option<String>,
    pub file_prefix: Option<String>,
    pub doc: Option<String>,
    pub inputs: Vec<Input>,
    /// Its `<token>`s, as `(name, value)`.
    pub tokens: Vec<(String, String)>,
}

/// An `<input>` of a node, a node graph or a nodedef.
#[derive(Debug, Clone, Default)]
pub(crate) struct Input {
    pub name: String,
    pub type_name: String,
    /// The value it authors, when it holds one.
    pub value: Option<String>,
    /// The values it takes over the frames of its `valuerange`.
    pub value_curve: Option<String>,
    /// The first and last frame of its `valuecurve`.
    pub value_range: Option<String>,
    /// The node it reads, at its own level.
    pub node_name: Option<String>,
    /// The node graph it reads an output of.
    pub node_graph: Option<String>,
    /// The output it reads, of `nodename`'s node or `nodegraph`'s graph.
    pub output: Option<String>,
    /// The enclosing graph's interface input it reads.
    pub interface_name: Option<String>,
    /// The channels it reads of its source, a swizzle.
    pub channels: Option<String>,
    /// The member it reads of its source.
    pub member: Option<String>,
    pub color_space: Option<String>,
    pub file_prefix: Option<String>,
    pub doc: Option<String>,
    pub help_text: Option<String>,
    /// The values its `enum` lists.
    pub enums: Vec<String>,
    pub ui_folder: Option<String>,
    pub ui_name: Option<String>,
}

/// An `<output>` of a node graph or of the document.
#[derive(Debug, Default)]
pub(crate) struct Output {
    pub name: String,
    pub type_name: String,
    pub node_name: Option<String>,
    /// The output of `nodename`'s node it forwards.
    pub output: Option<String>,
    /// The channels it forwards of its source, a swizzle a 1.38 document
    /// authors.
    pub channels: Option<String>,
    pub doc: Option<String>,
}

/// A `<variantset>`: the variants a material assign selects among, each a
/// set of values for a material's inputs.
#[derive(Debug, Default)]
pub(crate) struct VariantSet {
    pub name: String,
    pub color_space: Option<String>,
    pub file_prefix: Option<String>,
    pub variants: Vec<Variant>,
}

/// A `<variant>` of a variant set.
#[derive(Debug, Default)]
pub(crate) struct Variant {
    pub name: String,
    pub color_space: Option<String>,
    pub file_prefix: Option<String>,
    /// The values it gives, its `<input>`s and `<token>`s.
    pub inputs: Vec<Input>,
}

/// A `<collection>`: geometry named by path, and the collections it
/// includes.
#[derive(Debug, Default)]
pub(crate) struct Collection {
    pub name: String,
    pub include_geom: Option<String>,
    pub exclude_geom: Option<String>,
    /// The collections it includes, by name.
    pub include_collection: Option<String>,
    pub geom_prefix: Option<String>,
    pub doc: Option<String>,
}

/// A `<look>`: materials assigned to geometry.
#[derive(Debug, Default)]
pub(crate) struct Look {
    pub name: String,
    /// The look it inherits from.
    pub inherit: Option<String>,
    /// The namespace of the document it is read from, which qualifies the
    /// name of the look it inherits from where that is looked up.
    pub namespace: Option<String>,
    pub doc: Option<String>,
    pub geom_prefix: Option<String>,
    /// Its `<materialassign>`s.
    pub assigns: Vec<MaterialAssign>,
}

/// A `<materialassign>` of a look.
#[derive(Debug, Default)]
pub(crate) struct MaterialAssign {
    pub name: String,
    /// The material node it assigns.
    pub material: Option<String>,
    /// The collection it assigns the material to.
    pub collection: Option<String>,
    /// The geometry it assigns the material to, where it names no
    /// collection.
    pub geom: Option<String>,
    pub geom_prefix: Option<String>,
    pub doc: Option<String>,
    /// Its `<variantassign>`s: variant set → the variant it selects, the
    /// last one naming the set (C++ `VariantAssignments::_Get`).
    pub variants: BTreeMap<String, String>,
}

impl Document {
    /// The node graph called `name`.
    pub fn graph(&self, name: &str) -> Option<&Graph> {
        self.graphs.iter().find(|g| g.name == name)
    }

    /// The node called `name` at the document's own level.
    pub fn node(&self, name: &str) -> Option<&Node> {
        self.nodes.iter().find(|n| n.name == name)
    }

    /// The `context` of the type called `name`, where a `<typedef>` of the
    /// document gives it the `shader` semantic (MaterialX
    /// `Document::getTypeDef`): what a shader of the type shades, empty
    /// where the typedef does not say.
    pub fn shader_context(&self, name: &str) -> Option<&str> {
        self.type_defs
            .iter()
            .find(|def| def.name == name)
            .filter(|def| def.semantic.as_deref() == Some("shader"))
            .map(|def| def.context.as_deref().unwrap_or_default())
    }

    /// Rewrites each `filename` value the document's nodes, node graphs,
    /// variants and nodedefs author as `anchor` gives it, its `fileprefix` folded in first, for a
    /// document about to be imported by one that sits elsewhere: the layer
    /// anchors every asset path at the document that was opened.
    pub(crate) fn anchor_filenames(&mut self, anchor: &dyn Fn(&str) -> String) {
        let document = self.file_prefix.as_deref();
        for node in &mut self.nodes {
            let outer = node.file_prefix.as_deref().or(document);
            node.inputs.iter_mut().for_each(|input| input.anchor(outer, anchor));
        }
        for graph in &mut self.graphs {
            let outer = graph.file_prefix.as_deref().or(document);
            graph.inputs.iter_mut().for_each(|input| input.anchor(outer, anchor));
            for node in &mut graph.nodes {
                let outer = node.file_prefix.as_deref().or(outer);
                node.inputs.iter_mut().for_each(|input| input.anchor(outer, anchor));
            }
        }
        for set in &mut self.variant_sets {
            let outer = set.file_prefix.as_deref().or(document);
            for variant in &mut set.variants {
                let outer = variant.file_prefix.as_deref().or(outer);
                variant.inputs.iter_mut().for_each(|input| input.anchor(outer, anchor));
            }
        }
        // A custom node's graph takes these as its interface.
        for def in &mut self.node_defs {
            def.interface
                .iter_mut()
                .for_each(|input| input.anchor(document, anchor));
        }
    }

    /// Takes the elements of `library`, a document this one includes
    /// (MaterialX `Document::importLibrary`): each one whose name is not in
    /// `taken`, which then holds it. An element that sets no `fileprefix`,
    /// `colorspace` or `geomprefix` of its own keeps the library's.
    ///
    /// The library's `namespace` qualifies the name of each element it does
    /// not qualify already (MaterialX `getQualifiedName`): `ns:name`. The
    /// elements' references to one another are left as written. A node's
    /// `nodedef` and a look's `inherit` find their element by its qualified
    /// name first (MaterialX `resolveNameReference`); the references C++
    /// looks up by plain name, a `nodename`, a `nodegraph`, a material's or
    /// a nodedef's `inherit`, no longer find theirs, as in C++.
    fn import(&mut self, mut library: Document, taken: &mut HashSet<String>) {
        let namespace = library.namespace.take();
        // Qualifies `name` by `own`, the element's own namespace, or else the
        // library's (MaterialX `getQualifiedName`), and claims it. A name
        // holding a `:` was qualified by a library this one includes, whose
        // namespace it keeps, as the element keeps that library's
        // `namespace` in MaterialX.
        let mut free = |name: &mut String, own: Option<&str>| {
            if let Some(namespace) = own.or(namespace.as_deref())
                && !name.contains(':')
            {
                *name = format!("{namespace}:{name}");
            }
            taken.insert(name.clone())
        };
        for mut node in library.nodes {
            if free(&mut node.name, node.namespace.as_deref()) {
                node.file_prefix = node.file_prefix.or_else(|| library.file_prefix.clone());
                node.color_space = node.color_space.or_else(|| library.color_space.clone());
                self.nodes.push(node);
            }
        }
        // The library's node graphs and implementations come before this
        // document's own, in their order.
        let base = self.next_position;
        self.next_position += library.next_position;
        for mut implementation in library.implementations {
            if free(&mut implementation.name, implementation.namespace.as_deref()) {
                implementation.position += base;
                self.implementations.push(implementation);
            }
        }
        for mut graph in library.graphs {
            if free(&mut graph.name, graph.namespace.as_deref()) {
                graph.position += base;
                graph.file_prefix = graph.file_prefix.or_else(|| library.file_prefix.clone());
                graph.color_space = graph.color_space.or_else(|| library.color_space.clone());
                self.graphs.push(graph);
            }
        }
        library.outputs.retain_mut(|o| free(&mut o.name, None));
        self.outputs.extend(library.outputs);
        library
            .node_defs
            .retain_mut(|d| free(&mut d.name, d.namespace.as_deref()));
        self.node_defs.extend(library.node_defs);
        library.type_defs.retain_mut(|t| free(&mut t.name, None));
        self.type_defs.extend(library.type_defs);
        for mut set in library.variant_sets {
            if free(&mut set.name, None) {
                set.file_prefix = set.file_prefix.or_else(|| library.file_prefix.clone());
                set.color_space = set.color_space.or_else(|| library.color_space.clone());
                self.variant_sets.push(set);
            }
        }
        for mut collection in library.collections {
            if free(&mut collection.name, None) {
                collection.geom_prefix = collection.geom_prefix.or_else(|| library.geom_prefix.clone());
                self.collections.push(collection);
            }
        }
        for mut look in library.looks {
            if free(&mut look.name, look.namespace.as_deref()) {
                look.geom_prefix = look.geom_prefix.or_else(|| library.geom_prefix.clone());
                self.looks.push(look);
            }
        }
        self.skipped.extend(library.skipped);
    }
}

impl Input {
    /// Rewrites the `filename` value the input authors as `anchor` gives
    /// it, with the `fileprefix` in effect folded in first: its own, or
    /// `outer`, that of the elements around it.
    fn anchor(&mut self, outer: Option<&str>, anchor: &dyn Fn(&str) -> String) {
        if self.type_name != "filename" {
            return;
        }
        let Some(value) = &self.value else {
            return;
        };
        let prefix = self.file_prefix.as_deref().or(outer).unwrap_or_default();
        self.value = Some(anchor(&with_prefix(prefix, value)));
        self.file_prefix = Some(String::new());
    }
}

/// `text`, a `filename` value, with the `fileprefix` in effect folded in
/// (MaterialX `flattenFilenames`): an absolute name takes none.
pub(crate) fn with_prefix(prefix: &str, text: &str) -> String {
    match is_absolute(text) {
        true => text.to_owned(),
        false => format!("{prefix}{text}"),
    }
}

/// Whether a `filename` value is absolute: rooted, or on a drive.
pub(crate) fn is_absolute(text: &str) -> bool {
    text.starts_with(['/', '\\']) || matches!(text.get(1..3), Some(":/" | ":\\"))
}

/// Reads the document an `xi:include` names by its `href`, or returns
/// says why it adds none.
pub(crate) type Include<'a> = dyn FnMut(&str) -> Result<Included, ReadError> + 'a;

/// What an `xi:include` brings into the document that holds it.
pub(crate) enum Included {
    /// The document it names.
    Document(Box<Document>),
    /// Nothing: the document it names is included already.
    Already,
    /// Nothing: the document it names cannot be found from the including
    /// one.
    Unfound,
}

/// Why a document could not be read.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum ReadError {
    /// The text is not well-formed XML.
    #[error("{source_name}: {error}")]
    Xml {
        /// Where the text came from.
        source_name: String,
        /// The parser's diagnostic.
        error: roxmltree::Error,
    },
    /// The document's root element is not `<materialx>`.
    #[error("{source_name}: the root element is <{root}>, not <materialx>")]
    NotMaterialX {
        /// Where the text came from.
        source_name: String,
        /// The root element's tag.
        root: String,
    },
    /// A document is not UTF-8 text.
    #[error("{source_name}: {error}")]
    Encoding {
        /// Where the bytes came from.
        source_name: String,
        /// Where the text stops being UTF-8.
        error: Utf8Error,
    },
    /// A document could not be opened.
    #[error("{source_name}: {error}")]
    Open {
        /// The document.
        source_name: String,
        /// Why it did not open.
        error: io::Error,
    },
    /// A document an `xi:include` names does not resolve.
    #[error("{source_name}: the included document {href} does not resolve")]
    IncludeUnresolved {
        /// The including document.
        source_name: String,
        /// The `href` of the include.
        href: String,
    },
    /// A look inherits from itself, directly or through the looks it
    /// inherits from, which fails the read in C++ `usdMtlx`.
    #[error("the look {look} inherits from itself")]
    LookCycle {
        /// A look on the cycle.
        look: String,
    },
    /// A document's includes nest deeper than MaterialX reads.
    #[error("{source_name}: including {href} nests too deep")]
    IncludeDepth {
        /// The including document.
        source_name: String,
        /// The `href` of the include one level too deep.
        href: String,
    },
    /// A document includes itself, directly or through its includes.
    #[error("{source_name}: including {href} forms a cycle")]
    IncludeCycle {
        /// The including document.
        source_name: String,
        /// The `href` of the include that closes the cycle.
        href: String,
    },
    /// The translated layer could not be authored.
    #[error(transparent)]
    Authoring(#[from] sdf::AuthoringError),
    /// A translated name does not form a path.
    #[error(transparent)]
    Path(#[from] sdf::PathParseError),
}

/// The elements of a document or node graph that are not nodes. Those the
/// translation reads are handled by name; the others are left out.
const NOT_NODES: &[&str] = &[
    "nodegraph",
    "nodedef",
    "implementation",
    "typedef",
    "output",
    "input",
    "token",
    "look",
    "lookgroup",
    "collection",
    "geominfo",
    "geompropdef",
    "propertyset",
    "variantset",
    "backdrop",
    "unitdef",
    "unittypedef",
    "targetdef",
    "attributedef",
    "comment",
];

/// The elements left out that carry meaning, reported in the layer's
/// warnings.
const REPORTED: &[&str] = &[
    // A material of a document older than MaterialX 1.38.
    "material",
    "lookgroup",
    "geominfo",
    "propertyset",
];

/// `name` qualified by `namespace` (MaterialX `Element::getQualifiedName`):
/// `namespace:name`, or `name` itself where it is qualified by `namespace`
/// already or there is no namespace.
pub(crate) fn qualified<'a>(namespace: Option<&str>, name: &'a str) -> Cow<'a, str> {
    match namespace {
        Some(namespace) if name.strip_prefix(namespace).is_none_or(|rest| !rest.starts_with(':')) => {
            Cow::Owned(format!("{namespace}:{name}"))
        }
        _ => Cow::Borrowed(name),
    }
}

/// The namespace of an `xi:include` element.
const XINCLUDE: &str = "http://www.w3.org/2001/XInclude";

/// How an `xi:include` element opens, as MaterialX writes and matches it.
const INCLUDE_TAG: &str = "<xi:include";

/// Parses `text`, read from `source_name`, reading each document it
/// includes through `include`.
///
/// The elements of an included document come first and keep their names,
/// as MaterialX reads the includes before the document's own elements. An
/// element of `text` that repeats one of those names is left out.
pub(crate) fn parse(text: &str, source_name: &str, include: &mut Include<'_>) -> Result<Document, ReadError> {
    let text = lenient(text);
    let options = roxmltree::ParsingOptions {
        allow_dtd: true,
        ..roxmltree::ParsingOptions::default()
    };
    let xml = roxmltree::Document::parse_with_options(&text, options).map_err(|error| ReadError::Xml {
        source_name: source_name.to_owned(),
        error,
    })?;
    let root = xml.root_element();
    if root.tag_name().name() != "materialx" {
        return Err(ReadError::NotMaterialX {
            source_name: source_name.to_owned(),
            root: root.tag_name().name().to_owned(),
        });
    }
    // TODO: upgrade a document older than 1.38 as MaterialX does on read
    // (`Document::upgradeVersion`): `<material>` and `<shaderref>` elements,
    // renamed nodes and inputs.
    let mut doc = Document {
        version: root.attribute("version").unwrap_or("1.39").to_owned(),
        color_space: attr(root, "colorspace"),
        file_prefix: attr(root, "fileprefix"),
        cms: attr(root, "cms"),
        cms_config: attr(root, "cmsconfig"),
        geom_prefix: attr(root, "geomprefix"),
        namespace: filled(root, "namespace"),
        ..Document::default()
    };
    let mut skipped = Vec::new();
    let mut taken = HashSet::new();
    for el in root.children().filter(is_include) {
        let href = el.attribute("href").unwrap_or_default();
        match include(href)? {
            Included::Document(library) => doc.import(*library, &mut taken),
            Included::Already => {}
            Included::Unfound => skipped.push(format!(
                "the document {href} is not included: it cannot be found from the including one"
            )),
        }
    }
    for (el, name) in children(root, "the document", taken, &mut skipped) {
        // A prefixed tag (`<ns:nodegraph>`) is a node of that category.
        match category(el).as_str() {
            "nodegraph" => {
                doc.graphs.push(Graph {
                    position: doc.next_position,
                    ..graph(el, name, &mut skipped)
                });
                doc.next_position += 1;
            }
            "implementation" => {
                doc.implementations.push(Implementation {
                    name,
                    node_def: filled(el, "nodedef"),
                    node_graph: filled(el, "nodegraph"),
                    namespace: filled(el, "namespace"),
                    position: doc.next_position,
                });
                doc.next_position += 1;
            }
            "nodedef" => doc.node_defs.push(NodeDef {
                source: Some(source_name.to_owned()),
                ..NodeDef::from_element(el, name, &mut skipped)
            }),
            "typedef" => doc.type_defs.push(TypeDef {
                name,
                semantic: attr(el, "semantic"),
                context: attr(el, "context"),
            }),
            "output" => doc.outputs.push(output(el, name)),
            "variantset" => doc.variant_sets.push(variant_set(el, name, &mut skipped)),
            "collection" => doc.collections.push(collection(el, name)),
            "look" => doc.looks.push(look(el, name, &mut skipped)),
            tag if REPORTED.contains(&tag) => not_translated(tag, &mut skipped),
            tag if NOT_NODES.contains(&tag) => {}
            _ => doc.nodes.push(node(el, name, None, &mut skipped)),
        }
    }
    // The document with what it includes, as MaterialX upgrades it once
    // the includes are imported; before the namespaces, so a node the
    // upgrade adds takes its level's.
    upgrade::upgrade(&mut doc);
    // Each node, nodedef, look and node graph that sets no namespace of its
    // own, and that the document it was included from gave none, takes the
    // nearest around it (MaterialX `getQualifiedName`): a node of a node
    // graph the graph's, any other this document's.
    let namespace = &doc.namespace;
    for graph in &mut doc.graphs {
        if graph.namespace.is_none() {
            graph.namespace.clone_from(namespace);
        }
        for node in &mut graph.nodes {
            if node.namespace.is_none() {
                node.namespace.clone_from(&graph.namespace);
            }
        }
    }
    let nodes = doc.nodes.iter_mut().map(|n| &mut n.namespace);
    let defs = doc.node_defs.iter_mut().map(|d| &mut d.namespace);
    let looks = doc.looks.iter_mut().map(|l| &mut l.namespace);
    let implementations = doc.implementations.iter_mut().map(|i| &mut i.namespace);
    for own in nodes.chain(defs).chain(looks).chain(implementations) {
        if own.is_none() {
            own.clone_from(namespace);
        }
    }
    doc.skipped.extend(skipped);
    Ok(doc)
}

/// The child elements of `el` that MaterialX's reader keeps (its
/// `elementFromXml`), each with its name: every one but an `xi:include`, and
/// but one whose name is in `taken` or an earlier child has, whatever the
/// two are. An unnamed child is named for its tag and a number no sibling
/// has (`constant1`), as MaterialX names it. Each child left out is noted in
/// `notes`, naming `scope`.
pub(crate) fn children<'a, 'input>(
    el: roxmltree::Node<'a, 'input>,
    scope: &str,
    mut taken: HashSet<String>,
    notes: &mut Vec<String>,
) -> Vec<(roxmltree::Node<'a, 'input>, String)> {
    let mut kept = Vec::new();
    for child in el.children().filter(|child| child.is_element() && !is_include(child)) {
        let name = match child.attribute("name").unwrap_or_default() {
            "" => {
                let tag = child.tag_name().name();
                (1u32..)
                    .map(|n| format!("{tag}{n}"))
                    .find(|name| !taken.contains(name))
                    .unwrap_or_default()
            }
            name => name.to_owned(),
        };
        if taken.insert(name.clone()) {
            kept.push((child, name));
        } else {
            notes.push(format!(
                "{scope}: a second element named {name} is ignored, as MaterialX reads the first"
            ));
        }
    }
    kept
}

/// Whether `el` is an `xi:include`.
fn is_include(el: &roxmltree::Node<'_, '_>) -> bool {
    el.tag_name().namespace() == Some(XINCLUDE) && el.tag_name().name() == "include"
}

/// `text` as XML a strict parser reads the way MaterialX's own reader
/// does: inside an attribute value, a `<` escaped (a `<UDIM>` token in a file
/// name) and an `&` that starts no reference; and the `xi` prefix declared
/// on each `xi:include` that no tag before it declares it for, an element
/// MaterialX matches by its tag as written. Any other prefix of a tag
/// (`<ns:foo>`) the tag does not declare itself is declared on it too: a
/// node's category, which MaterialX reads with its prefix.
fn lenient(text: &str) -> Cow<'_, str> {
    /// Where the scan is.
    enum At {
        /// Between tags.
        Content,
        /// Inside a tag, outside its attribute values.
        Tag,
        /// Inside an attribute value closed by this quote.
        Value(u8),
    }
    /// Markup that holds no attribute, as `(opening, closing)`.
    const OPAQUE: &[(&str, &str)] = &[("<!--", "-->"), ("<![CDATA[", "]]>"), ("<?", "?>")];
    const DECLARATION: &str = " xmlns:xi=\"http://www.w3.org/2001/XInclude\"";

    // Whether a tag read so far declares the `xi` prefix.
    let mut declared = false;
    // The root element's tag.
    let mut root: Option<&str> = None;
    let bytes = text.as_bytes();
    let mut out = String::new();
    // Where the text not yet copied to `out` starts.
    let mut pending = 0;
    let mut at = At::Content;
    let mut i = 0;
    while i < bytes.len() {
        match at {
            At::Content if bytes[i] == b'<' => {
                let rest = &text[i..];
                if let Some((opening, closing)) = OPAQUE.iter().find(|(opening, _)| rest.starts_with(opening)) {
                    let body = &rest[opening.len()..];
                    i += opening.len() + body.find(closing).map_or(body.len(), |end| end + closing.len());
                    continue;
                }
                at = At::Tag;
                let head = tag_head(rest);
                let root = *root.get_or_insert(head);
                let include = rest
                    .strip_prefix(INCLUDE_TAG)
                    .is_some_and(|after| after.starts_with(ends_name));
                declared = declared || head.contains("xmlns:xi");
                if !declared && include {
                    let end = i + INCLUDE_TAG.len();
                    out.push_str(&text[pending..end]);
                    out.push_str(DECLARATION);
                    pending = end;
                    i = end;
                    continue;
                }
                // A tag of another prefix that it does not declare itself
                // (`<ns:foo>`, a node of a namespaced category) declares it.
                let name_end = rest[1..].find(ends_name).map_or(rest.len(), |end| end + 1);
                // Declared on this tag, or on the root, which encloses it.
                let declares = |prefix: &str| {
                    [head, root].iter().any(|tag| {
                        tag.match_indices("xmlns:").any(|(at, m)| {
                            tag[at + m.len()..]
                                .strip_prefix(prefix)
                                .is_some_and(|r| r.trim_start().starts_with('='))
                        })
                    })
                };
                if let Some((prefix, _)) = rest[1..name_end].split_once(':')
                    && !prefix.is_empty()
                    && prefix
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
                    && !matches!(prefix, "xi" | "xml" | "xmlns")
                    && !declares(prefix)
                {
                    let end = i + name_end;
                    out.push_str(&text[pending..end]);
                    for piece in [" xmlns:", prefix, "=\"urn:materialx:", prefix, "\""] {
                        out.push_str(piece);
                    }
                    pending = end;
                    i = end;
                    continue;
                }
            }
            At::Tag => match bytes[i] {
                quote @ (b'"' | b'\'') => at = At::Value(quote),
                b'>' => at = At::Content,
                _ => {}
            },
            At::Value(quote) if bytes[i] == quote => at = At::Tag,
            At::Value(_) if bytes[i] == b'<' => {
                out.push_str(&text[pending..i]);
                out.push_str("&lt;");
                pending = i + 1;
            }
            At::Value(_) if bytes[i] == b'&' && !is_reference(&text[i..]) => {
                out.push_str(&text[pending..i]);
                out.push_str("&amp;");
                pending = i + 1;
            }
            At::Content | At::Value(_) => {}
        }
        i += 1;
    }
    if pending == 0 {
        return Cow::Borrowed(text);
    }
    out.push_str(&text[pending..]);
    Cow::Owned(out)
}

/// The text of the tag `rest` starts with, up to its closing `>`, a `>`
/// inside an attribute value read past.
fn tag_head(rest: &str) -> &str {
    let mut quote = None;
    for (at, b) in rest.bytes().enumerate() {
        match (quote, b) {
            (None, b'"' | b'\'') => quote = Some(b),
            (Some(q), _) if b == q => quote = None,
            (None, b'>') => return &rest[..at],
            _ => {}
        }
    }
    rest
}

/// Whether `c` ends the name of a tag.
fn ends_name(c: char) -> bool {
    c.is_ascii_whitespace() || c == '/' || c == '>'
}

/// Whether `text`, which starts at an `&`, starts a character reference or
/// a reference to one of XML's own entities.
fn is_reference(text: &str) -> bool {
    /// The bytes a reference runs to at most, past its `&`: `#x10FFFF;`.
    const LONGEST: usize = 9;
    let Some(end) = text.bytes().skip(1).take(LONGEST).position(|b| b == b';') else {
        return false;
    };
    let name = &text[1..=end];
    match name.strip_prefix('#') {
        Some(code) => match code.strip_prefix('x') {
            Some(hex) => !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()),
            None => !code.is_empty() && code.bytes().all(|b| b.is_ascii_digit()),
        },
        None => matches!(name, "amp" | "lt" | "gt" | "quot" | "apos"),
    }
}

fn attr(el: roxmltree::Node<'_, '_>, name: &str) -> Option<String> {
    el.attribute(name).map(str::to_owned)
}

/// The attribute `name` of `el`, when it holds something.
fn filled(el: roxmltree::Node<'_, '_>, name: &str) -> Option<String> {
    attr(el, name).filter(|value| !value.is_empty())
}

fn graph(el: roxmltree::Node<'_, '_>, name: String, notes: &mut Vec<String>) -> Graph {
    let mut g = Graph {
        name,
        node_def: attr(el, "nodedef"),
        namespace: filled(el, "namespace"),
        color_space: attr(el, "colorspace"),
        file_prefix: attr(el, "fileprefix"),
        doc: filled(el, "doc"),
        ..Graph::default()
    };
    for (child, name) in children(el, &g.name, HashSet::new(), notes) {
        match category(child).as_str() {
            "input" if untyped(child) => {
                notes.push(format!("{}: the input {name} has no type and is left out", g.name));
            }
            "input" => g.inputs.push(input(child, name)),
            "output" => g.outputs.push(output(child, name)),
            tag if NOT_NODES.contains(&tag) => {}
            _ => g.nodes.push(node(child, name, Some(&g.name), notes)),
        }
    }
    g
}

/// The node `el` declares as `name`, in the node graph called `graph` when
/// it is in one.
fn node(el: roxmltree::Node<'_, '_>, name: String, graph: Option<&str>, notes: &mut Vec<String>) -> Node {
    let mut n = Node {
        category: category(el),
        name,
        type_name: el.attribute("type").unwrap_or_default().to_owned(),
        version: filled(el, "version"),
        node_def: attr(el, "nodedef"),
        target: filled(el, "target"),
        namespace: filled(el, "namespace"),
        inherit: filled(el, "inherit"),
        color_space: attr(el, "colorspace"),
        file_prefix: attr(el, "fileprefix"),
        doc: filled(el, "doc"),
        ..Node::default()
    };
    let scope = match graph {
        Some(graph) => format!("{graph}/{}", n.name),
        None => n.name.clone(),
    };
    for (child, name) in children(el, &scope, HashSet::new(), notes) {
        match child.tag_name().name() {
            "input" if untyped(child) => notes.push(format!("{scope}: the input {name} has no type and is left out")),
            "input" => n.inputs.push(input(child, name)),
            "token" => n
                .tokens
                .push((name, child.attribute("value").unwrap_or_default().to_owned())),
            _ => {}
        }
    }
    n
}

/// The category of the node `el`: its tag, with the prefix it is written
/// with (`ns:foo`), which MaterialX reads as a namespace.
fn category(el: roxmltree::Node<'_, '_>) -> String {
    let tag = el.tag_name();
    match tag.namespace().and_then(|uri| el.lookup_prefix(uri)) {
        Some(prefix) => format!("{prefix}:{}", tag.name()),
        None => tag.name().to_owned(),
    }
}

fn variant_set(el: roxmltree::Node<'_, '_>, name: String, notes: &mut Vec<String>) -> VariantSet {
    let mut set = VariantSet {
        name,
        color_space: attr(el, "colorspace"),
        file_prefix: attr(el, "fileprefix"),
        ..VariantSet::default()
    };
    for (child, name) in children(el, &set.name, HashSet::new(), notes) {
        if child.tag_name().name() != "variant" {
            continue;
        }
        let scope = format!("{}/{name}", set.name);
        let mut variant = Variant {
            name,
            color_space: attr(child, "colorspace"),
            file_prefix: attr(child, "fileprefix"),
            ..Variant::default()
        };
        for (value, name) in children(child, &scope, HashSet::new(), notes) {
            match value.tag_name().name() {
                "input" | "token" if untyped(value) => {
                    notes.push(format!("{scope}: the value {name} has no type and is left out"));
                }
                "input" | "token" => variant.inputs.push(input(value, name)),
                _ => {}
            }
        }
        set.variants.push(variant);
    }
    set
}

fn collection(el: roxmltree::Node<'_, '_>, name: String) -> Collection {
    Collection {
        name,
        include_geom: filled(el, "includegeom"),
        exclude_geom: filled(el, "excludegeom"),
        include_collection: filled(el, "includecollection"),
        geom_prefix: attr(el, "geomprefix"),
        doc: filled(el, "doc"),
    }
}

/// The look `el` declares as `name`. A `<variantassign>` of the look itself
/// is noted and left out, as C++ `usdMtlx` leaves it out of every material
/// assign's selections.
fn look(el: roxmltree::Node<'_, '_>, name: String, notes: &mut Vec<String>) -> Look {
    let mut look = Look {
        name,
        inherit: filled(el, "inherit"),
        namespace: filled(el, "namespace"),
        doc: filled(el, "doc"),
        geom_prefix: attr(el, "geomprefix"),
        ..Look::default()
    };
    for (child, name) in children(el, &look.name, HashSet::new(), notes) {
        match child.tag_name().name() {
            "materialassign" => {
                let scope = format!("{}/{name}", look.name);
                let variants = children(child, &scope, HashSet::new(), notes)
                    .into_iter()
                    .filter(|(assign, _)| assign.tag_name().name() == "variantassign")
                    .map(|(assign, _)| {
                        let attr = |name| assign.attribute(name).unwrap_or_default().to_owned();
                        (attr("variantset"), attr("variant"))
                    })
                    .collect();
                look.assigns.push(MaterialAssign {
                    name,
                    material: filled(child, "material"),
                    collection: filled(child, "collection"),
                    geom: filled(child, "geom"),
                    geom_prefix: attr(child, "geomprefix"),
                    doc: filled(child, "doc"),
                    variants,
                });
            }
            "variantassign" => notes.push(format!(
                "{}: the look's own variant assignment {name} selects no variant, as in usdMtlx",
                look.name
            )),
            tag => not_translated(tag, notes),
        }
    }
    look
}

/// Notes, once, that `<tag>` elements are left out.
fn not_translated(tag: &str, notes: &mut Vec<String>) {
    let note = format!("<{tag}> elements are not translated");
    if !notes.contains(&note) {
        notes.push(note);
    }
}

/// Whether `el` declares no `type`. C++ `usdMtlx` skips such an input.
pub(crate) fn untyped(el: roxmltree::Node<'_, '_>) -> bool {
    el.attribute("type").unwrap_or_default().is_empty()
}

pub(crate) fn input(el: roxmltree::Node<'_, '_>, name: String) -> Input {
    Input {
        name,
        type_name: el.attribute("type").unwrap_or_default().to_owned(),
        value: filled(el, "value"),
        value_curve: filled(el, "valuecurve"),
        value_range: filled(el, "valuerange"),
        node_name: filled(el, "nodename"),
        node_graph: filled(el, "nodegraph"),
        output: filled(el, "output"),
        interface_name: filled(el, "interfacename"),
        channels: filled(el, "channels"),
        member: filled(el, "member"),
        color_space: attr(el, "colorspace"),
        file_prefix: attr(el, "fileprefix"),
        doc: filled(el, "doc"),
        help_text: filled(el, "helptext"),
        enums: el
            .attribute("enum")
            .into_iter()
            .flat_map(|list| list.split(','))
            .map(|value| value.trim().to_owned())
            .filter(|value| !value.is_empty())
            .collect(),
        ui_folder: filled(el, "uifolder"),
        ui_name: filled(el, "uiname"),
    }
}

fn output(el: roxmltree::Node<'_, '_>, name: String) -> Output {
    Output {
        name,
        type_name: el.attribute("type").unwrap_or_default().to_owned(),
        node_name: filled(el, "nodename"),
        output: filled(el, "output"),
        channels: filled(el, "channels"),
        doc: filled(el, "doc"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `text` parsed as a document with no location.
    fn read(text: &str) -> Result<Document, ReadError> {
        parse(text, "t", &mut |_| Ok(Included::Unfound))
    }

    #[test]
    fn udim_reads_back() {
        let doc = read(
            r#"<materialx version="1.38"><image name="i" type="color3"><input name="file" type="filename" value="a.<UDIM>.png" /></image></materialx>"#,
        )
        .expect("parses");
        let file = &doc.nodes[0].inputs[0];
        assert_eq!(file.value.as_deref(), Some("a.<UDIM>.png"));
    }

    /// Any `<` in an attribute value reads back, in either quote, as does an
    /// `&` beside a reference, and a comment holding quotes and tags, or a
    /// document type, changes nothing after it.
    #[test]
    fn angle_in_value() {
        let doc = read(
            r#"<!DOCTYPE materialx><materialx version="1.38"><!-- a "<b" --><image name="i" type="color3"><input name="file" type="filename" value="<diff_albedo>" /><input name='x' type='string' value='a<"b' /><input name="y" type="string" value="wood & metal &amp; &#65;" /></image></materialx>"#,
        )
        .expect("parses");
        let inputs = &doc.nodes[0].inputs;
        assert_eq!(inputs[0].value.as_deref(), Some("<diff_albedo>"));
        assert_eq!(inputs[1].value.as_deref(), Some("a<\"b"));
        assert_eq!(inputs[2].value.as_deref(), Some("wood & metal & A"));
    }

    /// A node written with a prefix no declaration names, inside a node
    /// graph too, is of the category the prefix qualifies.
    #[test]
    fn undeclared_prefix() {
        let doc = read(
            r#"<materialx version="1.39"><ns:foo name="a" type="float" /><nodegraph name="g"><ns:bar name="b" type="float"></ns:bar></nodegraph></materialx>"#,
        )
        .expect("parses");
        assert_eq!(doc.nodes[0].category, "ns:foo");
        assert_eq!(doc.graphs[0].nodes[0].category, "ns:bar");
        // A declaration the tag or the root holds stands, whatever its
        // spacing or an attribute value holding `>` before it; a prefixed
        // tag of a built-in element's name is a node.
        let doc = read(
            r#"<materialx version="1.39" xmlns:r="urn:r"><ns:foo doc="a>b" xmlns:ns = "urn:ns" name="a" type="float" /><r:baz name="b" type="float" /><ns:nodegraph name="c" type="float" /></materialx>"#,
        )
        .expect("parses");
        let categories: Vec<_> = doc.nodes.iter().map(|n| n.category.as_str()).collect();
        assert_eq!(categories, ["ns:foo", "r:baz", "ns:nodegraph"]);
        assert!(doc.graphs.is_empty());
    }

    /// A look reads with its material assigns and their variant
    /// assignments; what it holds besides is reported.
    #[test]
    fn looks_parse() {
        let doc = read(
            r#"<materialx version="1.39" geomprefix="/G">
                 <variantset name="vs"><variant name="v"><input name="x" type="float" value="1" /><input name="y" value="2" /></variant></variantset>
                 <collection name="c" includegeom="/a, /b" />
                 <look name="l" inherit="base">
                   <variantassign name="la" variantset="vs" variant="v" />
                   <materialassign name="ma" material="m" collection="c">
                     <variantassign name="va" variantset="vs" variant="v" />
                   </materialassign>
                   <visibility name="vis" />
                 </look>
               </materialx>"#,
        )
        .expect("parses");
        assert_eq!(doc.geom_prefix.as_deref(), Some("/G"));
        let variant = &doc.variant_sets[0].variants[0];
        assert_eq!((variant.name.as_str(), variant.inputs.len()), ("v", 1));
        assert_eq!(doc.collections[0].include_geom.as_deref(), Some("/a, /b"));
        let look = &doc.looks[0];
        assert_eq!(look.inherit.as_deref(), Some("base"));
        let assign = &look.assigns[0];
        assert_eq!(assign.material.as_deref(), Some("m"));
        assert_eq!(assign.variants, BTreeMap::from([("vs".to_owned(), "v".to_owned())]));
        assert_eq!(
            doc.skipped,
            [
                "vs/v: the value y has no type and is left out",
                "l: the look's own variant assignment la selects no variant, as in usdMtlx",
                "<visibility> elements are not translated",
            ]
        );
    }

    #[test]
    fn first_input_wins() {
        let doc = read(
            r#"<materialx version="1.39">
                 <constant name="c" type="color3"><input name="value" type="color3" value="1, 0, 0" /></constant>
                 <open_pbr_surface name="s" type="surfaceshader">
                   <input name="base_color" type="color3" value="0, 0, 1" />
                   <input name="base_color" type="color3" nodename="c" />
                 </open_pbr_surface>
               </materialx>"#,
        )
        .expect("parses");
        let inputs = &doc.nodes[1].inputs;
        assert_eq!(inputs.len(), 1);
        assert_eq!(inputs[0].value.as_deref(), Some("0, 0, 1"));
        assert!(inputs[0].node_name.is_none());
        assert_eq!(
            doc.skipped,
            ["s: a second element named base_color is ignored, as MaterialX reads the first"]
        );
    }

    /// The prefix an `xi:include` lacks is declared for it though a comment
    /// spells the declaration, and an input with no type is left out.
    #[test]
    fn comment_declares_nothing() {
        let doc = read(
            r#"<!-- no xmlns:xi here --><materialx version="1.39"><xi:include href="lib.mtlx" /><constant name="c" type="float"><input name="value" value="3" /></constant></materialx>"#,
        )
        .expect("parses");
        assert!(doc.nodes[0].inputs.is_empty());
        assert_eq!(doc.skipped.len(), 2, "{:?}", doc.skipped);
        assert_eq!(doc.skipped[1], "c: the input value has no type and is left out");
    }

    /// A name is taken by the first element of any kind, and an unnamed
    /// element is named for its tag.
    #[test]
    fn first_of_any_kind() {
        let doc = read(
            r#"<materialx version="1.39">
                 <constant name="a" type="float" />
                 <nodegraph name="a" />
                 <constant type="float" />
                 <constant type="float" />
               </materialx>"#,
        )
        .expect("parses");
        assert!(doc.graphs.is_empty());
        let names: Vec<_> = doc.nodes.iter().map(|n| n.name.as_str()).collect();
        assert_eq!(names, ["a", "constant1", "constant2"]);
        assert_eq!(
            doc.skipped,
            ["the document: a second element named a is ignored, as MaterialX reads the first"]
        );
    }

    /// An `xi:include` is no node, whether or not the document declares the
    /// prefix, and is reported where the document has no location.
    #[test]
    fn include_reported() {
        for root in [
            r#"<materialx version="1.38">"#,
            r#"<materialx version="1.38" xmlns:xi="http://www.w3.org/2001/XInclude">"#,
        ] {
            let doc = read(&format!(r#"{root}<xi:include href="lib.mtlx" /></materialx>"#)).expect("parses");
            assert!(doc.nodes.is_empty());
            assert_eq!(
                doc.skipped,
                ["the document lib.mtlx is not included: it cannot be found from the including one"]
            );
        }
    }

    /// An included document's elements come first and keep their names, and
    /// take its `fileprefix` and `colorspace` where they set none.
    #[test]
    fn include_imports() {
        let mut include = |href: &str| {
            assert_eq!(href, "lib.mtlx");
            read(
                r#"<materialx version="1.39" fileprefix="lib/" colorspace="acescg">
                     <image name="a" type="color3" />
                     <image name="b" type="color3" fileprefix="own/" />
                   </materialx>"#,
            )
            .map(|library| Included::Document(Box::new(library)))
        };
        let doc = parse(
            r#"<materialx version="1.39">
                 <constant name="a" type="float" />
                 <constant name="c" type="float" />
                 <xi:include href="lib.mtlx" />
               </materialx>"#,
            "t",
            &mut include,
        )
        .expect("parses");
        let nodes: Vec<_> = doc
            .nodes
            .iter()
            .map(|n| (n.name.as_str(), n.category.as_str(), n.file_prefix.as_deref()))
            .collect();
        assert_eq!(
            nodes,
            [
                ("a", "image", Some("lib/")),
                ("b", "image", Some("own/")),
                ("c", "constant", None)
            ]
        );
        assert_eq!(doc.nodes[0].color_space.as_deref(), Some("acescg"));
        assert_eq!(
            doc.skipped,
            ["the document: a second element named a is ignored, as MaterialX reads the first"]
        );
    }

    /// An included element's own `namespace` qualifies its name where the
    /// document's would, and a node of a node graph takes the graph's.
    #[test]
    fn own_namespace() {
        let mut include = |_: &str| {
            read(
                r#"<materialx version="1.39" namespace="ns">
                     <image name="a" type="color3" />
                     <image name="b" type="color3" namespace="alt" />
                     <nodegraph name="g" namespace="gns"><foo name="n" type="float" /></nodegraph>
                   </materialx>"#,
            )
            .map(|library| Included::Document(Box::new(library)))
        };
        let doc = parse(
            r#"<materialx version="1.39"><xi:include href="lib.mtlx" /></materialx>"#,
            "t",
            &mut include,
        )
        .expect("parses");
        let names: Vec<_> = doc.nodes.iter().map(|n| n.name.as_str()).collect();
        assert_eq!(names, ["ns:a", "alt:b"]);
        assert_eq!(doc.graphs[0].name, "gns:g");
        assert_eq!(doc.graphs[0].nodes[0].namespace.as_deref(), Some("gns"));
    }

    #[test]
    fn not_materialx() {
        assert!(matches!(read("<x/>"), Err(ReadError::NotMaterialX { .. })));
        assert!(matches!(read("<materialx"), Err(ReadError::Xml { .. })));
    }

    /// A name is qualified by a namespace that does not qualify it already.
    #[test]
    fn names_qualified() {
        assert_eq!(qualified(None, "foo"), "foo");
        assert_eq!(qualified(Some("ns"), "foo"), "ns:foo");
        assert_eq!(qualified(Some("ns"), "ns:foo"), "ns:foo");
        assert_eq!(qualified(Some("ns"), "nsx:foo"), "ns:nsx:foo");
    }
}
