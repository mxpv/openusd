//! The `material` data of `Material` prims and of lights: shading networks
//! by render context, as `UsdImagingDataSourceMaterial` builds them.
//!
//! A material names one context per namespace of its authored outputs
//! (`outputs:surface` is the universal context `""`, `outputs:mtlx:surface`
//! is `mtlx`), and always `__all`. A named context walks upstream from its
//! terminals through the shader outputs that produce their values (so node
//! graphs' outputs and interface inputs are followed) and drops a connection
//! to a prim the stage does not hold, as UsdShade's walk does. `__all` holds
//! every `Shader` under the material, connected or not, and keeps each
//! terminal's namespaced name. Nodes are named by their path relative to the
//! material, a node outside it by its absolute path.
//!
//! Each network also carries `interface` (the material's inputs, each with
//! the node inputs it feeds) and `config` (its `config:*` attributes).
//!
//! A light's network has the fixed terminal `light` and one node, the light
//! prim itself, named by its absolute path; its contexts are `""`, `__all`
//! and each one a `<context>:light:shaderId` attribute names. A light
//! filter's is the same with the terminal `lightFilter` and
//! `<context>:lightFilter:shaderId`.
//!
//! UsdImaging's quirks are kept: a terminal names the output of the source
//! its material output connects to, even when the walk resolved through a
//! node graph to another shader; in `__all`, a terminal other than
//! `surface`, `displacement` and `volume` names that source prim itself;
//! `inputs:sourceColorSpace` is listed among a texture's parameters but
//! gives nothing (it becomes the `colorSpace` of `inputs:file`).

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use openusd::sdf::{self, Role};

use openusd::tf;
use openusd::usd::{self, PrimPredicate};
use openusd::usd::{Object as _, Property as _};
use openusd::vt;
use openusd_schemas::lux::{
    LightAPI, LightFilter, LightFilterExt,
    tokens::{LIGHT_FILTER_SHADER_ID, LIGHT_SHADER_ID},
};
use openusd_schemas::shade::{
    AttributeType, Connectable, ConnectableAPI, ConnectionSource, ImplementationSource, Input,
    InterfaceInputConsumersMap, Material, NodeDefAPI, NodeGraphInterface, Output, ProducerFilter, ShadingAttribute,
    tokens::{INPUTS, OUTPUTS},
};

use crate::hd::data_source::retained::{RetainedVector, container, value};
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::material as t;
use crate::hd::tokens::prim_type;
use crate::usd_imaging::adapter::{Adapter, PopulationMode};
use crate::usd_imaging::attribute::AttributeValue;
use crate::usd_imaging::tokens::material as u;
use crate::usd_imaging::{PrimContext, is_a};

const CONFIG: &str = "config:";

/// The adapter of `Material` prims.
pub struct MaterialAdapter;

impl Adapter for MaterialAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(prim_type::MATERIAL)
    }

    /// A material's shaders and node graphs are its network, not prims.
    fn population_mode(&self) -> PopulationMode {
        PopulationMode::RepresentsSelfAndDescendants
    }

    /// `UsdImagingMaterialAdapter::InvalidateImagingSubprimFromDescendent`: what
    /// a change to the properties `properties` of `descendant`, a shader or node
    /// graph that `material` represents, dirties on the material. A terminal
    /// whose upstream connections reach the descendant dirties its terminal and
    /// the descendant's node (by the descendant's name alone, as UsdImaging names
    /// it) in its context and in `__all`; failing any, the whole `material`.
    /// Changes to `ui:nodegraph:*` properties alone dirty nothing.
    fn invalidate_from_descendant(
        &self,
        material: &usd::Prim,
        descendant: &usd::Prim,
        properties: &BTreeSet<String>,
        _resync: bool,
    ) -> LocatorSet {
        let mut locators = LocatorSet::new();
        if properties.iter().all(|p| p.starts_with("ui:nodegraph:")) {
            return locators;
        }
        let descendant_name = descendant.path().name().unwrap_or_default().to_owned();
        for output in authored_outputs(material) {
            let dirty = connected_sources(output.attribute()).iter().any(|source| {
                let mut seen = BTreeSet::new();
                connection_dirty(descendant, properties, material, source, &mut seen)
            });
            if !dirty {
                continue;
            }
            let full = output.attribute().name();
            let base = full.strip_prefix(OUTPUTS).unwrap_or(full);
            locators.insert(terminal_locator(base));
            for context in [render_context(full), t::ALL] {
                locators.insert(Locator::new([t::MATERIAL, context, t::NODES, descendant_name.as_str()]));
            }
        }
        if locators.is_empty() {
            locators.insert(Locator::new([t::MATERIAL]));
        }
        locators
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::MATERIAL)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        (name == t::MATERIAL).then(|| networks(ctx, None))
    }

    /// As `UsdImagingMaterialAdapter::InvalidateImagingSubprim`, which adds
    /// the whole `material` to every terminal it dirties: an output, one just
    /// removed included, or an input (through the terminal connections it
    /// feeds or as an interface value) dirties the whole `material`. Any other
    /// property, `config:*` among them, dirties nothing of it.
    fn invalidate(&self, _ctx: &PrimContext, name: &str) -> LocatorSet {
        if name.starts_with(OUTPUTS) || name.starts_with(INPUTS) {
            LocatorSet::from(Locator::new([t::MATERIAL]))
        } else {
            LocatorSet::new()
        }
    }
}

/// The `material` data of the prim `ctx` names: a material's networks, or,
/// with a fixed terminal, a light's.
pub(crate) fn networks(ctx: &PrimContext, fixed_terminal: Option<&'static str>) -> DataSource {
    DataSource::Container(Rc::new(Networks {
        ctx: ctx.clone(),
        fixed_terminal,
    }))
}

/// A material's networks, by render context (`UsdImagingDataSourceMaterial`).
struct Networks {
    ctx: PrimContext,
    fixed_terminal: Option<&'static str>,
}

impl Container for Networks {
    fn names(&self) -> Vec<tf::Token> {
        let Some(prim) = self.ctx.prim() else {
            return Vec::new();
        };
        if self.fixed_terminal.is_some() {
            return contexts_from_node_identifiers(&prim);
        }
        let mut contexts: Vec<tf::Token> = Vec::new();
        for output in authored_outputs(&prim) {
            let context = tf::Token::from(render_context(output.attribute().name()));
            if !contexts.contains(&context) {
                contexts.push(context);
            }
        }
        contexts.push(tf::Token::from(t::ALL));
        contexts
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let prim = self.ctx.prim()?;
        match self.fixed_terminal {
            Some(terminal) => build_network(&self.ctx, &prim, terminal, name),
            None => build_material(&self.ctx, &prim, name),
        }
    }
}

/// The authored outputs of `prim` (C++ `GetOutputs`), none where they
/// cannot be read.
fn authored_outputs(prim: &usd::Prim) -> Vec<Output> {
    ConnectableAPI::from_prim_unchecked(prim.clone())
        .authored_outputs()
        .unwrap_or_default()
}

/// The authored inputs of `prim` (C++ `UsdShadeConnectableAPI::GetInputs`),
/// none where they cannot be read.
fn authored_inputs(prim: &usd::Prim) -> Vec<Input> {
    ConnectableAPI::from_prim_unchecked(prim.clone())
        .authored_inputs()
        .unwrap_or_default()
}

/// The render context of a material output (`_GetRenderContextForShaderOutput`):
/// its namespace after `outputs:`, `""` for `outputs:surface`.
pub(crate) fn render_context(output: &str) -> &str {
    output
        .rsplit_once(':')
        .and_then(|(namespace, _)| namespace.strip_prefix(OUTPUTS))
        .unwrap_or("")
}

/// A light's or light filter's render contexts
/// (`_CollectRenderContextsFromNodeIdentifiers`): `""`, `__all`, then each
/// `<context>` of a `<context>:light:shaderId` property (a light's) or
/// `<context>:lightFilter:shaderId` property (a light filter's).
fn contexts_from_node_identifiers(prim: &usd::Prim) -> Vec<tf::Token> {
    let mut contexts = vec![tf::Token::from(t::UNIVERSAL), tf::Token::from(t::ALL)];
    let shader_id = if is_light(prim) {
        LIGHT_SHADER_ID
    } else if is_a(prim, "LightFilter") {
        LIGHT_FILTER_SHADER_ID
    } else {
        return contexts;
    };
    for context in shader_id_contexts(prim, shader_id) {
        if !contexts.contains(&context) {
            contexts.push(context);
        }
    }
    contexts
}

/// The `<context>` of each `<context>:<shader_id>` property of `prim`.
fn shader_id_contexts(prim: &usd::Prim, shader_id: &str) -> Vec<tf::Token> {
    let suffix = format!(":{shader_id}");
    prim.property_names()
        .unwrap_or_default()
        .iter()
        .filter_map(|name| name.as_str().strip_suffix(suffix.as_str()).map(tf::Token::from))
        .collect()
}

/// `path` relative to `prefix` as UsdImaging names nodes (`_RelativePath`):
/// `./`-less below it, `.` for the prefix itself, absolute elsewhere or
/// without a prefix.
fn relative(prefix: Option<&sdf::Path>, path: &sdf::Path) -> String {
    match prefix {
        Some(prefix) if path.has_prefix(prefix) => path.make_relative(prefix).as_str().to_owned(),
        _ => path.as_str().to_owned(),
    }
}

/// What every node of one network shares.
#[derive(Clone)]
struct Walk {
    /// The material (or light) prim, which time-varying parameters are
    /// flagged on.
    ctx: PrimContext,
    render_context: tf::Token,
    /// `material/<context>/nodes`.
    nodes_locator: Locator,
    /// The material's path, `None` for a light (absolute node names).
    prefix: Option<sdf::Path>,
}

impl Walk {
    /// Adds `prim`'s node to `nodes` unless a node of its name is there,
    /// returning the new node's inputs. `None` when it was there.
    fn add(&self, prim: &usd::Prim, nodes: &mut Nodes) -> Option<NodeInputs> {
        let name = relative(self.prefix.as_ref(), prim.path());
        if !nodes.seen.insert(name.clone()) {
            return None;
        }
        let inputs = NodeInputs::new(prim.clone());
        let node = DataSource::Container(Rc::new(ShadingNode {
            walk: self.clone(),
            inputs: inputs.clone(),
            prim: prim.clone(),
        }));
        nodes.entries.push((name, node));
        Some(inputs)
    }

    /// `_WalkGraph`: `prim`'s node, then the nodes upstream of its inputs.
    /// The node's inputs, found once here, serve its `parameters` and
    /// `inputConnections` too.
    fn walk_graph(&self, prim: &usd::Prim, nodes: &mut Nodes) {
        if !connectable(prim) {
            return;
        }
        let Some(inputs) = self.add(prim, nodes) else {
            return;
        };
        for (_, producers) in inputs.all() {
            for producer in producers.iter().filter(|p| is_output(p)) {
                self.walk_graph(&producer.attribute().prim(), nodes);
            }
        }
    }
}

/// A network's nodes, in the order they are found, keyed by name
/// (`_TokenDataSourceMap`).
#[derive(Default)]
struct Nodes {
    entries: Vec<(String, DataSource)>,
    seen: HashSet<String>,
}

/// Whether `prim` is a valid `UsdShadeConnectableAPI`: it has a connectable
/// behavior (UsdShade's and UsdLux's types).
fn connectable(prim: &usd::Prim) -> bool {
    ConnectableAPI::from_prim(prim.clone()).ok().flatten().is_some()
}

/// `_BuildMaterial`: one context's network of a material.
fn build_material(ctx: &PrimContext, material: &usd::Prim, context: &tf::Token) -> Option<DataSource> {
    let all = context == t::ALL;
    let walk = Walk {
        ctx: ctx.clone(),
        render_context: context.clone(),
        nodes_locator: Locator::new([t::MATERIAL, context.as_str(), t::NODES]),
        prefix: Some(material.path().clone()),
    };
    let schema = Material::from_prim_unchecked(material.clone());
    let mut nodes = Nodes::default();
    // `__all` holds every shader under the material, the same for each
    // terminal: found with the first one.
    let mut all_found = false;
    let mut terminals: Vec<(String, DataSource)> = Vec::new();
    for output in authored_outputs(material) {
        let full = output.attribute().name().to_owned();
        if !all && render_context(&full) != context.as_str() {
            continue;
        }
        let mut output_name = full.strip_prefix(OUTPUTS).unwrap_or(&full).to_owned();
        if !all && !context.as_str().is_empty() {
            output_name = output_name
                .get(context.as_str().len() + 1..)
                .unwrap_or_default()
                .to_owned();
        }
        let sources = ShadingAttribute::Output(output)
            .connected_sources()
            .map(|s| s.into_sources())
            .unwrap_or_default();
        for source in sources {
            let upstream = output_source(&schema, &output_name, context, source.prim());
            if all {
                if !all_found {
                    for shader in shaders_under(material) {
                        walk.add(&shader, &mut nodes);
                    }
                    all_found = true;
                }
            } else if let Some(upstream) = &upstream {
                walk.walk_graph(upstream, &mut nodes);
            }
            let upstream_path = upstream
                .as_ref()
                .map(|p| relative(walk.prefix.as_ref(), p.path()))
                .unwrap_or_default();
            terminals.push((output_name.clone(), connection(&upstream_path, source.name().as_str())));
        }
    }
    if terminals.is_empty() {
        return None;
    }
    let mut config: Vec<(String, DataSource)> = Vec::new();
    for attribute in material.attributes_in_namespace(CONFIG).unwrap_or_default() {
        let name = attribute.name();
        let name = name.strip_prefix(CONFIG).unwrap_or(name).to_owned();
        if let Some(v) = attribute.get_at::<vt::Value>(None).ok().flatten() {
            config.push((name, value(v)));
        }
    }
    Some(container([
        (t::NODES, container(nodes.entries)),
        (t::TERMINALS, container(terminals)),
        (t::INTERFACE, interface(material)),
        (t::CONFIG, container(config)),
    ]))
}

/// `_ComputeOutputSource`: the shader a terminal resolves to, through node
/// graphs, for `surface`, `displacement` and `volume`; the connected prim
/// itself for any other output.
fn output_source(material: &Material, output_name: &str, context: &tf::Token, source: &usd::Prim) -> Option<usd::Prim> {
    let contexts = [context.as_str()];
    let resolved = match output_name {
        t::SURFACE => material.surface_source(&contexts),
        t::DISPLACEMENT => material.displacement_source(&contexts),
        t::VOLUME => material.volume_source(&contexts),
        _ => return Some(source.clone()),
    };
    resolved
        .ok()
        .flatten()
        .and_then(|r| r.sources().first().map(|s| s.attribute().attribute().prim()))
}

/// Every `Shader` under `material`, depth first (C++ `GetDescendants`).
fn shaders_under(material: &usd::Prim) -> Vec<usd::Prim> {
    let Ok(range) = material.filtered_subtree(PrimPredicate::DEFAULT) else {
        return Vec::new();
    };
    range
        .filter_map(Result::ok)
        .filter(|p| p.path() != material.path())
        .filter(|p| is_a(p, "Shader"))
        .collect()
}

/// `_BuildNetwork`: a light's network, the light the only node.
fn build_network(ctx: &PrimContext, prim: &usd::Prim, terminal: &str, context: &tf::Token) -> Option<DataSource> {
    let walk = Walk {
        ctx: ctx.clone(),
        render_context: context.clone(),
        nodes_locator: Locator::new([t::MATERIAL, context.as_str(), t::NODES]),
        prefix: None,
    };
    let mut nodes = Nodes::default();
    walk.walk_graph(prim, &mut nodes);
    if nodes.entries.is_empty() {
        return None;
    }
    Some(container([
        (t::NODES, container(nodes.entries)),
        (
            t::TERMINALS,
            container([(terminal, connection(prim.path().as_str(), terminal))]),
        ),
        (t::INTERFACE, interface(prim)),
    ]))
}

/// A connection to the output `output` of the node named `node`
/// (`HdMaterialConnectionSchema`).
fn connection(node: &str, output: &str) -> DataSource {
    container([
        (t::UPSTREAM_NODE_PATH, value(vt::Value::Token(tf::Token::from(node)))),
        (
            t::UPSTREAM_NODE_OUTPUT_NAME,
            value(vt::Value::Token(tf::Token::from(output))),
        ),
    ])
}

/// `_BuildMaterialInterface`: the material's inputs as `parameters`, and
/// `parameterOrder`.
fn interface(material: &usd::Prim) -> DataSource {
    let parameters = DataSource::Container(Rc::new(InterfaceParameters::new(material)));
    let order: Vec<tf::Token> = material
        .metadata::<vt::Value>("propertyOrder")
        .ok()
        .flatten()
        .and_then(vt::Value::try_as_token_vec)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|name| name.as_str().strip_prefix(INPUTS).map(tf::Token::from))
        .collect();
    container([
        (t::PARAMETERS, parameters),
        (t::PARAMETER_ORDER, value(vt::Value::TokenVec(order.into()))),
    ])
}

/// A material's interface inputs, each with what its connections feed
/// (`_UsdImagingDataSourceInterfaceParameters`).
///
/// The consumers map walks every connection of the material, so it is found
/// on the first read: a reader that never asks for the interface pays
/// nothing.
struct InterfaceParameters {
    material: usd::Prim,
    consumers: OnceCell<InterfaceInputConsumersMap>,
}

impl InterfaceParameters {
    fn new(material: &usd::Prim) -> Self {
        Self {
            material: material.clone(),
            consumers: OnceCell::new(),
        }
    }

    fn consumers(&self) -> &InterfaceInputConsumersMap {
        self.consumers.get_or_init(|| {
            Material::from_prim_unchecked(self.material.clone())
                .interface_input_consumers(true)
                .unwrap_or_default()
        })
    }
}

impl Container for InterfaceParameters {
    fn names(&self) -> Vec<tf::Token> {
        self.consumers()
            .iter()
            .map(|(input, _)| tf::Token::from(input.base_name()))
            .collect()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let input = Material::from_prim_unchecked(self.material.clone()).input(name.as_str());
        let attribute = input.attribute();
        let text = |v: Option<String>| value(vt::Value::Token(tf::Token::from(v.unwrap_or_default().as_str())));
        let mappings: Vec<DataSource> = self
            .consumers()
            .consumers(&input)
            .unwrap_or_default()
            .iter()
            .map(|consumer| {
                let node = relative(Some(self.material.path()), consumer.attribute().prim().path());
                container([
                    (t::NODE_PATH, value(vt::Value::Token(tf::Token::from(node.as_str())))),
                    (
                        t::INPUT_NAME,
                        value(vt::Value::Token(tf::Token::from(consumer.base_name()))),
                    ),
                ])
            })
            .collect();
        let display_name = attribute
            .is_defined()
            .unwrap_or(false)
            .then(|| attribute.display_name().ok().flatten())
            .flatten();
        Some(container([
            (t::DISPLAY_GROUP, text(attribute.display_group().ok().flatten())),
            (t::DISPLAY_NAME, text(display_name)),
            (t::MAPPINGS, RetainedVector::new(mappings).into_data_source()),
        ]))
    }
}

/// One node of a network (`_UsdImagingDataSourceShadingNode`).
struct ShadingNode {
    walk: Walk,
    prim: usd::Prim,
    /// Its authored inputs and their producers, shared by its `parameters`
    /// and `inputConnections`.
    inputs: NodeInputs,
}

impl ShadingNode {
    fn node_identifier(&self) -> tf::Token {
        let context = self.walk.render_context.as_str();
        if self.prim.has_api_schema("NodeDefAPI").unwrap_or(false) {
            // No shader registry: an identifier only `info:id` gives stays
            // empty (UsdImaging asks Sdr for the others).
            return NodeDefAPI::from_prim_unchecked(self.prim.clone())
                .shader_id()
                .ok()
                .flatten()
                .unwrap_or_default();
        }
        if is_a(&self.prim, "LightFilter") {
            return LightFilter::from_prim_unchecked(self.prim.clone())
                .shader_id_for(&[context])
                .ok()
                .flatten()
                .unwrap_or_default();
        }
        if is_light(&self.prim) {
            return LightAPI::from_prim_unchecked(self.prim.clone())
                .shader_id_for(&[context])
                .ok()
                .flatten()
                .unwrap_or_default();
        }
        tf::Token::default()
    }
}

impl Container for ShadingNode {
    fn names(&self) -> Vec<tf::Token> {
        [
            t::PARAMETERS,
            t::INPUT_CONNECTIONS,
            t::NODE_IDENTIFIER,
            t::RENDER_CONTEXT_NODE_IDENTIFIERS,
            t::NODE_TYPE_INFO,
        ]
        .into_iter()
        .map(tf::Token::from)
        .collect()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        match name.as_str() {
            t::NODE_IDENTIFIER => Some(value(vt::Value::Token(self.node_identifier()))),
            t::RENDER_CONTEXT_NODE_IDENTIFIERS => {
                let shader_id = if is_light(&self.prim) {
                    LIGHT_SHADER_ID
                } else if is_a(&self.prim, "LightFilter") {
                    LIGHT_FILTER_SHADER_ID
                } else {
                    return None;
                };
                Some(DataSource::Container(Rc::new(RenderContextIdentifiers {
                    prim: self.prim.clone(),
                    shader_id,
                })))
            }
            t::NODE_TYPE_INFO => {
                let source = NodeDefAPI::from_prim_unchecked(self.prim.clone())
                    .implementation()
                    .unwrap_or_default();
                (source != ImplementationSource::Id).then(|| {
                    DataSource::Container(Rc::new(NodeTypeInfo {
                        prim: self.prim.clone(),
                        ctx: self.walk.ctx.clone(),
                    }))
                })
            }
            t::PARAMETERS => {
                let node = relative(self.walk.prefix.as_ref(), self.prim.path());
                Some(DataSource::Container(Rc::new(Parameters {
                    node: self.prim.clone(),
                    inputs: self.inputs.clone(),
                    ctx: self.walk.ctx.clone(),
                    locator: self.walk.nodes_locator.append(node).append(t::PARAMETERS),
                })))
            }
            t::INPUT_CONNECTIONS => Some(DataSource::Container(Rc::new(InputConnections {
                node: self.prim.clone(),
                inputs: self.inputs.clone(),
                prefix: self.walk.prefix.clone(),
            }))),
            _ => None,
        }
    }
}

/// A shading node's authored inputs, each with its producers under
/// [`ProducerFilter::Any`], found once for the node's `parameters` and
/// `inputConnections` together: a reader lists both and gets each entry,
/// and every one of those answers walks the input's connections.
///
/// One walk serves both filters: the shader outputs an `Any` walk finds are
/// exactly what a `ShaderOutputsOnly` walk finds, in the same order, since
/// the filter only adds authored interface values beside them.
#[derive(Clone)]
struct NodeInputs {
    node: usd::Prim,
    found: Rc<OnceCell<Vec<InputProducers>>>,
}

/// An authored input's name and its producers.
type InputProducers = (tf::Token, Vec<ShadingAttribute>);

impl NodeInputs {
    fn new(node: usd::Prim) -> Self {
        Self {
            node,
            found: Rc::default(),
        }
    }

    fn all(&self) -> &[InputProducers] {
        self.found.get_or_init(|| {
            authored_inputs(&self.node)
                .iter()
                .map(|input| {
                    (
                        tf::Token::from(input.base_name()),
                        input
                            .value_producing_attributes(ProducerFilter::Any)
                            .unwrap_or_default(),
                    )
                })
                .collect()
        })
    }

    /// The names of the inputs with a producer `keep` accepts.
    fn names(&self, keep: fn(&ShadingAttribute) -> bool) -> Vec<tf::Token> {
        self.all()
            .iter()
            .filter(|(_, producers)| producers.iter().any(keep))
            .map(|(name, _)| name.clone())
            .collect()
    }

    /// The producers of the authored input `name` under `filter`, `None`
    /// when it is not an authored input.
    fn producers(&self, name: &tf::Token, filter: ProducerFilter) -> Option<Vec<ShadingAttribute>> {
        let (_, all) = self.all().iter().find(|(n, _)| n == name)?;
        Some(match filter {
            ProducerFilter::Any => all.clone(),
            ProducerFilter::ShaderOutputsOnly => all.iter().filter(|p| is_output(p)).cloned().collect(),
        })
    }
}

fn is_input(producer: &ShadingAttribute) -> bool {
    matches!(producer, ShadingAttribute::Input(_))
}

fn is_output(producer: &ShadingAttribute) -> bool {
    matches!(producer, ShadingAttribute::Output(_))
}

/// A node's parameters: the inputs whose value an input gives (their own,
/// or an interface's) (`_UsdImagingDataSourceShadingNodeParameters`).
struct Parameters {
    node: usd::Prim,
    inputs: NodeInputs,
    /// The material (or light) prim, which time-varying values are flagged
    /// on.
    ctx: PrimContext,
    /// `material/<context>/nodes/<node>/parameters`.
    locator: Locator,
}

impl Container for Parameters {
    fn names(&self) -> Vec<tf::Token> {
        self.inputs.names(is_input)
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let input = Input::from_attribute(self.node.attribute(format!("{INPUTS}{name}")))?;
        if !input.attribute().is_defined().unwrap_or(false) {
            return None;
        }
        let locator = self.locator.append(name.clone()).append(t::VALUE);
        let found = self.inputs.producers(name, ProducerFilter::Any).unwrap_or_else(|| {
            input
                .value_producing_attributes(ProducerFilter::Any)
                .unwrap_or_default()
        });
        for producer in found {
            let ShadingAttribute::Input(source) = producer else {
                continue;
            };
            // Consolidated as the colour space of `inputs:file`.
            if source.attribute().name() == "inputs:sourceColorSpace" {
                continue;
            }
            let attribute = source.attribute().clone();
            let mut entries = vec![(
                t::VALUE,
                AttributeValue::data_source(attribute.clone(), &self.ctx, locator),
            )];
            let type_name = attribute.type_name().ok().flatten();
            let color = type_name.as_ref().and_then(|ty| ty.role()) == Some(Role::Color);
            let ty = type_name.map(|ty| ty.as_token());
            if color || ty.as_ref().is_some_and(|ty| ty == "asset") {
                entries.push((t::COLOR_SPACE, value(vt::Value::Token(color_space(&attribute)))));
            }
            entries.push((t::TYPE_NAME, value(vt::Value::Token(ty.unwrap_or_default()))));
            return Some(container(entries));
        }
        // A light's or light filter's input with no value of its own still
        // answers, with its fallback.
        (is_light(&self.node) || is_a(&self.node, "LightFilter")).then(|| {
            container([(
                t::VALUE,
                AttributeValue::data_source(input.attribute().clone(), &self.ctx, locator),
            )])
        })
    }
}

/// `UsdImagingDataSourceAttributeColorSpace`: on `inputs:file`, its prim's
/// `inputs:sourceColorSpace` when it holds a non-empty token; else the
/// attribute's computed colour space, empty when none.
fn color_space(attribute: &usd::Attribute) -> tf::Token {
    let prim = attribute.prim();
    if attribute.name() == "inputs:file"
        && let Some(vt::Value::Token(source)) = prim
            .attribute("inputs:sourceColorSpace")
            .get::<vt::Value>()
            .ok()
            .flatten()
        && !source.as_str().is_empty()
    {
        return source;
    }
    usd::ColorSpaceAPI::compute_attribute_name(attribute, None)
        .ok()
        .flatten()
        .unwrap_or_default()
}

/// A node's input connections, each to the shader outputs that produce the
/// input's value (`_UsdImagingDataSourceShadingNodeInputs`).
struct InputConnections {
    node: usd::Prim,
    inputs: NodeInputs,
    prefix: Option<sdf::Path>,
}

impl Container for InputConnections {
    fn names(&self) -> Vec<tf::Token> {
        self.inputs.names(is_output)
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let input = Input::from_attribute(self.node.attribute(format!("{INPUTS}{name}")))?;
        if !input.attribute().is_defined().unwrap_or(false) {
            return None;
        }
        let elements: Vec<DataSource> = self
            .inputs
            .producers(name, ProducerFilter::ShaderOutputsOnly)
            .unwrap_or_else(|| {
                input
                    .value_producing_attributes(ProducerFilter::ShaderOutputsOnly)
                    .unwrap_or_default()
            })
            .iter()
            .map(|producer| {
                let attribute = producer.attribute();
                let node = relative(self.prefix.as_ref(), attribute.prim().path());
                let output = attribute.name();
                connection(&node, output.strip_prefix(OUTPUTS).unwrap_or(output))
            })
            .collect();
        (!elements.is_empty()).then(|| RetainedVector::new(elements).into_data_source())
    }
}

/// A light's or light filter's shader identifier per render context
/// (`_UsdImagingDataSourceRenderContextIdentifiers`).
struct RenderContextIdentifiers {
    prim: usd::Prim,
    /// `light:shaderId` or `lightFilter:shaderId`.
    shader_id: &'static str,
}

impl Container for RenderContextIdentifiers {
    fn names(&self) -> Vec<tf::Token> {
        shader_id_contexts(&self.prim, self.shader_id)
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let attribute = if self.shader_id == LIGHT_SHADER_ID {
            LightAPI::from_prim_unchecked(self.prim.clone()).shader_id_attr_for(name.as_str())
        } else {
            LightFilter::from_prim_unchecked(self.prim.clone()).shader_id_attr_for(name.as_str())
        }
        .ok()
        .flatten()?;
        match attribute.get::<vt::Value>().ok().flatten()? {
            vt::Value::Token(id) => Some(value(vt::Value::Token(id))),
            _ => None,
        }
    }
}

/// A node's type information when it is not identified by `info:id`: its
/// `sdrMetadata` and its other `info:*` attributes (`_UsdImagingNodeTypeInfoSource`).
struct NodeTypeInfo {
    prim: usd::Prim,
    ctx: PrimContext,
}

impl Container for NodeTypeInfo {
    fn names(&self) -> Vec<tf::Token> {
        let mut names = vec![tf::Token::from(u::SDR_METADATA)];
        names.extend(
            self.prim
                .property_names()
                .unwrap_or_default()
                .iter()
                .filter(|name| name.as_str() != "info:id")
                .filter_map(|name| name.as_str().strip_prefix("info:").map(tf::Token::from)),
        );
        names
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name == u::SDR_METADATA {
            let metadata = match self.prim.metadata::<vt::Value>(u::SDR_METADATA).ok().flatten() {
                Some(vt::Value::Dictionary(d)) => d,
                _ => vt::Dictionary::new(),
            };
            return Some(value(vt::Value::Dictionary(metadata)));
        }
        let attribute = self.prim.attribute(format!("info:{name}"));
        attribute
            .is_defined()
            .unwrap_or(false)
            .then(|| AttributeValue::unflagged(attribute, &self.ctx))
    }
}

/// `_CreateTerminalLocator`: `material/<context>/terminals/<terminal>` for
/// an output's base name, its first namespace element taken as the context.
fn terminal_locator(base: &str) -> Locator {
    match base.split_once(':') {
        None => Locator::new([t::MATERIAL, t::UNIVERSAL, t::TERMINALS, base]),
        Some((context, rest)) => Locator::new([t::MATERIAL, context, t::TERMINALS, rest]),
    }
}

/// The valid sources `attribute` connects to.
fn connected_sources(attribute: &usd::Attribute) -> Vec<ConnectionSource> {
    let shading = match Output::from_attribute(attribute.clone()) {
        Some(output) => ShadingAttribute::Output(output),
        None => match Input::from_attribute(attribute.clone()) {
            Some(input) => ShadingAttribute::Input(input),
            None => return Vec::new(),
        },
    };
    shading
        .connected_sources()
        .map(|s| s.into_sources())
        .unwrap_or_default()
}

/// `_IsConnectionDirty`: whether walking upstream from `source` reaches
/// `dirty` (or, at the material, the dirty property itself).
fn connection_dirty(
    dirty: &usd::Prim,
    properties: &BTreeSet<String>,
    material: &usd::Prim,
    source: &ConnectionSource,
    seen: &mut BTreeSet<sdf::Path>,
) -> bool {
    if seen.contains(source.path()) {
        return false;
    }
    let prim = source.prim();
    if prim.path() == material.path() {
        if prim.path() == dirty.path() && properties.contains(source.full_name()) {
            return true;
        }
        seen.insert(source.path().clone());
        return false;
    }
    if prim.path() == dirty.path() {
        return true;
    }
    // Marked before walking upstream, where UsdImaging marks it after: a
    // cyclic graph would otherwise recurse until the stack overflows (as
    // C++ does). A source met again while its walk is under way answers
    // `false`, which leaves the result of an acyclic walk unchanged.
    seen.insert(source.path().clone());
    if source.source_type() == AttributeType::Output {
        let output = prim.attribute(source.full_name());
        if output.is_defined().unwrap_or(false) {
            for upstream in connected_sources(&output) {
                if connection_dirty(dirty, properties, material, &upstream, seen) {
                    return true;
                }
            }
        }
    }
    for input in authored_inputs(prim) {
        for upstream in connected_sources(input.attribute()) {
            if connection_dirty(dirty, properties, material, &upstream, seen) {
                return true;
            }
        }
    }
    false
}

/// Whether `prim` applies `LightAPI` (C++ `UsdLuxLightAPI(prim)`).
fn is_light(prim: &usd::Prim) -> bool {
    prim.has_api_schema("LightAPI").unwrap_or(false)
}
