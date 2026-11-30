//! The upgrade of a MaterialX 1.38 document to 1.39, as MaterialX's reader
//! upgrades a document it reads (`Document::upgradeVersion`). `usdMtlx`
//! translates the upgraded document, and so does this crate.
//!
//! The upgrade rewrites each level of the document, its own nodes and each
//! node graph's, in two passes. The first turns a port's `channels` into a
//! `swizzle` node reading what the port read. The second rewrites the nodes
//! 1.39 changed: a `swizzle` becomes a `constant`, `extract`, `convert`,
//! `combine` or `separate` and `combine`; a thin-film `layer` moves its
//! film onto the BSDFs below it; `atan2`, `normalmap`, `subsurface_bsdf`
//! and `switch` take their 1.39 inputs. A node the upgrade adds takes the
//! first free name of its kind (MaterialX `createValidChildName`).

use std::collections::HashSet;
use std::mem;

use super::{Document, Graph, Input, Node, Output};

/// The version a 1.38 document is upgraded to.
const VERSION: &str = "1.39";

/// Upgrades `doc` to 1.39 where it declares 1.38.
pub(super) fn upgrade(doc: &mut Document) {
    // MaterialX reads only a version of one or two parts (`getVersionIntegers`).
    let version: Vec<_> = doc.version.split('.').map(str::parse::<u32>).collect();
    if !matches!(version.as_slice(), [Ok(1), Ok(38)]) {
        return;
    }
    // The names of the document's own elements but its nodes and outputs,
    // which no node the upgrade adds at its level takes.
    let others: HashSet<String> = doc
        .graphs
        .iter()
        .map(|g| &g.name)
        .chain(doc.node_defs.iter().map(|d| &d.name))
        .chain(doc.type_defs.iter().map(|t| &t.name))
        .chain(doc.implementations.iter().map(|i| &i.name))
        .chain(doc.variant_sets.iter().map(|s| &s.name))
        .chain(doc.collections.iter().map(|c| &c.name))
        .chain(doc.looks.iter().map(|l| &l.name))
        .cloned()
        .collect();
    // Every port's channels first, then every node, as MaterialX's two
    // passes over the document.
    each_level(doc, &others, |level, graphs| level.upgrade_channels(graphs));
    each_level(doc, &others, |level, _| level.upgrade_nodes());
    doc.version = VERSION.to_owned();
}

/// Runs `f` on each level of `doc`, the document's own first, given the node
/// graphs of the document; the level `f` runs on is held apart from them.
/// `others` are the names at the document's own level that no node or
/// output there has.
fn each_level(doc: &mut Document, others: &HashSet<String>, mut f: impl FnMut(&mut Level<'_>, &[Graph])) {
    let mut nodes = mem::take(&mut doc.nodes);
    let mut outputs = mem::take(&mut doc.outputs);
    let mut level = Level {
        nodes: &mut nodes,
        outputs: &mut outputs,
        others,
        document: true,
    };
    f(&mut level, &doc.graphs);
    doc.nodes = nodes;
    doc.outputs = outputs;
    for i in 0..doc.graphs.len() {
        let mut graph = mem::take(&mut doc.graphs[i]);
        let others: HashSet<String> = graph.inputs.iter().map(|input| input.name.clone()).collect();
        let mut level = Level {
            nodes: &mut graph.nodes,
            outputs: &mut graph.outputs,
            others: &others,
            document: false,
        };
        f(&mut level, &doc.graphs);
        doc.graphs[i] = graph;
    }
}

/// The nodes and outputs of one level of a document: the document's own, or
/// a node graph's.
struct Level<'a> {
    nodes: &'a mut Vec<Node>,
    outputs: &'a mut Vec<Output>,
    /// The names at the level that are neither a node's nor an output's.
    others: &'a HashSet<String>,
    /// Whether it is the document's own level, whose outputs a port names by
    /// its `output` alone.
    document: bool,
}

impl Level<'_> {
    /// The first name of `base` no element at the level has: `base`, then
    /// `base2`, `base3`… (MaterialX `createValidChildName`).
    fn free_name(&self, base: &str) -> String {
        let taken = |name: &str| {
            self.others.contains(name)
                || self.nodes.iter().any(|n| n.name == name)
                || self.outputs.iter().any(|o| o.name == name)
        };
        let mut name = base.to_owned();
        while taken(&name) {
            name = increment(&name);
        }
        name
    }

    /// The index of the node called `name`.
    fn index(&self, name: &str) -> Option<usize> {
        self.nodes.iter().position(|n| n.name == name)
    }

    /// Replaces each port's `channels` with a `swizzle` node reading what
    /// the port read, which the port then reads: placed before the node the
    /// port is an input of, or, for an output, after the last node. A float
    /// port reading a float drops its channels.
    fn upgrade_channels(&mut self, graphs: &[Graph]) {
        let mut i = 0;
        while i < self.nodes.len() {
            for j in 0..self.nodes[i].inputs.len() {
                let Some(channels) = self.nodes[i].inputs[j].channels.take() else {
                    continue;
                };
                let port = &self.nodes[i].inputs[j];
                let upstream = self.upstream_type(
                    graphs,
                    port.node_graph.as_deref(),
                    port.node_name.as_deref(),
                    port.output.as_deref(),
                );
                let Some(upstream) = source_type(upstream, &channels, &port.type_name) else {
                    continue;
                };
                let swizzle = self.swizzle(port.clone(), upstream, &channels);
                let name = swizzle.name.clone();
                self.nodes.insert(i, swizzle);
                i += 1;
                let port = &mut self.nodes[i].inputs[j];
                rewire(port, &name);
                port.output = None;
            }
            i += 1;
        }
        for k in 0..self.outputs.len() {
            let Some(channels) = self.outputs[k].channels.take() else {
                continue;
            };
            let output = &self.outputs[k];
            let upstream = self.upstream_type(graphs, None, output.node_name.as_deref(), None);
            let Some(upstream) = source_type(upstream, &channels, &output.type_name) else {
                continue;
            };
            let port = Input {
                name: output.name.clone(),
                type_name: output.type_name.clone(),
                node_name: output.node_name.clone(),
                output: output.output.clone(),
                doc: output.doc.clone(),
                ..Input::default()
            };
            let swizzle = self.swizzle(port, upstream, &channels);
            let output = &mut self.outputs[k];
            output.node_name = Some(swizzle.name.clone());
            output.output = None;
            self.nodes.push(swizzle);
        }
    }

    /// The type of the node a port reads, where it reads one: through the
    /// output of the node graph it names (`node_graph`, `output`), by its
    /// `nodename`, or, at the document's own level, through the document's
    /// output it names (MaterialX `getConnectedNode`).
    fn upstream_type<'g>(
        &'g self,
        graphs: &'g [Graph],
        node_graph: Option<&str>,
        node_name: Option<&str>,
        output: Option<&str>,
    ) -> Option<&'g str> {
        let node = if let Some(graph) = node_graph {
            let graph = graphs.iter().find(|g| g.name == graph)?;
            let output = match output {
                Some(output) => graph.outputs.iter().find(|o| o.name == output)?,
                None => graph.outputs.first()?,
            };
            let name = output.node_name.as_deref()?;
            graph.nodes.iter().find(|n| n.name == name)?
        } else {
            let name = match (node_name, output) {
                (Some(name), _) => name,
                (None, Some(output)) if self.document => {
                    self.outputs.iter().find(|o| o.name == output)?.node_name.as_deref()?
                }
                (None, _) => return None,
            };
            self.nodes.iter().find(|n| n.name == name)?
        };
        Some(&node.type_name)
    }

    /// A `swizzle` node of `channels` reading what `port` reads, as a source
    /// of the type `upstream`.
    fn swizzle(&self, port: Input, upstream: String, channels: &str) -> Node {
        let type_name = port.type_name.clone();
        let input = Input {
            name: "in".to_owned(),
            type_name: upstream,
            ..port
        };
        Node {
            category: "swizzle".to_owned(),
            name: self.free_name("swizzle"),
            type_name,
            inputs: vec![input, value_input("channels", "string", channels)],
            ..Node::default()
        }
    }

    /// Rewrites each node 1.39 changed.
    fn upgrade_nodes(&mut self) {
        let mut unused: Vec<String> = Vec::new();
        let mut i = 0;
        while i < self.nodes.len() {
            match self.nodes[i].category.as_str() {
                "layer" => unused.extend(self.thin_film(i)),
                "subsurface_bsdf" => self.subsurface(i),
                "switch" => switch(&mut self.nodes[i]),
                "swizzle" => i += self.replace_swizzle(i),
                "atan2" => {
                    for input in &mut self.nodes[i].inputs {
                        match input.name.as_str() {
                            "in1" => input.name = "iny".to_owned(),
                            "in2" => input.name = "inx".to_owned(),
                            _ => {}
                        }
                    }
                }
                "normalmap" => self.normalmap(i),
                _ => {}
            }
            i += 1;
        }
        self.nodes.retain(|n| !unused.contains(&n.name));
    }

    /// Moves the film of a `layer` of a `thin_film_bsdf` over another BSDF,
    /// its thickness and index of refraction, onto each BSDF below that takes
    /// a film and does not only transmit, and has the layer's readers read
    /// its base. Returns the names of the layer and the film, which the
    /// caller removes.
    fn thin_film(&mut self, layer: usize) -> Vec<String> {
        let source = |name: &str| {
            self.nodes[layer]
                .inputs
                .iter()
                .find(|i| i.name == name)?
                .node_name
                .clone()
        };
        let (Some(top), Some(base)) = (source("top"), source("base")) else {
            return Vec::new();
        };
        let (Some(top), Some(_)) = (self.index(&top), self.index(&base)) else {
            return Vec::new();
        };
        if self.nodes[top].category != "thin_film_bsdf" {
            return Vec::new();
        }
        for upstream in self.upstream(layer) {
            let node = &self.nodes[upstream];
            let films = matches!(
                node.category.as_str(),
                "dielectric_bsdf" | "conductor_bsdf" | "generalized_schlick_bsdf"
            );
            let transmits = node
                .inputs
                .iter()
                .any(|i| i.name == "scatter_mode" && i.value.as_deref() == Some("T"));
            if films && !transmits {
                self.copy_input(top, "thickness", upstream, "thinfilm_thickness");
                self.copy_input(top, "ior", upstream, "thinfilm_ior");
            }
        }
        let layer_name = self.nodes[layer].name.clone();
        let readers = self
            .nodes
            .iter_mut()
            .flat_map(|n| &mut n.inputs)
            .map(|i| &mut i.node_name);
        for reads in readers.chain(self.outputs.iter_mut().map(|o| &mut o.node_name)) {
            if reads.as_deref() == Some(layer_name.as_str()) {
                *reads = Some(base.clone());
            }
        }
        vec![layer_name, self.nodes[top].name.clone()]
    }

    /// The indices of the nodes `node` reads, at any depth, depth first
    /// (MaterialX `traverseGraph`).
    fn upstream(&self, node: usize) -> Vec<usize> {
        let mut found = Vec::new();
        let mut stack = vec![node];
        while let Some(at) = stack.pop() {
            for input in self.nodes[at].inputs.iter().rev() {
                if let Some(next) = input.node_name.as_deref().and_then(|n| self.index(n))
                    && !found.contains(&next)
                    && next != node
                {
                    found.push(next);
                    stack.push(next);
                }
            }
        }
        found
    }

    /// Makes a `subsurface_bsdf` with a `vector3` radius read it through a
    /// `convert` to `color3`.
    fn subsurface(&mut self, node: usize) {
        let Some(j) = self.nodes[node]
            .inputs
            .iter()
            .position(|i| i.name == "radius" && i.type_name == "vector3")
        else {
            return;
        };
        let convert = self.add_node("convert", "convert", "color3");
        self.copy_input(node, "radius", convert, "in");
        let name = self.nodes[convert].name.clone();
        let radius = &mut self.nodes[node].inputs[j];
        rewire(radius, &name);
        radius.type_name = "color3".to_owned();
    }

    /// Replaces a `swizzle` with the 1.39 node of its channels, or with a
    /// `separate` before a `combine`. Returns how many nodes it adds before
    /// the swizzle.
    fn replace_swizzle(&mut self, node: usize) -> usize {
        let position = |n: &Node, name: &str| n.inputs.iter().position(|i| i.name == name);
        let Some(in_index) = position(&self.nodes[node], "in") else {
            return 0;
        };
        let source = self.nodes[node].inputs[in_index].type_name.clone();
        let dest = self.nodes[node].type_name.clone();
        let (Some(source_count), Some(dest_count)) = (channel_count(&source), channel_count(&dest)) else {
            return 0;
        };
        let channels: Vec<char> = match position(&self.nodes[node], "channels") {
            Some(c) => self.nodes[node]
                .inputs
                .remove(c)
                .value
                .unwrap_or_default()
                .chars()
                .collect(),
            None => Vec::new(),
        };
        let Some(in_index) = position(&self.nodes[node], "in") else {
            return 0;
        };
        let swizzle_in = &mut self.nodes[node].inputs[in_index];
        // A value beside a connection goes.
        if swizzle_in.node_name.is_some() || swizzle_in.node_graph.is_some() || swizzle_in.interface_name.is_some() {
            swizzle_in.value = None;
        }
        if let Some(value) = swizzle_in.value.clone() {
            // A constant of the channels of the value.
            let tokens: Vec<&str> = value.split([',', ' ']).filter(|t| !t.is_empty()).collect();
            let first = tokens.first().copied().unwrap_or_default();
            let mut picked: Vec<String> = Vec::new();
            for i in 0..dest_count {
                match channels.get(i) {
                    Some(&c) => match (channel_index(c), channel_constant(c)) {
                        (Some(index), _) => {
                            if let Some(token) = tokens.get(index) {
                                picked.push((*token).to_owned());
                            }
                        }
                        (None, Some(constant)) => picked.push(format!("{constant}.000000")),
                        (None, None) => picked.push(first.to_owned()),
                    },
                    None => picked.push(first.to_owned()),
                }
            }
            let n = &mut self.nodes[node];
            n.category = "constant".to_owned();
            n.inputs.push(value_input("value", &dest, &picked.join(", ")));
            n.inputs.remove(in_index);
        } else if dest_count == 1 {
            let n = &mut self.nodes[node];
            n.category = "extract".to_owned();
            if let Some(index) = channels.first().copied().and_then(channel_index) {
                set_input(n, "index", "integer", &index.to_string());
            }
        } else if source != dest
            && CONVERT_PATTERNS.contains(&(channels.iter().collect::<String>().as_str(), source_count))
        {
            self.nodes[node].category = "convert".to_owned();
        } else if source_count == 1 {
            let swizzle_in = self.nodes[node].inputs[in_index].clone();
            let n = &mut self.nodes[node];
            n.category = format!("combine{dest_count}");
            for i in 0..dest_count {
                let name = format!("in{}", i + 1);
                match channels.get(i).copied().and_then(channel_constant) {
                    Some(constant) => n.inputs.push(value_input(&name, "float", constant)),
                    None => n.inputs.push(Input {
                        name,
                        ..swizzle_in.clone()
                    }),
                }
            }
            n.inputs.remove(in_index);
        } else {
            let separate = Node {
                category: format!("separate{source_count}"),
                name: self.free_name("separate"),
                type_name: "multioutput".to_owned(),
                inputs: vec![self.nodes[node].inputs.remove(in_index)],
                ..Node::default()
            };
            let separate_name = separate.name.clone();
            self.nodes.insert(node, separate);
            let n = &mut self.nodes[node + 1];
            n.category = format!("combine{dest_count}");
            for i in 0..dest_count {
                let mut input = Input {
                    name: format!("in{}", i + 1),
                    type_name: "float".to_owned(),
                    ..Input::default()
                };
                match channels.get(i).copied() {
                    Some(c) if channel_index(c).is_some() => {
                        input.node_name = Some(separate_name.clone());
                        input.output = Some(format!("out{c}"));
                    }
                    Some(c) => input.value = channel_constant(c).map(str::to_owned),
                    // MaterialX names the output by the float input's type, a
                    // vector's first.
                    None => {
                        input.node_name = Some(separate_name.clone());
                        input.output = Some("outx".to_owned());
                    }
                }
                n.inputs.push(input);
            }
            return 1;
        }
        0
    }

    /// Rewrites a `normalmap`: in object space as a `normalize` of its input
    /// scaled to [-1, 1]; in tangent space without its `space`, given a
    /// bitangent across its normal and tangent where it sets either and no
    /// bitangent.
    fn normalmap(&mut self, node: usize) {
        let object = self.nodes[node]
            .inputs
            .iter()
            .any(|i| i.name == "space" && i.value.as_deref() == Some("object"));
        if object {
            let multiply = self.add_node("multiply", "multiply", "vector3");
            self.copy_input(node, "in", multiply, "in1");
            set_input(&mut self.nodes[multiply], "in2", "float", "2");
            let multiply_name = self.nodes[multiply].name.clone();
            let subtract = self.add_node("subtract", "subtract", "vector3");
            let subtract_name = self.nodes[subtract].name.clone();
            let n = &mut self.nodes[subtract];
            n.inputs.push(connected_input("in1", "vector3", &multiply_name));
            set_input(n, "in2", "float", "1");
            let n = &mut self.nodes[node];
            n.category = "normalize".to_owned();
            n.inputs = vec![connected_input("in", "vector3", &subtract_name)];
            if n.node_def.is_some() {
                n.node_def = Some("ND_normalize_vector3".to_owned());
            }
            return;
        }
        self.nodes[node].inputs.retain(|i| i.name != "space");
        let has = |name: &str| self.nodes[node].inputs.iter().any(|i| i.name == name);
        if (has("normal") || has("tangent")) && !has("bitangent") {
            let cross = self.add_node("crossproduct", "normalmap_cross", "vector3");
            self.copy_input(node, "normal", cross, "in1");
            self.copy_input(node, "tangent", cross, "in2");
            let cross_name = self.nodes[cross].name.clone();
            let normalize = self.add_node("normalize", "normalmap_cross_norm", "vector3");
            self.nodes[normalize]
                .inputs
                .push(connected_input("in", "vector3", &cross_name));
            let normalize_name = self.nodes[normalize].name.clone();
            self.nodes[node]
                .inputs
                .push(connected_input("bitangent", "vector3", &normalize_name));
        }
        let n = &mut self.nodes[node];
        if n.node_def.as_deref() == Some("ND_normalmap") {
            n.node_def = Some("ND_normalmap_float".to_owned());
        }
    }

    /// Adds a node of `category` and `mtype` after the others, named the
    /// first free name of `base`, and returns its index.
    fn add_node(&mut self, category: &str, base: &str, mtype: &str) -> usize {
        let node = Node {
            category: category.to_owned(),
            name: self.free_name(base),
            type_name: mtype.to_owned(),
            ..Node::default()
        };
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    /// Copies the input `from` of the node at `source` to the input `to` of
    /// the node at `dest`, with what it reads and its value, adding it with
    /// the source's type where it is not there (MaterialX
    /// `copyInputWithBindings`). Nothing is copied where the source has no
    /// such input.
    fn copy_input(&mut self, source: usize, from: &str, dest: usize, to: &str) {
        let Some(input) = self.nodes[source].inputs.iter().find(|i| i.name == from).cloned() else {
            return;
        };
        let copy = Input {
            name: to.to_owned(),
            ..input
        };
        let inputs = &mut self.nodes[dest].inputs;
        match inputs.iter_mut().find(|i| i.name == to) {
            Some(held) => *held = copy,
            None => inputs.push(copy),
        }
    }
}

/// The index of a swizzle's channel letter.
fn channel_index(c: char) -> Option<usize> {
    match c {
        'r' | 'x' => Some(0),
        'g' | 'y' => Some(1),
        'b' | 'z' => Some(2),
        'a' | 'w' => Some(3),
        _ => None,
    }
}

/// The value of a swizzle's constant channel, `0` or `1`.
fn channel_constant(c: char) -> Option<&'static str> {
    match c {
        '0' => Some("0"),
        '1' => Some("1"),
        _ => None,
    }
}

/// The channels of a type a swizzle reads or writes.
fn channel_count(mtype: &str) -> Option<usize> {
    match mtype {
        "float" => Some(1),
        "vector2" => Some(2),
        "color3" | "vector3" => Some(3),
        "color4" | "vector4" => Some(4),
        _ => None,
    }
}

/// The `channels` that make a swizzle a `convert`, each with the channel
/// count of its source.
const CONVERT_PATTERNS: &[(&str, usize)] = &[
    ("rgb", 3),
    ("rgb", 4),
    ("rgba", 4),
    ("xyz", 3),
    ("xyz", 4),
    ("xyzw", 4),
    ("rr", 1),
    ("rrr", 1),
    ("xx", 1),
    ("xxx", 1),
];

/// The type of source that a port's `channels` imply, for a port whose
/// source gives none.
fn channels_type(channels: &str) -> Option<&'static str> {
    match channels {
        "xx" | "xxx" | "xxxx" => Some("float"),
        "xyz" | "x" | "y" | "z" => Some("vector3"),
        "rgba" | "a" => Some("color4"),
        _ => None,
    }
}

/// The type of the source a port of `channels` and of the type `port`
/// reads: `upstream`, the type of the node it reads, or else the one its
/// channels imply. `None` where both the port and its source are floats,
/// whose channels go unread.
fn source_type(upstream: Option<&str>, channels: &str, port: &str) -> Option<String> {
    let upstream = upstream
        .filter(|t| !t.is_empty() && *t != "multioutput")
        .or_else(|| channels_type(channels))
        .unwrap_or(if port == "color3" { "color4" } else { "color3" });
    (upstream != "float" || port != "float").then(|| upstream.to_owned())
}

/// Makes `port` read the node `swizzle` in place of its source: its value,
/// node graph and interface input go (MaterialX `setConnectedNode`).
fn rewire(port: &mut Input, swizzle: &str) {
    port.node_name = Some(swizzle.to_owned());
    port.value = None;
    port.node_graph = None;
    port.interface_name = None;
}

/// Makes a `switch` reading a constant `which` of 5 or more read its first
/// input, the 1.38 fallback, among the 10 inputs of 1.39.
fn switch(node: &mut Node) {
    let Some(which) = node.inputs.iter_mut().find(|i| i.name == "which") else {
        return;
    };
    let Some(value) = which.value.as_deref() else {
        return;
    };
    let past = match which.type_name.as_str() {
        "integer" | "float" => value.trim().parse::<f64>().is_ok_and(|v| v >= 5.0),
        _ => false,
    };
    if past {
        which.value = Some("0".to_owned());
    }
}

/// Sets the input `name` of `node` to `value` of `mtype`, adding it where
/// the node has none (MaterialX `setInputValue`).
fn set_input(node: &mut Node, name: &str, mtype: &str, value: &str) {
    match node.inputs.iter_mut().find(|i| i.name == name) {
        Some(input) => {
            input.type_name = mtype.to_owned();
            input.value = Some(value.to_owned());
        }
        None => node.inputs.push(value_input(name, mtype, value)),
    }
}

/// An input `name` of `mtype` holding `value`.
fn value_input(name: &str, mtype: &str, value: &str) -> Input {
    Input {
        name: name.to_owned(),
        type_name: mtype.to_owned(),
        value: Some(value.to_owned()),
        ..Input::default()
    }
}

/// An input `name` of `mtype` reading the node `node`.
fn connected_input(name: &str, mtype: &str, node: &str) -> Input {
    Input {
        name: name.to_owned(),
        type_name: mtype.to_owned(),
        node_name: Some(node.to_owned()),
        ..Input::default()
    }
}

/// `name` with its trailing number one higher, or `2` appended where it ends
/// in none (MaterialX `incrementName`).
fn increment(name: &str) -> String {
    let stem = name.trim_end_matches(|c: char| c.is_ascii_digit());
    match name[stem.len()..].parse::<u64>() {
        Ok(n) => format!("{stem}{}", n + 1),
        Err(_) => format!("{name}2"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A name takes the next number, or `2` where it has none.
    #[test]
    fn names_increment() {
        assert_eq!(increment("swizzle"), "swizzle2");
        assert_eq!(increment("swizzle2"), "swizzle3");
        assert_eq!(increment("n9"), "n10");
    }

    /// Only a 1.38 document is upgraded; MaterialX reads no version of three
    /// parts.
    #[test]
    fn only_1_38() {
        for (version, upgraded) in [
            ("1.38", "1.39"),
            ("1.38.10", "1.38.10"),
            ("1.37", "1.37"),
            ("1.39", "1.39"),
        ] {
            let mut doc = Document {
                version: version.to_owned(),
                ..Document::default()
            };
            upgrade(&mut doc);
            assert_eq!(doc.version, upgraded, "{version}");
        }
    }
}
