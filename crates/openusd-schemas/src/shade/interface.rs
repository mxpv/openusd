//! Reverse queries for NodeGraph interface-input connections.

use openusd::Result;

use openusd::{sdf, usd};

use super::connectable::authored_inputs;
use super::tokens::NODE_GRAPH;
use super::{Connectable, ConnectableContext, Input, Material, NodeGraph};

/// A NodeGraph's interface inputs and the inputs that consume their values.
///
/// Entries follow the container's composed input order. Every authored
/// interface input has an entry, including inputs with no consumers.
#[derive(Clone, Default)]
pub struct InterfaceInputConsumersMap {
    entries: Vec<InterfaceInputConsumers>,
    /// Entry position by interface-input property path; the entry's stage
    /// identity is confirmed on lookup.
    index: sdf::PathMap<usize>,
}

impl InterfaceInputConsumersMap {
    /// The number of interface inputs represented by the map.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the container has no authored interface inputs.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The consumers for `interface_input`, or `None` when the map has no entry
    /// with the same stage identity and path.
    pub fn consumers(&self, interface_input: &Input) -> Option<&[Input]> {
        self.entry(interface_input).map(|entry| entry.consumers.as_slice())
    }

    /// Iterate over interface inputs and their consumers in composed order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&Input, &[Input])> {
        self.entries
            .iter()
            .map(|entry| (&entry.interface_input, entry.consumers.as_slice()))
    }

    fn entry(&self, interface_input: &Input) -> Option<&InterfaceInputConsumers> {
        let entry = &self.entries[*self.index.get(interface_input.path())?];
        same_input(&entry.interface_input, interface_input).then_some(entry)
    }

    fn entry_mut(&mut self, stage: &usd::Stage, path: &sdf::Path) -> Option<&mut InterfaceInputConsumers> {
        let position = *self.index.get(path)?;
        let entry = &mut self.entries[position];
        input_matches(&entry.interface_input, stage, path).then_some(entry)
    }

    fn insert(&mut self, entry: InterfaceInputConsumers) {
        self.index
            .insert(entry.interface_input.path().clone(), self.entries.len());
        self.entries.push(entry);
    }
}

/// One interface input and the consumers recorded for it during the walk.
#[derive(Clone)]
struct InterfaceInputConsumers {
    interface_input: Input,
    consumers: Vec<Input>,
    /// Consumer property paths already recorded, deduping converging
    /// connections while the direct map is built.
    seen: sdf::PathSet,
}

impl InterfaceInputConsumers {
    fn new(interface_input: Input) -> Self {
        InterfaceInputConsumers {
            interface_input,
            consumers: Vec::new(),
            seen: sdf::PathSet::default(),
        }
    }

    fn push_consumer(&mut self, consumer: Input) {
        if self.seen.insert(consumer.path().clone()) {
            self.consumers.push(consumer);
        }
    }
}

/// The interface-input queries shared by [`NodeGraph`] and [`Material`].
///
/// A non-transitive map reports shader inputs and nested NodeGraph or Material
/// inputs that connect directly to this container's interface. A transitive
/// map follows nested container inputs to their leaf shader inputs. A nested
/// interface input with no consumers remains in the transitive result.
pub trait NodeGraphInterface: Connectable {
    /// Compute the reverse map from interface inputs to their consumers.
    ///
    /// This walks the active, loaded, defined, non-abstract descendants rooted
    /// at this container and stops at instances, unless the container is
    /// itself an instance proxy, beneath which every prim is one. It is the
    /// Rust counterpart of
    /// `UsdShadeNodeGraph::ComputeInterfaceInputConsumersMap`.
    fn interface_input_consumers(&self, transitive: bool) -> Result<InterfaceInputConsumersMap> {
        ConnectableContext::default().interface_input_consumers(self, transitive)
    }
}

impl NodeGraphInterface for NodeGraph {}
impl NodeGraphInterface for Material {}

impl ConnectableContext {
    /// The consumers of each of `container`'s interface inputs, as
    /// [`NodeGraphInterface::interface_input_consumers`] maps them, each
    /// prim on the way asked of this context whether it is connectable.
    pub fn interface_input_consumers(
        &self,
        container: &(impl NodeGraphInterface + ?Sized),
        transitive: bool,
    ) -> Result<InterfaceInputConsumersMap> {
        let root = container.prim();
        let direct = compute_direct_map(self, root)?;
        if !transitive {
            return Ok(direct);
        }

        let mut nested_maps = sdf::PathMap::default();
        collect_nested_maps(self, &direct, root.stage(), &mut nested_maps)?;
        if nested_maps.is_empty() {
            return Ok(direct);
        }

        let mut resolved = InterfaceInputConsumersMap::default();
        for (interface_input, consumers) in direct.iter() {
            let mut entry = InterfaceInputConsumers::new(interface_input.clone());
            entry.consumers = resolve_consumers(consumers, &nested_maps);
            resolved.insert(entry);
        }
        Ok(resolved)
    }
}

/// Builds the non-transitive map for `root`: every interface input of the
/// container, each with the consumer inputs inside the container's subtree
/// that connect directly to it.
fn compute_direct_map(context: &ConnectableContext, root: &usd::Prim) -> Result<InterfaceInputConsumersMap> {
    let mut result = InterfaceInputConsumersMap::default();
    // The container's own inputs are its interface whatever its behavior
    // (C++ `nodeGraph.GetInputs()`, `nodeGraph.cpp:225-228`).
    for interface_input in authored_inputs(root)? {
        result.insert(InterfaceInputConsumers::new(interface_input));
    }

    for prim in root.filtered_descendants(usd::PrimPredicate::DEFAULT)? {
        let prim = prim?;
        let Some(inputs) = connectable_inputs(context, &prim)? else {
            continue;
        };
        for input in inputs {
            for source in input.connected_sources()?.sources() {
                if source.source_type() != super::AttributeType::Input || source.prim().path() != root.path() {
                    continue;
                }
                if let Some(entry) = result.entry_mut(source.prim().stage(), source.path()) {
                    entry.push_consumer(input.clone());
                }
            }
        }
    }
    Ok(result)
}

/// The authored inputs of `prim` when `context` gives it a behavior, which is
/// what makes it connectable (C++ `UsdShadeConnectableAPI` over `prim`,
/// `nodeGraph.cpp:236-238`), or `None` for a prim whose inputs never consume.
fn connectable_inputs(context: &ConnectableContext, prim: &usd::Prim) -> Result<Option<Vec<Input>>> {
    if context.behaviors().behavior(prim)?.is_none() {
        return Ok(None);
    }
    Ok(Some(authored_inputs(prim)?))
}

/// Computes the direct map of every NodeGraph reachable through consumer
/// inputs, keyed by prim path (C++
/// `_RecursiveComputeNodeGraphInterfaceInputConsumers`, which recurses on a
/// `UsdShadeNodeGraph`). Every other consumer is visited once and dropped.
fn collect_nested_maps(
    context: &ConnectableContext,
    consumers: &InterfaceInputConsumersMap,
    stage: &usd::Stage,
    maps: &mut sdf::PathMap<InterfaceInputConsumersMap>,
) -> Result<()> {
    let mut pending = nested_container_paths(consumers);
    pending.reverse();
    let mut visited = sdf::PathSet::default();
    while let Some(path) = pending.pop() {
        if !visited.insert(path.clone()) {
            continue;
        }
        let prim = stage.prim(path.clone())?;
        if !prim.is_a(NODE_GRAPH)? {
            continue;
        }
        let nested = compute_direct_map(context, &prim)?;
        let mut nested_paths = nested_container_paths(&nested);
        nested_paths.reverse();
        maps.insert(path, nested);
        pending.extend(nested_paths);
    }
    Ok(())
}

/// The owning-prim path of every consumer in `consumers`, in map order.
/// Duplicates (one prim consuming through several inputs) are kept; the
/// caller's visited set collapses them.
fn nested_container_paths(consumers: &InterfaceInputConsumersMap) -> Vec<sdf::Path> {
    consumers
        .iter()
        .flat_map(|(_, consumers)| consumers)
        .map(|consumer| consumer.path().prim_path())
        .collect()
}

/// Follows container-interface consumers through `nested_maps` to their leaf
/// inputs, in worklist order. A consumer outside any container map is a leaf;
/// a nested interface input with no consumers of its own is kept, and a
/// converging path is visited once.
fn resolve_consumers(consumers: &[Input], nested_maps: &sdf::PathMap<InterfaceInputConsumersMap>) -> Vec<Input> {
    let mut pending: Vec<Input> = consumers.iter().rev().cloned().collect();
    let mut visited = sdf::PathSet::default();
    let mut resolved = Vec::new();
    while let Some(consumer) = pending.pop() {
        if !visited.insert(consumer.path().clone()) {
            continue;
        }
        let Some(map) = nested_maps.get(&consumer.path().prim_path()) else {
            resolved.push(consumer);
            continue;
        };
        let Some(nested) = map.consumers(&consumer) else {
            continue;
        };
        if nested.is_empty() {
            resolved.push(consumer);
        } else {
            pending.extend(nested.iter().rev().cloned());
        }
    }
    resolved
}

/// Whether two inputs denote the same attribute: same stage instance, same
/// property path.
fn same_input(left: &Input, right: &Input) -> bool {
    input_matches(left, right.attribute().stage(), right.path())
}

/// Whether `input` denotes the attribute at `path` on the stage instance
/// `stage`.
fn input_matches(input: &Input, stage: &usd::Stage, path: &sdf::Path) -> bool {
    input.attribute().stage() == stage && input.path() == path
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SchemaError;
    use openusd::vt;

    use crate::shade::Shader;
    use openusd::Result;
    use openusd::usd::SchemaBase;

    fn paths(inputs: &[Input]) -> Vec<&str> {
        inputs.iter().map(|input| input.path().as_str()).collect()
    }

    #[test]
    fn direct_consumers() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let graph = NodeGraph::define(&stage, "/Graph")?;
        let gain = graph.create_input("gain", "float")?;
        let unused = graph.create_input("unused", "float")?;
        let shader = Shader::define(&stage, "/Graph/Shader")?;
        shader.create_input("gain", "float")?.connect_to(&gain)?;
        let nested = NodeGraph::define(&stage, "/Graph/Nested")?;
        nested.create_input("gain", "float")?.connect_to(&gain)?;

        let map = graph.interface_input_consumers(false)?;
        assert_eq!(map.len(), 2);
        assert_eq!(
            paths(map.consumers(&gain).expect("gain entry")),
            ["/Graph/Shader.inputs:gain", "/Graph/Nested.inputs:gain"]
        );
        assert!(map.consumers(&unused).expect("unused entry").is_empty());
        Ok(())
    }

    #[test]
    fn consumer_deduplication() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let graph = NodeGraph::define(&stage, "/Graph")?;
        let gain = graph.create_input("gain", "float")?;
        let nested = NodeGraph::define(&stage, "/Graph/Nested")?;
        let first = nested.create_input("first", "float")?;
        first.set_connections([gain.path().clone(), gain.path().clone()])?;
        let second = nested.create_input("second", "float")?;
        second.connect_to(&gain)?;
        let shader = Shader::define(&stage, "/Graph/Nested/Shader")?;
        let shader_gain = shader.create_input("gain", "float")?;
        shader_gain.set_connections([first.path().clone(), second.path().clone()])?;

        let direct = graph.interface_input_consumers(false)?;
        assert_eq!(
            paths(direct.consumers(&gain).expect("gain entry")),
            [first.path().as_str(), second.path().as_str()]
        );

        let transitive = graph.interface_input_consumers(true)?;
        assert_eq!(
            paths(transitive.consumers(&gain).expect("gain entry")),
            [shader_gain.path().as_str()]
        );
        Ok(())
    }

    #[test]
    fn stage_bound_lookup() -> Result<(), SchemaError> {
        let first_stage = crate::tests::stage("same.usda")?;
        let first_graph = NodeGraph::define(&first_stage, "/Graph")?;
        let first_gain = first_graph.create_input("gain", "float")?;
        let shader = Shader::define(&first_stage, "/Graph/Shader")?;
        shader.create_input("gain", "float")?.connect_to(&first_gain)?;
        let map = first_graph.interface_input_consumers(false)?;

        let second_stage = crate::tests::stage("same.usda")?;
        let second_graph = NodeGraph::define(&second_stage, "/Graph")?;
        let second_gain = second_graph.create_input("gain", "float")?;

        assert_eq!(map.consumers(&first_gain).expect("first-stage entry").len(), 1);
        assert!(map.consumers(&second_gain).is_none());
        Ok(())
    }

    #[test]
    fn transitive_consumers() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let graph = NodeGraph::define(&stage, "/Graph")?;
        let gain = graph.create_input("gain", "float")?;
        let spare = graph.create_input("spare", "float")?;
        let nested = NodeGraph::define(&stage, "/Graph/Nested")?;
        let nested_gain = nested.create_input("gain", "float")?;
        nested_gain.connect_to(&gain)?;
        let nested_spare = nested.create_input("spare", "float")?;
        nested_spare.connect_to(&spare)?;
        let shader = Shader::define(&stage, "/Graph/Nested/Shader")?;
        shader.create_input("gain", "float")?.connect_to(&nested_gain)?;

        let map = graph.interface_input_consumers(true)?;
        assert_eq!(
            paths(map.consumers(&gain).expect("gain entry")),
            ["/Graph/Nested/Shader.inputs:gain"]
        );
        assert_eq!(
            paths(map.consumers(&spare).expect("spare entry")),
            [nested_spare.path().as_str()]
        );
        Ok(())
    }

    #[test]
    fn material_transitive() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let graph = NodeGraph::define(&stage, "/Graph")?;
        let gain = graph.create_input("gain", "float")?;
        let material = Material::define(&stage, "/Graph/Mat")?;
        let material_gain = material.create_input("gain", "float")?;
        material_gain.connect_to(&gain)?;
        let shader = Shader::define(&stage, "/Graph/Mat/Shader")?;
        let shader_gain = shader.create_input("gain", "float")?;
        shader_gain.connect_to(&material_gain)?;

        let direct = graph.interface_input_consumers(false)?;
        assert_eq!(
            paths(direct.consumers(&gain).expect("gain entry")),
            [material_gain.path().as_str()]
        );

        let transitive = graph.interface_input_consumers(true)?;
        assert_eq!(
            paths(transitive.consumers(&gain).expect("gain entry")),
            [shader_gain.path().as_str()]
        );
        Ok(())
    }

    #[test]
    fn material_consumers() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let material = Material::define(&stage, "/Mat")?;
        let roughness = material.create_input("roughness", "float")?;
        let shader = Shader::define(&stage, "/Mat/Surface")?;
        shader.create_input("roughness", "float")?.connect_to(&roughness)?;

        let map = material.interface_input_consumers(false)?;
        assert_eq!(
            paths(map.consumers(&roughness).expect("roughness entry")),
            ["/Mat/Surface.inputs:roughness"]
        );
        Ok(())
    }

    #[test]
    fn filtered_consumers() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let graph = NodeGraph::define(&stage, "/Graph")?;
        let gain = graph.create_input("gain", "float")?;
        let active = Shader::define(&stage, "/Graph/Active")?;
        active.create_input("gain", "float")?.connect_to(&gain)?;

        let inactive = NodeGraph::define(&stage, "/Graph/Inactive")?;
        let inactive_shader = Shader::define(&stage, "/Graph/Inactive/Shader")?;
        inactive_shader.create_input("gain", "float")?.connect_to(&gain)?;
        inactive.prim().set_active(false)?;

        let undefined_shader = Shader::define(&stage, "/Graph/Undefined/Shader")?;
        undefined_shader.create_input("gain", "float")?.connect_to(&gain)?;

        stage.define_prim("/Graph/Abstract")?;
        let abstract_shader = Shader::define(&stage, "/Graph/Abstract/Shader")?;
        abstract_shader.create_input("gain", "float")?.connect_to(&gain)?;
        // Defining the shaders defined their parents; the specifiers under
        // test are authored after.
        stage.prim("/Graph/Undefined")?.set_specifier(sdf::Specifier::Over)?;
        stage.prim("/Graph/Abstract")?.set_specifier(sdf::Specifier::Class)?;

        let map = graph.interface_input_consumers(false)?;
        assert_eq!(
            paths(map.consumers(&gain).expect("gain entry")),
            ["/Graph/Active.inputs:gain"]
        );
        Ok(())
    }

    /// Only a prim with a connectable behavior consumes an interface input: a
    /// Shader does, while a typed `Scope` and an untyped prim do not.
    #[test]
    fn scope_not_interface() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let graph = NodeGraph::define(&stage, "/Graph")?;
        let gain = graph.create_input("gain", "float")?;
        let shader = Shader::define(&stage, "/Graph/Shader")?;
        shader.create_input("gain", "float")?.connect_to(&gain)?;
        let scope = stage.define_typed_prim("/Graph/Scope", "Scope")?;
        Input::new(scope.create_attribute("inputs:gain", "float")?).connect_to(&gain)?;
        let plain = stage.define_prim("/Graph/Plain")?;
        Input::new(plain.create_attribute("inputs:gain", "float")?).connect_to(&gain)?;

        let map = graph.interface_input_consumers(false)?;
        assert_eq!(
            paths(map.consumers(&gain).expect("gain entry")),
            ["/Graph/Shader.inputs:gain"]
        );
        Ok(())
    }

    #[test]
    fn instance_consumers() -> Result<(), SchemaError> {
        let stage = crate::tests::stage("anon.usda")?;
        let source = NodeGraph::define(&stage, "/Source")?;
        let gain = source.create_input("gain", "float")?;
        let shader = Shader::define(&stage, "/Source/Shader")?;
        shader.create_input("gain", "float")?.connect_to(&gain)?;

        let prim = stage.define_prim("/Instance")?;
        prim.set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Source")?,
                ..Default::default()
            }])),
        )?;
        prim.set_instanceable(true)?;
        let instance = NodeGraph::get(&stage, "/Instance")?.expect("node graph instance");
        let instance_gain = instance.input("gain");

        let map = instance.interface_input_consumers(false)?;
        assert!(map.consumers(&instance_gain).expect("gain entry").is_empty());
        Ok(())
    }

    #[test]
    fn deep_consumer_chain() -> Result<()> {
        const DEPTH: usize = 10_000;

        let stage = crate::tests::stage("anon.usda")?;
        let mut chain = Vec::with_capacity(DEPTH);
        for index in 0..DEPTH {
            let name = sdf::path(format!("N{index}"))?;
            let prim_path = sdf::Path::abs_root().append_path(name)?;
            let input_path = prim_path.append_property("inputs:value")?;
            chain.push(Input::new(stage.attribute(input_path)?));
        }

        let mut maps = sdf::PathMap::with_capacity_and_hasher(DEPTH - 1, sdf::PathHasher::default());
        for pair in chain.windows(2) {
            let mut map = InterfaceInputConsumersMap::default();
            let mut entry = InterfaceInputConsumers::new(pair[0].clone());
            entry.push_consumer(pair[1].clone());
            map.insert(entry);
            maps.insert(pair[0].prim().path().clone(), map);
        }

        let resolved = resolve_consumers(&chain[..1], &maps);
        assert_eq!(paths(&resolved), [chain.last().expect("last input").path().as_str()]);
        Ok(())
    }
}
