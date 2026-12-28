//! Hydra settings on USD prims, including instance expansion.

use openusd::usd;

openusd::include_schema!("usdHydra");

impl PrimAPI {
    /// Whether Hydra expands instances at or below `prim` (C++
    /// `UsdHydraPrimAPI::ShouldExpandInstancesForPrim`). An ancestor's
    /// request covers the whole subtree, even below an explicit false.
    pub fn should_expand_instances(prim: &usd::Prim) -> openusd::Result<bool> {
        for ancestor in prim.ancestors() {
            if ancestor.attribute(tokens::HYDRA_EXPAND_INSTANCES).get::<bool>()? == Some(true) {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
