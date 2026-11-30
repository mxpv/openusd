//! Author a variant set and reference it from another layer, following the
//! OpenUSD "Authoring Variants" and "Referencing Layers" tutorials.
//!
//! The example writes two layers into the current directory:
//!
//! - `HelloWorld.usda`, a sphere under `/hello`, whose `shadingVariant` set
//!   gives the sphere a red, a green or a blue display color, with green
//!   selected.
//! - `RefExample.usda`, which references `HelloWorld.usda` from `/refSphere`
//!   and selects the red variant over it.
//!
//! It then prints the color the sphere composes to under `/refSphere`.
//!
//! # Usage
//! ```bash
//! cargo run -p openusd --example authoring_variants
//! ```

use openusd::{Result, gf, sdf, usd};

fn main() -> Result<()> {
    create_hello_world()?;
    println!("Wrote HelloWorld.usda");

    let stage = create_ref_example()?;
    println!("Wrote RefExample.usda");

    // The composed sphere takes its color from the variant the referencing
    // layer selects.
    let color: Option<Vec<gf::Vec3f>> = stage
        .prim("/refSphere/world")?
        .attribute("primvars:displayColor")
        .get()?;
    println!("/refSphere/world displayColor = {color:?}");
    Ok(())
}

/// Write `HelloWorld.usda`: the sphere and its `shadingVariant` set.
fn create_hello_world() -> Result<()> {
    let stage = usd::Stage::create("HelloWorld.usda")?;
    let hello = stage.define_typed_prim("/hello", "Xform")?;
    let sphere = stage.define_typed_prim("/hello/world", "Sphere")?;
    stage.set_default_prim("hello")?;

    // The attribute is declared outside the variants. Each variant authors
    // only its value. It is not `custom`: `Sphere` declares it in the
    // `UsdGeom` schemas, which this crate leaves to `openusd-schemas`.
    let color = sphere
        .attribute_builder("primvars:displayColor", "color3f[]")
        .custom(false)
        .build()?;

    // The set sits on the default prim, so a layer referencing it selects a
    // variant on the prim that holds the reference.
    let shading = hello
        .variant_sets()
        .add("shadingVariant", usd::ListPosition::default())?;
    for (name, rgb) in [
        ("red", gf::vec3f(1.0, 0.0, 0.0)),
        ("green", gf::vec3f(0.0, 1.0, 0.0)),
        ("blue", gf::vec3f(0.0, 0.0, 1.0)),
    ] {
        shading.add_variant(name, usd::ListPosition::default())?;
        shading.set_selection(name)?;
        // While the context is alive, edits land inside the selected variant,
        // at `/hello{shadingVariant=<name>}world`.
        let _context = stage.edit_context(shading.edit_target(None)?)?;
        color.clone().set(vec![rgb])?;
    }
    shading.set_selection("green")?;

    stage.root_layer().save()?;
    Ok(())
}

/// Write `RefExample.usda`, which references `HelloWorld.usda` and selects
/// its red variant, and return the stage composed on it.
fn create_ref_example() -> Result<usd::Stage> {
    let stage = usd::Stage::create("RefExample.usda")?;
    let sphere = stage.override_prim("/refSphere")?;
    // A reference with no prim path targets the layer's default prim,
    // `/hello`.
    sphere.references().add(sdf::Reference {
        asset_path: "./HelloWorld.usda".to_owned(),
        ..Default::default()
    })?;
    sphere.variant_sets().set_selection("shadingVariant", "red")?;

    stage.root_layer().save()?;
    Ok(stage)
}
