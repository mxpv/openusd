//! The crate's integration tests, in one binary: a binary per file would link
//! the whole stack once per file.

#![allow(clippy::unwrap_used)]

mod common;

mod hd_renderer;
mod hd_scene_index_plugin;
mod hdsi_prim_managing;
mod render_control;
mod render_device_frames;
mod render_output;
mod render_settings_override;
mod render_targets;
mod usd_imaging_assets;
mod usd_imaging_camera;
mod usd_imaging_chain;
mod usd_imaging_collection;
mod usd_imaging_collections;
mod usd_imaging_contract;
mod usd_imaging_coord_sys;
mod usd_imaging_curves;
mod usd_imaging_draw_mode;
mod usd_imaging_extent_resolving;
mod usd_imaging_flattening;
mod usd_imaging_geom_subset;
mod usd_imaging_imageable;
mod usd_imaging_implicit;
mod usd_imaging_instance_proxy_path_translation;
mod usd_imaging_light;
mod usd_imaging_light_filter;
mod usd_imaging_material;
mod usd_imaging_material_binding;
mod usd_imaging_material_resolve;
mod usd_imaging_materialx;
mod usd_imaging_mesh;
mod usd_imaging_model;
mod usd_imaging_native_instancing;
mod usd_imaging_nurbs_patch;
mod usd_imaging_overs;
mod usd_imaging_particle_field;
mod usd_imaging_point_instancer;
mod usd_imaging_point_instancing;
mod usd_imaging_points;
mod usd_imaging_prim_info;
mod usd_imaging_primvars;
mod usd_imaging_render;
mod usd_imaging_render_flatten;
mod usd_imaging_render_schema;
mod usd_imaging_rerooting;
mod usd_imaging_scene_globals;
mod usd_imaging_stage;
mod usd_imaging_stage_time;
mod usd_imaging_stage_updates;
mod usd_imaging_update_scope;
mod usd_imaging_volume;
mod usd_imaging_xform;
