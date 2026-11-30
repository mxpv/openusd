//! The absolute root's data, as `UsdImagingDataSourceStage`: Hydra's
//! `sceneGlobals` (the stage's time range and rate, and its active render
//! settings when authored) and `__usdUpAxis`.
//!
//! UsdImaging also gives `system/assetResolution/resolverContext`; openusd
//! has no resolver context to give, so the root has no `system`.

use openusd::tf::Token;
use openusd::usd::Stage;
use openusd::vt::Value;
use openusd_schemas::geom::stage_up_axis;
use openusd_schemas::render::Settings;

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, DataSource};
use crate::hd::tokens::scene_globals as t;
use crate::usd_imaging::tokens::usd_up_axis;

/// The absolute root's container: `sceneGlobals` and `__usdUpAxis`.
pub struct Root(pub Stage);

impl Container for Root {
    fn names(&self) -> Vec<Token> {
        vec![Token::from(t::SCENE_GLOBALS), Token::from(usd_up_axis::USD_UP_AXIS)]
    }

    fn get(&self, name: &Token) -> Option<DataSource> {
        let stage = &self.0;
        if name == usd_up_axis::USD_UP_AXIS {
            // `UsdGeomGetStageUpAxis`: the authored axis, else the fallback.
            // An authored token naming neither `Y` nor `Z` is an error in
            // openusd, where C++ answers the token itself.
            let axis = match stage_up_axis(stage) {
                Ok(axis) => Token::from(axis.as_token()),
                Err(_) => match stage.stage_metadata("upAxis").ok().flatten()? {
                    Value::Token(token) => token,
                    _ => return None,
                },
            };
            return Some(container([(usd_up_axis::UP_AXIS, value(Value::Token(axis)))]));
        }
        if name != t::SCENE_GLOBALS {
            return None;
        }
        let mut entries = Vec::new();
        // Only when the stage authors a non-empty `renderSettingsPrimPath`.
        if let Ok(Some(path)) = Settings::stage_settings_path(stage) {
            entries.push((t::ACTIVE_RENDER_SETTINGS_PRIM, value(Value::Path(path))));
        }
        entries.extend([
            (t::START_TIME_CODE, value(stage.start_time_code())),
            (t::END_TIME_CODE, value(stage.end_time_code())),
            (t::TIME_CODES_PER_SECOND, value(stage.time_codes_per_second())),
        ]);
        Some(container(entries))
    }
}
