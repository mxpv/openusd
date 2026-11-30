//! Print or convert USD layers, like C++ `usdcat`.
//!
//! Each input is read as a single layer and printed to stdout as `usda` text.
//! With `-o`, the one input is written to the output file instead, in the
//! format its extension names. A `.usd` output is a crate file unless
//! `--usdFormat usda` asks for text.
//!
//! With `--flatten`, each input is opened as a stage and its composed scene is
//! written as one layer, with sublayers, references, payloads and variants
//! resolved into plain prims.
//!
//! An input that fails to read is reported and the others are still printed;
//! the tool then exits with status 1. The C++ tool's `--loadOnly`,
//! `--flattenLayerStack`, `--mask`, `--layerMetadata` and
//! `--skipSourceFileComment` options are not supported here, and a flattened
//! layer carries no comment naming its source.
//!
//! # Usage
//! ```bash
//! cargo run -p openusd --example usdcat -- scene.usdc
//! cargo run -p openusd --example usdcat -- scene.usda -o scene.usdc
//! cargo run -p openusd --example usdcat -- scene.usda -o scene.usd --usdFormat usda
//! cargo run -p openusd --example usdcat -- --flatten shot.usda -o shot_flat.usdc
//! ```

use std::env;
use std::io;
use std::path::Path;
use std::process::ExitCode;

use openusd::{Result, sdf, usd};

/// The usage line printed for a malformed command line.
const USAGE: &str = "usage: usdcat [--flatten] [-o <output>] [--usdFormat usda|usdc] <input>...";

fn main() -> ExitCode {
    let args = match Args::parse(env::args().skip(1)) {
        Ok(args) => args,
        Err(error) => {
            eprintln!("error: {error}\n{USAGE}");
            return ExitCode::from(2);
        }
    };

    let mut status = ExitCode::SUCCESS;
    let mut stdout = io::stdout().lock();
    for input in &args.inputs {
        let written = read(input, args.flatten).and_then(|layer| match &args.output {
            Some(output) => {
                let mut format_args = sdf::FileFormatArgs::new();
                if let Some(id) = &args.usd_format {
                    format_args.insert(sdf::UsdFileFormat::FORMAT_ARG.to_owned(), id.clone());
                }
                Ok(layer.export_with(output, &format_args)?)
            }
            None => Ok(sdf::usda::TextWriter::write(layer.data(), &mut stdout)?),
        });
        if let Err(error) = written {
            eprintln!("error: {input}: {error}");
            status = ExitCode::FAILURE;
        }
    }
    status
}

/// The command line.
#[derive(Default)]
struct Args {
    /// The layers to read.
    inputs: Vec<String>,
    /// The file to write, in place of printing to stdout.
    output: Option<String>,
    /// The encoding of a `.usd` output: `usda` or `usdc`.
    usd_format: Option<String>,
    /// Whether to compose each input as a stage and write the result.
    flatten: bool,
}

impl Args {
    /// The arguments in `args`, or what is wrong with them.
    fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut parsed = Args::default();
        while let Some(arg) = args.next() {
            let mut value = || args.next().ok_or(format!("{arg} needs a value"));
            match arg.as_str() {
                "-o" | "--out" => parsed.output = Some(value()?),
                "--usdFormat" => parsed.usd_format = Some(value()?),
                "-f" | "--flatten" => parsed.flatten = true,
                _ if arg.starts_with('-') => return Err(format!("unknown option {arg}")),
                _ => parsed.inputs.push(arg),
            }
        }
        // The checks C++ makes: one output takes one input, `--usdFormat`
        // chooses how a `.usd` output is encoded, and stdout takes text.
        if parsed.inputs.is_empty() {
            return Err("no input".to_owned());
        }
        match &parsed.output {
            Some(_) if parsed.inputs.len() > 1 => Err("-o takes a single input".to_owned()),
            Some(output)
                if parsed.usd_format.is_some() && Path::new(output).extension().is_none_or(|ext| ext != "usd") =>
            {
                Err("--usdFormat needs an output ending in .usd".to_owned())
            }
            None if parsed.usd_format.as_deref().is_some_and(|id| id != "usda") => {
                Err("stdout takes --usdFormat usda only".to_owned())
            }
            _ => Ok(parsed),
        }
    }
}

/// The layer `input` names, or with `flatten`, the stage it roots composed
/// into one layer.
fn read(input: &str, flatten: bool) -> Result<sdf::Layer> {
    if flatten {
        usd::Stage::open(input)?.flatten()
    } else {
        sdf::Layer::open(input)
    }
}
