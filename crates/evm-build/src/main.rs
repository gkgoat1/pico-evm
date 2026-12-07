//! `evm-build --out DIR --item Name:tag:path.sol [--guest guest.bin]`
//!
//! Repeat `--item` for each contract. A path ending in `.bin` is copied as
//! runtime bytecode. Anything else is Solidity and needs the `solar` feature.
//! One pin (guest, irreducible, RAM bound, triple slot) is shared by the set.
//! Per-contract tags still differ.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use evm_build::{
    BuildError, Item, Pin, Source, build_set, default_irreducible, parse_word, read_guest,
};

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("evm-build: {err}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), BuildError> {
    let mut args = env::args().skip(1);
    let mut out = None;
    let mut guest = None;
    let mut ram_words = 4u32;
    let mut triple_slot = 0u32;
    let mut irreducible = default_irreducible();
    let mut items: Vec<(String, u8, PathBuf)> = Vec::new();

    while let Some(arg) = args.next() {
        let mut val = || {
            args.next()
                .ok_or_else(|| BuildError(format!("missing value after {arg}")))
        };
        match arg.as_str() {
            "--out" => out = Some(PathBuf::from(val()?)),
            "--guest" => guest = Some(PathBuf::from(val()?)),
            "--ram-words" => {
                ram_words = val()?
                    .parse()
                    .map_err(|_| BuildError("ram-words is not a u32".into()))?;
            }
            "--triple-slot" => {
                triple_slot = val()?
                    .parse()
                    .map_err(|_| BuildError("triple-slot is not a u32".into()))?;
            }
            "--irreducible" => irreducible = parse_word(&val()?)?,
            "--item" => {
                let spec = val()?;
                let mut parts = spec.splitn(3, ':');
                let name = parts
                    .next()
                    .ok_or_else(|| BuildError("item needs Name:tag:path".into()))?
                    .to_string();
                let tag: u8 = parts
                    .next()
                    .ok_or_else(|| BuildError("item needs Name:tag:path".into()))?
                    .parse()
                    .map_err(|_| BuildError("item tag is not a u8".into()))?;
                let path = PathBuf::from(
                    parts
                        .next()
                        .ok_or_else(|| BuildError("item needs Name:tag:path".into()))?,
                );
                items.push((name, tag, path));
            }
            "--help" | "-h" => {
                println!(
                    "evm-build --out DIR --item Name:tag:path [--item ...] [--guest FILE] [--ram-words N] [--triple-slot N] [--irreducible HEX]"
                );
                return Ok(());
            }
            other => return Err(BuildError(format!("unknown argument {other}"))),
        }
    }

    let out = out.ok_or_else(|| BuildError("missing --out".into()))?;
    if items.is_empty() {
        return Err(BuildError("missing --item".into()));
    }
    let guest_bytes = read_guest(guest.as_deref())?;
    let pin = Pin {
        guest: guest_bytes,
        irreducible,
        ram_words,
        triple_slot,
    };

    let mut built_items = Vec::with_capacity(items.len());
    for (name, tag, path) in items {
        let source = if path.extension().and_then(|e| e.to_str()) == Some("bin") {
            Source::Runtime(std::fs::read(&path).map_err(|e| {
                BuildError(format!("{}: {e}", path.display()))
            })?)
        } else {
            Source::Solidity(std::fs::read_to_string(&path).map_err(|e| {
                BuildError(format!("{}: {e}", path.display()))
            })?)
        };
        built_items.push(Item {
            name,
            tag,
            pin: pin.clone(),
            source,
        });
    }

    let built = build_set(&built_items, &out)?;
    println!(
        "wrote {} blobs and {} (root {})",
        built.blobs.len(),
        out.join("ROOT.bin").display(),
        hex_word(&built.root)
    );
    Ok(())
}

fn hex_word(word: &[u8; 32]) -> String {
    word.iter().map(|b| format!("{b:02x}")).collect()
}
