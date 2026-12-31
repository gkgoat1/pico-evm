//! Host-side thumb1 PIC image generator.
//!
//! The generator invokes the same GNU Arm tools as the firmware build.  Every
//! entry is a leaf with local branches, local helpers, and local constants.
//! Shared tables live in the image pool and arrive as the fourth argument.
//! Objects with any relocation are rejected.

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use lwe_core::{params_hash, Arch, Entry, Image, Op, Params};

const NTT_ASM: &str = include_str!("../asm/ntt.S");
const INTT_ASM: &str = include_str!("../asm/intt.S");
static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

#[derive(Debug)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

fn err<T>(message: impl Into<String>) -> Result<T, Error> {
    Err(Error(message.into()))
}

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Result<Self, Error> {
        let serial = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "lwe-jit-{}-{serial}",
            std::process::id()
        ));
        fs::create_dir_all(&path).map_err(|e| Error(format!("{}: {e}", path.display())))?;
        Ok(Self(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(tool: &str, args: &[&str]) -> Result<String, Error> {
    let output = Command::new(tool)
        .args(args)
        .output()
        .map_err(|e| Error(format!("run {tool}: {e}")))?;
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    if !output.status.success() {
        return err(format!("{tool} failed: {stdout}{stderr}"));
    }
    Ok(stdout)
}

fn symbol(object: &Path, name: &str) -> Result<(u32, u32), Error> {
    let output = run(
        "arm-none-eabi-nm",
        &["-n", "-S", "--defined-only", object.to_str().ok_or_else(|| Error("object path".into()))?],
    )?;
    for line in output.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.len() == 4 && fields[3] == name {
            let off = u32::from_str_radix(fields[0], 16)
                .map_err(|_| Error(format!("symbol offset: {line}")))?;
            let size = u32::from_str_radix(fields[1], 16)
                .map_err(|_| Error(format!("symbol size: {line}")))?;
            return Ok((off, size));
        }
    }
    err(format!("missing symbol {name}"))
}

/// Generate the initial ML-DSA-44 image.  Other parameter sets are rejected
/// until their assembly templates and conformance vectors are added.
pub fn generate(params: &Params) -> Result<Image, Error> {
    if params != &lwe_core::mldsa44::PARAMS {
        return err("only the ML-DSA-44 template has conformance vectors");
    }
    let temp = TempDir::new()?;
    let source = temp.path().join("core.S");
    let object = temp.path().join("core.o");
    let binary = temp.path().join("code.bin");
    fs::write(&source, format!("{NTT_ASM}\n{INTT_ASM}"))
        .map_err(|e| Error(format!("write assembly: {e}")))?;
    run(
        "arm-none-eabi-gcc",
        &[
            "-mcpu=cortex-m0plus",
            "-mthumb",
            "-ffreestanding",
            "-fno-builtin",
            "-c",
            source.to_str().ok_or_else(|| Error("assembly path".into()))?,
            "-o",
            object.to_str().ok_or_else(|| Error("object path".into()))?,
        ],
    )?;

    let relocations = run(
        "arm-none-eabi-readelf",
        &["-r", object.to_str().ok_or_else(|| Error("object path".into()))?],
    )?;
    if !relocations.contains("There are no relocations in this file") {
        return err(format!("PIC entry has relocations: {relocations}"));
    }

    run(
        "arm-none-eabi-objcopy",
        &[
            "-O",
            "binary",
            "-j",
            ".text",
            object.to_str().ok_or_else(|| Error("object path".into()))?,
            binary.to_str().ok_or_else(|| Error("binary path".into()))?,
        ],
    )?;
    let code = fs::read(&binary).map_err(|e| Error(format!("read code: {e}")))?;
    let (ntt_off, ntt_size) = symbol(&object, "lwe_ntt")?;
    let (intt_off, intt_size) = symbol(&object, "lwe_intt")?;
    if ntt_off != 0
        || ntt_size == 0
        || intt_off < ntt_off + ntt_size
        || intt_off % 512 != 0
        || intt_size == 0
        || (ntt_off + ntt_size) % 2 != 0
        || (intt_off + intt_size) % 2 != 0
        || intt_off as usize + intt_size as usize != code.len()
    {
        return err(format!(
            "invalid entry layout: NTT={ntt_off}+{ntt_size} INTT={intt_off}+{intt_size} code={}",
            code.len()
        ));
    }
    let entry = |op: Op, off: u32, size: u32| -> Result<Entry, Error> {
        Ok(Entry {
            op: op.id(),
            flags: u16::try_from(size / 2).map_err(|_| Error("entry too large".into()))?,
            off,
        })
    };
    let mut pool = Vec::with_capacity(lwe_core::mldsa::ZETAS.len() * 4);
    for zeta in lwe_core::mldsa::ZETAS {
        pool.extend_from_slice(&zeta.to_le_bytes());
    }
    let image = Image {
        version: 1,
        arch: Arch::Thumb1Pic as u16,
        params_hash: params_hash(params),
        scratch_bytes: 0,
        stack_bytes: 512,
        code,
        entries: vec![
            entry(Op::Ntt, ntt_off, ntt_size)?,
            entry(Op::Intt, intt_off, intt_size)?,
        ],
        pool,
    };
    validate(&image)?;
    Ok(image)
}

/// Validate the owned image before it is pinned or emitted.
pub fn validate(image: &Image) -> Result<(), Error> {
    if image.version != 1 || image.arch != Arch::Thumb1Pic as u16 {
        return err("unsupported image version or architecture");
    }
    if image.code.len() > u16::MAX as usize || image.pool.len() > u16::MAX as usize {
        return err("image section exceeds the version-1 offset range");
    }
    let mut seen = [false; 29];
    for entry in &image.entries {
        let len = entry.flags as usize * 2;
        let end = entry.off as usize + len;
        if entry.flags == 0
            || entry.off % 2 != 0
            || end > image.code.len()
            || end < entry.off as usize
        {
            return err(format!("invalid entry {:?}", entry.op));
        }
        let op = Op::from_id(entry.op).ok_or_else(|| Error("unknown op".into()))?;
        let slot = &mut seen[op.id() as usize];
        if *slot {
            return err("duplicate op entry");
        }
        *slot = true;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generates_relocation_free_ntt_image() {
        let image = generate(&lwe_core::mldsa44::PARAMS).unwrap();
        assert_eq!(image.version, 1);
        assert_eq!(image.arch, Arch::Thumb1Pic as u16);
        assert_eq!(image.entries.len(), 2);
        assert_eq!(image.entries[0].op, Op::Ntt.id());
        assert_eq!(image.entries[1].op, Op::Intt.id());
        assert_eq!(image.entries[1].off % 512, 0);
        assert!(image.code.len() > 512);
        assert_eq!(image.pool.len(), 256 * 4);
        assert!(image.entries[0].flags as usize * 2 <= image.code.len());
        let bytes = image.encode();
        assert_eq!(&bytes[..4], b"LWE1");
        assert_eq!(u16::from_le_bytes([bytes[6], bytes[7]]), 1);
        println!(
            "NTT code={} B pool={} B image={} B",
            image.code.len(),
            image.pool.len(),
            bytes.len()
        );
    }

    #[test]
    fn rejects_unbacked_parameter_sets() {
        let mut params = lwe_core::mldsa44::PARAMS;
        params.shape.k += 1;
        assert!(generate(&params).is_err());
    }
}
