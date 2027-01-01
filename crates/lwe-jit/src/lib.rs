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
const MONT_ASM: &str = include_str!("../asm/mont.S");
const POINTWISE_ASM: &str = include_str!("../asm/pointwise.S");
const POINTWISE_ACC_ASM: &str = include_str!("../asm/pointwise_acc.S");
const MATVEC_ASM: &str = include_str!("../asm/matvec.S");
const POWER2ROUND_ASM: &str = include_str!("../asm/power2round.S");
const DECOMPOSE_ASM: &str = include_str!("../asm/decompose.S");
const HIGHBITS_ASM: &str = include_str!("../asm/highbits.S");
const LOWBITS_ASM: &str = include_str!("../asm/lowbits.S");
const MAKEHINT_ASM: &str = include_str!("../asm/makehint.S");
const USEHINT_ASM: &str = include_str!("../asm/usehint.S");
const LINCOMB_ASM: &str = include_str!("../asm/lincomb.S");
const REDUCE_ASM: &str = include_str!("../asm/reduce.S");
const PACK_ASM: &str = include_str!("../asm/pack.S");

struct ExtraEntry {
    name: &'static str,
    op: Op,
    asm: &'static str,
    suffix: &'static str,
}

const EXTRA_ENTRIES: &[ExtraEntry] = &[
    ExtraEntry {
        name: "lwe_pointwise",
        op: Op::Pointwise,
        asm: POINTWISE_ASM,
        suffix: "_pw",
    },
    ExtraEntry {
        name: "lwe_pointwise_acc",
        op: Op::PointwiseAcc,
        asm: POINTWISE_ACC_ASM,
        suffix: "_pa",
    },
    ExtraEntry {
        name: "lwe_matvec",
        op: Op::MatVec,
        asm: MATVEC_ASM,
        suffix: "_mv",
    },
    ExtraEntry {
        name: "lwe_power2round",
        op: Op::Power2Round,
        asm: POWER2ROUND_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_decompose",
        op: Op::Decompose,
        asm: DECOMPOSE_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_highbits",
        op: Op::HighBits,
        asm: HIGHBITS_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_lowbits",
        op: Op::LowBits,
        asm: LOWBITS_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_makehint",
        op: Op::MakeHint,
        asm: MAKEHINT_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_usehint",
        op: Op::UseHint,
        asm: USEHINT_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_lincomb",
        op: Op::LinComb,
        asm: LINCOMB_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_reduce",
        op: Op::Reduce,
        asm: REDUCE_ASM,
        suffix: "",
    },
    ExtraEntry {
        name: "lwe_pack",
        op: Op::Pack,
        asm: PACK_ASM,
        suffix: "",
    },
];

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
        let path = std::env::temp_dir().join(format!("lwe-jit-{}-{serial}", std::process::id()));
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
        &[
            "-n",
            "-S",
            "--defined-only",
            object.to_str().ok_or_else(|| Error("object path".into()))?,
        ],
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

fn render_helpers(suffix: &str) -> String {
    MONT_ASM
        .replace(".Lmont_product", &format!(".Lmont_product{suffix}"))
        .replace(".Lmul64", &format!(".Lmul64{suffix}"))
        .replace(".Lmont_no_borrow", &format!(".Lmont_no_borrow{suffix}"))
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
    let mut assembly = format!("{NTT_ASM}\n{INTT_ASM}\n");
    for extra in EXTRA_ENTRIES {
        assembly.push_str(extra.asm);
        if !extra.suffix.is_empty() {
            assembly.push_str(&render_helpers(extra.suffix));
        }
        assembly.push_str(&format!(".align 2\n.size {0}, .-{0}\n\n", extra.name));
    }
    fs::write(&source, assembly).map_err(|e| Error(format!("write assembly: {e}")))?;
    run(
        "arm-none-eabi-gcc",
        &[
            "-mcpu=cortex-m0plus",
            "-mthumb",
            "-ffreestanding",
            "-fno-builtin",
            "-c",
            source
                .to_str()
                .ok_or_else(|| Error("assembly path".into()))?,
            "-o",
            object.to_str().ok_or_else(|| Error("object path".into()))?,
        ],
    )?;

    let relocations = run(
        "arm-none-eabi-readelf",
        &[
            "-r",
            object.to_str().ok_or_else(|| Error("object path".into()))?,
        ],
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
    let mut symbols = vec![
        (Op::Ntt, symbol(&object, "lwe_ntt")?),
        (Op::Intt, symbol(&object, "lwe_intt")?),
    ];
    for extra in EXTRA_ENTRIES {
        symbols.push((extra.op, symbol(&object, extra.name)?));
    }
    let mut previous_end = 0u32;
    for (index, (_, (off, size))) in symbols.iter().enumerate() {
        let end = off
            .checked_add(*size)
            .ok_or_else(|| Error("entry overflow".into()))?;
        if *size == 0
            || size % 2 != 0
            || (index == 0 && *off != 0)
            || (index > 0 && (*off % 512 != 0 || *off < previous_end))
        {
            return err(format!(
                "invalid entry layout at index {index}: {off}+{size}"
            ));
        }
        previous_end = end;
    }
    if previous_end as usize != code.len() {
        return err(format!(
            "entry table ends at {previous_end}, code length is {}",
            code.len()
        ));
    }
    let entry = |op: Op, (off, size): (u32, u32)| -> Result<Entry, Error> {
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
        entries: symbols
            .iter()
            .map(|(op, offsets)| entry(*op, *offsets))
            .collect::<Result<Vec<_>, _>>()?,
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
    fn generates_relocation_free_core_image() {
        let image = generate(&lwe_core::mldsa44::PARAMS).unwrap();
        assert_eq!(image.version, 1);
        assert_eq!(image.arch, Arch::Thumb1Pic as u16);
        assert_eq!(image.entries.len(), 14);
        assert_eq!(image.entries[0].op, Op::Ntt.id());
        assert_eq!(image.entries[1].op, Op::Intt.id());
        assert_eq!(image.entries[2].op, Op::Pointwise.id());
        assert_eq!(image.entries[3].op, Op::PointwiseAcc.id());
        assert_eq!(image.entries[4].op, Op::MatVec.id());
        assert_eq!(image.entries[5].op, Op::Power2Round.id());
        assert_eq!(image.entries[6].op, Op::Decompose.id());
        assert_eq!(image.entries[7].op, Op::HighBits.id());
        assert_eq!(image.entries[8].op, Op::LowBits.id());
        assert_eq!(image.entries[9].op, Op::MakeHint.id());
        assert_eq!(image.entries[10].op, Op::UseHint.id());
        assert_eq!(image.entries[11].op, Op::LinComb.id());
        assert_eq!(image.entries[12].op, Op::Reduce.id());
        assert_eq!(image.entries[13].op, Op::Pack.id());
        assert!(image.entries.iter().all(|entry| entry.off % 512 == 0));
        assert!(image.code.len() > 6656);
        assert_eq!(image.pool.len(), 256 * 4);
        assert!(image.entries[0].flags as usize * 2 <= image.code.len());
        let bytes = image.encode();
        assert_eq!(&bytes[..4], b"LWE1");
        assert_eq!(u16::from_le_bytes([bytes[6], bytes[7]]), 1);
        println!(
            "core code={} B pool={} B image={} B",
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
