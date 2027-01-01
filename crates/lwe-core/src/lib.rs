//! Pluggable LWE / RLWE / MLWE ring core.
//!
//! A scheme-independent parameter block ([`Params`]), a closed op vocabulary
//! ([`Op`]), a host reference for the ring arithmetic, and the position-independent
//! core image format ([`Image`]) that a JIT emits and the device loads like
//! bytecode.  The scheme logic (ML-DSA, SLH-DSA) lives in EVM code; this crate is
//! the acceleration layer for the ring operations.
//!
//! `no_std`, no dependencies, no raw pointers, no `extern` fn pointers, so Hax
//! can extract it like `evm-ref` and `mpc-ref`.
//!
//! Scaling: every ring operation works on `i32` coefficient arrays in the
//! Montgomery domain exactly as the ML-DSA reference does, so the host
//! reference and the generated image agree by construction.  `Params` carries
//! the ring/vector shape and bounds; a future LWE/RLWE instance sets `k = l = 1`
//! or `degree = 1`.

#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub mod mldsa;
pub mod mldsa44;
pub mod pic;
pub mod reduce;
pub mod shake;

/// One parameter block covers LWE, RLWE and MLWE.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring {
    /// Degree `n` of `Z_q[X]/(X^n+1)`; 1 for plain LWE.
    pub degree: u32,
    /// Modulus `q`.
    pub modulus: u32,
    /// `q^(-1) mod 2^32` for Montgomery reduction.
    pub qinv: u32,
    /// `2^32 mod q` (the Montgomery factor).
    pub mont: i32,
    /// Primitive 512-th root of unity (0 when unused).
    pub root: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Rows `k` of the module matrix (1 for LWE/RLWE).
    pub k: u32,
    /// Columns `l` of the module matrix (1 for LWE/RLWE).
    pub l: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    pub eta: i32,
    pub tau: u32,
    pub beta: i32,
    pub gamma1: i32,
    pub gamma2: i32,
    pub omega: u32,
    pub d: u32,
}

/// FHE extension fields; zero for signature schemes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Glwe {
    pub rank: u32,
    pub ct_modulus: u32,
    pub gadget: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub ring: Ring,
    pub shape: Shape,
    pub bounds: Bounds,
    pub glwe: Glwe,
}

/// Keccak-256 of the canonical 68-byte little-endian parameter encoding.
pub fn params_hash(p: &Params) -> [u8; 32] {
    let mut bytes = [0u8; 68];
    let mut put = |at: usize, v: u32| {
        bytes[at..at + 4].copy_from_slice(&v.to_le_bytes());
    };
    put(0, p.ring.degree);
    put(4, p.ring.modulus);
    put(8, p.ring.qinv);
    put(12, p.ring.mont as u32);
    put(16, p.ring.root);
    put(20, p.shape.k);
    put(24, p.shape.l);
    put(28, p.bounds.eta as u32);
    put(32, p.bounds.tau);
    put(36, p.bounds.beta as u32);
    put(40, p.bounds.gamma1 as u32);
    put(44, p.bounds.gamma2 as u32);
    put(48, p.bounds.omega);
    put(52, p.bounds.d);
    put(56, p.glwe.rank);
    put(60, p.glwe.ct_modulus);
    put(64, p.glwe.gadget);
    let mut out = [0u8; 32];
    crate::shake::keccak256(&bytes, &mut out);
    out
}

/// The closed op vocabulary.  Each op is an entry in a core image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Reduce,
    MulMod,
    Montgomery,
    Barrett,
    Ntt,
    Intt,
    Pointwise,
    PointwiseAcc,
    SampleUniform,
    SampleCbd,
    RejSample,
    SampleInBall,
    MatVec,
    Dot,
    LinComb,
    Power2Round,
    Decompose,
    HighBits,
    LowBits,
    MakeHint,
    UseHint,
    Pack,
    Unpack,
    // FHE-only, declared now so the format never changes (arch 1).
    ModSwitch,
    KeySwitch,
    GadgetDecompose,
    Automorphism,
    ExternalProduct,
    BlindRotate,
}

impl Op {
    /// Numeric entry id.  The image header's entry table is the source of truth.
    pub fn id(self) -> u16 {
        match self {
            Op::Reduce => 0,
            Op::MulMod => 1,
            Op::Montgomery => 2,
            Op::Barrett => 3,
            Op::Ntt => 4,
            Op::Intt => 5,
            Op::Pointwise => 6,
            Op::PointwiseAcc => 7,
            Op::SampleUniform => 8,
            Op::SampleCbd => 9,
            Op::RejSample => 10,
            Op::SampleInBall => 11,
            Op::MatVec => 12,
            Op::Dot => 13,
            Op::LinComb => 14,
            Op::Power2Round => 15,
            Op::Decompose => 16,
            Op::HighBits => 17,
            Op::LowBits => 18,
            Op::MakeHint => 19,
            Op::UseHint => 20,
            Op::Pack => 21,
            Op::Unpack => 22,
            Op::ModSwitch => 23,
            Op::KeySwitch => 24,
            Op::GadgetDecompose => 25,
            Op::Automorphism => 26,
            Op::ExternalProduct => 27,
            Op::BlindRotate => 28,
        }
    }

    pub fn from_id(id: u16) -> Option<Op> {
        Some(match id {
            0 => Op::Reduce,
            1 => Op::MulMod,
            2 => Op::Montgomery,
            3 => Op::Barrett,
            4 => Op::Ntt,
            5 => Op::Intt,
            6 => Op::Pointwise,
            7 => Op::PointwiseAcc,
            8 => Op::SampleUniform,
            9 => Op::SampleCbd,
            10 => Op::RejSample,
            11 => Op::SampleInBall,
            12 => Op::MatVec,
            13 => Op::Dot,
            14 => Op::LinComb,
            15 => Op::Power2Round,
            16 => Op::Decompose,
            17 => Op::HighBits,
            18 => Op::LowBits,
            19 => Op::MakeHint,
            20 => Op::UseHint,
            21 => Op::Pack,
            22 => Op::Unpack,
            23 => Op::ModSwitch,
            24 => Op::KeySwitch,
            25 => Op::GadgetDecompose,
            26 => Op::Automorphism,
            27 => Op::ExternalProduct,
            28 => Op::BlindRotate,
            _ => return None,
        })
    }
}

/// One entry in a core image's entry table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub op: u16,
    /// Entry byte length divided by two.  This lets a loader prove that the
    /// entry and its local literal pool fit in one resident code window.
    pub flags: u16,
    /// Offset from the start of `code[]` (image offset 64), in bytes.
    pub off: u32,
}

/// Architecture tag of a core image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    Thumb1Pic = 0,
    Rv32im = 1,
    Evm = 2,
    Host = 3,
}

/// A position-independent core image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Image {
    /// Format version.  Version 1 defines the entry-length flags above.
    pub version: u16,
    pub arch: u16,
    pub params_hash: [u8; 32],
    pub scratch_bytes: u16,
    pub stack_bytes: u16,
    pub code: alloc::vec::Vec<u8>,
    pub entries: alloc::vec::Vec<Entry>,
    pub pool: alloc::vec::Vec<u8>,
}

/// Magic header bytes: `LWE1`.
pub const MAGIC: [u8; 4] = *b"LWE1";

impl Image {
    /// Header field offsets inside the 64-byte header.
    pub const OFF_MAGIC: usize = 0;
    pub const OFF_ARCH: usize = 4;
    pub const OFF_VERSION: usize = 6;
    pub const OFF_PARAM_HASH: usize = 8;
    pub const OFF_CODE_LEN: usize = 40;
    pub const OFF_ENTRY_COUNT: usize = 44;
    pub const OFF_ENTRY_OFF: usize = 48;
    pub const OFF_POOL_OFF: usize = 50;
    pub const OFF_SCRATCH: usize = 52;
    pub const OFF_STACK: usize = 54;

    /// Encode the image to bytes.  The caller must supply the fixed header
    /// offsets so the encoding is unambiguous and total.
    pub fn encode(&self) -> alloc::vec::Vec<u8> {
        let mut out =
            alloc::vec![0u8; 64 + self.code.len() + self.entries.len() * 8 + self.pool.len()];
        out[Self::OFF_MAGIC..Self::OFF_MAGIC + 4].copy_from_slice(&MAGIC);
        out[Self::OFF_ARCH..Self::OFF_ARCH + 2].copy_from_slice(&self.arch.to_le_bytes());
        out[Self::OFF_VERSION..Self::OFF_VERSION + 2].copy_from_slice(&self.version.to_le_bytes());
        out[Self::OFF_PARAM_HASH..Self::OFF_PARAM_HASH + 32].copy_from_slice(&self.params_hash);
        let code_len = self.code.len() as u32;
        let entry_count = self.entries.len() as u32;
        out[Self::OFF_CODE_LEN..Self::OFF_CODE_LEN + 4].copy_from_slice(&code_len.to_le_bytes());
        out[Self::OFF_ENTRY_COUNT..Self::OFF_ENTRY_COUNT + 4]
            .copy_from_slice(&entry_count.to_le_bytes());
        let entry_off = (64 + self.code.len()) as u16;
        let pool_off = entry_off as usize + self.entries.len() * 8;
        out[Self::OFF_ENTRY_OFF..Self::OFF_ENTRY_OFF + 2].copy_from_slice(&entry_off.to_le_bytes());
        out[Self::OFF_POOL_OFF..Self::OFF_POOL_OFF + 2]
            .copy_from_slice(&(pool_off as u16).to_le_bytes());
        out[Self::OFF_SCRATCH..Self::OFF_SCRATCH + 2]
            .copy_from_slice(&self.scratch_bytes.to_le_bytes());
        out[Self::OFF_STACK..Self::OFF_STACK + 2].copy_from_slice(&self.stack_bytes.to_le_bytes());
        let mut at = 64;
        out[at..at + self.code.len()].copy_from_slice(&self.code);
        at += self.code.len();
        for e in &self.entries {
            out[at..at + 2].copy_from_slice(&e.op.to_le_bytes());
            out[at + 2..at + 4].copy_from_slice(&e.flags.to_le_bytes());
            out[at + 4..at + 8].copy_from_slice(&e.off.to_le_bytes());
            at += 8;
        }
        out[at..at + self.pool.len()].copy_from_slice(&self.pool);
        out
    }
}

/// Image validation failure.  Loaders must reject the whole image on any error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImageError {
    TooShort,
    BadMagic,
    UnsupportedVersion,
    UnsupportedArch,
    BadHeader,
    BadSection,
    BadEntry,
    DuplicateOp,
}

/// A validated, allocation-free view of an encoded image.
#[derive(Clone, Copy, Debug)]
pub struct ImageRef<'a> {
    bytes: &'a [u8],
    code: &'a [u8],
    entries: &'a [u8],
    entry_count: usize,
    pool: &'a [u8],
    params_hash: [u8; 32],
    arch: u16,
    scratch_bytes: u16,
    stack_bytes: u16,
}

fn read_u16(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

fn read_u32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

impl<'a> ImageRef<'a> {
    /// Parse and validate the complete version-1 container.
    pub fn parse(bytes: &'a [u8]) -> Result<Self, ImageError> {
        if bytes.len() < 64 {
            return Err(ImageError::TooShort);
        }
        if bytes[..4] != MAGIC {
            return Err(ImageError::BadMagic);
        }
        if read_u16(bytes, Image::OFF_VERSION) != 1 {
            return Err(ImageError::UnsupportedVersion);
        }
        let arch = read_u16(bytes, Image::OFF_ARCH);
        if arch > Arch::Host as u16 {
            return Err(ImageError::UnsupportedArch);
        }
        if bytes[56..64].iter().any(|b| *b != 0) {
            return Err(ImageError::BadHeader);
        }
        let code_len = read_u32(bytes, Image::OFF_CODE_LEN) as usize;
        let entry_count = read_u32(bytes, Image::OFF_ENTRY_COUNT) as usize;
        let entry_off = read_u16(bytes, Image::OFF_ENTRY_OFF) as usize;
        let pool_off = read_u16(bytes, Image::OFF_POOL_OFF) as usize;
        let code_end = 64usize.checked_add(code_len).ok_or(ImageError::BadSection)?;
        if entry_off != code_end {
            return Err(ImageError::BadSection);
        }
        let table_len = entry_count.checked_mul(8).ok_or(ImageError::BadSection)?;
        let table_end = entry_off.checked_add(table_len).ok_or(ImageError::BadSection)?;
        if pool_off != table_end || pool_off > bytes.len() {
            return Err(ImageError::BadSection);
        }
        let mut params_hash = [0u8; 32];
        params_hash.copy_from_slice(&bytes[8..40]);
        let image = Self {
            bytes,
            code: &bytes[64..code_end],
            entries: &bytes[entry_off..table_end],
            entry_count,
            pool: &bytes[pool_off..],
            params_hash,
            arch,
            scratch_bytes: read_u16(bytes, Image::OFF_SCRATCH),
            stack_bytes: read_u16(bytes, Image::OFF_STACK),
        };
        let mut seen = [false; 29];
        for entry in image.entries() {
            let len = entry.flags as usize * 2;
            let end = (entry.off as usize).checked_add(len).ok_or(ImageError::BadEntry)?;
            let op = Op::from_id(entry.op).ok_or(ImageError::BadEntry)?;
            if entry.flags == 0 || entry.off % 2 != 0 || end > image.code.len() {
                return Err(ImageError::BadEntry);
            }
            let slot = &mut seen[op.id() as usize];
            if *slot {
                return Err(ImageError::DuplicateOp);
            }
            *slot = true;
        }
        Ok(image)
    }

    pub fn arch(&self) -> u16 {
        self.arch
    }

    pub fn params_hash(&self) -> &[u8; 32] {
        &self.params_hash
    }

    pub fn scratch_bytes(&self) -> u16 {
        self.scratch_bytes
    }

    pub fn stack_bytes(&self) -> u16 {
        self.stack_bytes
    }

    pub fn code(&self) -> &'a [u8] {
        self.code
    }

    pub fn pool(&self) -> &'a [u8] {
        self.pool
    }

    pub fn entry_count(&self) -> usize {
        self.entry_count
    }

    pub fn entries(&self) -> Entries<'a> {
        Entries {
            table: self.entries,
            remaining: self.entry_count,
        }
    }

    pub fn entry(&self, op: u16) -> Option<Entry> {
        self.entries().find(|entry| entry.op == op)
    }

    /// Absolute image offset of an entry, including the 64-byte header.
    pub fn entry_image_offset(&self, entry: Entry) -> Option<usize> {
        let offset = 64usize.checked_add(entry.off as usize)?;
        let end = offset.checked_add(entry.flags as usize * 2)?;
        (end <= 64 + self.code.len()).then_some(offset)
    }

    /// The encoded bytes, retained for pin verification.
    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }
}

/// Iterator over validated entry-table records.
#[derive(Clone, Copy, Debug)]
pub struct Entries<'a> {
    table: &'a [u8],
    remaining: usize,
}

impl Iterator for Entries<'_> {
    type Item = Entry;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let entry = Entry {
            op: read_u16(self.table, 0),
            flags: read_u16(self.table, 2),
            off: read_u32(self.table, 4),
        };
        self.table = &self.table[8..];
        self.remaining -= 1;
        Some(entry)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl ExactSizeIterator for Entries<'_> {}

#[cfg(test)]
mod image_tests {
    use super::*;

    fn image() -> Image {
        Image {
            version: 1,
            arch: Arch::Thumb1Pic as u16,
            params_hash: [7; 32],
            scratch_bytes: 16,
            stack_bytes: 512,
            code: vec![0; 8],
            entries: vec![Entry {
                op: Op::Ntt.id(),
                flags: 2,
                off: 0,
            }],
            pool: vec![1, 2, 3, 4],
        }
    }

    #[test]
    fn image_roundtrip_and_validation() {
        let encoded = image().encode();
        let parsed = ImageRef::parse(&encoded).unwrap();
        assert_eq!(parsed.code(), &[0; 8]);
        assert_eq!(parsed.pool(), &[1, 2, 3, 4]);
        assert_eq!(parsed.params_hash(), &[7; 32]);
        assert_eq!(parsed.entry(Op::Ntt.id()).unwrap().flags, 2);
        assert_eq!(parsed.entry_image_offset(parsed.entry(Op::Ntt.id()).unwrap()), Some(64));

        let mut short = encoded.clone();
        short.truncate(63);
        assert_eq!(ImageRef::parse(&short).unwrap_err(), ImageError::TooShort);
        let mut bad_entry = encoded.clone();
        bad_entry[64 + 8 + 2] = 0;
        bad_entry[64 + 8 + 3] = 0;
        assert_eq!(ImageRef::parse(&bad_entry).unwrap_err(), ImageError::BadEntry);
        let mut reserved = encoded;
        reserved[56] = 1;
        assert_eq!(ImageRef::parse(&reserved).unwrap_err(), ImageError::BadHeader);
    }
}
