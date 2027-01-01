//! Two-party distributed point function and a Floram-shaped RAM.
//!
//! The point function is Boyle-Gilboa-Ishai shaped: domain `0..16` (4 bits,
//! MSB first), output group 32-byte XOR words. The PRG is a fixed mixer so
//! keys are reproducible. It is not a cipher.
//!
//! Memory is 16 XOR-shared words per party plus a 4-entry stash. A write
//! expands a DPF and XORs it into every word. A read reconstructs the unit
//! mask (`0xff` at the address, zero elsewhere) and ANDs that public mask
//! with each party's own shares, then folds the stash in with a bitwise
//! select that still touches every slot.

use crate::{and, xor};

pub const WORDS: usize = 16;
pub const STASH: usize = 4;
const BITS: usize = 4;

/// One correction on the path. Both parties store the same words.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Correction {
    pub seed_cw: [u8; 16],
    /// Advice bit for the left child.
    pub t_l: bool,
    /// Advice bit for the right child.
    pub t_r: bool,
}

/// One party's DPF key. Corrections and `last` match the other party.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DpfKey {
    pub seed: [u8; 16],
    /// Initial control bit. Party 0 starts at `false`, party 1 at `true`.
    pub control: bool,
    pub cw: [Correction; BITS],
    /// Leaf correction. The party whose control bit is 1 XORs this in.
    pub last: [u8; 32],
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Expand {
    left: [u8; 16],
    left_bit: bool,
    right: [u8; 16],
    right_bit: bool,
}

/// Deterministic mixer. Not the identity, and not a serious cipher.
///
/// `PRG(seed)` is parsed as `left_seed[16] || left_bit || right_seed[16] || right_bit`,
/// where the control bits are the low bits of bytes 16 and 33.
pub fn prg(seed: &[u8; 16]) -> [u8; 36] {
    let mut x = u128::from_le_bytes(*seed);
    let mut out = [0u8; 36];
    for block in 0..3 {
        x ^= x << 7;
        x ^= x >> 9;
        x ^= x << 8;
        x = x.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (block as u128 + 1);
        let b = x.to_le_bytes();
        let n = if block == 2 { 4 } else { 16 };
        out[block * 16..block * 16 + n].copy_from_slice(&b[..n]);
        x ^= 0xA5A5_A5A5_A5A5_A5A5;
    }
    out
}

fn expand(seed: &[u8; 16]) -> Expand {
    let out = prg(seed);
    let mut left = [0u8; 16];
    let mut right = [0u8; 16];
    left.copy_from_slice(&out[0..16]);
    right.copy_from_slice(&out[17..33]);
    Expand {
        left,
        left_bit: out[16] & 1 == 1,
        right,
        right_bit: out[33] & 1 == 1,
    }
}

/// `Convert(seed)` is the first 32 bytes of [`prg`].
pub fn convert(seed: &[u8; 16]) -> [u8; 32] {
    let out = prg(seed);
    let mut word = [0u8; 32];
    word.copy_from_slice(&out[0..32]);
    word
}

fn xor16(a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for i in 0..16 {
        out[i] = a[i] ^ b[i];
    }
    out
}

fn zero16() -> [u8; 16] {
    [0u8; 16]
}

/// `Gen`. Seeds are caller-supplied. Initial controls are `t0 = 0`, `t1 = 1`.
///
/// On each level the lost child's seeds are corrected into equality
/// (`scw = s_lose_0 XOR s_lose_1`). The kept child's advice bit is offset by
/// one (`t_keep = t0 XOR t1 XOR 1`) and the lost child's is not
/// (`t_lose = t0 XOR t1`). That keeps the on-path control bits opposite, which
/// is what makes `Eval(k0, x) XOR Eval(k1, x)` a point function. The leaf word
/// is `Convert(s0) XOR Convert(s1) XOR beta`.
pub fn dpf_gen(alpha: u8, beta: [u8; 32], seed0: [u8; 16], seed1: [u8; 16]) -> (DpfKey, DpfKey) {
    let alpha = alpha & 0x0f;
    let mut s0 = seed0;
    let mut s1 = seed1;
    let mut t0 = false;
    let mut t1 = true;
    let mut cw = [Correction {
        seed_cw: [0; 16],
        t_l: false,
        t_r: false,
    }; BITS];

    for level in 0..BITS {
        let path_right = ((alpha >> (BITS - 1 - level)) & 1) == 1;
        let e0 = expand(&s0);
        let e1 = expand(&s1);
        let (keep0, kt0, lose0, lt0, keep1, kt1, lose1, lt1) = if path_right {
            (
                e0.right,
                e0.right_bit,
                e0.left,
                e0.left_bit,
                e1.right,
                e1.right_bit,
                e1.left,
                e1.left_bit,
            )
        } else {
            (
                e0.left,
                e0.left_bit,
                e0.right,
                e0.right_bit,
                e1.left,
                e1.left_bit,
                e1.right,
                e1.right_bit,
            )
        };
        let seed_cw = xor16(lose0, lose1);
        let t_keep = kt0 ^ kt1 ^ true;
        let t_lose = lt0 ^ lt1;
        let (t_l, t_r) = if path_right {
            (t_lose, t_keep)
        } else {
            (t_keep, t_lose)
        };
        cw[level] = Correction { seed_cw, t_l, t_r };

        s0 = xor16(keep0, if t0 { seed_cw } else { zero16() });
        s1 = xor16(keep1, if t1 { seed_cw } else { zero16() });
        t0 = kt0 ^ (t0 && t_keep);
        t1 = kt1 ^ (t1 && t_keep);
    }

    // Equal leaf controls would make the point function identically zero or
    // identically `cw_last`. The advice-bit offset above is what keeps them
    // opposite; a collision means that offset was applied to the wrong child.
    assert!(t0 != t1, "dpf leaf controls were equal");
    let last = xor(xor(convert(&s0), convert(&s1)), beta);
    let k0 = DpfKey {
        seed: seed0,
        control: false,
        cw,
        last,
    };
    let k1 = DpfKey {
        seed: seed1,
        control: true,
        cw,
        last,
    };
    (k0, k1)
}

/// `Eval`. Walks the 4 bits of `x`. A control bit of 1 XORs that level's
/// correction into the chosen child, and at the leaf XORs `last` into `Convert`.
pub fn dpf_eval(key: &DpfKey, x: u8) -> [u8; 32] {
    let x = x & 0x0f;
    let mut seed = key.seed;
    let mut t = key.control;
    for level in 0..BITS {
        let right = ((x >> (BITS - 1 - level)) & 1) == 1;
        let e = expand(&seed);
        let (mut next, mut nt, t_cw) = if right {
            (e.right, e.right_bit, key.cw[level].t_r)
        } else {
            (e.left, e.left_bit, key.cw[level].t_l)
        };
        if t {
            next = xor16(next, key.cw[level].seed_cw);
            nt ^= t_cw;
        }
        seed = next;
        t = nt;
    }
    let mut out = convert(&seed);
    if t {
        out = xor(out, key.last);
    }
    out
}

/// How many memory words a joint write touched. Each party scans all 16.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WriteTouch {
    pub device_words: usize,
    pub server_words: usize,
}

/// Shares returned by a full-scan read, plus the words and stash slots visited.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ReadOut {
    pub device: [u8; 32],
    pub server: [u8; 32],
    pub device_words: usize,
    pub server_words: usize,
    /// Both parties' stash slots. Always `2 * STASH`; the scan does not return early.
    pub stash_slots: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StashSlot {
    pub addr: u8,
    pub share: [u8; 32],
    pub occupied: bool,
}

impl StashSlot {
    const fn empty() -> Self {
        Self {
            addr: 0,
            share: [0; 32],
            occupied: false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PartyRam {
    pub words: [[u8; 32]; WORDS],
    pub stash: [StashSlot; STASH],
}

impl PartyRam {
    pub const fn new() -> Self {
        Self {
            words: [[0; 32]; WORDS],
            stash: [StashSlot::empty(); STASH],
        }
    }
}

impl Default for PartyRam {
    fn default() -> Self {
        Self::new()
    }
}

/// Device and server Floram shares. The opened word is `device XOR server`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Floram {
    pub device: PartyRam,
    pub server: PartyRam,
}

impl Floram {
    pub const fn new() -> Self {
        Self {
            device: PartyRam::new(),
            server: PartyRam::new(),
        }
    }

    pub fn opened_word(&self, index: usize) -> [u8; 32] {
        xor(self.device.words[index], self.server.words[index])
    }

    /// DPF write of `beta` at `alpha`. Both parties XOR their expansion into
    /// every word. The opened memory changes only at `alpha`, by `beta`.
    pub fn write(
        &mut self,
        alpha: u8,
        beta: [u8; 32],
        seed0: [u8; 16],
        seed1: [u8; 16],
    ) -> WriteTouch {
        let (k0, k1) = dpf_gen(alpha, beta, seed0, seed1);
        WriteTouch {
            device_words: xor_key(&mut self.device.words, &k0),
            server_words: xor_key(&mut self.server.words, &k1),
        }
    }

    /// Park one XOR share on each party. A later [`Self::read`] folds the slot
    /// in, and [`Self::refresh`] flushes it with a DPF write.
    ///
    /// A second stash to the same address replaces the previous slot, so a
    /// store sees the latest share rather than the XOR of both stores.
    pub fn stash_write(
        &mut self,
        addr: u8,
        device_share: [u8; 32],
        server_share: [u8; 32],
    ) -> Result<(), FloramError> {
        let addr = addr & 0x0f;
        let idx = self.slot_for(addr)?;
        self.device.stash[idx] = StashSlot {
            addr,
            share: device_share,
            occupied: true,
        };
        self.server.stash[idx] = StashSlot {
            addr,
            share: server_share,
            occupied: true,
        };
        Ok(())
    }

    fn slot_for(&self, addr: u8) -> Result<usize, FloramError> {
        let mut free = None;
        for (i, slot) in self.device.stash.iter().enumerate() {
            if slot.occupied && slot.addr == addr {
                return Ok(i);
            }
            if !slot.occupied && free.is_none() {
                free = Some(i);
            }
        }
        free.ok_or(FloramError::StashFull)
    }

    /// Full scan. The read DPF's `beta` is 32 `0xff` bytes, so the two evals
    /// reconstruct an all-ones mask at `alpha` and zero elsewhere. Each party
    /// ANDs that reconstructed mask with its own word. AND of a raw DPF share
    /// with a memory share is not linear, so the mask is opened first; this
    /// baseline already holds both keys, and the address is an argument.
    ///
    /// Every stash slot is visited. The share is XORed in under a mask that is
    /// all-ones only when the slot is occupied and its address equals `alpha`.
    pub fn read(&self, alpha: u8, seed0: [u8; 16], seed1: [u8; 16]) -> ReadOut {
        let alpha = alpha & 0x0f;
        let ones = [0xffu8; 32];
        let (k0, k1) = dpf_gen(alpha, ones, seed0, seed1);
        let mut device = [0u8; 32];
        let mut server = [0u8; 32];
        let mut device_words = 0;
        let mut server_words = 0;
        for i in 0..WORDS {
            let mask = xor(dpf_eval(&k0, i as u8), dpf_eval(&k1, i as u8));
            device = xor(device, and(mask, self.device.words[i]));
            device_words += 1;
            server = xor(server, and(mask, self.server.words[i]));
            server_words += 1;
        }
        let mut stash_slots = 0;
        for i in 0..STASH {
            let slot = &self.device.stash[i];
            let mask = stash_mask(slot, alpha);
            device = xor(device, and(slot.share, mask));
            stash_slots += 1;
        }
        for i in 0..STASH {
            let slot = &self.server.stash[i];
            let mask = stash_mask(slot, alpha);
            server = xor(server, and(slot.share, mask));
            stash_slots += 1;
        }
        ReadOut {
            device,
            server,
            device_words,
            server_words,
            stash_slots,
        }
    }

    /// Flush every occupied stash entry into the array.
    ///
    /// Each entry's share is the beta of its own DPF write: the device share
    /// and the server share are written separately, so the opened word changes
    /// by `device_share XOR server_share`. The stash slot is then cleared.
    pub fn refresh(&mut self, seed0: [u8; 16], seed1: [u8; 16]) -> WriteTouch {
        let mut device_words = 0;
        let mut server_words = 0;
        for i in 0..STASH {
            if !self.device.stash[i].occupied {
                continue;
            }
            let addr = self.device.stash[i].addr;
            let beta_d = self.device.stash[i].share;
            let beta_s = self.server.stash[i].share;
            let s0 = mix_seed(seed0, (i as u8) * 2);
            let s1 = mix_seed(seed1, (i as u8) * 2);
            let t = self.write(addr, beta_d, s0, s1);
            device_words += t.device_words;
            server_words += t.server_words;
            let s0 = mix_seed(seed0, (i as u8) * 2 + 1);
            let s1 = mix_seed(seed1, (i as u8) * 2 + 1);
            let t = self.write(addr, beta_s, s0, s1);
            device_words += t.device_words;
            server_words += t.server_words;
            self.device.stash[i] = StashSlot::empty();
            self.server.stash[i] = StashSlot::empty();
        }
        WriteTouch {
            device_words,
            server_words,
        }
    }
}

impl Default for Floram {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FloramError {
    StashFull,
}

fn xor_key(words: &mut [[u8; 32]; WORDS], key: &DpfKey) -> usize {
    let mut touched = 0;
    for i in 0..WORDS {
        words[i] = xor(words[i], dpf_eval(key, i as u8));
        touched += 1;
    }
    touched
}

/// All-ones when the slot holds `alpha`, else zero. The caller always XORs
/// `share AND mask`, including when the mask is zero.
fn stash_mask(slot: &StashSlot, alpha: u8) -> [u8; 32] {
    let hit = slot.occupied && slot.addr == alpha;
    if hit {
        [0xff; 32]
    } else {
        [0; 32]
    }
}

fn mix_seed(seed: [u8; 16], salt: u8) -> [u8; 16] {
    let mut x = u128::from_le_bytes(seed);
    x = x.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ u128::from(salt).wrapping_add(1);
    x ^= x >> 17;
    x.to_le_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hw(bytes: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        let n = bytes.len().min(32);
        out[32 - n..].copy_from_slice(&bytes[..n]);
        out
    }

    fn seeds() -> ([u8; 16], [u8; 16]) {
        let seed0 = [
            0x10, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab,
            0xcd, 0xef,
        ];
        let seed1 = [
            0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10, 0x0f, 0x1e, 0x2d, 0x3c, 0x4b, 0x5a,
            0x69, 0x78,
        ];
        (seed0, seed1)
    }

    #[test]
    fn prg_is_deterministic_and_not_the_identity() {
        let seed = [0x11u8; 16];
        assert_eq!(prg(&seed), prg(&seed));
        assert_ne!(&prg(&seed)[..16], &seed);
        assert_eq!(convert(&seed).len(), 32);
    }

    #[test]
    fn dpf_is_a_point_function_for_two_betas() {
        let (seed0, seed1) = seeds();
        let mut beta_a = [0u8; 32];
        beta_a[0] = 0xa5;
        beta_a[16] = 0x3c;
        beta_a[31] = 0x5a;
        let beta_b = [0xffu8; 32];
        let betas = [beta_a, beta_b];
        let seed_pairs = [(seed0, seed1), ([0x42u8; 16], [0x42u8; 16])];
        for (s0, s1) in seed_pairs {
            for beta in betas {
                for alpha in 0..16u8 {
                    let (k0, k1) = dpf_gen(alpha, beta, s0, s1);
                    assert_eq!(k0.cw, k1.cw);
                    assert_eq!(k0.last, k1.last);
                    assert_ne!(k0.control, k1.control);
                    for x in 0..16u8 {
                        let opened = xor(dpf_eval(&k0, x), dpf_eval(&k1, x));
                        if x == alpha {
                            assert_eq!(opened, beta, "alpha {alpha} x {x}");
                        } else {
                            assert_eq!(opened, [0u8; 32], "alpha {alpha} x {x}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn party0_expansion_is_not_single_hot() {
        let (seed0, seed1) = seeds();
        let mut beta = [0u8; 32];
        beta[31] = 0x11;
        beta[30] = 0x22;
        let (k0, _) = dpf_gen(3, beta, seed0, seed1);
        let nonzero = (0..16u8).filter(|x| dpf_eval(&k0, *x) != [0u8; 32]).count();
        assert!(nonzero > 1, "party-0 expansion nonzero at {nonzero} points");
        let mut other = [0u8; 32];
        other[4] = 0x7e;
        let (k0b, _) = dpf_gen(9, other, seed1, seed0);
        let nonzero_b = (0..16u8)
            .filter(|x| dpf_eval(&k0b, *x) != [0u8; 32])
            .count();
        assert!(nonzero_b > 1);
    }

    #[test]
    fn floram_write_touches_sixteen_and_only_alpha_changes() {
        let (seed0, seed1) = seeds();
        let mut ram = Floram::new();
        for i in 0..WORDS {
            ram.device.words[i] = hw(&[i as u8, 0x10]);
            ram.server.words[i] = hw(&[0x80, i as u8]);
        }
        let before: [[u8; 32]; WORDS] = core::array::from_fn(|i| ram.opened_word(i));
        let alpha = 6u8;
        let beta = hw(&[0xde, 0xad]);
        let touch = ram.write(alpha, beta, seed0, seed1);
        assert_eq!(touch.device_words, 16);
        assert_eq!(touch.server_words, 16);
        for i in 0..WORDS {
            let after = ram.opened_word(i);
            if i == alpha as usize {
                assert_eq!(after, xor(before[i], beta));
            } else {
                assert_eq!(after, before[i]);
            }
        }
        let dirty = ram
            .device
            .words
            .iter()
            .zip(before.iter())
            .filter(|(word, _)| **word != [0u8; 32])
            .count();
        assert!(dirty > 1);

        let read = ram.read(alpha, [3u8; 16], [9u8; 16]);
        assert_eq!(read.device_words, 16);
        assert_eq!(read.server_words, 16);
        assert_eq!(
            xor(read.device, read.server),
            xor(before[alpha as usize], beta)
        );
        let other = ram.read(1, [4u8; 16], [5u8; 16]);
        assert_eq!(xor(other.device, other.server), before[1]);
    }

    #[test]
    fn stash_is_visible_to_read_before_refresh_and_to_the_array_after() {
        let (seed0, seed1) = seeds();
        let mut ram = Floram::new();
        let device_share = hw(&[0x11, 0x22]);
        let server_share = hw(&[0x01]);
        let clear = xor(device_share, server_share);
        ram.stash_write(4, device_share, server_share).unwrap();
        assert_eq!(ram.opened_word(4), [0u8; 32]);
        assert!(ram.device.words.iter().all(|w| *w == [0u8; 32]));
        assert!(ram.server.words.iter().all(|w| *w == [0u8; 32]));

        let hit = ram.read(4, seed0, seed1);
        assert_eq!(hit.stash_slots, 8);
        assert_eq!(hit.device_words, 16);
        assert_eq!(hit.server_words, 16);
        assert_eq!(xor(hit.device, hit.server), clear);
        let miss = ram.read(5, seed0, seed1);
        assert_eq!(miss.stash_slots, 8);
        assert_eq!(xor(miss.device, miss.server), [0u8; 32]);

        let touch = ram.refresh(seed0, seed1);
        assert_eq!(touch.device_words, 32);
        assert_eq!(touch.server_words, 32);
        assert!(ram.device.stash.iter().all(|s| !s.occupied));
        assert!(ram.server.stash.iter().all(|s| !s.occupied));
        assert_eq!(ram.opened_word(4), clear);
        for i in 0..WORDS {
            if i != 4 {
                assert_eq!(ram.opened_word(i), [0u8; 32]);
            }
        }
        let after = ram.read(4, [8u8; 16], [6u8; 16]);
        assert_eq!(xor(after.device, after.server), clear);
        assert_eq!(after.stash_slots, 8);
    }
}

#[cfg(test)]
impl core::fmt::Debug for Correction {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Correction(..)")
    }
}

#[cfg(test)]
impl core::fmt::Debug for DpfKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("DpfKey(..)")
    }
}

#[cfg(test)]
impl core::fmt::Debug for FloramError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("FloramError(..)")
    }
}
