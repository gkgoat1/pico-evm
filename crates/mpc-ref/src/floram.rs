//! Two-party Floram-shaped RAM.
//!
//! The distributed point function follows the Boyle-Gilboa-Ishai correction
//! pattern. The expander is a fixed mixer, not a cipher. A write expands the
//! point function and XORs it into every word. A read scans every word and
//! every stash slot. Refresh folds the stash back with the same write.

use super::{and, xor};

pub const WORDS: usize = 16;
pub const STASH: usize = 4;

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

fn convert(seed: &[u8; 16]) -> [u8; 32] {
    let g = prg(seed);
    let mut out = [0u8; 32];
    out.copy_from_slice(&g[..32]);
    out
}

struct Expand {
    left: [u8; 16],
    left_bit: u8,
    right: [u8; 16],
    right_bit: u8,
}

fn expand(seed: &[u8; 16]) -> Expand {
    let g = prg(seed);
    let mut left = [0u8; 16];
    let mut right = [0u8; 16];
    left.copy_from_slice(&g[..16]);
    right.copy_from_slice(&g[17..33]);
    Expand {
        left,
        left_bit: g[16] & 1,
        right,
        right_bit: g[33] & 1,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpfKey {
    pub seed: [u8; 16],
    pub bit: u8,
    pub cw: [[u8; 16]; 4],
    pub tcw_l: [u8; 4],
    pub tcw_r: [u8; 4],
    pub last: [u8; 32],
}

fn path_bit(alpha: u8, level: usize) -> u8 {
    (alpha >> (3 - level)) & 1
}

pub fn dpf_gen(alpha: u8, beta: [u8; 32], seed0: [u8; 16], seed1: [u8; 16]) -> (DpfKey, DpfKey) {
    let alpha = alpha & 0x0f;
    let mut s0 = seed0;
    let mut s1 = seed1;
    let mut t0 = 0u8;
    let mut t1 = 1u8;
    let mut cw = [[0u8; 16]; 4];
    let mut tcw_l = [0u8; 4];
    let mut tcw_r = [0u8; 4];
    for level in 0..4 {
        let e0 = expand(&s0);
        let e1 = expand(&s1);
        let bit = path_bit(alpha, level);
        let (lose0, lose1, t_keep_fix_l, t_keep_fix_r) = if bit == 0 {
            (e0.right, e1.right, 1u8, 0u8)
        } else {
            (e0.left, e1.left, 0u8, 1u8)
        };
        let scw = xor16(lose0, lose1);
        let lcw = e0.left_bit ^ e1.left_bit ^ t_keep_fix_l;
        let rcw = e0.right_bit ^ e1.right_bit ^ t_keep_fix_r;
        cw[level] = scw;
        tcw_l[level] = lcw;
        tcw_r[level] = rcw;
        let (mut n0l, mut n0r, mut b0l, mut b0r) = (e0.left, e0.right, e0.left_bit, e0.right_bit);
        let (mut n1l, mut n1r, mut b1l, mut b1r) = (e1.left, e1.right, e1.left_bit, e1.right_bit);
        if t0 == 1 {
            n0l = xor16(n0l, scw);
            n0r = xor16(n0r, scw);
            b0l ^= lcw;
            b0r ^= rcw;
        }
        if t1 == 1 {
            n1l = xor16(n1l, scw);
            n1r = xor16(n1r, scw);
            b1l ^= lcw;
            b1r ^= rcw;
        }
        if bit == 0 {
            s0 = n0l;
            t0 = b0l;
            s1 = n1l;
            t1 = b1l;
        } else {
            s0 = n0r;
            t0 = b0r;
            s1 = n1r;
            t1 = b1r;
        }
    }
    let last = xor(xor(convert(&s0), convert(&s1)), beta);
    let k0 = DpfKey { seed: seed0, bit: 0, cw, tcw_l, tcw_r, last };
    let k1 = DpfKey { seed: seed1, bit: 1, cw, tcw_l, tcw_r, last };
    (k0, k1)
}

pub fn dpf_eval(key: &DpfKey, index: u8) -> [u8; 32] {
    let index = index & 0x0f;
    let mut s = key.seed;
    let mut t = key.bit;
    for level in 0..4 {
        let e = expand(&s);
        let mut left = e.left;
        let mut right = e.right;
        let mut lb = e.left_bit;
        let mut rb = e.right_bit;
        if t == 1 {
            left = xor16(left, key.cw[level]);
            right = xor16(right, key.cw[level]);
            lb ^= key.tcw_l[level];
            rb ^= key.tcw_r[level];
        }
        if path_bit(index, level) == 0 {
            s = left;
            t = lb;
        } else {
            s = right;
            t = rb;
        }
    }
    let mut out = convert(&s);
    if t == 1 {
        out = xor(out, key.last);
    }
    out
}

fn xor16(a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for i in 0..16 {
        out[i] = a[i] ^ b[i];
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StashSlot {
    used: bool,
    addr: u8,
    share: [u8; 32],
}

const EMPTY_SLOT: StashSlot = StashSlot { used: false, addr: 0, share: [0; 32] };

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ram {
    pub device: [[u8; 32]; WORDS],
    pub server: [[u8; 32]; WORDS],
    stash_d: [StashSlot; STASH],
    stash_s: [StashSlot; STASH],
    pub touched: usize,
}

impl Ram {
    pub fn new() -> Self {
        Self {
            device: [[0; 32]; WORDS],
            server: [[0; 32]; WORDS],
            stash_d: [EMPTY_SLOT; STASH],
            stash_s: [EMPTY_SLOT; STASH],
            touched: 0,
        }
    }

    pub fn open_word(&self, index: usize) -> [u8; 32] {
        xor(self.device[index], self.server[index])
    }
}

impl Default for Ram {
    fn default() -> Self {
        Self::new()
    }
}

fn seeds() -> ([u8; 16], [u8; 16]) {
    let mut a = [0u8; 16];
    let mut b = [0u8; 16];
    a[0] = 0x11;
    b[0] = 0x7a;
    b[15] = 0x03;
    (a, b)
}

/// XOR `beta` into address `alpha`. Both parties visit every word.
pub fn dpf_write(ram: &mut Ram, alpha: u8, beta: [u8; 32]) -> usize {
    let (s0, s1) = seeds();
    let (k0, k1) = dpf_gen(alpha, beta, s0, s1);
    let mut touched = 0;
    for i in 0..WORDS {
        ram.device[i] = xor(ram.device[i], dpf_eval(&k0, i as u8));
        ram.server[i] = xor(ram.server[i], dpf_eval(&k1, i as u8));
        touched += 1;
    }
    ram.touched += touched;
    touched
}

fn push_stash(slots: &mut [StashSlot; STASH], addr: u8, share: [u8; 32]) -> bool {
    for slot in slots.iter_mut() {
        if !slot.used {
            *slot = StashSlot { used: true, addr, share };
            return true;
        }
    }
    false
}

/// Park a shared value. The array is unchanged until [`refresh`].
pub fn stash_write(ram: &mut Ram, alpha: u8, device: [u8; 32], server: [u8; 32]) -> bool {
    push_stash(&mut ram.stash_d, alpha, device) && push_stash(&mut ram.stash_s, alpha, server)
}

fn all_ones() -> [u8; 32] {
    [0xff; 32]
}

fn unit(alpha: u8, index: u8) -> [u8; 32] {
    let (s0, s1) = seeds();
    let (k0, k1) = dpf_gen(alpha, all_ones(), s0, s1);
    xor(dpf_eval(&k0, index), dpf_eval(&k1, index))
}

/// Full scan of the array and the stash. The result is one share per party.
pub fn dpf_read(ram: &mut Ram, alpha: u8) -> (super::Share, usize) {
    let mut device = [0u8; 32];
    let mut server = [0u8; 32];
    let mut touched = 0;
    for i in 0..WORDS {
        let mask = unit(alpha, i as u8);
        device = xor(device, and(mask, ram.device[i]));
        server = xor(server, and(mask, ram.server[i]));
        touched += 1;
    }
    for i in 0..STASH {
        let slot_d = ram.stash_d[i];
        let slot_s = ram.stash_s[i];
        let addr = if slot_d.used { slot_d.addr } else { 0 };
        let mask = unit(alpha, addr);
        let use_d = if slot_d.used { mask } else { [0; 32] };
        let use_s = if slot_s.used { mask } else { [0; 32] };
        device = xor(device, and(use_d, slot_d.share));
        server = xor(server, and(use_s, slot_s.share));
        touched += 1;
    }
    ram.touched += touched;
    (super::Share { device, server }, touched)
}

pub fn refresh(ram: &mut Ram) {
    let mut pending = [(0u8, [0u8; 32], [0u8; 32]); STASH];
    let mut n = 0;
    for i in 0..STASH {
        if ram.stash_d[i].used {
            pending[n] = (
                ram.stash_d[i].addr,
                ram.stash_d[i].share,
                ram.stash_s[i].share,
            );
            n += 1;
            ram.stash_d[i] = EMPTY_SLOT;
            ram.stash_s[i] = EMPTY_SLOT;
        }
    }
    for i in 0..n {
        let (addr, device, server) = pending[i];
        dpf_write(ram, addr, xor(device, server));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn w(last: u8) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[31] = last;
        out
    }

    #[test]
    fn dpf_is_a_point_and_not_a_single_hot_share() {
        let beta = w(0x5a);
        let other = {
            let mut t = [0u8; 32];
            t[0] = 0x10;
            t[31] = 0x22;
            t
        };
        for (beta, alpha) in [(beta, 0u8), (other, 9u8), (beta, 15u8)] {
            let (k0, k1) = dpf_gen(alpha, beta, [1u8; 16], [2u8; 16]);
            let mut nonzero = 0;
            for x in 0..16 {
                let got = xor(dpf_eval(&k0, x), dpf_eval(&k1, x));
                if x == alpha {
                    assert_eq!(got, beta);
                } else {
                    assert_eq!(got, [0; 32]);
                }
                if dpf_eval(&k0, x) != [0; 32] {
                    nonzero += 1;
                }
            }
            assert!(nonzero > 1);
        }
    }

    #[test]
    fn write_touches_every_word_and_only_alpha_changes() {
        let mut ram = Ram::new();
        ram.device[3] = w(0x01);
        ram.server[3] = w(0x00);
        let touched = dpf_write(&mut ram, 3, w(0x10));
        assert_eq!(touched, 16);
        for i in 0..16 {
            let expect = if i == 3 { w(0x11) } else { [0; 32] };
            assert_eq!(ram.open_word(i), expect, "word {i}");
        }
    }

    #[test]
    fn stash_is_visible_before_refresh_and_in_the_array_after() {
        let mut ram = Ram::new();
        let device = w(0x0f);
        let server = w(0x03);
        assert!(stash_write(&mut ram, 4, device, server));
        assert_eq!(ram.open_word(4), [0; 32]);
        let (share, touched) = dpf_read(&mut ram, 4);
        assert_eq!(touched, 16 + 4);
        assert_eq!(xor(share.device, share.server), xor(device, server));
        refresh(&mut ram);
        assert_eq!(ram.open_word(4), xor(device, server));
        let (share, _) = dpf_read(&mut ram, 4);
        assert_eq!(xor(share.device, share.server), xor(device, server));
        let (other, _) = dpf_read(&mut ram, 5);
        assert_eq!(xor(other.device, other.server), [0; 32]);
    }
}
