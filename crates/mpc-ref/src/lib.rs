//! Host algebra for the two-party guest.
//!
//! Work in progress. Shares are XOR shares of one 256-bit word. Addition in
//! `GF(2^256)` is XOR. A secret product uses one Beaver triple. Field triples
//! multiply with carryless multiply modulo `x^256 + x^10 + x^5 + x^2 + 1`.
//! Bitwise triples multiply with AND, 256 independent `GF(2)` products in one
//! word. The two kinds are not interchangeable.
//!
//! [`floram`] is a depth-4 distributed point function and a 16-word Floram
//! RAM with a 4-slot stash. [`floram_write`] is the original clear-index scan
//! and stays in place for the older tests. [`rv32`] steps a baseline RV32IM
//! guest on these shares. Sail is not vendored.
//!
//! [`model_matches_evm`] stays `None` until an MPC model is adopted. The
//! device side is two contracts: `contracts/Protocol.sol` (XOR, bitwise
//! Beaver, field multiply, DPF) and `contracts/Rv.sol` (the interpreter).
//! They are not a proof.

#![cfg_attr(not(test), no_std)]

pub mod floram;
pub mod rv32;

pub use floram::{dpf_eval, dpf_gen, prg, DpfKey, Floram, ReadOut, WriteTouch};
pub use rv32::{accept_image, image_pin, RvGuest, StepError};

/// `x^256 + x^10 + x^5 + x^2 + 1`, with the `x^256` term left implicit.
pub const IRREDUCIBLE: [u8; 32] = {
    let mut w = [0u8; 32];
    w[30] = 0x04;
    w[31] = 0x25;
    w
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Share {
    pub device: [u8; 32],
    pub server: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Triple {
    pub a: Share,
    pub b: Share,
    pub c: Share,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mul {
    Field,
    Bitwise,
}

pub fn xor(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

pub fn and(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] & b[i];
    }
    out
}

pub fn open(share: Share) -> [u8; 32] {
    xor(share.device, share.server)
}

pub fn share_from_clear(value: [u8; 32], mask: [u8; 32]) -> Share {
    Share {
        device: xor(value, mask),
        server: mask,
    }
}

fn bit(bytes: &[u8], degree: usize) -> bool {
    let from_end = degree / 8;
    if from_end >= bytes.len() {
        return false;
    }
    let index = bytes.len() - 1 - from_end;
    bytes[index] & (1 << (degree % 8)) != 0
}

fn set_bit(bytes: &mut [u8], degree: usize) {
    let from_end = degree / 8;
    if from_end >= bytes.len() {
        return;
    }
    let index = bytes.len() - 1 - from_end;
    bytes[index] |= 1 << (degree % 8);
}

fn xor_shifted(acc: &mut [u8], value: &[u8], shift: usize) {
    for degree in 0..value.len() * 8 {
        if bit(value, degree) {
            let at = degree + shift;
            if bit(acc, at) {
                let from_end = at / 8;
                let index = acc.len() - 1 - from_end;
                acc[index] &= !(1 << (at % 8));
            } else {
                set_bit(acc, at);
            }
        }
    }
}

/// Carryless product modulo [`IRREDUCIBLE`].
pub fn field_mul(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut wide = [0u8; 64];
    for degree in 0..256 {
        if bit(&b, degree) {
            xor_shifted(&mut wide, &a, degree);
        }
    }
    for degree in (256..512).rev() {
        if bit(&wide, degree) {
            let from_end = degree / 8;
            let index = wide.len() - 1 - from_end;
            wide[index] &= !(1 << (degree % 8));
            xor_shifted(&mut wide, &IRREDUCIBLE, degree - 256);
        }
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&wide[32..]);
    out
}

fn mul_public(kind: Mul, public: [u8; 32], secret: [u8; 32]) -> [u8; 32] {
    match kind {
        Mul::Field => field_mul(public, secret),
        Mul::Bitwise => and(public, secret),
    }
}

/// Beaver product. The public `d * e` term is folded into the device share
/// once, so the opened product is `x * y` in the chosen algebra.
pub fn beaver(x: Share, y: Share, triple: &Triple, kind: Mul) -> Share {
    let d = open(Share {
        device: xor(x.device, triple.a.device),
        server: xor(x.server, triple.a.server),
    });
    let e = open(Share {
        device: xor(y.device, triple.b.device),
        server: xor(y.server, triple.b.server),
    });
    let de = mul_public(kind, d, e);
    Share {
        device: xor(
            xor(
                xor(triple.c.device, mul_public(kind, d, triple.b.device)),
                mul_public(kind, e, triple.a.device),
            ),
            de,
        ),
        server: xor(
            xor(triple.c.server, mul_public(kind, d, triple.b.server)),
            mul_public(kind, e, triple.a.server),
        ),
    }
}

/// One party's memory. The scan always walks every word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scan {
    pub touched: usize,
}

pub fn floram_write(words: &mut [[u8; 32]], index: usize, payload: [u8; 32]) -> Scan {
    let mut touched = 0;
    for (i, word) in words.iter_mut().enumerate() {
        touched += 1;
        if i == index {
            *word = xor(*word, payload);
        } else {
            *word = xor(*word, [0u8; 32]);
        }
    }
    Scan { touched }
}

/// Eight registers, `x0` stays the zero share.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guest {
    pub regs: [Share; 8],
}

impl Guest {
    pub fn new() -> Self {
        Self {
            regs: [Share {
                device: [0; 32],
                server: [0; 32],
            }; 8],
        }
    }
}

impl Default for Guest {
    fn default() -> Self {
        Self::new()
    }
}

/// RV32IM `xor`. Linear over GF(2), so each party updates its own share.
pub fn step_xor(guest: &mut Guest, rd: usize, rs1: usize, rs2: usize) {
    if rd == 0 || rd >= guest.regs.len() {
        return;
    }
    let a = guest.regs[rs1];
    let b = guest.regs[rs2];
    guest.regs[rd] = Share {
        device: xor(a.device, b.device),
        server: xor(a.server, b.server),
    };
}

/// RV32IM `and`. Consumes one bitwise triple. A field triple is the wrong kind.
pub fn step_and(guest: &mut Guest, rd: usize, rs1: usize, rs2: usize, triple: &Triple) {
    if rd == 0 || rd >= guest.regs.len() {
        return;
    }
    let product = beaver(guest.regs[rs1], guest.regs[rs2], triple, Mul::Bitwise);
    guest.regs[rd] = product;
}

/// Hook for a later EVM or MPC model. `None` means no model is wired.
/// Protocol.sol is the device party of this algebra, and Rv.sol steps the
/// guest by calling it. This hook does not claim the two match.
pub fn model_matches_evm(_step: &str) -> Option<bool> {
    None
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
    fn field_mul_by_one_and_distributivity() {
        let one = w(1);
        let a = w(0x13);
        let b = w(0x2a);
        assert_eq!(field_mul(a, one), a);
        assert_eq!(field_mul(a, [0; 32]), [0; 32]);
        let left = field_mul(xor(a, b), w(0x05));
        let right = xor(field_mul(a, w(0x05)), field_mul(b, w(0x05)));
        assert_eq!(left, right);
    }

    #[test]
    fn beaver_field_opens_to_the_product() {
        let x = share_from_clear(w(0x11), w(0x03));
        let y = share_from_clear(w(0x07), w(0x1f));
        let a = share_from_clear(w(0x02), w(0x05));
        let b = share_from_clear(w(0x09), w(0x04));
        let c = share_from_clear(field_mul(w(0x02), w(0x09)), w(0x16));
        let triple = Triple { a, b, c };
        let z = beaver(x, y, &triple, Mul::Field);
        assert_eq!(open(z), field_mul(w(0x11), w(0x07)));
    }

    #[test]
    fn beaver_and_is_not_the_field_product() {
        let x = share_from_clear(w(0b1100), w(0x01));
        let y = share_from_clear(w(0b1010), w(0x02));
        let a = share_from_clear(w(0b0011), w(0x04));
        let b = share_from_clear(w(0b0101), w(0x08));
        let c = share_from_clear(and(w(0b0011), w(0b0101)), w(0x10));
        let triple = Triple { a, b, c };
        let z = beaver(x, y, &triple, Mul::Bitwise);
        assert_eq!(open(z), and(w(0b1100), w(0b1010)));
        assert_ne!(open(z), field_mul(w(0b1100), w(0b1010)));
    }

    #[test]
    fn guest_xor_is_local_and_and_uses_a_triple() {
        let mut guest = Guest::new();
        guest.regs[1] = share_from_clear(w(0x0f), w(0xaa));
        guest.regs[2] = share_from_clear(w(0xf0), w(0x55));
        step_xor(&mut guest, 3, 1, 2);
        assert_eq!(open(guest.regs[3]), xor(w(0x0f), w(0xf0)));

        let a = share_from_clear(w(0x01), w(0x02));
        let b = share_from_clear(w(0x04), w(0x08));
        let c = share_from_clear(and(w(0x01), w(0x04)), w(0x10));
        step_and(&mut guest, 4, 1, 2, &Triple { a, b, c });
        assert_eq!(open(guest.regs[4]), and(w(0x0f), w(0xf0)));
        step_xor(&mut guest, 0, 1, 2);
        assert_eq!(open(guest.regs[0]), [0; 32]);
    }

    #[test]
    fn floram_write_touches_every_word() {
        let mut words = [w(1), w(2), w(3), w(4)];
        let scan = floram_write(&mut words, 2, w(0x10));
        assert_eq!(scan.touched, 4);
        assert_eq!(words[0], w(1));
        assert_eq!(words[1], w(2));
        assert_eq!(words[2], w(0x13));
        assert_eq!(words[3], w(4));
        assert_eq!(model_matches_evm("and"), None);
    }
}
