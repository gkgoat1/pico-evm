//! RV32IM step over XOR shares.
//!
//! The architectural value is the low 32 bits of a 256-bit share. `x0` stays
//! the zero share. Shifts and XOR by a public amount are local. Secret AND,
//! OR, and ADD consume bitwise Beaver triples. Loads and stores scan Floram;
//! a secret address is refused rather than indexed in the clear.
//!
//! [`image_pin`] is a host stand-in. The Solidity driver pins with keccak.

use super::floram::{self, Ram};
use super::{Share, Triple, and, beaver, xor, Mul};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cpu {
    pub x: [Share; 32],
    pub pc: u32,
    pub ram: Ram,
}

impl Cpu {
    pub fn new() -> Self {
        Self {
            x: [Share { device: [0; 32], server: [0; 32] }; 32],
            pc: 0,
            ram: Ram::new(),
        }
    }
}

impl Default for Cpu {
    fn default() -> Self {
        Self::new()
    }
}

pub struct TriplePool<'a> {
    triples: &'a [Triple],
    at: usize,
}

impl<'a> TriplePool<'a> {
    pub fn new(triples: &'a [Triple]) -> Self {
        Self { triples, at: 0 }
    }

    fn next(&mut self) -> Result<&'a Triple, StepError> {
        let t = self.triples.get(self.at).ok_or(StepError::Triples)?;
        self.at += 1;
        Ok(t)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepError {
    Unknown,
    Triples,
    SecretAddress,
}

pub fn step(cpu: &mut Cpu, insn: u32, pool: &mut TriplePool) -> Result<(), StepError> {
    zero_x0(cpu);
    let pc = cpu.pc;
    let opcode = insn & 0x7f;
    let rd = ((insn >> 7) & 31) as usize;
    let funct3 = (insn >> 12) & 7;
    let rs1 = ((insn >> 15) & 31) as usize;
    let rs2 = ((insn >> 20) & 31) as usize;
    let funct7 = (insn >> 25) & 0x7f;
    let imm_i = sext(insn >> 20, 12);
    let imm_s = sext(((insn >> 25) << 5) | ((insn >> 7) & 0x1f), 12);
    let imm_b = sext(
        (((insn >> 31) & 1) << 12)
            | (((insn >> 7) & 1) << 11)
            | (((insn >> 25) & 0x3f) << 5)
            | (((insn >> 8) & 0xf) << 1),
        13,
    );
    let imm_u = insn & 0xffff_f000;
    let imm_j = sext(
        (((insn >> 31) & 1) << 20)
            | (((insn >> 12) & 0xff) << 12)
            | (((insn >> 20) & 1) << 11)
            | (((insn >> 21) & 0x3ff) << 1),
        21,
    );
    match opcode {
        0x37 => write(cpu, rd, from_u32(imm_u)),
        0x17 => write(cpu, rd, from_u32(pc.wrapping_add(imm_u))),
        0x6f => {
            write(cpu, rd, from_u32(pc.wrapping_add(4)));
            cpu.pc = pc.wrapping_add(imm_j);
            zero_x0(cpu);
            return Ok(());
        }
        0x67 => {
            let base = public_u32(&cpu.x[rs1])?;
            write(cpu, rd, from_u32(pc.wrapping_add(4)));
            cpu.pc = base.wrapping_add(imm_i) & !1;
            zero_x0(cpu);
            return Ok(());
        }
        0x03 => {
            if funct3 != 0x2 {
                return Err(StepError::Unknown);
            }
            let addr = public_u32(&cpu.x[rs1])?.wrapping_add(imm_i);
            let (share, _) = floram::dpf_read(&mut cpu.ram, (addr & 15) as u8);
            cpu.x[rd] = share;
        }
        0x23 => {
            if funct3 != 0x2 {
                return Err(StepError::Unknown);
            }
            let addr = public_u32(&cpu.x[rs1])?.wrapping_add(imm_s);
            let value = cpu.x[rs2];
            if !floram::stash_write(&mut cpu.ram, (addr & 15) as u8, value.device, value.server) {
                return Err(StepError::Unknown);
            }
        }
        0x63 => {
            let take = branch(&cpu.x[rs1], &cpu.x[rs2], funct3)?;
            cpu.pc = if take { pc.wrapping_add(imm_b) } else { pc.wrapping_add(4) };
            zero_x0(cpu);
            return Ok(());
        }
        0x13 => {
            let src = cpu.x[rs1];
            let value = match funct3 {
                0 => add_shares(src, from_u32(imm_i), pool)?,
                1 => shift(src, (imm_i & 31) as u32, Shift::Sll)?,
                2 => compare(src, from_u32(imm_i), false, true)?,
                3 => compare(src, from_u32(imm_i), false, false)?,
                4 => xor_imm(src, imm_i),
                5 => {
                    let kind = if funct7 == 0x20 { Shift::Sra } else { Shift::Srl };
                    shift(src, (imm_i & 31) as u32, kind)?
                }
                6 => or_imm(src, imm_i),
                7 => and_imm(src, imm_i),
                _ => return Err(StepError::Unknown),
            };
            write(cpu, rd, value);
        }
        0x33 => {
            let a = cpu.x[rs1];
            let b = cpu.x[rs2];
            let value = if funct7 == 0x01 {
                match funct3 {
                    0 => mul_shares(a, b, pool)?,
                    4 | 5 => div_shares(a, b, funct3 == 5, false)?,
                    6 | 7 => div_shares(a, b, funct3 == 7, true)?,
                    _ => return Err(StepError::Unknown),
                }
            } else {
                match funct3 {
                    0 if funct7 == 0x00 => add_shares(a, b, pool)?,
                    0 if funct7 == 0x20 => sub_shares(a, b, pool)?,
                    1 => shift_reg(a, b, Shift::Sll, pool)?,
                    2 => compare(a, b, true, true)?,
                    3 => compare(a, b, true, false)?,
                    4 => xor_shares(a, b),
                    5 if funct7 == 0x00 => shift_reg(a, b, Shift::Srl, pool)?,
                    5 if funct7 == 0x20 => shift_reg(a, b, Shift::Sra, pool)?,
                    6 => or_shares(a, b, pool)?,
                    7 => and_shares(a, b, pool)?,
                    _ => return Err(StepError::Unknown),
                }
            };
            write(cpu, rd, value);
        }
        _ => return Err(StepError::Unknown),
    }
    cpu.pc = pc.wrapping_add(4);
    zero_x0(cpu);
    Ok(())
}

fn zero_x0(cpu: &mut Cpu) {
    cpu.x[0] = Share { device: [0; 32], server: [0; 32] };
}

fn write(cpu: &mut Cpu, rd: usize, value: Share) {
    if rd != 0 {
        cpu.x[rd] = value;
    }
}

pub fn from_u32(v: u32) -> Share {
    Share { device: pack(v), server: [0; 32] }
}

pub fn pack(v: u32) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[28..].copy_from_slice(&v.to_be_bytes());
    w
}

pub fn unpack(w: [u8; 32]) -> u32 {
    u32::from_be_bytes(w[28..].try_into().unwrap())
}

fn public_u32(s: &Share) -> Result<u32, StepError> {
    if s.server != [0; 32] {
        return Err(StepError::SecretAddress);
    }
    Ok(unpack(s.device))
}

fn both_public(a: Share, b: Share) -> bool {
    a.server == [0; 32] && b.server == [0; 32]
}

fn sext(val: u32, bits: u32) -> u32 {
    let shift = 32 - bits;
    ((val << shift) as i32 >> shift) as u32
}

fn xor_shares(a: Share, b: Share) -> Share {
    Share { device: xor(a.device, b.device), server: xor(a.server, b.server) }
}

fn xor_imm(a: Share, imm: u32) -> Share {
    xor_shares(a, from_u32(imm))
}

fn and_imm(a: Share, imm: u32) -> Share {
    let m = pack(imm);
    Share { device: and(a.device, m), server: and(a.server, m) }
}

fn or_imm(a: Share, imm: u32) -> Share {
    // or(x, c) = x XOR c XOR (x AND c), and the AND is local.
    let both = and_imm(a, imm);
    xor_shares(xor_imm(a, imm), both)
}

fn and_shares(a: Share, b: Share, pool: &mut TriplePool) -> Result<Share, StepError> {
    if both_public(a, b) {
        return Ok(from_u32(unpack(a.device) & unpack(b.device)));
    }
    let t = pool.next()?;
    Ok(beaver(a, b, t, Mul::Bitwise))
}

fn or_shares(a: Share, b: Share, pool: &mut TriplePool) -> Result<Share, StepError> {
    let ab = and_shares(a, b, pool)?;
    Ok(xor_shares(xor_shares(a, b), ab))
}

#[derive(Clone, Copy)]
enum Shift {
    Sll,
    Srl,
    Sra,
}

fn shift(a: Share, sh: u32, kind: Shift) -> Result<Share, StepError> {
    let sh = sh & 31;
    let dev = apply_shift(unpack(a.device), sh, kind);
    let srv = apply_shift(unpack(a.server), sh, kind);
    // Arithmetic shift of XOR shares is not the shift of the clear value
    // when the sign bit is secret. Refuse that case.
    if matches!(kind, Shift::Sra) && a.server != [0; 32] {
        return Err(StepError::SecretAddress);
    }
    Ok(Share { device: pack(dev), server: pack(srv) })
}

fn apply_shift(v: u32, sh: u32, kind: Shift) -> u32 {
    match kind {
        Shift::Sll => v << sh,
        Shift::Srl => v >> sh,
        Shift::Sra => ((v as i32) >> sh) as u32,
    }
}

fn shift_reg(a: Share, b: Share, kind: Shift, _pool: &mut TriplePool) -> Result<Share, StepError> {
    let sh = public_u32(&b)?;
    shift(a, sh, kind)
}

fn bit(share: Share, index: u32) -> Share {
    let mask = 1u32 << index;
    Share {
        device: pack(unpack(share.device) & mask),
        server: pack(unpack(share.server) & mask),
    }
}

fn add_shares(a: Share, b: Share, pool: &mut TriplePool) -> Result<Share, StepError> {
    if both_public(a, b) {
        return Ok(from_u32(unpack(a.device).wrapping_add(unpack(b.device))));
    }
    let mut carry = from_u32(0);
    let mut sum = from_u32(0);
    for i in 0..32 {
        let xb = bit(a, i);
        let yb = bit(b, i);
        let xy = and_shares(xb, yb, pool)?;
        let xxy = xor_shares(xb, yb);
        let c_and = and_shares(carry, xxy, pool)?;
        let cout = or_shares(xy, c_and, pool)?;
        let bit_sum = xor_shares(xxy, carry);
        sum = xor_shares(sum, bit_sum);
        // Next carry sits one bit higher. Shift the single bit.
        carry = Share {
            device: pack(unpack(cout.device) << 1),
            server: pack(unpack(cout.server) << 1),
        };
        let _ = i;
    }
    Ok(sum)
}

fn sub_shares(a: Share, b: Share, pool: &mut TriplePool) -> Result<Share, StepError> {
    // a - b = a + ~b + 1
    let not_b = Share {
        device: xor(b.device, pack(u32::MAX)),
        server: b.server,
    };
    let plus = add_shares(a, not_b, pool)?;
    add_shares(plus, from_u32(1), pool)
}

fn compare(a: Share, b: Share, secret_ok: bool, signed: bool) -> Result<Share, StepError> {
    if !both_public(a, b) {
        if !secret_ok {
            return Err(StepError::SecretAddress);
        }
        return Err(StepError::SecretAddress);
    }
    let av = unpack(a.device);
    let bv = unpack(b.device);
    let less = if signed { (av as i32) < (bv as i32) } else { av < bv };
    Ok(from_u32(u32::from(less)))
}

fn branch(a: &Share, b: &Share, funct3: u32) -> Result<bool, StepError> {
    let diff = xor_shares(*a, *b);
    let opened = xor(diff.device, diff.server);
    let eq = opened == [0; 32];
    if matches!(funct3, 0 | 1) {
        return Ok(if funct3 == 0 { eq } else { !eq });
    }
    if !both_public(*a, *b) {
        return Err(StepError::SecretAddress);
    }
    let less = compare(*a, *b, true, funct3 == 4 || funct3 == 5)?;
    let is_less = unpack(less.device) == 1;
    Ok(match funct3 {
        4 | 6 => is_less,
        5 | 7 => !is_less,
        _ => return Err(StepError::Unknown),
    })
}

fn mul_shares(a: Share, b: Share, pool: &mut TriplePool) -> Result<Share, StepError> {
    if both_public(a, b) {
        return Ok(from_u32(unpack(a.device).wrapping_mul(unpack(b.device))));
    }
    let mut acc = from_u32(0);
    for i in 0..32 {
        let flag = Share {
            device: pack(unpack(bit(b, i).device) >> i),
            server: pack(unpack(bit(b, i).server) >> i),
        };
        let mut term = from_u32(0);
        for k in 0..32 {
            let ak = Share {
                device: pack(unpack(bit(a, k).device) >> k),
                server: pack(unpack(bit(a, k).server) >> k),
            };
            let prod = and_shares(ak, flag, pool)?;
            let at = k + i;
            if at < 32 {
                term = xor_shares(
                    term,
                    Share {
                        device: pack(unpack(prod.device) << at),
                        server: pack(unpack(prod.server) << at),
                    },
                );
            }
        }
        acc = add_shares(acc, term, pool)?;
    }
    Ok(acc)
}

fn div_shares(a: Share, b: Share, unsigned: bool, rem: bool) -> Result<Share, StepError> {
    if !both_public(a, b) {
        return Err(StepError::SecretAddress);
    }
    let av = unpack(a.device);
    let bv = unpack(b.device);
    if bv == 0 {
        return Ok(from_u32(u32::MAX));
    }
    let (q, r) = if unsigned {
        (av / bv, av % bv)
    } else {
        let (q, r) = ((av as i32) / (bv as i32), (av as i32) % (bv as i32));
        (q as u32, r as u32)
    };
    Ok(from_u32(if rem { r } else { q }))
}

/// Host stand-in for the keccak pin the Solidity driver uses.
pub fn image_pin(image: &[u8]) -> [u8; 32] {
    let mut h = [0u8; 32];
    for (i, b) in image.iter().enumerate() {
        h[i % 32] ^= b.wrapping_mul(31).wrapping_add((i as u8).wrapping_mul(17));
        let j = (i + 7) % 32;
        h[j] = h[j].wrapping_add(*b).rotate_left((i % 5) as u32);
    }
    h
}

pub fn accept_image(image: &[u8], pin: [u8; 32]) -> bool {
    image_pin(image) == pin
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{and, share_from_clear};

    fn triples(n: usize) -> Vec<Triple> {
        (0..n)
            .map(|i| {
                let a_clear = pack((i as u32).wrapping_mul(3).wrapping_add(1));
                let b_clear = pack((i as u32).wrapping_mul(5).wrapping_add(9));
                let a = share_from_clear(a_clear, pack(i as u32 + 4));
                let b = share_from_clear(b_clear, pack(i as u32 + 8));
                let c = share_from_clear(and(a_clear, b_clear), pack(i as u32 + 13));
                Triple { a, b, c }
            })
            .collect()
    }

    fn enc(opcode: u32, rd: u32, funct3: u32, rs1: u32, rs2: u32, funct7: u32) -> u32 {
        opcode | (rd << 7) | (funct3 << 12) | (rs1 << 15) | (rs2 << 20) | (funct7 << 25)
    }

    fn addi(rd: u32, rs1: u32, imm: u32) -> u32 {
        0x13 | (rd << 7) | (rs1 << 15) | (imm << 20)
    }

    #[test]
    fn addi_add_and_xor() {
        let buf = triples(8);
        let mut pool = TriplePool::new(&buf);
        let mut cpu = Cpu::new();
        step(&mut cpu, addi(1, 0, 5), &mut pool).unwrap();
        step(&mut cpu, addi(2, 0, 7), &mut pool).unwrap();
        step(&mut cpu, enc(0x33, 3, 0, 1, 2, 0), &mut pool).unwrap();
        assert_eq!(unpack(cpu.x[3].device), 12);
        step(&mut cpu, enc(0x33, 4, 4, 1, 2, 0), &mut pool).unwrap();
        assert_eq!(unpack(cpu.x[4].device), 5 ^ 7);
        let buf = triples(4);
        let mut pool = TriplePool::new(&buf);
        step(&mut cpu, enc(0x33, 5, 7, 1, 2, 0), &mut pool).unwrap();
        assert_eq!(unpack(cpu.x[5].device), 5 & 7);
        assert_eq!(cpu.x[0].device, [0; 32]);
    }

    #[test]
    fn secret_add_opens_to_twelve() {
        let buf = triples(200);
        let mut pool = TriplePool::new(&buf);
        let mut cpu = Cpu::new();
        cpu.x[1] = share_from_clear(pack(5), pack(0x1111));
        cpu.x[2] = share_from_clear(pack(7), pack(0x2222));
        step(&mut cpu, enc(0x33, 3, 0, 1, 2, 0), &mut pool).unwrap();
        assert_eq!(crate::open(cpu.x[3]), pack(12));
    }

    #[test]
    fn beq_skips_an_add() {
        let buf = triples(4);
        let mut pool = TriplePool::new(&buf);
        let mut cpu = Cpu::new();
        step(&mut cpu, addi(1, 0, 1), &mut pool).unwrap();
        step(&mut cpu, addi(2, 0, 1), &mut pool).unwrap();
        // beq x1, x2, +8. imm[4:1] = 4 lives in insn[11:8].
        let beq = 0x63 | (4 << 8) | (1 << 15) | (2 << 20);
        step(&mut cpu, beq, &mut pool).unwrap();
        assert_eq!(cpu.pc, 16);
        assert_eq!(unpack(cpu.x[3].device), 0);
    }

    #[test]
    fn sw_lw_round_trip_and_mul() {
        let buf = triples(8);
        let mut pool = TriplePool::new(&buf);
        let mut cpu = Cpu::new();
        step(&mut cpu, addi(1, 0, 4), &mut pool).unwrap();
        step(&mut cpu, addi(2, 0, 0x2a), &mut pool).unwrap();
        // sw x2, 0(x1)
        let sw = 0x23 | (2 << 12) | (1 << 15) | (2 << 20);
        step(&mut cpu, sw, &mut pool).unwrap();
        step(&mut cpu, addi(3, 0, 0), &mut pool).unwrap();
        // lw x3, 0(x1)
        let lw = 0x03 | (3 << 7) | (2 << 12) | (1 << 15);
        step(&mut cpu, lw, &mut pool).unwrap();
        assert_eq!(crate::open(cpu.x[3]), pack(0x2a));
        step(&mut cpu, addi(4, 0, 6), &mut pool).unwrap();
        step(&mut cpu, addi(5, 0, 7), &mut pool).unwrap();
        let mul = enc(0x33, 6, 0, 4, 5, 0x01);
        step(&mut cpu, mul, &mut pool).unwrap();
        assert_eq!(unpack(cpu.x[6].device), 42);
    }

    #[test]
    fn bad_pin_is_refused() {
        let image = [0x13u8, 0x05, 0x00, 0x00];
        let pin = image_pin(&image);
        assert!(accept_image(&image, pin));
        let mut flipped = image;
        flipped[0] ^= 0xff;
        assert!(!accept_image(&flipped, pin));
    }
}
