//! Baseline RV32IM step on XOR shares.
//!
//! Registers are 32 shares. The architectural value is the low 32 bits, stored
//! big-endian in the last four bytes. `x0` is cleared after every successful
//! step. Integer add, multiply, and divide are the RV32IM operations on those
//! bits. They are not the `GF(2^256)` field product.
//!
//! Secret AND/OR consume one bitwise Beaver triple. Secret add/sub ripple
//! across the low 32 bits and consume one triple per carry. A public immediate
//! shift or XOR is local. If both operands are public (server share all zero),
//! add, shift, multiply, and divide run on the clear low 32 bits and take no
//! triples. A secret load/store address is rejected: this baseline does not
//! build an oblivious address circuit.

use crate::floram::Floram;
use crate::{beaver, open, Mul, Share, Triple};

/// Failure of one guest step. The register file is left unchanged.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StepError {
    /// Opcode or funct field outside the RV32IM subset stepped here.
    UnknownOpcode,
    /// Not enough bitwise Beaver triples for the secret operation.
    ShortTriples,
    /// `LW`/`SW` base register is not a public share.
    SecretAddress,
    /// The Floram stash already holds four distinct addresses.
    StashFull,
    /// `run` was asked to fetch at a program counter that is not 4-byte aligned.
    MisalignedPc,
}

/// Joint two-party guest. Both XOR shares live here, as in the original [`crate::Guest`].
#[derive(Clone, PartialEq, Eq)]
pub struct RvGuest {
    pub regs: [Share; 32],
    pub pc: u32,
    pub ram: Floram,
    seed_tick: u16,
}

impl Default for RvGuest {
    fn default() -> Self {
        Self::new()
    }
}

impl RvGuest {
    pub const fn new() -> Self {
        Self {
            regs: [Share {
                device: [0; 32],
                server: [0; 32],
            }; 32],
            pc: 0,
            ram: Floram::new(),
            seed_tick: 0,
        }
    }

    /// Execute one instruction word. `triples` is consumed from the front on success.
    pub fn step(&mut self, inst: u32, triples: &mut &[Triple]) -> Result<(), StepError> {
        self.regs[0] = zero_share();
        let mut pool = Pool::new(triples);
        let outcome = self.decode(inst, &mut pool)?;
        self.commit(outcome)?;
        let used = pool.used();
        *triples = &triples[used..];
        self.regs[0] = zero_share();
        Ok(())
    }

    /// Fetch little-endian instruction words at `pc` until `pc` leaves `program`.
    pub fn run(&mut self, program: &[u32], triples: &mut &[Triple]) -> Result<(), StepError> {
        let mut steps = 0usize;
        while (self.pc as usize) < program.len().saturating_mul(4) && steps < 10_000 {
            if self.pc & 3 != 0 {
                return Err(StepError::MisalignedPc);
            }
            let inst = program[(self.pc / 4) as usize];
            self.step(inst, triples)?;
            steps += 1;
        }
        Ok(())
    }

    fn decode(&self, inst: u32, pool: &mut Pool<'_>) -> Result<Outcome, StepError> {
        let rd = rd_of(inst);
        let pc4 = self.pc.wrapping_add(4);
        match opcode(inst) {
            0x37 => Ok(finish(rd, public_u32(inst & 0xffff_f000), pc4)),
            0x17 => Ok(finish(
                rd,
                public_u32(self.pc.wrapping_add(inst & 0xffff_f000)),
                pc4,
            )),
            0x6f => {
                let target = self.pc.wrapping_add(imm_j(inst) as u32);
                Ok(finish(rd, public_u32(pc4), target))
            }
            0x67 => {
                if funct3(inst) != 0 {
                    return Err(StepError::UnknownOpcode);
                }
                // PC is a public address. The base register is opened so the
                // next fetch has a concrete target. JALR clears the low bit.
                let base = clear_u32(&self.regs[rs1_of(inst)]);
                let target = base.wrapping_add(imm_i(inst) as u32) & !1;
                Ok(finish(rd, public_u32(pc4), target))
            }
            0x63 => self.branch(inst),
            0x03 => self.load(inst),
            0x23 => self.store(inst),
            0x13 => {
                let value = self.op_imm(inst, pool)?;
                Ok(finish(rd, value, pc4))
            }
            0x33 => {
                let value = self.op_reg(inst, pool)?;
                Ok(finish(rd, value, pc4))
            }
            _ => Err(StepError::UnknownOpcode),
        }
    }

    fn branch(&self, inst: u32) -> Result<Outcome, StepError> {
        let a = self.regs[rs1_of(inst)];
        let b = self.regs[rs2_of(inst)];
        // Equality of XOR shares is local: open(a XOR b) is zero iff they match.
        let eq = open(xor_regs(a, b)) == [0u8; 32];
        // Ordered compares open the low 32 bits. This baseline holds both
        // shares, and a branch target has to be a concrete PC.
        let av = clear_u32(&a);
        let bv = clear_u32(&b);
        let take = match funct3(inst) {
            0 => eq,
            1 => !eq,
            // Signed compares via the sign bit, not `as i32` casts: the Lean
            // core model types `i32` `<` as Prop and refuses the extraction.
            4 => signed_lt(av, bv),
            5 => !signed_lt(av, bv),
            6 => av < bv,
            7 => av >= bv,
            _ => return Err(StepError::UnknownOpcode),
        };
        let pc = if take {
            self.pc.wrapping_add(imm_b(inst) as u32)
        } else {
            self.pc.wrapping_add(4)
        };
        Ok(Outcome::Write {
            rd: None,
            value: zero_share(),
            pc,
        })
    }

    fn load(&self, inst: u32) -> Result<Outcome, StepError> {
        if funct3(inst) != 0b010 {
            return Err(StepError::UnknownOpcode);
        }
        let addr = self.mem_addr(rs1_of(inst), imm_i(inst))?;
        Ok(Outcome::Load {
            rd: rd_of(inst),
            addr,
            pc: self.pc.wrapping_add(4),
        })
    }

    fn store(&self, inst: u32) -> Result<Outcome, StepError> {
        if funct3(inst) != 0b010 {
            return Err(StepError::UnknownOpcode);
        }
        let addr = self.mem_addr(rs1_of(inst), imm_s(inst))?;
        if !self.stash_has_room(addr) {
            return Err(StepError::StashFull);
        }
        Ok(Outcome::Store {
            addr,
            value: mask_low32(self.regs[rs2_of(inst)]),
            pc: self.pc.wrapping_add(4),
        })
    }

    fn mem_addr(&self, rs1: usize, imm: i32) -> Result<u8, StepError> {
        let base = self.regs[rs1];
        if !is_public(&base) {
            return Err(StepError::SecretAddress);
        }
        let sum = clear_u32(&base).wrapping_add(imm as u32);
        Ok((sum & 0x0f) as u8)
    }

    fn stash_has_room(&self, addr: u8) -> bool {
        self.ram
            .device
            .stash
            .iter()
            .any(|slot| (slot.occupied && slot.addr == addr) || !slot.occupied)
    }

    fn op_imm(&self, inst: u32, pool: &mut Pool<'_>) -> Result<Share, StepError> {
        let src = self.regs[rs1_of(inst)];
        let imm = imm_i(inst) as u32;
        match funct3(inst) {
            0x0 => add_shares(src, public_u32(imm), pool),
            0x2 => slt_shares(src, public_u32(imm), true, pool),
            0x3 => slt_shares(src, public_u32(imm), false, pool),
            0x4 => Ok(xor_imm(src, imm)),
            0x6 => Ok(or_imm(src, imm)),
            0x7 => Ok(and_imm(src, imm)),
            0x1 => {
                if funct7(inst) != 0 {
                    return Err(StepError::UnknownOpcode);
                }
                Ok(apply_shift(src, shamt(inst), ShiftKind::Ll))
            }
            0x5 => match funct7(inst) {
                0x00 => Ok(apply_shift(src, shamt(inst), ShiftKind::Rl)),
                0x20 => Ok(apply_shift(src, shamt(inst), ShiftKind::Ra)),
                _ => Err(StepError::UnknownOpcode),
            },
            _ => Err(StepError::UnknownOpcode),
        }
    }

    fn op_reg(&self, inst: u32, pool: &mut Pool<'_>) -> Result<Share, StepError> {
        let a = self.regs[rs1_of(inst)];
        let b = self.regs[rs2_of(inst)];
        let f3 = funct3(inst);
        let f7 = funct7(inst);
        if f7 == 0x01 {
            return match f3 {
                0x0 => mul_shares(a, b, pool),
                0x4 => div_shares(a, b, true, false, pool),
                0x5 => div_shares(a, b, false, false, pool),
                0x6 => div_shares(a, b, true, true, pool),
                0x7 => div_shares(a, b, false, true, pool),
                _ => Err(StepError::UnknownOpcode),
            };
        }
        match (f3, f7) {
            (0x0, 0x00) => add_shares(a, b, pool),
            (0x0, 0x20) => sub_shares(a, b, pool),
            (0x1, 0x00) => shift_reg(a, b, ShiftKind::Ll, pool),
            (0x2, 0x00) => slt_shares(a, b, true, pool),
            (0x3, 0x00) => slt_shares(a, b, false, pool),
            (0x4, 0x00) => Ok(xor_regs(a, b)),
            (0x5, 0x00) => shift_reg(a, b, ShiftKind::Rl, pool),
            (0x5, 0x20) => shift_reg(a, b, ShiftKind::Ra, pool),
            (0x6, 0x00) => or_regs(a, b, pool),
            (0x7, 0x00) => and_regs(a, b, pool),
            _ => Err(StepError::UnknownOpcode),
        }
    }

    fn commit(&mut self, outcome: Outcome) -> Result<(), StepError> {
        match outcome {
            Outcome::Write { rd, value, pc } => {
                if let Some(rd) = rd {
                    if rd != 0 {
                        self.regs[rd] = value;
                    }
                }
                self.pc = pc;
            }
            Outcome::Store { addr, value, pc } => {
                self.ram
                    .stash_write(addr, value.device, value.server)
                    .map_err(|_| StepError::StashFull)?;
                self.pc = pc;
            }
            Outcome::Load { rd, addr, pc } => {
                let (s0, s1) = self.next_seeds();
                let out = self.ram.read(addr, s0, s1);
                if rd != 0 {
                    self.regs[rd] = Share {
                        device: out.device,
                        server: out.server,
                    };
                }
                self.pc = pc;
            }
        }
        Ok(())
    }

    fn next_seeds(&mut self) -> ([u8; 16], [u8; 16]) {
        self.seed_tick = self.seed_tick.wrapping_add(1);
        let n = u128::from(self.seed_tick);
        let s0 = n.wrapping_mul(0x9E37_79B9_7F4A_7C15).to_le_bytes();
        let mut s1 = n
            .wrapping_mul(0xBF58_476D_1CE4_E5B9)
            .wrapping_add(0x1234_5678)
            .to_le_bytes();
        if s1 == s0 {
            s1[0] ^= 0xff;
        }
        (s0, s1)
    }
}

enum Outcome {
    Write {
        rd: Option<usize>,
        value: Share,
        pc: u32,
    },
    Store {
        addr: u8,
        value: Share,
        pc: u32,
    },
    Load {
        rd: usize,
        addr: u8,
        pc: u32,
    },
}

fn finish(rd: usize, value: Share, pc: u32) -> Outcome {
    Outcome::Write {
        rd: Some(rd),
        value,
        pc,
    }
}

struct Pool<'a> {
    triples: &'a [Triple],
    i: usize,
}

impl<'a> Pool<'a> {
    fn new(triples: &'a [Triple]) -> Self {
        Self { triples, i: 0 }
    }

    fn ensure(&self, n: usize) -> Result<(), StepError> {
        if self.triples.len() - self.i < n {
            Err(StepError::ShortTriples)
        } else {
            Ok(())
        }
    }

    fn take(&mut self) -> Result<Triple, StepError> {
        self.ensure(1)?;
        let triple = self.triples[self.i];
        self.i += 1;
        Ok(triple)
    }

    fn used(&self) -> usize {
        self.i
    }
}

#[derive(Clone, Copy)]
struct Bit {
    device: u8,
    server: u8,
}

#[derive(Clone, Copy)]
enum ShiftKind {
    Ll,
    Rl,
    Ra,
}

fn opcode(inst: u32) -> u32 {
    inst & 0x7f
}
fn rd_of(inst: u32) -> usize {
    ((inst >> 7) & 0x1f) as usize
}
fn funct3(inst: u32) -> u32 {
    (inst >> 12) & 7
}
fn rs1_of(inst: u32) -> usize {
    ((inst >> 15) & 0x1f) as usize
}
fn rs2_of(inst: u32) -> usize {
    ((inst >> 20) & 0x1f) as usize
}
fn funct7(inst: u32) -> u32 {
    (inst >> 25) & 0x7f
}
fn shamt(inst: u32) -> u32 {
    (inst >> 20) & 0x1f
}

fn imm_i(inst: u32) -> i32 {
    (inst as i32) >> 20
}

fn imm_s(inst: u32) -> i32 {
    let imm = ((inst >> 20) & 0xfe0) | ((inst >> 7) & 0x1f);
    (imm as i32) << 20 >> 20
}

fn imm_b(inst: u32) -> i32 {
    let imm = ((inst & 0x8000_0000) >> 19)
        | ((inst & 0x80) << 4)
        | ((inst >> 20) & 0x7e0)
        | ((inst >> 7) & 0x1e);
    (imm as i32) << 19 >> 19
}

fn imm_j(inst: u32) -> i32 {
    let imm = ((inst & 0x8000_0000) >> 11)
        | (inst & 0xff000)
        | ((inst >> 9) & 0x800)
        | ((inst >> 20) & 0x7fe);
    (imm as i32) << 11 >> 11
}

fn zero_share() -> Share {
    from_u32_shares(0, 0)
}

fn encode_u32(v: u32) -> [u8; 32] {
    let b = v.to_be_bytes();
    #[rustfmt::skip]
    let out = [
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, b[0], b[1], b[2], b[3],
    ];
    out
}

fn from_u32_shares(device: u32, server: u32) -> Share {
    Share {
        device: encode_u32(device),
        server: encode_u32(server),
    }
}

fn public_u32(v: u32) -> Share {
    from_u32_shares(v, 0)
}

fn low32_pair(s: &Share) -> (u32, u32) {
    let d = u32::from_be_bytes([s.device[28], s.device[29], s.device[30], s.device[31]]);
    let sv = u32::from_be_bytes([s.server[28], s.server[29], s.server[30], s.server[31]]);
    (d, sv)
}

fn clear_u32(s: &Share) -> u32 {
    let (d, sv) = low32_pair(s);
    d ^ sv
}

fn is_public(s: &Share) -> bool {
    s.server == [0u8; 32]
}

fn mask_low32(mut s: Share) -> Share {
    for i in 0..28 {
        s.device[i] = 0;
        s.server[i] = 0;
    }
    s
}

fn xor_regs(a: Share, b: Share) -> Share {
    let (ad, asv) = low32_pair(&a);
    let (bd, bsv) = low32_pair(&b);
    from_u32_shares(ad ^ bd, asv ^ bsv)
}

fn xor_imm(s: Share, imm: u32) -> Share {
    let (d, sv) = low32_pair(&s);
    from_u32_shares(d ^ imm, sv)
}

fn and_imm(s: Share, imm: u32) -> Share {
    let (d, sv) = low32_pair(&s);
    from_u32_shares(d & imm, sv & imm)
}

/// `x OR c = x XOR c XOR (x AND c)` with `c` public, so the AND is local.
fn or_imm(s: Share, imm: u32) -> Share {
    let (d, sv) = low32_pair(&s);
    from_u32_shares(d ^ imm ^ (d & imm), sv ^ (sv & imm))
}

fn bit_at(device: u32, server: u32, i: u32) -> Bit {
    Bit {
        device: ((device >> i) & 1) as u8,
        server: ((server >> i) & 1) as u8,
    }
}

fn extract_bit(s: &Share, i: u32) -> Bit {
    let (d, sv) = low32_pair(s);
    bit_at(d, sv, i)
}

fn bit_share(b: Bit) -> Share {
    from_u32_shares(u32::from(b.device & 1), u32::from(b.server & 1))
}

fn xor_bit(a: Bit, b: Bit) -> Bit {
    Bit {
        device: (a.device ^ b.device) & 1,
        server: (a.server ^ b.server) & 1,
    }
}

fn and_bits(a: Bit, b: Bit, triple: &Triple) -> Bit {
    let product = beaver(bit_share(a), bit_share(b), triple, Mul::Bitwise);
    let (d, s) = low32_pair(&product);
    Bit {
        device: (d & 1) as u8,
        server: (s & 1) as u8,
    }
}

fn or_bit(a: Bit, b: Bit, pool: &mut Pool<'_>) -> Result<Bit, StepError> {
    let triple = pool.take()?;
    let anded = and_bits(a, b, &triple);
    Ok(xor_bit(xor_bit(a, b), anded))
}

fn beaver_and(a: Share, b: Share, triple: &Triple) -> Share {
    beaver(a, b, triple, Mul::Bitwise)
}

fn broadcast(bit: Bit) -> Share {
    let d = if bit.device & 1 == 1 { 0xffff_ffff } else { 0 };
    let s = if bit.server & 1 == 1 { 0xffff_ffff } else { 0 };
    from_u32_shares(d, s)
}

fn mux(keep: Share, alt: Share, sel: Bit, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    let diff = xor_regs(keep, alt);
    let triple = pool.take()?;
    let picked = mask_low32(beaver_and(mask_low32(diff), broadcast(sel), &triple));
    Ok(xor_regs(keep, picked))
}

/// One AND per bit: `cout = ((a XOR cin) AND (b XOR cin)) XOR cin`, which is
/// the majority of `(a, b, cin)`. Thirty-two triples cover a 32-bit sum,
/// including the carry out of bit 31.
fn ripple_add(
    a: Share,
    b: Share,
    mut cin: Bit,
    pool: &mut Pool<'_>,
) -> Result<(Share, Bit), StepError> {
    pool.ensure(32)?;
    let (ad, asv) = low32_pair(&a);
    let (bd, bsv) = low32_pair(&b);
    let mut sum_d = 0u32;
    let mut sum_s = 0u32;
    for i in 0..32 {
        let ab = bit_at(ad, asv, i);
        let bb = bit_at(bd, bsv, i);
        let sum_b = xor_bit(xor_bit(ab, bb), cin);
        sum_d |= u32::from(sum_b.device) << i;
        sum_s |= u32::from(sum_b.server) << i;
        let left = xor_bit(ab, cin);
        let right = xor_bit(bb, cin);
        let triple = pool.take()?;
        let anded = and_bits(left, right, &triple);
        cin = xor_bit(anded, cin);
    }
    Ok((from_u32_shares(sum_d, sum_s), cin))
}

fn add_shares(a: Share, b: Share, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    if is_public(&a) && is_public(&b) {
        return Ok(public_u32(clear_u32(&a).wrapping_add(clear_u32(&b))));
    }
    let (sum, _) = ripple_add(
        a,
        b,
        Bit {
            device: 0,
            server: 0,
        },
        pool,
    )?;
    Ok(sum)
}

fn invert_low32(s: Share) -> Share {
    let (d, sv) = low32_pair(&s);
    from_u32_shares(d ^ 0xffff_ffff, sv)
}

/// `a - b`, and the carry out of that subtraction. Carry 1 means `a >= b`
/// unsigned (`a + ~b + 1` did not wrap).
fn sub_cout(a: Share, b: Share, pool: &mut Pool<'_>) -> Result<(Share, Bit), StepError> {
    ripple_add(
        a,
        invert_low32(b),
        Bit {
            device: 1,
            server: 0,
        },
        pool,
    )
}

fn sub_shares(a: Share, b: Share, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    if is_public(&a) && is_public(&b) {
        return Ok(public_u32(clear_u32(&a).wrapping_sub(clear_u32(&b))));
    }
    let (diff, _) = sub_cout(a, b, pool)?;
    Ok(diff)
}

fn flip_sign(s: Share) -> Share {
    let (d, sv) = low32_pair(&s);
    from_u32_shares(d ^ 0x8000_0000, sv)
}

fn slt_shares(a: Share, b: Share, signed: bool, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    if is_public(&a) && is_public(&b) {
        let av = clear_u32(&a);
        let bv = clear_u32(&b);
        // Sign-bit form: see `signed_lt` and the branch-dispatch comment.
        let lt = if signed {
            signed_lt(av, bv)
        } else {
            unsigned_lt(av, bv)
        };
        return Ok(public_u32(u32::from(lt)));
    }
    let (a, b) = if signed {
        (flip_sign(a), flip_sign(b))
    } else {
        (a, b)
    };
    let (_diff, cout) = sub_cout(a, b, pool)?;
    let lt = xor_bit(
        cout,
        Bit {
            device: 1,
            server: 0,
        },
    );
    Ok(from_u32_shares(u32::from(lt.device), u32::from(lt.server)))
}

fn and_regs(a: Share, b: Share, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    if is_public(&a) {
        return Ok(and_imm(b, clear_u32(&a)));
    }
    if is_public(&b) {
        return Ok(and_imm(a, clear_u32(&b)));
    }
    let triple = pool.take()?;
    Ok(mask_low32(beaver_and(
        mask_low32(a),
        mask_low32(b),
        &triple,
    )))
}

fn or_regs(a: Share, b: Share, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    if is_public(&a) && is_public(&b) {
        return Ok(public_u32(clear_u32(&a) | clear_u32(&b)));
    }
    if is_public(&a) {
        return Ok(or_imm(b, clear_u32(&a)));
    }
    if is_public(&b) {
        return Ok(or_imm(a, clear_u32(&b)));
    }
    // or(x, y) = xor(x, xor(y, and(x, y))). One bitwise triple.
    let both = and_regs(a, b, pool)?;
    Ok(xor_regs(a, xor_regs(b, both)))
}

/// Unsigned less-than through a named helper: inline in a branch whose other
/// arm is `signed_lt` makes hax type the comparison as `Prop` on one side and
/// `Bool` on the other, which the Lean core model refuses.
fn unsigned_lt(a: u32, b: u32) -> bool {
    a < b
}

/// Signed `u32`-encoded less-than: compare on the sign bit, then unsigned
/// order. Equivalent to `(a as i32) < (b as i32)`, which the Lean core model
/// refuses to extract (`i32` `<` is typed as `Prop` there).
fn signed_lt(a: u32, b: u32) -> bool {
    let sa = a & 0x8000_0000;
    let sb = b & 0x8000_0000;
    if sa != sb {
        sa > sb
    } else {
        a < b
    }
}

fn sra32(v: u32, sh: u32) -> u32 {
    let sh = sh & 31;
    // Arithmetic shift via the sign-bit mask, not an `i32` cast: the Lean
    // core model refuses `(v as i32) >> sh` (same skew as the compares).
    if sh == 0 {
        return v;
    }
    let mask = if v & 0x8000_0000 != 0 {
        u32::MAX << (32 - sh)
    } else {
        0
    };
    (v >> sh) | mask
}

fn apply_shift(val: Share, amount: u32, kind: ShiftKind) -> Share {
    let sh = amount & 31;
    let (d, s) = low32_pair(&val);
    let (d, s) = match kind {
        ShiftKind::Ll => (d << sh, s << sh),
        ShiftKind::Rl => (d >> sh, s >> sh),
        ShiftKind::Ra => (sra32(d, sh), sra32(s, sh)),
    };
    from_u32_shares(d, s)
}

fn shift_reg(
    val: Share,
    shamt: Share,
    kind: ShiftKind,
    pool: &mut Pool<'_>,
) -> Result<Share, StepError> {
    if is_public(&shamt) {
        return Ok(apply_shift(val, clear_u32(&shamt), kind));
    }
    barrel(val, shamt, kind, pool)
}

fn barrel(
    val: Share,
    shamt: Share,
    kind: ShiftKind,
    pool: &mut Pool<'_>,
) -> Result<Share, StepError> {
    pool.ensure(5)?;
    let mut cur = mask_low32(val);
    for stage in 0..5u32 {
        let bit = extract_bit(&shamt, stage);
        let shifted = apply_shift(cur, 1 << stage, kind);
        cur = mux(cur, shifted, bit, pool)?;
    }
    Ok(cur)
}

fn and_mask(val: Share, bit: Bit, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    let triple = pool.take()?;
    Ok(mask_low32(beaver_and(
        mask_low32(val),
        broadcast(bit),
        &triple,
    )))
}

fn mul_shares(a: Share, b: Share, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    if is_public(&a) && is_public(&b) {
        return Ok(public_u32(clear_u32(&a).wrapping_mul(clear_u32(&b))));
    }
    // 32 secret bit-selects and 32 ripple adds.
    pool.ensure(32 * 33)?;
    let mut acc = public_u32(0);
    for i in 0..32u32 {
        let partial = and_mask(apply_shift(a, i, ShiftKind::Ll), extract_bit(&b, i), pool)?;
        acc = add_shares(acc, partial, pool)?;
    }
    Ok(acc)
}

fn shl1_insert(value: Share, bit: Bit) -> Share {
    let shifted = apply_shift(value, 1, ShiftKind::Ll);
    let (d, s) = low32_pair(&shifted);
    from_u32_shares(d | u32::from(bit.device & 1), s | u32::from(bit.server & 1))
}

/// Restoring division, 32 iterations.
///
/// The remainder is allowed a 33rd bit for one cycle: after the left shift,
/// bit 31 of the previous remainder is the high bit. `R >= D` is that bit OR
/// the unsigned compare of the low half. The conditional subtract brings the
/// remainder back under `2^32`. Division by zero yields `q = 2^32-1`, `r = n`.
fn divu_secret(n: Share, d: Share, pool: &mut Pool<'_>) -> Result<(Share, Share), StepError> {
    pool.ensure(32 * 34)?;
    let mut q = public_u32(0);
    let mut rem = public_u32(0);
    for i in (0..32u32).rev() {
        let hi = extract_bit(&rem, 31);
        let lo = shl1_insert(rem, extract_bit(&n, i));
        let (diff, cout) = sub_cout(lo, d, pool)?;
        let ge = or_bit(hi, cout, pool)?;
        rem = mux(lo, diff, ge, pool)?;
        let (qd, qs) = low32_pair(&q);
        q = from_u32_shares(
            qd | (u32::from(ge.device) << i),
            qs | (u32::from(ge.server) << i),
        );
    }
    Ok((q, rem))
}

fn neg_secret(v: Share, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    let (sum, _) = ripple_add(
        invert_low32(v),
        public_u32(0),
        Bit {
            device: 1,
            server: 0,
        },
        pool,
    )?;
    Ok(sum)
}

fn cond_neg(v: Share, sign: Bit, pool: &mut Pool<'_>) -> Result<Share, StepError> {
    let neg = neg_secret(v, pool)?;
    mux(mask_low32(v), neg, sign, pool)
}

fn is_zero_word(s: Share, pool: &mut Pool<'_>) -> Result<Bit, StepError> {
    pool.ensure(31)?;
    let mut acc = extract_bit(&s, 0);
    for i in 1..32 {
        acc = or_bit(acc, extract_bit(&s, i), pool)?;
    }
    Ok(xor_bit(
        acc,
        Bit {
            device: 1,
            server: 0,
        },
    ))
}

fn div_signed_secret(
    a: Share,
    b: Share,
    rem: bool,
    pool: &mut Pool<'_>,
) -> Result<Share, StepError> {
    // abs 33, abs 33, zero 31, divu 1088, cond_neg 33, cond_neg 33, mux, mux.
    pool.ensure(1253)?;
    let sign_a = extract_bit(&a, 31);
    let sign_b = extract_bit(&b, 31);
    let ua = cond_neg(a, sign_a, pool)?;
    let ub = cond_neg(b, sign_b, pool)?;
    let zero = is_zero_word(b, pool)?;
    let (uq, ur) = divu_secret(ua, ub, pool)?;
    let q = cond_neg(uq, xor_bit(sign_a, sign_b), pool)?;
    let r = cond_neg(ur, sign_a, pool)?;
    let q = mux(q, public_u32(u32::MAX), zero, pool)?;
    let r = mux(r, mask_low32(a), zero, pool)?;
    Ok(if rem { r } else { q })
}

fn div_clear(a: u32, b: u32, signed: bool, rem: bool) -> u32 {
    if !signed {
        if b == 0 {
            return if rem { a } else { u32::MAX };
        }
        return if rem { a % b } else { a / b };
    }
    if b == 0 {
        return if rem { a } else { u32::MAX };
    }
    // RISC-V semantics: division of INT_MIN by -1 overflows to INT_MIN, and
    // division by zero returns -1 (no trap). Magnitude form, `u32` only:
    // the Lean core model has no wrapping_div / wrapping_rem and types `i32`
    // comparisons as Prop, so neither extracts.
    let na = a & 0x8000_0000 != 0;
    let nb = b & 0x8000_0000 != 0;
    let mag_a = if na { a.wrapping_neg() } else { a };
    let mag_b = if nb { b.wrapping_neg() } else { b };
    if rem {
        let r = mag_a % mag_b;
        if na {
            r.wrapping_neg()
        } else {
            r
        }
    } else {
        let q = mag_a / mag_b;
        if na != nb {
            q.wrapping_neg()
        } else {
            q
        }
    }
}

fn div_shares(
    a: Share,
    b: Share,
    signed: bool,
    rem: bool,
    pool: &mut Pool<'_>,
) -> Result<Share, StepError> {
    if is_public(&a) && is_public(&b) {
        return Ok(public_u32(div_clear(
            clear_u32(&a),
            clear_u32(&b),
            signed,
            rem,
        )));
    }
    if signed {
        div_signed_secret(a, b, rem, pool)
    } else {
        let (q, r) = divu_secret(a, b, pool)?;
        Ok(if rem { r } else { q })
    }
}

/// Host stand-in for the guest image pin.
///
/// Protocol.sol pins the guest image with keccak. This mixer is not
/// keccak and is not a cryptographic hash. It only gives the host baseline a
/// stable 32-byte fingerprint so [`accept_image`] can refuse a flipped byte.
pub fn image_pin(image: &[u8]) -> [u8; 32] {
    let mut x: u128 = 0x6A09_E667_F3BC_C908 ^ (image.len() as u128) << 64;
    let mut y: u128 = 0xBB67_AE85_84CA_A73B;
    for (i, &byte) in image.iter().enumerate() {
        x ^= u128::from(byte) << ((i % 16) * 8);
        x ^= x << 7;
        x ^= x >> 9;
        x ^= x << 8;
        x = x.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i as u128).wrapping_add(1);
        y ^= x.rotate_left(17);
        y = y.wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ 0xA5A5_A5A5_A5A5_A5A5;
    }
    x ^= y.rotate_left(3);
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&x.to_le_bytes());
    out[16..].copy_from_slice(&y.to_le_bytes());
    out
}

/// True when `pin` is [`image_pin`] of `image`.
pub fn accept_image(image: &[u8], pin: [u8; 32]) -> bool {
    image_pin(image) == pin
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{and as word_and, model_matches_evm, share_from_clear};

    fn word(v: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[28..32].copy_from_slice(&v.to_be_bytes());
        out
    }

    fn enc_r(funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
        (funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
    }

    fn enc_i(imm: i32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
        let imm = (imm as u32) & 0xfff;
        (imm << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
    }

    fn enc_s(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
        let imm = (imm as u32) & 0xfff;
        let hi = (imm >> 5) & 0x7f;
        let lo = imm & 0x1f;
        (hi << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (lo << 7) | 0x23
    }

    fn enc_b(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
        let imm = imm as u32;
        let b12 = (imm >> 12) & 1;
        let b10_5 = (imm >> 5) & 0x3f;
        let b4_1 = (imm >> 1) & 0xf;
        let b11 = (imm >> 11) & 1;
        (b12 << 31)
            | (b10_5 << 25)
            | (rs2 << 20)
            | (rs1 << 15)
            | (funct3 << 12)
            | (b4_1 << 8)
            | (b11 << 7)
            | 0x63
    }

    fn enc_u(imm20: u32, rd: u32, opcode: u32) -> u32 {
        (imm20 << 12) | (rd << 7) | opcode
    }

    fn enc_j(imm: i32, rd: u32) -> u32 {
        let imm = imm as u32;
        let b20 = (imm >> 20) & 1;
        let b10_1 = (imm >> 1) & 0x3ff;
        let b11 = (imm >> 11) & 1;
        let b19_12 = (imm >> 12) & 0xff;
        (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | 0x6f
    }

    fn addi(rd: u32, rs1: u32, imm: i32) -> u32 {
        enc_i(imm, rs1, 0, rd, 0x13)
    }
    fn add(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0, rs2, rs1, 0, rd, 0x33)
    }
    fn sub(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0x20, rs2, rs1, 0, rd, 0x33)
    }
    fn xor(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0, rs2, rs1, 0x4, rd, 0x33)
    }
    fn and(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0, rs2, rs1, 0x7, rd, 0x33)
    }
    fn or(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0, rs2, rs1, 0x6, rd, 0x33)
    }
    fn mul(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0x01, rs2, rs1, 0, rd, 0x33)
    }
    fn div(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0x01, rs2, rs1, 0x4, rd, 0x33)
    }
    fn divu(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0x01, rs2, rs1, 0x5, rd, 0x33)
    }
    fn rem(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0x01, rs2, rs1, 0x6, rd, 0x33)
    }
    fn remu(rd: u32, rs1: u32, rs2: u32) -> u32 {
        enc_r(0x01, rs2, rs1, 0x7, rd, 0x33)
    }
    fn beq(rs1: u32, rs2: u32, imm: i32) -> u32 {
        enc_b(imm, rs2, rs1, 0)
    }
    fn sw(rs2: u32, imm: i32, rs1: u32) -> u32 {
        enc_s(imm, rs2, rs1, 0b010)
    }
    fn lw(rd: u32, imm: i32, rs1: u32) -> u32 {
        enc_i(imm, rs1, 0b010, rd, 0x03)
    }

    fn assert_reg(g: &RvGuest, idx: usize, v: u32) {
        assert_eq!(open(g.regs[idx]), word(v), "x{idx}");
    }

    fn pattern(seed: u8) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut x = u128::from(seed) | (u128::from(seed) << 40) | 0xA5A5_0000;
        for i in 0..out.len() {
            x = x.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i as u128 + 1);
            out[i] = x.to_le_bytes()[0];
        }
        out
    }

    fn crafted_triple(n: u8) -> Triple {
        let a_clear = pattern(n.wrapping_mul(3).wrapping_add(1));
        let b_clear = pattern(n.wrapping_mul(5).wrapping_add(7));
        let c_clear = word_and(a_clear, b_clear);
        Triple {
            a: share_from_clear(a_clear, pattern(n.wrapping_add(9))),
            b: share_from_clear(b_clear, pattern(n.wrapping_add(11))),
            c: share_from_clear(c_clear, pattern(n.wrapping_add(13))),
        }
    }

    fn pool(n: usize) -> Vec<Triple> {
        (0..n).map(|i| crafted_triple(i as u8)).collect()
    }

    fn secret(v: u32, mask: u32) -> Share {
        share_from_clear(word(v), word(mask))
    }

    #[test]
    fn immediates_round_trip() {
        assert_eq!(imm_i(enc_i(-1, 0, 0, 0, 0x13)), -1);
        assert_eq!(imm_i(enc_i(5, 0, 0, 1, 0x13)), 5);
        assert_eq!(imm_s(enc_s(-4, 2, 1, 2)), -4);
        assert_eq!(imm_b(enc_b(8, 2, 1, 0)), 8);
        assert_eq!(imm_b(enc_b(-8, 2, 1, 0)), -8);
        assert_eq!(imm_j(enc_j(16, 1)), 16);
        assert_eq!(imm_j(enc_j(-12, 1)), -12);
    }

    #[test]
    fn arithmetic_shift_is_xor_linear() {
        let samples = [
            0u32,
            1,
            0x8000_0000,
            0xffff_ffff,
            0x4000_0000,
            0x1234_5678,
            0x89ab_cdef,
        ];
        for &a in &samples {
            for &b in &samples {
                for sh in [0u32, 1, 4, 7, 31] {
                    assert_eq!(sra32(a ^ b, sh), sra32(a, sh) ^ sra32(b, sh));
                    assert_eq!((a ^ b) << sh, (a << sh) ^ (b << sh));
                    assert_eq!((a ^ b) >> sh, (a >> sh) ^ (b >> sh));
                }
            }
        }
    }

    #[test]
    fn addi_add_opens_to_twelve_and_x0_stays_zero() {
        let mut g = RvGuest::new();
        let prog = [addi(1, 0, 5), addi(2, 0, 7), add(3, 1, 2), add(0, 1, 2)];
        let mut triples: &[Triple] = &[];
        g.run(&prog, &mut triples).unwrap();
        assert_reg(&g, 1, 5);
        assert_reg(&g, 2, 7);
        assert_reg(&g, 3, 12);
        assert_eq!(open(g.regs[0]), [0u8; 32]);
        assert_eq!(g.pc, 16);
        assert_eq!(model_matches_evm("add"), None);
    }

    #[test]
    fn xor_and_and_uses_one_crafted_bitwise_triple() {
        let mut g = RvGuest::new();
        g.regs[1] = secret(0x0f0f_00f0, 0x1111_2222);
        g.regs[2] = secret(0xf0f0_0f0f, 0x3333_4444);
        let mut empty: &[Triple] = &[];
        g.step(xor(3, 1, 2), &mut empty).unwrap();
        assert_reg(&g, 3, 0x0f0f_00f0 ^ 0xf0f0_0f0f);

        let triples = [crafted_triple(1)];
        let mut slice: &[Triple] = &triples;
        g.step(and(4, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 4, 0x0f0f_00f0 & 0xf0f0_0f0f);
        assert!(slice.is_empty());
        g.step(xor(0, 1, 2), &mut empty).unwrap();
        assert_eq!(open(g.regs[0]), [0u8; 32]);

        let mut short: &[Triple] = &[];
        let err = g.step(and(5, 1, 2), &mut short);
        assert_eq!(err, Err(StepError::ShortTriples));
        assert_eq!(open(g.regs[5]), [0u8; 32]);
    }

    #[test]
    fn beq_skips_an_add() {
        let mut g = RvGuest::new();
        let prog = [
            addi(1, 0, 5),
            addi(2, 0, 5),
            beq(1, 2, 8),
            addi(3, 0, 99),
            addi(4, 0, 1),
        ];
        let mut triples: &[Triple] = &[];
        g.run(&prog, &mut triples).unwrap();
        assert_reg(&g, 3, 0);
        assert_reg(&g, 4, 1);

        let mut g = RvGuest::new();
        let prog = [addi(1, 0, 5), addi(2, 0, 6), beq(1, 2, 8), addi(3, 0, 99)];
        g.run(&prog, &mut triples).unwrap();
        assert_reg(&g, 3, 99);
    }

    #[test]
    fn signed_branch_compares_rs1_against_rs2() {
        for (a, b, blt_taken, bge_taken) in [
            (u32::MAX, 0, true, false),
            (0, u32::MAX, false, true),
            (u32::MAX, u32::MAX, false, true),
            (0x8000_0000, 0x7fff_ffff, true, false),
        ] {
            for (funct3, taken) in [(4, blt_taken), (5, bge_taken)] {
                let mut g = RvGuest::new();
                g.regs[1] = secret(a, 0x1234_5678);
                g.regs[2] = secret(b, 0x8765_4321);
                g.step(enc_b(8, 2, 1, funct3), &mut &[][..]).unwrap();
                assert_eq!(
                    g.pc,
                    if taken { 8 } else { 4 },
                    "funct3={funct3}, a={a:#x}, b={b:#x}"
                );
            }
        }
    }

    #[test]
    fn sw_lw_round_trip_through_floram() {
        let mut g = RvGuest::new();
        let prog = [addi(1, 0, 3), addi(2, 0, 0x135), sw(2, 0, 1), lw(3, 0, 1)];
        let mut triples: &[Triple] = &[];
        g.run(&prog, &mut triples).unwrap();
        assert_eq!(g.ram.opened_word(3), [0u8; 32]);
        assert_reg(&g, 3, 0x135);
        let (s0, s1) = ([0x11u8; 16], [0x22u8; 16]);
        g.ram.refresh(s0, s1);
        assert_eq!(g.ram.opened_word(3), word(0x135));
        g.step(lw(4, 0, 1), &mut triples).unwrap();
        assert_reg(&g, 4, 0x135);

        let mut g = RvGuest::new();
        let mut mask = word(0xaa);
        mask[0] = 0x5a;
        g.regs[1] = public_u32(4);
        g.regs[2] = share_from_clear(word(0x135), mask);
        g.step(sw(2, 0, 1), &mut triples).unwrap();
        g.step(lw(3, 0, 1), &mut triples).unwrap();
        assert_reg(&g, 3, 0x135);
        assert_eq!(g.regs[3].device[0], 0);
        assert_eq!(g.regs[3].server[0], 0);
    }

    #[test]
    fn bad_image_pin_is_refused() {
        let prog = [addi(1, 0, 5), addi(2, 0, 7), add(3, 1, 2)];
        let mut image = Vec::new();
        for inst in prog {
            image.extend_from_slice(&inst.to_le_bytes());
        }
        let pin = image_pin(&image);
        assert!(accept_image(&image, pin));
        let mut flipped = image.clone();
        flipped[0] ^= 0x01;
        assert!(!accept_image(&flipped, pin));
        assert_ne!(image_pin(&flipped), pin);
        assert_eq!(model_matches_evm("pin"), None);
    }

    #[test]
    fn mul_six_times_seven_is_forty_two() {
        let mut g = RvGuest::new();
        let prog = [addi(1, 0, 6), addi(2, 0, 7), mul(3, 1, 2)];
        let mut triples: &[Triple] = &[];
        g.run(&prog, &mut triples).unwrap();
        assert_reg(&g, 3, 42);
        assert_eq!(model_matches_evm("mul"), None);
    }

    #[test]
    fn secret_add_sub_slt_and_short_slice() {
        let mut g = RvGuest::new();
        g.regs[1] = secret(0x00ff_ffff, 0x0101_0101);
        g.regs[2] = secret(2, 0x0202_0202);
        let mut short = pool(10);
        let mut slice: &[Triple] = &short;
        assert_eq!(
            g.step(add(3, 1, 2), &mut slice),
            Err(StepError::ShortTriples)
        );
        assert_eq!(open(g.regs[3]), [0u8; 32]);
        assert_eq!(g.pc, 0);

        short = pool(256);
        slice = &short;
        let before = slice.len();
        g.step(add(3, 1, 2), &mut slice).unwrap();
        assert_eq!(before - slice.len(), 32);
        assert_reg(&g, 3, 0x0100_0001);
        g.step(sub(4, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 4, 0x00ff_fffd);

        g.regs[5] = secret(3, 0x1111);
        g.regs[6] = secret(5, 0x2222);
        g.step(enc_r(0, 6, 5, 0x2, 7, 0x33), &mut slice).unwrap();
        assert_reg(&g, 7, 1);
        g.step(enc_r(0, 5, 6, 0x2, 8, 0x33), &mut slice).unwrap();
        assert_reg(&g, 8, 0);
        g.regs[5] = secret(0xffff_ffff, 0x55);
        g.regs[6] = secret(1, 0x66);
        g.step(enc_r(0, 6, 5, 0x2, 9, 0x33), &mut slice).unwrap();
        assert_reg(&g, 9, 1);
        g.step(enc_r(0, 6, 5, 0x3, 10, 0x33), &mut slice).unwrap();
        assert_reg(&g, 10, 0);
    }

    #[test]
    fn secret_mul_and_public_edges() {
        let mut g = RvGuest::new();
        g.regs[1] = secret(6, 0x0a0a_0a0a);
        g.regs[2] = secret(7, 0x0505_0505);
        let store = pool(2500);
        let mut slice: &[Triple] = &store;
        let before = slice.len();
        g.step(mul(3, 1, 2), &mut slice).unwrap();
        assert_eq!(before - slice.len(), 32 * 33);
        assert_reg(&g, 3, 42);
        g.regs[1] = secret(0xffff_fffd, 0x1234_5678);
        g.regs[2] = secret(0xffff_fffc, 0x1111_1111);
        g.step(mul(4, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 4, 12);
    }

    #[test]
    fn div_and_rem_public_and_secret() {
        let mut g = RvGuest::new();
        let mut triples: &[Triple] = &[];
        g.regs[1] = public_u32(20);
        g.regs[2] = public_u32(3);
        g.step(div(3, 1, 2), &mut triples).unwrap();
        g.step(rem(4, 1, 2), &mut triples).unwrap();
        assert_reg(&g, 3, 6);
        assert_reg(&g, 4, 2);
        g.regs[1] = public_u32((-20i32) as u32);
        g.step(div(5, 1, 2), &mut triples).unwrap();
        g.step(rem(6, 1, 2), &mut triples).unwrap();
        assert_reg(&g, 5, (-6i32) as u32);
        assert_reg(&g, 6, (-2i32) as u32);
        g.regs[2] = public_u32(0);
        g.regs[1] = public_u32(7);
        g.step(div(3, 1, 2), &mut triples).unwrap();
        g.step(rem(4, 1, 2), &mut triples).unwrap();
        assert_reg(&g, 3, 0xffff_ffff);
        assert_reg(&g, 4, 7);
        g.step(divu(3, 1, 2), &mut triples).unwrap();
        g.step(remu(4, 1, 2), &mut triples).unwrap();
        assert_reg(&g, 3, 0xffff_ffff);
        assert_reg(&g, 4, 7);
        g.regs[1] = public_u32(i32::MIN as u32);
        g.regs[2] = public_u32((-1i32) as u32);
        g.step(div(3, 1, 2), &mut triples).unwrap();
        g.step(rem(4, 1, 2), &mut triples).unwrap();
        assert_reg(&g, 3, i32::MIN as u32);
        assert_reg(&g, 4, 0);

        let store = pool(8000);
        let mut slice: &[Triple] = &store;
        g.regs[1] = secret(20, 0x1111_0001);
        g.regs[2] = secret(3, 0x2222_0002);
        let before = slice.len();
        g.step(divu(7, 1, 2), &mut slice).unwrap();
        assert_eq!(before - slice.len(), 32 * 34);
        g.step(remu(8, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 7, 6);
        assert_reg(&g, 8, 2);
        g.regs[1] = secret(0xffff_ffff, 0x0101_0101);
        g.regs[2] = secret(0x8000_0001, 0x0202_0202);
        g.step(divu(9, 1, 2), &mut slice).unwrap();
        g.step(remu(10, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 9, 1);
        assert_reg(&g, 10, 0x7fff_fffe);
        g.regs[1] = secret((-7i32) as u32, 0x3333_0003);
        g.regs[2] = secret(2, 0x4444_0004);
        let before = slice.len();
        g.step(div(11, 1, 2), &mut slice).unwrap();
        assert_eq!(before - slice.len(), 1253);
        g.step(rem(12, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 11, (-3i32) as u32);
        assert_reg(&g, 12, (-1i32) as u32);
    }

    #[test]
    fn shifts_lui_jal_and_unknown_opcode() {
        let mut g = RvGuest::new();
        let mut triples: &[Triple] = &[];
        g.step(addi(1, 0, 5), &mut triples).unwrap();
        g.step(enc_i(1, 1, 0x1, 2, 0x13), &mut triples).unwrap(); // slli x2, x1, 1
        assert_reg(&g, 2, 10);
        g.step(addi(3, 0, -4), &mut triples).unwrap();
        g.step(enc_i(1, 3, 0x5, 4, 0x13) | (0x20 << 25), &mut triples)
            .unwrap();
        assert_reg(&g, 4, (-2i32) as u32);
        g.step(enc_i(1, 3, 0x5, 5, 0x13), &mut triples).unwrap();
        assert_reg(&g, 5, 0x7fff_fffe);

        g.pc = 0;
        g.step(enc_u(1, 1, 0x37), &mut triples).unwrap();
        assert_reg(&g, 1, 0x1000);
        g.step(enc_u(1, 2, 0x17), &mut triples).unwrap();
        assert_reg(&g, 2, 4 + 0x1000);

        let mut g = RvGuest::new();
        let prog = [enc_j(8, 1), addi(2, 0, 1), addi(3, 0, 2)];
        g.run(&prog, &mut triples).unwrap();
        assert_reg(&g, 1, 4);
        assert_reg(&g, 2, 0);
        assert_reg(&g, 3, 2);

        let mut g = RvGuest::new();
        let prog = [
            addi(1, 0, 16),
            enc_i(1, 1, 0, 2, 0x67),
            addi(3, 0, 99),
            addi(3, 0, 98),
            addi(4, 0, 7),
        ];
        g.run(&prog, &mut triples).unwrap();
        assert_reg(&g, 2, 8);
        assert_reg(&g, 3, 0);
        assert_reg(&g, 4, 7);

        let mut g = RvGuest::new();
        g.regs[1] = public_u32(9);
        let before = g.regs;
        let err = g.step(0, &mut triples);
        assert_eq!(err, Err(StepError::UnknownOpcode));
        assert_eq!(g.pc, 0);
        assert_eq!(g.regs, before);
        g.regs[1] = secret(3, 1);
        assert_eq!(
            g.step(lw(2, 0, 1), &mut triples),
            Err(StepError::SecretAddress)
        );
        assert_eq!(g.pc, 0);
    }

    #[test]
    fn or_and_shift_of_secrets() {
        let mut g = RvGuest::new();
        g.regs[1] = secret(0b1100, 0x0f);
        g.regs[2] = secret(0b1010, 0x33);
        let store = pool(8);
        let mut slice: &[Triple] = &store;
        g.step(or(3, 1, 2), &mut slice).unwrap();
        assert_reg(&g, 3, 0b1110);
        g.regs[4] = secret(0b1011_0001, 0x55aa_0001);
        g.step(enc_r(0, 0, 4, 0x1, 5, 0x33), &mut slice).unwrap();
        // rs2 is x0, public shift by 0.
        assert_reg(&g, 5, 0b1011_0001);
        g.regs[6] = secret(3, 0x10);
        g.step(enc_r(0, 6, 4, 0x1, 7, 0x33), &mut slice).unwrap();
        assert_reg(&g, 7, 0b1011_0001 << 3);
    }
}

#[cfg(test)]
impl core::fmt::Debug for StepError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("StepError(..)")
    }
}

#[cfg(test)]
impl core::fmt::Debug for Share {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Share(..)")
    }
}
