//! Pointer-free opcode step.
//!
//! Work in progress. This is the baseline a later Hax extraction can target:
//! byte arrays and `usize` indexes, no raw pointers, no `extern` function
//! pointers. It is not a model of `crates/evm-fw/asm/evm.S`.
//!
//! [`model_matches_thumb`] stays `None` until a published Thumb or EVM model
//! is adopted. Do not grow a private semantics here to fill that gap.

#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::vec::Vec;

/// Interpreter status for this baseline. `Pending` is the yield the assembly
/// does not implement yet. `Halted` uses the same small codes as `limits.rs`
/// where the step actually produces them.
///
/// No `Debug` derive: the extraction is a verified-semantics target, and the
/// generated `fmt` axiom does not typecheck against the Aeneas Lean backend's
/// `core.fmt.Debug` (hax 0.5 skew). Host-side tests use their own printer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Running,
    Stop,
    Invalid,
    Underflow,
    OutOfGas,
    Pending,
}

/// Pointer-free interpreter state. No `Debug` derive, for the same reason as
/// [`Status`].
#[derive(Clone, PartialEq, Eq)]
pub struct Machine {
    pub code: Vec<u8>,
    pub pc: usize,
    pub stack: Vec<[u8; 32]>,
    pub status: Status,
}

impl Machine {
    pub fn new(code: Vec<u8>) -> Self {
        Self {
            code,
            pc: 0,
            stack: Vec::new(),
            status: Status::Running,
        }
    }
}

/// Memory-aware frame for host-backed opcodes. Keeping this separate from
/// [`Machine`] preserves the existing pointer-free opcode proofs while giving
/// memory and gas an explicit reference semantics.
#[derive(Clone, PartialEq, Eq)]
pub struct MemoryMachine {
    pub machine: Machine,
    pub memory: Vec<u8>,
    pub gas: u64,
}

impl MemoryMachine {
    pub fn new(code: Vec<u8>, gas: u64) -> Self {
        Self {
            machine: Machine::new(code),
            memory: Vec::new(),
            gas,
        }
    }
}

pub fn word_u8(b: u8) -> [u8; 32] {
    // Spell out the big-endian encoding so Hax extracts a pure array value,
    // not the standard library's clone-and-iterate model for array repeat.
    #[rustfmt::skip]
    let word = [
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, b,
    ];
    word
}

/// Big-endian 32-bit word. Matches the firmware's `evm_push_u32`.
pub fn word_u32(v: u32) -> [u8; 32] {
    let mut out = word_u8(0);
    out[28] = (v >> 24) as u8;
    out[29] = (v >> 16) as u8;
    out[30] = (v >> 8) as u8;
    out[31] = v as u8;
    out
}

/// One ADD limb. The caller supplies the carry from the preceding limb.
fn add_digit(a: u8, b: u8, carry: u16) -> (u8, u16) {
    let sum = a as u16 + b as u16 + carry;
    (sum as u8, sum >> 8)
}

pub fn wrapping_add(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = word_u8(0);
    let mut carry = 0u16;
    for i in (0..32).rev() {
        (out[i], carry) = add_digit(a[i], b[i], carry);
    }
    out
}

pub fn wrapping_sub(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut borrow = 0i16;
    for i in (0..32).rev() {
        let diff = a[i] as i16 - b[i] as i16 - borrow;
        if diff < 0 {
            out[i] = (diff + 256) as u8;
            borrow = 1;
        } else {
            out[i] = diff as u8;
            borrow = 0;
        }
    }
    out
}

/// Schoolbook product, low 256 bits. Public EVM `MUL`, not a field multiply.
pub fn wrapping_mul(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut acc = [0u8; 64];
    for i in (0..32).rev() {
        let mut carry = 0u32;
        for j in (0..32).rev() {
            let k = i + j + 1;
            let prod = acc[k] as u32 + a[i] as u32 * b[j] as u32 + carry;
            acc[k] = prod as u8;
            carry = prod >> 8;
        }
        let mut k = i;
        while carry > 0 {
            let prod = acc[k] as u32 + carry;
            acc[k] = prod as u8;
            carry = prod >> 8;
            if k == 0 {
                break;
            }
            k -= 1;
        }
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&acc[32..64]);
    out
}

pub fn xor_word(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

pub fn and_word(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] & b[i];
    }
    out
}

pub fn or_word(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] | b[i];
    }
    out
}

/// Unsigned less-than on two words, big-endian byte comparison.
pub fn words_lt(a: [u8; 32], b: [u8; 32]) -> bool {
    for i in 0..32 {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    false
}

/// SIGNEXTEND: extend the sign bit of the low `b + 1` bytes through the high bytes.
pub fn signextend_word(b: [u8; 32], x: [u8; 32]) -> [u8; 32] {
    let mut high = 0u8;
    for i in 0..31 {
        high |= b[i];
    }
    if high != 0 || b[31] >= 31 {
        return x;
    }
    let k = 31usize - b[31] as usize;
    let fill: u8 = if x[k] >= 128 { 0xff } else { 0 };
    let mut out = x;
    for i in 0..32 {
        if i < k {
            out[i] = fill;
        }
    }
    out
}

/// Signed less-than: compare sign bits first, otherwise unsigned.
pub fn words_slt(a: [u8; 32], b: [u8; 32]) -> bool {
    let sa = a[0] >> 7;
    let sb = b[0] >> 7;
    if sa != sb {
        sa != 0
    } else {
        words_lt(a, b)
    }
}

/// Compare two words byte-wise, most significant first.
pub fn words_equal(a: [u8; 32], b: [u8; 32]) -> bool {
    for i in 0..32 {
        if a[i] != b[i] {
            return false;
        }
    }
    true
}

/// ISZERO: one when all bytes are zero.
pub fn word_iszero(a: [u8; 32]) -> bool {
    for i in 0..32 {
        if a[i] != 0 {
            return false;
        }
    }
    true
}

#[rustfmt::skip]
const ONES: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
];

fn pop(m: &mut Machine) -> Result<[u8; 32], Status> {
    m.stack.pop().ok_or(Status::Underflow)
}

fn push(m: &mut Machine, w: [u8; 32]) {
    m.stack.push(w);
}

/// One opcode. Host opcodes that need the firmware return [`Status::Pending`]
/// and leave `pc` on that opcode.
pub fn step(m: &mut Machine) -> Status {
    if m.status != Status::Running {
        return m.status;
    }
    if m.pc >= m.code.len() {
        m.status = Status::Stop;
        return m.status;
    }
    let op = m.code[m.pc];
    match op {
        0x00 => {
            m.status = Status::Stop;
        }
        0x01 => match (pop(m), pop(m)) {
            (Ok(top), Ok(second)) => {
                push(m, wrapping_add(second, top));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x02 => match (pop(m), pop(m)) {
            (Ok(top), Ok(second)) => {
                push(m, wrapping_mul(second, top));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x03 => match (pop(m), pop(m)) {
            (Ok(top), Ok(second)) => {
                push(m, wrapping_sub(top, second));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x10 => match (pop(m), pop(m)) {
            (Ok(a), Ok(b)) => {
                push(m, word_u8(if words_lt(a, b) { 1 } else { 0 }));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x11 => match (pop(m), pop(m)) {
            (Ok(a), Ok(b)) => {
                push(m, word_u8(if words_lt(b, a) { 1 } else { 0 }));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x0b => match (pop(m), pop(m)) {
            (Ok(b), Ok(x)) => {
                push(m, signextend_word(b, x));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x12 => match (pop(m), pop(m)) {
            (Ok(a), Ok(b)) => {
                push(m, word_u8(if words_slt(a, b) { 1 } else { 0 }));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x13 => match (pop(m), pop(m)) {
            (Ok(a), Ok(b)) => {
                push(m, word_u8(if words_slt(b, a) { 1 } else { 0 }));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x16 => match (pop(m), pop(m)) {
            (Ok(b), Ok(a)) => {
                push(m, and_word(b, a));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x17 => match (pop(m), pop(m)) {
            (Ok(b), Ok(a)) => {
                push(m, or_word(b, a));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x18 => match (pop(m), pop(m)) {
            (Ok(top), Ok(second)) => {
                push(m, xor_word(second, top));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x19 => match pop(m) {
            Ok(a) => {
                push(m, xor_word(a, ONES));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x1a => match (pop(m), pop(m)) {
            (Ok(index), Ok(word)) => {
                push(m, byte_word(index, word));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x14 => match (pop(m), pop(m)) {
            (Ok(a), Ok(b)) => {
                push(m, word_u8(if words_equal(b, a) { 1 } else { 0 }));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x15 => match pop(m) {
            Ok(a) => {
                push(m, word_u8(if word_iszero(a) { 1 } else { 0 }));
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x50 => match pop(m) {
            Ok(_) => {
                m.pc += 1;
            }
            _ => m.status = Status::Underflow,
        },
        0x54 => {
            m.status = Status::Pending;
        }
        0x21 => {
            // The host supplies the permuted state to `step_f1600`.
            m.status = Status::Pending;
        }
        0x56 => match pop(m) {
            Ok(dest) => {
                if let Some(at) = dest_index(&dest) {
                    if is_jumpdest(&m.code, at) {
                        m.pc = at;
                    } else {
                        m.status = Status::Invalid;
                    }
                } else {
                    m.status = Status::Invalid;
                }
            }
            _ => m.status = Status::Underflow,
        },
        0x57 => match (pop(m), pop(m)) {
            (Ok(dest), Ok(cond)) => {
                let nonzero = cond.iter().any(|b| *b != 0);
                if !nonzero {
                    m.pc += 1;
                } else if let Some(at) = dest_index(&dest) {
                    if is_jumpdest(&m.code, at) {
                        m.pc = at;
                    } else {
                        m.status = Status::Invalid;
                    }
                } else {
                    m.status = Status::Invalid;
                }
            }
            _ => m.status = Status::Underflow,
        },
        0x5b => {
            m.pc += 1;
        }
        0x80..=0x8f => {
            dup(m, op);
        }
        0x90..=0x9f => {
            swap(m, op);
        }
        0x58 => {
            push(m, word_u32(m.pc as u32));
            m.pc += 1;
        }
        0x38 => {
            push(m, word_u32(m.code.len() as u32));
            m.pc += 1;
        }
        0x5f => {
            push(m, word_u8(0));
            m.pc += 1;
        }
        0x60 => {
            if m.pc + 1 >= m.code.len() {
                m.status = Status::Invalid;
            } else {
                push(m, word_u8(m.code[m.pc + 1]));
                m.pc += 2;
            }
        }
        0x61..=0x7f => {
            push_immediate(m, op);
        }
        _ => m.status = Status::Invalid,
    }
    m.status
}

/// PUSH2..PUSH32: push the `n = op - 0x5f` immediate bytes, big-endian and
/// right-aligned in the word, as the firmware's `op_push` loop writes them into
/// `scratch + 32 - n`. A missing immediate is `Invalid`, matching the firmware's
/// status 2 (the model instead pads with zero, so truncation is an intentional
/// mismatch).
fn push_immediate(m: &mut Machine, op: u8) {
    let n = (op - 0x5f) as usize;
    if m.pc + n >= m.code.len() {
        m.status = Status::Invalid;
    } else {
        let mut word = word_u8(0);
        let mut i = 0;
        while i < n {
            word[32 - n + i] = m.code[m.pc + 1 + i];
            i += 1;
        }
        push(m, word);
        m.pc += n + 1;
    }
}

/// DUP1..DUP16: duplicate the n-th stack word, n = op - 0x7f.
fn dup(m: &mut Machine, op: u8) {
    let n = (op - 0x7f) as usize;
    let len = m.stack.len();
    if len < n {
        m.status = Status::Underflow;
    } else {
        let w = m.stack[len - n];
        push(m, w);
        m.pc += 1;
    }
}

/// SWAP1..SWAP16: exchange the top with the (n+1)-th word, n = op - 0x8f.
fn swap(m: &mut Machine, op: u8) {
    let n = (op - 0x8f) as usize;
    let len = m.stack.len();
    if len < n + 1 {
        m.status = Status::Underflow;
    } else {
        let top = m.stack[len - 1];
        let other = m.stack[len - 1 - n];
        m.stack[len - 1] = other;
        m.stack[len - 1 - n] = top;
        m.pc += 1;
    }
}

fn dest_index(word: &[u8; 32]) -> Option<usize> {
    if word[..28].iter().any(|b| *b != 0) {
        return None;
    }
    Some(u32::from_be_bytes([word[28], word[29], word[30], word[31]]) as usize)
}

fn memory_cost(words: u64) -> Option<u64> {
    let quadratic = words.checked_mul(words)? / 512;
    words.checked_mul(3)?.checked_add(quadratic)
}

/// Exact expansion cost when `current` and the rounded `end` are word-aligned.
fn memory_expansion_cost(current: usize, end: usize) -> Option<u64> {
    if end <= current {
        return Some(0);
    }
    let current_cost = memory_cost((current as u64) / 32)?;
    let end_cost = memory_cost((end as u64) / 32)?;
    end_cost.checked_sub(current_cost)
}

/// Checked F1600 layout and charging. Returns the word-rounded end and the
/// post-charge gas, or `None` when the bounded reference cannot pay for it.
fn f1600_prepare(offset: usize, current: usize, gas: u64) -> Option<(usize, u64)> {
    let end = offset.checked_add(200)?;
    let rounded = end.checked_add(31)?;
    let rounded = (rounded / 32).checked_mul(32)?;
    let expansion = memory_expansion_cost(current, rounded)?;
    let cost = 60u64.checked_add(expansion)?;
    if gas < cost {
        return None;
    }
    let gas = gas.checked_sub(cost)?;
    Some((rounded, gas))
}

fn memory_fail(m: &mut MemoryMachine, status: Status) -> Status {
    // Every exceptional EVM halt consumes the remaining gas.
    m.gas = 0;
    m.machine.status = status;
    status
}

/// Execute the memory/gas portion of KECCAKF1600 after the host callback.
/// `permuted` is the host's 200-byte result for the state read at `offset`.
/// Keeping that result explicit makes the host permutation a stated proof
/// hypothesis rather than an unmodelled side effect.
pub fn step_f1600(m: &mut MemoryMachine, permuted: [u8; 200]) -> Status {
    if m.machine.status != Status::Running {
        return m.machine.status;
    }
    if m.machine.pc >= m.machine.code.len() {
        m.machine.status = Status::Stop;
        return m.machine.status;
    }
    if m.machine.code[m.machine.pc] != 0x21 {
        return memory_fail(m, Status::Invalid);
    }
    let word = match pop(&mut m.machine) {
        Ok(word) => word,
        Err(status) => return memory_fail(m, status),
    };
    let offset = match dest_index(&word) {
        Some(offset) => offset,
        None => return memory_fail(m, Status::Invalid),
    };
    let (rounded, gas) = match f1600_prepare(offset, m.memory.len(), m.gas) {
        Some(prepared) => prepared,
        None => return memory_fail(m, Status::OutOfGas),
    };
    if rounded > m.memory.len() {
        m.memory.resize(rounded, 0);
    }
    m.gas = gas;
    for i in 0..200 {
        // `offset + 200` was checked above, so every iteration is in bounds.
        m.memory[offset + i] = permuted[i];
    }
    m.machine.pc = match m.machine.pc.checked_add(1) {
        Some(pc) => pc,
        None => return memory_fail(m, Status::OutOfGas),
    };
    m.machine.status = Status::Running;
    Status::Running
}

/// Select a big-endian byte. Index 0 is the most-significant byte.
pub fn byte_word(index: [u8; 32], word: [u8; 32]) -> [u8; 32] {
    match dest_index(&index) {
        Some(i) if i < 32 => word_u8(word[i]),
        _ => word_u8(0),
    }
}

/// An instruction-start JUMPDEST, not a byte in a PUSH immediate.
fn is_jumpdest(code: &[u8], at: usize) -> bool {
    if at >= code.len() || code[at] != 0x5b {
        return false;
    }
    let mut pc = 0usize;
    while pc < at {
        let op = code[pc];
        let width = if op >= 0x60 && op <= 0x7f {
            1 + (op - 0x5f) as usize
        } else {
            1
        };
        pc = pc.saturating_add(width);
    }
    pc == at
}

/// Run until stop, invalid, underflow, or pending.
pub fn run(m: &mut Machine) -> Status {
    for _ in 0..m.code.len().saturating_mul(4).saturating_add(8) {
        let st = step(m);
        if st != Status::Running {
            return st;
        }
    }
    m.status = Status::Invalid;
    m.status
}

/// Hook for a later Thumb or EVM model. `None` means no model is wired.
pub fn model_matches_thumb(_code: &[u8]) -> Option<bool> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    // assert_eq! needs Debug on both sides; the crate drops the derive so the
    // Lean extraction typechecks. This printer covers the tests below.
    impl core::fmt::Debug for Status {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            let name = match self {
                Status::Running => "Running",
                Status::Stop => "Stop",
                Status::Invalid => "Invalid",
                Status::Underflow => "Underflow",
                Status::OutOfGas => "OutOfGas",
                Status::Pending => "Pending",
            };
            f.write_str(name)
        }
    }

    #[test]
    fn push_and_add() {
        let mut m = Machine::new(vec![0x60, 0x02, 0x60, 0x03, 0x01, 0x00]);
        assert_eq!(run(&mut m), Status::Stop);
        assert_eq!(m.stack, vec![word_u8(5)]);
    }

    #[test]
    fn sub_uses_top_as_minuend() {
        let mut m = Machine::new(vec![0x03]);
        m.stack.extend([word_u8(5), word_u8(3)]);
        assert_eq!(step(&mut m), Status::Running);
        let mut minus_two = [0xff; 32];
        minus_two[31] = 0xfe;
        assert_eq!(m.stack, vec![minus_two]);
    }

    #[test]
    fn sub_and_xor() {
        let mut m = Machine::new(vec![0x60, 0x03, 0x60, 0x05, 0x03, 0x60, 0x01, 0x18, 0x00]);
        assert_eq!(run(&mut m), Status::Stop);
        assert_eq!(m.stack, vec![word_u8(3)]);
    }

    #[test]
    fn mul_low_byte() {
        let mut m = Machine::new(vec![0x60, 0x06, 0x60, 0x07, 0x02, 0x00]);
        assert_eq!(run(&mut m), Status::Stop);
        assert_eq!(m.stack, vec![word_u8(42)]);
    }

    #[test]
    fn mul_wraps_at_256_bits() {
        // (2^256 - 1)^2 ≡ 1, including carries across the full word.
        assert_eq!(wrapping_mul([0xff; 32], [0xff; 32]), word_u8(1));

        let mut high_bit = [0; 32];
        high_bit[0] = 0x80;
        assert_eq!(wrapping_mul(high_bit, word_u8(2)), [0; 32]);

        // (2^128 + 1)^2 ≡ 2^129 + 1, testing the order of the kept bytes.
        let mut a = word_u8(1);
        a[15] = 1;
        let mut want = word_u8(1);
        want[15] = 2;
        assert_eq!(wrapping_mul(a, a), want);
    }

    #[test]
    fn jumpi_skips_when_zero() {
        let code = vec![
            0x60, 0x00, 0x60, 0x08, 0x57, 0x60, 0x01, 0x00, 0x5b, 0x60, 0x02, 0x00,
        ];
        let mut m = Machine::new(code);
        assert_eq!(run(&mut m), Status::Stop);
        assert_eq!(m.stack, vec![word_u8(1)]);
    }

    #[test]
    fn jumpi_takes_a_jumpdest() {
        let code = vec![
            0x60, 0x01, 0x60, 0x08, 0x57, 0x60, 0x01, 0x00, 0x5b, 0x60, 0x02, 0x00,
        ];
        let mut m = Machine::new(code);
        assert_eq!(run(&mut m), Status::Stop);
        assert_eq!(m.stack, vec![word_u8(2)]);
    }

    #[test]
    fn jumpi_only_checks_an_oversized_target_when_taken() {
        let mut target = word_u8(1);
        target[27] = 1; // 2^32 + 1, whose low 32 bits are a valid JUMPDEST.
        for (cond, status, pc) in [(0, Status::Running, 1), (1, Status::Invalid, 0)] {
            let mut m = Machine::new(vec![0x57, 0x5b]);
            m.stack.extend([word_u8(42), word_u8(cond), target]);
            assert_eq!(step(&mut m), status);
            assert_eq!(m.pc, pc);
            assert_eq!(m.stack, vec![word_u8(42)]);
        }
    }

    #[test]
    fn jumpi_rejects_a_jumpdest_in_push_data() {
        let mut m = Machine::new(vec![0x60, 0x5b, 0x57]);
        m.pc = 2;
        m.stack.extend([word_u8(1), word_u8(1)]);
        assert_eq!(step(&mut m), Status::Invalid);
        assert_eq!(m.pc, 2);
    }

    #[test]
    fn jumpdest_check_skips_push_data() {
        let mut code = [0x5b; 34];
        code[0] = 0x7f; // PUSH32: the next 32 bytes are data.
        assert!((1..33).all(|i| !is_jumpdest(&code, i)));
        assert!(is_jumpdest(&code, 33));
        assert!(!is_jumpdest(&code, 34));
        assert!(is_jumpdest(&[0x5f, 0x5b], 1)); // PUSH0 has no immediate.
        assert!(is_jumpdest(&[0x5b], 0));
    }

    #[test]
    fn and_or_combine_and_underflow() {
        let mut a = word_u8(0);
        let mut b = word_u8(0);
        a[0] = 0xf0;
        a[31] = 0x0f;
        b[0] = 0xff;
        b[31] = 0x55;
        let mut expected_and = word_u8(0);
        expected_and[0] = 0xf0;
        expected_and[31] = 0x05;
        let mut expected_or = word_u8(0);
        expected_or[0] = 0xff;
        expected_or[31] = 0x5f;
        for (op, expected) in [(0x16u8, expected_and), (0x17u8, expected_or)] {
            let mut m = Machine::new(vec![op]);
            m.stack.push(b);
            m.stack.push(a);
            assert_eq!(step(&mut m), Status::Running);
            assert_eq!(m.stack, vec![expected]);
            let mut m = Machine::new(vec![op]);
            m.stack.push(a);
            assert_eq!(step(&mut m), Status::Underflow);
            assert!(m.stack.is_empty());
        }
    }

    #[test]
    fn lt_gt_compare_big_endian_words_and_underflow() {
        let mut a = word_u8(0);
        let mut b = word_u8(0);
        a[0] = 1;
        b[0] = 2;
        for (op, top, second, expected) in [
            (0x10u8, a, b, word_u8(1)),
            (0x10u8, b, a, word_u8(0)),
            (0x11u8, a, b, word_u8(0)),
            (0x11u8, b, a, word_u8(1)),
        ] {
            let mut m = Machine::new(vec![op]);
            m.stack.push(second);
            m.stack.push(top);
            assert_eq!(step(&mut m), Status::Running);
            assert_eq!(m.stack, vec![expected]);
        }
        for op in [0x10u8, 0x11u8] {
            let mut m = Machine::new(vec![op]);
            m.stack.push(a);
            assert_eq!(step(&mut m), Status::Underflow);
            assert!(m.stack.is_empty());
        }
    }

    #[test]
    fn dup_and_swap_stack_ops() {
        let a = word_u8(1);
        let b = word_u8(2);
        let c = word_u8(3);
        // DUP2 duplicates the second-from-top word
        let mut m = Machine::new(vec![0x81]);
        m.stack.push(a);
        m.stack.push(b);
        m.stack.push(c);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 1);
        assert_eq!(m.stack, vec![a, b, c, b]);
        // DUP2 underflows on a one-word stack
        let mut m = Machine::new(vec![0x81]);
        m.stack.push(a);
        assert_eq!(step(&mut m), Status::Underflow);
        assert_eq!(m.pc, 0);
        // SWAP1 exchanges top with the second
        let mut m = Machine::new(vec![0x90]);
        m.stack.push(a);
        m.stack.push(b);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 1);
        assert_eq!(m.stack, vec![b, a]);
        // SWAP2 exchanges top with the third
        let mut m = Machine::new(vec![0x91]);
        m.stack.push(a);
        m.stack.push(b);
        m.stack.push(c);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![c, b, a]);
        // SWAP1 underflows on a one-word stack
        let mut m = Machine::new(vec![0x90]);
        m.stack.push(a);
        assert_eq!(step(&mut m), Status::Underflow);
        assert_eq!(m.pc, 0);
    }

    #[test]
    fn pc_pushes_program_counter() {
        let mut m = Machine::new(vec![0x58, 0x00]);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 1);
        assert_eq!(m.stack, vec![word_u8(0)]);
        // second instruction sees the advanced counter
        let mut m = Machine::new(vec![0x5b, 0x58, 0x00]);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 2);
        let mut expected = word_u8(0);
        expected[31] = 1;
        assert_eq!(m.stack, vec![expected]);
    }

    #[test]
    fn codesize_pushes_code_length() {
        let mut m = Machine::new(vec![0x38, 0x38, 0x00]);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 1);
        let mut expected = word_u8(0);
        expected[31] = 3;
        assert_eq!(m.stack, vec![expected]);
        // the second one sees the same length (the whole code, not the rest)
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 2);
        assert_eq!(m.stack, vec![expected, expected]);
    }

    #[test]
    fn push2_pushes_two_byte_immediate() {
        let mut m = Machine::new(vec![0x61, 0x12, 0x34, 0x00]);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 3);
        let mut expected = word_u8(0);
        expected[30] = 0x12;
        expected[31] = 0x34;
        assert_eq!(m.stack, vec![expected]);
    }

    #[test]
    fn push32_pushes_full_word() {
        let mut code = vec![0x7f];
        code.extend((0u8..32).collect::<Vec<u8>>());
        code.push(0x00);
        let mut m = Machine::new(code);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 33);
        assert_eq!(m.stack, vec![core::array::from_fn(|i| i as u8)]);
    }

    #[test]
    fn truncated_push_immediate_is_invalid() {
        // PUSH2 with only one immediate byte left: the firmware rejects it
        let mut m = Machine::new(vec![0x61, 0x12]);
        assert_eq!(step(&mut m), Status::Invalid);
        assert_eq!(m.pc, 0);
        assert!(m.stack.is_empty());
        // exactly two immediate bytes is fine
        let mut m = Machine::new(vec![0x61, 0x12, 0x34]);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 3);
    }

    #[test]
    fn push0_pushes_zero() {
        let mut m = Machine::new(vec![0x5f, 0x00]);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 1);
        assert_eq!(m.stack, vec![word_u8(0)]);
    }

    #[test]
    fn pop_discards_top_and_underflows() {
        let mut a = word_u8(0);
        a[31] = 7;
        let mut b = word_u8(0);
        b[31] = 9;
        let mut m = Machine::new(vec![0x50, 0x00]);
        m.stack.push(a);
        m.stack.push(b);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.pc, 1);
        assert_eq!(m.stack, vec![a]);
        let mut m = Machine::new(vec![0x50]);
        assert_eq!(step(&mut m), Status::Underflow);
        assert_eq!(m.pc, 0);
        assert!(m.stack.is_empty());
    }

    #[test]
    fn signextend_extends_sign_bit_and_underflows() {
        let mut b = word_u8(0);
        b[31] = 0;
        let mut x = word_u8(0);
        x[31] = 0x80;
        let mut expected = [0xffu8; 32];
        expected[31] = 0x80;
        let mut m = Machine::new(vec![0x0b]);
        m.stack.push(x);
        m.stack.push(b);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![expected]);

        // positive low byte: no extension
        let mut b1 = word_u8(0);
        b1[31] = 0;
        let mut pos = word_u8(0);
        pos[31] = 0x7f;
        let mut m = Machine::new(vec![0x0b]);
        m.stack.push(pos);
        m.stack.push(b1);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![pos]);

        // byte index 30 with a negative sign byte
        let mut b2 = word_u8(0);
        b2[31] = 30;
        let mut x2 = word_u8(0);
        x2[1] = 0x80;
        x2[31] = 0x01;
        let mut expected2 = x2;
        expected2[0] = 0xff;
        let mut m = Machine::new(vec![0x0b]);
        m.stack.push(x2);
        m.stack.push(b2);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![expected2]);

        // index 31 leaves the word unchanged
        let mut b3 = word_u8(0);
        b3[31] = 31;
        let mut m = Machine::new(vec![0x0b]);
        m.stack.push(x);
        m.stack.push(b3);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![x]);

        // oversized index word leaves the word unchanged
        let mut b4 = word_u8(0);
        b4[0] = 1;
        let mut m = Machine::new(vec![0x0b]);
        m.stack.push(x);
        m.stack.push(b4);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![x]);

        let mut m = Machine::new(vec![0x0b]);
        m.stack.push(x);
        assert_eq!(step(&mut m), Status::Underflow);
    }

    #[test]
    fn slt_sgt_compare_signed_words_and_underflow() {
        let mut small = word_u8(0);
        small[31] = 1;
        let mut neg = word_u8(0);
        neg[0] = 0x80;
        let mut pos = word_u8(0);
        pos[0] = 0x01;
        let mut pos2 = word_u8(0);
        pos2[0] = 0x02;
        for (op, top, second, expected) in [
            (0x12u8, small, pos, word_u8(1)),
            (0x12u8, pos, small, word_u8(0)),
            (0x12u8, neg, pos, word_u8(1)),
            (0x12u8, pos, neg, word_u8(0)),
            (0x12u8, neg, neg, word_u8(0)),
            (0x12u8, pos, pos2, word_u8(1)),
            (0x13u8, pos, small, word_u8(1)),
            (0x13u8, pos, neg, word_u8(1)),
            (0x13u8, neg, pos, word_u8(0)),
            (0x13u8, pos, pos2, word_u8(0)),
        ] {
            let mut m = Machine::new(vec![op]);
            m.stack.push(second);
            m.stack.push(top);
            assert_eq!(step(&mut m), Status::Running);
            assert_eq!(m.stack, vec![expected]);
        }
        for op in [0x12u8, 0x13u8] {
            let mut m = Machine::new(vec![op]);
            m.stack.push(small);
            assert_eq!(step(&mut m), Status::Underflow);
            assert!(m.stack.is_empty());
        }
    }

    #[test]
    fn eq_iszero_compare_bytes_and_underflow() {
        for (a, b, expected) in [
            (word_u8(7), word_u8(7), 1u8),
            (word_u8(7), word_u8(8), 0u8),
            (word_u8(0), word_u8(0), 1u8),
        ] {
            let mut m = Machine::new(vec![0x14]);
            m.stack.push(b);
            m.stack.push(a);
            assert_eq!(step(&mut m), Status::Running);
            assert_eq!(m.stack, vec![word_u8(expected)]);
        }
        let mut m = Machine::new(vec![0x14]);
        m.stack.push(word_u8(1));
        assert_eq!(step(&mut m), Status::Underflow);
        assert!(m.stack.is_empty());

        for (a, expected) in [(word_u8(0), 1u8), (word_u8(9), 0u8)] {
            let mut m = Machine::new(vec![0x15]);
            m.stack.push(a);
            assert_eq!(step(&mut m), Status::Running);
            assert_eq!(m.stack, vec![word_u8(expected)]);
        }
        let mut m = Machine::new(vec![0x15]);
        assert_eq!(step(&mut m), Status::Underflow);
    }

    #[test]
    fn byte_selects_big_endian_bytes_and_zeroes_large_indices() {
        let mut word = word_u8(0);
        for (i, byte) in word.iter_mut().enumerate() {
            *byte = i as u8;
        }
        for (index, expected) in [(0, 0), (1, 1), (30, 30), (31, 31), (32, 0)] {
            let mut m = Machine::new(vec![0x1a]);
            m.stack.push(word);
            m.stack.push(word_u8(index));
            assert_eq!(step(&mut m), Status::Running);
            assert_eq!(m.stack, vec![word_u8(expected)]);
        }

        let mut oversized = word_u8(0);
        oversized[27] = 1;
        let mut m = Machine::new(vec![0x1a]);
        m.stack.push(word);
        m.stack.push(oversized);
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack, vec![word_u8(0)]);

        let mut m = Machine::new(vec![0x1a]);
        m.stack.push(word);
        assert_eq!(step(&mut m), Status::Underflow);
        assert!(m.stack.is_empty());
    }

    #[test]
    fn not_complements_a_word_and_underflows() {
        let mut m = Machine::new(vec![0x19, 0x00]);
        m.stack.push(word_u8(0x0f));
        assert_eq!(step(&mut m), Status::Running);
        assert_eq!(m.stack[0][31], 0xf0);
        assert!(m.stack[0][..31].iter().all(|b| *b == 0xff));
        assert_eq!(step(&mut m), Status::Stop);

        let mut m = Machine::new(vec![0x19]);
        assert_eq!(step(&mut m), Status::Underflow);
    }

    #[test]
    fn jump_takes_a_jumpdest() {
        let code = vec![0x60, 0x06, 0x56, 0x60, 0x01, 0x00, 0x5b, 0x60, 0x02, 0x00];
        let mut m = Machine::new(code);
        assert_eq!(run(&mut m), Status::Stop);
        assert_eq!(m.stack, vec![word_u8(2)]);
    }

    #[test]
    fn jump_rejects_invalid_and_oversized_targets() {
        for dest in [word_u8(6), {
            let mut word = word_u8(6);
            word[27] = 1;
            word
        }] {
            let mut m = Machine::new(vec![0x56, 0x5b]);
            m.stack.push(dest);
            assert_eq!(step(&mut m), Status::Invalid);
            assert_eq!(m.pc, 0);
            assert!(m.stack.is_empty());
        }
    }

    #[test]
    fn jump_underflows_without_a_target() {
        let mut m = Machine::new(vec![0x56]);
        assert_eq!(step(&mut m), Status::Underflow);
        assert_eq!(m.pc, 0);
    }

    #[test]
    fn f1600_memory_frame_success_and_failures() {
        let mut m = MemoryMachine::new(vec![0x21], 1000);
        m.machine.stack.push(word_u8(0));
        assert_eq!(step_f1600(&mut m, [0x5a; 200]), Status::Running);
        assert_eq!(m.machine.pc, 1);
        assert!(m.machine.stack.is_empty());
        assert_eq!(m.gas, 919);
        assert_eq!(m.memory.len(), 224);
        assert!(m.memory[..200].iter().all(|b| *b == 0x5a));
        assert!(m.memory[200..].iter().all(|b| *b == 0));

        let mut m = MemoryMachine::new(vec![0x21], 1000);
        m.machine.stack.push(word_u8(1));
        assert_eq!(step_f1600(&mut m, [0xa5; 200]), Status::Running);
        assert_eq!(m.gas, 919);
        assert_eq!(m.memory.len(), 224);
        assert_eq!(m.memory[0], 0);
        assert!(m.memory[1..201].iter().all(|b| *b == 0xa5));
        assert!(m.memory[201..].iter().all(|b| *b == 0));

        let mut underflow = MemoryMachine::new(vec![0x21], 1000);
        assert_eq!(step_f1600(&mut underflow, [0; 200]), Status::Underflow);
        assert_eq!(underflow.gas, 0);
        assert_eq!(underflow.machine.pc, 0);

        let mut out_of_gas = MemoryMachine::new(vec![0x21], 80);
        out_of_gas.machine.stack.push(word_u8(0));
        assert_eq!(step_f1600(&mut out_of_gas, [0; 200]), Status::OutOfGas);
        assert_eq!(out_of_gas.gas, 0);
        assert!(out_of_gas.memory.is_empty());
        assert!(out_of_gas.machine.stack.is_empty());

        let mut pending = Machine::new(vec![0x21]);
        assert_eq!(step(&mut pending), Status::Pending);
        assert_eq!(pending.pc, 0);
    }

    #[test]
    fn sload_is_pending_and_unwired() {
        let mut m = Machine::new(vec![0x54]);
        assert_eq!(step(&mut m), Status::Pending);
        assert_eq!(m.pc, 0);
        assert_eq!(model_matches_thumb(&[0x01]), None);
    }
}
