//! Direct-threaded dispatch plan.
//!
//! The byte loop and the threaded core share one walk: a `PUSH` immediate is
//! not an opcode. The stream itself is a list of Thumb handler addresses.
//! This module only decides which opcode sits at which program counter.

use crate::limits::THREAD_BYTES;

/// One instruction the translator will turn into a stream word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Insn {
    pub pc: u32,
    pub op: u8,
}

/// Fill `out` with the instructions in `code`. Returns how many were written.
/// A `PUSH` (0x60..=0x7f) consumes its immediate. 0x5f is `PUSH0`.
pub fn walk(code: &[u8], out: &mut [Insn]) -> usize {
    let mut pc = 0usize;
    let mut n = 0usize;
    while pc < code.len() {
        let op = code[pc];
        if n < out.len() {
            out[n] = Insn { pc: pc as u32, op };
        }
        n += 1;
        pc += step(op);
        if pc > code.len() {
            break;
        }
    }
    n.min(out.len())
}

/// How many instructions `code` contains, including a truncated trailing `PUSH`.
pub fn count(code: &[u8]) -> usize {
    let mut pc = 0usize;
    let mut n = 0usize;
    while pc < code.len() {
        let op = code[pc];
        n += 1;
        let next = pc.saturating_add(step(op));
        if next <= pc {
            break;
        }
        pc = next;
    }
    n
}

fn step(op: u8) -> usize {
    if (0x60..=0x7f).contains(&op) {
        1 + (op - 0x5f) as usize
    } else {
        1
    }
}

/// Bytes of stream plus a dense program-counter map.
pub fn image_bytes(code: &[u8]) -> usize {
    count(code) * 4 + code.len() * 4
}

/// True when a runtime translation fits in the one shared scratch buffer.
pub fn fits(code: &[u8]) -> bool {
    !code.is_empty() && image_bytes(code) <= THREAD_BYTES
}

/// Sentinel bytecode is `FE 'SNT'`. It is not translated.
pub fn is_sentinel(code: &[u8]) -> bool {
    code.len() >= 4 && code[0] == 0xFE && code[1] == b'S' && code[2] == b'N' && code[3] == b'T'
}

/// Write a dense map of instruction-start program counters. `map[pc]` is the
/// instruction index, or `u32::MAX` when `pc` is an immediate byte.
pub fn index_map(code: &[u8], map: &mut [u32]) {
    for slot in map.iter_mut().take(code.len()) {
        *slot = u32::MAX;
    }
    let mut pc = 0usize;
    let mut n = 0u32;
    while pc < code.len() && pc < map.len() {
        map[pc] = n;
        n += 1;
        let next = pc.saturating_add(step(code[pc]));
        if next <= pc {
            break;
        }
        pc = next;
    }
}

/// Mark `JUMPDEST` bytes that are real instruction starts.
pub fn mark_jumpdests(code: &[u8], bits: &mut [u8]) {
    let need = code.len().div_ceil(8);
    for b in bits.iter_mut().take(need) {
        *b = 0;
    }
    let mut pc = 0usize;
    while pc < code.len() {
        let op = code[pc];
        if op == 0x5b {
            let byte = pc / 8;
            if byte < bits.len() {
                bits[byte] |= 1 << (pc % 8);
            }
        }
        let next = pc.saturating_add(step(op));
        if next <= pc {
            break;
        }
        pc = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn push_skip_matches_instruction_boundaries() {
        // PUSH1 0x56, ADD, JUMPDEST. The 0x56 is an immediate, not a destination.
        let code = [0x60, 0x56, 0x01, 0x5b];
        let mut insns = [Insn { pc: 0, op: 0 }; 8];
        let n = walk(&code, &mut insns);
        assert_eq!(n, 3);
        assert_eq!(insns[0], Insn { pc: 0, op: 0x60 });
        assert_eq!(insns[1], Insn { pc: 2, op: 0x01 });
        assert_eq!(insns[2], Insn { pc: 3, op: 0x5b });
        let mut bits = [0u8; 1];
        mark_jumpdests(&code, &mut bits);
        assert_eq!(bits[0] & (1 << 1), 0);
        assert_ne!(bits[0] & (1 << 3), 0);
    }

    #[test]
    fn push0_is_one_byte() {
        let code = [0x5f, 0x5b];
        assert_eq!(count(&code), 2);
        let mut bits = [0u8; 1];
        mark_jumpdests(&code, &mut bits);
        assert_ne!(bits[0] & (1 << 1), 0);
    }

    #[test]
    fn sentinel_is_not_a_stream() {
        assert!(is_sentinel(&[0xFE, b'S', b'N', b'T', 0, 0, 0, 1]));
        assert!(!is_sentinel(&[0x60, 0x00, 0x56]));
    }

    #[test]
    fn scratch_budget_rejects_a_dense_map_over_8k() {
        let big = [0x00u8; 3000];
        assert!(!fits(&big));
        let small = [0x60u8, 0x01, 0x60, 0x02, 0x01];
        assert!(fits(&small));
    }
}
