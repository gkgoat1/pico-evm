//! Resource bounds for an RP2040-sized image.
//!
//! There is no gas meter. These caps are the resource limits instead: a call
//! that would exceed them halts, the same way an out-of-gas condition would
//! on a chain, but they are sized for on-device memory rather than block
//! limits.

pub const MAX_DEPTH: usize = 4;
pub const STACK_WORDS: usize = 128;
pub const STACK_BYTES: usize = STACK_WORDS * 32;
pub const MEM_BYTES: usize = 8192;
/// Logical memory a contract may expand to. Only [`MEM_BYTES`] stay resident.
pub const MEM_LIMIT: usize = 65536;
pub const RET_BYTES: usize = 2048;
pub const SCRATCH_BYTES: usize = 384;
pub const AUX_BYTES: usize = 192;
/// EIP-170 runtime cap. The cache keeps a [`CODE_WINDOW`] slice, not this many.
pub const MAX_CODE: usize = 24576;
pub const CODE_WINDOW: usize = 4096;
pub const CODE_SLOTS: usize = 6;
pub const JUMPDEST_BYTES: usize = MAX_CODE / 8;
/// One shared stream plus jump map for a contract translated at load time.
pub const THREAD_BYTES: usize = 8192;
pub const SLOT_CACHE: usize = 24;
pub const JOURNAL_SLOTS: usize = 24;
pub const BALANCE_SLOTS: usize = 16;
pub const BAL_JOURNAL: usize = 12;
pub const LOG_SLOTS: usize = 8;
pub const LOG_DATA: usize = 128;
pub const NATIVE_SLOTS: usize = 8;
pub const MAX_PROOF: usize = 6 + 16 * 32;
pub const MAX_LEAVES: usize = 16;
pub const MAX_SIB: usize = 16;

/// Sentinel bytecode is `FE 'S' 'N' 'T' || native_id_be`.
pub const SENTINEL_PREFIX: [u8; 4] = [0xFE, b'S', b'N', b'T'];

pub const ST_OK: u32 = 0;
pub const ST_REVERT: u32 = 1;
pub const ST_INVALID: u32 = 2;
pub const ST_UNDERFLOW: u32 = 3;
pub const ST_OVERFLOW: u32 = 4;
pub const ST_OOM: u32 = 5;
pub const ST_BAD_JUMP: u32 = 6;
pub const ST_STATIC: u32 = 7;
pub const ST_HOST: u32 = 8;
/// Host callback returned pending. Not a revert and not a fault.
pub const ST_PENDING: u32 = 9;

/// Suspend sites. The assembly writes one of these into `evm_yield` and a
/// later `evm_resume` dispatches on it. `1` is not [`ST_REVERT`].
pub const YIELD_SLOAD: u32 = 1;
pub const YIELD_SSTORE: u32 = 2;
pub const YIELD_KECCAK: u32 = 3;
pub const YIELD_QUERY: u32 = 4;
pub const YIELD_COPY: u32 = 5;
pub const YIELD_LOG: u32 = 6;
pub const YIELD_CALL: u32 = 7;
