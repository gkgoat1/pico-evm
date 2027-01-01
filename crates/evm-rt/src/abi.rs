//! Stable ABI between the Thumb interpreter and the Rust host.
//!
//! Field order is the contract. `asm/evm.S` repeats the same offsets.
//! On a 32-bit target the firmware checks them against the assembly table.
//! Host unit tests run on 64-bit pointers, so they do not compare offsets.

use core::ffi::c_void;

#[repr(C)]
pub struct EvmFrame {
    pub code: *const u8, // 0
    pub code_len: u32,   // 4
    pub input: *const u8, // 8
    pub input_len: u32,  // 12
    pub memory: *mut u8, // 16
    pub memory_cap: u32, // 20
    pub memory_len: u32, // 24
    pub stack: *mut u8,  // 28
    pub stack_cap: u32,  // 32
    pub stack_len: u32,  // 36
    pub jumpdest: *mut u8, // 40
    pub jumpdest_len: u32, // 44
    pub scratch: *mut u8, // 48
    pub ret_buf: *mut u8, // 52
    pub ret_cap: u32,    // 56
    pub ret_len: u32,    // 60
    pub returndata: *mut u8, // 64
    pub returndata_cap: u32, // 68
    pub returndata_len: u32, // 72
    pub aux: *mut u8,    // 76
    pub status: u32,     // 80
    pub pc: u32,         // 84
    pub static_flag: u32, // 88
    pub _pad: u32,       // 92
    pub address: [u8; 20], // 96
    pub caller: [u8; 20],  // 116
    pub origin: [u8; 20],  // 136
    pub value: [u8; 32],   // 156
}

#[repr(C)]
pub struct EvmHost {
    pub sload: FnSload,   // 0
    pub sstore: FnSstore, // 4
    pub keccak: FnKeccak, // 8
    pub call: FnCall,     // 12
    pub query: FnQuery,   // 16
    pub log: FnLog,       // 20
    pub trace: usize,     // 24, 0 disables
    pub user: *mut c_void, // 28
    pub f1600: FnF1600,   // 32, KECCAKF1600 (EIP-8563)
}

#[repr(C)]
pub struct EvmCallRequest {
    pub kind: u32,          // 0  0=CALL 1=STATICCALL 2=DELEGATECALL
    pub success: u32,       // 4
    pub addr: [u8; 20],     // 8
    pub _pad: [u8; 4],      // 28
    pub value: [u8; 32],    // 32
    pub input: *const u8,   // 64
    pub input_len: u32,     // 68
    pub ret_offset: u32,    // 72
    pub ret_size: u32,      // 76
    pub ret_buf: *mut u8,   // 80
    pub ret_cap: u32,       // 84
    pub ret_len: u32,       // 88
}

#[repr(C)]
pub struct EvmQuery {
    pub kind: u32,            // 0
    pub offset: u32,          // 4
    pub length: u32,          // 8
    pub buf: *mut u8,         // 12
    pub addr: [u8; 20],       // 16
    pub _pad: [u8; 4],        // 36
    pub out_word: [u8; 32],   // 40
    pub ok: u32,              // 72
}

#[repr(C)]
pub struct EvmLogRequest {
    pub ntopics: u32,      // 0
    pub data_off: u32,     // 4
    pub data_len: u32,     // 8
    pub topics: [u8; 128], // 12
}

pub type FnSload = extern "C" fn(*mut c_void, *const u8, *const u8, *mut u8) -> i32;
pub type FnSstore = extern "C" fn(*mut c_void, *const u8, *const u8, *const u8) -> i32;
pub type FnKeccak = extern "C" fn(*mut c_void, *const u8, u32, *mut u8) -> i32;
/// In-place 24-round Keccak-f[1600] over 200 bytes (25 little-endian lanes).
pub type FnF1600 = extern "C" fn(*mut c_void, *mut u8) -> i32;
pub type FnCall = extern "C" fn(*mut c_void, *mut EvmCallRequest) -> i32;
pub type FnQuery = extern "C" fn(*mut c_void, *mut EvmQuery) -> i32;
pub type FnLog = extern "C" fn(*mut c_void, *const EvmLogRequest) -> i32;
pub type FnTrace = extern "C" fn(*mut c_void, u32, u32);

pub const Q_BALANCE: u32 = 0;
pub const Q_SELFBALANCE: u32 = 1;
pub const Q_EXTCODESIZE: u32 = 2;
pub const Q_EXTCODEHASH: u32 = 3;
pub const Q_EXTCODECOPY: u32 = 4;
pub const Q_TIMESTAMP: u32 = 5;
pub const Q_NUMBER: u32 = 6;
pub const Q_CHAINID: u32 = 7;
pub const Q_COINBASE: u32 = 8;

/// Offsets the assembly table `evm_abi_offs` must match, including the fields
/// past the 124-byte Thumb `ldr` limit. Only meaningful at pointer width 4.
pub fn thumb_frame_offsets() -> [u32; 28] {
    [
        0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88,
        THUMB_OFF_ADDRESS, THUMB_OFF_CALLER, THUMB_OFF_ORIGIN, THUMB_OFF_VALUE, THUMB_FRAME_SIZE,
    ]
}

pub const THUMB_OFF_STATIC: u32 = 88;
pub const THUMB_OFF_ADDRESS: u32 = 96;
pub const THUMB_OFF_CALLER: u32 = 116;
pub const THUMB_OFF_ORIGIN: u32 = 136;
pub const THUMB_OFF_VALUE: u32 = 156;
pub const THUMB_FRAME_SIZE: u32 = 188;
