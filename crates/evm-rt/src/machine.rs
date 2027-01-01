//! Firmware-facing machine: code loading, calls, storage, and `msg.sender`.
//!
//! The byte-code interpreter is Thumb (`evm_exec`). This module is the part
//! that a later proof treats as the environment: every host call from the
//! assembly is one of the function pointers in `EvmHost`.

use core::ffi::c_void;

use crate::abi::{
    EvmCallRequest, EvmFrame, EvmHost, EvmLogRequest, EvmQuery, Q_BALANCE, Q_CHAINID, Q_COINBASE,
    Q_EXTCODECOPY, Q_EXTCODEHASH, Q_EXTCODESIZE, Q_NUMBER, Q_SELFBALANCE, Q_TIMESTAMP,
};
use crate::keccak::keccak;
use crate::limits::*;
use crate::merkle;
use crate::page;
use crate::precompiles::{self, PreResult};
use crate::storage::{self, RECORD_SEALED};
#[cfg(target_arch = "arm")]
use crate::thread;
use crate::word::{self, Word};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyMode {
    /// Proof must hash to the in-code root.
    Merkle,
    /// Only the custom hook runs.
    Custom,
    /// Both must accept.
    Both,
}

pub type CustomVerify = fn(addr: &[u8; 20], code: &[u8], proof: &[u8]) -> bool;
pub type TraceHook = fn(pc: u32, op: u32);

pub type FetchFn =
    extern "C" fn(*mut c_void, *const u8, *mut u8, u32, *mut u32, *mut u8, u32, *mut u32) -> i32;

pub type StorageReadFn = extern "C" fn(*mut c_void, *const u8, *mut u8, u32, *mut u32) -> i32;
pub type StorageWriteFn = extern "C" fn(*mut c_void, *const u8, *const u8, u32) -> i32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Success,
    Revert,
    Halt(u32),
    BadCode,
    InsufficientBalance,
    /// The interpreter parked at a host call. The firmware completes that call
    /// and resumes. This does not leave `transact`.
    Pending,
}

/// The bytes of the latest top-level call. `transact` is the only writer, and
/// every caller reads them before the next `transact`, so one buffer is enough.
/// Keeping the image out of `Outcome` leaves the RV suite's stack off the BSS.
static mut RETURNED: [u8; RET_BYTES] = [0; RET_BYTES];

pub struct Outcome {
    pub status: Status,
    pub output_len: usize,
}

impl Outcome {
    pub fn bytes(&self) -> &[u8] {
        unsafe { &RETURNED[..self.output_len] }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    BadProof,
    BadSentinel,
    Resource,
}

#[repr(C)]
pub struct ExecPool {
    pub mem: [[u8; MEM_BYTES]; MAX_DEPTH],
    pub stack: [[u8; STACK_BYTES]; MAX_DEPTH],
    pub ret: [[u8; RET_BYTES]; MAX_DEPTH],
    pub scratch: [[u8; SCRATCH_BYTES]; MAX_DEPTH],
    pub aux: [[u8; AUX_BYTES]; MAX_DEPTH],
    pub jumpdest: [[u8; JUMPDEST_BYTES]; MAX_DEPTH],
    /// Live across a yield. The Rust stack frame is not.
    pub frames: [EvmFrame; MAX_DEPTH],
    pub hosts: [EvmHost; MAX_DEPTH],
}

pub struct CodeArena {
    pub buf: [[u8; CODE_WINDOW]; CODE_SLOTS],
    pub meta: [CodeMeta; CODE_SLOTS],
}

#[derive(Clone, Copy)]
pub struct CodeMeta {
    pub used: bool,
    pub kind: u8, // 1 bytecode, 2 sentinel
    pub native: u32,
    pub len: u16,
    /// Byte offset of the resident window inside `buf`.
    pub win: u16,
    pub addr: [u8; 20],
    pub hash: [u8; 32],
    /// Stable bytes for a contract larger than the window. Null when `buf` holds it all.
    pub backing: *const u8,
    pub backing_len: u32,
}

struct SlotEnt {
    used: bool,
    clock: u32,
    key: [u8; 32],
    val: [u8; 32],
}

#[derive(Clone, Copy)]
struct StoreJ {
    used: bool,
    key: [u8; 32],
    prev: [u8; 32],
    addr: [u8; 20],
    slot: [u8; 32],
}

struct BalEnt {
    used: bool,
    addr: [u8; 20],
    val: Word,
}

#[derive(Clone, Copy)]
struct BalJ {
    used: bool,
    addr: [u8; 20],
    prev: Word,
}

pub struct Log {
    pub addr: [u8; 20],
    pub ntopics: u8,
    pub topics: [[u8; 32]; 4],
    pub data: [u8; LOG_DATA],
    pub data_len: usize,
}

struct NativeEnt {
    used: bool,
    id: u32,
    func: NativeFn,
}

pub struct NativeCtx<'a> {
    pub caller: &'a [u8; 20],
    pub address: &'a [u8; 20],
    pub value: &'a [u8; 32],
    pub input: &'a [u8],
    pub is_static: bool,
}

pub type NativeFn = fn(&NativeCtx, &mut [u8]) -> Result<usize, ()>;

struct CallSpec {
    code_addr: [u8; 20],
    storage_addr: [u8; 20],
    caller: [u8; 20],
    origin: [u8; 20],
    value: Word,
    input: *const u8,
    input_len: usize,
    is_static: bool,
    transfer: bool,
}

struct Inner {
    status: Status,
    len: usize,
}

/// What the firmware writes before `evm_resume`. `out` points at the interpreter scratch.
#[derive(Clone, Copy)]
pub struct PendingIo {
    pub tag: u32,
    pub addr: [u8; 20],
    pub slot: [u8; 32],
    pub out: *mut u8,
    pub len: u32,
}

pub type FulfillFn = fn(*mut c_void, &PendingIo);

#[derive(Clone, Copy)]
struct Act {
    used: bool,
    pending: bool,
    out: *mut u8,
    out_cap: usize,
    req: *mut EvmCallRequest,
    level: usize,
    split: usize,
}

const ACT_EMPTY: Act = Act {
    used: false,
    pending: false,
    out: core::ptr::null_mut(),
    out_cap: 0,
    req: core::ptr::null_mut(),
    level: 0,
    split: 0,
};

pub struct Machine {
    pool: *mut ExecPool,
    codes: *mut CodeArena,
    fetch: FetchFn,
    read: StorageReadFn,
    write: StorageWriteFn,
    ext: *mut c_void,
    root: [u8; 32],
    mode: VerifyMode,
    custom: Option<CustomVerify>,
    enc_key: Option<[u8; 32]>,
    depth: usize,
    active: *mut EvmFrame,
    chain_id: u64,
    timestamp: u64,
    number: u64,
    coinbase: [u8; 20],
    slots: [SlotEnt; SLOT_CACHE],
    clock: u32,
    store_j: [[StoreJ; JOURNAL_SLOTS]; MAX_DEPTH],
    bal_j: [[BalJ; BAL_JOURNAL]; MAX_DEPTH],
    bals: [BalEnt; BALANCE_SLOTS],
    pub logs: [Log; LOG_SLOTS],
    log_len: usize,
    log_mark: [usize; MAX_DEPTH],
    natives: [NativeEnt; NATIVE_SLOTS],
    pub fault: Fault,
    trace_on: bool,
    trace_hook: Option<TraceHook>,
    empty_hash: [u8; 32],
    yield_reads: bool,
    yield_req: *mut EvmCallRequest,
    pending_io: Option<PendingIo>,
    fulfill: Option<FulfillFn>,
    fulfill_user: *mut c_void,
    acts: [Act; MAX_DEPTH],
    active_slot: usize,
    code_slot: [usize; MAX_DEPTH],
    scratch_busy: bool,
    scratch_level: usize,
}

impl Machine {
    pub fn new(
        pool: *mut ExecPool,
        codes: *mut CodeArena,
        fetch: FetchFn,
        read: StorageReadFn,
        write: StorageWriteFn,
        ext: *mut c_void,
        root: [u8; 32],
    ) -> Self {
        Self {
            pool,
            codes,
            fetch,
            read,
            write,
            ext,
            root,
            mode: VerifyMode::Merkle,
            custom: None,
            enc_key: None,
            depth: 0,
            active: core::ptr::null_mut(),
            chain_id: 1,
            timestamp: 0,
            number: 0,
            coinbase: [0; 20],
            slots: core::array::from_fn(|_| SlotEnt {
                used: false,
                clock: 0,
                key: [0; 32],
                val: [0; 32],
            }),
            clock: 1,
            store_j: core::array::from_fn(|_| {
                core::array::from_fn(|_| StoreJ {
                    used: false,
                    key: [0; 32],
                    prev: [0; 32],
                    addr: [0; 20],
                    slot: [0; 32],
                })
            }),
            bal_j: core::array::from_fn(|_| {
                core::array::from_fn(|_| BalJ {
                    used: false,
                    addr: [0; 20],
                    prev: Word::ZERO,
                })
            }),
            bals: core::array::from_fn(|_| BalEnt {
                used: false,
                addr: [0; 20],
                val: Word::ZERO,
            }),
            logs: core::array::from_fn(|_| Log {
                addr: [0; 20],
                ntopics: 0,
                topics: [[0; 32]; 4],
                data: [0; LOG_DATA],
                data_len: 0,
            }),
            log_len: 0,
            log_mark: [0; MAX_DEPTH],
            natives: core::array::from_fn(|_| NativeEnt {
                used: false,
                id: 0,
                func: native_unset,
            }),
            fault: Fault::None,
            trace_on: false,
            trace_hook: None,
            empty_hash: keccak(b""),
            yield_reads: false,
            yield_req: core::ptr::null_mut(),
            pending_io: None,
            fulfill: None,
            fulfill_user: core::ptr::null_mut(),
            acts: [ACT_EMPTY; MAX_DEPTH],
            active_slot: 0,
            code_slot: [0; MAX_DEPTH],
            scratch_busy: false,
            scratch_level: 0,
        }
    }

    /// The next cache-missing `SLOAD` returns pending instead of reading.
    /// A cache hit still completes. The flag clears when a read is parked.
    pub fn set_yield_reads(&mut self, on: bool) {
        self.yield_reads = on;
    }

    /// Called on the firmware thread, never from inside the host callback.
    pub fn set_io_fulfill(&mut self, fulfill: Option<FulfillFn>, user: *mut c_void) {
        self.fulfill = fulfill;
        self.fulfill_user = user;
    }

    pub fn note_loaded(&mut self, addr: &[u8; 20], slot: &[u8; 32], val: &[u8; 32]) {
        let key = storage::map_key(addr, slot);
        self.cache_put(key, *val);
    }

    pub fn set_mode(&mut self, mode: VerifyMode, custom: Option<CustomVerify>) {
        self.mode = mode;
        self.custom = custom;
    }

    pub fn set_key(&mut self, key: Option<[u8; 32]>) {
        self.enc_key = key;
    }

    pub fn set_block(&mut self, chain_id: u64, timestamp: u64, number: u64) {
        self.chain_id = chain_id;
        self.timestamp = timestamp;
        self.number = number;
    }

    pub fn set_trace(&mut self, hook: Option<TraceHook>) {
        self.trace_on = hook.is_some();
        self.trace_hook = hook;
    }

    pub fn register_native(&mut self, id: u32, func: NativeFn) -> bool {
        for ent in self.natives.iter_mut() {
            if !ent.used || ent.id == id {
                *ent = NativeEnt {
                    used: true,
                    id,
                    func,
                };
                return true;
            }
        }
        false
    }

    pub fn credit(&mut self, addr: &[u8; 20], value: Word) {
        let cur = self.balance_of(addr);
        let (sum, _) = word::add(&cur, &value);
        self.set_balance(addr, sum);
    }

    pub fn balance_of(&self, addr: &[u8; 20]) -> Word {
        for ent in &self.bals {
            if ent.used && ent.addr == *addr {
                return ent.val;
            }
        }
        Word::ZERO
    }

    pub fn clear_code_cache(&mut self) {
        let codes = unsafe { &mut *self.codes };
        for m in codes.meta.iter_mut() {
            m.used = false;
        }
    }

    pub fn clear_slot_cache(&mut self) {
        for s in self.slots.iter_mut() {
            s.used = false;
        }
    }

    pub fn log_count(&self) -> usize {
        self.log_len
    }

    pub fn transact(
        &mut self,
        caller: &[u8; 20],
        to: &[u8; 20],
        value: Word,
        input: &[u8],
        is_static: bool,
    ) -> Outcome {
        self.fault = Fault::None;
        self.log_len = 0;
        self.depth = 0;
        self.scratch_busy = false;
        self.pending_io = None;
        self.yield_req = core::ptr::null_mut();
        self.acts = [ACT_EMPTY; MAX_DEPTH];
        let spec = CallSpec {
            code_addr: *to,
            storage_addr: *to,
            caller: *caller,
            origin: *caller,
            value,
            input: input.as_ptr(),
            input_len: input.len(),
            is_static,
            transfer: !is_static,
        };
        let mut inner = {
            let out = unsafe { &mut *core::ptr::addr_of_mut!(RETURNED) };
            self.exec(spec, out)
        };
        #[cfg(target_arch = "arm")]
        while matches!(inner.status, Status::Pending) {
            if !self.service_pending() {
                inner = Inner {
                    status: Status::Halt(ST_HOST),
                    len: 0,
                };
                break;
            }
            inner = self.resume_deepest();
        }
        Outcome {
            status: inner.status,
            output_len: inner.len,
        }
    }

    fn exec(&mut self, spec: CallSpec, out: &mut [u8]) -> Inner {
        if self.depth >= MAX_DEPTH {
            self.fault = Fault::Resource;
            return Inner {
                status: Status::Halt(ST_OOM),
                len: 0,
            };
        }
        let level = self.depth;
        self.depth = level + 1;
        self.clear_journal(level);
        self.log_mark[level] = self.log_len;

        if spec.transfer && !spec.value.is_zero() {
            if spec.is_static {
                self.depth = level;
                return Inner {
                    status: Status::Halt(ST_STATIC),
                    len: 0,
                };
            }
            if !self.transfer(&spec.caller, &spec.storage_addr, spec.value) {
                self.rollback(level);
                self.depth = level;
                let status = if level == 0 {
                    Status::InsufficientBalance
                } else {
                    Status::Revert
                };
                return Inner { status, len: 0 };
            }
        }

        let resolved = self.resolve(&spec.code_addr);
        let inner = match resolved {
            Resolve::Empty => Inner {
                status: Status::Success,
                len: 0,
            },
            Resolve::Bad => Inner {
                status: Status::BadCode,
                len: 0,
            },
            Resolve::Precompile(id) => self.run_precompile(id, &spec, out),
            Resolve::Sentinel(native) => self.run_native(native, &spec, out),
            Resolve::Code(slot) => self.run_bytecode(slot, &spec, out),
        };

        if matches!(inner.status, Status::Pending) {
            return inner;
        }
        self.finish(level, inner)
    }

    fn finish(&mut self, level: usize, inner: Inner) -> Inner {
        let failed = !matches!(inner.status, Status::Success);
        if failed {
            self.rollback(level);
            self.log_len = self.log_mark[level];
        } else if level == 0 {
            self.clear_journal(0);
        } else if !self.merge_journal(level, level - 1) {
            self.rollback(level);
            self.log_len = self.log_mark[level];
            self.depth = level;
            return Inner {
                status: Status::Halt(ST_OOM),
                len: 0,
            };
        }
        self.depth = level;
        // A nested bad proof fails the call instead of aborting the parent.
        if level > 0 && matches!(inner.status, Status::BadCode) {
            return Inner {
                status: Status::Revert,
                len: 0,
            };
        }
        inner
    }

    fn run_precompile(&mut self, id: u8, spec: &CallSpec, out: &mut [u8]) -> Inner {
        let mut buf = [0u8; 2048];
        let input = match copy_input(spec, &mut buf) {
            Some(s) => s,
            None => {
                return Inner {
                    status: Status::Halt(ST_OOM),
                    len: 0,
                }
            }
        };
        match precompiles::run(id, input, out) {
            PreResult::Ok(n) => Inner {
                status: Status::Success,
                len: n,
            },
            PreResult::Fail => Inner {
                status: Status::Revert,
                len: 0,
            },
        }
    }

    fn run_native(&mut self, id: u32, spec: &CallSpec, out: &mut [u8]) -> Inner {
        let func = match self.natives.iter().find(|n| n.used && n.id == id) {
            Some(n) => n.func,
            None => {
                self.fault = Fault::BadSentinel;
                return Inner {
                    status: Status::BadCode,
                    len: 0,
                };
            }
        };
        let mut buf = [0u8; 2048];
        let input = match copy_input(spec, &mut buf) {
            Some(s) => s,
            None => {
                return Inner {
                    status: Status::Halt(ST_OOM),
                    len: 0,
                }
            }
        };
        let ctx = NativeCtx {
            caller: &spec.caller,
            address: &spec.storage_addr,
            value: &spec.value.0,
            input,
            is_static: spec.is_static,
        };
        match func(&ctx, out) {
            Ok(n) => Inner {
                status: Status::Success,
                len: n,
            },
            Err(()) => Inner {
                status: Status::Revert,
                len: 0,
            },
        }
    }

    fn run_bytecode(&mut self, slot: usize, spec: &CallSpec, out: &mut [u8]) -> Inner {
        #[cfg(not(target_arch = "arm"))]
        {
            let _ = (slot, spec, out);
            return Inner {
                status: Status::Halt(0xEE),
                len: 0,
            };
        }
        #[cfg(target_arch = "arm")]
        {
            let level = self.depth - 1;
            let pool = unsafe { &mut *self.pool };
            let codes = unsafe { &mut *self.codes };
            let meta = codes.meta[slot];
            let code_ptr = codes.buf[slot].as_ptr();
            let code_len = meta.len as u32;
            if code_len as usize > MAX_CODE {
                return Inner {
                    status: Status::Halt(ST_OOM),
                    len: 0,
                };
            }
            let jd_len = (code_len as usize + 7) / 8;
            let jd_len = jd_len.min(JUMPDEST_BYTES);
            pool.mem[level].fill(0);
            pool.stack[level].fill(0);
            pool.ret[level].fill(0);
            pool.scratch[level].fill(0);
            pool.aux[level].fill(0);
            pool.jumpdest[level].fill(0);

            let mut frame = EvmFrame {
                code: code_ptr,
                code_len,
                input: spec.input,
                input_len: spec.input_len as u32,
                memory: pool.mem[level].as_mut_ptr(),
                memory_cap: MEM_LIMIT as u32,
                memory_len: 0,
                stack: pool.stack[level].as_mut_ptr(),
                stack_cap: STACK_WORDS as u32,
                stack_len: 0,
                jumpdest: pool.jumpdest[level].as_mut_ptr(),
                jumpdest_len: jd_len as u32,
                scratch: pool.scratch[level].as_mut_ptr(),
                ret_buf: pool.ret[level].as_mut_ptr(),
                ret_cap: RET_BYTES as u32,
                ret_len: 0,
                returndata: pool.ret[level].as_mut_ptr(),
                returndata_cap: RET_BYTES as u32,
                returndata_len: 0,
                aux: pool.aux[level].as_mut_ptr(),
                status: 0,
                pc: 0,
                static_flag: if spec.is_static { 1 } else { 0 },
                _pad: level as u32,
                address: spec.storage_addr,
                caller: spec.caller,
                origin: spec.origin,
                value: spec.value.0,
            };
            // Nested calls split `ret` between RETURN output and returndata, with
            // each capped at RET_BYTES/2. A top-level RETURN may use the full
            // RET_BYTES output buffer; its returndata tail remains capped at half.
            let split = RET_BYTES / 2;
            let return_cap = if level == 0 { RET_BYTES } else { split };
            frame.ret_cap = return_cap as u32;
            frame.returndata = unsafe { pool.ret[level].as_mut_ptr().add(split) };
            frame.returndata_cap = split as u32;

            let saved_slot = self.active_slot;
            self.active_slot = slot;
            self.code_slot[level] = slot;
            // A nested exec replaces these. Put the caller's mode back before
            // returning, so the caller's yield snapshot is its own stream.
            #[cfg(target_arch = "arm")]
            let saved_mode = unsafe {
                (
                    core::ptr::read_volatile(&evm_succ),
                    core::ptr::read_volatile(&evm_jumpmap),
                    core::ptr::read_volatile(&evm_stream),
                    core::ptr::read_volatile(&evm_paged),
                )
            };
            self.bind_image(slot, level);
            let req = self.yield_req;
            let host = EvmHost {
                sload: ffi_sload,
                sstore: ffi_sstore,
                keccak: ffi_keccak,
                f1600: ffi_f1600,
                call: ffi_call,
                query: ffi_query,
                log: ffi_log,
                trace: if self.trace_on { ffi_trace as usize } else { 0 },
                user: self as *mut Machine as *mut c_void,
            };
            let saved = self.active;
            let st = unsafe {
                let pool = &mut *self.pool;
                pool.frames[level] = frame;
                pool.hosts[level] = host;
                let fp = pool.frames.as_mut_ptr().add(level);
                let hp = pool.hosts.as_ptr().add(level);
                self.active = fp;
                evm_exec(fp, hp)
            };
            #[cfg(target_arch = "arm")]
            unsafe {
                core::ptr::write_volatile(&mut evm_succ, saved_mode.0);
                core::ptr::write_volatile(&mut evm_jumpmap, saved_mode.1);
                core::ptr::write_volatile(&mut evm_stream, saved_mode.2);
                core::ptr::write_volatile(&mut evm_paged, saved_mode.3);
            }
            self.active = saved;
            if st != ST_PENDING {
                self.active_slot = saved_slot;
                self.release_scratch(level);
            }
            if st == ST_PENDING {
                self.acts[level] = Act {
                    used: true,
                    pending: true,
                    out: out.as_mut_ptr(),
                    out_cap: out.len(),
                    req,
                    level,
                    split,
                };
                return Inner {
                    status: Status::Pending,
                    len: 0,
                };
            }
            self.acts[level].used = false;
            self.acts[level].pending = false;
            let n = pool.frames[level].ret_len as usize;
            let n = core::cmp::min(n, out.len());
            let n = core::cmp::min(n, return_cap);
            out[..n].copy_from_slice(&pool.ret[level][..n]);
            let status = map_status(st);
            let len = if matches!(status, Status::Success | Status::Revert) {
                n
            } else {
                0
            };
            Inner { status, len }
        }
    }

    fn resolve(&mut self, addr: &[u8; 20]) -> Resolve {
        if let Some(id) = precompiles::id_of(addr) {
            return Resolve::Precompile(id);
        }
        let codes = unsafe { &*self.codes };
        for (i, m) in codes.meta.iter().enumerate() {
            if m.used && m.addr == *addr {
                return if m.kind == 2 {
                    Resolve::Sentinel(m.native)
                } else {
                    Resolve::Code(i)
                };
            }
        }
        static mut RESOLVE_WIN: [u8; CODE_WINDOW] = [0; CODE_WINDOW];
        let window = unsafe { &mut *core::ptr::addr_of_mut!(RESOLVE_WIN) };
        let mut proof = [0u8; MAX_PROOF];
        let mut code_len: u32 = 0;
        let mut proof_len: u32 = 0;
        let rc = (self.fetch)(
            self.ext,
            addr.as_ptr(),
            window.as_mut_ptr(),
            CODE_WINDOW as u32,
            &mut code_len,
            proof.as_mut_ptr(),
            MAX_PROOF as u32,
            &mut proof_len,
        );
        let source = take_code_source();
        if rc == 1 {
            return Resolve::Empty;
        }
        if rc != 0 || code_len as usize > MAX_CODE || proof_len as usize > MAX_PROOF {
            self.fault = Fault::Resource;
            return Resolve::Bad;
        }
        let full_len = code_len as usize;
        let owned;
        let code: &[u8] = if let Some((ptr, n)) = source {
            if n != full_len || ptr.is_null() {
                self.fault = Fault::Resource;
                return Resolve::Bad;
            }
            owned = unsafe { core::slice::from_raw_parts(ptr, n) };
            owned
        } else if full_len <= window.len() {
            &window[..full_len]
        } else {
            self.fault = Fault::Resource;
            return Resolve::Bad;
        };
        let proof = &proof[..proof_len as usize];
        if !self.verify(addr, code, proof) {
            self.fault = Fault::BadProof;
            return Resolve::Bad;
        }
        let (kind, native) = classify(code, &self.natives);
        if kind == 0 {
            self.fault = Fault::BadSentinel;
            return Resolve::Bad;
        }
        let hash = keccak(code);
        // Approved LWE artifacts have stable full-code backing and share a small
        // test store. Other contracts retain the sealed-tail path and its tests.
        #[cfg(feature = "lwe-m4")]
        let stable_lwe = addr[0] == 0xB0 && matches!(addr[19], 1 | 2 | 3);
        #[cfg(not(feature = "lwe-m4"))]
        let stable_lwe = false;
        if full_len > CODE_WINDOW && !stable_lwe && self.seal_code_tail(addr, code).is_err() {
            self.fault = Fault::Resource;
            return Resolve::Bad;
        }
        let codes = unsafe { &mut *self.codes };
        let slot = match codes.meta.iter().position(|m| !m.used) {
            Some(i) => i,
            None => {
                self.fault = Fault::Resource;
                return Resolve::Bad;
            }
        };
        let keep = full_len.min(CODE_WINDOW);
        codes.buf[slot][..keep].copy_from_slice(&code[..keep]);
        let (backing, backing_len) = if full_len > CODE_WINDOW {
            (code.as_ptr(), full_len as u32)
        } else {
            (core::ptr::null(), 0)
        };
        codes.meta[slot] = CodeMeta {
            used: true,
            kind,
            native,
            len: full_len as u16,
            win: 0,
            addr: *addr,
            hash,
            backing,
            backing_len,
        };
        if kind == 2 {
            Resolve::Sentinel(native)
        } else {
            Resolve::Code(slot)
        }
    }

    fn verify(&self, addr: &[u8; 20], code: &[u8], proof: &[u8]) -> bool {
        let merkle_ok = merkle::verify(&self.root, addr, code, proof);
        let custom_ok = self.custom.map(|f| f(addr, code, proof)).unwrap_or(false);
        match self.mode {
            VerifyMode::Merkle => merkle_ok,
            VerifyMode::Custom => custom_ok,
            VerifyMode::Both => merkle_ok && custom_ok,
        }
    }

    fn transfer(&mut self, from: &[u8; 20], to: &[u8; 20], value: Word) -> bool {
        if value.is_zero() || from == to {
            return true;
        }
        let fb = self.balance_of(from);
        if word::lt(&fb, &value) {
            return false;
        }
        let tb = self.balance_of(to);
        let (fb2, under) = word::sub(&fb, &value);
        let (tb2, over) = word::add(&tb, &value);
        if under || over {
            return false;
        }
        if !self.journal_bal(from, fb) || !self.journal_bal(to, tb) {
            self.fault = Fault::Resource;
            return false;
        }
        if !self.set_balance(from, fb2) || !self.set_balance(to, tb2) {
            self.fault = Fault::Resource;
            return false;
        }
        true
    }

    fn journal_bal(&mut self, addr: &[u8; 20], prev: Word) -> bool {
        let level = self.depth - 1;
        let row = &mut self.bal_j[level];
        for e in row.iter() {
            if e.used && e.addr == *addr {
                return true;
            }
        }
        for e in row.iter_mut() {
            if !e.used {
                *e = BalJ {
                    used: true,
                    addr: *addr,
                    prev,
                };
                return true;
            }
        }
        false
    }

    fn set_balance(&mut self, addr: &[u8; 20], val: Word) -> bool {
        for ent in self.bals.iter_mut() {
            if ent.used && ent.addr == *addr {
                ent.val = val;
                return true;
            }
        }
        for ent in self.bals.iter_mut() {
            if !ent.used {
                *ent = BalEnt {
                    used: true,
                    addr: *addr,
                    val,
                };
                return true;
            }
        }
        false
    }

    fn load_plain(&mut self, addr: &[u8; 20], slot: &[u8; 32]) -> Result<[u8; 32], ()> {
        let key = storage::map_key(addr, slot);
        self.load_keyed(&key, addr, slot)
    }

    fn load_keyed(
        &mut self,
        key: &[u8; 32],
        addr: &[u8; 20],
        slot: &[u8; 32],
    ) -> Result<[u8; 32], ()> {
        if let Some(v) = self.cache_get(key) {
            return Ok(v);
        }
        let mut rec = [0u8; RECORD_SEALED + 8];
        let mut got: u32 = 0;
        let rc = (self.read)(
            self.ext,
            key.as_ptr(),
            rec.as_mut_ptr(),
            rec.len() as u32,
            &mut got,
        );
        let plain = if rc == 1 {
            [0u8; 32]
        } else if rc != 0 {
            return Err(());
        } else {
            storage::open(self.enc_key.as_ref(), key, addr, slot, &rec[..got as usize])?
        };
        self.cache_put(*key, plain);
        Ok(plain)
    }

    fn store_plain(&mut self, addr: &[u8; 20], slot: &[u8; 32], val: &[u8; 32]) -> Result<(), ()> {
        let key = storage::map_key(addr, slot);
        self.store_keyed(&key, addr, slot, val, true)
    }

    fn store_keyed(
        &mut self,
        key: &[u8; 32],
        addr: &[u8; 20],
        slot: &[u8; 32],
        val: &[u8; 32],
        journal: bool,
    ) -> Result<(), ()> {
        let prev = self.load_keyed(key, addr, slot)?;
        if journal {
            if self.depth == 0 {
                return Err(());
            }
            let level = self.depth - 1;
            if !journal_store(&mut self.store_j[level], key, &prev, addr, slot) {
                self.fault = Fault::Resource;
                return Err(());
            }
        }
        self.cache_put(*key, *val);
        let mut rec = [0u8; RECORD_SEALED];
        let n = storage::seal(self.enc_key.as_ref(), key, addr, slot, val, &mut rec)?;
        let rc = (self.write)(self.ext, key.as_ptr(), rec.as_ptr(), n as u32);
        if rc != 0 {
            Err(())
        } else {
            Ok(())
        }
    }

    fn seal_code_tail(&mut self, addr: &[u8; 20], full: &[u8]) -> Result<(), ()> {
        let mut off = CODE_WINDOW;
        while off < full.len() {
            let mut page = [0u8; 32];
            let n = (full.len() - off).min(32);
            page[..n].copy_from_slice(&full[off..off + n]);
            let index = (off / 32) as u32;
            let key = storage::code_key(addr, index);
            let slot = storage::page_slot(b"evm.code.v1", index);
            self.store_keyed(&key, addr, &slot, &page, false)?;
            off += 32;
        }
        Ok(())
    }

    fn release_scratch(&mut self, level: usize) {
        if self.scratch_busy && self.scratch_level == level {
            self.scratch_busy = false;
        }
    }

    fn cache_get(&mut self, key: &[u8; 32]) -> Option<[u8; 32]> {
        self.clock = self.clock.wrapping_add(1);
        for s in self.slots.iter_mut() {
            if s.used && s.key == *key {
                s.clock = self.clock;
                return Some(s.val);
            }
        }
        None
    }

    fn cache_put(&mut self, key: [u8; 32], val: [u8; 32]) {
        self.clock = self.clock.wrapping_add(1);
        for s in self.slots.iter_mut() {
            if s.used && s.key == key {
                s.val = val;
                s.clock = self.clock;
                return;
            }
        }
        let mut slot = 0;
        let mut best = u32::MAX;
        let mut free = None;
        for (i, s) in self.slots.iter().enumerate() {
            if !s.used {
                free = Some(i);
                break;
            }
            if s.clock < best {
                best = s.clock;
                slot = i;
            }
        }
        let i = free.unwrap_or(slot);
        self.slots[i] = SlotEnt {
            used: true,
            clock: self.clock,
            key,
            val,
        };
    }

    fn clear_journal(&mut self, level: usize) {
        for e in self.store_j[level].iter_mut() {
            e.used = false;
        }
        for e in self.bal_j[level].iter_mut() {
            e.used = false;
        }
    }

    fn rollback(&mut self, level: usize) {
        let entries: [StoreJ; JOURNAL_SLOTS] = self.store_j[level];
        for e in entries {
            if !e.used {
                continue;
            }
            self.cache_put(e.key, e.prev);
            let mut rec = [0u8; RECORD_SEALED];
            if let Ok(n) = storage::seal(
                self.enc_key.as_ref(),
                &e.key,
                &e.addr,
                &e.slot,
                &e.prev,
                &mut rec,
            ) {
                let _ = (self.write)(self.ext, e.key.as_ptr(), rec.as_ptr(), n as u32);
            }
        }
        let bals: [BalJ; BAL_JOURNAL] = self.bal_j[level];
        for e in bals {
            if e.used {
                let _ = self.set_balance(&e.addr, e.prev);
            }
        }
        self.clear_journal(level);
    }

    fn merge_journal(&mut self, child: usize, parent: usize) -> bool {
        let mut store_need = 0;
        for e in &self.store_j[child] {
            if e.used
                && !self.store_j[parent]
                    .iter()
                    .any(|p| p.used && p.key == e.key)
            {
                store_need += 1;
            }
        }
        let store_free = self.store_j[parent].iter().filter(|e| !e.used).count();
        let mut bal_need = 0;
        for e in &self.bal_j[child] {
            if e.used
                && !self.bal_j[parent]
                    .iter()
                    .any(|p| p.used && p.addr == e.addr)
            {
                bal_need += 1;
            }
        }
        let bal_free = self.bal_j[parent].iter().filter(|e| !e.used).count();
        if store_need > store_free || bal_need > bal_free {
            self.fault = Fault::Resource;
            return false;
        }
        for i in 0..JOURNAL_SLOTS {
            if !self.store_j[child][i].used {
                continue;
            }
            let e = self.store_j[child][i];
            let _ = journal_store(&mut self.store_j[parent], &e.key, &e.prev, &e.addr, &e.slot);
        }
        for i in 0..BAL_JOURNAL {
            if !self.bal_j[child][i].used {
                continue;
            }
            let e = self.bal_j[child][i];
            let row = &mut self.bal_j[parent];
            if row.iter().any(|x| x.used && x.addr == e.addr) {
                continue;
            }
            if let Some(slot) = row.iter_mut().find(|x| !x.used) {
                *slot = e;
            }
        }
        self.clear_journal(child);
        true
    }
}

fn journal_store(
    row: &mut [StoreJ],
    key: &[u8; 32],
    prev: &[u8; 32],
    addr: &[u8; 20],
    slot: &[u8; 32],
) -> bool {
    for e in row.iter() {
        if e.used && e.key == *key {
            return true;
        }
    }
    for e in row.iter_mut() {
        if !e.used {
            *e = StoreJ {
                used: true,
                key: *key,
                prev: *prev,
                addr: *addr,
                slot: *slot,
            };
            return true;
        }
    }
    false
}

fn copy_input<'a>(spec: &CallSpec, buf: &'a mut [u8; 2048]) -> Option<&'a [u8]> {
    if spec.input_len > buf.len() {
        return None;
    }
    let n = spec.input_len;
    if n > 0 {
        if spec.input.is_null() {
            return None;
        }
        unsafe {
            core::ptr::copy_nonoverlapping(spec.input, buf.as_mut_ptr(), n);
        }
    }
    Some(&buf[..n])
}

fn native_unset(_ctx: &NativeCtx, _out: &mut [u8]) -> Result<usize, ()> {
    Err(())
}

fn classify(code: &[u8], natives: &[NativeEnt]) -> (u8, u32) {
    if code.len() >= 8 && code[..4] == SENTINEL_PREFIX {
        let id = u32::from_be_bytes(code[4..8].try_into().unwrap());
        if natives.iter().any(|n| n.used && n.id == id) {
            return (2, id);
        }
        return (0, id);
    }
    (1, 0)
}

enum Resolve {
    Empty,
    Bad,
    Precompile(u8),
    Sentinel(u32),
    Code(usize),
}

fn map_status(st: u32) -> Status {
    match st {
        ST_OK => Status::Success,
        ST_REVERT => Status::Revert,
        ST_PENDING => Status::Pending,
        other => Status::Halt(other),
    }
}

#[cfg(target_arch = "arm")]
#[repr(C)]
struct YieldSlot {
    tag: u32,
    pc: u32,
    depth: u32,
    _pad: u32,
    frame: u32,
    host: u32,
    _pad2: u32,
    _pad3: u32,
}

#[cfg(target_arch = "arm")]
extern "C" {
    fn evm_exec(frame: *mut EvmFrame, host: *const EvmHost) -> u32;
    fn evm_resume(frame: *mut EvmFrame, host: *const EvmHost) -> u32;
    static evm_yield: [YieldSlot; MAX_DEPTH];
    static mut evm_succ: u32;
    static mut evm_stream: u32;
    static mut evm_jumpmap: u32;
    static mut evm_paged: u32;
    static evm_thr_table: [u32; 256];
}

#[cfg(target_arch = "arm")]
static mut THREAD_BUF: [u32; THREAD_BYTES / 4] = [0; THREAD_BYTES / 4];

pub type AotLookup = fn(&[u8; 32]) -> Option<(*const u32, *const u32)>;

static mut AOT_LOOKUP: Option<AotLookup> = None;
static mut CODE_SRC: *const u8 = core::ptr::null();
static mut CODE_SRC_LEN: usize = 0;

/// The fetch callback sets this to the stable bytes it copied from.
pub fn set_code_source(ptr: *const u8, len: usize) {
    unsafe {
        CODE_SRC = ptr;
        CODE_SRC_LEN = len;
    }
}

fn take_code_source() -> Option<(*const u8, usize)> {
    unsafe {
        let ptr = CODE_SRC;
        let len = CODE_SRC_LEN;
        CODE_SRC = core::ptr::null();
        CODE_SRC_LEN = 0;
        if ptr.is_null() || len == 0 {
            None
        } else {
            Some((ptr, len))
        }
    }
}

/// Flash streams produced by the firmware build. Absent on the host.
pub fn set_aot_lookup(lookup: AotLookup) {
    unsafe { AOT_LOOKUP = Some(lookup) }
}

#[cfg(target_arch = "arm")]
impl Machine {
    fn bind_image(&mut self, slot: usize, level: usize) {
        let meta = unsafe { (*self.codes).meta[slot] };
        let paged = meta.len as usize > CODE_WINDOW;
        unsafe {
            core::ptr::write_volatile(&mut evm_paged, if paged { 1 } else { 0 });
            core::ptr::write_volatile(&mut evm_stream, 0);
            core::ptr::write_volatile(&mut evm_jumpmap, 0);
        }
        if paged {
            if let Some(full) = self.full_code(slot) {
                let mut bits = [0u8; JUMPDEST_BYTES];
                thread::mark_jumpdests(full, &mut bits);
                let n = full.len().div_ceil(8).min(JUMPDEST_BYTES);
                unsafe {
                    core::ptr::copy_nonoverlapping(
                        bits.as_ptr(),
                        (*self.pool).jumpdest[level].as_mut_ptr(),
                        n,
                    );
                }
            }
        }
        if meta.kind != 1 || meta.len == 0 || self.trace_on {
            return;
        }
        if let Some(full) = self.full_code(slot) {
            if thread::is_sentinel(full) {
                return;
            }
        }
        if let Some(lookup) = unsafe { AOT_LOOKUP } {
            if let Some((stream, map)) = lookup(&meta.hash) {
                unsafe {
                    core::ptr::write_volatile(&mut evm_stream, stream as u32);
                    core::ptr::write_volatile(&mut evm_jumpmap, map as u32);
                }
                return;
            }
        }
        if self.scratch_busy {
            return;
        }
        let Some((ptr, len)) = self.full_code(slot).map(|full| (full.as_ptr(), full.len())) else {
            return;
        };
        let full = unsafe { core::slice::from_raw_parts(ptr, len) };
        if !thread::fits(full) {
            return;
        }
        if self.materialize(full) {
            self.scratch_busy = true;
            self.scratch_level = level;
        }
    }

    fn materialize(&mut self, code: &[u8]) -> bool {
        let n = thread::count(code);
        let stream_bytes = n * 4;
        let map_bytes = code.len() * 4;
        if stream_bytes + map_bytes > THREAD_BYTES || n == 0 {
            return false;
        }
        unsafe {
            let buf = THREAD_BUF.as_mut_ptr() as *mut u8;
            let stream = buf as *mut u32;
            let map = buf.add(stream_bytes) as *mut u32;
            core::ptr::write_bytes(map, 0, code.len());
            let mut pc = 0usize;
            let mut i = 0usize;
            while pc < code.len() {
                let op = code[pc];
                let handler = evm_thr_table[op as usize];
                stream.add(i).write(handler);
                map.add(pc).write(stream.add(i) as u32);
                i += 1;
                let step = if (0x60..=0x7f).contains(&op) {
                    1 + (op - 0x5f) as usize
                } else {
                    1
                };
                let next = pc + step;
                if next <= pc || next > code.len() {
                    break;
                }
                pc = next;
            }
            core::ptr::write_volatile(&mut evm_stream, stream as u32);
            core::ptr::write_volatile(&mut evm_jumpmap, map as u32);
        }
        true
    }

    fn deepest_pending(&self) -> Option<usize> {
        (0..MAX_DEPTH)
            .rev()
            .find(|&i| self.acts[i].used && self.acts[i].pending)
    }

    fn service_pending(&mut self) -> bool {
        let Some(level) = self.deepest_pending() else {
            return false;
        };
        let tag = unsafe { evm_yield[level].tag };
        if tag == YIELD_CALL {
            return true;
        }
        if tag != YIELD_SLOAD {
            return false;
        }
        let Some(io) = self.pending_io else {
            return false;
        };
        if let Some(fill) = self.fulfill {
            let user = self.fulfill_user;
            fill(user, &io);
            let mut word = [0u8; 32];
            unsafe { core::ptr::copy_nonoverlapping(io.out, word.as_mut_ptr(), 32) };
            self.note_loaded(&io.addr, &io.slot, &word);
            self.pending_io = None;
            return true;
        }
        match self.load_plain(&io.addr, &io.slot) {
            Ok(v) => {
                unsafe { core::ptr::copy_nonoverlapping(v.as_ptr(), io.out, 32) };
                self.pending_io = None;
                true
            }
            Err(()) => false,
        }
    }

    fn resume_deepest(&mut self) -> Inner {
        let Some(level) = self.deepest_pending() else {
            return Inner {
                status: Status::Halt(ST_HOST),
                len: 0,
            };
        };
        self.active_slot = self.code_slot[level];
        let st = unsafe {
            let pool = &mut *self.pool;
            let fp = pool.frames.as_mut_ptr().add(level);
            let hp = pool.hosts.as_ptr().add(level);
            self.active = fp;
            evm_resume(fp, hp)
        };
        if st != ST_PENDING {
            self.release_scratch(level);
        }
        self.harvest(level, st)
    }

    fn harvest(&mut self, level: usize, st: u32) -> Inner {
        if st == ST_PENDING {
            return Inner {
                status: Status::Pending,
                len: 0,
            };
        }
        let act = self.acts[level];
        let pool = unsafe { &mut *self.pool };
        let n = pool.frames[level].ret_len as usize;
        let n = n.min(act.out_cap).min(act.split);
        if n > 0 && !act.out.is_null() {
            unsafe {
                core::ptr::copy_nonoverlapping(pool.ret[level].as_ptr(), act.out, n);
            }
        }
        let status = map_status(st);
        let len = if matches!(status, Status::Success | Status::Revert) {
            n
        } else {
            0
        };
        self.acts[level].used = false;
        self.acts[level].pending = false;
        let inner = self.finish(act.level, Inner { status, len });
        if !act.req.is_null() {
            let success = matches!(inner.status, Status::Success);
            let nlen = if matches!(inner.status, Status::Success | Status::Revert) {
                inner.len
            } else {
                0
            };
            unsafe {
                (*act.req).success = if success { 1 } else { 0 };
                (*act.req).ret_len = nlen as u32;
                if act.level > 0 {
                    (*self.pool).frames[act.level - 1].returndata_len = nlen as u32;
                }
            }
        }
        if self.deepest_pending().is_some() {
            return Inner {
                status: Status::Pending,
                len: 0,
            };
        }
        inner
    }
}

extern "C" fn ffi_sload(user: *mut c_void, addr: *const u8, slot: *const u8, out: *mut u8) -> i32 {
    let m = unsafe { &mut *(user as *mut Machine) };
    let mut a = [0u8; 20];
    let mut s = [0u8; 32];
    unsafe {
        core::ptr::copy_nonoverlapping(addr, a.as_mut_ptr(), 20);
        core::ptr::copy_nonoverlapping(slot, s.as_mut_ptr(), 32);
    }
    if m.yield_reads {
        let key = storage::map_key(&a, &s);
        if let Some(v) = m.cache_get(&key) {
            unsafe { core::ptr::copy_nonoverlapping(v.as_ptr(), out, 32) };
            return 0;
        }
        m.yield_reads = false;
        m.pending_io = Some(PendingIo {
            tag: YIELD_SLOAD,
            addr: a,
            slot: s,
            out,
            len: 32,
        });
        return 1;
    }
    match m.load_plain(&a, &s) {
        Ok(v) => {
            unsafe { core::ptr::copy_nonoverlapping(v.as_ptr(), out, 32) };
            0
        }
        Err(()) => -1,
    }
}

extern "C" fn ffi_sstore(
    user: *mut c_void,
    addr: *const u8,
    slot: *const u8,
    val: *const u8,
) -> i32 {
    let m = unsafe { &mut *(user as *mut Machine) };
    if !m.active.is_null() && unsafe { (*m.active).static_flag } != 0 {
        return -7;
    }
    let mut a = [0u8; 20];
    let mut s = [0u8; 32];
    let mut v = [0u8; 32];
    unsafe {
        core::ptr::copy_nonoverlapping(addr, a.as_mut_ptr(), 20);
        core::ptr::copy_nonoverlapping(slot, s.as_mut_ptr(), 32);
        core::ptr::copy_nonoverlapping(val, v.as_mut_ptr(), 32);
    }
    if m.store_plain(&a, &s, &v).is_err() {
        -1
    } else {
        0
    }
}

extern "C" fn ffi_keccak(user: *mut c_void, data: *const u8, len: u32, out: *mut u8) -> i32 {
    let _ = user;
    let bytes = unsafe { core::slice::from_raw_parts(data, len as usize) };
    let h = keccak(bytes);
    unsafe { core::ptr::copy_nonoverlapping(h.as_ptr(), out, 32) };
    0
}

extern "C" fn ffi_f1600(user: *mut c_void, state: *mut u8) -> i32 {
    let _ = user;
    let bytes = unsafe { core::slice::from_raw_parts_mut(state, 200) };
    let mut buf = [0u8; 200];
    buf.copy_from_slice(bytes);
    crate::keccak::permute(&mut buf);
    bytes.copy_from_slice(&buf);
    0
}

extern "C" fn ffi_call(user: *mut c_void, req: *mut EvmCallRequest) -> i32 {
    let m = unsafe { &mut *(user as *mut Machine) };
    let parent = unsafe { &*m.active };
    let kind = unsafe { (*req).kind };
    let addr = unsafe { (*req).addr };
    let value = Word(unsafe { (*req).value });
    let input = unsafe { (*req).input };
    let input_len = unsafe { (*req).input_len } as usize;
    let is_static = parent.static_flag != 0 || kind == 1;
    if kind == 0 && is_static && !value.is_zero() {
        return -7;
    }
    let spec = if kind == 2 {
        CallSpec {
            code_addr: addr,
            storage_addr: parent.address,
            caller: parent.caller,
            origin: parent.origin,
            value: Word(parent.value),
            input,
            input_len,
            is_static,
            transfer: false,
        }
    } else {
        CallSpec {
            code_addr: addr,
            storage_addr: addr,
            caller: parent.address,
            origin: parent.origin,
            value,
            input,
            input_len,
            is_static,
            transfer: kind == 0,
        }
    };
    let ret_buf = unsafe { (*req).ret_buf };
    let ret_cap = unsafe { (*req).ret_cap } as usize;
    let out = unsafe { core::slice::from_raw_parts_mut(ret_buf, ret_cap) };
    let saved_req = m.yield_req;
    m.yield_req = req;
    let inner = m.exec(spec, out);
    m.yield_req = saved_req;
    if matches!(inner.status, Status::Pending) {
        return 1;
    }
    let success = matches!(inner.status, Status::Success);
    let len = if matches!(inner.status, Status::Success | Status::Revert) {
        inner.len
    } else {
        0
    };
    unsafe {
        (*req).success = if success { 1 } else { 0 };
        (*req).ret_len = len as u32;
        if !m.active.is_null() {
            // active was restored to the parent by the nested exec's caller,
            // which is this frame's run_bytecode. ffi_call is that caller,
            // and exec restores depth but the parent run_bytecode set active
            // and has not restored it yet. So active is still the parent.
            (*m.active).returndata_len = len as u32;
        }
    }
    // A child halt fails the call. It does not halt the caller. The only
    // caller-halting case (value in a static frame) returned before exec.
    0
}

extern "C" fn ffi_query(user: *mut c_void, q: *mut EvmQuery) -> i32 {
    let m = unsafe { &mut *(user as *mut Machine) };
    let kind = unsafe { (*q).kind };
    let addr = unsafe { (*q).addr };
    let offset = unsafe { (*q).offset } as usize;
    let length = unsafe { (*q).length } as usize;
    let buf = unsafe { (*q).buf };
    let mut word = [0u8; 32];
    let ok = match kind {
        Q_BALANCE => {
            word = m.balance_of(&addr).0;
            true
        }
        Q_SELFBALANCE => {
            let a = unsafe { (*m.active).address };
            word = m.balance_of(&a).0;
            true
        }
        Q_EXTCODESIZE => {
            word = Word::from_u64(m.code_size(&addr) as u64).0;
            true
        }
        Q_EXTCODEHASH => {
            word = m.code_hash(&addr);
            true
        }
        Q_EXTCODECOPY => {
            if buf.is_null() {
                false
            } else {
                let dst = unsafe { core::slice::from_raw_parts_mut(buf, length) };
                m.copy_code(&addr, offset, dst);
                true
            }
        }
        Q_TIMESTAMP => {
            word = Word::from_u64(m.timestamp).0;
            true
        }
        Q_NUMBER => {
            word = Word::from_u64(m.number).0;
            true
        }
        Q_CHAINID => {
            word = Word::from_u64(m.chain_id).0;
            true
        }
        Q_COINBASE => {
            word = word::address_word(&m.coinbase).0;
            true
        }
        _ => false,
    };
    unsafe {
        (*q).out_word = word;
        (*q).ok = if ok { 1 } else { 0 };
    }
    if ok {
        0
    } else {
        -1
    }
}

extern "C" fn ffi_log(user: *mut c_void, req: *const EvmLogRequest) -> i32 {
    let m = unsafe { &mut *(user as *mut Machine) };
    if !m.active.is_null() && unsafe { (*m.active).static_flag } != 0 {
        return -7;
    }
    if m.log_len >= LOG_SLOTS {
        return -1;
    }
    let ntopics = unsafe { (*req).ntopics } as usize;
    if ntopics > 4 {
        return -1;
    }
    let off = unsafe { (*req).data_off } as usize;
    let len = unsafe { (*req).data_len } as usize;
    let mut log = Log {
        addr: unsafe { (*m.active).address },
        ntopics: ntopics as u8,
        topics: [[0; 32]; 4],
        data: [0; LOG_DATA],
        data_len: 0,
    };
    let topics = unsafe { &(*req).topics };
    for i in 0..ntopics {
        log.topics[i].copy_from_slice(&topics[i * 32..i * 32 + 32]);
    }
    if len > 0 && !m.active.is_null() {
        let mem_len = unsafe { (*m.active).memory_len } as usize;
        let n = core::cmp::min(len, LOG_DATA);
        if off + n <= mem_len && m.read_mem(off, &mut log.data[..n]) == 0 {
            log.data_len = n;
        }
    }
    let i = m.log_len;
    m.logs[i] = log;
    m.log_len += 1;
    0
}

#[no_mangle]
pub extern "C" fn evm_on_page(user: *mut c_void, op: u32, a: u32, b: u32, extra: *mut u8) -> i32 {
    if user.is_null() {
        return -1;
    }
    let m = unsafe { &mut *(user as *mut Machine) };
    match op {
        1 => m.ensure_code(a, b),
        2 => {
            if extra.is_null() && b != 0 {
                return -1;
            }
            let dst = unsafe { core::slice::from_raw_parts_mut(extra, b as usize) };
            m.read_mem(a as usize, dst)
        }
        3 => {
            if extra.is_null() && b != 0 {
                return -1;
            }
            let src = unsafe { core::slice::from_raw_parts(extra, b as usize) };
            m.write_mem(a as usize, src)
        }
        4 => 0,
        5 => m.copy_code_into(a as usize, b as usize, extra as usize),
        _ => -1,
    }
}

extern "C" fn ffi_trace(user: *mut c_void, pc: u32, op: u32) {
    let m = unsafe { &*(user as *const Machine) };
    if let Some(hook) = m.trace_hook {
        hook(pc, op);
    }
}

impl Machine {
    fn code_size(&mut self, addr: &[u8; 20]) -> usize {
        if precompiles::id_of(addr).is_some() {
            return 0;
        }
        match self.ensure_cached(addr) {
            Some(i) => unsafe { (*self.codes).meta[i].len as usize },
            None => 0,
        }
    }

    fn code_hash(&mut self, addr: &[u8; 20]) -> [u8; 32] {
        if precompiles::id_of(addr).is_some() {
            return self.empty_hash;
        }
        match self.ensure_cached(addr) {
            Some(i) => unsafe { (*self.codes).meta[i].hash },
            None => [0u8; 32],
        }
    }

    fn copy_code(&mut self, addr: &[u8; 20], offset: usize, dst: &mut [u8]) {
        dst.fill(0);
        if precompiles::id_of(addr).is_some() {
            return;
        }
        let Some(i) = self.ensure_cached(addr) else {
            return;
        };
        let len = unsafe { (*self.codes).meta[i].len as usize };
        if offset >= len {
            return;
        }
        let n = core::cmp::min(dst.len(), len - offset);
        if let Some(full) = self.full_code(i) {
            dst[..n].copy_from_slice(&full[offset..offset + n]);
            return;
        }
        let mut filled = 0;
        while filled < n {
            let at = offset + filled;
            let index = (at / 32) as u32;
            let within = at % 32;
            let take = (32 - within).min(n - filled);
            let page = self.code_page(i, index);
            dst[filled..filled + take].copy_from_slice(&page[within..within + take]);
            filled += take;
        }
    }

    fn full_code(&self, slot: usize) -> Option<&[u8]> {
        let meta = unsafe { &(*self.codes).meta[slot] };
        let len = meta.len as usize;
        if !meta.backing.is_null() && meta.backing_len as usize >= len && len > 0 {
            return Some(unsafe { core::slice::from_raw_parts(meta.backing, len) });
        }
        if len <= CODE_WINDOW {
            return Some(unsafe { &(&(*self.codes).buf[slot])[..len] });
        }
        None
    }

    fn mem_addr(&self) -> [u8; 20] {
        if self.active.is_null() {
            [0u8; 20]
        } else {
            unsafe { (*self.active).address }
        }
    }

    fn read_mem(&mut self, offset: usize, dst: &mut [u8]) -> i32 {
        if self.active.is_null() {
            return -1;
        }
        let mem = unsafe { (*self.active).memory };
        let addr = self.mem_addr();
        let mut i = 0;
        while i < dst.len() {
            let at = offset + i;
            if at < MEM_BYTES {
                let n = (MEM_BYTES - at).min(dst.len() - i);
                unsafe { core::ptr::copy_nonoverlapping(mem.add(at), dst[i..].as_mut_ptr(), n) };
                i += n;
                continue;
            }
            let index = (at / 32) as u32;
            let within = at % 32;
            let n = (32 - within).min(dst.len() - i);
            let key = storage::mem_key(&addr, index);
            let slot = storage::page_slot(b"evm.mem.v1", index);
            let page = self.load_keyed(&key, &addr, &slot).unwrap_or([0u8; 32]);
            dst[i..i + n].copy_from_slice(&page[within..within + n]);
            i += n;
        }
        0
    }

    fn write_mem(&mut self, offset: usize, src: &[u8]) -> i32 {
        if self.active.is_null() {
            return -1;
        }
        let mem = unsafe { (*self.active).memory };
        let addr = self.mem_addr();
        let mut i = 0;
        while i < src.len() {
            let at = offset + i;
            if at < MEM_BYTES {
                let n = (MEM_BYTES - at).min(src.len() - i);
                unsafe { core::ptr::copy_nonoverlapping(src[i..].as_ptr(), mem.add(at), n) };
                i += n;
                continue;
            }
            let index = (at / 32) as u32;
            let within = at % 32;
            let n = (32 - within).min(src.len() - i);
            let key = storage::mem_key(&addr, index);
            let slot = storage::page_slot(b"evm.mem.v1", index);
            let mut page = self.load_keyed(&key, &addr, &slot).unwrap_or([0u8; 32]);
            page[within..within + n].copy_from_slice(&src[i..i + n]);
            if self.store_keyed(&key, &addr, &slot, &page, true).is_err() {
                return -1;
            }
            i += n;
        }
        0
    }

    fn ensure_code(&mut self, pc: u32, span: u32) -> i32 {
        let slot = self.active_slot;
        let meta = unsafe { (*self.codes).meta[slot] };
        let len = meta.len as usize;
        if len == 0 {
            return 0;
        }
        let win = meta.win as usize;
        let pc = pc as usize;
        let end = pc.saturating_add(span as usize);
        if pc >= win && end <= win.saturating_add(CODE_WINDOW) {
            return 0;
        }
        let new_win = page::window_base(pc, span as usize, len);
        if !meta.backing.is_null() && meta.backing_len as usize >= len {
            let full = unsafe { core::slice::from_raw_parts(meta.backing, len) };
            let buf = unsafe { &mut (*self.codes).buf[slot] };
            page::fill_window(full, new_win, buf);
        } else {
            let mut off = new_win;
            unsafe { (*self.codes).buf[slot].fill(0) };
            while off < new_win + CODE_WINDOW && off < len {
                let index = (off / 32) as u32;
                let word = self.code_page(slot, index);
                let dest = off - new_win;
                let n = (len - off).min(32).min(CODE_WINDOW - dest);
                unsafe {
                    (&mut (*self.codes).buf[slot])[dest..dest + n].copy_from_slice(&word[..n]);
                }
                off += 32;
            }
        }
        unsafe {
            let ptr = (*self.codes).buf[slot].as_ptr().wrapping_sub(new_win);
            (*self.active).code = ptr;
            (*self.codes).meta[slot].win = new_win as u16;
        }
        0
    }

    fn copy_code_into(&mut self, code_off: usize, len: usize, mem_off: usize) -> i32 {
        let slot = self.active_slot;
        let addr = unsafe { (*self.codes).meta[slot].addr };
        let mut done = 0;
        while done < len {
            let n = (len - done).min(32);
            let mut tmp = [0u8; 32];
            self.copy_code(&addr, code_off + done, &mut tmp[..n]);
            if self.write_mem(mem_off + done, &tmp[..n]) != 0 {
                return -1;
            }
            done += n;
        }
        0
    }

    fn code_page(&mut self, slot: usize, index: u32) -> [u8; 32] {
        let addr = unsafe { (*self.codes).meta[slot].addr };
        let key = storage::code_key(&addr, index);
        let slot_word = storage::page_slot(b"evm.code.v1", index);
        self.load_keyed(&key, &addr, &slot_word)
            .unwrap_or([0u8; 32])
    }

    fn ensure_cached(&mut self, addr: &[u8; 20]) -> Option<usize> {
        let codes = unsafe { &*self.codes };
        for (i, m) in codes.meta.iter().enumerate() {
            if m.used && m.addr == *addr {
                return Some(i);
            }
        }
        match self.resolve(addr) {
            Resolve::Code(_) | Resolve::Sentinel(_) => {
                let codes = unsafe { &*self.codes };
                codes.meta.iter().position(|m| m.used && m.addr == *addr)
            }
            _ => None,
        }
    }
}
