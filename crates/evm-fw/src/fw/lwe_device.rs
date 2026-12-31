//! Feature-gated ML-DSA-44 device memory-layout test and native ABI.
//!
//! The persistent staged arena and each transient workspace are allocated from
//! the firmware heap.  No polynomial-sized value is returned on the stack.

use core::alloc::Layout;
use core::mem::size_of;

use cortex_m_semihosting::hprintln;
use evm_rt::machine::{Machine, NativeCtx, Outcome, VerifyMode};
use evm_rt::word::Word;
use lwe_core::mldsa44::{
    sign_pre_into, verify_pre_into, SignWorkspace, VerifyWorkspace, PKBYTES, SIGBYTES, SKBYTES,
};

use super::{be_u32, step, HEAP};

pub const ADDRESS: [u8; 20] = super::raw_addr(6);
pub const CODE: [u8; 8] = [0xFE, b'S', b'N', b'T', 0, 0, 0, 3];

const OP_LOAD: u32 = 1;
const OP_SIGN: u32 = 2;
const OP_VERIFY: u32 = 3;
const OP_READ: u32 = 4;
const SLOT_PK: u32 = 0;
const SLOT_SK: u32 = 1;
const SLOT_SIG: u32 = 2;
const SLOT_PRE: u32 = 3;
const HEADER: usize = 128;
const MAX_CHUNK: usize = 1024;
const MAX_REQUEST: usize = HEADER + MAX_CHUNK;
const PRE_CAP: usize = 256;

const TEST_PK: &[u8; PKBYTES] = include_bytes!("../../../lwe-core/testdata/mldsa44_pk.bin");
const TEST_SK: &[u8; SKBYTES] = include_bytes!("../../../lwe-core/testdata/mldsa44_sk.bin");
const TEST_SIG: &[u8; SIGBYTES] = include_bytes!("../../../lwe-core/testdata/mldsa44_sig.bin");
const TEST_PRE: [u8; 4] = [0x01, 0x00, 0x11, 0x22];

struct LweArena {
    pk: [u8; PKBYTES],
    sk: [u8; SKBYTES],
    sig: [u8; SIGBYTES],
    pre: [u8; PRE_CAP],
    pk_len: usize,
    sk_len: usize,
    sig_len: usize,
    pre_len: usize,
}

static mut ARENA: *mut LweArena = core::ptr::null_mut();

/// Allocate the persistent staged arena.  All-zero is a valid arena value.
pub fn init() -> Result<(), &'static str> {
    unsafe {
        if !core::ptr::addr_of!(ARENA).read().is_null() {
            return Ok(());
        }
        let layout = Layout::new::<LweArena>();
        let ptr = alloc::alloc::alloc_zeroed(layout) as *mut LweArena;
        if ptr.is_null() {
            return Err("lwe arena alloc");
        }
        core::ptr::addr_of_mut!(ARENA).write(ptr);
    }
    Ok(())
}

/// Wipe and release the prototype arena so the M4 arena can use the heap.
pub fn deinit() {
    unsafe {
        let ptr = core::ptr::addr_of!(ARENA).read();
        if !ptr.is_null() {
            let layout = Layout::new::<LweArena>();
            core::ptr::write_bytes(ptr, 0, layout.size());
            alloc::alloc::dealloc(ptr as *mut u8, layout);
            core::ptr::addr_of_mut!(ARENA).write(core::ptr::null_mut());
        }
    }
}

fn arena() -> &'static mut LweArena {
    unsafe { &mut *core::ptr::addr_of!(ARENA).read() }
}

/// Run a closure with zeroed heap storage, always releasing it afterwards.
///
/// # Safety
/// `T` must be valid when all bytes are zero and must not require drop.
/// This module only instantiates it for byte buffers, the arena, and the
/// polynomial workspaces.
unsafe fn with_zeroed<T, R>(f: impl FnOnce(&mut T) -> R) -> Option<R> {
    let layout = Layout::new::<T>();
    let ptr = alloc::alloc::alloc_zeroed(layout);
    if ptr.is_null() {
        return None;
    }
    let result = f(&mut *(ptr as *mut T));
    // Workspaces contain secret intermediates during signing.  Wipe every
    // transient allocation before returning it to the allocator.
    core::ptr::write_bytes(ptr, 0, layout.size());
    alloc::alloc::dealloc(ptr, layout);
    Some(result)
}

fn result_word(out: &mut [u8], value: u32) -> Result<usize, ()> {
    if out.len() < 32 {
        return Err(());
    }
    out[..32].fill(0);
    out[28..32].copy_from_slice(&value.to_be_bytes());
    Ok(32)
}

/// Native id 3 ABI.  Every request starts with four big-endian ABI words:
/// `op, slot, offset, len` (128 bytes total).
///
/// * LOAD (1): append `len` bytes at `input[128..]` to slot 0=pk, 1=sk,
///   2=signature, or 3=pre-hash wrapper.  Returns a 32-byte word containing 1.
/// * SIGN (2): deterministically sign the staged wrapper with the staged sk.
///   Returns 1 and stages a 2420-byte signature.
/// * VERIFY (3): verify the staged signature/pk/wrapper.  Returns 1 or 0.
/// * READ (4): return up to 1024 staged bytes from `offset` in slot 0 (pk),
///   2 (signature), or 3 (wrapper).  The secret-key slot is write-only.
///
/// LOAD and READ chunks are at most 1024 bytes.  SIGN and VERIFY have no
/// payload beyond the header.  Malformed requests return `Err(())`.
pub fn native_lwe(ctx: &NativeCtx, out: &mut [u8]) -> Result<usize, ()> {
    if ctx.input.len() < HEADER {
        return Err(());
    }
    let op = be_u32(&ctx.input[0..32])?;
    let slot = be_u32(&ctx.input[32..64])?;
    let offset = be_u32(&ctx.input[64..96])? as usize;
    let len = be_u32(&ctx.input[96..128])? as usize;

    match op {
        OP_LOAD => {
            if ctx.is_static || len == 0 || len > MAX_CHUNK || ctx.input.len() != HEADER + len {
                return Err(());
            }
            let end = offset.checked_add(len).ok_or(())?;
            let a = arena();
            let (buf, used) = match slot {
                SLOT_PK => (&mut a.pk[..], &mut a.pk_len),
                SLOT_SK => (&mut a.sk[..], &mut a.sk_len),
                SLOT_SIG => (&mut a.sig[..], &mut a.sig_len),
                SLOT_PRE => (&mut a.pre[..], &mut a.pre_len),
                _ => return Err(()),
            };
            if end > buf.len() {
                return Err(());
            }
            buf[offset..end].copy_from_slice(&ctx.input[HEADER..]);
            *used = (*used).max(end);
            result_word(out, 1)
        }
        OP_SIGN => {
            if ctx.is_static || ctx.input.len() != HEADER || slot != 0 || offset != 0 || len != 0 {
                return Err(());
            }
            let a = arena();
            if a.sk_len != SKBYTES || a.pre_len == 0 {
                return Err(());
            }
            let pre_len = a.pre_len;
            let ok = unsafe {
                with_zeroed::<SignWorkspace, _>(|w| {
                    sign_pre_into(&a.sk, &a.pre[..pre_len], &mut a.sig, w)
                })
            }
            .ok_or(())?;
            if !ok {
                return Err(());
            }
            a.sig_len = SIGBYTES;
            result_word(out, 1)
        }
        OP_VERIFY => {
            if ctx.input.len() != HEADER || slot != 0 || offset != 0 || len != 0 {
                return Err(());
            }
            let a = arena();
            if a.pk_len != PKBYTES || a.sig_len != SIGBYTES || a.pre_len == 0 {
                return Err(());
            }
            let pre_len = a.pre_len;
            let valid = unsafe {
                with_zeroed::<VerifyWorkspace, _>(|w| {
                    verify_pre_into(&a.pk, &a.pre[..pre_len], &a.sig, w)
                })
            }
            .ok_or(())?;
            result_word(out, valid as u32)
        }
        OP_READ => {
            if len == 0 || len > MAX_CHUNK || ctx.input.len() != HEADER || out.len() < len {
                return Err(());
            }
            let end = offset.checked_add(len).ok_or(())?;
            let a = arena();
            let (buf, used) = match slot {
                SLOT_PK => (&a.pk[..], a.pk_len),
                SLOT_SIG => (&a.sig[..], a.sig_len),
                SLOT_PRE => (&a.pre[..], a.pre_len),
                _ => return Err(()),
            };
            if end > used {
                return Err(());
            }
            out[..len].copy_from_slice(&buf[offset..end]);
            Ok(len)
        }
        _ => Err(()),
    }
}

/// Direct device test of the exact bounded-workspace entry points used by the
/// native ABI.  This deliberately avoids the EVM dispatcher while diagnosing
/// memory layout; the sentinel path is tested separately.
pub fn self_test() -> Result<(), &'static str> {
    step("lwe-device-direct");
    let a = arena();
    a.pk.copy_from_slice(TEST_PK);
    a.sk.copy_from_slice(TEST_SK);
    a.pre[..TEST_PRE.len()].copy_from_slice(&TEST_PRE);
    a.pk_len = PKBYTES;
    a.sk_len = SKBYTES;
    a.pre_len = TEST_PRE.len();
    a.sig_len = 0;

    let signed = unsafe {
        with_zeroed::<SignWorkspace, _>(|w| {
            sign_pre_into(&a.sk, &a.pre[..a.pre_len], &mut a.sig, w)
        })
    }
    .ok_or("lwe sign workspace alloc")?;
    if !signed {
        return Err("lwe sign");
    }
    a.sig_len = SIGBYTES;
    if &a.sig != TEST_SIG {
        return Err("lwe signature vector");
    }

    let valid = unsafe {
        with_zeroed::<VerifyWorkspace, _>(|w| {
            verify_pre_into(&a.pk, &a.pre[..a.pre_len], &a.sig, w)
        })
    }
    .ok_or("lwe verify workspace alloc")?;
    if !valid {
        return Err("lwe verify vector");
    }
    let _ = hprintln!(
        "lwe workspaces sign {} verify {} arena {} heap-used {}",
        size_of::<SignWorkspace>(),
        size_of::<VerifyWorkspace>(),
        size_of::<LweArena>(),
        HEAP.used()
    );
    Ok(())
}

fn put_word(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 32].fill(0);
    buf[at + 28..at + 32].copy_from_slice(&value.to_be_bytes());
}

fn request(
    m: &mut Machine,
    op: u32,
    slot: u32,
    offset: usize,
    len: usize,
    payload: &[u8],
) -> Outcome {
    unsafe {
        with_zeroed::<[u8; MAX_REQUEST], _>(|buf| {
            put_word(buf, 0, op);
            put_word(buf, 32, slot);
            put_word(buf, 64, offset as u32);
            put_word(buf, 96, len as u32);
            buf[HEADER..HEADER + payload.len()].copy_from_slice(payload);
            m.transact(
                &super::alice(),
                &ADDRESS,
                Word::ZERO,
                &buf[..HEADER + payload.len()],
                false,
            )
        })
        .expect("lwe request buffer")
    }
}

/// Exercise native id 3 through the real sentinel fetch/dispatch path,
/// including chunked key loading and chunked signature readback.
pub fn sentinel_test(m: &mut Machine) -> Result<(), &'static str> {
    m.set_mode(VerifyMode::Custom, Some(super::accept_all));
    super::upsert(ADDRESS, CODE.as_ptr(), CODE.len(), &[]);
    m.clear_code_cache();
    let a = arena();
    a.pk_len = 0;
    a.sk_len = 0;
    a.sig_len = 0;
    a.pre_len = 0;

    let slots: [(u32, &[u8]); 3] = [
        (SLOT_PK, TEST_PK),
        (SLOT_SK, TEST_SK),
        (SLOT_PRE, &TEST_PRE),
    ];
    for (slot, data) in slots {
        for (chunk, offset) in data.chunks(MAX_CHUNK).zip((0..).step_by(MAX_CHUNK)) {
            step("lwe-sentinel-load");
            let o = request(m, OP_LOAD, slot, offset, chunk.len(), chunk);
            super::expect_word("lwe-sentinel-load", &o, &super::word_u(1))?;
        }
    }

    step("lwe-sentinel-sign");
    let o = request(m, OP_SIGN, 0, 0, 0, &[]);
    super::expect_word("lwe-sentinel-sign", &o, &super::word_u(1))?;

    for (chunk, offset) in TEST_SIG.chunks(MAX_CHUNK).zip((0..).step_by(MAX_CHUNK)) {
        step("lwe-sentinel-read");
        let o = request(m, OP_READ, SLOT_SIG, offset, chunk.len(), &[]);
        if o.status != evm_rt::machine::Status::Success
            || o.output_len != chunk.len()
            || &o.bytes()[..chunk.len()] != chunk
        {
            return super::fail("lwe-sentinel-read", &o);
        }
    }

    step("lwe-sentinel-verify");
    let o = request(m, OP_VERIFY, 0, 0, 0, &[]);
    super::expect_word("lwe-sentinel-verify", &o, &super::word_u(1))?;

    step("lwe-sentinel-secret-read");
    let o = request(m, OP_READ, SLOT_SK, 0, 32, &[]);
    super::expect_status(
        "lwe-sentinel-secret-read",
        &o,
        evm_rt::machine::Status::Revert,
    )?;

    step("lwe-sentinel-reject");
    let o = request(m, OP_LOAD, SLOT_PRE, 3, 1, &[0x23]);
    super::expect_word("lwe-sentinel-reject-load", &o, &super::word_u(1))?;
    let o = request(m, OP_VERIFY, 0, 0, 0, &[]);
    super::expect_word("lwe-sentinel-reject", &o, &super::word_u(0))?;
    Ok(())
}
