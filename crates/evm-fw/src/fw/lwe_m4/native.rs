//! Native id 3 transport for generated core images.

use evm_rt::bc::Bc;
use evm_rt::machine::{Machine, NativeCtx, Outcome, Status, VerifyMode};
use evm_rt::word::{self, Word};

use super::*;

const HEADER: usize = 160;
const MAX_CHUNK: usize = 1024;
const MAX_REQUEST: usize = HEADER + MAX_CHUNK;
const OP_PUBLISH: u32 = 0xFFFC;
const OP_PARAMS: u32 = 0xFFFD;
const OP_LOAD: u32 = 0xFFFE;
const OP_READ: u32 = 0xFFFF;
const NO_HANDLE: u32 = u32::MAX;
const FLAG_SECRET: u32 = 1;

pub const ADDRESS: [u8; 20] = super::super::raw_addr(6);
pub const CODE: [u8; 8] = [0xFE, b'S', b'N', b'T', 0, 0, 0, 3];
const SIGNER_ADDRESS: [u8; 20] = super::super::RAW_ADDR;
const CHALLENGE_ADDRESS: [u8; 20] = super::super::raw_addr(3);

const VERIFIER_CODE: &[u8] = include_bytes!("../../../../../fixtures/MldsaVerifier.bin");
const SIGNER_CODE: &[u8] = include_bytes!("../../../../../fixtures/MldsaSigner.bin");
const CHALLENGE_CODE: &[u8] = include_bytes!("../../../../../fixtures/MldsaChallenge.bin");
const VERIFIER_SK: &[u8] = include_bytes!("../../../../../crates/lwe-core/testdata/mldsa44_sk.bin");
const VERIFIER_PK: &[u8] = include_bytes!("../../../../../crates/lwe-core/testdata/mldsa44_pk.bin");
const VERIFIER_SIG: &[u8] = include_bytes!("../../../../../crates/lwe-core/testdata/mldsa44_sig.bin");
const VERIFIER_PRE: [u8; 4] = [0x01, 0x00, 0x11, 0x22];

static mut ARENA: *mut CoreArena = core::ptr::null_mut();

/// Allocate and validate the persistent native CoreArena.
pub fn init() -> Result<(), &'static str> {
    unsafe {
        if !core::ptr::addr_of!(ARENA).read().is_null() {
            return Ok(());
        }
        let layout = Layout::new::<CoreArena>();
        let ptr = alloc::alloc::alloc_zeroed(layout) as *mut CoreArena;
        if ptr.is_null() {
            return Err("m4 native arena alloc");
        }
        let arena = &mut *ptr;
        if arena.init(LWE_M4_IMAGE, &LWE_M4_PIN).is_err() {
            core::ptr::write_bytes(ptr, 0, layout.size());
            alloc::alloc::dealloc(ptr as *mut u8, layout);
            return Err("m4 native image");
        }
        core::ptr::addr_of_mut!(ARENA).write(ptr);
    }
    Ok(())
}

fn arena() -> Result<&'static mut CoreArena, ()> {
    let ptr = unsafe { core::ptr::addr_of!(ARENA).read() };
    if ptr.is_null() {
        return Err(());
    }
    Ok(unsafe { &mut *ptr })
}

fn result_word(out: &mut [u8], value: u32) -> Result<usize, ()> {
    if out.len() < 32 {
        return Err(());
    }
    out[..32].fill(0);
    out[28..32].copy_from_slice(&value.to_be_bytes());
    Ok(32)
}

fn buffer(arena: &mut CoreArena, handle: u32, len: usize) -> Result<(usize, *mut u8), ()> {
    let start = handle as usize;
    if start % 4 != 0 {
        return Err(());
    }
    let ptr = arena.data_ptr(start, len).map_err(|_| ())?;
    Ok((start, ptr))
}

fn overlaps(a: usize, a_len: usize, b: usize, b_len: usize) -> bool {
    let Some(a_end) = a.checked_add(a_len) else {
        return true;
    };
    let Some(b_end) = b.checked_add(b_len) else {
        return true;
    };
    a < b_end && b < a_end
}

fn checked_dispatch(
    arena: &mut CoreArena,
    op: Op,
    inputs: &[(usize, usize)],
    outputs: &[(usize, usize)],
    a: *mut u8,
    b: *mut u8,
    c: *mut u8,
) -> Result<u32, ()> {
    checked_dispatch_flags(arena, op, 0, inputs, outputs, a, b, c)
}

fn checked_dispatch_flags(
    arena: &mut CoreArena,
    op: Op,
    flags: u32,
    inputs: &[(usize, usize)],
    outputs: &[(usize, usize)],
    a: *mut u8,
    b: *mut u8,
    c: *mut u8,
) -> Result<u32, ()> {
    let secret = inputs
        .iter()
        .any(|(start, len)| arena.is_secret(*start, *len));
    // Mark derived outputs before execution.  A full registry or a failed op
    // therefore fails closed without exposing an unmarked result.
    if secret {
        for (start, len) in outputs {
            arena.mark_secret(*start, *len)?;
        }
    }
    let status = arena
        .dispatch_flags(op.id(), flags, a, b, c)
        .map_err(|_| ())?;
    for (start, len) in outputs {
        arena.note_written(*start, *len)?;
    }
    Ok(status)
}

fn normal_call(
    arena: &mut CoreArena,
    op: u32,
    a: u32,
    b: u32,
    out: u32,
    flags: u32,
) -> Result<u32, ()> {
    if op > u16::MAX as u32 {
        return Err(());
    }
    let op = Op::from_id(op as u16).ok_or(())?;
    let valid_flags = match op {
        Op::LinComb => flags <= 3,
        Op::Reduce => flags <= 4,
        Op::MakeHint => flags <= 1,
        Op::Pack => flags == 1 || flags == 4,
        _ => flags == 0,
    };
    if !valid_flags {
        return Err(());
    }
    match op {
        Op::Reduce if flags >= 2 => {
            if b != NO_HANDLE || out != a {
                return Err(());
            }
            let (input, input_ptr) = buffer(arena, a, N * 4)?;
            checked_dispatch_flags(
                arena,
                op,
                flags,
                &[(input, N * 4)],
                &[],
                input_ptr,
                input_ptr,
                core::ptr::null_mut(),
            )
        }
        Op::Ntt | Op::Intt | Op::Reduce => {
            if b != NO_HANDLE {
                return Err(());
            }
            let (input, input_ptr) = buffer(arena, a, N * 4)?;
            let (output, output_ptr) = buffer(arena, out, N * 4)?;
            if arena.is_secret(input, N * 4) {
                arena.mark_secret(output, N * 4)?;
            }
            if input != output {
                arena.data.copy_within(input..input + N * 4, output);
            }
            checked_dispatch_flags(
                arena,
                op,
                flags,
                &[(input, N * 4)],
                &[(output, N * 4)],
                output_ptr,
                input_ptr,
                core::ptr::null_mut(),
            )
        }
        Op::Pointwise | Op::PointwiseAcc | Op::MakeHint | Op::UseHint => {
            let (a_start, a_ptr) = buffer(arena, a, N * 4)?;
            let (b_start, b_ptr) = buffer(arena, b, N * 4)?;
            let (out_start, out_ptr) = buffer(arena, out, N * 4)?;
            if (overlaps(out_start, N * 4, a_start, N * 4) && out_start != a_start)
                || (overlaps(out_start, N * 4, b_start, N * 4) && out_start != b_start)
            {
                return Err(());
            }
            checked_dispatch(
                arena,
                op,
                &[(a_start, N * 4), (b_start, N * 4)],
                &[(out_start, N * 4)],
                out_ptr,
                a_ptr,
                b_ptr,
            )
        }
        Op::LinComb => {
            let (a_start, a_ptr) = buffer(arena, a, N * 4)?;
            let (b_start, b_ptr) = buffer(arena, b, N * 4)?;
            let (out_start, out_ptr) = buffer(arena, out, N * 4)?;
            if (overlaps(out_start, N * 4, a_start, N * 4) && out_start != a_start)
                || (overlaps(out_start, N * 4, b_start, N * 4) && out_start != b_start)
            {
                return Err(());
            }
            checked_dispatch_flags(
                arena,
                op,
                flags,
                &[(a_start, N * 4), (b_start, N * 4)],
                &[(out_start, N * 4)],
                out_ptr,
                a_ptr,
                b_ptr,
            )
        }
        Op::Pack => {
            if flags == 1 {
                if b != NO_HANDLE {
                    return Err(());
                }
                let (input, input_ptr) = buffer(arena, a, N * 4)?;
                let (output, output_ptr) = buffer(arena, out, 192)?;
                if overlaps(input, N * 4, output, 192) {
                    return Err(());
                }
                checked_dispatch_flags(
                    arena,
                    op,
                    flags,
                    &[(input, N * 4)],
                    &[(output, 192)],
                    output_ptr,
                    input_ptr,
                    core::ptr::null_mut(),
                )
            } else {
                let (z_start, z_ptr) = buffer(arena, a, 4 * N * 4)?;
                let (h_start, h_ptr) = buffer(arena, b, 4 * N * 4)?;
                let (out_start, out_ptr) = buffer(arena, out, SIGN_SIG_BYTES)?;
                if overlaps(z_start, 4 * N * 4, out_start, SIGN_SIG_BYTES)
                    || overlaps(h_start, 4 * N * 4, out_start, SIGN_SIG_BYTES)
                    || overlaps(z_start, 4 * N * 4, h_start, 4 * N * 4)
                {
                    return Err(());
                }
                checked_dispatch_flags(
                    arena,
                    op,
                    flags,
                    &[(z_start, 4 * N * 4), (h_start, 4 * N * 4)],
                    &[(out_start, SIGN_SIG_BYTES)],
                    out_ptr,
                    z_ptr,
                    h_ptr,
                )
            }
        }
        Op::MatVec => {
            let (a_start, a_ptr) = buffer(arena, a, 16 * N * 4)?;
            let (b_start, b_ptr) = buffer(arena, b, 4 * N * 4)?;
            let (out_start, out_ptr) = buffer(arena, out, 4 * N * 4)?;
            if overlaps(out_start, 4 * N * 4, a_start, 16 * N * 4)
                || overlaps(out_start, 4 * N * 4, b_start, 4 * N * 4)
            {
                return Err(());
            }
            checked_dispatch(
                arena,
                op,
                &[(a_start, 16 * N * 4), (b_start, 4 * N * 4)],
                &[(out_start, 4 * N * 4)],
                out_ptr,
                a_ptr,
                b_ptr,
            )
        }
        Op::Power2Round | Op::Decompose => {
            let (input, input_ptr) = buffer(arena, a, N * 4)?;
            let (low, low_ptr) = buffer(arena, b, N * 4)?;
            let (high, high_ptr) = buffer(arena, out, N * 4)?;
            if overlaps(input, N * 4, low, N * 4)
                || overlaps(input, N * 4, high, N * 4)
                || overlaps(low, N * 4, high, N * 4)
            {
                return Err(());
            }
            checked_dispatch(
                arena,
                op,
                &[(input, N * 4)],
                &[(high, N * 4), (low, N * 4)],
                high_ptr,
                input_ptr,
                low_ptr,
            )
        }
        Op::HighBits | Op::LowBits => {
            if b != NO_HANDLE {
                return Err(());
            }
            let (input, input_ptr) = buffer(arena, a, N * 4)?;
            let (output, output_ptr) = buffer(arena, out, N * 4)?;
            if overlaps(input, N * 4, output, N * 4) && input != output {
                return Err(());
            }
            checked_dispatch(
                arena,
                op,
                &[(input, N * 4)],
                &[(output, N * 4)],
                output_ptr,
                input_ptr,
                core::ptr::null_mut(),
            )
        }
        _ => Err(()),
    }
}

fn staged_range(a: u32, b: u32, len: u32) -> Result<(usize, usize), ()> {
    let start = (a as usize).checked_add(b as usize).ok_or(())?;
    let len = len as usize;
    let end = start.checked_add(len).ok_or(())?;
    if len == 0 || len > MAX_CHUNK || end > DATA_BYTES {
        return Err(());
    }
    Ok((start, len))
}

/// Native id 3 manifest and staged-transport interface.
pub fn native_lwe(ctx: &NativeCtx, out: &mut [u8]) -> Result<usize, ()> {
    if ctx.input.len() < HEADER {
        return Err(());
    }
    let op = super::super::be_u32(&ctx.input[0..32])?;
    let a = super::super::be_u32(&ctx.input[32..64])?;
    let b = super::super::be_u32(&ctx.input[64..96])?;
    let c = super::super::be_u32(&ctx.input[96..128])?;
    let flags = super::super::be_u32(&ctx.input[128..160])?;
    let arena = arena()?;

    match op {
        OP_PUBLISH => {
            if ctx.is_static
                || ctx.input.len() != HEADER
                || flags != 0
                || ctx.caller != &SIGNER_ADDRESS
                || a != SIGN_SIG as u32
                || b != 0
                || c != SIGN_SIG_BYTES as u32
            {
                return Err(());
            }
            arena.publish(SIGN_SIG, SIGN_SIG_BYTES)?;
            result_word(out, 1)
        }
        OP_PARAMS => {
            if ctx.input.len() != HEADER
                || a != 0
                || b != 0
                || c != 0
                || flags != 0
                || out.len() < 32
            {
                return Err(());
            }
            out[..32].copy_from_slice(&params_hash(&PARAMS));
            Ok(32)
        }
        OP_LOAD => {
            if ctx.is_static || flags & !FLAG_SECRET != 0 {
                return Err(());
            }
            let (start, len) = staged_range(a, b, c)?;
            if ctx.input.len() != HEADER + len {
                return Err(());
            }
            if flags & FLAG_SECRET != 0 {
                arena.mark_secret(start, len)?;
            }
            arena.data[start..start + len].copy_from_slice(&ctx.input[HEADER..]);
            arena.note_written(start, len)?;
            result_word(out, 1)
        }
        OP_READ => {
            if flags != 0 || ctx.input.len() != HEADER {
                return Err(());
            }
            let (start, len) = staged_range(a, b, c)?;
            let end = start + len;
            if end > arena.data_used || out.len() < len {
                return Err(());
            }
            if arena.is_secret(start, len)
                && ctx.caller != &SIGNER_ADDRESS
                && ctx.caller != &CHALLENGE_ADDRESS
            {
                return Err(());
            }
            out[..len].copy_from_slice(&arena.data[start..end]);
            Ok(len)
        }
        _ => {
            if ctx.is_static || ctx.input.len() != HEADER {
                return Err(());
            }
            let status = normal_call(arena, op, a, b, c, flags)?;
            if op == Op::Reduce.id() as u32 && (2..=4).contains(&flags) {
                result_word(out, if status == 0 { 1 } else { 0 })
            } else if op == Op::MakeHint.id() as u32 && flags == 1 {
                result_word(out, status)
            } else {
                if status != 0 {
                    return Err(());
                }
                result_word(out, 1)
            }
        }
    }
}

fn mstore_word(code: &mut Bc, offset: usize, value: u32) {
    let word = super::super::word_u(value as u64);
    code.push_word(&word.0);
    code.push_u64(offset as u64);
    code.op(0x52);
}

fn write_header(code: &mut Bc, op: u32, a: u32, b: u32, c: u32, flags: u32) {
    mstore_word(code, 0, op);
    mstore_word(code, 32, a);
    mstore_word(code, 64, b);
    mstore_word(code, 96, c);
    mstore_word(code, 128, flags);
}

fn call_native(code: &mut Bc, args_size: usize, return_size: usize) {
    code.push_u64(return_size as u64);
    code.push1(0); // return offset
    code.push_u64(args_size as u64);
    code.push1(0); // argument offset
    code.push1(0); // value
    code.push_word(&word::address_word(&ADDRESS).0);
    code.push1(0); // gas
    code.op(0xf1);
    // Revert through an invalid jump when CALL returns zero.
    code.push1(0).op(0x14).push1(0).op(0x57);
}

/// EVM-resident LOAD -> NTT -> READ driver.  Calldata is one polynomial.
fn driver_code() -> Bc {
    let mut code = Bc::new();
    code.push_u64((N * 4) as u64)
        .push1(0)
        .push_u64(HEADER as u64)
        .op(0x37); // CALLDATACOPY (160, 0, 1024)
    write_header(&mut code, OP_LOAD, 0, 0, (N * 4) as u32, 0);
    call_native(&mut code, HEADER + N * 4, 32);
    write_header(&mut code, Op::Ntt.id() as u32, 0, NO_HANDLE, 1024, 0);
    call_native(&mut code, HEADER, 32);
    write_header(&mut code, OP_READ, 1024, 0, (N * 4) as u32, 0);
    call_native(&mut code, HEADER, N * 4);
    code.push_u64((N * 4) as u64).push1(0).op(0xf3);
    code
}

fn put_word(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 32].fill(0);
    buf[at + 28..at + 32].copy_from_slice(&value.to_be_bytes());
}

fn request(
    m: &mut Machine,
    op: u32,
    a: u32,
    b: u32,
    c: u32,
    flags: u32,
    payload: &[u8],
) -> Outcome {
    unsafe {
        with_zeroed::<[u8; MAX_REQUEST], _>(|buf| {
            put_word(buf, 0, op);
            put_word(buf, 32, a);
            put_word(buf, 64, b);
            put_word(buf, 96, c);
            put_word(buf, 128, flags);
            buf[HEADER..HEADER + payload.len()].copy_from_slice(payload);
            m.transact(
                &super::super::alice(),
                &ADDRESS,
                Word::ZERO,
                &buf[..HEADER + payload.len()],
                false,
            )
        })
        .expect("m4 request buffer")
    }
}

fn poly_bytes(poly: &[i32; N], bytes: &mut [u8; N * 4]) {
    for (i, c) in poly.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&c.to_le_bytes());
    }
}

fn signature_pack_test(m: &mut Machine) -> Result<(), &'static str> {
    init()?;
    step("m4-signature-pack");
    let a = arena().map_err(|_| "m4 pack arena")?;
    a.init(LWE_M4_IMAGE, &LWE_M4_PIN)?;
    a.data[SIGN_SIG..SIGN_SIG + 32].copy_from_slice(&VERIFIER_SIG[..32]);
    unsafe {
        with_zeroed::<[i32; N], _>(|poly| {
            for row in 0..4 {
                let at = 32 + row * 576;
                *poly = lwe_core::mldsa44::polyz_unpack(&VERIFIER_SIG[at..at + 576]);
                write_poly(a, SIGN_Z + row * 1024, poly)?;

                poly.fill(0);
                let base = 2336;
                let start = if row == 0 {
                    0
                } else {
                    VERIFIER_SIG[base + 80 + row - 1] as usize
                };
                let end = VERIFIER_SIG[base + 80 + row] as usize;
                if end < start || end > 80 {
                    return Err("m4 pack hints");
                }
                for j in start..end {
                    if j > start && VERIFIER_SIG[base + j] <= VERIFIER_SIG[base + j - 1] {
                        return Err("m4 pack hint order");
                    }
                    poly[VERIFIER_SIG[base + j] as usize] = 1;
                }
                write_poly(a, SIGN_A + row * 1024, poly)?;
            }

            let out = a.data_ptr(SIGN_SIG, SIGN_SIG_BYTES)?;
            let z = a.data_ptr(SIGN_Z, 4 * N * 4)?;
            let h = a.data_ptr(SIGN_A, 4 * N * 4)?;
            if a.dispatch_flags(Op::Pack.id(), 4, out, z, h)? != 0 {
                return Err("m4 signature pack status");
            }
            if a.data[SIGN_SIG..SIGN_SIG + SIGN_SIG_BYTES] != VERIFIER_SIG[..] {
                return Err("m4 signature pack vector");
            }
            a.note_written(SIGN_SIG, SIGN_SIG_BYTES)
                .map_err(|_| "m4 pack written")?;
            a.mark_secret(SIGN_SIG, SIGN_SIG_BYTES)
                .map_err(|_| "m4 pack secret")?;
            if !a.is_secret(SIGN_SIG, SIGN_SIG_BYTES) {
                return Err("m4 pack secret missing");
            }
            a.publish(SIGN_SIG, SIGN_SIG_BYTES)
                .map_err(|_| "m4 pack publish")?;
            if a.is_secret(SIGN_SIG, SIGN_SIG_BYTES) {
                return Err("m4 pack publish secret");
            }
            let o = request(
                m,
                OP_PUBLISH,
                SIGN_SIG as u32,
                0,
                SIGN_SIG_BYTES as u32,
                0,
                &[],
            );
            super::super::expect_status("m4-publish-caller", &o, Status::Revert)?;
            let _ = hprintln!("m4 signature pack/publish ok {}", SIGN_SIG_BYTES);
            Ok(())
        })
        .ok_or("m4 pack poly alloc")?
    }
}

fn signer_test(m: &mut Machine) -> Result<(), &'static str> {
    init()?;
    step("m4-signer");
    let a = arena().map_err(|_| "m4 signer arena")?;
    a.init(LWE_M4_IMAGE, &LWE_M4_PIN)?;
    super::super::wipe_store();
    super::super::upsert(
        CHALLENGE_ADDRESS,
        CHALLENGE_CODE.as_ptr(),
        CHALLENGE_CODE.len(),
        &[],
    );
    super::super::upsert(SIGNER_ADDRESS, SIGNER_CODE.as_ptr(), SIGNER_CODE.len(), &[]);
    m.clear_code_cache();
    let selector = evm_rt::keccak::calldata("sign()", &[]);
    let far = unsafe { &mut *core::ptr::addr_of_mut!(super::super::FAR) };
    far[..4].copy_from_slice(selector.as_slice());
    far[4..2564].copy_from_slice(VERIFIER_SK);
    far[2564..2568].copy_from_slice(&VERIFIER_PRE);
    let o = m.transact(
        &super::super::alice(),
        &SIGNER_ADDRESS,
        Word::ZERO,
        &far[..2568],
        false,
    );
    let one = super::super::word_u(1);
    if o.status != Status::Success || o.output_len != 32 || o.bytes() != &one.0[..] {
        return super::super::fail("m4-signer", &o);
    }
    for (chunk, offset) in VERIFIER_SIG.chunks(MAX_CHUNK).zip((0..).step_by(MAX_CHUNK)) {
        let o = request(
            m,
            OP_READ,
            (SIGN_SIG + offset) as u32,
            0,
            chunk.len() as u32,
            0,
            &[],
        );
        if o.status != Status::Success
            || o.output_len != chunk.len()
            || o.bytes() != chunk
        {
            return super::super::fail("m4-signer-read", &o);
        }
    }
    let _ = hprintln!("m4 signer ok code {}", SIGNER_CODE.len());
    Ok(())
}

fn return_cap_test(m: &mut Machine) -> Result<(), &'static str> {
    step("m4-return-cap");
    let mut code = Bc::new();
    code.push_u64(1088).push1(0).op(0xf3);
    let far = unsafe { &mut *core::ptr::addr_of_mut!(super::super::FAR) };
    far[..code.len].copy_from_slice(code.as_slice());
    super::super::upsert(super::super::RAW_ADDR, far.as_ptr(), code.len, &[]);
    m.clear_code_cache();
    let o = m.transact(
        &super::super::alice(),
        &super::super::RAW_ADDR,
        Word::ZERO,
        &[],
        false,
    );
    if o.status != Status::Success
        || o.output_len != 1088
        || o.bytes().iter().any(|b| *b != 0)
    {
        return super::super::fail("m4-return-cap", &o);
    }
    let _ = hprintln!("m4 top-level return cap ok {}", o.output_len);
    Ok(())
}

/// End-to-end sentinel tests for manifest calls, transport, and secret flow.
pub fn sentinel_test(m: &mut Machine) -> Result<(), &'static str> {
    init()?;
    step("m4-native");
    m.set_mode(VerifyMode::Custom, Some(super::super::accept_all));
    super::super::upsert(ADDRESS, CODE.as_ptr(), CODE.len(), &[]);
    m.clear_code_cache();

    unsafe {
        with_zeroed::<[i32; N], _>(|input| {
            for (i, c) in input.iter_mut().enumerate() {
                *c = ((i as i32 * 7919 + 13) % Q) as i32;
            }
            with_zeroed::<[i32; N], _>(|expected| {
                with_zeroed::<[i32; N], _>(|other| {
                    with_zeroed::<[u8; N * 4], _>(|bytes| {
                        // Public NTT through LOAD, manifest call, and READ.
                        poly_bytes(input, bytes);
                        let o = request(m, OP_LOAD, 0, 0, (N * 4) as u32, 0, bytes);
                        super::super::expect_word("m4-native-load", &o, &super::super::word_u(1))?;
                        expected.copy_from_slice(input);
                        ntt(expected);
                        let o = request(m, Op::Ntt.id() as u32, 0, NO_HANDLE, 1024, 0, &[]);
                        super::super::expect_word("m4-native-ntt", &o, &super::super::word_u(1))?;
                        poly_bytes(expected, bytes);
                        let o = request(m, OP_READ, 1024, 0, (N * 4) as u32, 0, &[]);
                        if o.status != Status::Success
                            || o.output_len != N * 4
                            || o.bytes() != bytes
                        {
                            return super::super::fail("m4-native-read", &o);
                        }

                        // A secret input makes both its source and derived NTT
                        // output unreadable.
                        poly_bytes(input, bytes);
                        let o = request(m, OP_LOAD, 2048, 0, (N * 4) as u32, FLAG_SECRET, bytes);
                        super::super::expect_word(
                            "m4-native-secret-load",
                            &o,
                            &super::super::word_u(1),
                        )?;
                        let o = request(m, Op::Ntt.id() as u32, 2048, NO_HANDLE, 3072, 0, &[]);
                        super::super::expect_word(
                            "m4-native-secret-ntt",
                            &o,
                            &super::super::word_u(1),
                        )?;
                        let o = request(m, OP_READ, 2048, 0, (N * 4) as u32, 0, &[]);
                        super::super::expect_status("m4-native-secret-source", &o, Status::Revert)?;
                        let o = request(m, OP_READ, 3072, 0, (N * 4) as u32, 0, &[]);
                        super::super::expect_status(
                            "m4-native-secret-derived",
                            &o,
                            Status::Revert,
                        )?;

                        // POINTWISE uses the same five-word handle convention.
                        for (i, c) in other.iter_mut().enumerate() {
                            *c = ((i as i32 * 104729 + 17) % Q) as i32;
                        }
                        pointwise_montgomery_into(input, other, expected);
                        poly_bytes(input, bytes);
                        let o = request(m, OP_LOAD, 4096, 0, (N * 4) as u32, 0, bytes);
                        super::super::expect_word(
                            "m4-native-pw-load-a",
                            &o,
                            &super::super::word_u(1),
                        )?;
                        poly_bytes(other, bytes);
                        let o = request(m, OP_LOAD, 5120, 0, (N * 4) as u32, 0, bytes);
                        super::super::expect_word(
                            "m4-native-pw-load-b",
                            &o,
                            &super::super::word_u(1),
                        )?;
                        let o = request(m, Op::Pointwise.id() as u32, 4096, 5120, 6144, 0, &[]);
                        super::super::expect_word(
                            "m4-native-pointwise",
                            &o,
                            &super::super::word_u(1),
                        )?;
                        poly_bytes(expected, bytes);
                        let o = request(m, OP_READ, 6144, 0, (N * 4) as u32, 0, &[]);
                        if o.status != Status::Success || o.bytes() != bytes {
                            return super::super::fail("m4-native-pointwise-read", &o);
                        }

                        let o = request(m, OP_PARAMS, 0, 0, 0, 0, &[]);
                        if o.status != Status::Success || o.bytes() != params_hash(&PARAMS) {
                            return super::super::fail("m4-native-params", &o);
                        }
                        let o = request(
                            m,
                            Op::Ntt.id() as u32,
                            (DATA_BYTES - 512) as u32,
                            NO_HANDLE,
                            0,
                            0,
                            &[],
                        );
                        super::super::expect_status("m4-native-bad-handle", &o, Status::Revert)?;
                        let o = request(m, Op::Dot.id() as u32, 0, NO_HANDLE, 1024, 0, &[]);
                        super::super::expect_status("m4-native-unknown-op", &o, Status::Revert)?;

                        // Execute the same flow as EVM bytecode, not a direct
                        // native call.  Reuse the post-op_suite FAR storage so
                        // this test adds no static buffer to the image.
                        step("m4-evm-driver");
                        expected.copy_from_slice(input);
                        ntt(expected);
                        poly_bytes(input, bytes);
                        let driver = driver_code();
                        let far = &mut *core::ptr::addr_of_mut!(super::super::FAR);
                        if driver.len > far.len() {
                            return Err("m4 driver too large");
                        }
                        far[..driver.len].copy_from_slice(driver.as_slice());
                        super::super::upsert(super::super::RAW_ADDR, far.as_ptr(), driver.len, &[]);
                        m.clear_code_cache();
                        let o = m.transact(
                            &super::super::alice(),
                            &super::super::RAW_ADDR,
                            Word::ZERO,
                            bytes,
                            false,
                        );
                        if o.status != Status::Success || o.output_len != N * 4 {
                            return super::super::fail("m4-evm-driver", &o);
                        }
                        for (i, c) in other.iter_mut().enumerate() {
                            *c = i32::from_le_bytes([
                                o.bytes()[i * 4],
                                o.bytes()[i * 4 + 1],
                                o.bytes()[i * 4 + 2],
                                o.bytes()[i * 4 + 3],
                            ]);
                        }
                        if other != expected {
                            return Err("m4-evm-driver-vector");
                        }
                        let _ = hprintln!("m4 EVM driver ok code {}", driver.len);

                        signature_pack_test(m)?;
                        signer_test(m)?;
                        return_cap_test(m)?;
                        arena()
                            .map_err(|_| "m4 verifier arena")?
                            .init(LWE_M4_IMAGE, &LWE_M4_PIN)
                            .map_err(|_| "m4 verifier reset")?;
                        super::super::wipe_store();
                        step("m4-solidity-verify");
                        super::super::upsert(
                            super::super::CUSTOM_ADDR,
                            VERIFIER_CODE.as_ptr(),
                            VERIFIER_CODE.len(),
                            &[],
                        );
                        m.clear_code_cache();
                        let selector = evm_rt::keccak::calldata("verify()", &[]);
                        let far = &mut *core::ptr::addr_of_mut!(super::super::FAR);
                        far[..4].copy_from_slice(selector.as_slice());
                        far[4..1316].copy_from_slice(VERIFIER_PK);
                        far[1316..3736].copy_from_slice(VERIFIER_SIG);
                        far[3736..3740].copy_from_slice(&VERIFIER_PRE);
                        let o = m.transact(
                            &super::super::alice(),
                            &super::super::CUSTOM_ADDR,
                            Word::ZERO,
                            &far[..3740],
                            false,
                        );
                        let one = super::super::word_u(1);
                        if o.status != Status::Success
                            || o.output_len != 32
                            || o.bytes() != &one.0[..]
                        {
                            return super::super::fail("m4-solidity-verify", &o);
                        }
                        far[3739] = 0x23;
                        let o = m.transact(
                            &super::super::alice(),
                            &super::super::CUSTOM_ADDR,
                            Word::ZERO,
                            &far[..3740],
                            false,
                        );
                        let zero = super::super::word_u(0);
                        if o.status != Status::Success
                            || o.output_len != 32
                            || o.bytes() != &zero.0[..]
                        {
                            return super::super::fail("m4-solidity-verify-reject", &o);
                        }
                        let _ = hprintln!("m4 Solidity verify ok code {}", VERIFIER_CODE.len());
                        let _ =
                            hprintln!("m4 native ok arena {}", core::mem::size_of::<CoreArena>());
                        Ok(())
                    })
                    .ok_or("m4 native bytes alloc")?
                })
                .ok_or("m4 native other alloc")?
            })
            .ok_or("m4 native expected alloc")?
        })
        .ok_or("m4 native input alloc")?
    }
}
