//! Generated thumb1 PIC core and CoreArena (M4).
//!
//! The prototype in `lwe_device.rs` remains a separate differential oracle.
//! This module validates and executes generated image bytes; it does not call
//! the prototype's whole-scheme native entry points.

use core::alloc::Layout;

use cortex_m_semihosting::hprintln;
use evm_rt::keccak::keccak;
use lwe_core::mldsa::{invntt_tomont, ntt, pointwise_montgomery_into, N};
use lwe_core::mldsa44::{D, GAMMA2, PARAMS};
use lwe_core::pic::entry_window;
use lwe_core::reduce::{caddq, decompose, make_hint, power2round, reduce32, use_hint, Q};
use lwe_core::{params_hash, ImageRef, Op};

use super::step;

mod native;
pub use native::{init, native_lwe, sentinel_test};

include!(concat!(env!("OUT_DIR"), "/lwe_m4.rs"));

const CODE_WINDOW: usize = 512;
const POOL_WINDOW: usize = 1024;
const DATA_BYTES: usize = 52 * 1024;
pub const SIGN_A: usize = 0;
pub const SIGN_Y: usize = 16384;
pub const SIGN_Z: usize = 20480;
pub const SIGN_S1: usize = 24576;
pub const SIGN_S2: usize = 28672;
pub const SIGN_T0: usize = 32768;
pub const SIGN_W1: usize = 36864;
pub const SIGN_W0: usize = 40960;
pub const SIGN_H: usize = 45056;
pub const SIGN_CP: usize = 49152;
pub const SIGN_SIG: usize = 50176;
pub const SIGN_SIG_BYTES: usize = 2420;
const MAX_ENTRY_STACK: u16 = 512;

const MAT_A: usize = 0;
const MAT_V: usize = 16 * 1024;
const MAT_OUT: usize = 20 * 1024;
const MAT_EXPECTED: usize = 24 * 1024;
const PW_OUT: usize = 28 * 1024;
const PW_A: usize = 29 * 1024;
const PW_B: usize = 30 * 1024;
const PW_EXPECTED: usize = 31 * 1024;
const R_IN: usize = 0;
const R_A: usize = 1024;
const R_OUT: usize = 2048;
const R_OUT2: usize = 3072;

type CoreEntry = extern "C" fn(*mut u8, *mut u8, *mut u8, *const u8) -> u32;

/// Execute a closure with zeroed, wiped-on-drop storage.
///
/// # Safety
/// `T` must be valid when all bytes are zero and must not require drop.
unsafe fn with_zeroed<T, R>(f: impl FnOnce(&mut T) -> R) -> Option<R> {
    let layout = Layout::new::<T>();
    let ptr = alloc::alloc::alloc_zeroed(layout);
    if ptr.is_null() {
        return None;
    }
    let result = f(&mut *(ptr as *mut T));
    core::ptr::write_bytes(ptr, 0, layout.size());
    alloc::alloc::dealloc(ptr, layout);
    Some(result)
}

/// Copy code into an aligned executable allocation and keep it live for `f`.
///
/// # Safety
/// The supplied bytes must be a validated thumb1 PIC entry image.
unsafe fn with_code<R>(code: &[u8], f: impl FnOnce(usize) -> R) -> Option<R> {
    let layout = Layout::from_size_align(code.len(), 4).ok()?;
    let ptr = alloc::alloc::alloc_zeroed(layout);
    if ptr.is_null() {
        return None;
    }
    core::ptr::copy_nonoverlapping(code.as_ptr(), ptr, code.len());
    let result = f(ptr as usize);
    core::ptr::write_bytes(ptr, 0, layout.size());
    alloc::alloc::dealloc(ptr, layout);
    Some(result)
}

fn validated_image<'a>(bytes: &'a [u8], pin: &[u8; 32]) -> Result<ImageRef<'a>, ()> {
    let image = ImageRef::parse(bytes).map_err(|_| ())?;
    if image.arch() != 0
        || keccak(bytes) != *pin
        || image.params_hash() != &params_hash(&PARAMS)
        || image.stack_bytes() > MAX_ENTRY_STACK
        || image.scratch_bytes() != 0
    {
        return Err(());
    }
    Ok(image)
}

/// # Safety
/// `base + off` must point to a live polynomial entry with the generated ABI.
unsafe fn call_poly_entry(
    base: usize,
    off: usize,
    input: &[i32; N],
    output: &mut [i32; N],
    pool: &[i32; N],
) -> u32 {
    output.copy_from_slice(input);
    let address = base.checked_add(off).expect("entry address") | 1;
    let entry: CoreEntry = core::mem::transmute(address);
    entry(
        output.as_mut_ptr() as *mut u8,
        core::ptr::null_mut(),
        core::ptr::null_mut(),
        pool.as_ptr() as *const u8,
    )
}

/// Execute one generated NTT entry at two distinct addresses and compare both
/// results with the host Rust implementation compiled for the device.
fn relocation_test() -> Result<(), &'static str> {
    step("m4-pic-ntt");
    if LWE_M4_IMAGE.len() != LWE_M4_IMAGE_LEN {
        return Err("m4 image length");
    }
    let image = validated_image(LWE_M4_IMAGE, &LWE_M4_PIN).map_err(|_| "m4 image validation")?;
    let entry = image.entry(Op::Ntt.id()).ok_or("m4 NTT entry")?;
    if entry.off as usize != LWE_M4_NTT_OFF || entry.flags as usize * 2 != LWE_M4_NTT_LEN {
        return Err("m4 NTT metadata");
    }
    let code = image.code();
    let pool_bytes = image.pool();
    if pool_bytes.len() != N * 4 {
        return Err("m4 pool length");
    }

    unsafe {
        with_zeroed::<[i32; N], _>(|pool| {
            for (i, c) in pool.iter_mut().enumerate() {
                let at = i * 4;
                *c = i32::from_le_bytes([
                    pool_bytes[at],
                    pool_bytes[at + 1],
                    pool_bytes[at + 2],
                    pool_bytes[at + 3],
                ]);
            }
            with_zeroed::<[i32; N], _>(|input| {
                for (i, c) in input.iter_mut().enumerate() {
                    *c = ((i as i32 * 7919 + 13) % Q) as i32;
                }
                with_zeroed::<[i32; N], _>(|expected| {
                    expected.copy_from_slice(input);
                    ntt(expected);
                    with_zeroed::<[i32; N], _>(|actual| {
                        with_code(code, |base_a| {
                            with_code(code, |base_b| {
                                if base_a == base_b {
                                    return Err("m4 relocation addresses");
                                }
                                let status =
                                    call_poly_entry(base_a, LWE_M4_NTT_OFF, input, actual, pool);
                                if status != 0 || actual != expected {
                                    return Err("m4 NTT first base");
                                }
                                let status =
                                    call_poly_entry(base_b, LWE_M4_NTT_OFF, input, actual, pool);
                                if status != 0 || actual != expected {
                                    return Err("m4 NTT second base");
                                }
                                let _ = hprintln!(
                                    "m4 NTT pic ok code {} bases {:x} {:x}",
                                    code.len(),
                                    base_a,
                                    base_b
                                );
                                Ok(())
                            })
                            .ok_or("m4 second code alloc")?
                        })
                        .ok_or("m4 first code alloc")?
                    })
                    .ok_or("m4 actual alloc")?
                })
                .ok_or("m4 expected alloc")?
            })
            .ok_or("m4 input alloc")?
        })
        .ok_or("m4 pool alloc")?
    }
}

#[derive(Clone, Copy)]
struct SecretRange {
    start: usize,
    end: usize,
    used: bool,
}

impl SecretRange {
    const EMPTY: Self = Self {
        start: 0,
        end: 0,
        used: false,
    };
}

/// Resident code, pool, and handle-based data storage.  The struct is pinned
/// in a heap allocation so pointers passed to PIC remain stable.
#[repr(C, align(4))]
struct CoreArena {
    data: [u8; DATA_BYTES],
    code: [u8; CODE_WINDOW],
    pool: [u8; POOL_WINDOW],
    image: *const u8,
    image_len: usize,
    pool_len: usize,
    code_base: usize,
    data_used: usize,
    secret: [SecretRange; 32],
}

impl CoreArena {
    fn init(&mut self, bytes: &'static [u8], pin: &[u8; 32]) -> Result<(), &'static str> {
        let image = validated_image(bytes, pin).map_err(|_| "m4 image validation")?;
        if image.pool().len() > POOL_WINDOW {
            return Err("m4 pool window");
        }
        self.pool.fill(0);
        self.pool[..image.pool().len()].copy_from_slice(image.pool());
        self.image = bytes.as_ptr();
        self.image_len = bytes.len();
        self.pool_len = image.pool().len();
        self.code_base = usize::MAX;
        self.data_used = 0;
        self.secret = [SecretRange::EMPTY; 32];
        Ok(())
    }

    fn image(&self) -> &'static [u8] {
        unsafe { core::slice::from_raw_parts(self.image, self.image_len) }
    }

    fn data_ptr(&mut self, handle: usize, len: usize) -> Result<*mut u8, &'static str> {
        let end = handle.checked_add(len).ok_or("m4 handle overflow")?;
        if len == 0 || end > DATA_BYTES {
            return Err("m4 handle bounds");
        }
        Ok(unsafe { self.data.as_mut_ptr().add(handle) })
    }

    fn note_written(&mut self, start: usize, len: usize) -> Result<(), ()> {
        let end = start.checked_add(len).ok_or(())?;
        if len == 0 || end > DATA_BYTES {
            return Err(());
        }
        self.data_used = self.data_used.max(end);
        Ok(())
    }

    fn is_secret(&self, start: usize, len: usize) -> bool {
        let Some(end) = start.checked_add(len) else {
            return true;
        };
        self.secret
            .iter()
            .any(|range| range.used && start < range.end && range.start < end)
    }

    fn mark_secret(&mut self, start: usize, len: usize) -> Result<(), ()> {
        let end = start.checked_add(len).ok_or(())?;
        if len == 0 || end > DATA_BYTES {
            return Err(());
        }
        for range in self.secret.iter_mut() {
            if range.used && start <= range.end && range.start <= end {
                range.start = range.start.min(start);
                range.end = range.end.max(end);
                return Ok(());
            }
        }
        let free = self.secret.iter_mut().find(|range| !range.used).ok_or(())?;
        *free = SecretRange {
            start,
            end,
            used: true,
        };
        Ok(())
    }

    /// Declassify exactly `start..end`, splitting a spanning secret range so
    /// bytes on both sides remain secret. A missing split slot fails closed
    /// before any range is modified.
    fn publish(&mut self, start: usize, len: usize) -> Result<(), ()> {
        let end = start.checked_add(len).ok_or(())?;
        if len == 0 || end > DATA_BYTES || end > self.data_used {
            return Err(());
        }
        let split_count = self
            .secret
            .iter()
            .filter(|range| range.used && range.start < start && range.end > end)
            .count();
        if split_count > 1 {
            return Err(());
        }
        let free = if split_count == 1 {
            Some(
                self.secret
                    .iter()
                    .position(|range| !range.used)
                    .ok_or(())?,
            )
        } else {
            None
        };
        let mut split_end = None;
        for index in 0..self.secret.len() {
            let mut range = self.secret[index];
            if !range.used || start >= range.end || range.start >= end {
                continue;
            }
            if range.start >= start && range.end <= end {
                range.used = false;
            } else if range.start < start && range.end > end {
                split_end = Some(range.end);
                range.end = start;
            } else if range.start < start {
                range.end = start;
            } else {
                range.start = end;
            }
            self.secret[index] = range;
        }
        if let Some(old_end) = split_end {
            let slot = free.ok_or(())?;
            self.secret[slot] = SecretRange {
                start: end,
                end: old_end,
                used: true,
            };
        }
        Ok(())
    }

    fn dispatch(
        &mut self,
        op: u16,
        a: *mut u8,
        b: *mut u8,
        c: *mut u8,
    ) -> Result<u32, &'static str> {
        self.dispatch_flags(op, 0, a, b, c)
    }

    fn dispatch_flags(
        &mut self,
        op: u16,
        flags: u32,
        a: *mut u8,
        b: *mut u8,
        c: *mut u8,
    ) -> Result<u32, &'static str> {
        let image = validated_image(self.image(), &LWE_M4_PIN).map_err(|_| "m4 dispatch image")?;
        if image.pool().len() != self.pool_len {
            return Err("m4 pool changed");
        }
        let entry = image.entry(op).ok_or("m4 unknown op")?;
        let image_offset = image.entry_image_offset(entry).ok_or("m4 entry offset")?;
        let entry_len = entry.flags as usize * 2;
        let (window, within) =
            entry_window(image_offset, entry_len, CODE_WINDOW, image.as_bytes().len())
                .ok_or("m4 entry window")?;
        if self.code_base != window {
            evm_rt::page::fill_window(image.as_bytes(), window, &mut self.code);
            self.code_base = window;
        }
        let address = (self.code.as_ptr() as usize)
            .checked_add(within)
            .ok_or("m4 entry address")?
            | 1;
        let function: CoreEntry = unsafe { core::mem::transmute(address) };
        let pool = if matches!(op, x if x == Op::LinComb.id() || x == Op::Reduce.id() || x == Op::Pack.id() || x == Op::MakeHint.id()) {
            flags as usize as *const u8
        } else {
            self.pool.as_ptr() as *const u8
        };
        Ok(unsafe { function(a, b, c, pool) })
    }
}

fn write_poly(arena: &mut CoreArena, handle: usize, poly: &[i32; N]) -> Result<(), &'static str> {
    let end = handle.checked_add(N * 4).ok_or("m4 poly handle")?;
    let dst = arena.data.get_mut(handle..end).ok_or("m4 poly bounds")?;
    for (i, c) in poly.iter().enumerate() {
        dst[i * 4..i * 4 + 4].copy_from_slice(&c.to_le_bytes());
    }
    Ok(())
}

fn read_poly(arena: &CoreArena, handle: usize, poly: &mut [i32; N]) -> Result<(), &'static str> {
    let end = handle.checked_add(N * 4).ok_or("m4 poly handle")?;
    let src = arena.data.get(handle..end).ok_or("m4 poly bounds")?;
    for (i, c) in poly.iter_mut().enumerate() {
        *c = i32::from_le_bytes([src[i * 4], src[i * 4 + 1], src[i * 4 + 2], src[i * 4 + 3]]);
    }
    Ok(())
}

/// Validate, pin, page, and execute NTT and INTT through CoreArena.
fn core_arena_test() -> Result<(), &'static str> {
    step("m4-core-arena");
    unsafe {
        with_zeroed::<CoreArena, _>(|arena| {
            arena.init(LWE_M4_IMAGE, &LWE_M4_PIN)?;
            with_zeroed::<[i32; N], _>(|input| {
                for (i, c) in input.iter_mut().enumerate() {
                    *c = ((i as i32 * 7919 + 13) % Q) as i32;
                }
                with_zeroed::<[i32; N], _>(|expected| {
                    expected.copy_from_slice(input);
                    ntt(expected);
                    with_zeroed::<[i32; N], _>(|actual| {
                        write_poly(arena, 0, input)?;
                        let ptr = arena.data_ptr(0, N * 4)?;
                        if arena.dispatch(
                            Op::Ntt.id(),
                            ptr,
                            core::ptr::null_mut(),
                            core::ptr::null_mut(),
                        )? != 0
                        {
                            return Err("m4 arena NTT status");
                        }
                        read_poly(arena, 0, actual)?;
                        if actual != expected {
                            return Err("m4 arena NTT vector");
                        }

                        invntt_tomont(expected);
                        let ptr = arena.data_ptr(0, N * 4)?;
                        if arena.dispatch(
                            Op::Intt.id(),
                            ptr,
                            core::ptr::null_mut(),
                            core::ptr::null_mut(),
                        )? != 0
                        {
                            return Err("m4 arena INTT status");
                        }
                        read_poly(arena, 0, actual)?;
                        if actual != expected {
                            return Err("m4 arena INTT vector");
                        }
                        if arena.code_base != 512 {
                            return Err("m4 INTT was not paged");
                        }
                        let intt = validated_image(LWE_M4_IMAGE, &LWE_M4_PIN)
                            .map_err(|_| "m4 image")?
                            .entry(Op::Intt.id())
                            .ok_or("m4 INTT entry")?;
                        if intt.off as usize != LWE_M4_INTT_OFF
                            || intt.flags as usize * 2 != LWE_M4_INTT_LEN
                        {
                            return Err("m4 INTT metadata");
                        }

                        if arena.init(LWE_M4_IMAGE, &[0; 32]).is_ok() {
                            return Err("m4 bad pin accepted");
                        }
                        let ptr = arena.data_ptr(0, N * 4)?;
                        if arena
                            .dispatch(
                                Op::Dot.id(),
                                ptr,
                                core::ptr::null_mut(),
                                core::ptr::null_mut(),
                            )
                            .is_ok()
                        {
                            return Err("m4 unknown op accepted");
                        }
                        let _ = hprintln!(
                            "m4 CoreArena ok NTT+INTT code-window {} arena {}",
                            arena.code_base,
                            core::mem::size_of::<CoreArena>()
                        );
                        Ok(())
                    })
                    .ok_or("m4 arena actual alloc")?
                })
                .ok_or("m4 arena expected alloc")?
            })
            .ok_or("m4 arena input alloc")?
        })
        .ok_or("m4 CoreArena alloc")?
    }
}

fn fill_poly(arena: &mut CoreArena, handle: usize, poly_index: usize) -> Result<(), &'static str> {
    let end = handle.checked_add(N * 4).ok_or("m4 fill handle")?;
    let dst = arena.data.get_mut(handle..end).ok_or("m4 fill bounds")?;
    for (i, out) in dst.chunks_exact_mut(4).enumerate() {
        let c =
            (((i as i32 + 1) * (poly_index as i32 + 1) * 7919 + poly_index as i32 * 13) % Q) as i32;
        out.copy_from_slice(&c.to_le_bytes());
    }
    Ok(())
}

/// Differential tests for pointwise, accumulating pointwise, and 4x4 MATVEC.
fn ring_ops_test() -> Result<(), &'static str> {
    step("m4-ring-ops");
    unsafe {
        with_zeroed::<CoreArena, _>(|arena| {
            arena.init(LWE_M4_IMAGE, &LWE_M4_PIN)?;
            with_zeroed::<[i32; N], _>(|a| {
                with_zeroed::<[i32; N], _>(|b| {
                    with_zeroed::<[i32; N], _>(|acc| {
                        with_zeroed::<[i32; N], _>(|tmp| {
                            // POINTWISE
                            fill_poly(arena, PW_A, 31)?;
                            fill_poly(arena, PW_B, 32)?;
                            read_poly(arena, PW_A, a)?;
                            read_poly(arena, PW_B, b)?;
                            pointwise_montgomery_into(a, b, acc);
                            write_poly(arena, PW_EXPECTED, acc)?;
                            let out = arena.data_ptr(PW_OUT, N * 4)?;
                            let pa = arena.data_ptr(PW_A, N * 4)?;
                            let pb = arena.data_ptr(PW_B, N * 4)?;
                            if arena.dispatch(Op::Pointwise.id(), out, pa, pb)? != 0 {
                                return Err("m4 pointwise status");
                            }
                            read_poly(arena, PW_OUT, acc)?;
                            read_poly(arena, PW_EXPECTED, tmp)?;
                            if acc != tmp {
                                return Err("m4 pointwise vector");
                            }

                            // POINTWISE_ACC
                            fill_poly(arena, PW_OUT, 33)?;
                            read_poly(arena, PW_OUT, acc)?;
                            pointwise_montgomery_into(a, b, tmp);
                            for i in 0..N {
                                acc[i] += tmp[i];
                            }
                            write_poly(arena, PW_EXPECTED, acc)?;
                            let out = arena.data_ptr(PW_OUT, N * 4)?;
                            let pa = arena.data_ptr(PW_A, N * 4)?;
                            let pb = arena.data_ptr(PW_B, N * 4)?;
                            if arena.dispatch(Op::PointwiseAcc.id(), out, pa, pb)? != 0 {
                                return Err("m4 pointwise-acc status");
                            }
                            read_poly(arena, PW_OUT, acc)?;
                            read_poly(arena, PW_EXPECTED, tmp)?;
                            if acc != tmp {
                                return Err("m4 pointwise-acc vector");
                            }

                            // Fill A[4][4] and v[4], then compute the reference
                            // one row at a time in the same data arena.
                            for p in 0..16 {
                                fill_poly(arena, MAT_A + p * N * 4, p)?;
                            }
                            for p in 0..4 {
                                fill_poly(arena, MAT_V + p * N * 4, 16 + p)?;
                            }
                            for row in 0..4 {
                                for col in 0..4 {
                                    read_poly(arena, MAT_A + (row * 4 + col) * N * 4, a)?;
                                    read_poly(arena, MAT_V + col * N * 4, b)?;
                                    if col == 0 {
                                        pointwise_montgomery_into(a, b, acc);
                                    } else {
                                        pointwise_montgomery_into(a, b, tmp);
                                        for i in 0..N {
                                            acc[i] += tmp[i];
                                        }
                                    }
                                }
                                write_poly(arena, MAT_EXPECTED + row * N * 4, acc)?;
                            }
                            let out = arena.data_ptr(MAT_OUT, 4 * N * 4)?;
                            let mat = arena.data_ptr(MAT_A, 16 * N * 4)?;
                            let vec = arena.data_ptr(MAT_V, 4 * N * 4)?;
                            if arena.dispatch(Op::MatVec.id(), out, mat, vec)? != 0 {
                                return Err("m4 matvec status");
                            }
                            for row in 0..4 {
                                read_poly(arena, MAT_OUT + row * N * 4, acc)?;
                                read_poly(arena, MAT_EXPECTED + row * N * 4, tmp)?;
                                if acc != tmp {
                                    return Err("m4 matvec vector");
                                }
                            }
                            if arena.code_base != 2048 {
                                return Err("m4 matvec was not paged");
                            }
                            let _ = hprintln!(
                                "m4 pointwise/acc/matvec ok code-window {} image {}",
                                arena.code_base,
                                LWE_M4_IMAGE_LEN
                            );
                            Ok(())
                        })
                        .ok_or("m4 ring tmp alloc")?
                    })
                    .ok_or("m4 ring acc alloc")?
                })
                .ok_or("m4 ring b alloc")?
            })
            .ok_or("m4 ring a alloc")?
        })
        .ok_or("m4 ring CoreArena alloc")?
    }
}

/// Differential tests for flag-controlled LinComb, Reduce, and Pack entries.
fn flag_ops_test() -> Result<(), &'static str> {
    step("m4-flag-ops");
    unsafe {
        with_zeroed::<CoreArena, _>(|arena| {
            arena.init(LWE_M4_IMAGE, &LWE_M4_PIN)?;
            with_zeroed::<[i32; N], _>(|a| {
                with_zeroed::<[i32; N], _>(|b| {
                    with_zeroed::<[i32; N], _>(|expected| {
                        with_zeroed::<[i32; N], _>(|actual| {
                            for i in 0..N {
                                a[i] = (i as i32 * 7919 + 13) % Q;
                                b[i] = (i as i32 * 104729 + 17) % Q;
                                expected[i] = reduce32(a[i].wrapping_sub(b[i]));
                            }
                            write_poly(arena, 0, a)?;
                            write_poly(arena, 1024, b)?;
                            let out = arena.data_ptr(2048, N * 4)?;
                            let pa = arena.data_ptr(0, N * 4)?;
                            let pb = arena.data_ptr(1024, N * 4)?;
                            if arena.dispatch_flags(Op::LinComb.id(), 1, out, pa, pb)? != 0 {
                                return Err("m4 lincomb status");
                            }
                            read_poly(arena, 2048, actual)?;
                            if actual != expected {
                                return Err("m4 lincomb vector");
                            }

                            for i in 0..N {
                                expected[i] = reduce32(a[i]);
                            }
                            let out = arena.data_ptr(2048, N * 4)?;
                            let input = arena.data_ptr(0, N * 4)?;
                            if arena.dispatch_flags(
                                Op::Reduce.id(),
                                0,
                                out,
                                input,
                                core::ptr::null_mut(),
                            )? != 0
                            {
                                return Err("m4 reduce status");
                            }
                            read_poly(arena, 2048, actual)?;
                            if actual != expected {
                                return Err("m4 reduce vector");
                            }

                            for i in 0..N {
                                expected[i] = caddq(a[i]);
                            }
                            let out = arena.data_ptr(2048, N * 4)?;
                            let input = arena.data_ptr(0, N * 4)?;
                            if arena.dispatch_flags(
                                Op::Reduce.id(),
                                1,
                                out,
                                input,
                                core::ptr::null_mut(),
                            )? != 0
                            {
                                return Err("m4 caddq status");
                            }
                            read_poly(arena, 2048, actual)?;
                            if actual != expected {
                                return Err("m4 caddq vector");
                            }

                            for (i, c) in a.iter_mut().enumerate() {
                                *c = (i % 44) as i32;
                            }
                            write_poly(arena, 0, a)?;
                            let packed = lwe_core::mldsa44::polyw1_pack(a);
                            let out = arena.data_ptr(3072, 192)?;
                            let input = arena.data_ptr(0, N * 4)?;
                            if arena.dispatch_flags(
                                Op::Pack.id(),
                                1,
                                out,
                                input,
                                core::ptr::null_mut(),
                            )? != 0
                            {
                                return Err("m4 pack status");
                            }
                            if arena.data[3072..3072 + 192] != packed[..] {
                                return Err("m4 pack vector");
                            }
                            if arena.code_base != 6656 {
                                return Err("m4 pack was not paged");
                            }
                            let _ = hprintln!("m4 flag ops ok code-window {}", arena.code_base);
                            Ok(())
                        })
                        .ok_or("m4 flag actual alloc")?
                    })
                    .ok_or("m4 flag expected alloc")?
                })
                .ok_or("m4 flag b alloc")?
            })
            .ok_or("m4 flag a alloc")?
        })
        .ok_or("m4 flag CoreArena alloc")?
    }
}

fn rounding_input(poly: &mut [i32; N]) {
    for (i, c) in poly.iter_mut().enumerate() {
        *c = (i as i32 * 7919 + 13) % Q;
    }
    poly[0] = 0;
    poly[1] = 1;
    poly[2] = GAMMA2;
    poly[3] = GAMMA2 + 1;
    poly[4] = (Q - 1) / 2;
    poly[5] = Q - 1;
    poly[6] = 43 * 2 * GAMMA2;
    poly[7] = 43 * 2 * GAMMA2 + 1;
}

/// Differential tests for the complete ML-DSA-44 rounding family.
fn rounding_test() -> Result<(), &'static str> {
    step("m4-rounding");
    unsafe {
        with_zeroed::<CoreArena, _>(|arena| {
            arena.init(LWE_M4_IMAGE, &LWE_M4_PIN)?;
            with_zeroed::<[i32; N], _>(|a| {
                with_zeroed::<[i32; N], _>(|b| {
                    with_zeroed::<[i32; N], _>(|acc| {
                        with_zeroed::<[i32; N], _>(|tmp| {
                            // Power2Round
                            rounding_input(a);
                            write_poly(arena, R_IN, a)?;
                            for i in 0..N {
                                let (hi, lo) = power2round(a[i], D);
                                acc[i] = hi;
                                tmp[i] = lo;
                            }
                            let out = arena.data_ptr(R_OUT, N * 4)?;
                            let input = arena.data_ptr(R_IN, N * 4)?;
                            let out2 = arena.data_ptr(R_OUT2, N * 4)?;
                            if arena.dispatch(Op::Power2Round.id(), out, input, out2)? != 0 {
                                return Err("m4 power2round status");
                            }
                            read_poly(arena, R_OUT, a)?;
                            read_poly(arena, R_OUT2, b)?;
                            if a != acc || b != tmp {
                                return Err("m4 power2round vector");
                            }

                            // Decompose
                            rounding_input(a);
                            write_poly(arena, R_IN, a)?;
                            for i in 0..N {
                                let (hi, lo) = decompose(a[i], GAMMA2);
                                acc[i] = hi;
                                tmp[i] = lo;
                            }
                            let out = arena.data_ptr(R_OUT, N * 4)?;
                            let input = arena.data_ptr(R_IN, N * 4)?;
                            let out2 = arena.data_ptr(R_OUT2, N * 4)?;
                            if arena.dispatch(Op::Decompose.id(), out, input, out2)? != 0 {
                                return Err("m4 decompose status");
                            }
                            read_poly(arena, R_OUT, a)?;
                            read_poly(arena, R_OUT2, b)?;
                            if a != acc || b != tmp {
                                return Err("m4 decompose vector");
                            }

                            // HighBits and LowBits
                            rounding_input(a);
                            write_poly(arena, R_IN, a)?;
                            for i in 0..N {
                                let (hi, lo) = decompose(a[i], GAMMA2);
                                acc[i] = hi;
                                tmp[i] = lo;
                            }
                            let out = arena.data_ptr(R_OUT, N * 4)?;
                            let input = arena.data_ptr(R_IN, N * 4)?;
                            if arena.dispatch(
                                Op::HighBits.id(),
                                out,
                                input,
                                core::ptr::null_mut(),
                            )? != 0
                            {
                                return Err("m4 highbits status");
                            }
                            read_poly(arena, R_OUT, b)?;
                            if b != acc {
                                return Err("m4 highbits vector");
                            }
                            let out = arena.data_ptr(R_OUT, N * 4)?;
                            let input = arena.data_ptr(R_IN, N * 4)?;
                            if arena.dispatch(
                                Op::LowBits.id(),
                                out,
                                input,
                                core::ptr::null_mut(),
                            )? != 0
                            {
                                return Err("m4 lowbits status");
                            }
                            read_poly(arena, R_OUT, b)?;
                            if b != tmp {
                                return Err("m4 lowbits vector");
                            }

                            // MakeHint, including exact -gamma2 cases.
                            rounding_input(a);
                            a[0] = GAMMA2 + 1;
                            a[1] = -GAMMA2 - 1;
                            a[2] = -GAMMA2;
                            a[3] = -GAMMA2;
                            a[4] = 0;
                            a[5] = GAMMA2;
                            for i in 0..N {
                                b[i] = (i % 3) as i32;
                            }
                            b[2] = 1;
                            b[3] = 0;
                            write_poly(arena, R_IN, a)?;
                            write_poly(arena, R_A, b)?;
                            for i in 0..N {
                                acc[i] = make_hint(a[i], b[i], GAMMA2) as i32;
                            }
                            let out = arena.data_ptr(R_OUT, N * 4)?;
                            let a0 = arena.data_ptr(R_IN, N * 4)?;
                            let a1 = arena.data_ptr(R_A, N * 4)?;
                            if arena.dispatch(Op::MakeHint.id(), out, a0, a1)? != 0 {
                                return Err("m4 makehint status");
                            }
                            read_poly(arena, R_OUT, a)?;
                            if a != acc {
                                return Err("m4 makehint vector");
                            }

                            // UseHint with alternating zero and nonzero hints.
                            rounding_input(a);
                            for i in 0..N {
                                b[i] = (i % 2) as i32;
                                acc[i] = use_hint(a[i], b[i] as u32, GAMMA2);
                            }
                            write_poly(arena, R_IN, a)?;
                            write_poly(arena, R_A, b)?;
                            let out = arena.data_ptr(R_OUT, N * 4)?;
                            let input = arena.data_ptr(R_IN, N * 4)?;
                            let hints = arena.data_ptr(R_A, N * 4)?;
                            if arena.dispatch(Op::UseHint.id(), out, input, hints)? != 0 {
                                return Err("m4 usehint status");
                            }
                            read_poly(arena, R_OUT, a)?;
                            if a != acc {
                                return Err("m4 usehint vector");
                            }
                            if arena.code_base != 5120 {
                                return Err("m4 usehint was not paged");
                            }
                            let _ = hprintln!(
                                "m4 rounding ok code-window {} image {}",
                                arena.code_base,
                                LWE_M4_IMAGE_LEN
                            );
                            Ok(())
                        })
                        .ok_or("m4 rounding tmp alloc")?
                    })
                    .ok_or("m4 rounding acc alloc")?
                })
                .ok_or("m4 rounding b alloc")?
            })
            .ok_or("m4 rounding a alloc")?
        })
        .ok_or("m4 rounding CoreArena alloc")?
    }
}

pub fn self_test() -> Result<(), &'static str> {
    relocation_test()?;
    core_arena_test()?;
    ring_ops_test()?;
    flag_ops_test()?;
    rounding_test()
}
