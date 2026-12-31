//! Generated thumb1 PIC core and CoreArena (M4).
//!
//! The prototype in `lwe_device.rs` remains a separate differential oracle.
//! This module validates and executes generated image bytes; it does not call
//! the prototype's whole-scheme native entry points.

use core::alloc::Layout;

use cortex_m_semihosting::hprintln;
use evm_rt::keccak::keccak;
use lwe_core::mldsa::{invntt_tomont, ntt, N};
use lwe_core::mldsa44::PARAMS;
use lwe_core::pic::entry_window;
use lwe_core::reduce::Q;
use lwe_core::{params_hash, ImageRef, Op};

use super::step;

include!(concat!(env!("OUT_DIR"), "/lwe_m4.rs"));

const CODE_WINDOW: usize = 512;
const POOL_WINDOW: usize = 1024;
const DATA_BYTES: usize = 32 * 1024;
const MAX_ENTRY_STACK: u16 = 512;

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
                                let status = call_poly_entry(
                                    base_a,
                                    LWE_M4_NTT_OFF,
                                    input,
                                    actual,
                                    pool,
                                );
                                if status != 0 || actual != expected {
                                    return Err("m4 NTT first base");
                                }
                                let status = call_poly_entry(
                                    base_b,
                                    LWE_M4_NTT_OFF,
                                    input,
                                    actual,
                                    pool,
                                );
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

    fn dispatch(
        &mut self,
        op: u16,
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
        let (window, within) = entry_window(
            image_offset,
            entry_len,
            CODE_WINDOW,
            image.as_bytes().len(),
        )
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
        let pool = self.pool.as_ptr() as *const u8;
        Ok(unsafe { function(a, b, c, pool) })
    }
}

fn write_poly(
    arena: &mut CoreArena,
    handle: usize,
    poly: &[i32; N],
) -> Result<(), &'static str> {
    let end = handle.checked_add(N * 4).ok_or("m4 poly handle")?;
    let dst = arena.data.get_mut(handle..end).ok_or("m4 poly bounds")?;
    for (i, c) in poly.iter().enumerate() {
        dst[i * 4..i * 4 + 4].copy_from_slice(&c.to_le_bytes());
    }
    Ok(())
}

fn read_poly(
    arena: &CoreArena,
    handle: usize,
    poly: &mut [i32; N],
) -> Result<(), &'static str> {
    let end = handle.checked_add(N * 4).ok_or("m4 poly handle")?;
    let src = arena.data.get(handle..end).ok_or("m4 poly bounds")?;
    for (i, c) in poly.iter_mut().enumerate() {
        *c = i32::from_le_bytes([
            src[i * 4],
            src[i * 4 + 1],
            src[i * 4 + 2],
            src[i * 4 + 3],
        ]);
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
                        if arena.dispatch(Op::Ntt.id(), ptr, core::ptr::null_mut(), core::ptr::null_mut())? != 0 {
                            return Err("m4 arena NTT status");
                        }
                        read_poly(arena, 0, actual)?;
                        if actual != expected {
                            return Err("m4 arena NTT vector");
                        }

                        invntt_tomont(expected);
                        let ptr = arena.data_ptr(0, N * 4)?;
                        if arena.dispatch(Op::Intt.id(), ptr, core::ptr::null_mut(), core::ptr::null_mut())? != 0 {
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
                            .dispatch(Op::Dot.id(), ptr, core::ptr::null_mut(), core::ptr::null_mut())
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

pub fn self_test() -> Result<(), &'static str> {
    relocation_test()?;
    core_arena_test()
}
