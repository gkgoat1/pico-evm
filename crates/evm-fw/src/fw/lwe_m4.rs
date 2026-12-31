//! Generated thumb1 PIC core (M4).
//!
//! The prototype in `lwe_device.rs` remains a separate differential oracle.
//! This module executes generated image bytes; it does not call the prototype's
//! whole-scheme native entry points.

use core::alloc::Layout;

use cortex_m_semihosting::hprintln;
use lwe_core::mldsa::{ntt, N};
use lwe_core::reduce::Q;

use super::step;

include!(concat!(env!("OUT_DIR"), "/lwe_m4.rs"));

type NttEntry = extern "C" fn(
    *mut i32,
    *mut i32,
    *mut i32,
    *const i32,
) -> u32;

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

/// # Safety
/// `base + off` must point to a live NTT entry with the generated ABI.
unsafe fn call_ntt(
    base: usize,
    off: usize,
    input: &[i32; N],
    output: &mut [i32; N],
    pool: &[i32; N],
) -> u32 {
    output.copy_from_slice(input);
    let address = base.checked_add(off).expect("NTT address") | 1;
    let entry: NttEntry = core::mem::transmute(address);
    entry(
        output.as_mut_ptr(),
        core::ptr::null_mut(),
        core::ptr::null_mut(),
        pool.as_ptr(),
    )
}

fn le_u16(bytes: &[u8], at: usize) -> Result<u16, &'static str> {
    let raw = bytes.get(at..at + 2).ok_or("image header")?;
    Ok(u16::from_le_bytes([raw[0], raw[1]]))
}

fn le_u32(bytes: &[u8], at: usize) -> Result<u32, &'static str> {
    let raw = bytes.get(at..at + 4).ok_or("image header")?;
    Ok(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]))
}

/// Execute one generated NTT entry at two distinct addresses and compare both
/// results with the host Rust implementation compiled for the device.
pub fn self_test() -> Result<(), &'static str> {
    step("m4-pic-ntt");
    if LWE_M4_IMAGE.len() != LWE_M4_IMAGE_LEN || LWE_M4_IMAGE.get(..4) != Some(b"LWE1") {
        return Err("m4 image magic");
    }
    if le_u16(LWE_M4_IMAGE, 4)? != 0 || le_u16(LWE_M4_IMAGE, 6)? != 1 {
        return Err("m4 image version");
    }
    let code_len = le_u32(LWE_M4_IMAGE, 40)? as usize;
    let code_end = 64usize.checked_add(code_len).ok_or("m4 code length")?;
    let code = LWE_M4_IMAGE.get(64..code_end).ok_or("m4 code window")?;
    if LWE_M4_NTT_OFF % 2 != 0
        || LWE_M4_NTT_LEN == 0
        || LWE_M4_NTT_OFF + LWE_M4_NTT_LEN > code.len()
    {
        return Err("m4 NTT bounds");
    }
    let pool_off = le_u16(LWE_M4_IMAGE, 50)? as usize;
    let pool_bytes = LWE_M4_IMAGE.get(pool_off..).ok_or("m4 pool")?;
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
                                let status = call_ntt(
                                    base_a,
                                    LWE_M4_NTT_OFF,
                                    input,
                                    actual,
                                    pool,
                                );
                                if status != 0 || actual != expected {
                                    return Err("m4 NTT first base");
                                }
                                let status = call_ntt(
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
