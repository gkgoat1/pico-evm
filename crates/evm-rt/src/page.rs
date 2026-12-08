//! Resident windows for code and memory.
//!
//! A contract may be [`crate::limits::MAX_CODE`] bytes and may expand memory to
//! [`crate::limits::MEM_LIMIT`]. The image keeps [`crate::limits::CODE_WINDOW`]
//! of code and [`crate::limits::MEM_BYTES`] of memory. The rest is addressed
//! by offset and filled from the sealed store or a stable backing pointer.

use crate::limits::{CODE_WINDOW, MEM_BYTES};

/// Program of a jump that lands past the resident code window and returns 7.
pub fn far_jump(buf: &mut [u8]) -> usize {
    let dest = 0x1004usize;
    let tail = [0x5bu8, 0x60, 0x07, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3];
    let len = dest + tail.len();
    if buf.len() < len {
        return 0;
    }
    buf[..len].fill(0);
    buf[0] = 0x61;
    buf[1] = 0x10;
    buf[2] = 0x04;
    buf[3] = 0x56;
    buf[dest..len].copy_from_slice(&tail);
    len
}

/// `MSTORE` 0x11 at offset 8192, then return that word.
pub fn high_mem() -> [u8; 18] {
    [
        0x60, 0x11, 0x61, 0x20, 0x00, 0x52, 0x61, 0x20, 0x00, 0x51, 0x60, 0x00, 0x52, 0x60, 0x20,
        0x60, 0x00, 0xf3,
    ]
}

/// Window start that covers `pc` and `span` bytes after it.
pub fn window_base(pc: usize, span: usize, len: usize) -> usize {
    if len == 0 {
        return 0;
    }
    let pc = pc.min(len - 1);
    let aligned = pc & !31;
    let end = pc.saturating_add(span);
    if end > aligned.saturating_add(CODE_WINDOW) && pc >= 32 {
        pc & !31
    } else {
        aligned
    }
}

/// Copy `full[win..]` into `buf`, zeroing the rest of the window.
pub fn fill_window(full: &[u8], win: usize, buf: &mut [u8]) {
    buf.fill(0);
    if win >= full.len() {
        return;
    }
    let n = (full.len() - win).min(buf.len());
    buf[..n].copy_from_slice(&full[win..win + n]);
}

/// True when a memory range sits entirely in the resident window.
pub fn in_resident(offset: usize, len: usize) -> bool {
    if len == 0 {
        return true;
    }
    offset.checked_add(len).is_some_and(|end| end <= MEM_BYTES)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn far_jump_lands_past_the_window() {
        let mut buf = [0u8; 8192];
        let n = far_jump(&mut buf);
        assert!(n > CODE_WINDOW);
        assert_eq!(&buf[..4], &[0x61, 0x10, 0x04, 0x56]);
        assert_eq!(buf[0x1004], 0x5b);
        assert_eq!(buf[n - 1], 0xf3);
        let base = window_base(0x1004, 33, n);
        assert!(base > 0);
        assert!(0x1004 >= base && 0x1004 + 33 <= base + CODE_WINDOW);
        let mut window = [0u8; CODE_WINDOW];
        fill_window(&buf[..n], base, &mut window);
        assert_eq!(window[0x1004 - base], 0x5b);
    }

    #[test]
    fn resident_memory_stops_at_the_window() {
        assert!(in_resident(0, 32));
        assert!(in_resident(MEM_BYTES - 32, 32));
        assert!(!in_resident(MEM_BYTES - 16, 32));
        assert!(!in_resident(MEM_BYTES, 32));
    }
}
