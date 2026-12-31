//! Position-independent image dispatch geometry.

/// Locate an entry in a power-of-two resident code window.
///
/// `image_offset` includes the 64-byte image header.  The returned pair is the
/// window's image offset and the entry's byte offset within that window.  An
/// entry that crosses a window boundary is rejected rather than executed with
/// stale bytes from two pages.
pub fn entry_window(
    image_offset: usize,
    entry_len: usize,
    window: usize,
    image_len: usize,
) -> Option<(usize, usize)> {
    if window == 0 || !window.is_power_of_two() || entry_len == 0 || entry_len > window {
        return None;
    }
    let end = image_offset.checked_add(entry_len)?;
    if end > image_len {
        return None;
    }
    let base = image_offset & !(window - 1);
    let window_end = base.checked_add(window)?;
    if end > window_end {
        return None;
    }
    Some((base, image_offset - base))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resident_and_paged_entries() {
        assert_eq!(entry_window(64, 256, 512, 2048), Some((0, 64)));
        assert_eq!(entry_window(512, 308, 512, 2048), Some((512, 0)));
        assert_eq!(entry_window(600, 100, 512, 2048), Some((512, 88)));
    }

    #[test]
    fn rejects_crossing_and_invalid_windows() {
        assert_eq!(entry_window(500, 100, 512, 2048), None);
        assert_eq!(entry_window(64, 513, 512, 2048), None);
        assert_eq!(entry_window(64, 0, 512, 2048), None);
        assert_eq!(entry_window(64, 10, 0, 2048), None);
        assert_eq!(entry_window(64, 10, 100, 2048), None);
        assert_eq!(entry_window(usize::MAX, 2, 512, 2048), None);
        assert_eq!(entry_window(2000, 100, 512, 2048), None);
    }
}
