//! Sparse EVM storage as a flat map.
//!
//! The external key is `keccak("evm.slot.v1" || address || slot)`, so the
//! port never sees the raw address or slot. With an on-device key the value
//! is sealed with ChaCha20-Poly1305 before it leaves; the nonce is the first
//! 12 bytes of the map key (unique per slot) and the AAD binds address and slot.

use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce, Tag};

use crate::keccak::keccak;

pub const RECORD_PLAIN: usize = 1 + 32;
pub const RECORD_SEALED: usize = 1 + 12 + 32 + 16;

pub fn map_key(address: &[u8; 20], slot: &[u8; 32]) -> [u8; 32] {
    let mut pre = [0u8; 11 + 20 + 32];
    pre[..11].copy_from_slice(b"evm.slot.v1");
    pre[11..31].copy_from_slice(address);
    pre[31..63].copy_from_slice(slot);
    keccak(&pre)
}

pub fn seal(
    key: Option<&[u8; 32]>,
    map_key: &[u8; 32],
    address: &[u8; 20],
    slot: &[u8; 32],
    plain: &[u8; 32],
    out: &mut [u8],
) -> Result<usize, ()> {
    match key {
        None => {
            if out.len() < RECORD_PLAIN {
                return Err(());
            }
            out[0] = 0x00;
            out[1..33].copy_from_slice(plain);
            Ok(RECORD_PLAIN)
        }
        Some(k) => {
            if out.len() < RECORD_SEALED {
                return Err(());
            }
            let cipher = ChaCha20Poly1305::new(Key::from_slice(k));
            let nonce_bytes: [u8; 12] = map_key[..12].try_into().unwrap();
            let nonce = Nonce::from_slice(&nonce_bytes);
            let mut buf = *plain;
            let aad = aad(address, slot);
            let tag: Tag = cipher
                .encrypt_in_place_detached(nonce, &aad, &mut buf)
                .map_err(|_| ())?;
            out[0] = 0x01;
            out[1..13].copy_from_slice(&nonce_bytes);
            out[13..45].copy_from_slice(&buf);
            out[45..61].copy_from_slice(&tag);
            Ok(RECORD_SEALED)
        }
    }
}

pub fn open(
    key: Option<&[u8; 32]>,
    map_key: &[u8; 32],
    address: &[u8; 20],
    slot: &[u8; 32],
    record: &[u8],
) -> Result<[u8; 32], ()> {
    if record.is_empty() {
        return Err(());
    }
    match (key, record[0]) {
        (None, 0x00) => {
            if record.len() < RECORD_PLAIN {
                return Err(());
            }
            let mut p = [0u8; 32];
            p.copy_from_slice(&record[1..33]);
            Ok(p)
        }
        (Some(k), 0x01) => {
            if record.len() < RECORD_SEALED {
                return Err(());
            }
            let mut nonce_bytes = [0u8; 12];
            nonce_bytes.copy_from_slice(&record[1..13]);
            let expect: [u8; 12] = map_key[..12].try_into().unwrap();
            if nonce_bytes != expect {
                return Err(());
            }
            let cipher = ChaCha20Poly1305::new(Key::from_slice(k));
            let nonce = Nonce::from_slice(&nonce_bytes);
            let mut buf = [0u8; 32];
            buf.copy_from_slice(&record[13..45]);
            let mut tag = Tag::default();
            tag.copy_from_slice(&record[45..61]);
            let aad = aad(address, slot);
            cipher
                .decrypt_in_place_detached(nonce, &aad, &mut buf, &tag)
                .map_err(|_| ())?;
            Ok(buf)
        }
        _ => Err(()),
    }
}

/// Key for one spilled code page. Not an `SLOAD` slot: the prefix differs.
pub fn code_key(address: &[u8; 20], page: u32) -> [u8; 32] {
    prefixed(b"evm.code.v1", address, page)
}

/// Key for one spilled memory page. Not an `SLOAD` slot.
pub fn mem_key(address: &[u8; 20], page: u32) -> [u8; 32] {
    prefixed(b"evm.mem.v1", address, page)
}

/// AAD slot that binds the page. The first bytes are the prefix, the last four the index.
pub fn page_slot(prefix: &[u8], page: u32) -> [u8; 32] {
    let mut slot = [0u8; 32];
    let n = prefix.len().min(16);
    slot[..n].copy_from_slice(&prefix[..n]);
    slot[28..32].copy_from_slice(&page.to_be_bytes());
    slot
}

fn prefixed(prefix: &[u8], address: &[u8; 20], page: u32) -> [u8; 32] {
    let mut pre = [0u8; 16 + 20 + 4];
    pre[..prefix.len()].copy_from_slice(prefix);
    pre[16..36].copy_from_slice(address);
    pre[36..40].copy_from_slice(&page.to_be_bytes());
    keccak(&pre)
}

fn aad(address: &[u8; 20], slot: &[u8; 32]) -> [u8; 52] {
    let mut a = [0u8; 52];
    a[..20].copy_from_slice(address);
    a[20..].copy_from_slice(slot);
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spill_keys_are_not_storage_slots() {
        let addr = [0x11u8; 20];
        let page = 256u32;
        let slot = page_slot(b"evm.mem.v1", page);
        assert_ne!(mem_key(&addr, page), map_key(&addr, &slot));
        assert_ne!(mem_key(&addr, page), code_key(&addr, page));
        assert_ne!(mem_key(&addr, page), mem_key(&addr, page + 1));
    }

    #[test]
    fn sealed_page_roundtrip() {
        let addr = [0x22u8; 20];
        let key = mem_key(&addr, 4);
        let slot = page_slot(b"evm.mem.v1", 4);
        let plain = [0x11u8; 32];
        let device = [0x42u8; 32];
        let mut rec = [0u8; RECORD_SEALED];
        let n = seal(Some(&device), &key, &addr, &slot, &plain, &mut rec).unwrap();
        assert_eq!(rec[0], 0x01);
        assert_eq!(n, RECORD_SEALED);
        let opened = open(Some(&device), &key, &addr, &slot, &rec[..n]).unwrap();
        assert_eq!(opened, plain);
        let mut plain_rec = [0u8; RECORD_PLAIN];
        let n = seal(None, &key, &addr, &slot, &plain, &mut plain_rec).unwrap();
        assert_eq!(plain_rec[0], 0x00);
        assert_eq!(open(None, &key, &addr, &slot, &plain_rec[..n]).unwrap(), plain);
    }
}
