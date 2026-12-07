use digest::Digest;
use sha3::Keccak256;

pub fn keccak(data: &[u8]) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(data);
    let d = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&d);
    out
}

pub fn selector(sig: &str) -> [u8; 4] {
    let h = keccak(sig.as_bytes());
    [h[0], h[1], h[2], h[3]]
}

/// ABI-encode a call: 4-byte selector plus 32-byte words.
pub fn calldata(sig: &str, words: &[[u8; 32]]) -> Calldata {
    let mut buf = [0u8; 4 + 32 * 8];
    let sel = selector(sig);
    buf[..4].copy_from_slice(&sel);
    let mut n = 4;
    for w in words.iter().take(8) {
        buf[n..n + 32].copy_from_slice(w);
        n += 32;
    }
    Calldata { buf, len: n }
}

pub struct Calldata {
    pub buf: [u8; 4 + 32 * 8],
    pub len: usize,
}

impl Calldata {
    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}
