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

/// `KECCAKF1600` (EIP-8563): 24-round Keccak-f[1600] over a 200-byte buffer
/// read and written as 25 little-endian 64-bit lanes, in place.
pub fn permute(state: &mut [u8; 200]) {
    let mut lanes = [0u64; 25];
    for (i, lane) in lanes.iter_mut().enumerate() {
        let b = &state[i * 8..i * 8 + 8];
        *lane = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    }
    keccak::f1600(&mut lanes);
    for (i, lane) in lanes.iter().enumerate() {
        state[i * 8..i * 8 + 8].copy_from_slice(&lane.to_le_bytes());
    }
}
