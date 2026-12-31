//! SHAKE128 / SHAKE256 sponge over the Keccak-f[1600] permutation, written
//! here so `lwe-core` has no dependency (and so the sponge is the same code an
//! EVM `KECCAKF1600` program runs).

const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

const ROT: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// One Keccak-f[1600] round permutation on 25 little-endian lanes.
pub fn permute(s: &mut [u64; 25]) {
    for r in 0..24 {
        // theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                s[x + 5 * y] ^= d;
            }
        }
        // rho + pi
        let mut b = [0u64; 25];
        for x in 0..5 {
            for y in 0..5 {
                let idx = x + 5 * y;
                let nx = y;
                let ny = (2 * x + 3 * y) % 5;
                b[nx + 5 * ny] = s[idx].rotate_left(ROT[idx]);
            }
        }
        // chi
        for x in 0..5 {
            for y in 0..5 {
                s[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
            }
        }
        // iota
        s[0] ^= RC[r];
    }
}

/// SHAKE sponge state.
#[derive(Clone)]
pub struct Shake {
    st: [u64; 25],
    rate: usize,
    pos: usize,
    finalized: bool,
}

impl Shake {
    pub fn new(rate: usize) -> Self {
        Shake {
            st: [0u64; 25],
            rate,
            pos: 0,
            finalized: false,
        }
    }
    pub fn new128() -> Self {
        Self::new(168)
    }
    pub fn new256() -> Self {
        Self::new(136)
    }
    pub fn absorb(&mut self, data: &[u8]) {
        for &b in data {
            self.st[self.pos / 8] ^= (b as u64) << (8 * (self.pos % 8));
            self.pos += 1;
            if self.pos == self.rate {
                permute(&mut self.st);
                self.pos = 0;
            }
        }
    }
    pub fn finalize(&mut self) {
        self.finalize_domain(0x1f);
    }
    fn finalize_domain(&mut self, domain: u8) {
        if self.finalized {
            return;
        }
        self.st[self.pos / 8] ^= (domain as u64) << (8 * (self.pos % 8));
        self.pos = self.rate - 1;
        self.st[self.pos / 8] ^= 0x80 << (8 * (self.pos % 8));
        permute(&mut self.st);
        self.pos = 0;
        self.finalized = true;
    }
    pub fn squeeze(&mut self, out: &mut [u8]) {
        if !self.finalized {
            self.finalize();
        }
        for b in out.iter_mut() {
            if self.pos == self.rate {
                permute(&mut self.st);
                self.pos = 0;
            }
            *b = (self.st[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
            self.pos += 1;
        }
    }
    pub fn squeeze_blocks(&mut self, out: &mut [u8], blocks: usize) {
        if !self.finalized {
            self.finalize();
        }
        // squeeze whole rate blocks
        let need = blocks * self.rate;
        let mut at = 0;
        while at < out.len() && at < need {
            let take = (self.rate - (self.pos % self.rate)).min(out.len() - at);
            for i in 0..take {
                out[at + i] = (self.st[(self.pos + i) / 8] >> (8 * ((self.pos + i) % 8))) as u8;
            }
            at += take;
            self.pos += take;
            if self.pos == self.rate {
                permute(&mut self.st);
                self.pos = 0;
            }
        }
    }
}

/// Keccak-256 (domain 0x01), used for parameter and image pins.
pub fn keccak256(data: &[u8], out: &mut [u8; 32]) {
    let mut h = Shake::new(136);
    h.absorb(data);
    h.finalize_domain(0x01);
    h.squeeze(out);
}

/// Convenience: SHAKE128 over `data` into `out`.
pub fn shake128(data: &[u8], out: &mut [u8]) {
    let mut h = Shake::new128();
    h.absorb(data);
    h.finalize();
    h.squeeze(out);
}

/// Convenience: SHAKE256 over `data` into `out`.
pub fn shake256(data: &[u8], out: &mut [u8]) {
    let mut h = Shake::new256();
    h.absorb(data);
    h.finalize();
    h.squeeze(out);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> alloc::string::String {
        use core::fmt::Write;
        let mut s = alloc::string::String::new();
        for x in b {
            let _ = write!(s, "{x:02x}");
        }
        s
    }

    #[test]
    fn keccak_vectors() {
        let mut out = [0u8; 32];
        keccak256(b"", &mut out);
        assert_eq!(
            hex(&out),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
        keccak256(b"abc", &mut out);
        assert_eq!(
            hex(&out),
            "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
        );
    }

    #[test]
    fn shake_vectors() {
        let mut out = [0u8; 64];
        shake128(b"abc", &mut out[..32]);
        assert_eq!(
            hex(&out[..32]),
            "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"
        );
        shake256(b"abc", &mut out);
        assert_eq!(
            hex(&out),
            "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739\
             d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
        );
        shake128(b"", &mut out[..32]);
        assert_eq!(
            hex(&out[..32]),
            "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
        );
    }
}
