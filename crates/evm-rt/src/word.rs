//! 256-bit big-endian words used by the host (balances, ABI, storage).
//! The interpreter has its own arithmetic in Thumb assembly.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word(pub [u8; 32]);

impl Word {
    pub const ZERO: Self = Self([0u8; 32]);
    pub const MAX: Self = Self([0xff; 32]);

    pub fn from_u64(v: u64) -> Self {
        let mut w = [0u8; 32];
        w[24..].copy_from_slice(&v.to_be_bytes());
        Self(w)
    }

    pub fn from_u8(v: u8) -> Self {
        Self::from_u64(v as u64)
    }

    pub fn is_zero(self) -> bool {
        self.0.iter().all(|b| *b == 0)
    }

    pub fn bit0(self) -> bool {
        self.0[31] & 1 == 1
    }

    pub fn as_u64(self) -> Option<u64> {
        if self.0[..24].iter().any(|b| *b != 0) {
            None
        } else {
            let mut b = [0u8; 8];
            b.copy_from_slice(&self.0[24..]);
            Some(u64::from_be_bytes(b))
        }
    }
}

impl Default for Word {
    fn default() -> Self {
        Self::ZERO
    }
}

pub fn add(a: &Word, b: &Word) -> (Word, bool) {
    let mut out = [0u8; 32];
    let mut carry = 0u16;
    for i in (0..32).rev() {
        let s = a.0[i] as u16 + b.0[i] as u16 + carry;
        out[i] = (s & 0xff) as u8;
        carry = s >> 8;
    }
    (Word(out), carry != 0)
}

pub fn sub(a: &Word, b: &Word) -> (Word, bool) {
    let mut out = [0u8; 32];
    let mut borrow = 0i16;
    for i in (0..32).rev() {
        let s = a.0[i] as i16 - b.0[i] as i16 - borrow;
        if s < 0 {
            out[i] = (s + 256) as u8;
            borrow = 1;
        } else {
            out[i] = s as u8;
            borrow = 0;
        }
    }
    (Word(out), borrow != 0)
}

pub fn lt(a: &Word, b: &Word) -> bool {
    a.0 < b.0
}

pub fn address_word(addr: &[u8; 20]) -> Word {
    let mut w = [0u8; 32];
    w[12..].copy_from_slice(addr);
    Word(w)
}

pub fn low_address(word: &[u8; 32]) -> [u8; 20] {
    let mut a = [0u8; 20];
    a.copy_from_slice(&word[12..]);
    a
}

pub fn hex_encode(bytes: &[u8]) -> heapless_hex::Buf {
    let mut out = [0u8; 512];
    let n = core::cmp::min(bytes.len(), 256);
    const H: &[u8; 16] = b"0123456789abcdef";
    for i in 0..n {
        out[i * 2] = H[(bytes[i] >> 4) as usize];
        out[i * 2 + 1] = H[(bytes[i] & 0xf) as usize];
    }
    heapless_hex::Buf { bytes: out, len: n * 2 }
}

pub fn hex_decode(s: &str, out: &mut [u8]) -> Option<usize> {
    let b = s.as_bytes();
    if b.len() % 2 != 0 || b.len() / 2 > out.len() {
        return None;
    }
    let n = b.len() / 2;
    for i in 0..n {
        out[i] = (hex_val(b[i * 2])? << 4) | hex_val(b[i * 2 + 1])?;
    }
    Some(n)
}

fn hex_val(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// Tiny owned hex buffer so firmware can print without alloc.
pub mod heapless_hex {
    pub struct Buf {
        pub bytes: [u8; 512],
        pub len: usize,
    }
    impl Buf {
        pub fn as_str(&self) -> &str {
            core::str::from_utf8(&self.bytes[..self.len]).unwrap_or("")
        }
    }
}
