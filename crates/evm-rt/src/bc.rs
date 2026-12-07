//! Tiny bytecode builder for opcode tests. Fixed buffer, no allocator.

pub struct Bc {
    pub buf: [u8; 1024],
    pub len: usize,
}

impl Bc {
    pub fn new() -> Self {
        Self { buf: [0; 1024], len: 0 }
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.len]
    }

    fn push_bytes(&mut self, b: &[u8]) -> &mut Self {
        let n = self.len;
        self.buf[n..n + b.len()].copy_from_slice(b);
        self.len = n + b.len();
        self
    }

    pub fn op(&mut self, op: u8) -> &mut Self {
        self.push_bytes(&[op])
    }

    pub fn push1(&mut self, v: u8) -> &mut Self {
        self.push_bytes(&[0x60, v])
    }

    pub fn push_word(&mut self, w: &[u8; 32]) -> &mut Self {
        // Smallest push that preserves the value.
        let mut start = 0;
        while start < 31 && w[start] == 0 {
            start += 1;
        }
        let n = 32 - start;
        let op = 0x60 + (n as u8 - 1);
        self.op(op);
        self.push_bytes(&w[start..])
    }

    pub fn push_u64(&mut self, v: u64) -> &mut Self {
        let mut w = [0u8; 32];
        w[24..].copy_from_slice(&v.to_be_bytes());
        self.push_word(&w)
    }

    /// Store the top of stack at memory 0 and return 32 bytes.
    pub fn ret_top(&mut self) -> &mut Self {
        self.push1(0).op(0x52).push1(0x20).push1(0).op(0xf3)
    }
}

impl Default for Bc {
    fn default() -> Self {
        Self::new()
    }
}
