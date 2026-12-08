//! Byte pipe between the device and a server.
//!
//! Frames are versioned and carry a session id. `send` and `recv` are poll
//! style: `0` finished, `1` would block, a negative value is a hard error.
//! Nothing here knows about the interpreter, embassy, a radio, or RISC-V.

#![cfg_attr(not(test), no_std)]

use core::ffi::c_void;

pub const VERSION: u8 = 1;
pub const MAX_PAYLOAD: usize = 256;
pub const HEADER: usize = 10;
pub const DIR_TO_DEVICE: u8 = 0;
pub const DIR_TO_SERVER: u8 = 1;

pub const OK: i32 = 0;
pub const PENDING: i32 = 1;
pub const ERR: i32 = -1;
pub const ERR_SIZE: i32 = -2;
pub const ERR_FULL: i32 = -3;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct IoReq {
    pub direction: u32,
    pub session: u32,
    pub ptr: *mut u8,
    pub len: u32,
}

pub type FnIo = extern "C" fn(*mut c_void, *mut IoReq) -> i32;

#[derive(Clone, Copy)]
pub struct Event {
    pub session: u32,
    pub len: u16,
    pub data: [u8; MAX_PAYLOAD],
}

pub struct Pipe<const N: usize> {
    buf: [u8; N],
    head: usize,
    len: usize,
}

impl<const N: usize> Pipe<N> {
    pub const fn new() -> Self {
        Self { buf: [0; N], head: 0, len: 0 }
    }

    pub fn pending_bytes(&self) -> usize {
        self.len
    }

    pub fn send(&mut self, direction: u8, session: u32, payload: &[u8]) -> i32 {
        if payload.len() > MAX_PAYLOAD {
            return ERR_SIZE;
        }
        let need = HEADER + payload.len();
        if self.len + need > N {
            return PENDING;
        }
        let mut hdr = [0u8; HEADER];
        hdr[0] = VERSION;
        hdr[1] = direction;
        hdr[2..6].copy_from_slice(&session.to_be_bytes());
        hdr[6..10].copy_from_slice(&(payload.len() as u32).to_be_bytes());
        self.write(&hdr);
        self.write(payload);
        OK
    }

    pub fn recv(&mut self, direction: &mut u8, session: &mut u32, dst: &mut [u8], out_len: &mut u32) -> i32 {
        if self.len < HEADER {
            return PENDING;
        }
        let mut hdr = [0u8; HEADER];
        self.peek(&mut hdr);
        if hdr[0] != VERSION {
            return ERR;
        }
        let n = u32::from_be_bytes(hdr[6..10].try_into().unwrap()) as usize;
        if n > MAX_PAYLOAD {
            return ERR_SIZE;
        }
        if self.len < HEADER + n {
            return PENDING;
        }
        if dst.len() < n {
            return ERR_SIZE;
        }
        self.skip(HEADER);
        self.read(&mut dst[..n]);
        *direction = hdr[1];
        *session = u32::from_be_bytes(hdr[2..6].try_into().unwrap());
        *out_len = n as u32;
        OK
    }

    pub(crate) fn write(&mut self, src: &[u8]) {
        for &b in src {
            let at = (self.head + self.len) % N;
            self.buf[at] = b;
            self.len += 1;
        }
    }

    fn peek(&self, dst: &mut [u8]) {
        for (i, slot) in dst.iter_mut().enumerate() {
            *slot = self.buf[(self.head + i) % N];
        }
    }

    fn read(&mut self, dst: &mut [u8]) {
        self.peek(dst);
        self.skip(dst.len());
    }

    fn skip(&mut self, n: usize) {
        self.head = (self.head + n) % N;
        self.len -= n;
    }
}

impl<const N: usize> Default for Pipe<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// `to_device` is what the server has sent. `to_server` is what the device has sent.
pub struct Duplex<const N: usize> {
    pub to_device: Pipe<N>,
    pub to_server: Pipe<N>,
}

impl<const N: usize> Duplex<N> {
    pub const fn new() -> Self {
        Self { to_device: Pipe::new(), to_server: Pipe::new() }
    }

    pub fn server_send(&mut self, session: u32, payload: &[u8]) -> i32 {
        self.to_device.send(DIR_TO_DEVICE, session, payload)
    }

    pub fn device_send(&mut self, session: u32, payload: &[u8]) -> i32 {
        self.to_server.send(DIR_TO_SERVER, session, payload)
    }

    pub fn device_recv(&mut self, session: &mut u32, dst: &mut [u8], out_len: &mut u32) -> i32 {
        let mut direction = 0u8;
        let rc = self.to_device.recv(&mut direction, session, dst, out_len);
        if rc == OK && direction != DIR_TO_DEVICE {
            return ERR;
        }
        rc
    }

    pub fn server_recv(&mut self, session: &mut u32, dst: &mut [u8], out_len: &mut u32) -> i32 {
        let mut direction = 0u8;
        let rc = self.to_server.recv(&mut direction, session, dst, out_len);
        if rc == OK && direction != DIR_TO_SERVER {
            return ERR;
        }
        rc
    }
}

impl<const N: usize> Default for Duplex<N> {
    fn default() -> Self {
        Self::new()
    }
}

pub struct Ingress<const Q: usize> {
    events: [Event; Q],
    head: usize,
    len: usize,
}

impl<const Q: usize> Ingress<Q> {
    pub const fn new() -> Self {
        Self {
            events: [Event { session: 0, len: 0, data: [0; MAX_PAYLOAD] }; Q],
            head: 0,
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn pop(&mut self) -> Option<Event> {
        if self.len == 0 {
            return None;
        }
        let ev = self.events[self.head];
        self.head = (self.head + 1) % Q;
        self.len -= 1;
        Some(ev)
    }

    /// Read one frame addressed to the device and enqueue it.
    /// Does not call the interpreter.
    pub fn poll<const N: usize>(&mut self, duplex: &mut Duplex<N>) -> i32 {
        if self.len == Q {
            return ERR_FULL;
        }
        let mut session = 0u32;
        let mut buf = [0u8; MAX_PAYLOAD];
        let mut n = 0u32;
        let rc = duplex.device_recv(&mut session, &mut buf, &mut n);
        if rc != OK {
            return rc;
        }
        let mut data = [0u8; MAX_PAYLOAD];
        let len = n as usize;
        data[..len].copy_from_slice(&buf[..len]);
        let at = (self.head + self.len) % Q;
        self.events[at] = Event { session, len: len as u16, data };
        self.len += 1;
        OK
    }
}

impl<const Q: usize> Default for Ingress<Q> {
    fn default() -> Self {
        Self::new()
    }
}

/// `direction` 1 sends toward the server. `direction` 0 receives from it.
pub fn io_poll<const N: usize>(duplex: &mut Duplex<N>, req: &mut IoReq) -> i32 {
    if req.ptr.is_null() && req.len != 0 {
        return ERR;
    }
    let bytes = unsafe { core::slice::from_raw_parts_mut(req.ptr, req.len as usize) };
    match req.direction {
        1 => duplex.device_send(req.session, bytes),
        0 => {
            let mut session = req.session;
            let mut n = 0u32;
            let rc = duplex.device_recv(&mut session, bytes, &mut n);
            if rc == OK {
                if session != req.session {
                    return ERR;
                }
                req.len = n;
            }
            rc
        }
        _ => ERR,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let mut pipe = Pipe::<64>::new();
        assert_eq!(pipe.send(DIR_TO_DEVICE, 7, b"hi"), OK);
        let mut dir = 0u8;
        let mut session = 0u32;
        let mut dst = [0u8; 8];
        let mut n = 0u32;
        assert_eq!(pipe.recv(&mut dir, &mut session, &mut dst, &mut n), OK);
        assert_eq!(dir, DIR_TO_DEVICE);
        assert_eq!(session, 7);
        assert_eq!(n, 2);
        assert_eq!(&dst[..2], b"hi");
    }

    #[test]
    fn recv_pending_when_empty() {
        let mut pipe = Pipe::<64>::new();
        let mut dir = 0u8;
        let mut session = 0u32;
        let mut dst = [0u8; 8];
        let mut n = 0u32;
        assert_eq!(pipe.recv(&mut dir, &mut session, &mut dst, &mut n), PENDING);
    }

    #[test]
    fn send_pending_when_full() {
        let mut pipe = Pipe::<12>::new();
        assert_eq!(pipe.send(0, 1, b"ab"), OK);
        assert_eq!(pipe.send(0, 1, b"cd"), PENDING);
    }

    #[test]
    fn reject_bad_version_and_oversize() {
        let mut pipe = Pipe::<64>::new();
        assert_eq!(pipe.send(0, 1, &[0u8; MAX_PAYLOAD + 1]), ERR_SIZE);
        let mut raw = [0u8; 10];
        raw[0] = 9;
        pipe.write(&raw);
        let mut dir = 0;
        let mut session = 0;
        let mut dst = [0u8; 4];
        let mut n = 0;
        assert_eq!(pipe.recv(&mut dir, &mut session, &mut dst, &mut n), ERR);
    }

    #[test]
    fn ingress_orders_sessions_and_keeps_a_full_queue() {
        let mut duplex = Duplex::<128>::new();
        assert_eq!(duplex.server_send(3, b"one"), OK);
        assert_eq!(duplex.server_send(4, b"two"), OK);
        let mut ingress = Ingress::<1>::new();
        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.poll(&mut duplex), ERR_FULL);
        assert_eq!(duplex.to_device.pending_bytes(), HEADER + 3);
        let ev = ingress.pop().unwrap();
        assert_eq!(ev.session, 3);
        assert_eq!(&ev.data[..ev.len as usize], b"one");
        assert_eq!(ingress.poll(&mut duplex), OK);
        let ev = ingress.pop().unwrap();
        assert_eq!(ev.session, 4);
    }

    #[test]
    fn io_poll_send_then_recv() {
        let mut duplex = Duplex::<128>::new();
        let mut body = *b"ping";
        let mut req = IoReq {
            direction: 1,
            session: 9,
            ptr: body.as_mut_ptr(),
            len: 4,
        };
        assert_eq!(io_poll(&mut duplex, &mut req), OK);
        let mut got = [0u8; 8];
        let mut session = 0u32;
        let mut n = 0u32;
        assert_eq!(duplex.server_recv(&mut session, &mut got, &mut n), OK);
        assert_eq!(session, 9);
        assert_eq!(&got[..4], b"ping");
    }
}
