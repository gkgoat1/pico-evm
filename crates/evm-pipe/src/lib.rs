//! Poll-style framed byte pipe.
//!
//! Wire format, big-endian, 10-byte header then payload:
//! version (`u8`, must be [`VERSION`]), direction (`u8`, [`DIR_TO_DEVICE`] or
//! [`DIR_TO_SERVER`]), session id (`u32`), payload length (`u32`), payload.
//!
//! Every poll returns [`OK`] (0), [`PENDING`] (1), or a negative hard
//! error. A pipe drops bytes only when a call returns [`OK`]. Pending
//! and hard errors leave the buffer unchanged, so a short destination or a
//! full ingress queue can be retried. A header that is already illegal
//! (version, direction, or length) is a hard error as soon as those 10 bytes
//! are buffered; the body does not have to arrive first.
//!
//! `no_std` and no allocation. No embassy, EVM interpreter, radio, or RISC-V.

#![cfg_attr(not(test), no_std)]

/// Header version this crate reads and writes.
pub const VERSION: u8 = 1;

/// Size of the fixed header in bytes.
pub const HEADER: usize = 10;

/// Largest payload a frame may carry.
pub const MAX_PAYLOAD: usize = 256;

/// Direction byte for bytes moving toward the device.
pub const DIR_TO_DEVICE: u8 = 0;

/// Direction byte for bytes moving toward the server.
pub const DIR_TO_SERVER: u8 = 1;

/// The call finished.
pub const OK: i32 = 0;

/// Would block: no room to send, or no complete frame to receive.
pub const PENDING: i32 = 1;

/// Version, direction, or pointer is not usable.
pub const ERR: i32 = -1;

/// Declared length is above [`MAX_PAYLOAD`], or the destination is shorter than the payload.
pub const ERR_SIZE: i32 = -2;

/// The ingress queue has no free slot.
pub const ERR_FULL: i32 = -3;

const _: () = assert!(DIR_TO_DEVICE == 0 && DIR_TO_SERVER == 1);
const _: () = assert!(HEADER == 10 && MAX_PAYLOAD == 256);

#[derive(Clone, Copy)]
struct FrameHeader {
    version: u8,
    direction: u8,
    session: u32,
    length: u32,
}

impl FrameHeader {
    fn encode(self) -> [u8; HEADER] {
        let mut out = [0u8; HEADER];
        out[0] = self.version;
        out[1] = self.direction;
        out[2..6].copy_from_slice(&self.session.to_be_bytes());
        out[6..10].copy_from_slice(&self.length.to_be_bytes());
        out
    }

    fn decode(bytes: &[u8]) -> Self {
        Self {
            version: bytes[0],
            direction: bytes[1],
            session: u32::from_be_bytes([bytes[2], bytes[3], bytes[4], bytes[5]]),
            length: u32::from_be_bytes([bytes[6], bytes[7], bytes[8], bytes[9]]),
        }
    }
}

fn direction_ok(direction: u8) -> bool {
    direction == DIR_TO_DEVICE || direction == DIR_TO_SERVER
}

/// Byte buffer that frames one direction of traffic.
///
/// Storage is a linear buffer. A finished recv slides any later bytes down
/// to the front. `N` is the capacity in bytes, header included.
pub struct Pipe<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> Pipe<N> {
    /// Empty pipe.
    pub const fn new() -> Self {
        Self {
            buf: [0; N],
            len: 0,
        }
    }

    /// Bytes currently stored, including any partial frame.
    pub fn pending_bytes(&self) -> usize {
        self.len
    }

    /// Same as [`pending_bytes`](Self::pending_bytes).
    pub fn len(&self) -> usize {
        self.pending_bytes()
    }

    /// No bytes stored.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Drop buffered bytes and wipe them.
    pub fn clear(&mut self) {
        self.buf[..self.len].fill(0);
        self.len = 0;
    }

    /// Append one frame.
    ///
    /// `direction` is stored as given. [`recv`](Self::recv) accepts only
    /// [`DIR_TO_DEVICE`] and [`DIR_TO_SERVER`]. A payload longer than
    /// [`MAX_PAYLOAD`] is [`ERR_SIZE`] and writes nothing. If the free
    /// space cannot hold the header plus the payload, the result is
    /// [`PENDING`] and the buffer is unchanged.
    #[must_use]
    pub fn send(&mut self, direction: u8, session: u32, payload: &[u8]) -> i32 {
        if payload.len() > MAX_PAYLOAD {
            return ERR_SIZE;
        }
        let need = HEADER + payload.len();
        if self.len + need > N {
            return PENDING;
        }
        let hdr = FrameHeader {
            version: VERSION,
            direction,
            session,
            length: payload.len() as u32,
        }
        .encode();
        let start = self.len;
        self.buf[start..start + HEADER].copy_from_slice(&hdr);
        self.buf[start + HEADER..start + need].copy_from_slice(payload);
        self.len += need;
        OK
    }

    /// Copy one full frame's payload into `dst`.
    ///
    /// On [`OK`], `direction`, `session`, and `out_len` describe that
    /// frame and the frame is removed. Otherwise those outputs are left
    /// unchanged and the buffer is left unchanged.
    ///
    /// [`PENDING`] means a full frame is not buffered yet. [`ERR`] means the
    /// version is not 1 or the direction is not 0 or 1. [`ERR_SIZE`] means
    /// the declared length is above [`MAX_PAYLOAD`], or `dst` is shorter
    /// than the payload.
    #[must_use]
    pub fn recv(
        &mut self,
        direction: &mut u8,
        session: &mut u32,
        dst: &mut [u8],
        out_len: &mut u32,
    ) -> i32 {
        self.recv_with(None, direction, session, dst, out_len)
    }

    fn recv_with(
        &mut self,
        expected_dir: Option<u8>,
        direction: &mut u8,
        session: &mut u32,
        dst: &mut [u8],
        out_len: &mut u32,
    ) -> i32 {
        let hdr = match self.inspect(Some(dst.len()), expected_dir) {
            Ok(hdr) => hdr,
            Err(code) => return code,
        };
        let n = hdr.length as usize;
        let total = HEADER + n;
        dst[..n].copy_from_slice(&self.buf[HEADER..total]);
        *direction = hdr.direction;
        *session = hdr.session;
        *out_len = hdr.length;
        self.consume(total);
        OK
    }

    /// `Ok` only when a full legal frame is buffered and fits `dst_len`.
    ///
    /// `dst_len == None` skips the destination-size check. `expected_dir`
    /// demands that exact direction byte.
    fn inspect(
        &self,
        dst_len: Option<usize>,
        expected_dir: Option<u8>,
    ) -> Result<FrameHeader, i32> {
        if self.len < HEADER {
            return Err(PENDING);
        }
        let hdr = FrameHeader::decode(&self.buf[..HEADER]);
        if hdr.version != VERSION {
            return Err(ERR);
        }
        if hdr.length > MAX_PAYLOAD as u32 {
            return Err(ERR_SIZE);
        }
        if !direction_ok(hdr.direction) {
            return Err(ERR);
        }
        if let Some(expected) = expected_dir {
            if hdr.direction != expected {
                return Err(ERR);
            }
        }
        let total = HEADER + hdr.length as usize;
        if self.len < total {
            return Err(PENDING);
        }
        if let Some(cap) = dst_len {
            if cap < hdr.length as usize {
                return Err(ERR_SIZE);
            }
        }
        Ok(hdr)
    }

    fn consume(&mut self, n: usize) {
        let rest = self.len - n;
        if rest > 0 {
            self.buf.copy_within(n..self.len, 0);
        }
        self.buf[rest..self.len].fill(0);
        self.len = rest;
    }

    #[cfg(test)]
    fn ingest(&mut self, bytes: &[u8]) -> i32 {
        if self.len + bytes.len() > N {
            return PENDING;
        }
        let start = self.len;
        self.buf[start..start + bytes.len()].copy_from_slice(bytes);
        self.len += bytes.len();
        OK
    }

    #[cfg(test)]
    fn bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

/// In-memory duplex adapter.
///
/// The server writes toward the device on `to_device` (direction 0). The
/// device writes toward the server on `to_server` (direction 1).
pub struct Duplex<const N: usize> {
    /// Frames the server has queued for the device (direction 0).
    pub to_device: Pipe<N>,
    /// Frames the device has queued for the server (direction 1).
    pub to_server: Pipe<N>,
}

impl<const N: usize> Duplex<N> {
    /// Both directions empty.
    pub const fn new() -> Self {
        Self {
            to_device: Pipe::new(),
            to_server: Pipe::new(),
        }
    }

    /// Wipe both directions.
    pub fn clear(&mut self) {
        self.to_device.clear();
        self.to_server.clear();
    }

    /// Append a direction-0 frame on the device-bound pipe.
    #[must_use]
    pub fn server_send(&mut self, session: u32, payload: &[u8]) -> i32 {
        self.to_device.send(DIR_TO_DEVICE, session, payload)
    }

    /// Append a direction-1 frame on the server-bound pipe.
    #[must_use]
    pub fn device_send(&mut self, session: u32, payload: &[u8]) -> i32 {
        self.to_server.send(DIR_TO_SERVER, session, payload)
    }

    /// Read one frame from the device-bound pipe.
    ///
    /// The frame's direction byte must be [`DIR_TO_DEVICE`]. Outputs and the
    /// buffer follow [`Pipe::recv`].
    #[must_use]
    pub fn device_recv(&mut self, session: &mut u32, dst: &mut [u8], out_len: &mut u32) -> i32 {
        let mut direction = 0u8;
        self.to_device
            .recv_with(Some(DIR_TO_DEVICE), &mut direction, session, dst, out_len)
    }

    /// Read one frame from the server-bound pipe.
    ///
    /// The frame's direction byte must be [`DIR_TO_SERVER`].
    #[must_use]
    pub fn server_recv(&mut self, session: &mut u32, dst: &mut [u8], out_len: &mut u32) -> i32 {
        let mut direction = 0u8;
        self.to_server
            .recv_with(Some(DIR_TO_SERVER), &mut direction, session, dst, out_len)
    }
}

impl<const N: usize> Default for Pipe<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> Default for Duplex<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// One ingress event. `len` is the number of valid bytes at the front of `data`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    pub session: u32,
    pub len: u16,
    pub data: [u8; MAX_PAYLOAD],
}

impl Event {
    /// Zero session, zero length, zero payload.
    pub const EMPTY: Self = Self {
        session: 0,
        len: 0,
        data: [0; MAX_PAYLOAD],
    };
}

/// Fixed ring of events. `Q` is the number of slots.
///
/// `head` is the next slot to pop. `len` is how many events are stored.
pub struct Ingress<const Q: usize> {
    events: [Event; Q],
    len: usize,
    head: usize,
}

impl<const Q: usize> Ingress<Q> {
    /// Empty queue.
    pub const fn new() -> Self {
        Self {
            events: [Event::EMPTY; Q],
            len: 0,
            head: 0,
        }
    }

    /// Events stored.
    pub fn len(&self) -> usize {
        self.len
    }

    /// No events stored.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Enqueue `event`.
    ///
    /// [`ERR_SIZE`] if `event.len` is above [`MAX_PAYLOAD`].
    /// [`ERR_FULL`] if every slot is occupied; the queue is unchanged.
    #[must_use]
    pub fn push(&mut self, event: Event) -> i32 {
        if event.len as usize > MAX_PAYLOAD {
            return ERR_SIZE;
        }
        if Q == 0 || self.len >= Q {
            return ERR_FULL;
        }
        let idx = (self.head + self.len) % Q;
        self.events[idx] = event;
        self.len += 1;
        OK
    }

    /// Remove the oldest event, or `None` when the queue is empty.
    #[must_use]
    pub fn pop(&mut self) -> Option<Event> {
        if self.len == 0 || Q == 0 {
            return None;
        }
        let event = self.events[self.head];
        self.events[self.head] = Event::EMPTY;
        self.head = (self.head + 1) % Q;
        self.len -= 1;
        if self.len == 0 {
            self.head = 0;
        }
        Some(event)
    }

    /// Read at most one device-bound frame and enqueue it.
    ///
    /// [`PENDING`] if that pipe does not hold a complete frame, including
    /// when the queue is already full and the pipe is idle. [`ERR_FULL`]
    /// if a complete frame is waiting and every slot is taken; the frame stays
    /// in the pipe. Other hard errors come from the pipe and also leave the
    /// frame in place.
    #[must_use]
    pub fn poll<const N: usize>(&mut self, duplex: &mut Duplex<N>) -> i32 {
        if let Err(code) = duplex
            .to_device
            .inspect(Some(MAX_PAYLOAD), Some(DIR_TO_DEVICE))
        {
            return code;
        }
        if Q == 0 || self.len >= Q {
            return ERR_FULL;
        }
        let mut data = [0u8; MAX_PAYLOAD];
        let mut session = 0u32;
        let mut out_len = 0u32;
        let rc = duplex.device_recv(&mut session, &mut data, &mut out_len);
        if rc != OK {
            return rc;
        }
        let n = out_len as usize;
        let mut event = Event::EMPTY;
        event.session = session;
        event.len = out_len as u16;
        event.data[..n].copy_from_slice(&data[..n]);
        self.push(event)
    }
}

impl<const Q: usize> Default for Ingress<Q> {
    fn default() -> Self {
        Self::new()
    }
}

/// Host I/O request. Field order is the C ABI.
///
/// `direction` is 0 to receive toward the device, or 1 to send toward the
/// server. `ptr` addresses `len` bytes. On a finished receive, `len` becomes
/// the payload length and `session` becomes the frame's session id.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct IoReq {
    pub direction: u32,
    pub session: u32,
    pub ptr: *mut u8,
    pub len: u32,
}

const _: () = {
    #[cfg(target_pointer_width = "32")]
    {
        assert!(core::mem::size_of::<IoReq>() == 16);
        assert!(core::mem::offset_of!(IoReq, direction) == 0);
        assert!(core::mem::offset_of!(IoReq, session) == 4);
        assert!(core::mem::offset_of!(IoReq, ptr) == 8);
        assert!(core::mem::offset_of!(IoReq, len) == 12);
    }
};

/// `FnIo(user, req) -> i32`. `user` is the adapter. `req` is an [`IoReq`].
///
/// Same return convention as the other host callbacks: 0 finished, 1 pending,
/// negative on a hard error.
pub type FnIo = extern "C" fn(*mut core::ffi::c_void, *mut IoReq) -> i32;

/// Run one [`FnIo`] step against `duplex`.
///
/// Direction 1 sends `req.len` bytes from `req.ptr` toward the server.
/// Direction 0 receives one device-bound frame into `req.ptr` and, on
/// success, writes the payload length back to `req.len` and the frame session
/// back to `req.session`. Any other direction is [`ERR`].
///
/// `req.ptr` must be valid for `req.len` bytes whenever `req.len` is nonzero:
/// readable for a send, writable for a receive. A zero length does not load
/// the pointer. On a finished send, `req` is unchanged.
///
/// # Safety
///
/// The caller upholds the pointer contract above. This function is safe to
/// call only with a valid `req`; an invalid pointer is undefined behavior.
#[must_use]
pub fn io_poll<const N: usize>(duplex: &mut Duplex<N>, req: &mut IoReq) -> i32 {
    match req.direction {
        d if d == DIR_TO_SERVER as u32 => {
            let n = req.len as usize;
            if n > MAX_PAYLOAD {
                return ERR_SIZE;
            }
            if n == 0 {
                return duplex.device_send(req.session, &[]);
            }
            if req.ptr.is_null() {
                return ERR;
            }
            // Caller guarantees `ptr` is readable for `len` bytes.
            let payload = unsafe { core::slice::from_raw_parts(req.ptr, n) };
            duplex.device_send(req.session, payload)
        }
        d if d == DIR_TO_DEVICE as u32 => {
            let cap = req.len as usize;
            let mut session = req.session;
            let mut out_len = 0u32;
            let rc = if cap == 0 {
                let mut dst = [0u8; 0];
                duplex.device_recv(&mut session, &mut dst, &mut out_len)
            } else {
                if req.ptr.is_null() {
                    return ERR;
                }
                // Caller guarantees `ptr` is writable for `len` bytes.
                let dst = unsafe { core::slice::from_raw_parts_mut(req.ptr, cap) };
                duplex.device_recv(&mut session, dst, &mut out_len)
            };
            if rc == OK {
                req.session = session;
                req.len = out_len;
            }
            rc
        }
        _ => ERR,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ONE_MAX_FRAME: usize = HEADER + MAX_PAYLOAD;

    fn header_bytes(version: u8, direction: u8, session: u32, length: u32) -> [u8; HEADER] {
        let mut hdr = [0u8; HEADER];
        hdr[0] = version;
        hdr[1] = direction;
        hdr[2..6].copy_from_slice(&session.to_be_bytes());
        hdr[6..10].copy_from_slice(&length.to_be_bytes());
        hdr
    }

    fn recv_one<const N: usize>(pipe: &mut Pipe<N>, dst: &mut [u8]) -> (i32, u8, u32, u32) {
        let mut direction = 0xAAu8;
        let mut session = 0xBBBB_BBBBu32;
        let mut out_len = 0xCCCC_CCCCu32;
        let rc = pipe.recv(&mut direction, &mut session, dst, &mut out_len);
        (rc, direction, session, out_len)
    }

    fn event(session: u32, payload: &[u8]) -> Event {
        let mut ev = Event::EMPTY;
        ev.session = session;
        ev.len = payload.len() as u16;
        ev.data[..payload.len()].copy_from_slice(payload);
        ev
    }

    #[test]
    fn round_trip_one_frame() {
        let mut pipe = Pipe::<64>::new();
        assert_eq!(pipe.send(DIR_TO_SERVER, 0x1122_3344, b"AB"), OK);
        assert_eq!(
            pipe.bytes(),
            &[
                VERSION,
                DIR_TO_SERVER,
                0x11,
                0x22,
                0x33,
                0x44,
                0,
                0,
                0,
                2,
                b'A',
                b'B'
            ]
        );

        let mut dst = [0xFFu8; 8];
        let (rc, direction, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_SERVER);
        assert_eq!(session, 0x1122_3344);
        assert_eq!(out_len, 2);
        assert_eq!(&dst[..2], b"AB");
        assert_eq!(dst[2], 0xFF);
        assert!(pipe.is_empty());
        assert_eq!(recv_one(&mut pipe, &mut dst).0, PENDING);
    }

    #[test]
    fn recv_pending_on_empty() {
        let mut pipe = Pipe::<64>::new();
        let mut direction = 0xAAu8;
        let mut session = 0xBBBB_BBBBu32;
        let mut out_len = 0xCCCC_CCCCu32;
        let mut dst = [0u8; 4];
        assert_eq!(
            pipe.recv(&mut direction, &mut session, &mut dst, &mut out_len),
            PENDING
        );
        assert_eq!(direction, 0xAA);
        assert_eq!(session, 0xBBBB_BBBB);
        assert_eq!(out_len, 0xCCCC_CCCC);
        assert_eq!(dst, [0u8; 4]);
    }

    #[test]
    fn recv_pending_until_payload_arrives() {
        let mut pipe = Pipe::<32>::new();
        assert_eq!(
            pipe.ingest(&header_bytes(VERSION, DIR_TO_DEVICE, 7, 4)),
            OK
        );
        let mut dst = [0u8; 8];
        assert_eq!(recv_one(&mut pipe, &mut dst).0, PENDING);
        assert_eq!(pipe.ingest(&[1, 2]), OK);
        assert_eq!(recv_one(&mut pipe, &mut dst).0, PENDING);
        assert_eq!(pipe.ingest(&[3, 4]), OK);
        let (rc, direction, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_DEVICE);
        assert_eq!(session, 7);
        assert_eq!(out_len, 4);
        assert_eq!(&dst[..4], &[1, 2, 3, 4]);
    }

    #[test]
    fn send_pending_when_buffer_is_short() {
        let mut tiny = Pipe::<8>::new();
        assert_eq!(tiny.send(DIR_TO_DEVICE, 1, b"hi"), PENDING);
        assert_eq!(tiny.send(DIR_TO_DEVICE, 1, b""), PENDING);
        assert!(tiny.is_empty());
        let mut dst = [0u8; 8];
        assert_eq!(recv_one(&mut tiny, &mut dst).0, PENDING);

        let mut exact = Pipe::<HEADER>::new();
        assert_eq!(exact.send(DIR_TO_DEVICE, 1, b""), OK);
        assert_eq!(exact.send(DIR_TO_DEVICE, 2, b""), PENDING);
        let (rc, _, session, out_len) = recv_one(&mut exact, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(session, 1);
        assert_eq!(out_len, 0);

        let mut pipe = Pipe::<30>::new();
        assert_eq!(pipe.send(DIR_TO_DEVICE, 1, &[1, 2, 3, 4]), OK);
        assert_eq!(pipe.len(), HEADER + 4);
        assert_eq!(pipe.send(DIR_TO_DEVICE, 2, &[9u8; 20]), PENDING);
        assert_eq!(pipe.len(), HEADER + 4);
        let (rc, _, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(session, 1);
        assert_eq!(out_len, 4);
        assert_eq!(&dst[..4], &[1, 2, 3, 4]);

        let mut duplex = Duplex::<8>::new();
        assert_eq!(duplex.server_send(1, b"hi"), PENDING);
        assert_eq!(duplex.device_send(1, b""), PENDING);
    }

    #[test]
    fn reject_bad_version_and_oversized_length() {
        let mut pipe = Pipe::<64>::new();
        let big = [0u8; MAX_PAYLOAD + 1];
        assert_eq!(pipe.send(DIR_TO_DEVICE, 1, &big), ERR_SIZE);
        assert!(pipe.is_empty());

        let mut wide = Pipe::<1024>::new();
        assert_eq!(wide.send(DIR_TO_DEVICE, 1, &big), ERR_SIZE);
        assert!(wide.is_empty());

        assert_eq!(
            pipe.ingest(&header_bytes(2, DIR_TO_DEVICE, 5, 0)),
            OK
        );
        let mut direction = 0xAAu8;
        let mut session = 0xBBBB_BBBBu32;
        let mut out_len = 0xCCCC_CCCCu32;
        let mut dst = [0u8; 8];
        assert_eq!(
            pipe.recv(&mut direction, &mut session, &mut dst, &mut out_len),
            ERR
        );
        assert_eq!(direction, 0xAA);
        assert_eq!(session, 0xBBBB_BBBB);
        assert_eq!(out_len, 0xCCCC_CCCC);
        assert_eq!(pipe.len(), HEADER);
        assert_eq!(
            pipe.recv(&mut direction, &mut session, &mut dst, &mut out_len),
            ERR
        );

        pipe.clear();
        assert_eq!(
            pipe.ingest(&header_bytes(9, DIR_TO_DEVICE, 1, 4)),
            OK
        );
        assert_eq!(recv_one(&mut pipe, &mut dst).0, ERR);

        pipe.clear();
        assert_eq!(
            pipe.ingest(&header_bytes(VERSION, DIR_TO_DEVICE, 1, 257)),
            OK
        );
        assert_eq!(recv_one(&mut pipe, &mut dst).0, ERR_SIZE);
        assert_eq!(pipe.len(), HEADER);

        pipe.clear();
        assert_eq!(
            pipe.ingest(&header_bytes(VERSION, DIR_TO_DEVICE, 1, u32::MAX)),
            OK
        );
        let mut empty = [];
        assert_eq!(recv_one(&mut pipe, &mut empty).0, ERR_SIZE);

        pipe.clear();
        assert_eq!(
            pipe.ingest(&header_bytes(VERSION, 9, 1, 0)),
            OK
        );
        assert_eq!(recv_one(&mut pipe, &mut dst).0, ERR);

        pipe.clear();
        let max = [0x3Cu8; MAX_PAYLOAD];
        assert_eq!(pipe.send(DIR_TO_SERVER, 99, &max), PENDING);
        assert!(pipe.is_empty());
        let mut fitted = Pipe::<ONE_MAX_FRAME>::new();
        assert_eq!(fitted.send(DIR_TO_SERVER, 99, &max), OK);
        let mut got = [0u8; MAX_PAYLOAD];
        let (rc, direction, session, out_len) = recv_one(&mut fitted, &mut got);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_SERVER);
        assert_eq!(session, 99);
        assert_eq!(out_len, MAX_PAYLOAD as u32);
        assert_eq!(got, max);
    }

    #[test]
    fn short_destination_does_not_consume() {
        let mut pipe = Pipe::<64>::new();
        assert_eq!(pipe.send(DIR_TO_DEVICE, 3, b"abcdef"), OK);
        let mut short = [0u8; 3];
        assert_eq!(recv_one(&mut pipe, &mut short).0, ERR_SIZE);
        assert_eq!(short, [0u8; 3]);
        let mut dst = [0u8; 6];
        let (rc, direction, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_DEVICE);
        assert_eq!(session, 3);
        assert_eq!(out_len, 6);
        assert_eq!(&dst, b"abcdef");
    }

    #[test]
    fn second_frame_kept_after_first_recv() {
        let mut pipe = Pipe::<64>::new();
        assert_eq!(pipe.send(DIR_TO_DEVICE, 1, b"aa"), OK);
        assert_eq!(pipe.send(DIR_TO_SERVER, 2, b""), OK);
        assert_eq!(pipe.send(DIR_TO_DEVICE, 3, b"z"), OK);

        let mut dst = [0u8; 4];
        let (rc, direction, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_DEVICE);
        assert_eq!(session, 1);
        assert_eq!(out_len, 2);
        assert_eq!(&dst[..2], b"aa");

        let (rc, direction, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_SERVER);
        assert_eq!(session, 2);
        assert_eq!(out_len, 0);

        let (rc, direction, session, out_len) = recv_one(&mut pipe, &mut dst);
        assert_eq!(rc, OK);
        assert_eq!(direction, DIR_TO_DEVICE);
        assert_eq!(session, 3);
        assert_eq!(out_len, 1);
        assert_eq!(dst[0], b'z');
        assert!(pipe.is_empty());
    }

    #[test]
    fn ingress_queues_two_sessions_in_order() {
        let mut duplex = Duplex::<128>::new();
        let mut ingress = Ingress::<2>::new();
        assert!(ingress.pop().is_none());
        assert_eq!(duplex.server_send(1, b"aaa"), OK);
        assert_eq!(duplex.server_send(2, b"bbb"), OK);
        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.poll(&mut duplex), PENDING);
        assert_eq!(ingress.len(), 2);

        assert_eq!(ingress.pop().unwrap(), event(1, b"aaa"));
        assert_eq!(ingress.pop().unwrap(), event(2, b"bbb"));
        assert!(ingress.pop().is_none());

        assert_eq!(duplex.server_send(3, b"c"), OK);
        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.pop().unwrap(), event(3, b"c"));
    }

    #[test]
    fn ingress_full_queue_does_not_drop_frame() {
        let mut duplex = Duplex::<128>::new();
        let mut ingress = Ingress::<1>::new();
        assert_eq!(ingress.poll(&mut duplex), PENDING);

        assert_eq!(duplex.server_send(11, b"one"), OK);
        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.poll(&mut duplex), PENDING);

        assert_eq!(duplex.server_send(22, b"two"), OK);
        assert_eq!(ingress.poll(&mut duplex), ERR_FULL);
        assert_eq!(ingress.poll(&mut duplex), ERR_FULL);
        assert_eq!(ingress.pop().unwrap(), event(11, b"one"));

        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.pop().unwrap(), event(22, b"two"));
        assert!(ingress.is_empty());
        assert_eq!(ingress.poll(&mut duplex), PENDING);
    }

    #[test]
    fn ingress_push_is_a_ring_and_rejects_a_long_len() {
        let mut queue = Ingress::<2>::new();
        assert_eq!(queue.push(event(1, b"a")), OK);
        assert_eq!(queue.push(event(2, b"b")), OK);
        assert_eq!(queue.push(event(3, b"c")), ERR_FULL);
        assert_eq!(queue.pop().unwrap(), event(1, b"a"));
        assert_eq!(queue.push(event(3, b"c")), OK);
        assert_eq!(queue.pop().unwrap(), event(2, b"b"));
        assert_eq!(queue.pop().unwrap(), event(3, b"c"));
        assert!(queue.pop().is_none());

        let mut bad = Event::EMPTY;
        bad.len = (MAX_PAYLOAD as u16) + 1;
        assert_eq!(queue.push(bad), ERR_SIZE);
        assert!(queue.is_empty());
    }

    #[test]
    fn ingress_reports_pipe_errors_without_taking_a_slot() {
        let mut duplex = Duplex::<32>::new();
        let mut ingress = Ingress::<1>::new();
        assert_eq!(
            duplex
                .to_device
                .ingest(&header_bytes(VERSION, DIR_TO_DEVICE, 1, 1_000)),
            OK
        );
        assert_eq!(ingress.poll(&mut duplex), ERR_SIZE);
        assert!(ingress.is_empty());
        assert_eq!(ingress.poll(&mut duplex), ERR_SIZE);

        duplex.to_device.clear();
        assert_eq!(
            duplex
                .to_device
                .ingest(&header_bytes(4, DIR_TO_DEVICE, 1, 0)),
            OK
        );
        assert_eq!(ingress.poll(&mut duplex), ERR);
        assert!(ingress.is_empty());

        duplex.to_device.clear();
        assert_eq!(duplex.server_send(4, b"ok"), OK);
        assert_eq!(ingress.poll(&mut duplex), OK);
        assert_eq!(ingress.pop().unwrap(), event(4, b"ok"));
    }

    #[test]
    fn io_poll_send_then_recv_on_the_other_side() {
        let mut duplex = Duplex::<64>::new();
        let mut buf = [0xAAu8; 8];
        let mut idle = IoReq {
            direction: DIR_TO_DEVICE as u32,
            session: 1,
            ptr: buf.as_mut_ptr(),
            len: buf.len() as u32,
        };
        assert_eq!(io_poll(&mut duplex, &mut idle), PENDING);
        assert_eq!(idle.len, 8);
        assert_eq!(idle.session, 1);

        let mut msg = *b"ping";
        let mut send = IoReq {
            direction: DIR_TO_SERVER as u32,
            session: 42,
            ptr: msg.as_mut_ptr(),
            len: msg.len() as u32,
        };
        assert_eq!(io_poll(&mut duplex, &mut send), OK);
        assert_eq!(send.len, 4);
        assert_eq!(send.session, 42);

        let mut device_dst = [0u8; 8];
        let mut session = 0u32;
        let mut out_len = 0u32;
        assert_eq!(
            duplex.device_recv(&mut session, &mut device_dst, &mut out_len),
            PENDING
        );
        assert_eq!(
            duplex.server_recv(&mut session, &mut device_dst, &mut out_len),
            OK
        );
        assert_eq!(session, 42);
        assert_eq!(out_len, 4);
        assert_eq!(&device_dst[..4], b"ping");

        assert_eq!(duplex.server_send(9, b"ab"), OK);
        let mut recv_buf = [0xAAu8; 8];
        let mut recv = IoReq {
            direction: DIR_TO_DEVICE as u32,
            session: 0,
            ptr: recv_buf.as_mut_ptr(),
            len: recv_buf.len() as u32,
        };
        assert_eq!(io_poll(&mut duplex, &mut recv), OK);
        assert_eq!(recv.session, 9);
        assert_eq!(recv.len, 2);
        assert_eq!(recv.direction, DIR_TO_DEVICE as u32);
        assert_eq!(&recv_buf[..2], b"ab");
        assert_eq!(recv_buf[2], 0xAA);

        send.direction = 2;
        assert_eq!(io_poll(&mut duplex, &mut send), ERR);
        send.direction = u32::MAX;
        assert_eq!(io_poll(&mut duplex, &mut send), ERR);

        let mut empty_send = IoReq {
            direction: DIR_TO_SERVER as u32,
            session: 5,
            ptr: core::ptr::null_mut(),
            len: 0,
        };
        assert_eq!(io_poll(&mut duplex, &mut empty_send), OK);
        assert_eq!(
            duplex.server_recv(&mut session, &mut device_dst, &mut out_len),
            OK
        );
        assert_eq!(session, 5);
        assert_eq!(out_len, 0);

        let mut null_send = IoReq {
            direction: DIR_TO_SERVER as u32,
            session: 1,
            ptr: core::ptr::null_mut(),
            len: 4,
        };
        assert_eq!(io_poll(&mut duplex, &mut null_send), ERR);

        let mut huge = IoReq {
            direction: DIR_TO_SERVER as u32,
            session: 1,
            ptr: core::ptr::null_mut(),
            len: (MAX_PAYLOAD as u32) + 1,
        };
        assert_eq!(io_poll(&mut duplex, &mut huge), ERR_SIZE);

        let mut tiny = Duplex::<8>::new();
        let mut pending = IoReq {
            direction: DIR_TO_SERVER as u32,
            session: 1,
            ptr: msg.as_mut_ptr(),
            len: msg.len() as u32,
        };
        assert_eq!(io_poll(&mut tiny, &mut pending), PENDING);
        assert_eq!(
            tiny.server_recv(&mut session, &mut device_dst, &mut out_len),
            PENDING
        );
    }
}
