//! ML-DSA-44 (FIPS 204) full host reference: key pair from seed, deterministic
//! sign, and verify.  Written against the pq-crystals/dilithium reference
//! (same lazy Montgomery representation), so it is bit-exact with it.
//!
//! This is the specification the EVM program (§4.1 of the plan) and the
//! `arch 0` core image are validated against.
//!
//! Interface implements HashML-DSA-44 with the FIPS 204 pre-hash message
//! wrapper: `M' = 0x01 || len(ctx) || ctx || OID(PH) || PH(M)`.  Signing is
//! deterministic (`rnd = 0^32`).

use crate::mldsa::{invntt_tomont, ntt, pointwise_montgomery, N};
use crate::reduce::*;
use crate::shake::Shake;

mod device;
pub use device::{sign_pre_into, verify_pre_into, SignWorkspace, VerifyWorkspace};

pub const K: usize = 4;
pub const L: usize = 4;
pub const ETA: i32 = 2;
pub const TAU: usize = 39;
pub const BETA: i32 = 78;
pub const GAMMA1: i32 = 1 << 17;
pub const GAMMA2: i32 = (Q - 1) / 88;
pub const OMEGA: usize = 80;
pub const D: u32 = 13;

pub const SEEDBYTES: usize = 32;
pub const CRHBYTES: usize = 64;
pub const TRBYTES: usize = 64;
pub const RNDBYTES: usize = 32;
pub const POLYT1_PACKEDBYTES: usize = 320;
pub const POLYT0_PACKEDBYTES: usize = 416;
pub const POLYETA_PACKEDBYTES: usize = 96;
pub const POLYZ_PACKEDBYTES: usize = 576;
pub const POLYW1_PACKEDBYTES: usize = 192;
pub const CTILDEBYTES: usize = 32;
pub const PKBYTES: usize = 1312;
pub const SKBYTES: usize = 2560;
pub const SIGBYTES: usize = 2420;

/// Canonical ML-DSA-44 parameter block used by the PIC generator.
pub const PARAMS: crate::Params = crate::Params {
    ring: crate::Ring {
        degree: N as u32,
        modulus: Q as u32,
        qinv: QINV as u32,
        mont: MONT,
        root: 1753,
    },
    shape: crate::Shape {
        k: K as u32,
        l: L as u32,
    },
    bounds: crate::Bounds {
        eta: ETA,
        tau: TAU as u32,
        beta: BETA,
        gamma1: GAMMA1,
        gamma2: GAMMA2,
        omega: OMEGA as u32,
        d: D,
    },
    glwe: crate::Glwe {
        rank: 0,
        ct_modulus: 0,
        gadget: 0,
    },
};

pub type Poly = [i32; N];
pub type PolyVecL = [Poly; L];
pub type PolyVecK = [Poly; K];

fn zero_poly() -> Poly {
    [0i32; N]
}

// ---- sampling -------------------------------------------------------------

fn rej_uniform(a: &mut [i32], buf: &[u8]) -> usize {
    let mut ctr = 0usize;
    let mut pos = 0usize;
    while ctr < a.len() && pos + 3 <= buf.len() {
        let mut t = buf[pos] as u32;
        t |= (buf[pos + 1] as u32) << 8;
        t |= (buf[pos + 2] as u32) << 16;
        t &= 0x7FFFFF;
        pos += 3;
        if t < Q as u32 {
            a[ctr] = t as i32;
            ctr += 1;
        }
    }
    ctr
}

/// `RejPoly` (uniform in [0,q)): SHAKE128(seed || nonce_le16).
pub fn poly_uniform(seed: &[u8], nonce: u16) -> Poly {
    let mut a = zero_poly();
    poly_uniform_into(seed, nonce, &mut a);
    a
}

/// Stack-safe form of [`poly_uniform`].
pub fn poly_uniform_into(seed: &[u8], nonce: u16, a: &mut Poly) {
    let mut h = Shake::new128();
    h.absorb(seed);
    h.absorb(&nonce.to_le_bytes());
    h.finalize();
    *a = zero_poly();
    let mut buf = [0u8; 168];
    let mut ctr = 0usize;
    while ctr < N {
        h.squeeze_blocks(&mut buf, 1);
        // A whole rate block is consumed whenever more coefficients are
        // needed, so this is the same byte stream as the reference's
        // multi-block rejection sampler.
        ctr += rej_uniform(&mut a[ctr..], &buf);
    }
}

fn rej_eta(a: &mut [i32], buf: &[u8]) -> usize {
    let mut ctr = 0;
    let mut pos = 0;
    while ctr < a.len() && pos < buf.len() {
        let t0 = buf[pos] & 0x0F;
        let t1 = buf[pos] >> 4;
        pos += 1;
        if t0 < 15 {
            let t0 = t0 as u32;
            let r = t0 - (205 * t0 >> 10) * 5;
            a[ctr] = 2 - r as i32;
            ctr += 1;
        }
        if t1 < 15 && ctr < a.len() {
            let t1 = t1 as u32;
            let r = t1 - (205 * t1 >> 10) * 5;
            a[ctr] = 2 - r as i32;
            ctr += 1;
        }
    }
    ctr
}

/// `RejEta` (centred in [-ETA, ETA]): SHAKE256(seed || nonce_le16).
pub fn poly_uniform_eta(seed: &[u8], nonce: u16) -> Poly {
    let mut a = zero_poly();
    poly_uniform_eta_into(seed, nonce, &mut a);
    a
}

/// Stack-safe form of [`poly_uniform_eta`].
pub fn poly_uniform_eta_into(seed: &[u8], nonce: u16, a: &mut Poly) {
    let mut h = Shake::new256();
    h.absorb(seed);
    h.absorb(&nonce.to_le_bytes());
    h.finalize();
    *a = zero_poly();
    let mut buf = [0u8; 136];
    let mut ctr = 0;
    while ctr < N {
        h.squeeze_blocks(&mut buf, 1);
        ctr += rej_eta(&mut a[ctr..], &buf);
    }
}

/// `ExpandMask` for GAMMA1 = 2^17: SHAKE256(seed || nonce_le16), 576 bytes.
pub fn poly_uniform_gamma1(seed: &[u8], nonce: u16) -> Poly {
    let mut a = zero_poly();
    poly_uniform_gamma1_into(seed, nonce, &mut a);
    a
}

/// Stack-safe form of [`poly_uniform_gamma1`].
pub fn poly_uniform_gamma1_into(seed: &[u8], nonce: u16, a: &mut Poly) {
    let mut h = Shake::new256();
    h.absorb(seed);
    h.absorb(&nonce.to_le_bytes());
    h.finalize();
    let mut buf = [0u8; POLYZ_PACKEDBYTES];
    h.squeeze(&mut buf);
    for i in 0..N / 4 {
        let t0 =
            (buf[9 * i] as u32) | ((buf[9 * i + 1] as u32) << 8) | ((buf[9 * i + 2] as u32) << 16);
        let t1 = ((buf[9 * i + 2] as u32) >> 2)
            | ((buf[9 * i + 3] as u32) << 6)
            | ((buf[9 * i + 4] as u32) << 14);
        let t2 = ((buf[9 * i + 4] as u32) >> 4)
            | ((buf[9 * i + 5] as u32) << 4)
            | ((buf[9 * i + 6] as u32) << 12);
        let t3 = ((buf[9 * i + 6] as u32) >> 6)
            | ((buf[9 * i + 7] as u32) << 2)
            | ((buf[9 * i + 8] as u32) << 10);
        a[4 * i] = GAMMA1 - (t0 & 0x3FFFF) as i32;
        a[4 * i + 1] = GAMMA1 - (t1 & 0x3FFFF) as i32;
        a[4 * i + 2] = GAMMA1 - (t2 & 0x3FFFF) as i32;
        a[4 * i + 3] = GAMMA1 - (t3 & 0x3FFFF) as i32;
    }
}

/// `SampleInBall` from the challenge hash c~.
pub fn sample_in_ball(seed: &[u8]) -> Poly {
    let mut c = zero_poly();
    sample_in_ball_into(seed, &mut c);
    c
}

/// Stack-safe form of [`sample_in_ball`].
pub fn sample_in_ball_into(seed: &[u8], c: &mut Poly) {
    let mut h = Shake::new256();
    h.absorb(seed);
    h.finalize();
    let mut buf = [0u8; 136];
    h.squeeze_blocks(&mut buf, 1);
    let mut signs = 0u64;
    for i in 0..8 {
        signs |= (buf[i] as u64) << (8 * i);
    }
    let mut pos = 8usize;
    *c = zero_poly();
    for i in (N - TAU)..N {
        let mut b;
        loop {
            if pos >= 136 {
                h.squeeze_blocks(&mut buf, 1);
                pos = 0;
            }
            b = buf[pos] as usize;
            pos += 1;
            if b <= i {
                break;
            }
        }
        c[i] = c[b];
        c[b] = 1 - 2 * ((signs & 1) as i32);
        signs >>= 1;
    }
}

// ---- vectors --------------------------------------------------------------

fn polyvec_l_ntt(v: &mut PolyVecL) {
    for p in v.iter_mut() {
        ntt(p);
    }
}
fn polyvec_k_ntt(v: &mut PolyVecK) {
    for p in v.iter_mut() {
        ntt(p);
    }
}
fn polyvec_k_invntt(v: &mut PolyVecK) {
    for p in v.iter_mut() {
        invntt_tomont(p);
    }
}
#[cfg(test)]
fn polyvec_l_invntt(v: &mut PolyVecL) {
    for p in v.iter_mut() {
        invntt_tomont(p);
    }
}
fn polyvec_k_reduce(v: &mut PolyVecK) {
    for p in v.iter_mut() {
        for c in p.iter_mut() {
            *c = reduce32(*c);
        }
    }
}
fn polyvec_k_caddq(v: &mut PolyVecK) {
    for p in v.iter_mut() {
        for c in p.iter_mut() {
            *c = caddq(*c);
        }
    }
}
#[cfg(test)]
fn polyvec_l_reduce(v: &mut PolyVecL) {
    for p in v.iter_mut() {
        for c in p.iter_mut() {
            *c = reduce32(*c);
        }
    }
}
fn polyvec_k_add_inplace(u: &mut PolyVecK, v: &PolyVecK) {
    for i in 0..K {
        for j in 0..N {
            u[i][j] += v[i][j];
        }
    }
}
#[cfg(test)]
fn polyvec_k_sub_inplace(u: &mut PolyVecK, v: &PolyVecK) {
    for i in 0..K {
        for j in 0..N {
            u[i][j] -= v[i][j];
        }
    }
}
#[cfg(test)]
fn polyvec_l_add_inplace(u: &mut PolyVecL, v: &PolyVecL) {
    for i in 0..L {
        for j in 0..N {
            u[i][j] += v[i][j];
        }
    }
}
fn polyvec_k_chknorm(v: &PolyVecK, b: i32) -> bool {
    for p in v.iter() {
        for &c in p.iter() {
            let t = c >> 31;
            let t = c - (t & 2 * c);
            if t >= b {
                return true;
            }
        }
    }
    false
}
fn polyvec_l_chknorm(v: &PolyVecL, b: i32) -> bool {
    for p in v.iter() {
        for &c in p.iter() {
            let t = c >> 31;
            let t = c - (t & 2 * c);
            if t >= b {
                return true;
            }
        }
    }
    false
}

fn matrix_expand(rho: &[u8]) -> [[Poly; L]; K] {
    let mut mat = [[zero_poly(); L]; K];
    for i in 0..K {
        for j in 0..L {
            let nonce = ((i << 8) + j) as u16;
            mat[i][j] = poly_uniform(rho, nonce);
        }
    }
    mat
}

fn matrix_pointwise_montgomery(w: &mut PolyVecK, mat: &[[Poly; L]; K], v: &PolyVecL) {
    for i in 0..K {
        let mut acc = pointwise_montgomery(&mat[i][0], &v[0]);
        for j in 1..L {
            let t = pointwise_montgomery(&mat[i][j], &v[j]);
            for n in 0..N {
                acc[n] += t[n];
            }
        }
        w[i] = acc;
    }
}

#[cfg(test)]
fn polyvec_l_pointwise_poly_montgomery(r: &mut PolyVecL, a: &Poly, v: &PolyVecL) {
    for i in 0..L {
        r[i] = pointwise_montgomery(a, &v[i]);
    }
}
#[cfg(test)]
fn polyvec_k_pointwise_poly_montgomery(r: &mut PolyVecK, a: &Poly, v: &PolyVecK) {
    for i in 0..K {
        r[i] = pointwise_montgomery(a, &v[i]);
    }
}

// ---- packing --------------------------------------------------------------

pub fn polyeta_pack(a: &Poly) -> [u8; POLYETA_PACKEDBYTES] {
    let mut r = [0u8; POLYETA_PACKEDBYTES];
    let mut t = [0u8; 8];
    for i in 0..N / 8 {
        for j in 0..8 {
            t[j] = (ETA - a[8 * i + j]) as u8;
        }
        r[3 * i] = t[0] | (t[1] << 3) | (t[2] << 6);
        r[3 * i + 1] = (t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7);
        r[3 * i + 2] = (t[5] >> 1) | (t[6] << 2) | (t[7] << 5);
    }
    r
}

pub fn polyeta_unpack(a: &[u8]) -> Poly {
    let mut r = zero_poly();
    polyeta_unpack_into(a, &mut r);
    r
}

/// Stack-safe form of [`polyeta_unpack`].
pub fn polyeta_unpack_into(a: &[u8], r: &mut Poly) {
    for i in 0..N / 8 {
        let mut t = [0i32; 8];
        t[0] = (a[3 * i] & 7) as i32;
        t[1] = ((a[3 * i] >> 3) & 7) as i32;
        t[2] = (((a[3 * i] >> 6) as u16 | ((a[3 * i + 1] as u16) << 2)) & 7) as i32;
        t[3] = ((a[3 * i + 1] >> 1) & 7) as i32;
        t[4] = ((a[3 * i + 1] >> 4) & 7) as i32;
        t[5] = (((a[3 * i + 1] >> 7) as u16 | ((a[3 * i + 2] as u16) << 1)) & 7) as i32;
        t[6] = ((a[3 * i + 2] >> 2) & 7) as i32;
        t[7] = ((a[3 * i + 2] >> 5) & 7) as i32;
        for j in 0..8 {
            r[8 * i + j] = ETA - t[j];
        }
    }
}

pub fn polyt1_pack(a: &Poly) -> [u8; POLYT1_PACKEDBYTES] {
    let mut r = [0u8; POLYT1_PACKEDBYTES];
    for i in 0..N / 4 {
        let c = |j: usize| a[4 * i + j] as u32;
        r[5 * i] = c(0) as u8;
        r[5 * i + 1] = (c(0) >> 8) as u8 | (c(1) << 2) as u8;
        r[5 * i + 2] = (c(1) >> 6) as u8 | (c(2) << 4) as u8;
        r[5 * i + 3] = (c(2) >> 4) as u8 | (c(3) << 6) as u8;
        r[5 * i + 4] = (c(3) >> 2) as u8;
    }
    r
}

pub fn polyt1_unpack(a: &[u8]) -> Poly {
    let mut r = zero_poly();
    polyt1_unpack_into(a, &mut r);
    r
}

/// Stack-safe form of [`polyt1_unpack`].
pub fn polyt1_unpack_into(a: &[u8], r: &mut Poly) {
    for i in 0..N / 4 {
        r[4 * i] = (((a[5 * i] as u32) | ((a[5 * i + 1] as u32) << 8)) & 0x3FF) as i32;
        r[4 * i + 1] = (((a[5 * i + 1] >> 2) as u32 | ((a[5 * i + 2] as u32) << 6)) & 0x3FF) as i32;
        r[4 * i + 2] = (((a[5 * i + 2] >> 4) as u32 | ((a[5 * i + 3] as u32) << 4)) & 0x3FF) as i32;
        r[4 * i + 3] = (((a[5 * i + 3] >> 6) as u32 | ((a[5 * i + 4] as u32) << 2)) & 0x3FF) as i32;
    }
}

pub fn polyt0_pack(a: &Poly) -> [u8; POLYT0_PACKEDBYTES] {
    let mut r = [0u8; POLYT0_PACKEDBYTES];
    for i in 0..N / 8 {
        let mut t = [0u32; 8];
        for j in 0..8 {
            t[j] = ((1i64 << (D - 1)) - a[8 * i + j] as i64) as u32;
        }
        r[13 * i] = t[0] as u8;
        r[13 * i + 1] = (t[0] >> 8) as u8;
        r[13 * i + 1] |= (t[1] << 5) as u8;
        r[13 * i + 2] = (t[1] >> 3) as u8;
        r[13 * i + 3] = (t[1] >> 11) as u8;
        r[13 * i + 3] |= (t[2] << 2) as u8;
        r[13 * i + 4] = (t[2] >> 6) as u8;
        r[13 * i + 4] |= (t[3] << 7) as u8;
        r[13 * i + 5] = (t[3] >> 1) as u8;
        r[13 * i + 6] = (t[3] >> 9) as u8;
        r[13 * i + 6] |= (t[4] << 4) as u8;
        r[13 * i + 7] = (t[4] >> 4) as u8;
        r[13 * i + 8] = (t[4] >> 12) as u8;
        r[13 * i + 8] |= (t[5] << 1) as u8;
        r[13 * i + 9] = (t[5] >> 7) as u8;
        r[13 * i + 9] |= (t[6] << 6) as u8;
        r[13 * i + 10] = (t[6] >> 2) as u8;
        r[13 * i + 11] = (t[6] >> 10) as u8;
        r[13 * i + 11] |= (t[7] << 3) as u8;
        r[13 * i + 12] = (t[7] >> 5) as u8;
    }
    r
}

pub fn polyt0_unpack(a: &[u8]) -> Poly {
    let mut r = zero_poly();
    polyt0_unpack_into(a, &mut r);
    r
}

/// Stack-safe form of [`polyt0_unpack`].
pub fn polyt0_unpack_into(a: &[u8], r: &mut Poly) {
    for i in 0..N / 8 {
        let mut t = [0i32; 8];
        let g = |j: usize| a[13 * i + j] as u32;
        t[0] = (g(0) | (g(1) << 8)) as i32 & 0x1FFF;
        t[1] = ((g(1) >> 5) | (g(2) << 3) | (g(3) << 11)) as i32 & 0x1FFF;
        t[2] = ((g(3) >> 2) | (g(4) << 6)) as i32 & 0x1FFF;
        t[3] = ((g(4) >> 7) | (g(5) << 1) | (g(6) << 9)) as i32 & 0x1FFF;
        t[4] = ((g(6) >> 4) | (g(7) << 4) | (g(8) << 12)) as i32 & 0x1FFF;
        t[5] = ((g(8) >> 1) | (g(9) << 7)) as i32 & 0x1FFF;
        t[6] = ((g(9) >> 6) | (g(10) << 2) | (g(11) << 10)) as i32 & 0x1FFF;
        t[7] = ((g(11) >> 3) | (g(12) << 5)) as i32 & 0x1FFF;
        for j in 0..8 {
            r[8 * i + j] = (1 << (D - 1)) - t[j];
        }
    }
}

pub fn polyz_pack(a: &Poly) -> [u8; POLYZ_PACKEDBYTES] {
    let mut r = [0u8; POLYZ_PACKEDBYTES];
    for i in 0..N / 4 {
        let t: [u32; 4] = [
            (GAMMA1 - a[4 * i]) as u32,
            (GAMMA1 - a[4 * i + 1]) as u32,
            (GAMMA1 - a[4 * i + 2]) as u32,
            (GAMMA1 - a[4 * i + 3]) as u32,
        ];
        r[9 * i] = t[0] as u8;
        r[9 * i + 1] = (t[0] >> 8) as u8;
        r[9 * i + 2] = (t[0] >> 16) as u8;
        r[9 * i + 2] |= (t[1] << 2) as u8;
        r[9 * i + 3] = (t[1] >> 6) as u8;
        r[9 * i + 4] = (t[1] >> 14) as u8;
        r[9 * i + 4] |= (t[2] << 4) as u8;
        r[9 * i + 5] = (t[2] >> 4) as u8;
        r[9 * i + 6] = (t[2] >> 12) as u8;
        r[9 * i + 6] |= (t[3] << 6) as u8;
        r[9 * i + 7] = (t[3] >> 2) as u8;
        r[9 * i + 8] = (t[3] >> 10) as u8;
    }
    r
}

pub fn polyz_unpack(a: &[u8]) -> Poly {
    let mut r = zero_poly();
    polyz_unpack_into(a, &mut r);
    r
}

/// Stack-safe form of [`polyz_unpack`].
pub fn polyz_unpack_into(a: &[u8], r: &mut Poly) {
    for i in 0..N / 4 {
        let g = |j: usize| a[9 * i + j] as u32;
        let t0 = (g(0) | (g(1) << 8) | (g(2) << 16)) & 0x3FFFF;
        let t1 = (((g(2) >> 2) | (g(3) << 6) | (g(4) << 14)) & 0x3FFFF) as u32;
        let t2 = (((g(4) >> 4) | (g(5) << 4) | (g(6) << 12)) & 0x3FFFF) as u32;
        let t3 = (((g(6) >> 6) | (g(7) << 2) | (g(8) << 10)) & 0x3FFFF) as u32;
        r[4 * i] = GAMMA1 - t0 as i32;
        r[4 * i + 1] = GAMMA1 - t1 as i32;
        r[4 * i + 2] = GAMMA1 - t2 as i32;
        r[4 * i + 3] = GAMMA1 - t3 as i32;
    }
}

pub fn polyw1_pack(a: &Poly) -> [u8; POLYW1_PACKEDBYTES] {
    let mut r = [0u8; POLYW1_PACKEDBYTES];
    for i in 0..N / 4 {
        let c = |j: usize| a[4 * i + j] as u32;
        r[3 * i] = (c(0) | (c(1) << 6)) as u8;
        r[3 * i + 1] = (c(1) >> 2) as u8 | (c(2) << 4) as u8;
        r[3 * i + 2] = (c(2) >> 4) as u8 | (c(3) << 2) as u8;
    }
    r
}

pub fn pack_pk(rho: &[u8], t1: &PolyVecK) -> [u8; PKBYTES] {
    let mut pk = [0u8; PKBYTES];
    pk[..SEEDBYTES].copy_from_slice(&rho[..SEEDBYTES]);
    for i in 0..K {
        let p = polyt1_pack(&t1[i]);
        pk[SEEDBYTES + i * POLYT1_PACKEDBYTES..SEEDBYTES + (i + 1) * POLYT1_PACKEDBYTES]
            .copy_from_slice(&p);
    }
    pk
}

pub struct Pk {
    pub rho: [u8; SEEDBYTES],
    pub t1: PolyVecK,
}

pub fn unpack_pk(pk: &[u8]) -> Pk {
    let mut rho = [0u8; SEEDBYTES];
    rho.copy_from_slice(&pk[..SEEDBYTES]);
    let mut t1 = [[0i32; N]; K];
    for i in 0..K {
        t1[i] = polyt1_unpack(
            &pk[SEEDBYTES + i * POLYT1_PACKEDBYTES..SEEDBYTES + (i + 1) * POLYT1_PACKEDBYTES],
        );
    }
    Pk { rho, t1 }
}

pub fn pack_sk(
    rho: &[u8],
    tr: &[u8],
    key: &[u8],
    t0: &PolyVecK,
    s1: &PolyVecL,
    s2: &PolyVecK,
) -> [u8; SKBYTES] {
    let mut sk = [0u8; SKBYTES];
    let mut at = 0;
    sk[at..at + SEEDBYTES].copy_from_slice(&rho[..SEEDBYTES]);
    at += SEEDBYTES;
    sk[at..at + SEEDBYTES].copy_from_slice(&key[..SEEDBYTES]);
    at += SEEDBYTES;
    sk[at..at + TRBYTES].copy_from_slice(&tr[..TRBYTES]);
    at += TRBYTES;
    for i in 0..L {
        let p = polyeta_pack(&s1[i]);
        sk[at..at + POLYETA_PACKEDBYTES].copy_from_slice(&p);
        at += POLYETA_PACKEDBYTES;
    }
    for i in 0..K {
        let p = polyeta_pack(&s2[i]);
        sk[at..at + POLYETA_PACKEDBYTES].copy_from_slice(&p);
        at += POLYETA_PACKEDBYTES;
    }
    for i in 0..K {
        let p = polyt0_pack(&t0[i]);
        sk[at..at + POLYT0_PACKEDBYTES].copy_from_slice(&p);
        at += POLYT0_PACKEDBYTES;
    }
    sk
}

pub struct Sk {
    pub rho: [u8; SEEDBYTES],
    pub tr: [u8; TRBYTES],
    pub key: [u8; SEEDBYTES],
    pub t0: PolyVecK,
    pub s1: PolyVecL,
    pub s2: PolyVecK,
}

pub fn unpack_sk(sk: &[u8]) -> Sk {
    let mut rho = [0u8; SEEDBYTES];
    rho.copy_from_slice(&sk[..SEEDBYTES]);
    let mut key = [0u8; SEEDBYTES];
    key.copy_from_slice(&sk[SEEDBYTES..2 * SEEDBYTES]);
    let mut tr = [0u8; TRBYTES];
    tr.copy_from_slice(&sk[2 * SEEDBYTES..2 * SEEDBYTES + TRBYTES]);
    let mut at = 2 * SEEDBYTES + TRBYTES;
    let mut s1 = [[0i32; N]; L];
    for i in 0..L {
        s1[i] = polyeta_unpack(&sk[at..at + POLYETA_PACKEDBYTES]);
        at += POLYETA_PACKEDBYTES;
    }
    let mut s2 = [[0i32; N]; K];
    for i in 0..K {
        s2[i] = polyeta_unpack(&sk[at..at + POLYETA_PACKEDBYTES]);
        at += POLYETA_PACKEDBYTES;
    }
    let mut t0 = [[0i32; N]; K];
    for i in 0..K {
        t0[i] = polyt0_unpack(&sk[at..at + POLYT0_PACKEDBYTES]);
        at += POLYT0_PACKEDBYTES;
    }
    Sk {
        rho,
        tr,
        key,
        t0,
        s1,
        s2,
    }
}

pub fn pack_sig(c: &[u8], z: &PolyVecL, h: &PolyVecK) -> [u8; SIGBYTES] {
    let mut sig = [0u8; SIGBYTES];
    sig[..CTILDEBYTES].copy_from_slice(&c[..CTILDEBYTES]);
    let mut at = CTILDEBYTES;
    for i in 0..L {
        let p = polyz_pack(&z[i]);
        sig[at..at + POLYZ_PACKEDBYTES].copy_from_slice(&p);
        at += POLYZ_PACKEDBYTES;
    }
    // hint encoding fills sig[at .. at + OMEGA + K]
    let hpos = at;
    let mut k = 0usize;
    for i in 0..K {
        for j in 0..N {
            if h[i][j] != 0 {
                sig[hpos + k] = j as u8;
                k += 1;
            }
        }
        sig[hpos + OMEGA + i] = k as u8;
    }
    sig
}

pub fn unpack_sig(sig: &[u8]) -> Option<(Vec8, PolyVecL, PolyVecK)> {
    if sig.len() != SIGBYTES {
        return None;
    }
    let mut c = [0u8; CTILDEBYTES];
    c.copy_from_slice(&sig[..CTILDEBYTES]);
    let mut at = CTILDEBYTES;
    let mut z = [[0i32; N]; L];
    for i in 0..L {
        z[i] = polyz_unpack(&sig[at..at + POLYZ_PACKEDBYTES]);
        at += POLYZ_PACKEDBYTES;
    }
    let h = &sig[at..];
    let mut hh = [[0i32; N]; K];
    let mut k = 0usize;
    for i in 0..K {
        let end = h[OMEGA + i] as usize;
        if end < k || end > OMEGA {
            return None;
        }
        for j in k..end {
            if j > k && h[j] <= h[j - 1] {
                return None;
            }
            hh[i][h[j] as usize] = 1;
        }
        k = end;
    }
    for j in k..OMEGA {
        if h[j] != 0 {
            return None;
        }
    }
    Some((c, z, hh))
}

pub type Vec8 = [u8; CTILDEBYTES];

// ---- keygen / sign / verify ----------------------------------------------

/// `ML-DSA.KeyGen` from a 32-byte seed (FIPS 204 Algorithm 6): `seedbuf =
/// SHAKE256(seed || K || L)`; expands rho, rhoprime, key; computes t = As1+s2.
pub fn keygen(seed: &[u8; SEEDBYTES]) -> ([u8; PKBYTES], [u8; SKBYTES]) {
    let mut seedbuf = [0u8; 2 * SEEDBYTES + CRHBYTES + 2];
    seedbuf[..SEEDBYTES].copy_from_slice(seed);
    seedbuf[SEEDBYTES] = K as u8;
    seedbuf[SEEDBYTES + 1] = L as u8;
    let mut h = Shake::new256();
    h.absorb(&seedbuf[..SEEDBYTES + 2]);
    let mut out = [0u8; 2 * SEEDBYTES + CRHBYTES];
    h.squeeze(&mut out);
    let rho = &out[..SEEDBYTES];
    let rhoprime = &out[SEEDBYTES..SEEDBYTES + CRHBYTES];
    let key = &out[SEEDBYTES + CRHBYTES..];

    let mat = matrix_expand(rho);
    let mut s1 = [[0i32; N]; L];
    for i in 0..L {
        s1[i] = poly_uniform_eta(rhoprime, i as u16);
    }
    let mut s2 = [[0i32; N]; K];
    for i in 0..K {
        s2[i] = poly_uniform_eta(rhoprime, (L + i) as u16);
    }
    let mut s1hat = s1;
    polyvec_l_ntt(&mut s1hat);
    let mut t1 = [[0i32; N]; K];
    matrix_pointwise_montgomery(&mut t1, &mat, &s1hat);
    polyvec_k_reduce(&mut t1);
    polyvec_k_invntt(&mut t1);
    polyvec_k_add_inplace(&mut t1, &s2);
    polyvec_k_caddq(&mut t1);
    let mut t0 = [[0i32; N]; K];
    let mut t1h = [[0i32; N]; K];
    for i in 0..K {
        for j in 0..N {
            let (a1, a0) = power2round(t1[i][j], D);
            t1h[i][j] = a1;
            t0[i][j] = a0;
        }
    }
    let pk = pack_pk(rho, &t1h);
    let mut tr = [0u8; TRBYTES];
    crate::shake::shake256(&pk, &mut tr);
    let sk = pack_sk(rho, &tr, key, &t0, &s1, &s2);
    (pk, sk)
}

/// HashML-DSA-44 deterministic sign over a pre-hashed message `ph` with the
/// pre-hash OID.  `pre` is the FIPS 204 message wrapper
/// `0x01 || len(ctx) || ctx || OID || ph`.
///
/// This convenience API boxes the bounded workspace for host callers.  Device
/// code should call [`sign_pre_into`] with its own zeroed workspace.
pub fn sign_pre(sk: &[u8], pre: &[u8]) -> [u8; SIGBYTES] {
    let mut w = alloc::boxed::Box::new(SignWorkspace::new());
    let mut sig = [0u8; SIGBYTES];
    assert!(sign_pre_into(sk, pre, &mut sig, &mut w));
    sig
}

/// Simple array-expression reference, retained as a differential test oracle.
#[cfg(test)]
fn sign_pre_reference(sk: &[u8], pre: &[u8]) -> [u8; SIGBYTES] {
    let s = unpack_sk(sk);
    let mut ihash = Shake::new256();
    ihash.absorb(&s.tr);
    ihash.absorb(pre);
    let mut mu = [0u8; CRHBYTES];
    ihash.finalize();
    ihash.squeeze(&mut mu);

    let mut rhoh = Shake::new256();
    rhoh.absorb(&s.key);
    rhoh.absorb(&[0u8; RNDBYTES]); // deterministic rnd = 0^32
    rhoh.absorb(&mu);
    let mut rhoprime = [0u8; CRHBYTES];
    rhoh.finalize();
    rhoh.squeeze(&mut rhoprime);

    let mat = matrix_expand(&s.rho);
    let mut s1 = s.s1;
    let mut s2 = s.s2;
    let mut t0 = s.t0;
    polyvec_l_ntt(&mut s1);
    polyvec_k_ntt(&mut s2);
    polyvec_k_ntt(&mut t0);

    let mut nonce: u16 = 0;
    loop {
        let mut y = [[0i32; N]; L];
        for i in 0..L {
            y[i] = poly_uniform_gamma1(&rhoprime, nonce + i as u16);
        }
        nonce = nonce.wrapping_add(L as u16);

        let mut z = y;
        polyvec_l_ntt(&mut z);
        let mut w1 = [[0i32; N]; K];
        matrix_pointwise_montgomery(&mut w1, &mat, &z);
        polyvec_k_reduce(&mut w1);
        polyvec_k_invntt(&mut w1);
        polyvec_k_caddq(&mut w1);
        let mut w0 = [[0i32; N]; K];
        for i in 0..K {
            for j in 0..N {
                let (a1, a0) = decompose(w1[i][j], GAMMA2);
                w1[i][j] = a1;
                w0[i][j] = a0;
            }
        }

        // c~ = H(mu || w1Encode(w1))
        let mut ch = Shake::new256();
        ch.absorb(&mu);
        for i in 0..K {
            let p = polyw1_pack(&w1[i]);
            ch.absorb(&p);
        }
        let mut ctilde = [0u8; CTILDEBYTES];
        ch.finalize();
        ch.squeeze(&mut ctilde);

        let mut cp = sample_in_ball(&ctilde);
        ntt(&mut cp);

        let mut z2 = [[0i32; N]; L];
        polyvec_l_pointwise_poly_montgomery(&mut z2, &cp, &s1);
        polyvec_l_invntt(&mut z2);
        polyvec_l_add_inplace(&mut z2, &y);
        polyvec_l_reduce(&mut z2);
        if polyvec_l_chknorm(&z2, GAMMA1 - BETA) {
            continue;
        }

        let mut h = [[0i32; N]; K];
        polyvec_k_pointwise_poly_montgomery(&mut h, &cp, &s2);
        polyvec_k_invntt(&mut h);
        polyvec_k_sub_inplace(&mut w0, &h);
        polyvec_k_reduce(&mut w0);
        if polyvec_k_chknorm(&w0, GAMMA2 - BETA) {
            continue;
        }

        polyvec_k_pointwise_poly_montgomery(&mut h, &cp, &t0);
        polyvec_k_invntt(&mut h);
        polyvec_k_reduce(&mut h);
        if polyvec_k_chknorm(&h, GAMMA2) {
            continue;
        }

        polyvec_k_add_inplace(&mut w0, &h);
        let mut hh = [[0i32; N]; K];
        let mut n = 0usize;
        for i in 0..K {
            for j in 0..N {
                let bit = make_hint(w0[i][j], w1[i][j], GAMMA2);
                hh[i][j] = bit as i32;
                n += bit as usize;
            }
        }
        if n > OMEGA {
            continue;
        }
        return pack_sig(&ctilde, &z2, &hh);
    }
}

/// HashML-DSA-44 verify over the pre-hash message wrapper `pre`.
///
/// This convenience API boxes the bounded workspace for host callers.  Device
/// code should call [`verify_pre_into`] with its own zeroed workspace.
pub fn verify_pre(pk: &[u8], pre: &[u8], sig: &[u8]) -> bool {
    let mut w = alloc::boxed::Box::new(VerifyWorkspace::new());
    verify_pre_into(pk, pre, sig, &mut w)
}

/// Simple array-expression reference, retained as a differential test oracle.
#[cfg(test)]
fn verify_pre_reference(pk: &[u8], pre: &[u8], sig: &[u8]) -> bool {
    if pk.len() != PKBYTES || sig.len() != SIGBYTES {
        return false;
    }
    let p = unpack_pk(pk);
    let (c, z, h) = match unpack_sig(sig) {
        Some(x) => x,
        None => return false,
    };
    if polyvec_l_chknorm(&z, GAMMA1 - BETA) {
        return false;
    }

    // mu = CRH(H(rho, t1), pre)
    let mut tr = [0u8; TRBYTES];
    crate::shake::shake256(pk, &mut tr);
    let mut ihash = Shake::new256();
    ihash.absorb(&tr);
    ihash.absorb(pre);
    let mut mu = [0u8; CRHBYTES];
    ihash.finalize();
    ihash.squeeze(&mut mu);

    let cp = sample_in_ball(&c);
    let mat = matrix_expand(&p.rho);

    let mut zz = z;
    polyvec_l_ntt(&mut zz);
    let mut w1 = [[0i32; N]; K];
    matrix_pointwise_montgomery(&mut w1, &mat, &zz);

    let mut cph = cp;
    ntt(&mut cph);
    let mut t1 = p.t1;
    for i in 0..K {
        for j in 0..N {
            t1[i][j] <<= D;
        }
    }
    polyvec_k_ntt(&mut t1);
    let t1_old = t1;
    polyvec_k_pointwise_poly_montgomery(&mut t1, &cph, &t1_old);

    polyvec_k_sub_inplace(&mut w1, &t1);
    polyvec_k_reduce(&mut w1);
    polyvec_k_invntt(&mut w1);

    polyvec_k_caddq(&mut w1);
    let mut w1h = [[0i32; N]; K];
    for i in 0..K {
        for j in 0..N {
            w1h[i][j] = use_hint(w1[i][j], h[i][j] as u32, GAMMA2);
        }
    }

    let mut ch = Shake::new256();
    ch.absorb(&mu);
    for i in 0..K {
        let p = polyw1_pack(&w1h[i]);
        ch.absorb(&p);
    }
    let mut c2 = [0u8; CTILDEBYTES];
    ch.finalize();
    ch.squeeze(&mut c2);
    c == c2
}

#[cfg(test)]
mod tests {
    use super::*;

    const PK: &[u8] = include_bytes!("../testdata/mldsa44_pk.bin");
    const SK: &[u8] = include_bytes!("../testdata/mldsa44_sk.bin");
    const SIG: &[u8] = include_bytes!("../testdata/mldsa44_sig.bin");

    #[test]
    fn keygen_sign_verify_vector() {
        let mut seed = [0u8; 32];
        for i in 0..32 {
            seed[i] = (i as u8) * 7 + 1;
        }
        let (pk, sk) = keygen(&seed);
        assert_eq!(&pk[..], PK, "pk");
        assert_eq!(&sk[..], SK, "sk");
        let pre = [0x01u8, 0x00, 0x11, 0x22];
        let sig = sign_pre(&sk, &pre);
        assert_eq!(&sig[..], SIG, "sig");
        assert_eq!(sig, sign_pre_reference(&sk, &pre), "streaming sign");
        assert!(verify_pre(PK, &pre, SIG));
        assert_eq!(
            verify_pre(PK, &pre, SIG),
            verify_pre_reference(PK, &pre, SIG),
            "streaming verify"
        );
        assert!(!verify_pre(PK, &[0x01, 0x00, 0x11, 0x23], SIG));
        assert!(!verify_pre_reference(PK, &[0x01, 0x00, 0x11, 0x23], SIG));

        let mut bad_hints = [0u8; SIGBYTES];
        bad_hints.copy_from_slice(SIG);
        bad_hints[SIGBYTES - 1] = (OMEGA + 1) as u8;
        assert!(!verify_pre(PK, &pre, &bad_hints));
        assert!(!verify_pre_reference(PK, &pre, &bad_hints));
    }

    #[test]
    fn bounded_workspaces_fit_device_heap() {
        let sign = core::mem::size_of::<SignWorkspace>();
        let verify = core::mem::size_of::<VerifyWorkspace>();
        println!("SignWorkspace = {sign} B; VerifyWorkspace = {verify} B");
        // The firmware heap is 64 KiB.  Leave headroom for allocator metadata
        // and transient host-machine allocations around a native call.
        assert!(sign <= 40 * 1024, "sign workspace: {sign}");
        assert!(verify <= 24 * 1024, "verify workspace: {verify}");

        let mut sign_w = alloc::boxed::Box::new(SignWorkspace::new());
        let mut verify_w = alloc::boxed::Box::new(VerifyWorkspace::new());
        let mut short_sig = [0u8; SIGBYTES - 1];
        assert!(!sign_pre_into(SK, &[1, 0], &mut short_sig, &mut sign_w));
        assert!(!verify_pre_into(PK, &[1, 0], SIG, &mut verify_w));
        let short_pk = [0u8; PKBYTES - 1];
        assert!(!verify_pre_into(&short_pk, &[1, 0], SIG, &mut verify_w));
        assert!(!verify_pre_into(PK, &[1, 0], &short_sig, &mut verify_w));

        // Rejection paths must not poison a reused workspace.
        let pre = [0x01, 0x00, 0x11, 0x22];
        assert!(verify_pre_into(PK, &pre, SIG, &mut verify_w));
    }
}
