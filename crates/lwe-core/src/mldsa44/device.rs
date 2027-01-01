//! Bounded-workspace ML-DSA-44 signing and verification.
//!
//! The host reference in the parent module favours simple array expressions.
//! This module implements the same algorithms with caller-owned storage: no
//! polynomial vector or matrix is returned by value, and the 16 KiB public
//! matrix is expanded one row at a time.  It is intended for the firmware's
//! small stack and 64 KiB heap, but the host tests run this exact code too.

use super::*;
use crate::mldsa::{invntt_tomont, ntt};
use crate::reduce::{caddq, decompose, make_hint, montgomery_reduce, reduce32, use_hint};
use crate::shake::Shake;

/// Signing state.  All large buffers live here rather than on the call stack.
///
/// `s1`, `s2`, and `t0` are converted to the NTT domain once.  During each
/// attempt `z` first holds NTT(y), then becomes the final z; `h` first holds
/// the two challenge products and is then reused for the hint vector.
pub struct SignWorkspace {
    rho: [u8; SEEDBYTES],
    key: [u8; SEEDBYTES],
    tr: [u8; TRBYTES],
    mu: [u8; CRHBYTES],
    rhoprime: [u8; CRHBYTES],
    ctilde: [u8; CTILDEBYTES],
    s1: PolyVecL,
    s2: PolyVecK,
    t0: PolyVecK,
    y: PolyVecL,
    z: PolyVecL,
    w1: PolyVecK,
    w0: PolyVecK,
    h: PolyVecK,
    cp: Poly,
    scratch: Poly,
}

impl SignWorkspace {
    /// Construct a zeroed workspace.  Device callers should allocate zeroed
    /// storage directly instead of moving this large value across the stack.
    pub const fn new() -> Self {
        Self {
            rho: [0; SEEDBYTES],
            key: [0; SEEDBYTES],
            tr: [0; TRBYTES],
            mu: [0; CRHBYTES],
            rhoprime: [0; CRHBYTES],
            ctilde: [0; CTILDEBYTES],
            s1: [[0; N]; L],
            s2: [[0; N]; K],
            t0: [[0; N]; K],
            y: [[0; N]; L],
            z: [[0; N]; L],
            w1: [[0; N]; K],
            w0: [[0; N]; K],
            h: [[0; N]; K],
            cp: [0; N],
            scratch: [0; N],
        }
    }
}

impl Default for SignWorkspace {
    fn default() -> Self {
        Self::new()
    }
}

/// Verification state.  `scratch` is shared by matrix expansion and the
/// per-row challenge/t1 product; `w1` is updated in place through UseHint.
pub struct VerifyWorkspace {
    rho: [u8; SEEDBYTES],
    tr: [u8; TRBYTES],
    mu: [u8; CRHBYTES],
    c: [u8; CTILDEBYTES],
    t1: PolyVecK,
    z: PolyVecL,
    w1: PolyVecK,
    hints: PolyVecK,
    cp: Poly,
    scratch: Poly,
}

impl VerifyWorkspace {
    /// Construct a zeroed workspace.  Device callers should allocate zeroed
    /// storage directly instead of moving this large value across the stack.
    pub const fn new() -> Self {
        Self {
            rho: [0; SEEDBYTES],
            tr: [0; TRBYTES],
            mu: [0; CRHBYTES],
            c: [0; CTILDEBYTES],
            t1: [[0; N]; K],
            z: [[0; N]; L],
            w1: [[0; N]; K],
            hints: [[0; N]; K],
            cp: [0; N],
            scratch: [0; N],
        }
    }
}

impl Default for VerifyWorkspace {
    fn default() -> Self {
        Self::new()
    }
}

fn pointwise_into(a: &Poly, b: &Poly, out: &mut Poly) {
    for i in 0..N {
        out[i] = montgomery_reduce((a[i] as i64) * (b[i] as i64));
    }
}

/// Compute one matrix/vector product while storing only one matrix polynomial.
/// The nonce layout is the FIPS 204 / reference `(row << 8) + column` layout.
fn matrix_stream_into(
    rho: &[u8; SEEDBYTES],
    v: &PolyVecL,
    out: &mut PolyVecK,
    scratch: &mut Poly,
) {
    for i in 0..K {
        out[i].fill(0);
        for j in 0..L {
            let nonce = ((i << 8) + j) as u16;
            poly_uniform_into(rho, nonce, scratch);
            for n in 0..N {
                out[i][n] += montgomery_reduce((scratch[n] as i64) * (v[j][n] as i64));
            }
        }
    }
}

fn message_mu(tr: &[u8; TRBYTES], pre: &[u8], mu: &mut [u8; CRHBYTES]) {
    let mut h = Shake::new256();
    h.absorb(tr);
    h.absorb(pre);
    h.finalize();
    h.squeeze(mu);
}

fn pack_w1_into(a: &Poly, out: &mut [u8; POLYW1_PACKEDBYTES]) {
    for i in 0..N / 4 {
        let c = |j: usize| a[4 * i + j] as u32;
        out[3 * i] = (c(0) | (c(1) << 6)) as u8;
        out[3 * i + 1] = (c(1) >> 2) as u8 | (c(2) << 4) as u8;
        out[3 * i + 2] = (c(2) >> 4) as u8 | (c(3) << 2) as u8;
    }
}

fn challenge_hash(
    mu: &[u8; CRHBYTES],
    w1: &PolyVecK,
    out: &mut [u8; CTILDEBYTES],
) {
    let mut h = Shake::new256();
    h.absorb(mu);
    let mut packed = [0u8; POLYW1_PACKEDBYTES];
    for p in w1.iter() {
        pack_w1_into(p, &mut packed);
        h.absorb(&packed);
    }
    h.finalize();
    h.squeeze(out);
}

fn pack_z_into(a: &Poly, out: &mut [u8; POLYZ_PACKEDBYTES]) {
    for i in 0..N / 4 {
        let t: [u32; 4] = [
            (GAMMA1 - a[4 * i]) as u32,
            (GAMMA1 - a[4 * i + 1]) as u32,
            (GAMMA1 - a[4 * i + 2]) as u32,
            (GAMMA1 - a[4 * i + 3]) as u32,
        ];
        out[9 * i] = t[0] as u8;
        out[9 * i + 1] = (t[0] >> 8) as u8;
        out[9 * i + 2] = (t[0] >> 16) as u8;
        out[9 * i + 2] |= (t[1] << 2) as u8;
        out[9 * i + 3] = (t[1] >> 6) as u8;
        out[9 * i + 4] = (t[1] >> 14) as u8;
        out[9 * i + 4] |= (t[2] << 4) as u8;
        out[9 * i + 5] = (t[2] >> 4) as u8;
        out[9 * i + 6] = (t[2] >> 12) as u8;
        out[9 * i + 6] |= (t[3] << 6) as u8;
        out[9 * i + 7] = (t[3] >> 2) as u8;
        out[9 * i + 8] = (t[3] >> 10) as u8;
    }
}

fn pack_signature_into(
    c: &[u8; CTILDEBYTES],
    z: &PolyVecL,
    hints: &PolyVecK,
    sig: &mut [u8],
) {
    sig[..CTILDEBYTES].copy_from_slice(c);
    sig[CTILDEBYTES..].fill(0);
    let mut at = CTILDEBYTES;
    let mut packed = [0u8; POLYZ_PACKEDBYTES];
    for p in z.iter() {
        pack_z_into(p, &mut packed);
        sig[at..at + POLYZ_PACKEDBYTES].copy_from_slice(&packed);
        at += POLYZ_PACKEDBYTES;
    }
    let hpos = at;
    let mut n = 0usize;
    for i in 0..K {
        for j in 0..N {
            if hints[i][j] != 0 {
                sig[hpos + n] = j as u8;
                n += 1;
            }
        }
        sig[hpos + OMEGA + i] = n as u8;
    }
}

fn unpack_sign_sk(sk: &[u8], w: &mut SignWorkspace) {
    w.rho.copy_from_slice(&sk[..SEEDBYTES]);
    w.key.copy_from_slice(&sk[SEEDBYTES..2 * SEEDBYTES]);
    w.tr
        .copy_from_slice(&sk[2 * SEEDBYTES..2 * SEEDBYTES + TRBYTES]);
    let mut at = 2 * SEEDBYTES + TRBYTES;
    for i in 0..L {
        polyeta_unpack_into(&sk[at..at + POLYETA_PACKEDBYTES], &mut w.s1[i]);
        at += POLYETA_PACKEDBYTES;
    }
    for i in 0..K {
        polyeta_unpack_into(&sk[at..at + POLYETA_PACKEDBYTES], &mut w.s2[i]);
        at += POLYETA_PACKEDBYTES;
    }
    for i in 0..K {
        polyt0_unpack_into(&sk[at..at + POLYT0_PACKEDBYTES], &mut w.t0[i]);
        at += POLYT0_PACKEDBYTES;
    }
}

/// Deterministic HashML-DSA-44 signing into caller-provided storage.
///
/// Returns `false` only for incorrectly sized inputs.  As in FIPS 204, the
/// rejection loop itself is unbounded; a conforming key/message pair finishes
/// after a small random number of attempts.
pub fn sign_pre_into(
    sk: &[u8],
    pre: &[u8],
    sig: &mut [u8],
    w: &mut SignWorkspace,
) -> bool {
    if sk.len() != SKBYTES || sig.len() != SIGBYTES {
        return false;
    }
    unpack_sign_sk(sk, w);
    message_mu(&w.tr, pre, &mut w.mu);

    let mut rhoh = Shake::new256();
    rhoh.absorb(&w.key);
    rhoh.absorb(&[0u8; RNDBYTES]);
    rhoh.absorb(&w.mu);
    rhoh.finalize();
    rhoh.squeeze(&mut w.rhoprime);

    polyvec_l_ntt(&mut w.s1);
    polyvec_k_ntt(&mut w.s2);
    polyvec_k_ntt(&mut w.t0);

    let mut nonce: u16 = 0;
    loop {
        for i in 0..L {
            poly_uniform_gamma1_into(
                &w.rhoprime,
                nonce.wrapping_add(i as u16),
                &mut w.y[i],
            );
            w.z[i].copy_from_slice(&w.y[i]);
        }
        nonce = nonce.wrapping_add(L as u16);
        polyvec_l_ntt(&mut w.z);

        matrix_stream_into(&w.rho, &w.z, &mut w.w1, &mut w.scratch);
        polyvec_k_reduce(&mut w.w1);
        polyvec_k_invntt(&mut w.w1);
        polyvec_k_caddq(&mut w.w1);
        for i in 0..K {
            for j in 0..N {
                let (a1, a0) = decompose(w.w1[i][j], GAMMA2);
                w.w1[i][j] = a1;
                w.w0[i][j] = a0;
            }
        }

        challenge_hash(&w.mu, &w.w1, &mut w.ctilde);
        sample_in_ball_into(&w.ctilde, &mut w.cp);
        ntt(&mut w.cp);

        // Reuse z (currently NTT(y)) for invNTT(c*s1hat) + y.
        for i in 0..L {
            pointwise_into(&w.cp, &w.s1[i], &mut w.z[i]);
            invntt_tomont(&mut w.z[i]);
            for j in 0..N {
                w.z[i][j] = reduce32(w.z[i][j] + w.y[i][j]);
            }
        }
        if polyvec_l_chknorm(&w.z, GAMMA1 - BETA) {
            continue;
        }

        for i in 0..K {
            pointwise_into(&w.cp, &w.s2[i], &mut w.h[i]);
            invntt_tomont(&mut w.h[i]);
            for j in 0..N {
                w.w0[i][j] -= w.h[i][j];
            }
        }
        polyvec_k_reduce(&mut w.w0);
        if polyvec_k_chknorm(&w.w0, GAMMA2 - BETA) {
            continue;
        }

        for i in 0..K {
            pointwise_into(&w.cp, &w.t0[i], &mut w.h[i]);
            invntt_tomont(&mut w.h[i]);
            for j in 0..N {
                w.h[i][j] = reduce32(w.h[i][j]);
            }
        }
        if polyvec_k_chknorm(&w.h, GAMMA2) {
            continue;
        }
        polyvec_k_add_inplace(&mut w.w0, &w.h);

        // h is dead after the addition above; reuse it for the hint bits.
        let mut count = 0usize;
        for i in 0..K {
            for j in 0..N {
                let bit = make_hint(w.w0[i][j], w.w1[i][j], GAMMA2);
                w.h[i][j] = bit as i32;
                count += bit as usize;
            }
        }
        if count > OMEGA {
            continue;
        }
        pack_signature_into(&w.ctilde, &w.z, &w.h, sig);
        return true;
    }
}

/// HashML-DSA-44 verification using the bounded workspace layout.
pub fn verify_pre_into(
    pk: &[u8],
    pre: &[u8],
    sig: &[u8],
    w: &mut VerifyWorkspace,
) -> bool {
    if pk.len() != PKBYTES || sig.len() != SIGBYTES {
        return false;
    }
    w.rho.copy_from_slice(&pk[..SEEDBYTES]);
    w.c.copy_from_slice(&sig[..CTILDEBYTES]);

    for i in 0..K {
        let at = SEEDBYTES + i * POLYT1_PACKEDBYTES;
        polyt1_unpack_into(
            &pk[at..at + POLYT1_PACKEDBYTES],
            &mut w.t1[i],
        );
        for c in w.t1[i].iter_mut() {
            *c <<= D;
        }
        ntt(&mut w.t1[i]);
    }

    let mut at = CTILDEBYTES;
    for i in 0..L {
        polyz_unpack_into(&sig[at..at + POLYZ_PACKEDBYTES], &mut w.z[i]);
        at += POLYZ_PACKEDBYTES;
    }
    if polyvec_l_chknorm(&w.z, GAMMA1 - BETA) {
        return false;
    }
    polyvec_l_ntt(&mut w.z);

    for p in w.hints.iter_mut() {
        p.fill(0);
    }
    let encoded = &sig[at..];
    let mut n = 0usize;
    for i in 0..K {
        let end = encoded[OMEGA + i] as usize;
        if end < n || end > OMEGA {
            return false;
        }
        for j in n..end {
            if j > n && encoded[j] <= encoded[j - 1] {
                return false;
            }
            w.hints[i][encoded[j] as usize] = 1;
        }
        n = end;
    }
    if encoded[n..OMEGA].iter().any(|b| *b != 0) {
        return false;
    }

    crate::shake::shake256(pk, &mut w.tr);
    message_mu(&w.tr, pre, &mut w.mu);
    sample_in_ball_into(&w.c, &mut w.cp);
    matrix_stream_into(&w.rho, &w.z, &mut w.w1, &mut w.scratch);
    ntt(&mut w.cp);

    for i in 0..K {
        pointwise_into(&w.cp, &w.t1[i], &mut w.scratch);
        for j in 0..N {
            w.w1[i][j] -= w.scratch[j];
            w.w1[i][j] = reduce32(w.w1[i][j]);
        }
        invntt_tomont(&mut w.w1[i]);
        for c in w.w1[i].iter_mut() {
            *c = caddq(*c);
        }
        for j in 0..N {
            let a = w.w1[i][j];
            w.w1[i][j] = use_hint(a, w.hints[i][j] as u32, GAMMA2);
        }
    }

    let mut c2 = [0u8; CTILDEBYTES];
    challenge_hash(&w.mu, &w.w1, &mut c2);
    w.c == c2
}
