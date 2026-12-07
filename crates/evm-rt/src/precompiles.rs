//! Ethereum precompiles at addresses 1 through 9.
//!
//! Address 0x0a (KZG point evaluation) is recognized and fails the call: it
//! needs a trusted setup this firmware does not carry. Inputs shorter than
//! the precompile's width are zero-padded on the right, matching the client
//! behaviour. Resource caps replace gas: modexp operands are at most 64 bytes
//! and BLAKE2f runs at most 256 rounds.

use digest::Digest;
use k256::ecdsa::{RecoveryId, Signature, VerifyingKey};
use ripemd::Ripemd160;
use sha2::Sha256;

use crate::keccak::keccak;

const MAX_MODEXP: usize = 64;
const MAX_BLAKE_ROUNDS: u32 = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreResult {
    /// Bytes written to `out`. The call succeeds.
    Ok(usize),
    /// The call fails (success = 0), as an invalid curve point would.
    Fail,
}

pub fn id_of(addr: &[u8; 20]) -> Option<u8> {
    if addr[..19].iter().any(|b| *b != 0) {
        return None;
    }
    match addr[19] {
        1..=10 => Some(addr[19]),
        _ => None,
    }
}

pub fn run(id: u8, input: &[u8], out: &mut [u8]) -> PreResult {
    match id {
        1 => ecrecover(input, out),
        2 => hash32::<Sha256>(input, out, false),
        3 => hash32::<Ripemd160>(input, out, true),
        4 => identity(input, out),
        5 => modexp(input, out),
        6 => bn_add(input, out),
        7 => bn_mul(input, out),
        8 => bn_pairing(input, out),
        9 => blake2f(input, out),
        _ => PreResult::Fail,
    }
}

fn identity(input: &[u8], out: &mut [u8]) -> PreResult {
    if input.len() > out.len() {
        return PreResult::Fail;
    }
    out[..input.len()].copy_from_slice(input);
    PreResult::Ok(input.len())
}

fn hash32<D: Digest>(input: &[u8], out: &mut [u8], left_pad_20: bool) -> PreResult {
    if out.len() < 32 {
        return PreResult::Fail;
    }
    let dig = D::digest(input);
    out[..32].fill(0);
    if left_pad_20 {
        let n = dig.len();
        out[32 - n..32].copy_from_slice(&dig);
    } else {
        out[..dig.len()].copy_from_slice(&dig);
    }
    PreResult::Ok(32)
}

fn ecrecover(input: &[u8], out: &mut [u8]) -> PreResult {
    if out.len() < 32 {
        return PreResult::Fail;
    }
    let mut buf = [0u8; 128];
    let n = core::cmp::min(input.len(), 128);
    buf[..n].copy_from_slice(&input[..n]);
    let hash = &buf[0..32];
    let vword = &buf[32..64];
    let r = &buf[64..96];
    let s = &buf[96..128];
    if vword[..31].iter().any(|b| *b != 0) || (vword[31] != 27 && vword[31] != 28) {
        return PreResult::Ok(0);
    }
    let mut rs = [0u8; 64];
    rs[..32].copy_from_slice(r);
    rs[32..].copy_from_slice(s);
    let sig = match Signature::from_slice(&rs) {
        Ok(s) => s,
        Err(_) => return PreResult::Ok(0),
    };
    let mut recid = match RecoveryId::from_byte(vword[31] - 27) {
        Some(id) => id,
        None => return PreResult::Ok(0),
    };
    // k256 refuses to verify a high s. Ethereum's precompile accepts one:
    // s' = n - s recovers the same key when the y-parity is flipped.
    let sig = if let Some(low) = sig.normalize_s() {
        recid = match RecoveryId::from_byte(recid.to_byte() ^ 1) {
            Some(id) => id,
            None => return PreResult::Ok(0),
        };
        low
    } else {
        sig
    };
    let vk = match VerifyingKey::recover_from_prehash(hash, &sig, recid) {
        Ok(k) => k,
        Err(_) => return PreResult::Ok(0),
    };
    let pt = vk.to_encoded_point(false);
    let digest = keccak(&pt.as_bytes()[1..]);
    out[..32].fill(0);
    out[12..32].copy_from_slice(&digest[12..]);
    PreResult::Ok(32)
}

fn blake2f(input: &[u8], out: &mut [u8]) -> PreResult {
    if input.len() != 213 || out.len() < 64 {
        return PreResult::Fail;
    }
    let rounds = u32::from_be_bytes(input[0..4].try_into().unwrap());
    if rounds > MAX_BLAKE_ROUNDS {
        return PreResult::Fail;
    }
    let mut h = [0u64; 8];
    for i in 0..8 {
        h[i] = u64::from_le_bytes(input[4 + i * 8..12 + i * 8].try_into().unwrap());
    }
    let mut m = [0u64; 16];
    for i in 0..16 {
        m[i] = u64::from_le_bytes(input[68 + i * 8..76 + i * 8].try_into().unwrap());
    }
    let t0 = u64::from_le_bytes(input[196..204].try_into().unwrap());
    let t1 = u64::from_le_bytes(input[204..212].try_into().unwrap());
    let f = match input[212] {
        0 => false,
        1 => true,
        _ => return PreResult::Fail,
    };
    blake2_compress(&mut h, &m, t0, t1, f, rounds);
    for i in 0..8 {
        out[i * 8..i * 8 + 8].copy_from_slice(&h[i].to_le_bytes());
    }
    PreResult::Ok(64)
}

const IV: [u64; 8] = [
    0x6A09_E667_F3BC_C908,
    0xBB67_AE85_84CA_A73B,
    0x3C6E_F372_FE94_F82B,
    0xA54F_F53A_5F1D_36F1,
    0x510E_527F_ADE6_82D1,
    0x9B05_688C_2B3E_6C1F,
    0x1F83_D9AB_FB41_BD6B,
    0x5BE0_CD19_137E_2179,
];

const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

fn blake2_compress(h: &mut [u64; 8], m: &[u64; 16], t0: u64, t1: u64, f: bool, rounds: u32) {
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(h);
    v[8..16].copy_from_slice(&IV);
    v[12] ^= t0;
    v[13] ^= t1;
    if f {
        v[14] ^= u64::MAX;
    }
    for r in 0..rounds {
        let s = &SIGMA[(r as usize) % 10];
        g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

fn g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

fn read_be_len(word: &[u8]) -> Result<usize, ()> {
    if word[..28].iter().any(|b| *b != 0) {
        return Err(());
    }
    let n = u32::from_be_bytes(word[28..32].try_into().unwrap()) as usize;
    if n > MAX_MODEXP {
        return Err(());
    }
    Ok(n)
}

fn take_padded(input: &[u8], off: usize, len: usize, tmp: &mut [u8]) {
    tmp[..len].fill(0);
    if off >= input.len() || len == 0 {
        return;
    }
    let n = core::cmp::min(len, input.len() - off);
    tmp[..n].copy_from_slice(&input[off..off + n]);
}

fn modexp(input: &[u8], out: &mut [u8]) -> PreResult {
    let mut head = [0u8; 96];
    let n = core::cmp::min(input.len(), 96);
    head[..n].copy_from_slice(&input[..n]);
    let base_len = match read_be_len(&head[0..32]) {
        Ok(v) => v,
        Err(()) => return PreResult::Fail,
    };
    let exp_len = match read_be_len(&head[32..64]) {
        Ok(v) => v,
        Err(()) => return PreResult::Fail,
    };
    let mod_len = match read_be_len(&head[64..96]) {
        Ok(v) => v,
        Err(()) => return PreResult::Fail,
    };
    if mod_len == 0 {
        return PreResult::Ok(0);
    }
    if out.len() < mod_len {
        return PreResult::Fail;
    }
    let mut base_b = [0u8; MAX_MODEXP];
    let mut exp_b = [0u8; MAX_MODEXP];
    let mut mod_b = [0u8; MAX_MODEXP];
    take_padded(input, 96, base_len, &mut base_b);
    take_padded(input, 96 + base_len, exp_len, &mut exp_b);
    take_padded(input, 96 + base_len + exp_len, mod_len, &mut mod_b);

    let mut base = be_to_limbs(&base_b[..base_len]);
    let exp = be_to_limbs(&exp_b[..exp_len]);
    let modulus = be_to_limbs(&mod_b[..mod_len]);
    if limbs_zero(&modulus) {
        out[..mod_len].fill(0);
        return PreResult::Ok(mod_len);
    }
    let mut result = [0u32; LIMBS];
    result[0] = 1;
    result = rem(&result, &modulus);
    if !limbs_zero(&exp) {
        base = rem(&base, &modulus);
        let mut e = exp;
        let mut acc = result;
        while !limbs_zero(&e) {
            if e[0] & 1 == 1 {
                acc = rem(&mul(&acc, &base), &modulus);
            }
            base = rem(&mul(&base, &base), &modulus);
            shr1_limbs(&mut e);
        }
        result = acc;
    }
    limbs_to_be(&result, mod_len, &mut out[..mod_len]);
    PreResult::Ok(mod_len)
}

const LIMBS: usize = 16;
const WIDE: usize = 32;

fn be_to_limbs(bytes: &[u8]) -> [u32; LIMBS] {
    let mut limbs = [0u32; LIMBS];
    for (i, b) in bytes.iter().rev().enumerate() {
        if i / 4 >= LIMBS {
            break;
        }
        limbs[i / 4] |= (*b as u32) << ((i % 4) * 8);
    }
    limbs
}

fn limbs_to_be(limbs: &[u32], len: usize, out: &mut [u8]) {
    for i in 0..len {
        let from_lsb = len - 1 - i;
        let li = from_lsb / 4;
        let sh = (from_lsb % 4) * 8;
        out[i] = if li < limbs.len() { (limbs[li] >> sh) as u8 } else { 0 };
    }
}

fn limbs_zero(a: &[u32]) -> bool {
    a.iter().all(|x| *x == 0)
}

fn cmp_limbs(a: &[u32], b: &[u32]) -> i32 {
    let n = core::cmp::max(a.len(), b.len());
    for i in (0..n).rev() {
        let av = if i < a.len() { a[i] } else { 0 };
        let bv = if i < b.len() { b[i] } else { 0 };
        if av < bv {
            return -1;
        }
        if av > bv {
            return 1;
        }
    }
    0
}

fn sub_limbs(a: &mut [u32], b: &[u32]) {
    let mut borrow = 0u64;
    for i in 0..a.len() {
        let bv = (if i < b.len() { b[i] } else { 0 }) as u64 + borrow;
        let av = a[i] as u64;
        if av < bv {
            a[i] = ((1u64 << 32) + av - bv) as u32;
            borrow = 1;
        } else {
            a[i] = (av - bv) as u32;
            borrow = 0;
        }
    }
}

fn shl1_limbs(a: &mut [u32]) -> bool {
    let mut carry = 0u32;
    for limb in a.iter_mut() {
        let new_c = *limb >> 31;
        *limb = (*limb << 1) | carry;
        carry = new_c;
    }
    carry != 0
}

fn shr1_limbs(a: &mut [u32]) {
    let mut carry = 0u32;
    for limb in a.iter_mut().rev() {
        let new_c = *limb & 1;
        *limb = (*limb >> 1) | (carry << 31);
        carry = new_c;
    }
}

fn bit_limbs(a: &[u32], i: usize) -> bool {
    let li = i / 32;
    if li >= a.len() {
        return false;
    }
    (a[li] >> (i % 32)) & 1 == 1
}

fn mul(a: &[u32], b: &[u32]) -> [u32; WIDE] {
    let mut out = [0u32; WIDE];
    for i in 0..a.len() {
        let mut carry = 0u64;
        for j in 0..b.len() {
            let s = out[i + j] as u64 + a[i] as u64 * b[j] as u64 + carry;
            out[i + j] = s as u32;
            carry = s >> 32;
        }
        let mut k = i + b.len();
        while carry != 0 && k < WIDE {
            let s = out[k] as u64 + carry;
            out[k] = s as u32;
            carry = s >> 32;
            k += 1;
        }
    }
    out
}

fn rem(num: &[u32], m: &[u32]) -> [u32; LIMBS] {
    let mut r = [0u32; LIMBS];
    if limbs_zero(m) {
        return r;
    }
    let bits = num.len() * 32;
    for i in (0..bits).rev() {
        let carry = shl1_limbs(&mut r);
        if bit_limbs(num, i) {
            r[0] |= 1;
        }
        if carry || cmp_limbs(&r, m) >= 0 {
            sub_limbs(&mut r, m);
        }
    }
    r
}

fn bn_add(input: &[u8], out: &mut [u8]) -> PreResult {
    if out.len() < 64 {
        return PreResult::Fail;
    }
    let mut buf = [0u8; 128];
    let n = core::cmp::min(input.len(), 128);
    buf[..n].copy_from_slice(&input[..n]);
    let p = match g1_decode(&buf[0..64]) {
        Ok(p) => p,
        Err(()) => return PreResult::Fail,
    };
    let q = match g1_decode(&buf[64..128]) {
        Ok(p) => p,
        Err(()) => return PreResult::Fail,
    };
    match g1_encode(p + q, out) {
        Ok(()) => PreResult::Ok(64),
        Err(()) => PreResult::Fail,
    }
}

fn bn_mul(input: &[u8], out: &mut [u8]) -> PreResult {
    if out.len() < 64 {
        return PreResult::Fail;
    }
    let mut buf = [0u8; 96];
    let n = core::cmp::min(input.len(), 96);
    buf[..n].copy_from_slice(&input[..n]);
    let p = match g1_decode(&buf[0..64]) {
        Ok(p) => p,
        Err(()) => return PreResult::Fail,
    };
    let s = fr_decode(&buf[64..96]);
    match g1_encode(p * s, out) {
        Ok(()) => PreResult::Ok(64),
        Err(()) => PreResult::Fail,
    }
}

fn bn_pairing(input: &[u8], out: &mut [u8]) -> PreResult {
    if out.len() < 32 || input.len() % 192 != 0 {
        return PreResult::Fail;
    }
    use bn254::{pairing, Gt};
    let mut acc = Gt::one();
    let mut off = 0;
    while off < input.len() {
        let g1 = match g1_decode(&input[off..off + 64]) {
            Ok(p) => p,
            Err(()) => return PreResult::Fail,
        };
        let g2 = match g2_decode(&input[off + 64..off + 192]) {
            Ok(p) => p,
            Err(()) => return PreResult::Fail,
        };
        acc = acc * pairing(g1, g2);
        off += 192;
    }
    out[..32].fill(0);
    if acc == Gt::one() {
        out[31] = 1;
    }
    PreResult::Ok(32)
}

fn g1_decode(bytes: &[u8]) -> Result<bn254::G1, ()> {
    use bn254::Group;
    if bytes.iter().all(|b| *b == 0) {
        return Ok(bn254::G1::zero());
    }
    let x = bn254::Fq::from_slice(&bytes[..32]).map_err(|_| ())?;
    let y = bn254::Fq::from_slice(&bytes[32..64]).map_err(|_| ())?;
    let aff = bn254::AffineG1::new(x, y).map_err(|_| ())?;
    Ok(aff.into())
}

fn g1_encode(p: bn254::G1, out: &mut [u8]) -> Result<(), ()> {
    use bn254::Group;
    out[..64].fill(0);
    if p.is_zero() {
        return Ok(());
    }
    let aff = bn254::AffineG1::from_jacobian(p).ok_or(())?;
    aff.x().to_big_endian(&mut out[..32]).map_err(|_| ())?;
    aff.y().to_big_endian(&mut out[32..64]).map_err(|_| ())?;
    Ok(())
}

fn g2_decode(bytes: &[u8]) -> Result<bn254::G2, ()> {
    use bn254::Group;
    if bytes.iter().all(|b| *b == 0) {
        return Ok(bn254::G2::zero());
    }
    // Ethereum Fp2 layout is imaginary || real.
    let x_im = bn254::Fq::from_slice(&bytes[0..32]).map_err(|_| ())?;
    let x_re = bn254::Fq::from_slice(&bytes[32..64]).map_err(|_| ())?;
    let y_im = bn254::Fq::from_slice(&bytes[64..96]).map_err(|_| ())?;
    let y_re = bn254::Fq::from_slice(&bytes[96..128]).map_err(|_| ())?;
    let x = bn254::Fq2::new(x_re, x_im);
    let y = bn254::Fq2::new(y_re, y_im);
    let aff = bn254::AffineG2::new(x, y).map_err(|_| ())?;
    Ok(aff.into())
}

fn fr_decode(bytes: &[u8]) -> bn254::Fr {
    let mut wide = [0u8; 64];
    wide[32..64].copy_from_slice(bytes);
    bn254::Fr::interpret(&wide)
}
