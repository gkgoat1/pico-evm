//! Modular reduction and rounding for ML-DSA's q = 8380417 (a two-prime power
//! plus one: 2^23 - 2^13 + 1), matching the FIPS 204 reference bit for bit.

/// q = 8380417 = 2^23 - 2^13 + 1.
pub const Q: i32 = 8380417;
/// q^(-1) mod 2^32.
pub const QINV: i32 = 58728449;
/// 2^32 mod q.
pub const MONT: i32 = -4186625;
/// 2^32 * 2^32 / 256 mod q (used at the end of the inverse NTT).
pub const F_INVNTT: i32 = 41978;

/// For `a` with -2^31 q <= a <= q 2^31, returns r = a 2^-32 (mod q) with
/// -q < r < q.
#[inline]
pub fn montgomery_reduce(a: i64) -> i32 {
    let t = (a as i32).wrapping_mul(QINV);
    ((a - (t as i64) * (Q as i64)) >> 32) as i32
}

/// For `a` <= 2^31 - 2^22 - 1, returns r = a (mod q) with |r| <= 6283008.
#[inline]
pub fn reduce32(a: i32) -> i32 {
    let t = (a + (1 << 22)) >> 23;
    a - t * Q
}

/// Add q if `a` is negative.
#[inline]
pub fn caddq(a: i32) -> i32 {
    a + ((a >> 31) & Q)
}

/// Standard representative in [0, q).
#[inline]
pub fn freeze(a: i32) -> i32 {
    caddq(reduce32(a))
}

/// `power2round` for `d`: splits standard `a` as `a = a1*2^d + a0` with
/// `-2^(d-1) < a0 <= 2^(d-1)`.
#[inline]
pub fn power2round(a: i32, d: u32) -> (i32, i32) {
    let a1 = (a + (1 << (d - 1)) - 1) >> d;
    (a1, a - (a1 << d))
}

/// `decompose` for gamma2 = (q-1)/88 (ML-DSA-44; also 87) or (q-1)/32 (65).
/// Returns `(a1, a0)`.
#[inline]
pub fn decompose(a: i32, gamma2: i32) -> (i32, i32) {
    let mut a1 = (a + 127) >> 7;
    if gamma2 == (Q - 1) / 32 {
        a1 = (a1 * 1025 + (1 << 21)) >> 22;
        a1 &= 15;
    } else {
        a1 = (a1 * 11275 + (1 << 23)) >> 24;
        a1 ^= ((43 - a1) >> 31) & a1;
    }
    let mut a0 = a - a1 * 2 * gamma2;
    a0 -= (((Q - 1) / 2 - a0) >> 31) & Q;
    (a1, a0)
}

/// 1 if the low bits overflow into the high bits.
#[inline]
pub fn make_hint(a0: i32, a1: i32, gamma2: i32) -> u32 {
    if a0 > gamma2 || a0 < -gamma2 || (a0 == -gamma2 && a1 != 0) {
        1
    } else {
        0
    }
}

/// Correct high bits with a hint.
#[inline]
pub fn use_hint(a: i32, hint: u32, gamma2: i32) -> i32 {
    let (a1, a0) = decompose(a, gamma2);
    if hint == 0 {
        return a1;
    }
    if gamma2 == (Q - 1) / 32 {
        if a0 > 0 {
            (a1 + 1) & 15
        } else {
            (a1 - 1) & 15
        }
    } else if a0 > 0 {
        if a1 == 43 { 0 } else { a1 + 1 }
    } else if a1 == 0 {
        43
    } else {
        a1 - 1
    }
}
