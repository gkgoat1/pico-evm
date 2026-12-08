// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import "./ProtocolPin.sol";

/// Device algebra the RV32 interpreter calls.
///
/// One XOR share lives here for the duration of a call. The server share never
/// does. A Beaver product opens two masks on `pipe` (direction 1 sends, direction
/// 0 receives) and folds `d AND e` into this share. Field multiplication and the
/// depth-4 DPF stay in this contract; the interpreter does not reimplement them.
contract Protocol {
    uint256 constant M128 = (uint256(1) << 128) - 1;
    uint256 constant MIX = 0x9E3779B97F4A7C15;
    uint256 constant NOISE = 0xA5A5A5A5A5A5A5A5;

    /// Tag when `keccak256` of the committed guest matches the pin. Zero otherwise.
    function pinned() external pure returns (uint256) {
        if (keccak256(ProtocolPin.guest()) != ProtocolPin.pin()) return 0;
        if (ProtocolPin.ramWords() == 0 || ProtocolPin.irreducible() == 0) return 0;
        return ProtocolPin.tag();
    }

    function tripleBase() external pure returns (uint256) {
        return ProtocolPin.tripleSlot();
    }

    function xorShare(uint256 x, uint256 y) external pure returns (uint256) {
        return x ^ y;
    }

    /// Send this party's masked word, receive the other party's, and XOR them.
    function openWord(address pipe, uint256 session, uint256 mine) public returns (uint256) {
        exchange(pipe, 1, session, mine);
        return mine ^ exchange(pipe, 0, session, 0);
    }

    /// Bitwise Beaver product of two device shares. One triple, two openings.
    function beaverAnd(
        address pipe,
        uint256 session,
        uint256 x,
        uint256 y,
        uint256 a,
        uint256 b,
        uint256 c
    ) external returns (uint256) {
        uint256 d = openWord(pipe, session, x ^ a);
        uint256 e = openWord(pipe, session, y ^ b);
        return c ^ (d & b) ^ (e & a) ^ (d & e);
    }

    /// Carryless product in `GF(2^256)`.
    function fieldMul(uint256 x, uint256 y) external pure returns (uint256 z) {
        uint256 irr = ProtocolPin.irreducible();
        uint256 a = x;
        uint256 b = y;
        for (uint256 i = 0; i < 256; i++) {
            if ((b & 1) == 1) z ^= a;
            uint256 hi = a >> 255;
            a = a << 1;
            if (hi == 1) a ^= irr;
            b = b >> 1;
        }
    }

    /// Clear-index Floram write. Every word is visited.
    function scan(
        uint256 w0,
        uint256 w1,
        uint256 w2,
        uint256 w3,
        uint256 index,
        uint256 payload
    ) external pure returns (uint256 word, uint256 touched) {
        uint256 n = ProtocolPin.ramWords();
        require(n <= 4 && index < n);
        uint256[4] memory w;
        w[0] = w0;
        w[1] = w1;
        w[2] = w2;
        w[3] = w3;
        for (uint256 i = 0; i < n; i++) {
            touched += 1;
            if (i == index) w[i] ^= payload;
            else w[i] ^= 0;
        }
        word = w[index];
    }

    function evalAt(
        uint256 seed,
        uint256 cw0,
        uint256 cw1,
        uint256 cw2,
        uint256 cw3,
        uint256 advice,
        uint256 last,
        uint256 x
    ) external pure returns (uint256) {
        return evalKey(seed, cw0, cw1, cw2, cw3, advice, last, x);
    }

    function dpfScan(
        uint256 seed,
        uint256 cw0,
        uint256 cw1,
        uint256 cw2,
        uint256 cw3,
        uint256 advice,
        uint256 last
    ) external pure returns (uint256 acc, uint256 touched) {
        uint256 n = ProtocolPin.ramWords();
        for (uint256 i = 0; i < n; i++) {
            touched += 1;
            acc ^= evalKey(seed, cw0, cw1, cw2, cw3, advice, last, i);
        }
    }

    function exchange(address pipe, uint256 dir, uint256 session, uint256 word) internal returns (uint256 reply) {
        (bool ok, bytes memory ret) = pipe.call(abi.encode(dir, session, word));
        require(ok && ret.length == 32);
        reply = abi.decode(ret, (uint256));
    }

    function evalKey(
        uint256 seed,
        uint256 cw0,
        uint256 cw1,
        uint256 cw2,
        uint256 cw3,
        uint256 advice,
        uint256 last,
        uint256 x
    ) internal pure returns (uint256) {
        uint256[4] memory cw;
        cw[0] = cw0 & M128;
        cw[1] = cw1 & M128;
        cw[2] = cw2 & M128;
        cw[3] = cw3 & M128;
        uint256 s = seed & M128;
        uint256 t = advice & 1;
        for (uint256 level = 0; level < 4; level++) {
            uint256 right = (x >> (3 - level)) & 1;
            uint256 tcw = (advice >> (1 + level * 2 + right)) & 1;
            (s, t) = corrected(s, right, t, tcw, cw[level]);
        }
        uint256 out = convert(s);
        if (t == 1) out ^= last;
        return out;
    }

    function corrected(
        uint256 seed,
        uint256 right,
        uint256 t,
        uint256 tcw,
        uint256 cw
    ) internal pure returns (uint256 next, uint256 nt) {
        (uint256 left, uint256 leftBit, uint256 rightSeed, uint256 rightBit) = expand(seed);
        if (right == 1) {
            next = rightSeed;
            nt = rightBit;
        } else {
            next = left;
            nt = leftBit;
        }
        if (t == 1) {
            next ^= cw;
            nt ^= tcw;
        }
    }

    function expand(uint256 seed)
        internal
        pure
        returns (uint256 left, uint256 leftBit, uint256 right, uint256 rightBit)
    {
        (uint256 b0, uint256 b1, uint256 b2) = prg(seed);
        left = b0;
        leftBit = b1 & 1;
        right = (b1 >> 8) | ((b2 & 0xff) << 120);
        rightBit = (b2 >> 8) & 1;
    }

    function convert(uint256 seed) internal pure returns (uint256) {
        (uint256 b0, uint256 b1,) = prg(seed);
        return (reverse16(b0) << 128) | reverse16(b1);
    }

    function prg(uint256 seed) internal pure returns (uint256 b0, uint256 b1, uint256 b2) {
        b0 = mix(seed, 0);
        b1 = mix(b0 ^ NOISE, 1);
        b2 = mix(b1 ^ NOISE, 2);
    }

    function mix(uint256 x, uint256 blockNo) internal pure returns (uint256) {
        x &= M128;
        x ^= (x << 7) & M128;
        x ^= x >> 9;
        x ^= (x << 8) & M128;
        x = (x * MIX) & M128;
        return x ^ (blockNo + 1);
    }

    function reverse16(uint256 x) internal pure returns (uint256 y) {
        for (uint256 i = 0; i < 16; i++) {
            y = (y << 8) | (x & 0xff);
            x = x >> 8;
        }
    }
}
