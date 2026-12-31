// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// Keccak-f[1600] and SHAKE for the EVM-resident ML-DSA program.
/// This is the chain-target fallback; the device can later replace it with
/// KECCAKF1600 without changing the sponge interface.
library Shake {
    function rotl64(uint64 x, uint256 n) internal pure returns (uint64) {
        if (n == 0) return x;
        return (x << n) | (x >> (64 - n));
    }

    function rotation(uint256 i) internal pure returns (uint256) {
        if (i == 0) return 0;
        if (i == 1) return 1;
        if (i == 2) return 62;
        if (i == 3) return 28;
        if (i == 4) return 27;
        if (i == 5) return 36;
        if (i == 6) return 44;
        if (i == 7) return 6;
        if (i == 8) return 55;
        if (i == 9) return 20;
        if (i == 10) return 3;
        if (i == 11) return 10;
        if (i == 12) return 43;
        if (i == 13) return 25;
        if (i == 14) return 39;
        if (i == 15) return 41;
        if (i == 16) return 45;
        if (i == 17) return 15;
        if (i == 18) return 21;
        if (i == 19) return 8;
        if (i == 20) return 18;
        if (i == 21) return 2;
        if (i == 22) return 61;
        if (i == 23) return 56;
        return 14;
    }

    function roundConstant(uint256 r) internal pure returns (uint64) {
        if (r == 0) return 0x0000000000000001;
        if (r == 1) return 0x0000000000008082;
        if (r == 2) return 0x800000000000808a;
        if (r == 3) return 0x8000000080008000;
        if (r == 4) return 0x000000000000808b;
        if (r == 5) return 0x0000000080000001;
        if (r == 6) return 0x8000000080008081;
        if (r == 7) return 0x8000000000008009;
        if (r == 8) return 0x000000000000008a;
        if (r == 9) return 0x0000000000000088;
        if (r == 10) return 0x0000000080008009;
        if (r == 11) return 0x000000008000000a;
        if (r == 12) return 0x000000008000808b;
        if (r == 13) return 0x800000000000008b;
        if (r == 14) return 0x8000000000008089;
        if (r == 15) return 0x8000000000008003;
        if (r == 16) return 0x8000000000008002;
        if (r == 17) return 0x8000000000000080;
        if (r == 18) return 0x000000000000800a;
        if (r == 19) return 0x800000008000000a;
        if (r == 20) return 0x8000000080008081;
        if (r == 21) return 0x8000000000008080;
        if (r == 22) return 0x0000000080000001;
        return 0x8000000080008008;
    }

    struct Workspace {
        uint64[25] state;
        uint64[5] c;
    }

    function reset(Workspace memory w) internal pure {
        for (uint256 i = 0; i < 25; ++i) w.state[i] = 0;
    }

    function keccakF(Workspace memory w) internal pure {
        for (uint256 r = 0; r < 24; ++r) {
            for (uint256 x = 0; x < 5; ++x) {
                w.c[x] = w.state[x] ^ w.state[x + 5] ^ w.state[x + 10]
                    ^ w.state[x + 15] ^ w.state[x + 20];
            }
            for (uint256 x = 0; x < 5; ++x) {
                uint64 d = w.c[(x + 4) % 5] ^ rotl64(w.c[(x + 1) % 5], 1);
                for (uint256 y = 0; y < 5; ++y) {
                    w.state[x + 5 * y] ^= d;
                }
            }

            // Rho and pi as in-place permutation cycles. This avoids a second
            // 25-lane array (800 bytes of EVM memory).
            uint256 done = 0;
            for (uint256 leader = 0; leader < 25; ++leader) {
                if (((done >> leader) & 1) == 0) {
                    uint256 j = leader;
                    uint64 temp = w.state[leader];
                    while (true) {
                        uint256 x = j % 5;
                        uint256 y = j / 5;
                        uint256 next = y + 5 * ((2 * x + 3 * y) % 5);
                        uint64 old = w.state[next];
                        w.state[next] = rotl64(temp, rotation(j));
                        done |= uint256(1) << next;
                        temp = old;
                        j = next;
                        if (j == leader) break;
                    }
                    done |= uint256(1) << leader;
                }
            }

            // Chi uses the theta buffer as a five-lane row temporary.
            for (uint256 y = 0; y < 5; ++y) {
                for (uint256 x = 0; x < 5; ++x) w.c[x] = w.state[x + 5 * y];
                for (uint256 x = 0; x < 5; ++x) {
                    w.state[x + 5 * y] = w.c[x]
                        ^ ((~w.c[(x + 1) % 5]) & w.c[(x + 2) % 5]);
                }
            }
            w.state[0] ^= roundConstant(r);
        }
    }

    function absorb(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory data
    ) internal pure returns (uint256) {
        for (uint256 i = 0; i < data.length; ++i) {
            w.state[pos / 8] ^= uint64(uint8(data[i])) << (8 * (pos % 8));
            ++pos;
            if (pos == rate) {
                keccakF(w);
                pos = 0;
            }
        }
        return pos;
    }

    function absorbCalldata(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes calldata data
    ) internal pure returns (uint256) {
        for (uint256 i = 0; i < data.length; ++i) {
            w.state[pos / 8] ^= uint64(uint8(data[i])) << (8 * (pos % 8));
            ++pos;
            if (pos == rate) {
                keccakF(w);
                pos = 0;
            }
        }
        return pos;
    }

    function pad(Workspace memory w, uint256 rate, uint256 pos) internal pure {
        w.state[pos / 8] ^= uint64(0x1f) << (8 * (pos % 8));
        pos = rate - 1;
        w.state[pos / 8] ^= uint64(0x80) << (8 * (pos % 8));
        keccakF(w);
    }

    function squeezeInto(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory out
    ) internal pure returns (uint256 newPos) {
        newPos = pos;
        for (uint256 i = 0; i < out.length; ++i) {
            if (newPos == rate) {
                keccakF(w);
                newPos = 0;
            }
            out[i] = bytes1(uint8(w.state[newPos / 8] >> (8 * (newPos % 8))));
            ++newPos;
        }
    }

    function squeeze(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        uint256 outLen
    ) internal pure returns (bytes memory out, uint256 newPos) {
        out = new bytes(outLen);
        newPos = squeezeInto(w, rate, pos, out);
    }

    function shake128(bytes memory data, uint256 outLen) internal pure returns (bytes memory) {
        Workspace memory w;
        uint256 rate = 168;
        uint256 pos = absorb(w, rate, 0, data);
        pad(w, rate, pos);
        (bytes memory out, ) = squeeze(w, rate, 0, outLen);
        return out;
    }

    function shake256(bytes memory data, uint256 outLen) internal pure returns (bytes memory) {
        Workspace memory w;
        uint256 rate = 136;
        uint256 pos = absorb(w, rate, 0, data);
        pad(w, rate, pos);
        (bytes memory out, ) = squeeze(w, rate, 0, outLen);
        return out;
    }
}

/// @custom:solar-optimize size
contract MldsaVerifier {
    address private constant LWE = address(0xb000000000000000000000000000000000000006);
    uint256 private constant NO_HANDLE = 0xffffffff;
    uint256 private constant OP_LOAD = 0xfffe;
    uint256 private constant OP_READ = 0xffff;
    uint256 private constant HEADER = 160;

    function writeWord(bytes memory out, uint256 at, uint256 value) private pure {
        for (uint256 i = 0; i < 32; ++i) out[at + i] = 0;
        for (uint256 i = 0; i < 4; ++i) {
            out[at + 28 + i] = bytes1(uint8(value >> (8 * (3 - i))));
        }
    }

    function nativeCall(bytes memory request) private returns (bytes memory) {
        (bool ok, bytes memory out) = LWE.call(request);
        require(ok, "lwe call");
        return out;
    }

    function nativeCallStatus(bytes memory request) private returns (bool) {
        (bool ok, ) = LWE.call(request);
        return ok;
    }

    function requestInto(
        bytes memory out,
        uint256 op,
        uint256 a,
        uint256 b,
        uint256 c,
        uint256 flags,
        bytes memory payload
    ) private pure {
        require(out.length == HEADER + payload.length, "request size");
        writeWord(out, 0, op);
        writeWord(out, 32, a);
        writeWord(out, 64, b);
        writeWord(out, 96, c);
        writeWord(out, 128, flags);
        for (uint256 i = 0; i < payload.length; ++i) out[HEADER + i] = payload[i];
    }

    function readChunkInto(bytes memory request, uint256 handle, uint256 offset, uint256 len)
        private
        returns (bytes memory)
    {
        requestInto(request, OP_READ, handle, offset, len, 0, new bytes(0));
        return nativeCall(request);
    }

    function coreCallFlagsInto(
        bytes memory request,
        uint256 op,
        uint256 a,
        uint256 b,
        uint256 outHandle,
        uint256 flags
    ) private {
        requestInto(request, op, a, b, outHandle, flags, new bytes(0));
        require(nativeCallStatus(request), "lwe core");
    }

    uint256 private constant Q = 8380417;
    uint256 private constant A_HANDLE = 0;
    uint256 private constant Z_HANDLE = 16384;
    uint256 private constant T1_HANDLE = 20480;
    uint256 private constant W1_HANDLE = 24576;
    uint256 private constant CP_HANDLE = 28672;
    uint256 private constant TEMP_HANDLE = 29696;
    uint256 private constant PACK_HANDLE = 30720;

    function writeLE32(bytes memory out, uint256 index, uint32 value) private pure {
        uint256 at = index * 4;
        out[at] = bytes1(uint8(value));
        out[at + 1] = bytes1(uint8(value >> 8));
        out[at + 2] = bytes1(uint8(value >> 16));
        out[at + 3] = bytes1(uint8(value >> 24));
    }

    function readLE32(bytes memory input, uint256 index) private pure returns (uint32) {
        uint256 at = index * 4;
        return uint32(uint8(input[at]))
            | (uint32(uint8(input[at + 1])) << 8)
            | (uint32(uint8(input[at + 2])) << 16)
            | (uint32(uint8(input[at + 3])) << 24);
    }

    function zeroPoly(bytes memory out) private pure {
        for (uint256 i = 0; i < 1024; ++i) out[i] = 0;
    }

    function requestHeaderInto(
        bytes memory out,
        uint256 op,
        uint256 a,
        uint256 b,
        uint256 c,
        uint256 flags,
        uint256 payloadLen
    ) private pure {
        require(out.length == HEADER + payloadLen, "request size");
        writeWord(out, 0, op);
        writeWord(out, 32, a);
        writeWord(out, 64, b);
        writeWord(out, 96, c);
        writeWord(out, 128, flags);
    }

    function loadPoly(bytes memory request, uint256 handle, bytes memory poly, bool secret) private {
        require(poly.length == 1024 && request.length == HEADER + 1024, "poly size");
        requestHeaderInto(request, OP_LOAD, handle, 0, 1024, secret ? 1 : 0, 1024);
        for (uint256 j = 0; j < 1024; ++j) request[HEADER + j] = poly[j];
        require(nativeCallStatus(request), "lwe load");
    }

    function hash256Calldata(Shake.Workspace memory w, bytes calldata data, bytes memory out)
        private
        pure
    {
        Shake.reset(w);
        uint256 pos = Shake.absorbCalldata(w, 136, 0, data);
        Shake.pad(w, 136, pos);
        Shake.squeezeInto(w, 136, 0, out);
    }

    function hashPre(
        Shake.Workspace memory w,
        bytes memory tr,
        bytes calldata pre,
        bytes memory out
    ) private pure {
        Shake.reset(w);
        uint256 pos = Shake.absorb(w, 136, 0, tr);
        pos = Shake.absorbCalldata(w, 136, pos, pre);
        Shake.pad(w, 136, pos);
        Shake.squeezeInto(w, 136, 0, out);
    }

    function hashChallenge(
        Shake.Workspace memory w,
        bytes memory mu,
        bytes memory packed,
        bytes memory out
    ) private pure {
        Shake.reset(w);
        uint256 pos = Shake.absorb(w, 136, 0, mu);
        pos = Shake.absorb(w, 136, pos, packed);
        Shake.pad(w, 136, pos);
        Shake.squeezeInto(w, 136, 0, out);
    }

    function expandA(
        Shake.Workspace memory w,
        bytes calldata rho,
        uint256 nonce,
        bytes memory poly,
        bytes memory block,
        bytes memory seed
    ) private pure {
        require(rho.length == 32 && block.length == 168 && seed.length == 34, "expand size");
        for (uint256 i = 0; i < 32; ++i) seed[i] = rho[i];
        seed[32] = bytes1(uint8(nonce));
        seed[33] = bytes1(uint8(nonce >> 8));
        Shake.reset(w);
        uint256 pos = Shake.absorb(w, 168, 0, seed);
        Shake.pad(w, 168, pos);
        uint256 ctr = 0;
        uint256 spongePos = 0;
        while (ctr < 256) {
            spongePos = Shake.squeezeInto(w, 168, spongePos, block);
            for (uint256 j = 0; j < 56 && ctr < 256; ++j) {
                uint32 t = uint32(uint8(block[3 * j]))
                    | (uint32(uint8(block[3 * j + 1])) << 8)
                    | (uint32(uint8(block[3 * j + 2])) << 16);
                t &= 0x7fffff;
                if (t < Q) {
                    writeLE32(poly, ctr, t);
                    ++ctr;
                }
            }
        }
    }

    function unpackZCoeff(bytes memory out, uint256 index, uint32 t) private pure returns (bool) {
        int32 v = int32(131072) - int32(t);
        int32 magnitude = v < 0 ? -v : v;
        if (magnitude >= 131072 - 78) return false;
        writeLE32(out, index, uint32(v));
        return true;
    }

    function unpackZ(bytes calldata sig, uint256 row, bytes memory out) private pure returns (bool) {
        uint256 base = 32 + row * 576;
        for (uint256 i = 0; i < 64; ++i) {
            uint256 at = base + 9 * i;
            uint32 b0 = uint8(sig[at]);
            uint32 b1 = uint8(sig[at + 1]);
            uint32 b2 = uint8(sig[at + 2]);
            uint32 b3 = uint8(sig[at + 3]);
            uint32 b4 = uint8(sig[at + 4]);
            uint32 b5 = uint8(sig[at + 5]);
            uint32 b6 = uint8(sig[at + 6]);
            uint32 b7 = uint8(sig[at + 7]);
            uint32 b8 = uint8(sig[at + 8]);
            uint32 t0 = (b0 | (b1 << 8) | (b2 << 16)) & 0x3ffff;
            uint32 t1 = ((b2 >> 2) | (b3 << 6) | (b4 << 14)) & 0x3ffff;
            uint32 t2 = ((b4 >> 4) | (b5 << 4) | (b6 << 12)) & 0x3ffff;
            uint32 t3 = ((b6 >> 6) | (b7 << 2) | (b8 << 10)) & 0x3ffff;
            if (!unpackZCoeff(out, 4 * i, t0)) return false;
            if (!unpackZCoeff(out, 4 * i + 1, t1)) return false;
            if (!unpackZCoeff(out, 4 * i + 2, t2)) return false;
            if (!unpackZCoeff(out, 4 * i + 3, t3)) return false;
        }
        return true;
    }

    function unpackT1(bytes calldata pk, uint256 row, bytes memory out) private pure {
        uint256 base = 32 + row * 320;
        for (uint256 i = 0; i < 64; ++i) {
            uint256 at = base + 5 * i;
            uint32 b0 = uint8(pk[at]);
            uint32 b1 = uint8(pk[at + 1]);
            uint32 b2 = uint8(pk[at + 2]);
            uint32 b3 = uint8(pk[at + 3]);
            uint32 b4 = uint8(pk[at + 4]);
            uint32 t0 = (b0 | (b1 << 8)) & 0x3ff;
            uint32 t1 = ((b1 >> 2) | (b2 << 6)) & 0x3ff;
            uint32 t2 = ((b2 >> 4) | (b3 << 4)) & 0x3ff;
            uint32 t3 = ((b3 >> 6) | (b4 << 2)) & 0x3ff;
            writeLE32(out, 4 * i, t0 << 13);
            writeLE32(out, 4 * i + 1, t1 << 13);
            writeLE32(out, 4 * i + 2, t2 << 13);
            writeLE32(out, 4 * i + 3, t3 << 13);
        }
    }

    function unpackHintRow(bytes calldata sig, uint256 row, bytes memory out)
        private
        pure
        returns (bool)
    {
        zeroPoly(out);
        uint256 base = 2336;
        uint256 start = row == 0 ? 0 : uint8(sig[base + 80 + row - 1]);
        uint256 end = uint8(sig[base + 80 + row]);
        if (end < start || end > 80) return false;
        for (uint256 j = start; j < end; ++j) {
            if (j > start && uint8(sig[base + j]) <= uint8(sig[base + j - 1])) return false;
            writeLE32(out, uint8(sig[base + j]), 1);
        }
        if (row == 3) {
            for (uint256 j = end; j < 80; ++j) {
                if (sig[base + j] != 0) return false;
            }
        }
        return true;
    }

    function sampleInBall(
        Shake.Workspace memory w,
        bytes calldata c,
        bytes memory out,
        bytes memory block
    ) private pure {
        require(c.length == 32 && block.length == 136, "ball size");
        zeroPoly(out);
        Shake.reset(w);
        uint256 pos = Shake.absorbCalldata(w, 136, 0, c);
        Shake.pad(w, 136, pos);
        pos = Shake.squeezeInto(w, 136, 0, block);
        uint64 signs = 0;
        for (uint256 i = 0; i < 8; ++i) {
            signs |= uint64(uint8(block[i])) << (8 * i);
        }
        uint256 bufPos = 8;
        for (uint256 i = 217; i < 256; ++i) {
            uint256 b;
            while (true) {
                if (bufPos >= 136) {
                    pos = Shake.squeezeInto(w, 136, pos, block);
                    bufPos = 0;
                }
                b = uint8(block[bufPos]);
                ++bufPos;
                if (b <= i) break;
            }
            uint32 cb = readLE32(out, b);
            writeLE32(out, i, cb);
            writeLE32(out, b, (signs & 1) == 0 ? 1 : 0xffffffff);
            signs >>= 1;
        }
    }

    /// HashML-DSA-44 verification over raw `selector || pk || sig || M'`.
    function verify() external returns (bool) {
        bytes calldata data = msg.data;
        if (data.length <= 3736) return false;
        bytes calldata pk = data[4:1316];
        bytes calldata sig = data[1316:3736];
        bytes calldata pre = data[3736:];

        Shake.Workspace memory w;
        bytes memory poly = new bytes(1024);
        bytes memory block168 = new bytes(168);
        bytes memory block136 = new bytes(136);
        bytes memory seed = new bytes(34);
        bytes memory hash64 = new bytes(64);
        bytes memory header = new bytes(HEADER);
        bytes memory loadRequest = new bytes(HEADER + 1024);

        hash256Calldata(w, pk, hash64);
        hashPre(w, hash64, pre, hash64);

        for (uint256 row = 0; row < 4; ++row) {
            if (!unpackZ(sig, row, poly)) return false;
            uint256 handle = Z_HANDLE + row * 1024;
            loadPoly(loadRequest, handle, poly, false);
            coreCallFlagsInto(header, 4, handle, NO_HANDLE, handle, 0);
        }
        for (uint256 row = 0; row < 4; ++row) {
            unpackT1(pk, row, poly);
            uint256 handle = T1_HANDLE + row * 1024;
            loadPoly(loadRequest, handle, poly, false);
            coreCallFlagsInto(header, 4, handle, NO_HANDLE, handle, 0);
        }
        for (uint256 row = 0; row < 4; ++row) {
            for (uint256 col = 0; col < 4; ++col) {
                uint256 index = row * 4 + col;
                expandA(w, pk[0:32], (row << 8) + col, poly, block168, seed);
                loadPoly(loadRequest, A_HANDLE + index * 1024, poly, false);
            }
        }
        coreCallFlagsInto(header, 12, A_HANDLE, Z_HANDLE, W1_HANDLE, 0);

        sampleInBall(w, sig[0:32], poly, block136);
        loadPoly(loadRequest, CP_HANDLE, poly, false);
        coreCallFlagsInto(header, 4, CP_HANDLE, NO_HANDLE, CP_HANDLE, 0);

        for (uint256 row = 0; row < 4; ++row) {
            uint256 w1 = W1_HANDLE + row * 1024;
            uint256 t1 = T1_HANDLE + row * 1024;
            coreCallFlagsInto(header, 6, CP_HANDLE, t1, TEMP_HANDLE, 0);
            coreCallFlagsInto(header, 14, w1, TEMP_HANDLE, w1, 1);
            coreCallFlagsInto(header, 5, w1, NO_HANDLE, w1, 0);
            coreCallFlagsInto(header, 0, w1, NO_HANDLE, w1, 1);
            if (!unpackHintRow(sig, row, poly)) return false;
            loadPoly(loadRequest, TEMP_HANDLE, poly, false);
            coreCallFlagsInto(header, 20, w1, TEMP_HANDLE, w1, 0);
            coreCallFlagsInto(header, 21, w1, NO_HANDLE, PACK_HANDLE + row * 192, 1);
        }

        bytes memory packed = readChunkInto(header, PACK_HANDLE, 0, 768);
        require(packed.length == 768, "packed");
        hashChallenge(w, hash64, packed, block136);
        for (uint256 i = 0; i < 32; ++i) {
            if (block136[i] != sig[i]) return false;
        }
        return true;
    }
}
