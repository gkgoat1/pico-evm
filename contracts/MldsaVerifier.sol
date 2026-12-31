// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// Keccak-f[1600] and SHAKE for chain targets without opcode 0x21.
/// The device contracts use ShakeNative below; this fallback is unchanged.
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

    function absorbN(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory data,
        uint256 len
    ) internal pure returns (uint256) {
        require(len <= data.length, "absorb length");
        for (uint256 i = 0; i < len; ++i) {
            w.state[pos / 8] ^= uint64(uint8(data[i])) << (8 * (pos % 8));
            ++pos;
            if (pos == rate) {
                keccakF(w);
                pos = 0;
            }
        }
        return pos;
    }

    function absorb(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory data
    ) internal pure returns (uint256) {
        return absorbN(w, rate, pos, data, data.length);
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

    function squeezeIntoN(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory out,
        uint256 len
    ) internal pure returns (uint256 newPos) {
        require(len <= out.length, "squeeze length");
        newPos = pos;
        for (uint256 i = 0; i < len; ++i) {
            if (newPos == rate) {
                keccakF(w);
                newPos = 0;
            }
            out[i] = bytes1(uint8(w.state[newPos / 8] >> (8 * (newPos % 8))));
            ++newPos;
        }
    }

    function squeezeInto(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory out
    ) internal pure returns (uint256 newPos) {
        return squeezeIntoN(w, rate, pos, out, out.length);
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

/// Device SHAKE with the packed state layout required by KECCAKF1600.
/// evm-build replaces the marked placeholder with opcode 0x21 and two pops.
library ShakeNative {
    struct Workspace {
        bytes state;
    }

    function reset(Workspace memory w) internal pure {
        if (w.state.length != 200) {
            w.state = new bytes(200);
            return;
        }
        for (uint256 i = 0; i < 200; ++i) w.state[i] = 0;
    }

    function xorAt(Workspace memory w, uint256 at, uint8 value) private pure {
        w.state[at] = bytes1(uint8(w.state[at]) ^ value);
    }

    function keccakF(Workspace memory w) internal pure {
        require(w.state.length == 200, "state length");
        bytes memory state = w.state;
        uint256 ptr;
        assembly {
            ptr := add(state, 0x20)
            // evm-build:f1600
            calldatacopy(ptr, calldataload(0xf1600), 200)
        }
    }

    function absorbN(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory data,
        uint256 len
    ) internal pure returns (uint256) {
        require(len <= data.length, "absorb length");
        for (uint256 i = 0; i < len; ++i) {
            xorAt(w, pos, uint8(data[i]));
            ++pos;
            if (pos == rate) {
                keccakF(w);
                pos = 0;
            }
        }
        return pos;
    }

    function absorb(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory data
    ) internal pure returns (uint256) {
        return absorbN(w, rate, pos, data, data.length);
    }

    function absorbCalldata(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes calldata data
    ) internal pure returns (uint256) {
        for (uint256 i = 0; i < data.length; ++i) {
            xorAt(w, pos, uint8(data[i]));
            ++pos;
            if (pos == rate) {
                keccakF(w);
                pos = 0;
            }
        }
        return pos;
    }

    function pad(Workspace memory w, uint256 rate, uint256 pos) internal pure {
        xorAt(w, pos, 0x1f);
        xorAt(w, rate - 1, 0x80);
        keccakF(w);
    }

    function squeezeIntoN(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory out,
        uint256 len
    ) internal pure returns (uint256 newPos) {
        require(len <= out.length, "squeeze length");
        newPos = pos;
        for (uint256 i = 0; i < len; ++i) {
            if (newPos == rate) {
                keccakF(w);
                newPos = 0;
            }
            out[i] = w.state[newPos];
            ++newPos;
        }
    }

    function squeezeInto(
        Workspace memory w,
        uint256 rate,
        uint256 pos,
        bytes memory out
    ) internal pure returns (uint256 newPos) {
        return squeezeIntoN(w, rate, pos, out, out.length);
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
        reset(w);
        uint256 rate = 168;
        uint256 pos = absorb(w, rate, 0, data);
        pad(w, rate, pos);
        (bytes memory out, ) = squeeze(w, rate, 0, outLen);
        return out;
    }

    function shake256(bytes memory data, uint256 outLen) internal pure returns (bytes memory) {
        Workspace memory w;
        reset(w);
        uint256 rate = 136;
        uint256 pos = absorb(w, rate, 0, data);
        pad(w, rate, pos);
        (bytes memory out, ) = squeeze(w, rate, 0, outLen);
        return out;
    }
}

/// @custom:solar-optimize size
contract MldsaCommon {
    bytes internal constant EMPTY = "";
    address internal constant LWE = address(0xb000000000000000000000000000000000000006);
    uint256 internal constant NO_HANDLE = 0xffffffff;
    uint256 internal constant OP_LOAD = 0xfffe;
    uint256 internal constant OP_READ = 0xffff;
    uint256 internal constant HEADER = 160;

    function writeWord(bytes memory out, uint256 at, uint256 value) internal pure {
        for (uint256 i = 0; i < 32; ++i) out[at + i] = 0;
        for (uint256 i = 0; i < 4; ++i) {
            out[at + 28 + i] = bytes1(uint8(value >> (8 * (3 - i))));
        }
    }

    function nativeCall(bytes memory request) internal returns (bytes memory) {
        (bool ok, bytes memory out) = LWE.call(request);
        require(ok, "lwe call");
        return out;
    }

    function nativeCallStatus(bytes memory request) internal returns (bool) {
        (bool ok, ) = LWE.call(request);
        return ok;
    }

    function readWord(bytes memory input, uint256 at) internal pure returns (uint256 value) {
        for (uint256 i = 0; i < 32; ++i) {
            value = (value << 8) | uint256(uint8(input[at + i]));
        }
    }

    function loadBytesN(
        bytes memory request,
        uint256 handle,
        uint256 offset,
        bytes memory data,
        uint256 len,
        bool secret
    ) internal {
        require(len <= data.length && request.length == HEADER + len, "load size");
        requestHeaderInto(request, OP_LOAD, handle, offset, len, secret ? 1 : 0, len);
        for (uint256 i = 0; i < len; ++i) request[HEADER + i] = data[i];
        require(nativeCallStatus(request), "lwe load");
    }

    function loadBytes(
        bytes memory request,
        uint256 handle,
        uint256 offset,
        bytes memory data,
        bool secret
    ) internal {
        loadBytesN(request, handle, offset, data, data.length, secret);
    }

    function requestInto(
        bytes memory out,
        uint256 op,
        uint256 a,
        uint256 b,
        uint256 c,
        uint256 flags,
        bytes memory payload
    ) internal pure {
        require(out.length == HEADER + payload.length, "request size");
        writeWord(out, 0, op);
        writeWord(out, 32, a);
        writeWord(out, 64, b);
        writeWord(out, 96, c);
        writeWord(out, 128, flags);
        for (uint256 i = 0; i < payload.length; ++i) out[HEADER + i] = payload[i];
    }

    function readChunkInto(bytes memory request, uint256 handle, uint256 offset, uint256 len)
        internal
        returns (bytes memory)
    {
        requestInto(request, OP_READ, handle, offset, len, 0, EMPTY);
        return nativeCall(request);
    }

    function coreCallFlagsInto(
        bytes memory request,
        uint256 op,
        uint256 a,
        uint256 b,
        uint256 outHandle,
        uint256 flags
    ) internal {
        requestInto(request, op, a, b, outHandle, flags, EMPTY);
        require(nativeCallStatus(request), "lwe core");
    }

    function coreCallResultInto(
        bytes memory request,
        uint256 op,
        uint256 a,
        uint256 b,
        uint256 outHandle,
        uint256 flags
    ) internal returns (bytes memory) {
        requestInto(request, op, a, b, outHandle, flags, EMPTY);
        return nativeCall(request);
    }

    function normPoly(bytes memory request, uint256 handle, uint256 mode)
        internal
        returns (bool)
    {
        bytes memory result = coreCallResultInto(request, 0, handle, NO_HANDLE, handle, mode);
        return result.length == 32 && readWord(result, 0) == 1;
    }

    function makeHintCount(
        bytes memory request,
        uint256 w0,
        uint256 high,
        uint256 outHandle
    ) internal returns (uint256) {
        bytes memory result = coreCallResultInto(request, 19, w0, high, outHandle, 1);
        require(result.length == 32, "hint count");
        return readWord(result, 0);
    }

    uint256 internal constant Q = 8380417;
    uint256 internal constant OP_PUBLISH = 0xfffc;
    uint256 internal constant S_A = 0;
    uint256 internal constant S_Y = 16384;
    uint256 internal constant S_Z = 20480;
    uint256 internal constant S_S1 = 24576;
    uint256 internal constant S_S2 = 28672;
    uint256 internal constant S_T0 = 32768;
    uint256 internal constant S_W1 = 36864;
    uint256 internal constant S_W0 = 40960;
    uint256 internal constant S_H = 45056;
    uint256 internal constant S_CP = 49152;
    uint256 internal constant S_SIG = 50176;
    uint256 internal constant S_SIG_BYTES = 2420;

    function writeLE32(bytes memory out, uint256 index, uint32 value) internal pure {
        uint256 at = index * 4;
        out[at] = bytes1(uint8(value));
        out[at + 1] = bytes1(uint8(value >> 8));
        out[at + 2] = bytes1(uint8(value >> 16));
        out[at + 3] = bytes1(uint8(value >> 24));
    }

    function readLE32(bytes memory input, uint256 index) internal pure returns (uint32) {
        uint256 at = index * 4;
        return uint32(uint8(input[at]))
            | (uint32(uint8(input[at + 1])) << 8)
            | (uint32(uint8(input[at + 2])) << 16)
            | (uint32(uint8(input[at + 3])) << 24);
    }

    function zeroPoly(bytes memory out) internal pure {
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
    ) internal pure {
        require(out.length == HEADER + payloadLen, "request size");
        writeWord(out, 0, op);
        writeWord(out, 32, a);
        writeWord(out, 64, b);
        writeWord(out, 96, c);
        writeWord(out, 128, flags);
    }

    function loadPoly(bytes memory request, uint256 handle, bytes memory poly, bool secret) internal {
        require(poly.length == 1024, "poly size");
        if (request.length == HEADER + 256) {
            for (uint256 offset = 0; offset < 1024; offset += 256) {
                requestHeaderInto(request, OP_LOAD, handle, offset, 256, secret ? 1 : 0, 256);
                for (uint256 j = 0; j < 256; ++j) request[HEADER + j] = poly[offset + j];
                require(nativeCallStatus(request), "lwe load");
            }
        } else {
            loadBytes(request, handle, 0, poly, secret);
        }
    }

    function hashPre(
        ShakeNative.Workspace memory w,
        bytes memory tr,
        bytes calldata pre,
        bytes memory out
    ) internal pure {
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorb(w, 136, 0, tr);
        pos = ShakeNative.absorbCalldata(w, 136, pos, pre);
        ShakeNative.pad(w, 136, pos);
        ShakeNative.squeezeInto(w, 136, 0, out);
    }

    function hashChallenge(
        ShakeNative.Workspace memory w,
        bytes memory mu,
        bytes memory packed,
        bytes memory out
    ) internal pure {
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorb(w, 136, 0, mu);
        pos = ShakeNative.absorb(w, 136, pos, packed);
        ShakeNative.pad(w, 136, pos);
        ShakeNative.squeezeInto(w, 136, 0, out);
    }

    function expandA(
        ShakeNative.Workspace memory w,
        bytes calldata rho,
        uint256 nonce,
        bytes memory poly,
        bytes memory block,
        bytes memory seed
    ) internal pure {
        require(rho.length == 32 && block.length == 168 && seed.length >= 34, "expand size");
        for (uint256 i = 0; i < 32; ++i) seed[i] = rho[i];
        seed[32] = bytes1(uint8(nonce));
        seed[33] = bytes1(uint8(nonce >> 8));
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorbN(w, 168, 0, seed, 34);
        ShakeNative.pad(w, 168, pos);
        uint256 ctr = 0;
        uint256 spongePos = 0;
        while (ctr < 256) {
            spongePos = ShakeNative.squeezeInto(w, 168, spongePos, block);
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

    function sampleInBall(
        ShakeNative.Workspace memory w,
        bytes memory c,
        bytes memory out,
        bytes memory block
    ) internal pure {
        require(c.length >= 32 && block.length >= 136, "ball size");
        zeroPoly(out);
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorbN(w, 136, 0, c, 32);
        ShakeNative.pad(w, 136, pos);
        pos = ShakeNative.squeezeIntoN(w, 136, 0, block, 136);
        uint64 signs = 0;
        for (uint256 i = 0; i < 8; ++i) {
            signs |= uint64(uint8(block[i])) << (8 * i);
        }
        uint256 bufPos = 8;
        for (uint256 i = 217; i < 256; ++i) {
            uint256 b;
            while (true) {
                if (bufPos >= 136) {
                    pos = ShakeNative.squeezeIntoN(w, 136, pos, block, 136);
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

    function writeEta(bytes memory out, uint256 index, uint32 t) internal pure {
        writeLE32(out, index, uint32(int32(2) - int32(t)));
    }

    function unpackEta(bytes calldata sk, uint256 base, bytes memory out) internal pure {
        for (uint256 i = 0; i < 32; ++i) {
            uint256 at = base + 3 * i;
            uint32 b0 = uint8(sk[at]);
            uint32 b1 = uint8(sk[at + 1]);
            uint32 b2 = uint8(sk[at + 2]);
            writeEta(out, 8 * i, b0 & 7);
            writeEta(out, 8 * i + 1, (b0 >> 3) & 7);
            writeEta(out, 8 * i + 2, ((b0 >> 6) | (b1 << 2)) & 7);
            writeEta(out, 8 * i + 3, (b1 >> 1) & 7);
            writeEta(out, 8 * i + 4, (b1 >> 4) & 7);
            writeEta(out, 8 * i + 5, ((b1 >> 7) | (b2 << 1)) & 7);
            writeEta(out, 8 * i + 6, (b2 >> 2) & 7);
            writeEta(out, 8 * i + 7, (b2 >> 5) & 7);
        }
    }

    function writeT0(bytes memory out, uint256 index, uint32 t) internal pure {
        writeLE32(out, index, uint32(int32(4096) - int32(t)));
    }

    function unpackT0(bytes calldata sk, uint256 base, bytes memory out) internal pure {
        for (uint256 i = 0; i < 32; ++i) {
            uint256 at = base + 13 * i;
            uint32 b0 = uint8(sk[at]);
            uint32 b1 = uint8(sk[at + 1]);
            uint32 b2 = uint8(sk[at + 2]);
            uint32 b3 = uint8(sk[at + 3]);
            uint32 b4 = uint8(sk[at + 4]);
            uint32 b5 = uint8(sk[at + 5]);
            uint32 b6 = uint8(sk[at + 6]);
            uint32 b7 = uint8(sk[at + 7]);
            uint32 b8 = uint8(sk[at + 8]);
            uint32 b9 = uint8(sk[at + 9]);
            uint32 b10 = uint8(sk[at + 10]);
            uint32 b11 = uint8(sk[at + 11]);
            uint32 b12 = uint8(sk[at + 12]);
            writeT0(out, 8 * i, (b0 | (b1 << 8)) & 0x1fff);
            writeT0(out, 8 * i + 1, ((b1 >> 5) | (b2 << 3) | (b3 << 11)) & 0x1fff);
            writeT0(out, 8 * i + 2, ((b3 >> 2) | (b4 << 6)) & 0x1fff);
            writeT0(out, 8 * i + 3, ((b4 >> 7) | (b5 << 1) | (b6 << 9)) & 0x1fff);
            writeT0(out, 8 * i + 4, ((b6 >> 4) | (b7 << 4) | (b8 << 12)) & 0x1fff);
            writeT0(out, 8 * i + 5, ((b8 >> 1) | (b9 << 7)) & 0x1fff);
            writeT0(out, 8 * i + 6, ((b9 >> 6) | (b10 << 2) | (b11 << 10)) & 0x1fff);
            writeT0(out, 8 * i + 7, ((b11 >> 3) | (b12 << 5)) & 0x1fff);
        }
    }

    function expandGamma1(
        ShakeNative.Workspace memory w,
        bytes memory rhoprime,
        uint256 nonce,
        bytes memory out,
        bytes memory seed
    ) internal pure {
        require(rhoprime.length == 64 && out.length == 1024 && seed.length >= 66, "gamma size");
        for (uint256 i = 0; i < 64; ++i) seed[i] = rhoprime[i];
        seed[64] = bytes1(uint8(nonce));
        seed[65] = bytes1(uint8(nonce >> 8));
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorbN(w, 136, 0, seed, 66);
        ShakeNative.pad(w, 136, pos);
        ShakeNative.squeezeIntoN(w, 136, 0, out, 576);
        for (uint256 i = 64; i > 0; --i) {
            uint256 group = i - 1;
            uint256 at = 9 * group;
            uint32 b0 = uint8(out[at]);
            uint32 b1 = uint8(out[at + 1]);
            uint32 b2 = uint8(out[at + 2]);
            uint32 b3 = uint8(out[at + 3]);
            uint32 b4 = uint8(out[at + 4]);
            uint32 b5 = uint8(out[at + 5]);
            uint32 b6 = uint8(out[at + 6]);
            uint32 b7 = uint8(out[at + 7]);
            uint32 b8 = uint8(out[at + 8]);
            uint32 t0 = (b0 | (b1 << 8) | (b2 << 16)) & 0x3ffff;
            uint32 t1 = ((b2 >> 2) | (b3 << 6) | (b4 << 14)) & 0x3ffff;
            uint32 t2 = ((b4 >> 4) | (b5 << 4) | (b6 << 12)) & 0x3ffff;
            uint32 t3 = ((b6 >> 6) | (b7 << 2) | (b8 << 10)) & 0x3ffff;
            writeLE32(out, 4 * group, uint32(int32(131072) - int32(t0)));
            writeLE32(out, 4 * group + 1, uint32(int32(131072) - int32(t1)));
            writeLE32(out, 4 * group + 2, uint32(int32(131072) - int32(t2)));
            writeLE32(out, 4 * group + 3, uint32(int32(131072) - int32(t3)));
        }
    }

    function hashRhoPrime(
        ShakeNative.Workspace memory w,
        bytes calldata key,
        bytes memory rnd,
        bytes memory mu,
        bytes memory out
    ) internal pure {
        require(key.length == 32 && rnd.length == 32 && mu.length == 64 && out.length == 64, "rho size");
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorbCalldata(w, 136, 0, key);
        pos = ShakeNative.absorb(w, 136, pos, rnd);
        pos = ShakeNative.absorb(w, 136, pos, mu);
        ShakeNative.pad(w, 136, pos);
        ShakeNative.squeezeInto(w, 136, 0, out);
    }

}

/// @custom:solar-optimize size
contract MldsaVerifier is MldsaCommon {
    uint256 internal constant A_HANDLE = 0;
    uint256 internal constant Z_HANDLE = 16384;
    uint256 internal constant T1_HANDLE = 20480;
    uint256 internal constant W1_HANDLE = 24576;
    uint256 internal constant CP_HANDLE = 28672;
    uint256 internal constant TEMP_HANDLE = 29696;
    uint256 internal constant PACK_HANDLE = 30720;

    function hash256Calldata(ShakeNative.Workspace memory w, bytes calldata data, bytes memory out)
        internal
        pure
    {
        ShakeNative.reset(w);
        uint256 pos = ShakeNative.absorbCalldata(w, 136, 0, data);
        ShakeNative.pad(w, 136, pos);
        ShakeNative.squeezeInto(w, 136, 0, out);
    }

    function unpackZCoeff(bytes memory out, uint256 index, uint32 t) internal pure returns (bool) {
        int32 v = int32(131072) - int32(t);
        int32 magnitude = v < 0 ? -v : v;
        if (magnitude >= 131072 - 78) return false;
        writeLE32(out, index, uint32(v));
        return true;
    }

    function unpackZ(bytes calldata sig, uint256 row, bytes memory out) internal pure returns (bool) {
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

    function unpackT1(bytes calldata pk, uint256 row, bytes memory out) internal pure {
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
        internal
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

    /// HashML-DSA-44 verification over raw `selector || pk || sig || M'`.
    function verify() external returns (bool) {
        bytes calldata data = msg.data;
        if (data.length <= 3736) return false;
        bytes calldata pk = data[4:1316];
        bytes calldata sig = data[1316:3736];
        bytes calldata pre = data[3736:];

        ShakeNative.Workspace memory w;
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

interface IChallenge {
    function attempt(bytes memory rhoprime, bytes memory mu, uint256 nonce) external returns (bool);
}

/// @custom:solar-optimize size
contract MldsaSigner is MldsaCommon {
    IChallenge internal constant CHALLENGER = IChallenge(address(0xb000000000000000000000000000000000000003));

    /// Deterministic HashML-DSA-44 signing over raw `selector || sk || M'`.
    /// The signature is staged in CoreArena and published for chunked READ.
    function sign() external returns (bool) {
        bytes calldata data = msg.data;
        if (data.length <= 2564) return false;
        bytes calldata sk = data[4:2564];
        bytes calldata pre = data[2564:];
        bytes calldata rho = sk[0:32];
        bytes calldata key = sk[32:64];

        ShakeNative.Workspace memory w;
        bytes memory poly = new bytes(1024);
        bytes memory block168 = new bytes(168);
        bytes memory block136 = new bytes(136);
        bytes memory seed66 = new bytes(66);
        bytes memory rnd = new bytes(32);
        bytes memory tr = new bytes(64);
        bytes memory rhoprime = new bytes(64);
        bytes memory header = new bytes(HEADER);
        bytes memory loadRequest = new bytes(HEADER + 1024);
        for (uint256 i = 0; i < 64; ++i) tr[i] = sk[64 + i];
        hashPre(w, tr, pre, tr);
        hashRhoPrime(w, key, rnd, tr, rhoprime);

        for (uint256 row = 0; row < 4; ++row) {
            unpackEta(sk, 128 + row * 96, poly);
            uint256 handle = S_S1 + row * 1024;
            loadPoly(loadRequest, handle, poly, true);
            coreCallFlagsInto(header, 4, handle, NO_HANDLE, handle, 0);
        }
        for (uint256 row = 0; row < 4; ++row) {
            unpackEta(sk, 512 + row * 96, poly);
            uint256 handle = S_S2 + row * 1024;
            loadPoly(loadRequest, handle, poly, true);
            coreCallFlagsInto(header, 4, handle, NO_HANDLE, handle, 0);
        }
        for (uint256 row = 0; row < 4; ++row) {
            unpackT0(sk, 896 + row * 416, poly);
            uint256 handle = S_T0 + row * 1024;
            loadPoly(loadRequest, handle, poly, true);
            coreCallFlagsInto(header, 4, handle, NO_HANDLE, handle, 0);
        }
        for (uint256 row = 0; row < 4; ++row) {
            for (uint256 col = 0; col < 4; ++col) {
                uint256 index = row * 4 + col;
                expandA(w, rho, (row << 8) + col, poly, block168, seed66);
                loadPoly(loadRequest, S_A + index * 1024, poly, false);
            }
        }

        uint256 nonce = 0;
        uint256 hints = 0;
        while (true) {
            if (CHALLENGER.attempt(rhoprime, tr, nonce)) {
                hints = 0;
                for (uint256 row = 0; row < 4; ++row) {
                    hints += makeHintCount(header, S_W0 + row * 1024, S_Z + row * 1024, S_H + row * 1024);
                }
                if (hints <= 80) {
                    coreCallFlagsInto(header, 21, S_W1, S_H, S_SIG, 4);
                    coreCallFlagsInto(header, OP_PUBLISH, S_SIG, 0, S_SIG_BYTES, 0);
                    return true;
                }
            }
            nonce += 4;
        }

    }
}

/// @custom:solar-optimize size
contract MldsaChallenge is MldsaCommon {
    function attempt(
        bytes calldata rhoprime,
        bytes calldata mu,
        uint256 nonce
    ) external returns (bool) {
        ShakeNative.Workspace memory w;
        bytes memory poly = new bytes(1024);
        bytes memory block136 = new bytes(136);
        bytes memory ctilde = new bytes(32);
        bytes memory header = new bytes(HEADER);
        bytes memory loadRequest = new bytes(HEADER + 256);
        bytes memory ctildeRequest = new bytes(HEADER + 32);

            for (uint256 row = 0; row < 4; ++row) {
                expandGamma1(w, rhoprime, nonce + row, poly, block136);
                uint256 y = S_Y + row * 1024;
                uint256 z = S_Z + row * 1024;
                loadPoly(loadRequest, y, poly, true);
                coreCallFlagsInto(header, 4, y, NO_HANDLE, z, 0);
            }
            coreCallFlagsInto(header, 12, S_A, S_Z, S_W1, 0);

            for (uint256 row = 0; row < 4; ++row) {
                uint256 w1 = S_W1 + row * 1024;
                uint256 high = S_Z + row * 1024;
                uint256 low = S_W0 + row * 1024;
                coreCallFlagsInto(header, 5, w1, NO_HANDLE, w1, 0);
                coreCallFlagsInto(header, 0, w1, NO_HANDLE, w1, 1);
                coreCallFlagsInto(header, 16, w1, low, high, 0);
                coreCallFlagsInto(header, 21, high, NO_HANDLE, S_W1 + row * 192, 1);
            }
            bytes memory packed = readChunkInto(header, S_W1, 0, 768);
            require(packed.length == 768, "packed");
            hashChallenge(w, mu, packed, ctilde);
            sampleInBall(w, ctilde, poly, block136);
            loadPoly(loadRequest, S_CP, poly, true);
            coreCallFlagsInto(header, 4, S_CP, NO_HANDLE, S_CP, 0);

            bool zOk = true;
            for (uint256 row = 0; row < 4; ++row) {
                uint256 z2 = S_W1 + row * 1024;
                coreCallFlagsInto(header, 6, S_CP, S_S1 + row * 1024, z2, 0);
                coreCallFlagsInto(header, 5, z2, NO_HANDLE, z2, 0);
                coreCallFlagsInto(header, 14, z2, S_Y + row * 1024, z2, 0);
                if (!normPoly(header, z2, 2)) {
                    zOk = false;
                    break;
                }
            }
            if (!zOk) {
                return false;
            }

            bool w0Ok = true;
            for (uint256 row = 0; row < 4; ++row) {
                uint256 h = S_H + row * 1024;
                uint256 low = S_W0 + row * 1024;
                coreCallFlagsInto(header, 6, S_CP, S_S2 + row * 1024, h, 0);
                coreCallFlagsInto(header, 5, h, NO_HANDLE, h, 0);
                coreCallFlagsInto(header, 14, low, h, low, 1);
                if (!normPoly(header, low, 3)) {
                    w0Ok = false;
                    break;
                }
            }
            if (!w0Ok) {
                return false;
            }

            bool hOk = true;
            for (uint256 row = 0; row < 4; ++row) {
                uint256 h = S_H + row * 1024;
                uint256 low = S_W0 + row * 1024;
                coreCallFlagsInto(header, 6, S_CP, S_T0 + row * 1024, h, 0);
                coreCallFlagsInto(header, 5, h, NO_HANDLE, h, 0);
                coreCallFlagsInto(header, 0, h, NO_HANDLE, h, 0);
                if (!normPoly(header, h, 4)) {
                    hOk = false;
                    break;
                }
                coreCallFlagsInto(header, 14, low, h, low, 2);
            }
            if (!hOk) {
                return false;
            }

            loadBytesN(ctildeRequest, S_SIG, 0, ctilde, 32, false);
            return true;
            }
}
