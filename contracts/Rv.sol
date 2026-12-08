// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface Proto {
    function beaverAnd(address pipe, uint256 session, uint256 x, uint256 y, uint256 a, uint256 b, uint256 c)
        external
        returns (uint256);
    function openWord(address pipe, uint256 session, uint256 mine) external returns (uint256);
    function xorShare(uint256 x, uint256 y) external pure returns (uint256);
    function scan(uint256 w0, uint256 w1, uint256 w2, uint256 w3, uint256 index, uint256 payload)
        external
        pure
        returns (uint256 word, uint256 touched);
}

/// RV32IM step on device shares. Arithmetic calls `Proto` once per Beaver triple.
///
/// `begin` decodes one instruction. XOR, shifts, and other public immediates
/// finish immediately. Secret add, subtract, compare, multiply, and divide
/// return `done = 0` and wait for `feed`. Each `feed` consumes one triple.
/// The running sum, carry, and bit index stay in this contract between calls.
///
/// Jump targets, including conditional branches, are opened on the pipe. `slt`
/// returns a share and does not open it. Every secret op always runs all 32
/// bits; nothing returns early on a secret value.
contract Rv {
    uint256 constant L32 = 0xffffffff;
    uint256 constant K_ADD = 1;
    uint256 constant K_SUB = 2;
    uint256 constant K_SLT = 3;
    uint256 constant K_SLTS = 4;
    uint256 constant K_AND = 5;
    uint256 constant K_OR = 6;
    uint256 constant K_MUL = 7;
    uint256 constant K_DIVU = 8;
    uint256 constant K_REMU = 9;
    uint256 constant K_BR = 10;
    uint256 constant K_DIVS = 11;
    uint256 constant K_REMS = 12;

    uint256 active;
    uint256 kind;
    uint256 regPc;
    uint256 nextPc;
    uint256 rdIx;
    uint256 regX;
    uint256 regY;
    uint256 acc;
    uint256 cin;
    uint256 idx;
    uint256 phase;
    uint256 bit;
    uint256 term;
    uint256 aux;
    uint256 aux2;
    uint256 flag;
    uint256 imm;
    uint256 orig;
    uint256 signX;
    uint256 signY;
    uint256 zeroF;
    uint256 hold;
    uint256 ram0;
    uint256 ram1;
    uint256 ram2;
    uint256 ram3;

    /// Decode `insn` at `pc`. `rs1` and `rs2` are device shares.
    /// Returns `(rd, newPc, done)`. `done = 0` means call `feed` with a triple.
    function begin(
        address proto,
        address pipe,
        uint256 session,
        uint256 pc,
        uint256 insn,
        uint256 rs1,
        uint256 rs2
    ) external returns (uint256 rd, uint256 newPc, uint256 done) {
        require(active == 0);
        regPc = pc & L32;
        nextPc = add32(regPc, 4);
        rdIx = (insn >> 7) & 31;
        uint256 op = insn & 0x7f;
        if (op == 0x13) return immOp(proto, pipe, session, insn, rs1);
        if (op == 0x33) return regOp(proto, insn, rs1, rs2);
        if (op == 0x37) return finish(insn & 0xfffff000, nextPc);
        if (op == 0x17) return finish(add32(regPc, insn & 0xfffff000), nextPc);
        if (op == 0x6f) return jal(proto, pipe, session, insn);
        if (op == 0x67) return jalr(proto, pipe, session, insn, rs1);
        if (op == 0x63) return branch(proto, pipe, session, insn, rs1, rs2);
        if (op == 0x03) return loadWord(proto, pipe, session, insn, rs1);
        if (op == 0x23) return storeWord(proto, pipe, session, insn, rs1, rs2);
        revert();
    }

    /// One Beaver triple for the instruction `begin` left open.
    function feed(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        external
        returns (uint256 rd, uint256 newPc, uint256 done)
    {
        require(active == 1);
        if (kind == K_AND || kind == K_OR) return logicFeed(proto, pipe, session, a, b, c);
        if (kind == K_MUL) return mulFeed(proto, pipe, session, a, b, c);
        if (kind == K_DIVU || kind == K_REMU || kind == K_DIVS || kind == K_REMS) {
            return divFeed(proto, pipe, session, a, b, c);
        }
        return rippleFeed(proto, pipe, session, a, b, c);
    }

    function regOp(address proto, uint256 insn, uint256 rs1, uint256 rs2)
        internal
        returns (uint256, uint256, uint256)
    {
        uint256 f3 = (insn >> 12) & 7;
        uint256 f7 = (insn >> 25) & 0x7f;
        regX = rs1 & L32;
        regY = rs2 & L32;
        if (f7 == 0x01) {
            if (f3 == 0) return arm(K_MUL);
            if (f3 == 5) return armDiv(K_DIVU);
            if (f3 == 7) return armDiv(K_REMU);
            // Signed DIV/REM: absolute values, the unsigned loop, then restore
            // signs. 165 triples around the 1088-triple restoring loop.
            if (f3 == 4) return armDivS(K_DIVS);
            if (f3 == 6) return armDivS(K_REMS);
            revert();
        }
        if (f3 == 0 && f7 == 0) return arm(K_ADD);
        if (f3 == 0 && f7 == 0x20) return arm(K_SUB);
        if (f3 == 2 && f7 == 0) return armSigned(K_SLTS);
        if (f3 == 3 && f7 == 0) return arm(K_SLT);
        if (f3 == 4 && f7 == 0) return xorNow(proto, rs1, rs2);
        if (f3 == 6 && f7 == 0) return arm(K_OR);
        if (f3 == 7 && f7 == 0) return arm(K_AND);
        revert();
    }

    function immOp(address proto, address pipe, uint256 session, uint256 insn, uint256 rs1)
        internal
        returns (uint256, uint256, uint256)
    {
        uint256 f3 = (insn >> 12) & 7;
        uint256 f7 = (insn >> 25) & 0x7f;
        uint256 simm = immI(insn);
        uint256 sh = (insn >> 20) & 31;
        regX = rs1 & L32;
        if (f3 == 0) {
            regY = simm;
            return arm(K_ADD);
        }
        if (f3 == 2) {
            regY = simm;
            return armSigned(K_SLTS);
        }
        if (f3 == 3) {
            regY = simm;
            return arm(K_SLT);
        }
        if (f3 == 4) return finish(regX ^ simm, nextPc);
        if (f3 == 6) return finish(regX ^ simm ^ (regX & simm), nextPc);
        if (f3 == 7) return finish(regX & simm, nextPc);
        if (f3 == 1 && f7 == 0) return finish(shl(regX, sh), nextPc);
        if (f3 == 5 && f7 == 0) return finish(shr(regX, sh), nextPc);
        if (f3 == 5 && f7 == 0x20) return finish(sra(regX, sh), nextPc);
        revert();
    }

    function xorNow(address proto, uint256 rs1, uint256 rs2) internal returns (uint256, uint256, uint256) {
        return finish(Proto(proto).xorShare(rs1, rs2), nextPc);
    }

    function jal(address proto, address pipe, uint256 session, uint256 insn)
        internal
        returns (uint256, uint256, uint256)
    {
        uint256 target = add32(regPc, immJ(insn));
        target = Proto(proto).openWord(pipe, session, target) & L32;
        return finish(nextPc, target);
    }

    function jalr(address proto, address pipe, uint256 session, uint256 insn, uint256 rs1)
        internal
        returns (uint256, uint256, uint256)
    {
        require(((insn >> 12) & 7) == 0);
        uint256 base = Proto(proto).openWord(pipe, session, rs1) & L32;
        uint256 target = add32(base, immI(insn)) & 0xfffffffe;
        target = Proto(proto).openWord(pipe, session, target) & L32;
        return finish(nextPc, target);
    }

    function branch(
        address proto,
        address pipe,
        uint256 session,
        uint256 insn,
        uint256 rs1,
        uint256 rs2
    ) internal returns (uint256, uint256, uint256) {
        uint256 f3 = (insn >> 12) & 7;
        imm = immB(insn);
        if (f3 == 0 || f3 == 1) {
            uint256 diff = Proto(proto).openWord(pipe, session, (rs1 ^ rs2) & L32);
            uint256 eq = diff == 0 ? 1 : 0;
            uint256 take = f3 == 0 ? eq : (1 - eq);
            return finish(0, openTarget(proto, pipe, session, take));
        }
        require(f3 >= 4 && f3 <= 7);
        regX = rs1 & L32;
        regY = rs2 & L32;
        flag = f3;
        if (f3 == 4 || f3 == 5) {
            regX ^= 0x80000000;
            regY ^= 0x80000000;
        }
        return arm(K_BR);
    }

    function arm(uint256 k) internal returns (uint256, uint256, uint256) {
        kind = k;
        active = 1;
        acc = 0;
        cin = (k == K_SUB || k == K_SLT || k == K_SLTS || k == K_BR) ? 1 : 0;
        bit = 0;
        idx = 0;
        phase = 0;
        term = 0;
        aux = 0;
        aux2 = 0;
        return (0, nextPc, 0);
    }

    function armSigned(uint256 k) internal returns (uint256, uint256, uint256) {
        regX ^= 0x80000000;
        regY ^= 0x80000000;
        return arm(k);
    }

    function armDiv(uint256 k) internal returns (uint256, uint256, uint256) {
        kind = k;
        active = 1;
        acc = 0;
        cin = 0;
        bit = 0;
        idx = 31;
        phase = 0;
        term = 0;
        aux = 0;
        aux2 = 0;
        flag = 0;
        return (0, nextPc, 0);
    }

    function armDivS(uint256 k) internal returns (uint256, uint256, uint256) {
        kind = k;
        active = 1;
        orig = regX;
        signX = (regX >> 31) & 1;
        signY = (regY >> 31) & 1;
        phase = 20;
        acc = 0;
        cin = 0;
        bit = 0;
        idx = 0;
        term = 0;
        aux = 0;
        aux2 = 0;
        flag = 0;
        zeroF = 0;
        hold = 0;
        return (0, nextPc, 0);
    }

    function logicFeed(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        internal
        returns (uint256, uint256, uint256)
    {
        uint256 both = Proto(proto).beaverAnd(pipe, session, regX, regY, a, b, c) & L32;
        uint256 value = kind == K_OR ? (regX ^ regY ^ both) : both;
        return finish(value, nextPc);
    }

    function rippleFeed(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        internal
        returns (uint256, uint256, uint256)
    {
        uint256 i = bit;
        uint256 xb = (regX >> i) & 1;
        uint256 yb = (regY >> i) & 1;
        if (kind != K_ADD) yb ^= 1;
        (uint256 sumBit, uint256 cout) = andBit(proto, pipe, session, xb, yb, cin, a, b, c);
        acc = acc | (sumBit << i);
        cin = cout;
        bit = i + 1;
        if (bit < 32) return (0, nextPc, 0);
        if (kind == K_BR) return closeBranch(proto, pipe, session);
        uint256 value = (kind == K_SLT || kind == K_SLTS) ? (cin ^ 1) : acc;
        return finish(value, nextPc);
    }

    function mulFeed(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        internal
        returns (uint256, uint256, uint256)
    {
        if (phase == 0) {
            uint256 yb = (regY >> idx) & 1;
            uint256 mask = yb * L32;
            uint256 shifted = shl(regX, idx);
            term = Proto(proto).beaverAnd(pipe, session, shifted, mask, a, b, c) & L32;
            phase = 1;
            bit = 0;
            cin = 0;
            aux = 0;
            return (0, nextPc, 0);
        }
        uint256 xb = (acc >> bit) & 1;
        uint256 yb2 = (term >> bit) & 1;
        (uint256 sumBit, uint256 cout) = andBit(proto, pipe, session, xb, yb2, cin, a, b, c);
        aux = aux | (sumBit << bit);
        cin = cout;
        bit += 1;
        if (bit < 32) return (0, nextPc, 0);
        acc = aux & L32;
        idx += 1;
        if (idx == 32) return finish(acc, nextPc);
        phase = 0;
        return (0, nextPc, 0);
    }

    function divFeed(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        internal
        returns (uint256, uint256, uint256)
    {
        if (phase >= 20) return signedFeed(proto, pipe, session, a, b, c);
        if (phase == 0) {
            uint256 rem = aux;
            flag = (rem >> 31) & 1;
            term = (shl(rem, 1) | ((regX >> idx) & 1)) & L32;
            acc = 0;
            cin = 1;
            bit = 0;
            phase = 1;
        }
        if (phase == 1) {
            uint256 xb = (term >> bit) & 1;
            uint256 yb = ((regY >> bit) & 1) ^ 1;
            (uint256 sumBit, uint256 cout) = andBit(proto, pipe, session, xb, yb, cin, a, b, c);
            acc = acc | (sumBit << bit);
            cin = cout;
            bit += 1;
            if (bit < 32) return (0, nextPc, 0);
            phase = 2;
            return (0, nextPc, 0);
        }
        if (phase == 2) {
            uint256 both = Proto(proto).beaverAnd(pipe, session, flag, cin, a, b, c) & 1;
            flag = (flag ^ cin ^ both) & 1;
            phase = 3;
            return (0, nextPc, 0);
        }
        uint256 ge = flag;
        uint256 spread = ge * L32;
        uint256 picked = Proto(proto).beaverAnd(pipe, session, (term ^ acc) & L32, spread, a, b, c) & L32;
        aux = (term ^ picked) & L32;
        aux2 = (aux2 | (ge << idx)) & L32;
        if (idx == 0) {
            if (kind == K_DIVS || kind == K_REMS) {
                hold = aux2;
                term = (~aux2) & L32;
                acc = 0;
                cin = 1;
                bit = 0;
                phase = 61;
                return (0, nextPc, 0);
            }
            uint256 value = kind == K_REMU ? aux : aux2;
            return finish(value, nextPc);
        }
        idx -= 1;
        phase = 0;
        return (0, nextPc, 0);
    }

    function closeBranch(address proto, address pipe, uint256 session)
        internal
        returns (uint256, uint256, uint256)
    {
        uint256 lt = cin ^ 1;
        uint256 pred = (flag == 5 || flag == 7) ? (lt ^ 1) : lt;
        uint256 opened = Proto(proto).openWord(pipe, session, pred) & 1;
        uint256 target = openTarget(proto, pipe, session, opened);
        rdIx = 0;
        return finish(0, target);
    }

    function openTarget(address proto, address pipe, uint256 session, uint256 take)
        internal
        returns (uint256)
    {
        uint256 target = take == 1 ? add32(regPc, imm) : nextPc;
        return Proto(proto).openWord(pipe, session, target) & L32;
    }

    function andBit(
        address proto,
        address pipe,
        uint256 session,
        uint256 xb,
        uint256 yb,
        uint256 carry,
        uint256 a,
        uint256 b,
        uint256 c
    ) internal returns (uint256 sumBit, uint256 cout) {
        uint256 anded = Proto(proto).beaverAnd(pipe, session, xb ^ carry, yb ^ carry, a, b, c) & 1;
        sumBit = (xb ^ yb ^ carry) & 1;
        cout = (anded ^ carry) & 1;
    }

    function finish(uint256 value, uint256 npc) internal returns (uint256, uint256, uint256) {
        uint256 r = rdIx == 0 ? 0 : (value & L32);
        active = 0;
        kind = 0;
        acc = 0;
        cin = 0;
        regX = 0;
        regY = 0;
        term = 0;
        aux = 0;
        aux2 = 0;
        return (r, npc & L32, 1);
    }

    function add32(uint256 a, uint256 b) internal pure returns (uint256) {
        return (a + b) & L32;
    }

    function shl(uint256 x, uint256 n) internal pure returns (uint256) {
        if (n == 0) return x & L32;
        return (x << n) & L32;
    }

    function shr(uint256 x, uint256 n) internal pure returns (uint256) {
        if (n == 0) return x & L32;
        return (x & L32) >> n;
    }

    function sra(uint256 x, uint256 n) internal pure returns (uint256) {
        uint256 v = x & L32;
        if (n == 0) return v;
        uint256 sign = (v >> 31) & 1;
        uint256 fill = (((uint256(1) << n) - 1) << (32 - n)) * sign;
        return (v >> n) | fill;
    }

    function immI(uint256 insn) internal pure returns (uint256) {
        uint256 v = (insn >> 20) & 0xfff;
        if ((v & 0x800) != 0) v |= 0xfffff000;
        return v & L32;
    }

    function immB(uint256 insn) internal pure returns (uint256) {
        uint256 v = ((insn & 0x80000000) >> 19) | ((insn & 0x80) << 4) | ((insn >> 20) & 0x7e0) | ((insn >> 7) & 0x1e);
        if ((v & 0x1000) != 0) v |= 0xffffe000;
        return v & L32;
    }

    function immJ(uint256 insn) internal pure returns (uint256) {
        uint256 v = ((insn & 0x80000000) >> 11) | (insn & 0xff000) | ((insn >> 9) & 0x800) | ((insn >> 20) & 0x7fe);
        if ((v & 0x100000) != 0) v |= 0xffe00000;
        return v & L32;
    }

    function immS(uint256 insn) internal pure returns (uint256) {
        uint256 v = ((insn >> 7) & 0x1f) | (((insn >> 25) & 0x7f) << 5);
        if ((v & 0x800) != 0) v |= 0xfffff000;
        return v & L32;
    }

    /// Public base only. A nonzero server share makes the opened word differ
    /// from this party's share, and that address is refused.
    function pubIndex(address proto, address pipe, uint256 session, uint256 base, uint256 disp)
        internal
        returns (uint256)
    {
        uint256 opened = Proto(proto).openWord(pipe, session, base);
        if (opened != base) revert();
        return add32(opened, disp) & 3;
    }

    function touch(address proto, uint256 index, uint256 payload) internal returns (uint256 word) {
        uint256 seen;
        (word, seen) = Proto(proto).scan(ram0, ram1, ram2, ram3, index, payload);
        require(seen == 4);
        if (index == 0) ram0 = word;
        else if (index == 1) ram1 = word;
        else if (index == 2) ram2 = word;
        else ram3 = word;
    }

    function loadWord(address proto, address pipe, uint256 session, uint256 insn, uint256 rs1)
        internal
        returns (uint256, uint256, uint256)
    {
        if (((insn >> 12) & 7) != 2) revert();
        uint256 index = pubIndex(proto, pipe, session, rs1, immI(insn));
        return finish(touch(proto, index, 0), nextPc);
    }

    function storeWord(
        address proto,
        address pipe,
        uint256 session,
        uint256 insn,
        uint256 rs1,
        uint256 rs2
    ) internal returns (uint256, uint256, uint256) {
        if (((insn >> 12) & 7) != 2) revert();
        rdIx = 0;
        uint256 index = pubIndex(proto, pipe, session, rs1, immS(insn));
        touch(proto, index, rs2 & L32);
        return finish(0, nextPc);
    }

    /// One ripple bit of `~v + 1`. `term` is the inverted device share.
    function negBit(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        internal
        returns (bool more)
    {
        uint256 xb = (term >> bit) & 1;
        (uint256 sumBit, uint256 cout) = andBit(proto, pipe, session, xb, 0, cin, a, b, c);
        acc = (acc | (sumBit << bit)) & L32;
        cin = cout;
        bit += 1;
        more = bit < 32;
    }

    function pick(address proto, address pipe, uint256 session, uint256 keep, uint256 sel, uint256 a, uint256 b, uint256 c)
        internal
        returns (uint256)
    {
        uint256 spread = sel * L32;
        uint256 picked = Proto(proto).beaverAnd(pipe, session, (keep ^ acc) & L32, spread, a, b, c) & L32;
        return (keep ^ picked) & L32;
    }

    function signedFeed(address proto, address pipe, uint256 session, uint256 a, uint256 b, uint256 c)
        internal
        returns (uint256, uint256, uint256)
    {
        if (phase == 20 || phase == 30) {
            uint256 v = phase == 20 ? regX : regY;
            term = (~v) & L32;
            acc = 0;
            cin = 1;
            bit = 0;
            phase += 1;
        }
        if (phase == 21 || phase == 31) {
            if (negBit(proto, pipe, session, a, b, c)) return (0, nextPc, 0);
            phase += 1;
            return (0, nextPc, 0);
        }
        if (phase == 22) {
            regX = pick(proto, pipe, session, regX, signX, a, b, c);
            phase = 30;
            return (0, nextPc, 0);
        }
        if (phase == 32) {
            regY = pick(proto, pipe, session, regY, signY, a, b, c);
            acc = regY & 1;
            bit = 1;
            phase = 40;
            return (0, nextPc, 0);
        }
        if (phase == 40) {
            uint256 yb = (regY >> bit) & 1;
            uint256 anded = Proto(proto).beaverAnd(pipe, session, acc, yb, a, b, c) & 1;
            acc = (acc ^ yb ^ anded) & 1;
            bit += 1;
            if (bit < 32) return (0, nextPc, 0);
            zeroF = (acc ^ 1) & 1;
            phase = 0;
            idx = 31;
            aux = 0;
            aux2 = 0;
            flag = 0;
            return (0, nextPc, 0);
        }
        if (phase == 61 || phase == 71) {
            if (negBit(proto, pipe, session, a, b, c)) return (0, nextPc, 0);
            phase += 1;
            return (0, nextPc, 0);
        }
        if (phase == 62) {
            aux2 = pick(proto, pipe, session, hold, signX ^ signY, a, b, c);
            hold = aux;
            term = (~aux) & L32;
            acc = 0;
            cin = 1;
            bit = 0;
            phase = 71;
            return (0, nextPc, 0);
        }
        if (phase == 72) {
            aux = pick(proto, pipe, session, hold, signX, a, b, c);
            phase = 80;
            return (0, nextPc, 0);
        }
        if (phase == 80) {
            acc = L32;
            aux2 = pick(proto, pipe, session, aux2, zeroF, a, b, c);
            phase = 81;
            return (0, nextPc, 0);
        }
        acc = orig;
        aux = pick(proto, pipe, session, aux, zeroF, a, b, c);
        uint256 value = kind == K_REMS ? aux : aux2;
        return finish(value, nextPc);
    }
}
