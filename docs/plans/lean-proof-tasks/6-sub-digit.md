# Task: the SUB arithmetic projection

## Why

`evm_u256_sub` is implemented in `arith.S` and extracted from Rust
(`evm_ref.wrapping_sub`), but unlike ADD and MUL it had no Thumb-side model at
all. Plan decision 4 requires `evm-ref` to cover the implemented opcodes, and
SUB is the next one after ADD/MUL.

## Firmware (`arith.S`)

```asm
FN evm_u256_sub
    @ r0 dst, r1 a, r2 b -> r0 borrow. Wrapping. dst may alias.
    PRO
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #31
    movs r3, #0
1:  ldrb r0, [r5, r7]     @ a[i]
    ldrb r1, [r6, r7]     @ b[i]
    adds r1, r1, r3       @ b[i] + borrow
    cmp r0, r1
    blo 3f                @ a[i] < b[i]+borrow: borrow out
    subs r0, r0, r1
    movs r3, #0
    b 4f
3:  movs r2, #1
    lsls r2, r2, #8
    adds r0, r0, r2       @ a[i] + 256
    subs r0, r0, r1
    movs r3, #1
4:  movs r2, #0xff
    ands r0, r2
    strb r0, [r4, r7]
```

Bytes are visited 31→0 (big-endian) with a borrow in `r3`. The `blo` branch adds
256 before subtracting, so `r0` before the mask is always a nonnegative `Nat`;
the mask reduces it mod 256 and the branch condition is the outgoing borrow.

## Delivered

`EvmRef/Verification/ThumbSub.lean`, axiom-gated:

| Theorem | Content |
| --- | --- |
| `digit_parts` | the stored byte is the masked value; the borrow is the `cmp`/`blo` test |
| `digit_correct` | `byte + b + borrow = a + 256 * borrow'` — the limb fact a multi-limb induction needs |

`preMask a b borrow = a + 256 - b - borrow` is the exact `Nat` the branch
produces, which keeps both proofs definitional rather than case-heavy.

Also added a `check_block` source anchor for the whole `evm_u256_sub` body in
`scripts/check-thumb-stop.sh`, against `arith.S`. Verified by mutating the mask
constant: the check fails (exit 1) and passes again when restored.

## Fixes made while proving

- The first `digit` definition tested `d < 0` on a `Nat`, which is never true —
  the borrow branch was unreachable and the theorem was about the wrong
  function. Replaced with an explicit `if a.toNat < b.toNat + borrow`.
- `partial` is a reserved keyword in Lean 4 and cannot be a definition name
  (same trap as the earlier MUL work). Renamed to `preMask`.
- `check_block` takes the source file as its fourth argument, defaulting to
  `evm.S`; the SUB anchor is in `arith.S` and needed that argument explicitly.

## Not proven

- Agreement with the extracted Rust `wrapping_sub` loop. The extracted body
  (`evm_ref.wrapping_sub_loop.body`) uses an i16 temporary and a different
  branch shape; that bridge is the next obligation, mirroring
  `AddReference.extracted_digit_agrees`.
- The EVM model bridge (`EvmSpec` SUB) and the `evm_binop` handler composition.
- The multi-limb loop over 32 bytes; only the single-limb contract is here.

## Verification

```text
EvmRef: 1871 jobs
MpcRef: 1858 jobs
```

Axioms: `propext` (and `Quot.sound` for `digit_correct`).