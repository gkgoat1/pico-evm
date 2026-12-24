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
| `digit_borrow_le` | every limb borrow is 0 or 1 |
| `subDigits_correct` | the whole-word loop: `value out + value zs.snd + c = value zs.fst + 256^n * borrow` |

Checked numerically against hand cases: `0x0100 - 0x0001 = 0x00FF` with final
borrow 0, and `0x0000 - 0x0001 = 0xFFFF` with borrow 1.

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

- Agreement with the extracted Rust `wrapping_sub` loop body
  (`evm_ref.wrapping_sub_loop.body`). The arithmetic foundation is now complete
  and gated: `u8_hcast_i16_val` (byte widening), `i16_to_u8_val` (narrowing),
  `i16_sub_val` (signed subtraction in bounds), `hcast_pair_inbounds` (two bytes
  always subtract in `I16`), and `digit_at` (`digit` stated directly over the
  extracted `U8` operands).

  What remains is the step lemma: given an in-bounds `diff`, the extracted branch
  (`diff < 0` → add 256 and borrow 1; else borrow 0) produces exactly `digit`'s
  byte and borrow. `IScalar.lt_equiv` (`x < y ↔ x.val < y.val`) is the bridge for
  the branch test. After that: the loop induction over `n`, then the `EvmSpec`
  SUB bridge and the `evm_binop` composition.

  Both branches of that lemma are now proved as `limb_borrow` and
  `limb_noBorrow` (each returns `∃ d c, c.val = digit.2 ∧ d.bv = digit.1` from a
  `diff` with `diff.val = a - b - bw`). Together with `i16_sub_val`,
  `hcast_pair_inbounds`, `i16_add_val`, `u8_narrow_eq` and `digit_at`, the
  extracted limb's arithmetic is fully characterised.

  **Remaining blocker — assembling these into the body step.** Confirmed findings,
  so the next attempt does not repeat them:

  - `hnext := next_sub n (by omega)` must be unfolded with
    `unfold PicoEvm.AddReference.next at hnext` before it rewrites anything. The
    body spells the iterator step with full namespace paths, so the plain `next`
    abbreviation does not match it syntactically. After unfolding, `hnext` *does*
    rewrite (confirmed).
  - `set ai := a.val[i.val]'ha` (not `let`) is required; `let` makes the proof
    term ill-typed later. With `set`, `hi5`/`hdiff` from `i16_sub_val` go through.
  - Index bounds must be *named* hypotheses (`haLen : a.val.length = 32 :=
    a.property` then `have ha : … := by omega`). `have h := a.property; omega`
    inside a term fails.
  - `hcast_pair_inbounds` and `digit_at` compose cleanly once the above hold.
  - `chain_eq` (the inner six-step chain) is proved and axiom-gated.

  The step does **not** reduce after `rw [body]` + `simp only [hnext, Bind.bind,
  Option.bind]`: the residual `match` on the joined option stays opaque, and
  `dsimp only` reports "made no progress". `AddReference` never hits this because
  its body delegates to the helper `evm_ref.add_digit`, so one hypothesis (`hd`)
  discharges the entire inner computation. SUB's body is **inline**, so the
  equivalent needs the whole `i1 … i7` chain reduced in place.

  Next thing to try: state the inner chain as its own lemma over the five
  extracted steps (`index_usize a`, `hcast`, `index_usize b`, `hcast`, `sub`,
  `sub`), prove `… = ok diff` once, then `rw` that single equation into the body
  — giving SUB the same single-hypothesis shape ADD gets from its helper.

  **Update:** `chain_eq` is now proved, but the `simp only [chain_eq ...]` still
  fails with "made no progress" because the goal's `iter1` is
  `reverseTo (n.wrapping_sub 1#usize)` and the chain lemma's `i` is a free
  variable that `simp` cannot unify with that compound term. The fix is to
  instantiate the lemma explicitly with `i := n.wrapping_sub 1#usize` (or to use
  `rw [chain_eq ...]` with the full argument list), not to rely on `simp`'s
  higher-order unification. The subsequent `rw [ite_eq_left hneg]` and
  `simp only [bind_ok]` then need the goal to be in the exact branch form.

- The `(i+1).wrapping_sub 1 = i` iterator identity is **not** needed and should
  not be attempted: `AddReference.loop_correct` parameterizes on `n` and uses the
  already-proven `next_val`, which is the shape to copy.

## Verification

```text
EvmRef: 1871 jobs
MpcRef: 1858 jobs
```

Axioms: `propext` (and `Quot.sound` for `digit_correct`).