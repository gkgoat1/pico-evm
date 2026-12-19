module

public import EvmRef.Verification.AddReference

/-!
# The SUB arithmetic projection

`evm_u256_sub` in `arith.S` walks bytes 31→0 with a borrow in `r3`:

```asm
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

The `blo` branch adds 256 before subtracting, so `r0` before the mask always
holds a nonnegative `Nat`; the mask then reduces it mod 256 and the branch
condition is the outgoing borrow. The extracted Rust `wrapping_sub` computes the
same thing with an i16 temporary.

Scope: this module covers the Thumb-side digit arithmetic only. Agreement with
the extracted Rust loop, the EVM model bridge, and the `evm_binop` handler
composition are separate obligations.
-/

@[expose] public section

namespace PicoEvm.ThumbSub

/-- The value `r0` holds after the branch and before the mask. Exact in `Nat`
because both paths stay nonnegative once `b < 256` and `borrow ≤ 1`. -/
def preMask (a b : BitVec 8) (borrow : Nat) : Nat := a.toNat + 256 - b.toNat - borrow

/-- Arithmetic projection of one SUB limb: the stored byte and the outgoing
borrow. The borrow is the `cmp`/`blo` condition, i.e. `a[i] < b[i] + borrow`. -/
def digit (a b : BitVec 8) (borrow : Nat) : BitVec 8 × Nat :=
  (BitVec.ofNat 8 (preMask a b borrow), if a.toNat < b.toNat + borrow then 1 else 0)

/-- The stored byte is the masked value, and the borrow is the branch test. -/
theorem digit_parts (a b : BitVec 8) (borrow : Nat) (_ : borrow ≤ 1) :
    (digit a b borrow).1.toNat = (a.toNat + 256 - b.toNat - borrow) % 256 ∧
    (digit a b borrow).2 = if a.toNat < b.toNat + borrow then 1 else 0 := by
  refine ⟨?_, rfl⟩
  simp only [digit, preMask, BitVec.toNat_ofNat]

/-- Exact reconstruction: the stored byte plus the subtrahend and borrow equals
the minuend plus 256 times the outgoing borrow. This is the limb-level fact a
multi-limb induction needs. -/
theorem digit_correct (a b : BitVec 8) (borrow : Nat) (hb : borrow ≤ 1) :
    (digit a b borrow).1.toNat + b.toNat + borrow =
      a.toNat + 256 * (digit a b borrow).2 := by
  have ha : a.toNat < 256 := a.isLt
  have hb' : b.toNat < 256 := b.isLt
  obtain ⟨hlo, hhi⟩ := digit_parts a b borrow hb
  rw [hlo, hhi]
  by_cases h : a.toNat < b.toNat + borrow
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

end PicoEvm.ThumbSub