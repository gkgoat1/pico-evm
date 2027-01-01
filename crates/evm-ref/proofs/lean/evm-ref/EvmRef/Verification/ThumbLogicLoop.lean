import EvmRef.Verification.ThumbByteLoop

/-!
# The native `evm_u256_and` / `or` / `xor` helper loops

`LOGIC op` at `arith.S:255` is a `PRO`/`EPI` leaf: for each byte index `i`
below 32 it loads `a = src1[i]`, `b = src2[i]`, computes `op a b`, stores it at
`dst[i]`, and increments. The loop body does not wrap because the index stays
below 32. This module states the loop's byte-memory contract pointwise for an
arbitrary byte function `op`, mirroring `ThumbByteLoop.copy`.
-/

namespace PicoEvm.ThumbLogicLoop

open PicoEvm.ThumbByteLoop (Memory store)

/-- Body of `LOGIC op`: destination, two sources, and remaining count. Each load
reads the current memory, so both source ranges must not overlap the
destination range ahead of the read frontier (disjoint, or identical). -/
def logicLoop (op : BitVec 8 → BitVec 8 → BitVec 8) (mem : Memory)
    (dst src1 src2 : Nat) : Nat → Memory
  | 0 => mem
  | n + 1 => logicLoop op (store mem dst (op (mem src1) (mem src2)))
      (dst + 1) (src1 + 1) (src2 + 1) n

/-- Exactly the destination range is transformed bytewise; everything else
keeps its old value. -/
theorem logic_at (op : BitVec 8 → BitVec 8 → BitVec 8) (mem : Memory)
    (dst src1 src2 n i : Nat)
    (hsep1 : dst + n ≤ src1 ∨ src1 + n ≤ dst ∨ dst = src1)
    (hsep2 : dst + n ≤ src2 ∨ src2 + n ≤ dst ∨ dst = src2) :
    logicLoop op mem dst src1 src2 n i =
      if dst ≤ i ∧ i < dst + n then
        op (mem (src1 + (i - dst))) (mem (src2 + (i - dst)))
      else mem i := by
  induction n generalizing mem dst src1 src2 with
  | zero =>
    simp only [logicLoop, ite_eq_right (by omega : ¬ (dst ≤ i ∧ i < dst + 0))]
  | succ n ih =>
    simp only [logicLoop]
    rw [ih _ _ _ _ (by rcases hsep1 with h|h|h <;> omega)
      (by rcases hsep2 with h|h|h <;> omega)]
    by_cases he : i = dst
    · subst i
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [store]
      rw [if_true]
      have hs1 : src1 + (dst - dst) = src1 := by omega
      have hs2 : src2 + (dst - dst) = src2 := by omega
      rw [hs1, hs2]
    · by_cases hi : dst ≤ i ∧ i < dst + (n + 1)
      · rw [ite_eq_left (by omega), ite_eq_left hi]
        have hs1 : src1 + 1 + (i - (dst + 1)) = src1 + (i - dst) := by omega
        have hs2 : src2 + 1 + (i - (dst + 1)) = src2 + (i - dst) := by omega
        rw [hs1, hs2]
        have hne1 : src1 + (i - dst) ≠ dst := by rcases hsep1 with h | h | h <;> omega
        have hne2 : src2 + (i - dst) ≠ dst := by rcases hsep2 with h | h | h <;> omega
        simp only [store, if_neg hne1, if_neg hne2]
      · rw [ite_eq_right (by omega), ite_eq_right hi]
        have hne : i ≠ dst := he
        simp only [store, if_neg hne]

end PicoEvm.ThumbLogicLoop
