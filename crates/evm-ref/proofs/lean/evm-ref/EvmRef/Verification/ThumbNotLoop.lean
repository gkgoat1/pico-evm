module

public import EvmRef.Verification.ThumbByteLoop

/-!
# The native `evm_u256_not` helper loop

`evm_u256_not` at `arith.S:286` is a `PRO`/`EPI` leaf: for each byte index
`i` below 32 it loads `src[i]`, computes `mvn` masked with `0xff` (that is,
`255 - src[i]`), stores it at `dst[i]`, and increments. The loop body does not
wrap because the index stays below 32. Prologue and epilogue are separate; this
module states the loop's byte-memory contract pointwise, mirroring
`ThumbByteLoop.copy`.
-/

@[expose] public section

namespace PicoEvm.ThumbNotLoop

open ThumbByteLoop (Memory store)

/-- Body of `evm_u256_not`: destination, source, and remaining count. Each
load reads the current memory, so the source range must not overlap the
destination range ahead of the read frontier (disjoint, or identical). -/
def notLoop (mem : Memory) (dst src : Nat) : Nat → Memory
  | 0 => mem
  | n + 1 => notLoop (store mem dst (255 - mem src)) (dst + 1) (src + 1) n

/-- Exactly the destination range is complemented; everything else keeps its
old value. -/
theorem not_at (mem : Memory) (dst src n i : Nat)
    (hsep : dst + n ≤ src ∨ src + n ≤ dst ∨ dst = src) :
    notLoop mem dst src n i =
      if dst ≤ i ∧ i < dst + n then 255 - mem (src + (i - dst)) else mem i := by
  induction n generalizing mem dst src with
  | zero =>
    rw [notLoop, ite_eq_right (by omega)]
  | succ n ih =>
    rw [notLoop, ih _ _ _ (by rcases hsep with h|h|h <;> omega)]
    by_cases he : i = dst
    · subst i
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [store]
      simp only [if_true]
      have hs : src + (dst - dst) = src := by omega
      rw [hs]
    · by_cases hi : dst ≤ i ∧ i < dst + (n + 1)
      · rw [ite_eq_left (by omega), ite_eq_left hi]
        have hs : src + 1 + (i - (dst + 1)) = src + (i - dst) := by omega
        rw [hs]
        have hne : src + (i - dst) ≠ dst := by
          rcases hsep with h | h | h <;> omega
        simp only [store, if_neg hne]
      · rw [ite_eq_right (by omega), ite_eq_right hi]
        have hne : i ≠ dst := he
        simp only [store, if_neg hne]
