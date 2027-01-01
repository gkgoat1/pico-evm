import EvmRef.Verification.ThumbByteLoop
import EvmRef.Verification.ThumbMemory
import EvmRef.Verification.ThumbF1600Handler

open PicoEvm.ThumbReturn (Word aligned)

attribute [local instance] Classical.propDecidable

namespace PicoEvm.ThumbIszeroHelper

open PicoEvm.ThumbByteLoop (Memory zero store zero_at)

/-- The `evm_u256_iszerow` byte-memory effect: zero the destination word and,
when every source byte is zero, set its last byte to one. -/
noncomputable def iszeroWord (mem : Memory) (dst src : Nat) : Memory :=
  let z := zero mem dst 32
  if ∀ i < 32, mem (src + i) = 0 then store z (dst + 31) 1 else z

/-- Pointwise: inside the destination the word is zero except the last byte
when the source word is all zero; outside nothing changes. -/
theorem iszeroWord_at (mem : Memory) (dst src i : Nat)
    (hsrc : dst + 32 ≤ src ∨ src + 32 ≤ dst) :
    iszeroWord mem dst src i =
      if dst ≤ i ∧ i < dst + 32 then
        (if i = dst + 31 ∧ ∀ j < 32, mem (src + j) = 0 then (1 : BitVec 8) else 0)
      else mem i := by
  unfold iszeroWord
  have hstore : ∀ z, PicoEvm.ThumbByteLoop.store z (dst + 31) (1 : BitVec 8) i =
      (if i = dst + 31 then (1 : BitVec 8) else z i) := fun z => rfl
  by_cases hall : ∀ j < 32, mem (src + j) = 0
  · rw [if_pos hall, hstore]
    by_cases hin : dst ≤ i ∧ i < dst + 32
    · rw [if_pos hin]
      by_cases he : i = dst + 31
      · subst he
        rw [if_pos rfl, if_pos ⟨rfl, hall⟩]
      · rw [if_neg he, zero_at mem dst 32 i, if_pos hin,
          if_neg (fun h => he h.1)]
    · have hne : i ≠ dst + 31 := fun h => hin (by omega)
      rw [if_neg hin, if_neg hne, zero_at mem dst 32 i, if_neg hin]
  · rw [if_neg hall]
    by_cases hin : dst ≤ i ∧ i < dst + 32
    · rw [if_pos hin]
      by_cases he : i = dst + 31
      · subst he
        have hinner : ¬ ((dst + 31 = dst + 31) ∧ ∀ j < 32, mem (src + j) = 0) :=
          fun h => hall h.2
        rw [if_neg hinner, zero_at mem dst 32 (dst + 31), if_pos hin]
      · have hinner : ¬ ((i = dst + 31) ∧ ∀ j < 32, mem (src + j) = 0) :=
          fun h => he h.1
        rw [if_neg hinner, zero_at mem dst 32 i, if_pos hin]
    · rw [if_neg hin, zero_at mem dst 32 i, if_neg hin]

/-- The loop leaves everything outside the destination word alone. -/
theorem iszeroStage (mem : Memory) (dst src : Nat)
    (hsrc : dst + 32 ≤ src ∨ src + 32 ≤ dst) :
    PicoEvm.ThumbF1600Handler.StagePreserves mem (iszeroWord mem dst src) [(dst, 32)] := by
  intro i hout
  rw [iszeroWord_at mem dst src i hsrc]
  rcases hout (dst, 32) (by simp) with h | h
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]

end PicoEvm.ThumbIszeroHelper
