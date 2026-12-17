module

public import EvmRef.Verification.ThumbByteLoop
public import EvmRef.Verification.StopRefinement

@[expose] public section

open Aeneas.Std

namespace PicoEvm.ThumbJump

/-- The `evm_u256_iszero` loop returns 1 on exhaustion and 0 at the first
nonzero byte. The caller supplies successful loads from a non-wrapping range. -/
def iszero (mem : ThumbByteLoop.Memory) (addr : Nat) : Nat → BitVec 32
  | 0 => 1
  | n + 1 => if mem addr = 0 then iszero mem (addr + 1) n else 0

private theorem iszero_list (mem : ThumbByteLoop.Memory) (addr : Nat) (bs : List U8)
    (hmem : ∀ i (hi : i < bs.length), mem (addr + i) = bs[i].bv) :
    iszero mem addr bs.length = if bs.any (fun b => b != 0#u8) then 0 else 1 := by
  induction bs generalizing addr with
  | nil => rfl
  | cons b bs ih =>
    have hb : mem addr = b.bv := hmem 0 (by simp)
    have ht : ∀ i (hi : i < bs.length), mem (addr + 1 + i) = bs[i].bv := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact hmem (i + 1) (Nat.succ_lt_succ hi)
    by_cases hz : b = 0#u8
    · subst b
      simp only [List.length_cons, iszero, hb, List.any_cons, bne_self_eq_false,
        Bool.false_or, ite_eq_left (show (0#u8).bv = 0 from rfl)]
      exact ih (addr + 1) ht
    · have hne : b.bv ≠ 0 := fun h => hz (U8.bv_eq_imp_eq _ _ h)
      rw [List.length_cons, iszero, hb, ite_eq_right hne]
      simp [List.any_cons, bne_iff_ne.mpr hz]

/-- At the JUMPI call site, the helper's return is zero exactly when the
extracted Rust condition calls for checking the destination. -/
theorem condition_agrees (mem : ThumbByteLoop.Memory) (addr : Nat) (cond : AddReference.WordBytes)
    (hmem : ∀ j : Fin 32, mem (addr + j.val) = (cond.val[j.val]'(by simp)).bv) :
    (iszero mem addr 32 == 0) = cond.val.any (fun b => b != 0#u8) := by
  have hlen : cond.val.length = 32 := cond.property
  have h := iszero_list mem addr cond.val (fun i hi => hmem ⟨i, by omega⟩)
  rw [hlen] at h
  rw [h]
  cases cond.val.any (fun b => b != 0#u8) <;> rfl

end PicoEvm.ThumbJump
