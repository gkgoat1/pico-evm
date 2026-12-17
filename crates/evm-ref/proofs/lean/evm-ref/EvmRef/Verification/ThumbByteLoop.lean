module

public import EvmRef.Verification.ThumbReturn

@[expose] public section

namespace PicoEvm.ThumbByteLoop

/-- Byte memory on the successful-access path. Natural addresses model the
loop only when increments do not wrap; prologue and epilogue are separate. -/
abbrev Memory := Nat → BitVec 8

/-- A byte store on the successful-access path. -/
def store (mem : Memory) (addr : Nat) (b : BitVec 8) : Memory :=
  fun i => if i = addr then b else mem i

/-- Body of `evm_bzero`, starting with the destination and remaining count. -/
def zero (mem : Memory) (dst : Nat) : Nat → Memory
  | 0 => mem
  | n + 1 => zero (store mem dst 0) (dst + 1) n

/-- Body of `evm_memcpy`. Each load reads the current memory, not a snapshot. -/
def copy (mem : Memory) (dst src : Nat) : Nat → Memory
  | 0 => mem
  | n + 1 => copy (store mem dst (mem src)) (dst + 1) (src + 1) n

/-- Exactly the destination range is zeroed. -/
theorem zero_at (mem : Memory) (dst n i : Nat) :
    zero mem dst n i = if dst ≤ i ∧ i < dst + n then 0 else mem i := by
  induction n generalizing mem dst with
  | zero => rw [zero, ite_eq_right (by omega)]
  | succ n ih =>
    rw [zero, ih]
    by_cases h : i = dst
    · subst i
      simp [store]
    · have hr : (dst + 1 ≤ i ∧ i < dst + 1 + n) ↔
          (dst ≤ i ∧ i < dst + (n + 1)) := by omega
      simp [hr, store, h]

/-- A forward copy between disjoint ranges reads each byte from the entry
memory, and does not modify bytes outside the destination. -/
theorem copy_at (mem : Memory) (dst src n i : Nat)
    (hsep : dst + n ≤ src ∨ src + n ≤ dst) :
    copy mem dst src n i =
      if dst ≤ i ∧ i < dst + n then mem (src + (i - dst)) else mem i := by
  induction n generalizing mem dst src with
  | zero => rw [copy, ite_eq_right (by omega)]
  | succ n ih =>
    rw [copy, ih _ _ _ (by omega)]
    by_cases he : i = dst
    · subst i
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [store]
    · by_cases hi : dst ≤ i ∧ i < dst + (n + 1)
      · rw [ite_eq_left (by omega), ite_eq_left hi]
        have hs : src + 1 + (i - (dst + 1)) = src + (i - dst) := by omega
        rw [hs]
        simp [store, show src + (i - dst) ≠ dst by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hi]
        simp [store, he]

/-- Even an overlapping forward copy does not write outside its destination. -/
theorem copy_outside (mem : Memory) (dst src n i : Nat)
    (hout : i < dst ∨ dst + n ≤ i) : copy mem dst src n i = mem i := by
  induction n generalizing mem dst src with
  | zero => rfl
  | succ n ih =>
    rw [copy, ih _ _ _ (by omega)]
    exact ite_eq_right (by omega)

end PicoEvm.ThumbByteLoop
