import EvmSpec.Machine
import EvmRef.Verification.SignExtendReference

/-!
# SIGNEXTEND model bridge

Relates the byte-level SIGNEXTEND specification `signextSpec` to the EVM
model's `EvmSpec.Word.signextend`, through the big-endian byte value `beVal`.
-/

@[expose] public section

namespace PicoEvm.SignExtendModel

open Aeneas.Std RustM
open PicoEvm.AddReference (WordBytes)
open PicoEvm.SignExtendReference (signextSpec)

/-- Big-endian value of a byte list. -/
def beVal (l : List U8) : Nat := ThumbAdd.value (l.map U8.bv).reverse

private theorem beVal_append (xs ys : List U8) :
    beVal (xs ++ ys) = beVal ys + 256 ^ ys.length * beVal xs := by
  unfold beVal
  rw [List.map_append, List.reverse_append, ThumbMul.value_append]
  simp [List.length_map]

private theorem beVal_lt (l : List U8) : beVal l < 256 ^ l.length := by
  unfold beVal
  have h := ThumbMul.value_lt (l.map U8.bv).reverse
  rw [List.length_reverse, List.length_map] at h
  exact h

private theorem beVal_singleton (y : U8) : beVal [y] = y.val := by
  unfold beVal
  simp [ThumbAdd.value]

private theorem beVal_replicate_zero (k : Nat) :
    beVal (List.replicate k 0#u8) = 0 := by
  unfold beVal
  rw [List.map_replicate, List.reverse_replicate]
  have hbv : U8.bv 0#u8 = (0 : BitVec 8) := rfl
  rw [hbv]
  induction k with
  | zero => simp [ThumbAdd.value]
  | succ k ih =>
    simp only [List.replicate_succ, ThumbAdd.value, ih]
    rfl

private theorem beVal_replicate_ones (k : Nat) :
    beVal (List.replicate k 255#u8) = 256 ^ k - 1 := by
  unfold beVal
  rw [List.map_replicate, List.reverse_replicate]
  have hbv : U8.bv 255#u8 = (255 : BitVec 8) := rfl
  rw [hbv]
  induction k with
  | zero => simp [ThumbAdd.value]
  | succ k ih =>
    simp only [List.replicate_succ, ThumbAdd.value, ih]
    have h255 : (255 : BitVec 8).toNat = 255 := rfl
    rw [h255, Nat.pow_succ']
    have hpos : 1 ≤ 256 ^ k := by
      have : (0:Nat) < 256 ^ k := Nat.pow_pos (by decide)
      omega
    omega

private theorem beVal_eq_zero_iff (l : List U8) : beVal l = 0 ↔ ∀ x ∈ l, x.val = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [beVal, ThumbAdd.value]
  | append_singleton xs y ih =>
    have happ : beVal (xs ++ [y]) = y.val + 256 * beVal xs := by
      rw [beVal_append, beVal_singleton]
      simp
    rw [happ]
    constructor
    · intro h
      have hy : y.val = 0 := by omega
      have hxs : beVal xs = 0 := by omega
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.mp hxs x hx
      · exact hy
    · intro hall
      have hy : y.val = 0 := hall y (by simp)
      have hxs : beVal xs = 0 := by
        apply ih.mpr
        intro x hx
        exact hall x (by simp [hx])
      omega

private theorem beVal_take_drop (l : List U8) (k : Nat) :
    beVal l = beVal (l.drop k) + 256 ^ (l.length - k) * beVal (l.take k) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [beVal_append]
  simp only [List.length_drop]

private theorem beVal_drop_mod (l : List U8) (h : l.length = 32) (k : Nat) (hk : k ≤ 32) :
    beVal (l.drop k) = beVal l % 256 ^ (32 - k) := by
  have hsplit := beVal_take_drop l k
  have hlen : l.length - k = 32 - k := by omega
  rw [hlen] at hsplit
  have hdlt : beVal (l.drop k) < 256 ^ (32 - k) := by
    have hlt := beVal_lt (l.drop k)
    rw [List.length_drop, h] at hlt
    exact hlt
  rw [hsplit, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt hdlt).symm

private theorem beVal_hi (b : WordBytes) :
    beVal b.val = (b.val.getD 31 0#u8).val + 256 * beVal (b.val.take 31) := by
  have hb := AddReference.size b
  conv_lhs => rw [← List.take_append_drop 31 b.val]
  have hdrop : b.val.drop 31 = [b.val.getD 31 0#u8] := by
    apply List.ext_getElem
    · simp [hb]
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi1; omega
      subst hi0
      simp [List.getElem_drop, List.getD_eq_getElem?_getD]
  rw [hdrop, beVal_append, beVal_singleton]
  simp

private theorem getD31_eq (b : WordBytes) :
    b.val.getD 31 0#u8 = b.val[31]'(by rw [AddReference.size b]; omega) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by rw [AddReference.size b]; omega)]
  rfl

private theorem signext_len (b x : WordBytes) :
    (signextSpec b x).length = 32 := by
  unfold signextSpec
  by_cases h1 : (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true
  · rw [if_pos h1]
    by_cases h2 : 31 ≤ (b.val.getD 31 0#u8).val
    · rw [if_pos h2]
      exact AddReference.size x
    · rw [if_neg h2]
      simp only [List.length_append, List.length_replicate, List.length_drop]
      have hx := AddReference.size x
      omega
  · rw [if_neg h1]
    exact AddReference.size x

end PicoEvm.SignExtendModel
