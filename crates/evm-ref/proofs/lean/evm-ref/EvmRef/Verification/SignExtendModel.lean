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

private theorem beVal_byte (l : List U8) (k : Nat) (hk : k < l.length) :
    beVal l / 256 ^ (l.length - 1 - k) % 256 = (l[k]'hk).val := by
  have hsplit : beVal l = beVal (l.drop k) + 256 ^ (l.length - k) * beVal (l.take k) :=
    beVal_take_drop l k
  have hdk := List.drop_eq_getElem_cons hk
  have hlenrest : (l.drop (k+1)).length = l.length - (k+1) := List.length_drop
  have hrest : beVal (l.drop k) =
      beVal (l.drop (k+1)) + 256 ^ (l.length - (k+1)) * (l[k]'hk).val := by
    conv_lhs => rw [hdk]
    have happ : beVal (l[k]'hk :: l.drop (k+1)) =
        beVal (l.drop (k+1)) + 256 ^ (l.drop (k+1)).length * (l[k]'hk).val := by
      have hce : l[k]'hk :: l.drop (k+1) = [l[k]'hk] ++ l.drop (k+1) := rfl
      rw [hce, beVal_append, beVal_singleton]
    rw [happ]
    simp only [hlenrest]
  have hrestlt : beVal (l.drop (k+1)) < 256 ^ (l.length - (k+1)) := by
    have := beVal_lt (l.drop (k+1))
    rw [hlenrest] at this
    exact this
  rw [hsplit]
  have hlen2 : l.length - k = (l.length - (k+1)) + 1 := by omega
  have hstep : l.length - 1 - k = (l.length - (k+1)) := by omega
  rw [hlen2, hrest]
  have hfac : beVal (l.drop (k+1)) + 256 ^ (l.length - (k+1)) * (l[k]'hk).val +
      256 ^ ((l.length - (k+1)) + 1) * beVal (l.take k) =
    beVal (l.drop (k+1)) + 256 ^ (l.length - (k+1)) *
      ((l[k]'hk).val + 256 * beVal (l.take k)) := by
    rw [Nat.pow_succ]; ring
  rw [hfac, hstep]
  have hpos : (0:Nat) < 256 ^ (l.length - (k+1)) := Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hrestlt, Nat.zero_add]
  have hmod : ((l[k]'hk).val + 256 * beVal (l.take k)) % 256 = (l[k]'hk).val := by
    rw [Nat.add_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (l[k]'hk).bv.isLt
  exact hmod

private theorem beVal_hi_cases (b : WordBytes) :
    beVal b.val = (b.val.getD 31 0#u8).val + 256 * beVal (b.val.take 31) := beVal_hi b

private theorem take31_zero (b : WordBytes) :
    beVal (b.val.take 31) = 0 ↔
      (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true := by
  rw [beVal_eq_zero_iff]
  constructor
  · intro h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro j hj
    have hjlen : j < (b.val.take 31).length := by
      rw [List.length_take, AddReference.size b]; simp; omega
    have hmem := h _ (List.getElem_mem hjlen)
    rw [List.getElem_take] at hmem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (by rw [AddReference.size b]; omega)]
    exact hmem
  · intro hall y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hj' := hj
    rw [List.length_take, AddReference.size b] at hj'
    simp only [Nat.min_def] at hj'
    split_ifs at hj' with hc
    · have hj32 : j < 32 := by omega
      rw [List.getElem_take]
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hall
      have := hall j (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by rw [AddReference.size b]; exact hj32)] at this
      exact this
    · omega

end PicoEvm.SignExtendModel
