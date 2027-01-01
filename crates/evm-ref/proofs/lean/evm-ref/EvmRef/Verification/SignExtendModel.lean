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

private theorem toNat_ofNat_eq (l : List U8) (hl : l.length = 32) :
    (BitVec.ofNat 256 (beVal l)).toNat = beVal l := by
  rw [BitVec.toNat_ofNat]
  have hpow : (256:Nat)^32 = 2^256 := by norm_num
  exact Nat.mod_eq_of_lt (by have := beVal_lt l; rw [hl, hpow] at this; exact this)

private theorem toNat_signextend (b x : EvmSpec.Word) :
    (EvmSpec.Word.signextend b x).toNat =
      if b.toNat ≥ 31 then x.toNat
      else
        let bits := 8 * b.toNat + 8
        let low := x.toNat % 2 ^ bits
        if x.toNat.testBit (bits - 1) then (low + (2^256 - 2^bits)) % 2^256
        else low % 2^256 := by
  unfold EvmSpec.Word.signextend
  dsimp only
  split
  · rename_i h; simp
  · rename_i h
    split
    · rename_i ht
      simp [EvmSpec.Word.ofNat, EvmSpec.Word.modulus, BitVec.toNat_ofNat]
    · rename_i ht
      simp [EvmSpec.Word.ofNat, EvmSpec.Word.modulus, BitVec.toNat_ofNat]

/-- Byte index relation: high bytes zero iff `beVal b` fits in the low byte. -/
private theorem hi_of_zero (b : WordBytes) (h : beVal (b.val.take 31) = 0) :
    beVal b.val = (b.val.getD 31 0#u8).val := by
  have := beVal_hi b
  rw [h] at this
  ring_nf at this ⊢
  exact this

private theorem nonzero_lt (b : WordBytes) (h : beVal (b.val.take 31) ≠ 0) :
    (b.val.getD 31 0#u8).val < 256 := by
  have := (b.val.getD 31 0#u8).bv.isLt
  simpa using this

/-- The high bit of a byte is its `testBit` at bit 7 of the byte value. -/
private theorem bit2_iff (n : Nat) : (n / 128 % 2 = 1) ↔ 128 ≤ n % 256 := by
  have h1 : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
  have h256 : (256 : Nat) * (n / 256) = 128 * (2 * (n / 256)) := by ring
  have h3 : (128 * (2 * (n / 256)) + n % 256) / 128 =
      2 * (n / 256) + (n % 256) / 128 := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 128), Nat.add_comm]
  have hdiv : n / 128 = 2 * (n / 256) + (n % 256) / 128 := by
    conv_lhs => rw [h1, h256]
    exact h3
  rw [hdiv]
  have hmod : (2 * (n / 256) + (n % 256) / 128) % 2 = ((n % 256) / 128) % 2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [hmod]
  have hqlt : (n % 256) / 128 < 2 := by
    have := Nat.mod_lt n (by decide : 0 < 256)
    omega
  rw [Nat.mod_eq_of_lt hqlt]
  have hq8 : (n % 256) < 256 := Nat.mod_lt n (by decide)
  omega

/-- The byte-list SIGNEXTEND agrees with the model's 256-bit SIGNEXTEND. -/
theorem decode_signextSpec (b x : WordBytes) :
    BitVec.ofNat 256 (beVal (signextSpec b x)) =
      EvmSpec.Word.signextend (BitVec.ofNat 256 (beVal b.val))
        (BitVec.ofNat 256 (beVal x.val)) := by
  have hb := AddReference.size b
  have hx := AddReference.size x
  have hpow : (256:Nat)^32 = 2^256 := by norm_num
  have hblt := beVal_lt b.val
  rw [hb, hpow] at hblt
  have hxlt := beVal_lt x.val
  rw [hx, hpow] at hxlt
  have hbtoNat : (BitVec.ofNat 256 (beVal b.val)).toNat = beVal b.val :=
    toNat_ofNat_eq b.val hb
  have hxtoNat : (BitVec.ofNat 256 (beVal x.val)).toNat = beVal x.val :=
    toNat_ofNat_eq x.val hx
  have hspec_len : (signextSpec b x).length = 32 := signext_len b x
  have hspec_lt := beVal_lt (signextSpec b x)
  rw [hspec_len, hpow] at hspec_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hspec_lt, toNat_signextend, hbtoNat, hxtoNat]
  set hi := (b.val.getD 31 0#u8).val with hidef
  set tv := beVal (b.val.take 31) with tvdef
  have hbeval_b : beVal b.val = hi + 256 * tv := beVal_hi b
  have hhi_lt : hi < 256 := by
    have := (b.val.getD 31 0#u8).bv.isLt
    simpa [hi] using this
  have hall_iff : (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true ↔
      tv = 0 := (take31_zero b).symm
  by_cases hzero : tv = 0
  · have hbeq : beVal b.val = hi := by rw [hbeval_b, hzero]; ring
    have hall : (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true :=
      hall_iff.mpr hzero
    rw [hbeq]
    by_cases hge : hi ≥ 31
    · rw [if_pos hge]
      unfold signextSpec
      rw [if_pos hall, if_pos hge]
    · have hlt : hi < 31 := by omega
      rw [if_neg hge]
      unfold signextSpec
      rw [if_pos hall, if_neg (by omega : ¬ hi ≥ 31)]
      set k := 31 - hi with hkdef
      have hk32 : k < 32 := by omega
      have hbits_eq : 8 * hi + 8 = 8 * (hi + 1) := by omega
      -- testbit ↔ sign bit
      have hsign_iff : (beVal x.val).testBit (8 * hi + 7) =
          decide (128 ≤ (x.val[k]'(by rw [hx]; exact hk32)).val) := by
        have hbyte := beVal_byte x.val k (by rw [hx]; exact hk32)
        have hk_rewrite : List.length x.val - 1 - k = 32 - 1 - k := by rw [hx]
        rw [hk_rewrite] at hbyte
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hrel : 32 - 1 - k = hi := by omega
        have hmul : 2 ^ (8 * hi + 7) = 256 ^ (32 - 1 - k) * 128 := by
          rw [hrel, show (256:Nat) = 2^8 by norm_num, ← Nat.pow_mul, Nat.pow_add]
        rw [hmul]
        have hdiv : beVal x.val / (256 ^ (32 - 1 - k) * 128) =
            beVal x.val / 256 ^ (32 - 1 - k) / 128 :=
          (Nat.div_div_eq_div_mul _ _ _).symm
        rw [hdiv]
        have hq : beVal x.val / 256 ^ (32 - 1 - k) % 256 =
            (x.val[k]'(by rw [hx]; exact hk32)).val := hbyte
        apply decide_eq_decide.mpr
        rw [← hq]
        exact (bit2_iff _)
      have hdropval : beVal (x.val.drop k) = beVal x.val % 2 ^ (8 * hi + 8) := by
        have hdm := beVal_drop_mod x.val hx k (by omega)
        have hkx : 32 - k = hi + 1 := by omega
        rw [hdm, hkx]
        have hpow1 : (256:Nat)^(hi+1) = 2^(8*hi+8) := by
          rw [show (256:Nat) = 2^8 by norm_num, ← Nat.pow_mul]
          congr 1
        rw [hpow1]
      have hgetDk : x.val.getD k 0#u8 = x.val[k]'(by rw [hx]; exact hk32) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by rw [hx]; exact hk32)]; rfl
      have hdrop_len : (x.val.drop k).length = hi + 1 := by
        rw [List.length_drop, hx]; omega
      have hspec_val :
          beVal (List.replicate k (if 128 ≤ (x.val.getD k 0#u8).val then 255#u8 else 0#u8) ++
            x.val.drop k) =
          beVal (x.val.drop k) + 256 ^ (hi + 1) *
            beVal (List.replicate k (if 128 ≤ (x.val.getD k 0#u8).val then 255#u8 else 0#u8)) := by
        rw [beVal_append, hdrop_len]
      rw [hspec_val, hdropval, hgetDk]
      have hpow_k : (256:Nat) ^ (hi + 1) = 2 ^ (8 * hi + 8) := by
        rw [show (256:Nat) = 2^8 by norm_num, ← Nat.pow_mul]
        congr 1
      rw [hpow_k]
      dsimp only
      have hb1 : 8 * hi + 8 - 1 = 8 * hi + 7 := by omega
      rw [hb1]
      by_cases hsign : 128 ≤ (x.val[k]'(by rw [hx]; exact hk32)).val
      · have h1 : decide (128 ≤ (x.val[k]'(by rw [hx]; exact hk32)).val) = true :=
          decide_eq_true hsign
        rw [hsign_iff, if_pos h1, if_pos hsign]
        rw [beVal_replicate_ones]
        -- Goal: beVal x % 2^(8hi+8) + 2^(8hi+8) * (256^k - 1)
        --   = (beVal x % 2^(8hi+8) + (2^256 - 2^(8hi+8))) % 2^256
        have hk_eq : hi + 1 + k = 32 := by omega
        have hpow : (256:Nat)^(hi+1) * 256 ^ k = 2^256 := by
          rw [← Nat.pow_add, show (256:Nat) = 2^8 by norm_num, ← Nat.pow_mul]
          congr 1
          omega
        have hmod_exp : (256:Nat)^(hi+1) = 2^(8*hi+8) := by
          rw [show (256:Nat) = 2^8 by norm_num, ← Nat.pow_mul]; congr 1
        rw [← hmod_exp]
        have hk1 : 1 ≤ (256:Nat)^(hi+1) := Nat.one_le_pow _ _ (by decide)
        have hklt : (256:Nat)^k = 256 ^ (32 - (hi+1)) := by
          rw [show 32 - (hi+1) = k by omega]
        have hsum : beVal x.val % 256 ^ (hi+1) + 256 ^ (hi+1) * (256 ^ k - 1)
            = beVal x.val % 256 ^ (hi+1) + (256 ^ (hi+1) * 256 ^ k - 256 ^ (hi+1)) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [hsum, hpow]
        have hxmod_lt : beVal x.val % 256 ^ (hi+1) < 256 ^ (hi+1) :=
          Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hpow2 : (256:Nat)^(hi+1) ≤ 2^256 := by
          rw [← hpow]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        have hpos : (0:Nat) < 256^(hi+1) := Nat.pow_pos (by decide)
        have hlt := Nat.mod_lt (beVal x.val) hpos
        have hsub : beVal x.val % 256 ^ (hi+1) + (2^256 - 256^(hi+1)) =
            beVal x.val % 256 ^ (hi+1) + 2^256 - 256^(hi+1) :=
          (Nat.add_sub_assoc hpow2 _).symm
        rw [hsub]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · have h1 : ¬ (decide (128 ≤ (x.val[k]'(by rw [hx]; exact hk32)).val) = true) := by
          simp [hsign]
        rw [hsign_iff, if_neg h1]
        have hz : (if 128 ≤ (x.val[k]'(by rw [hx]; exact hk32)).val then 255#u8 else 0#u8) = 0#u8 :=
          if_neg hsign
        have hl : beVal (List.replicate k (if 128 ≤ (x.val[k]'(by rw [hx]; exact hk32)).val
            then 255#u8 else 0#u8)) = 0 := by
          rw [hz]; exact beVal_replicate_zero k
        rw [hl, Nat.mul_zero, Nat.add_zero]
        have hmod_lt : beVal x.val % 2 ^ (8 * hi + 8) < 2^256 := by
          have hpos : (0:Nat) < 2^(8*hi+8) := Nat.pow_pos (by decide)
          have hlt := Nat.mod_lt (beVal x.val) hpos
          have hle : (2:Nat)^(8*hi+8) ≤ 2^256 :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.mod_eq_of_lt hmod_lt]
  · -- tv ≠ 0: model returns x (index large)
    have hnotall : ¬ (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true :=
      fun h => hzero (hall_iff.mp h)
    have hge : beVal b.val ≥ 31 := by
      rw [hbeval_b]
      have : 1 ≤ tv := by omega
      nlinarith
    rw [if_pos hge]
    unfold signextSpec
    rw [if_neg hnotall]

end PicoEvm.SignExtendModel
