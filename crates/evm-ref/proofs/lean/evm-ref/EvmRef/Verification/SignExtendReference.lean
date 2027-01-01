module

public import EvmRef.Verification.BitwiseReference

/-!
# The SIGNEXTEND reference projection

`signextend_word` ORs the first 31 bytes of the index word to detect an
oversized index, then fills the leading bytes of the value word with the sign
replicate of the sign byte.
-/

@[expose] public section

namespace PicoEvm.SignExtendReference

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.AddReference (WordBytes bytes decode decode_value)
open PicoEvm.XorReference (rangeFrom next32 next next_lt next_val)

abbrev Range := core.ops.range.Range Usize

/-- A range with explicit end. -/
def rangeTo (n end_ : Usize) : Range := ⟨n, end_⟩

/-- The 31-byte range used by the index scan. -/
def range31 (n : Usize) : Range := ⟨n, 31#usize⟩

theorem next31_lt (n : Usize) (hn : n.val < 31) :
    next (range31 n) = ok (.some n, range31 (n.wrapping_add 1#usize)) := by
  have hcmp : compare n.val 31 = .lt := Nat.compare_eq_lt.mpr hn
  have hpair : UScalar.overflowing_add n 1#usize = (n.wrapping_add 1#usize, false) := by
    have hov : ¬ n.val + (1#usize).val > UScalar.max .Usize := by scalar_tac
    have h := UScalar.overflowing_add_eq n 1#usize
    simp only [hov, ↓reduceIte] at h
    apply Prod.ext
    · apply UScalar.eq_of_val_eq
      rw [Usize.wrapping_add_val_eq]
      have hbound : n.val + (1#usize).val < UScalar.size .Usize := by
        rw [UScalar.size_UScalarTyUsize, Usize.size]
        have hm : Usize.max = 2^Usize.numBits - 1 := by rw [Usize.max]
        have hone : (1#usize).val = 1 := by decide
        rw [hone]
        have hmax : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
        rw [hmax] at hov
        omega
      rw [h.1]
      exact (Nat.mod_eq_of_lt hbound).symm
    · exact h.2
  simp [core.IteratorRange.next, range31,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hcmp,
    core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from,
    core.convert.From.Blanket.from, core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, hpair,
    core.Usize.Insts.CoreCloneClone.clone]

theorem next31_end : next (range31 31#usize) = ok (.none, range31 31#usize) := by
  simp [core.IteratorRange.next, range31,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd]

private theorem next_val31 (n : Usize) (h : n.val < 31) :
    (n.wrapping_add 1#usize).val = n.val + 1 :=
  next_val n (by omega)

private theorem u8_or_zero_iff (x y : U8) :
    (x ||| y) = 0#u8 ↔ x = 0#u8 ∧ y = 0#u8 := by
  constructor
  · intro h
    have hb : x.bv ||| y.bv = 0#8 := congrArg UScalar.bv h
    have hz := BitVec.or_eq_zero_iff.mp hb
    constructor
    · exact UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat hz.1)
    · exact UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat hz.2)
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    simp

private theorem size_eq (a : WordBytes) : a.val.length = 32 := AddReference.size a

private theorem getD_eq_val (b : WordBytes) (i : Nat) (hi : i < b.val.length) :
    (b.val.getD i 0#u8) = b.val[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- The extracted OR-accumulator loop over bytes `n` through `30`. -/
private theorem loop0_agrees (b : WordBytes) (n : Usize) (hn : n.val ≤ 31) (high : U8) :
    ∃ r, evm_ref.signextend_word_loop0 (range31 n) b high = ok r ∧
      (r = 0#u8 ↔ high = 0#u8 ∧
        ∀ i, n.val ≤ i → i < 31 → (b.val.getD i 0#u8).val = 0) := by
  unfold evm_ref.signextend_word_loop0
  rw [Aeneas.Std.loop.eq_1]
  by_cases h31 : n.val = 31
  · have hn' : n = 31#usize := by scalar_tac
    subst n
    refine ⟨high, ?_, ?_⟩
    · simp [evm_ref.signextend_word_loop0.body, next31_end]
    · constructor
      · intro hr
        refine ⟨hr, ?_⟩
        intro i hi1 hi2
        omega
      · rintro ⟨hr, _⟩
        exact hr
  · have hlt : n.val < 31 := by omega
    have hn1 : (n.wrapping_add 1#usize).val = n.val + 1 := next_val31 n hlt
    have hbl : n.val < b.val.length := by rw [size_eq]; omega
    have hread : b.index_usize n = ok (b.val[n.val]'hbl) := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hbl]
    have hnext : next (range31 n) =
        ok (.some n, range31 (n.wrapping_add 1#usize)) := next31_lt n hlt
    let d : U8 := UScalar.mk (ty := .U8) (high.bv ||| (b.val[n.val]'hbl).bv)
    have hlift : lift (high ||| (b.val[n.val]'hbl)) = ok d := by
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      change (high.bv ||| (b.val[n.val]'hbl).bv).toNat = d.bv.toNat
      rfl
    have hbody : evm_ref.signextend_word_loop0.body b (range31 n) high =
        ok (ControlFlow.cont (range31 (n.wrapping_add 1#usize), d)) := by
      simp [evm_ref.signextend_word_loop0.body, hnext, hread, hlift]
    obtain ⟨r, hr, hres⟩ := loop0_agrees b (n.wrapping_add 1#usize) (by omega) d
    refine ⟨r, ?_, ?_⟩
    · simpa [hbody, evm_ref.signextend_word_loop0] using hr
    · have hdzero : d = 0#u8 ↔ high = 0#u8 ∧ (b.val[n.val]'hbl) = 0#u8 := by
        have hdbv : d.bv = high.bv ||| (b.val[n.val]'hbl).bv := rfl
        constructor
        · intro hz
          have hb : d.bv = 0#8 := congrArg UScalar.bv hz
          have hz' := BitVec.or_eq_zero_iff.mp (hdbv ▸ hb)
          exact ⟨UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat hz'.1),
            UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat hz'.2)⟩
        · rintro ⟨h1, h2⟩
          apply UScalar.eq_of_val_eq
          show (high.bv ||| (b.val[n.val]'hbl).bv).toNat = 0
          rw [h1, h2]
          simp
      have hgetD : (b.val.getD n.val 0#u8) = b.val[n.val]'hbl :=
        getD_eq_val b n.val hbl
      have hgoal : (r = 0#u8) ↔ (high = 0#u8 ∧
          ∀ i, n.val ≤ i → i < 31 → (b.val.getD i 0#u8).val = 0) := by
        constructor
        · intro hr0
          obtain ⟨hd, hall⟩ := hres.mp hr0
          refine ⟨(hdzero.mp hd).1, ?_⟩
          intro i hi1 hi2
          by_cases hin : i = n.val
          · subst hin
            rw [hgetD]
            have hb0 : (b.val[n.val]'hbl) = 0#u8 := (hdzero.mp hd).2
            rw [hb0]
            rfl
          · have hi1' : (n.wrapping_add 1#usize).val ≤ i := by omega
            exact hall i hi1' hi2
        · rintro ⟨hh, hall⟩
          apply hres.mpr
          refine ⟨hdzero.mpr ⟨hh, ?_⟩, ?_⟩
          · have h := hall n.val (Nat.le_refl n.val) hlt
            rw [hgetD] at h
            exact UScalar.eq_of_val_eq (by simpa using h)
          · intro i hi1 hi2
            exact hall i (by omega) hi2
      exact hgoal
termination_by 31 - n.val
decreasing_by
  show 31 - (n.wrapping_add 1#usize).val < 31 - n.val
  omega

/-- The extracted fill loop sets positions `i` with `n ≤ i < k` to `fill`
and leaves every other position at its input value. -/
private theorem loop1_agrees (k : Usize) (fill : U8) (out : WordBytes) (n : Usize)
    (hn : n.val ≤ 32) :
    ∃ r, evm_ref.signextend_word_loop1 (rangeFrom n) k fill out = ok r ∧
      ∀ i : Nat, i < 32 → (r.val[i]?) =
        if n.val ≤ i ∧ i < k.val then some fill else out.val[i]? := by
  unfold evm_ref.signextend_word_loop1
  rw [Aeneas.Std.loop.eq_1]
  by_cases h32 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst hn'
    refine ⟨out, ?_, ?_⟩
    · simp [evm_ref.signextend_word_loop1.body, next32]
    · intro i hi
      have h1 : ¬ (32#usize).val ≤ i := by
        show ¬ (32:Nat) ≤ i
        omega
      rw [if_neg (fun h => h1 h.1)]
  · have hlt : n.val < 32 := by omega
    have hn1 : (n.wrapping_add 1#usize).val = n.val + 1 := next_val n hlt
    have hnext : next (rangeFrom n) =
        ok (.some n, rangeFrom (n.wrapping_add 1#usize)) := next_lt n hlt
    have hlen : out.val.length = 32 := size_eq out
    have hseteq : (out.set n fill).val = out.val.set n.val fill :=
      Aeneas.Std.Array.set_val_eq out n fill
    by_cases hik : n.val < k.val
    · have hbl : n.val < out.val.length := by rw [hlen]; omega
      have hread : out.index_usize n = ok (out.val[n.val]'hbl) := by
        simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hbl]
      have hbody : evm_ref.signextend_word_loop1.body k fill (rangeFrom n) out =
          ok (ControlFlow.cont (rangeFrom (n.wrapping_add 1#usize), out.set n fill)) := by
        simp [evm_ref.signextend_word_loop1.body, hnext, hik, hread, Aeneas.Std.Array.update,
          Aeneas.Std.Array.set, List.getElem?_eq_getElem hbl]
      obtain ⟨r, hr, hres⟩ := loop1_agrees k fill (out.set n fill) (n.wrapping_add 1#usize) (by omega)
      refine ⟨r, ?_, ?_⟩
      · simpa [hbody, evm_ref.signextend_word_loop1] using hr
      · intro i hi
        rw [hres i hi]
        by_cases hin : n.val ≤ i
        · by_cases h1 : (n.wrapping_add 1#usize).val ≤ i
          · have hgt : n.val < i := by omega
            by_cases hki : i < k.val
            · rw [if_pos ⟨h1, hki⟩, if_pos ⟨hin, hki⟩]
            · rw [if_neg (fun h => hki h.2), if_neg (fun h => hki h.2)]
              rw [hseteq, List.getElem?_set_ne (by omega)]
          · have heq : i = n.val := by omega
            subst heq
            rw [if_neg (fun h => (by omega : ¬ (n.wrapping_add 1#usize).val ≤ n.val) h.1),
              if_pos ⟨Nat.le_refl _, hik⟩]
            rw [hseteq, List.getElem?_set]
            simp [hlt]
        · have h1 : ¬ (n.wrapping_add 1#usize).val ≤ i := by omega
          rw [if_neg (fun h => h1 h.1), if_neg (fun h => hin h.1)]
          rw [hseteq, List.getElem?_set_ne (by omega)]
    · have hbody : evm_ref.signextend_word_loop1.body k fill (rangeFrom n) out =
          ok (ControlFlow.cont (rangeFrom (n.wrapping_add 1#usize), out)) := by
        simp [evm_ref.signextend_word_loop1.body, hnext, hik]
      obtain ⟨r, hr, hres⟩ := loop1_agrees k fill out (n.wrapping_add 1#usize) (by omega)
      refine ⟨r, ?_, ?_⟩
      · simpa [hbody, evm_ref.signextend_word_loop1] using hr
      · intro i hi
        rw [hres i hi]
        by_cases hin : n.val ≤ i
        · by_cases h1 : (n.wrapping_add 1#usize).val ≤ i
          · have hnlt : ¬ i < k.val := by omega
            rw [if_neg (fun h => hnlt h.2), if_neg (fun h => hnlt h.2)]
          · have heq : i = n.val := by omega
            subst heq
            rw [if_neg (fun h => (by omega : ¬ (n.wrapping_add 1#usize).val ≤ n.val) h.1),
              if_neg (fun h => hik h.2)]
        · have h1 : ¬ (n.wrapping_add 1#usize).val ≤ i := by omega
          rw [if_neg (fun h => h1 h.1), if_neg (fun h => hin h.1)]
termination_by 32 - n.val
decreasing_by
  all_goals
    have hn1 : (n.wrapping_add 1#usize).val = n.val + 1 := next_val n (by omega)
    simp only [hn1]
    omega

private theorem value_zero_iff (bs : List (BitVec 8)) :
    ThumbAdd.value bs = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction bs with
  | nil => simp [ThumbAdd.value]
  | cons b bs ih =>
    have he : ThumbAdd.value (b :: bs) = 0 ↔ b.toNat = 0 ∧ ThumbAdd.value bs = 0 := by
      simp only [ThumbAdd.value]
      omega
    rw [he, ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨hb, ht⟩
      exact ⟨BitVec.eq_of_toNat_eq hb, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨rfl, ht⟩

private theorem value_replicate_zero (n : Nat) :
    ThumbAdd.value (List.replicate n (0#8)) = 0 := by
  induction n with
  | zero => simp [ThumbAdd.value]
  | succ n ih => simp [List.replicate_succ, ThumbAdd.value, ih]

private theorem value_replicate_ones (n : Nat) :
    ThumbAdd.value (List.replicate n (0xff#8)) = 256 ^ n - 1 := by
  induction n with
  | zero => simp [ThumbAdd.value]
  | succ n ih =>
    have hpos : 1 ≤ 256 ^ n := by
      have : (0:Nat) < 256 ^ n := Nat.pow_pos (by decide)
      omega
    have h255 : (0xff#8 : BitVec 8).toNat = 255 := by decide
    simp only [List.replicate_succ, ThumbAdd.value, ih, h255]
    rw [Nat.pow_succ']
    omega

/-- Byte-level SIGNEXTEND specification: unchanged unless the index's high 31
bytes are all zero and its low byte is below 31, in which case the bytes above
the sign byte become the sign replicate. -/
def signextSpec (b x : WordBytes) : List U8 :=
  let hi := (b.val.getD 31 0#u8).val
  if (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true then
    if 31 ≤ hi then x.val
    else
      let k := 31 - hi
      let fill : U8 := if 128 ≤ (x.val.getD k 0#u8).val then 255#u8 else 0#u8
      List.replicate k fill ++ x.val.drop k
  else x.val

private theorem all_range_iff (b : WordBytes) :
    ((List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true) ↔
      ∀ j < 31, (b.val.getD j 0#u8).val = 0 := by
  simp [List.all_eq_true, List.mem_range, beq_iff_eq]

private theorem list_eq_of_getElem? (l : List U8) (hl : l.length = 32)
    (k : Nat) (hk : k ≤ 32) (fill : U8) (out : WordBytes) (ho : out.val.length = 32)
    (h : ∀ i < 32, l[i]? = if i < k then some fill else out.val[i]?) :
    l = List.replicate k fill ++ out.val.drop k := by
  have hlen : (List.replicate k fill ++ out.val.drop k).length = 32 := by
    rw [List.length_append, List.length_replicate, List.length_drop, ho]
    omega
  apply List.ext_getElem (hl.trans hlen.symm)
  intro i hi1 hi2
  have hi : i < 32 := by omega
  have hh := h i hi
  -- extract the value of l[i] from hh
  have hli : l[i]'hi1 = if i < k then fill else out.val[i]'(by rw [ho]; exact hi) := by
    by_cases hik : i < k
    · rw [if_pos hik]
      rw [List.getElem?_eq_getElem hi1] at hh
      rw [if_pos hik] at hh
      exact Option.some.inj hh
    · rw [if_neg hik]
      rw [List.getElem?_eq_getElem hi1] at hh
      rw [if_neg hik] at hh
      have ho' : i < out.val.length := by rw [ho]; exact hi
      rw [List.getElem?_eq_getElem ho'] at hh
      exact Option.some.inj hh
  rw [hli]
  by_cases hik : i < k
  · rw [if_pos hik]
    rw [List.getElem_append_left (by simp [hik])]
    rw [List.getElem_replicate]
  · rw [if_neg hik]
    have hrep : (List.replicate k fill).length = k := List.length_replicate
    rw [List.getElem_append_right (by rw [hrep]; omega)]
    simp only [List.length_replicate]
    have hlt' : i - k < out.val.length := by omega
    rw [List.getElem_drop]
    congr 1
    omega

set_option maxHeartbeats 2000000 in
/-- The extracted SIGNEXTEND agrees with the byte-level EVM specification. -/
theorem signextend_word_agrees (b x : WordBytes) :
    ∃ r, evm_ref.signextend_word b x = ok r ∧ r.val = signextSpec b x := by
  unfold evm_ref.signextend_word
  obtain ⟨high, hhigh, hhighzero⟩ := loop0_agrees b 0#usize (by simp) 0#u8
  have hhigh' : evm_ref.signextend_word_loop0
      { start := 0#usize, «end» := 31#usize } b 0#u8 = ok high := by
    simpa [range31] using hhigh
  have hhigh_iff : (high = 0#u8) ↔
      ∀ j < 31, (b.val.getD j 0#u8).val = 0 := by
    constructor
    · intro hz j hj
      exact (hhighzero.mp hz).2 j (Nat.zero_le _) hj
    · intro hall
      apply hhighzero.mpr
      refine ⟨rfl, ?_⟩
      intro j _ hj
      exact hall j hj
  have hall_iff := all_range_iff b
  rw [hhigh']
  simp only [bind_ok]
  have hbl : (31:Nat) < b.val.length := by rw [size_eq]; decide
  have hgetD31 : b.val.getD 31 0#u8 = b.val[31]'hbl := getD_eq_val b 31 hbl
  by_cases hun : high = 0#u8
  · have hnonzero : (high != 0#u8) = false := by simp [hun]
    rw [if_neg (by simp [hnonzero])]
    have hall : (List.range 31).all (fun j => (b.val.getD j 0#u8).val == 0) = true :=
      hall_iff.mpr (hhigh_iff.mp hun)
    have hidx : b.index_usize 31#usize = ok (b.val[31]'hbl) := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hbl]
    rw [hidx]
    simp only [bind_ok]
    have hhi_val : (b.val[31]'hbl).val = (b.val.getD 31 0#u8).val := by rw [hgetD31]
    by_cases hge : (b.val[31]'hbl) ≥ 31#u8
    · rw [if_pos hge]
      refine ⟨x, rfl, ?_⟩
      unfold signextSpec
      rw [if_pos hall]
      have hhi : 31 ≤ (b.val.getD 31 0#u8).val := by
        rw [ge_iff_le, UScalar.le_equiv] at hge
        rw [hgetD31]
        exact hge
      rw [if_pos hhi]
    · rw [if_neg hge]
      have hi31 : (b.val[31]'hbl).val < 31 := by
        have h1 : ¬ (31#u8 ≤ b.val[31]'hbl) := hge
        rw [UScalar.le_equiv] at h1
        have h2 : (31#u8).val = 31 := by decide
        omega
      obtain ⟨i, hi, hi_val⟩ :
          ∃ i : Usize, lift (UScalar.cast .Usize (b.val[31]'hbl)) = ok i ∧
            i.val = (b.val[31]'hbl).val := by
        refine ⟨UScalar.cast .Usize (b.val[31]'hbl), rfl, ?_⟩
        rw [UScalar.cast_val_eq]
        have hlt : (b.val[31]'hbl).val < 256 := by
          have := (b.val[31]'hbl).bv.isLt
          simpa using this
        rw [Nat.mod_eq_of_lt]
        have hpow : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
          change 256 ≤ 2 ^ System.Platform.numBits
          rcases System.Platform.numBits_eq with hh | hh <;> (rw [hh]; decide)
        exact lt_of_lt_of_le hlt hpow
      rw [hi]
      simp only [bind_ok]
      let k : Usize := UScalar.mk (ty := .Usize) (BitVec.ofNat _ (31 - i.val))
      have hk_val : k.val = 31 - i.val := by
        change (BitVec.ofNat UScalarTy.Usize.numBits (31 - i.val)).toNat = 31 - i.val
        rw [BitVec.toNat_ofNat]
        have hpow : 31 < 2 ^ UScalarTy.Usize.numBits := by
          change 31 < 2 ^ System.Platform.numBits
          rcases System.Platform.numBits_eq with hh | hh <;> (rw [hh]; decide)
        exact Nat.mod_eq_of_lt (by omega)
      have hsub : (31#usize - i : RustM Usize) = ok k := by
        change UScalar.sub 31#usize i = _
        rw [UScalar.sub]
        have hlt : ¬ (31#usize).val < i.val := by
          change ¬ (31:Nat) < i.val
          omega
        rw [ite_eq_right hlt]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        rw [hk_val]
        change (BitVec.ofNat UScalarTy.Usize.numBits (31 - i.val)).toNat = 31 - i.val
        rw [BitVec.toNat_ofNat]
        have hpow : 31 < 2 ^ UScalarTy.Usize.numBits := by
          change 31 < 2 ^ System.Platform.numBits
          rcases System.Platform.numBits_eq with hh | hh <;> (rw [hh]; decide)
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]
      simp only [bind_ok]
      have hklt : k.val < 32 := by rw [hk_val]; omega
      have hkl : k.val < x.val.length := by rw [size_eq]; omega
      have hkx : x.index_usize k = ok (x.val[k.val]'hkl) := by
        simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hkl]
      rw [hkx]
      simp only [bind_ok]
      have hfill : (if (x.val[k.val]'hkl) ≥ 128#u8 then (ok 255#u8 : RustM U8)
          else ok 0#u8) =
          ok (if 128 ≤ (x.val[k.val]'hkl).val then 255#u8 else 0#u8) := by
        by_cases h128 : (x.val[k.val]'hkl) ≥ 128#u8
        · have h128' : 128 ≤ (x.val[k.val]'hkl).val := by
            rw [ge_iff_le, UScalar.le_equiv] at h128; exact h128
          rw [if_pos h128, if_pos h128']
        · have h128' : ¬ 128 ≤ (x.val[k.val]'hkl).val := by
            intro hc; apply h128; rw [ge_iff_le, UScalar.le_equiv]; exact hc
          rw [if_neg h128, if_neg h128']
      rw [hfill]
      simp only [bind_ok]
      let fill : U8 := if 128 ≤ (x.val[k.val]'hkl).val then 255#u8 else 0#u8
      obtain ⟨r, hr, hres⟩ := loop1_agrees k fill x 0#usize (by simp)
      have hr' : evm_ref.signextend_word_loop1
          { start := 0#usize, «end» := 32#usize } k fill x = ok r := by
        simpa [rangeFrom] using hr
      refine ⟨r, hr', ?_⟩
      have hget := hres
      have hlenr : r.val.length = 32 := size_eq r
      have hlist := list_eq_of_getElem? r.val hlenr k.val (by omega) fill x (size_eq x)
        (by
          intro i hi
          have h := hget i hi
          rw [h]
          by_cases hik : i < k.val
          · rw [if_pos (by simp [hik]), if_pos hik]
          · rw [if_neg (by simp [hik]), if_neg hik])
      have hhi_eq : (b.val.getD 31 0#u8).val = i.val := by
        rw [← hhi_val, hi_val]
      have hk_eq : 31 - (b.val.getD 31 0#u8).val = k.val := by
        rw [hhi_eq, hk_val, hi_val]
      have hk_eq2 : k.val = 31 - (b.val.getD 31 0#u8).val := hk_eq.symm
      have hkx' : x.val.getD k.val 0#u8 = x.val[k.val]'hkl := getD_eq_val x k.val hkl
      unfold signextSpec
      rw [if_pos hall, if_neg (by omega : ¬ 31 ≤ (b.val.getD 31 0#u8).val)]
      have hfill_eq : fill = (if 128 ≤ (x.val.getD (31 - (b.val.getD 31 0#u8).val) 0#u8).val
          then 255#u8 else 0#u8) := by
        simp only [fill, hk_eq, hkx']
      have hk_eq3 : (31 - (b.val.getD 31 0#u8).val) = k.val := hk_eq
      have hfill3 : fill = (if 128 ≤ (x.val.getD (k.val) 0#u8).val then 255#u8 else 0#u8) := by
        simp only [fill, hkx']
      dsimp only
      rw [hk_eq3, ← hfill3]
      exact hlist
  · have hnonzero : (high != 0#u8) = true := by
      have : high ≠ 0#u8 := hun
      simp [bne_iff_ne, this]
    rw [if_pos (by simp [hnonzero])]
    refine ⟨x, rfl, ?_⟩
    unfold signextSpec
    have hall_false : ¬ ((List.range 31).all
        (fun j => (b.val.getD j 0#u8).val == 0) = true) := by
      intro h
      exact hun (hhigh_iff.mpr (hall_iff.mp h))
    rw [if_neg hall_false]

end PicoEvm.SignExtendReference
