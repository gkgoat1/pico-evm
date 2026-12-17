module

public import EvmRef.Verification.ThumbAdd

@[expose] public section
open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.AddReference

private abbrev ReverseRange := core.iter.adapters.rev.Rev (core.ops.range.Range Usize)

private def reverseTo (n : Usize) : ReverseRange := ⟨⟨0#usize, n⟩⟩

private abbrev next := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator
    core.Usize.Insts.CoreIterRangeStep)

private theorem next_zero : next (reverseTo 0#usize) = ok (.None, reverseTo 0#usize) := by
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator,
    core.IteratorRange.next_back, reverseTo, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd]

private theorem next_sub (n : Usize) (hn : 0 < n.val) :
    next (reverseTo n) = ok (.Some (n.wrapping_sub 1#usize), reverseTo (n.wrapping_sub 1#usize)) := by
  have hcmp : compare 0 n.val = .lt := Nat.compare_eq_lt.mpr hn
  have hno : n.val ≠ 0 := Nat.ne_of_gt hn
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator,
    core.IteratorRange.next_back, reverseTo, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hcmp,
    core.Usize.Insts.CoreIterRangeStep.backward_checked, core.convert.TryFromUTInfallible.Blanket.try_from,
    core.convert.From.Blanket.from, core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_usize, uoverflowing_sub, hno, Usize.wrapping_sub,
    UScalar.wrapping_sub]

abbrev WordBytes := Aeneas.Std.Array U8 32#usize

def bytes (a : WordBytes) : List (BitVec 8) := a.val.map U8.bv

def pairs (a b : WordBytes) (n : Nat) : List (BitVec 8 × BitVec 8) :=
  ((bytes a).take n).reverse.zip ((bytes b).take n).reverse

private theorem size (a : WordBytes) : a.val.length = 32 := a.property

private theorem next_val (n : Usize) (h : 0 < n.val) :
    (n.wrapping_sub 1#usize).val = n.val - 1 := by
  have hle : (1#usize).bv ≤ n.bv := by
    change 1 ≤ n.val
    omega
  have he := BitVec.toNat_sub_of_le hle
  rw [← Usize.wrapping_sub_bv_eq] at he
  exact he

private theorem pairs_succ (a b : WordBytes) (i : Nat) (hi : i < 32) :
    pairs a b (i + 1) = (a.val[i]'(by rw [size]; exact hi) |>.bv,
      b.val[i]'(by rw [size]; exact hi) |>.bv) :: pairs a b i := by
  unfold pairs bytes
  have ha : i < (a.val.map U8.bv).length := by simpa [size] using hi
  have hb : i < (b.val.map U8.bv).length := by simpa [size] using hi
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb]
  simp

private theorem updated_suffix (out : WordBytes) (i : Usize) (hi : i.val < 32) (d : U8) :
    ((bytes (out.set i d)).drop i.val).reverse =
      ((bytes out).drop (i.val + 1)).reverse ++ [d.bv] := by
  unfold bytes
  rw [Aeneas.Std.Array.set_val_eq, ← List.map_drop, ← List.map_drop]
  have h : i.val < (out.val.set i.val d).length := by simpa [size] using hi
  rw [List.drop_eq_getElem_cons h, List.getElem_set_self, List.drop_set_of_lt (by omega)]
  simp

private theorem loop_correct (a b : WordBytes) (n : Usize) (hn : n.val ≤ 32)
    (out : WordBytes) (c : U16) (hc : c.val ≤ 1) :
    ∃ result, evm_ref.wrapping_add_loop (reverseTo n) a b out c = ok result ∧
      (bytes result).reverse = ((bytes out).drop n.val).reverse ++
        (ThumbAdd.addDigits (pairs a b n.val) c.val).1 := by
  unfold evm_ref.wrapping_add_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 0
  · have hn' : n = 0#usize := by scalar_tac
    subst n
    refine ⟨out, ?_, ?_⟩
    · simp [evm_ref.wrapping_add_loop.body, next_zero]
    · simp [pairs, ThumbAdd.addDigits]
  · let i := n.wrapping_sub 1#usize
    have hi : i.val + 1 = n.val := by
      have he : i.val = n.val - 1 := next_val n (by omega)
      omega
    have hidx : i.val < 32 := by omega
    have ha : i.val < a.val.length := by rwa [size]
    have hb : i.val < b.val.length := by rwa [size]
    have ho : i.val < out.val.length := by rwa [size]
    obtain ⟨⟨d, c'⟩, hd, hlo, hhi⟩ := ThumbAdd.extracted_digit_agrees a.val[i.val] b.val[i.val] c hc
    dsimp only at hlo hhi
    have hc' : c'.val ≤ 1 := hhi.trans_le (ThumbAdd.digit_correct _ _ _ hc).2
    obtain ⟨r, hr, hbytes⟩ := loop_correct a b i (by omega) (out.set i d) c' hc'
    refine ⟨r, ?_, ?_⟩
    · have hnext : next (reverseTo n) = ok (.Some i, reverseTo i) := next_sub n (by omega)
      have hupdate : out.update i d = ok (out.set i d) := by
        simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
      have hbody : evm_ref.wrapping_add_loop.body a b (reverseTo n) out c =
          ok (ControlFlow.cont (reverseTo i, out.set i d, c')) := by
        simp [evm_ref.wrapping_add_loop.body, hnext, Aeneas.Std.Array.index_usize,
          List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hd, hupdate]
      simpa [hbody, evm_ref.wrapping_add_loop] using hr
    · rw [hbytes, updated_suffix out i hidx d, ← hi, pairs_succ a b i.val hidx]
      simp only [ThumbAdd.addDigits, hlo, hhi, List.append_assoc, List.singleton_append]
termination_by n.val
decreasing_by
  change i.val < n.val
  omega

/-- The complete extracted word operation agrees with the Thumb arithmetic
loop on its 32 input pairs, read from the least significant byte upwards. -/
theorem wrapping_add_agrees (a b : WordBytes) :
    ∃ result, evm_ref.wrapping_add a b = ok result ∧
      (bytes result).reverse = (ThumbAdd.addDigits (pairs a b 32) 0).1 := by
  obtain ⟨out, hout⟩ : ∃ out, evm_ref.word_u8 0#u8 = ok out := ⟨_, rfl⟩
  obtain ⟨r, hr, hbytes⟩ := loop_correct a b 32#usize (by simp) out 0#u16 (by simp)
  refine ⟨r, ?_, ?_⟩
  · unfold evm_ref.wrapping_add
    simp [hout, core.iter.traits.iterator.Iterator.rev.default, core.iter.adapters.rev.Rev.new]
    exact hr
  · simpa [bytes, size] using hbytes

private theorem fromLEBytes_value (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes bs).toNat = ThumbAdd.value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 2^8 := b.isLt
    have hv := (BitVec.fromLEBytes bs).isLt
    have hw : 8 * bs.length + 8 = 8 * (b :: bs).length := by simp [Nat.mul_add]
    have hshift : (BitVec.fromLEBytes bs).toNat * 2^8 < 2^(8 * (b :: bs).length) := by
      rw [← hw, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (by decide)
    rw [BitVec.fromLEBytes.eq_2, BitVec.toNat_or,
      BitVec.toNat_setWidth_of_le (by simp), BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le (by simp [Nat.mul_add])]
    rw [Nat.mod_eq_of_lt (by rwa [Nat.shiftLeft_eq]), Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, ThumbAdd.value, ← ih]
    omega

/-- Big-endian decoding of a reference word, independent of the ADD loop. -/
def decode (a : WordBytes) : BitVec 256 := (BitVec.fromBEBytes (bytes a)).setWidth 256

private theorem decode_value (a : WordBytes) :
    decode a = BitVec.ofNat 256 (ThumbAdd.value (bytes a).reverse) := by
  apply BitVec.eq_of_toNat_eq
  simp only [decode, BitVec.toNat_setWidth, BitVec.fromBEBytes, BitVec.toNat_cast,
    fromLEBytes_value, BitVec.toNat_ofNat]

/-- The extracted ADD word result decodes to standard 256-bit modular addition. -/
theorem wrapping_add_word (a b : WordBytes) :
    ∃ result, evm_ref.wrapping_add a b = ok result ∧ decode result = decode a + decode b := by
  obtain ⟨r, hr, he⟩ := wrapping_add_agrees a b
  have hl (w : WordBytes) : (bytes w).length = 32 := by simp [bytes]
  have hp : pairs a b 32 = (bytes a).reverse.zip (bytes b).reverse := by
    unfold pairs
    rw [← hl a, List.take_length, List.take_of_length_le (by rw [hl b, hl a])]
  have hlen (w : WordBytes) : (bytes w).reverse.length = 32 := by simpa using hl w
  have h := ThumbAdd.addDigits_word (pairs a b 32) (by simp [hp, hlen])
  refine ⟨r, hr, ?_⟩
  rw [decode_value r, he, h, hp, List.map_fst_zip (by simp [hlen]),
    List.map_snd_zip (by simp [hlen]), ← decode_value, ← decode_value]

end PicoEvm.AddReference
