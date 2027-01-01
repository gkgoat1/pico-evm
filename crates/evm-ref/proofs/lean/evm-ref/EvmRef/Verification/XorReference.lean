module

public import EvmRef.Verification.ThumbSub

@[expose] public section

namespace PicoEvm.XorReference

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.AddReference (WordBytes bytes decode decode_value)

abbrev Range := core.ops.range.Range Usize
def rangeFrom (n : Usize) : Range := ⟨n, 32#usize⟩
abbrev next := core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.Usize.Insts.CoreIterRangeStep

def xorBytes (xs ys : List (BitVec 8)) : List (BitVec 8) :=
  (xs.zip ys).map (fun p => p.1 ^^^ p.2)

public theorem next32 : next (rangeFrom 32#usize) = ok (.none, rangeFrom 32#usize) := by
  simp [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next, rangeFrom, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd]

public theorem next_lt (n : Usize) (hn : n.val < 32) :
    next (rangeFrom n) = ok (.some n, rangeFrom (n.wrapping_add 1#usize)) := by
  have hcmp : compare n.val 32 = .lt := Nat.compare_eq_lt.mpr hn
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
  simp [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next, rangeFrom, core.Usize.Insts.CoreIterRangeStep,
    core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hcmp,
    core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from,
    core.convert.From.Blanket.from, core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, hpair,
    core.Usize.Insts.CoreCloneClone.clone]

public theorem next_val (n : Usize) (hn : n.val < 32) : (n.wrapping_add 1#usize).val = n.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  rw [UScalar.size_UScalarTyUsize, Usize.size]
  have hm : Usize.max = 2^Usize.numBits - 1 := by rw [Usize.max]
  have hone : (1#usize).val = 1 := by decide
  rw [hone]
  have hmax : Usize.max = 2^Usize.numBits - 1 := by rw [Usize.max]
  have hnmax : n.val ≤ Usize.max := by scalar_tac
  have hpow : 32 < 2^Usize.numBits := by
    have hu : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
      rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    rcases hu with hu | hu <;> simp [hu]
  omega

public theorem body (a b out out1 : WordBytes) (n : Usize) (ai bi d : U8)
    (hnext : next (rangeFrom n) = ok (.some n, rangeFrom (n.wrapping_add 1#usize)))
    (ha : a.index_usize n = ok ai) (hb : b.index_usize n = ok bi)
    (hd : d.bv = ai.bv ^^^ bi.bv) (hu : out.update n d = ok out1) :
    evm_ref.xor_word_loop.body a b (rangeFrom n) out =
      ok (ControlFlow.cont (rangeFrom (n.wrapping_add 1#usize), out1)) := by
  have hd' : lift (ai ^^^ bi) = ok d := by
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    change (ai.bv ^^^ bi.bv).toNat = d.bv.toNat
    rw [hd]
  simp [evm_ref.xor_word_loop.body, hnext, ha, hb, hd', hu]

private theorem take_set (out : WordBytes) (n : Usize) (d : U8) (hn : n.val < 32) :
    (bytes (out.set n d)).take (n.val + 1) = (bytes out).take n.val ++ [d.bv] := by
  have ho : n.val < out.val.length := by rwa [out.property]
  unfold bytes
  rw [Aeneas.Std.Array.set_val_eq, List.take_succ_eq_append_getElem]
  · rw [← List.map_take, List.take_set_of_le (i := n.val) (j := n.val) (Nat.le_refl n.val)]
    simp [List.getElem_set_self]
  · simp [PicoEvm.AddReference.size]
    omega

private theorem xorBytes_drop_succ (a b : WordBytes) (n : Nat) (ai bi : U8)
    (ha : n < a.val.length) (hb : n < b.val.length)
    (hai : ai = a.val[n]) (hbi : bi = b.val[n]) :
    xorBytes ((bytes a).drop n) ((bytes b).drop n) =
      (ai.bv ^^^ bi.bv) :: xorBytes ((bytes a).drop (n+1)) ((bytes b).drop (n+1)) := by
  unfold bytes xorBytes
  rw [← List.map_drop, ← List.map_drop, List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
  simp only [List.map_cons, List.getElem_map, List.zip_cons_cons, List.cons.injEq]
  refine ⟨?_, ?_⟩
  · rw [hai, hbi]
  · rw [← List.map_drop, ← List.map_drop]

public theorem xor_loop (a b : WordBytes) (n : Usize) (hn : n.val ≤ 32) (out : WordBytes) :
    ∃ result, evm_ref.xor_word_loop (rangeFrom n) a b out = ok result ∧
      bytes result = (bytes out).take n.val ++ xorBytes ((bytes a).drop n.val) ((bytes b).drop n.val) := by
  unfold evm_ref.xor_word_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst n
    refine ⟨out, ?_, ?_⟩
    · simp [evm_ref.xor_word_loop.body, next32]
    · simp [xorBytes, bytes, PicoEvm.AddReference.size]
  · have hlt : n.val < 32 := by omega
    let n1 := n.wrapping_add 1#usize
    have hn1 : n1.val = n.val + 1 := next_val n hlt
    have ha : n.val < a.val.length := by rwa [a.property]
    have hb : n.val < b.val.length := by rwa [b.property]
    have ho : n.val < out.val.length := by rwa [out.property]
    have hnext : next (rangeFrom n) = ok (.some n, rangeFrom n1) := next_lt n hlt
    have hreada : a.index_usize n = ok a.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem ha]
    have hreadb : b.index_usize n = ok b.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hb]
    let d : U8 := UScalar.mk (ty := .U8) (a.val[n.val].bv ^^^ b.val[n.val].bv)
    have hd : d.bv = a.val[n.val].bv ^^^ b.val[n.val].bv := rfl
    have hu : out.update n d = ok (out.set n d) := by
      simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
    have hbody := body a b out (out.set n d) n a.val[n.val] b.val[n.val] d hnext hreada hreadb hd hu
    have hn1le : n1.val ≤ 32 := by omega
    obtain ⟨r, hr, hbytes⟩ := xor_loop a b n1 hn1le (out.set n d)
    refine ⟨r, ?_, ?_⟩
    · simpa [hbody, evm_ref.xor_word_loop] using hr
    · rw [hbytes, hn1, take_set out n d hlt,
        xorBytes_drop_succ a b n.val a.val[n.val] b.val[n.val] ha hb rfl rfl, hd]
      simp [List.append_assoc]
termination_by 32 - n.val
decreasing_by
  show 32 - n1.val < 32 - n.val
  omega

public theorem xor_word_agrees (a b : WordBytes) :
    ∃ result, evm_ref.xor_word a b = ok result ∧ bytes result = xorBytes (bytes a) (bytes b) := by
  obtain ⟨r, hr, hbytes⟩ := xor_loop a b 0#usize (by simp) (Aeneas.Std.Array.repeat 32#usize 0#u8)
  refine ⟨r, ?_, ?_⟩
  · unfold evm_ref.xor_word
    rw [PicoEvm.MulReference.repeat_zero]
    rw [bind_ok]
    exact hr
  · simpa using hbytes

private theorem xorBytes_length (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    (xorBytes xs ys).length = xs.length := by
  simp [xorBytes, h]

theorem fromLEBytes_xor (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    BitVec.fromLEBytes (xorBytes xs ys) =
      BitVec.cast (by rw [xorBytes_length xs ys h])
        ((BitVec.fromLEBytes xs) ^^^
          (BitVec.cast (by rw [h] : 8 * ys.length = 8 * xs.length) (BitVec.fromLEBytes ys))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_xor]
  have hlx : i < 8 * xs.length := by
    have hlen := xorBytes_length xs ys h
    rw [hlen] at hi
    exact hi
  have hly : i < 8 * ys.length := by omega
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hlx,
    BitVec.getLsbD_eq_getElem hly]
  rw [BitVec.fromLEBytes_getElem _ _ hi, BitVec.fromLEBytes_getElem _ _ hlx,
    BitVec.fromLEBytes_getElem _ _ hly]
  simp only [xorBytes]
  have hbyte : i / 8 < xs.length := by omega
  have hbytey : i / 8 < ys.length := by omega
  have hz : i / 8 < (xs.zip ys).length := by simp [h]; omega
  rw [List.getElem_map, List.getElem_zip]
  change (xs[i / 8] ^^^ ys[i / 8]).getLsbD (i % 8) = _
  rw [BitVec.getLsbD_xor]
  rfl

private theorem xorBytes_reverse (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    (xorBytes xs ys).reverse = xorBytes xs.reverse ys.reverse := by
  unfold xorBytes
  rw [← List.map_reverse]
  congr 1
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using h
      simp only [List.zip_cons_cons, List.reverse_cons]
      rw [List.zip_append]
      · rw [← ih ys hlen]
        simp
      · simpa using hlen

private theorem fromBEBytes_xor (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    BitVec.fromBEBytes (xorBytes xs ys) =
      BitVec.cast (by rw [xorBytes_length xs ys h])
        ((BitVec.fromBEBytes xs) ^^^
          (BitVec.cast (by rw [h] : 8 * ys.length = 8 * xs.length) (BitVec.fromBEBytes ys))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_xor]
  have hlx : i < 8 * xs.length := by
    have hlen := xorBytes_length xs ys h
    rw [hlen] at hi
    exact hi
  have hly : i < 8 * ys.length := by omega
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hlx,
    BitVec.getLsbD_eq_getElem hly]
  unfold BitVec.fromBEBytes
  simp only [BitVec.getElem_cast]
  rw [BitVec.fromLEBytes_getElem _ _ (by simpa using hi),
    BitVec.fromLEBytes_getElem _ _ (by simpa using hlx),
    BitVec.fromLEBytes_getElem _ _ (by simpa using hly)]
  have hrev : (xorBytes xs ys).reverse = xorBytes xs.reverse ys.reverse := xorBytes_reverse xs ys h
  simp only [hrev]
  have hbyte : i / 8 < xs.length := by omega
  have hbytey : i / 8 < ys.length := by omega
  have hz : i / 8 < (xs.reverse.zip ys.reverse).length := by simp; omega
  have hrx : i / 8 < xs.reverse.length := by simpa using hbyte
  have hry : i / 8 < ys.reverse.length := by simpa using hbytey
  unfold xorBytes
  rw [List.getElem_map, List.getElem_zip]
  change (xs.reverse[i / 8]'hrx ^^^ ys.reverse[i / 8]'hry).getLsbD (i % 8) = _
  rw [BitVec.getLsbD_xor]
  rfl

/-- The complete extracted XOR word operation agrees with 256-bit bitwise XOR. -/
public theorem xor_word_word (a b : WordBytes) :
    ∃ result, evm_ref.xor_word a b = ok result ∧ decode result = decode a ^^^ decode b := by
  obtain ⟨r, hr, hbytes⟩ := xor_word_agrees a b
  have hl : (bytes a).length = (bytes b).length := by simp [bytes]
  have hx := fromBEBytes_xor (bytes a) (bytes b) hl
  have hlen : (xorBytes (bytes a) (bytes b)).length = 32 := by
    rw [xorBytes_length _ _ hl]
    simp [bytes]
  refine ⟨r, hr, ?_⟩
  unfold decode
  rw [hbytes]
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_cast, BitVec.toNat_xor]
  have ha : (BitVec.fromBEBytes (bytes a)).toNat < 2 ^ 256 := by
    simpa [bytes] using (BitVec.fromBEBytes (bytes a)).isLt
  have hb : (BitVec.fromBEBytes (bytes b)).toNat < 2 ^ 256 := by
    simpa [bytes] using (BitVec.fromBEBytes (bytes b)).isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)]

end PicoEvm.XorReference
