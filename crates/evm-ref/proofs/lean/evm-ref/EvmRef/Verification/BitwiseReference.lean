module

public import EvmRef.Verification.XorReference

/-!
# The AND and OR reference projections

`and_word` and `or_word` in the extracted reference are byte-wise
operations over a forward range loop, identical in shape to `xor_word`.
-/

@[expose] public section

namespace PicoEvm.BitwiseReference

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.AddReference (WordBytes bytes decode decode_value)
open PicoEvm.XorReference (rangeFrom next next32 next_lt next_val)

abbrev Range := core.ops.range.Range Usize

def zipBytes (bo : BitVec 8 → BitVec 8 → BitVec 8)
    (xs ys : List (BitVec 8)) : List (BitVec 8) :=
  (xs.zip ys).map (fun p => bo p.1 p.2)

private theorem zipBytes_drop_succ (bo : BitVec 8 → BitVec 8 → BitVec 8)
    (a b : WordBytes) (n : Nat) (ai bi : U8)
    (ha : n < a.val.length) (hb : n < b.val.length)
    (hai : ai = a.val[n]) (hbi : bi = b.val[n]) :
    zipBytes bo ((bytes a).drop n) ((bytes b).drop n) =
      bo ai.bv bi.bv :: zipBytes bo ((bytes a).drop (n+1)) ((bytes b).drop (n+1)) := by
  unfold zipBytes bytes
  rw [← List.map_drop, ← List.map_drop,
    List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
  simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
  refine ⟨?_, ?_⟩
  · rw [hai, hbi]
  · rw [← List.map_drop, ← List.map_drop]

private theorem take_set (out : WordBytes) (n : Usize) (d : U8) (hn : n.val < 32) :
    (bytes (out.set n d)).take (n.val + 1) = (bytes out).take n.val ++ [d.bv] := by
  have ho : n.val < out.val.length := by rwa [out.property]
  unfold bytes
  rw [Aeneas.Std.Array.set_val_eq, List.take_succ_eq_append_getElem]
  · rw [← List.map_take, List.take_set_of_le (i := n.val) (j := n.val) (Nat.le_refl n.val)]
    simp [List.getElem_set_self]
  · simpa using hn

private theorem and_body (a b : WordBytes) (n : Usize) (out out1 : WordBytes) (ai bi d : U8)
    (hnext : next (rangeFrom n) = ok (.some n, rangeFrom (n.wrapping_add 1#usize)))
    (ha : a.index_usize n = ok ai) (hb : b.index_usize n = ok bi)
    (hd : d.bv = ai.bv &&& bi.bv) (hu : out.update n d = ok out1) :
    evm_ref.and_word_loop.body a b (rangeFrom n) out =
      ok (ControlFlow.cont (rangeFrom (n.wrapping_add 1#usize), out1)) := by
  have hd' : lift (ai &&& bi) = ok d := by
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    change (ai.bv &&& bi.bv).toNat = d.bv.toNat
    rw [hd]
  simp [evm_ref.and_word_loop.body, hnext, ha, hb, hd', hu]

private theorem or_body (a b : WordBytes) (n : Usize) (out out1 : WordBytes) (ai bi d : U8)
    (hnext : next (rangeFrom n) = ok (.some n, rangeFrom (n.wrapping_add 1#usize)))
    (ha : a.index_usize n = ok ai) (hb : b.index_usize n = ok bi)
    (hd : d.bv = ai.bv ||| bi.bv) (hu : out.update n d = ok out1) :
    evm_ref.or_word_loop.body a b (rangeFrom n) out =
      ok (ControlFlow.cont (rangeFrom (n.wrapping_add 1#usize), out1)) := by
  have hd' : lift (ai ||| bi) = ok d := by
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    change (ai.bv ||| bi.bv).toNat = d.bv.toNat
    rw [hd]
  simp [evm_ref.or_word_loop.body, hnext, ha, hb, hd', hu]

/-- The extracted `and_word` loop agrees with byte-wise AND. -/
private theorem and_loop (a b : WordBytes) (n : Usize) (hn : n.val ≤ 32) (out : WordBytes) :
    ∃ result, evm_ref.and_word_loop (rangeFrom n) a b out = ok result ∧
      bytes result = (bytes out).take n.val ++
        zipBytes (fun x y => x &&& y) ((bytes a).drop n.val) ((bytes b).drop n.val) := by
  unfold evm_ref.and_word_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst n
    refine ⟨out, ?_, ?_⟩
    · simp [evm_ref.and_word_loop.body, next32]
    · simp [zipBytes, bytes]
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
    let d : U8 := UScalar.mk (ty := .U8) (a.val[n.val].bv &&& b.val[n.val].bv)
    have hd : d.bv = a.val[n.val].bv &&& b.val[n.val].bv := rfl
    have hu : out.update n d = ok (out.set n d) := by
      simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
    have hbody := and_body a b n out (out.set n d) a.val[n.val] b.val[n.val] d hnext hreada hreadb hd hu
    have hn1le : n1.val ≤ 32 := by omega
    obtain ⟨r, hr, hbytes⟩ := and_loop a b n1 hn1le (out.set n d)
    refine ⟨r, ?_, ?_⟩
    · simpa [hbody, evm_ref.and_word_loop] using hr
    · rw [hbytes, hn1, take_set out n d hlt,
        zipBytes_drop_succ (fun x y => x &&& y) a b n.val a.val[n.val] b.val[n.val] ha hb rfl rfl, hd]
      simp [List.append_assoc]
termination_by 32 - n.val
decreasing_by
  show 32 - n1.val < 32 - n.val
  omega

/-- The extracted `or_word` loop agrees with byte-wise OR. -/
private theorem or_loop (a b : WordBytes) (n : Usize) (hn : n.val ≤ 32) (out : WordBytes) :
    ∃ result, evm_ref.or_word_loop (rangeFrom n) a b out = ok result ∧
      bytes result = (bytes out).take n.val ++
        zipBytes (fun x y => x ||| y) ((bytes a).drop n.val) ((bytes b).drop n.val) := by
  unfold evm_ref.or_word_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst n
    refine ⟨out, ?_, ?_⟩
    · simp [evm_ref.or_word_loop.body, next32]
    · simp [zipBytes, bytes]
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
    let d : U8 := UScalar.mk (ty := .U8) (a.val[n.val].bv ||| b.val[n.val].bv)
    have hd : d.bv = a.val[n.val].bv ||| b.val[n.val].bv := rfl
    have hu : out.update n d = ok (out.set n d) := by
      simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
    have hbody := or_body a b n out (out.set n d) a.val[n.val] b.val[n.val] d hnext hreada hreadb hd hu
    have hn1le : n1.val ≤ 32 := by omega
    obtain ⟨r, hr, hbytes⟩ := or_loop a b n1 hn1le (out.set n d)
    refine ⟨r, ?_, ?_⟩
    · simpa [hbody, evm_ref.or_word_loop] using hr
    · rw [hbytes, hn1, take_set out n d hlt,
        zipBytes_drop_succ (fun x y => x ||| y) a b n.val a.val[n.val] b.val[n.val] ha hb rfl rfl, hd]
      simp [List.append_assoc]
termination_by 32 - n.val
decreasing_by
  show 32 - n1.val < 32 - n.val
  omega

private theorem zipBytes_length (bo : BitVec 8 → BitVec 8 → BitVec 8)
    (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    (zipBytes bo xs ys).length = xs.length := by
  simp [zipBytes, h]

private theorem zipBytes_reverse (bo : BitVec 8 → BitVec 8 → BitVec 8)
    (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    (zipBytes bo xs ys).reverse = zipBytes bo xs.reverse ys.reverse := by
  unfold zipBytes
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

private theorem fromBEBytes_and (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    BitVec.fromBEBytes (zipBytes (fun x y => x &&& y) xs ys) =
      BitVec.cast (by rw [zipBytes_length _ xs ys h])
        ((BitVec.fromBEBytes xs) &&&
          (BitVec.cast (by rw [h] : 8 * ys.length = 8 * xs.length) (BitVec.fromBEBytes ys))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_and]
  have hlx : i < 8 * xs.length := by
    have hlen := zipBytes_length (fun x y => x &&& y) xs ys h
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
  have hrev : (zipBytes (fun x y => x &&& y) xs ys).reverse =
      zipBytes (fun x y => x &&& y) xs.reverse ys.reverse := zipBytes_reverse _ xs ys h
  simp only [hrev]
  have hbyte : i / 8 < xs.length := by omega
  have hbytey : i / 8 < ys.length := by omega
  have hrx : i / 8 < xs.reverse.length := by simpa using hbyte
  have hry : i / 8 < ys.reverse.length := by simpa using hbytey
  unfold zipBytes
  rw [List.getElem_map, List.getElem_zip]
  change (xs.reverse[i / 8]'hrx &&& ys.reverse[i / 8]'hry).getLsbD (i % 8) = _
  rw [BitVec.getLsbD_and]
  rfl

private theorem fromBEBytes_or (xs ys : List (BitVec 8)) (h : xs.length = ys.length) :
    BitVec.fromBEBytes (zipBytes (fun x y => x ||| y) xs ys) =
      BitVec.cast (by rw [zipBytes_length _ xs ys h])
        ((BitVec.fromBEBytes xs) |||
          (BitVec.cast (by rw [h] : 8 * ys.length = 8 * xs.length) (BitVec.fromBEBytes ys))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_or]
  have hlx : i < 8 * xs.length := by
    have hlen := zipBytes_length (fun x y => x ||| y) xs ys h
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
  have hrev : (zipBytes (fun x y => x ||| y) xs ys).reverse =
      zipBytes (fun x y => x ||| y) xs.reverse ys.reverse := zipBytes_reverse _ xs ys h
  simp only [hrev]
  have hbyte : i / 8 < xs.length := by omega
  have hbytey : i / 8 < ys.length := by omega
  have hrx : i / 8 < xs.reverse.length := by simpa using hbyte
  have hry : i / 8 < ys.reverse.length := by simpa using hbytey
  unfold zipBytes
  rw [List.getElem_map, List.getElem_zip]
  change (xs.reverse[i / 8]'hrx ||| ys.reverse[i / 8]'hry).getLsbD (i % 8) = _
  rw [BitVec.getLsbD_or]
  rfl

/-- The complete extracted AND word operation agrees with 256-bit bitwise AND. -/
public theorem and_word_word (a b : WordBytes) :
    ∃ result, evm_ref.and_word a b = ok result ∧ decode result = decode a &&& decode b := by
  have hloop := and_loop a b 0#usize (by simp) (Aeneas.Std.Array.repeat 32#usize 0#u8)
  obtain ⟨r, hr, hbytes⟩ := hloop
  have hr' : evm_ref.and_word a b = ok r := by
    unfold evm_ref.and_word
    rw [PicoEvm.MulReference.repeat_zero, bind_ok]
    simpa [rangeFrom] using hr
  have hbytes' : bytes r = zipBytes (fun x y => x &&& y) (bytes a) (bytes b) := by
    simpa using hbytes
  refine ⟨r, hr', ?_⟩
  have hl : (bytes a).length = (bytes b).length := by simp [bytes]
  have hbe := fromBEBytes_and (bytes a) (bytes b) hl
  unfold decode
  rw [hbytes', hbe]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_cast, BitVec.toNat_and]
  have ha : (BitVec.fromBEBytes (bytes a)).toNat < 2 ^ 256 := by
    simpa [bytes] using (BitVec.fromBEBytes (bytes a)).isLt
  have hb : (BitVec.fromBEBytes (bytes b)).toNat < 2 ^ 256 := by
    simpa [bytes] using (BitVec.fromBEBytes (bytes b)).isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow (BitVec.fromBEBytes (bytes a)).toNat hb)

public theorem or_word_word (a b : WordBytes) :
    ∃ result, evm_ref.or_word a b = ok result ∧ decode result = decode a ||| decode b := by
  have hloop := or_loop a b 0#usize (by simp) (Aeneas.Std.Array.repeat 32#usize 0#u8)
  obtain ⟨r, hr, hbytes⟩ := hloop
  have hr' : evm_ref.or_word a b = ok r := by
    unfold evm_ref.or_word
    rw [PicoEvm.MulReference.repeat_zero, bind_ok]
    simpa [rangeFrom] using hr
  have hbytes' : bytes r = zipBytes (fun x y => x ||| y) (bytes a) (bytes b) := by
    simpa using hbytes
  refine ⟨r, hr', ?_⟩
  have hl : (bytes a).length = (bytes b).length := by simp [bytes]
  have hbe := fromBEBytes_or (bytes a) (bytes b) hl
  unfold decode
  rw [hbytes', hbe]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_cast, BitVec.toNat_or]
  have ha : (BitVec.fromBEBytes (bytes a)).toNat < 2 ^ 256 := by
    simpa [bytes] using (BitVec.fromBEBytes (bytes a)).isLt
  have hb : (BitVec.fromBEBytes (bytes b)).toNat < 2 ^ 256 := by
    simpa [bytes] using (BitVec.fromBEBytes (bytes b)).isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)

end PicoEvm.BitwiseReference
