module

public import EvmRef.Verification.ThumbMul

@[expose] public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.MulReference

private theorem checked {ty : UScalarTy} (n : Nat) (h : UScalar.inBounds ty n) :
    ∃ z : UScalar ty, UScalar.tryMk ty n = ok z ∧ z.val = n := by
  have hs := UScalar.tryMkOpt_eq ty n
  cases he : UScalar.tryMkOpt ty n with
  | none => rw [he] at hs; exact (hs h).elim
  | some z =>
    rw [he] at hs
    exact ⟨z, by simp [UScalar.tryMk, he, ofOption], hs.1⟩

private theorem add {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val < 2^ty.numBits) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val := by
  have hs := UScalar.add_equiv x y
  cases hm : (x + y : RustM (UScalar ty)).match with
  | ok z =>
    rw [hm] at hs
    exact ⟨z, RustM.match.isOk.mp hm, hs.2.1⟩
  | vis e k => cases e; simp_all
  | div => simp_all

/-- The arithmetic fragment of the extracted inner body, after the loads. -/
def digit (acc a b : U8) (carry : U32) : RustM (U8 × U32) := do
  let p ← UScalar.cast .U32 a * UScalar.cast .U32 b
  let s ← UScalar.cast .U32 acc + p
  let t ← s + carry
  let c ← t >>> 8#i32
  ok (UScalar.cast .U8 t, c)

/-- All checked arithmetic succeeds. The new byte and carry represent the
exact accumulated partial product, and the carry bound is inductive. -/
theorem digit_correct (acc a b : U8) (carry : U32) (hc : carry.val ≤ 255) :
    ∃ d c, digit acc a b carry = ok (d, c) ∧
      d.val + 256 * c.val = acc.val + a.val * b.val + carry.val ∧ c.val ≤ 255 := by
  let x := UScalar.cast .U32 a
  let y := UScalar.cast .U32 b
  let v := UScalar.cast .U32 acc
  have ha : a.val < 256 := a.bv.isLt
  have hb : b.val < 256 := b.bv.isLt
  have hv : acc.val < 256 := acc.bv.isLt
  have cast_byte (u : U8) : (UScalar.cast .U32 u).val = u.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    change u.val < 2^32
    have hu : u.val < 256 := u.bv.isLt
    omega
  have hx : x.val = a.val := cast_byte a
  have hy : y.val = b.val := cast_byte b
  have hv' : v.val = acc.val := cast_byte acc
  have hmul := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
  obtain ⟨p, hp, hpv⟩ := checked (ty := .U32) (x.val * y.val) (by rw [hx, hy]; change _ < 2^32; omega)
  have hm : (x * y : RustM U32) = ok p := hp
  obtain ⟨s, hs, hsv⟩ := add v p (by rw [hv', hpv, hx, hy]; change _ < 2^32; omega)
  obtain ⟨t, ht, htv⟩ := add s carry (by rw [hsv, hv', hpv, hx, hy]; change _ < 2^32; omega)
  have hval : t.val = acc.val + a.val * b.val + carry.val := by rw [htv, hsv, hv', hpv, hx, hy]
  let c : U32 := ⟨t.bv >>> 8⟩
  have hshr : (t >>> 8#i32 : RustM U32) = ok c := by
    change UScalar.shiftRight_IScalar t 8#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, c]
  have hcv : c.val = t.val / 256 := by
    change (t.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨UScalar.cast .U8 t, c, ?_, ?_⟩
  · change Aeneas.Std.bind (x * y) (fun p =>
      Aeneas.Std.bind (v + p) (fun s =>
      Aeneas.Std.bind (s + carry) (fun t =>
      Aeneas.Std.bind (t >>> 8#i32) (fun c => ok (UScalar.cast .U8 t, c))))) = _
    erw [hm, bind_ok, hs, bind_ok, ht, bind_ok, hshr, bind_ok]
  · rw [UScalar.cast_val_eq, hcv]
    change t.val % 256 + 256 * (t.val / 256) = _ ∧ t.val / 256 ≤ 255
    omega

abbrev Acc := Aeneas.Std.Array U8 64#usize
open AddReference (WordBytes ReverseRange reverseTo next next_zero next_sub next_val)

private theorem small_usize (n : Nat) (hn : n ≤ 64) : n < 2^UScalarTy.Usize.numBits := by
  change n < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- One extracted inner-loop iteration agrees with the checked digit contract. -/
theorem inner_body (a b : WordBytes) (i n : Usize) (acc : Acc) (carry : U32)
    (hi : i.val < 32) (hn : 0 < n.val) (hn' : n.val ≤ 32) (hc : carry.val ≤ 255) :
    ∃ (k : Usize) (d : U8) (c : U32), k.val = i.val + n.val ∧ c.val ≤ 255 ∧
      (∀ (hk : k.val < acc.val.length), d.val + 256 * c.val =
        acc.val[k.val].val + (a.val[i.val]'(by simpa using hi)).val *
          (b.val[(n.wrapping_sub 1#usize).val]'(by
            have h := next_val n hn
            rw [h]
            have hb : b.val.length = 32 := b.property
            rw [hb]
            omega)).val + carry.val) ∧
      evm_ref.wrapping_mul_loop0_loop0.body a b i (reverseTo n) acc carry =
        ok (.cont (reverseTo (n.wrapping_sub 1#usize), acc.set k d, c)) := by
  let j := n.wrapping_sub 1#usize
  have hj : j.val + 1 = n.val := by
    dsimp [j]
    have h := next_val n hn
    omega
  obtain ⟨ij, hij, hijv⟩ := add i j (small_usize _ (by omega))
  obtain ⟨k, hk, hkv⟩ := add ij 1#usize
      (small_usize _ (by change ij.val + 1 ≤ 64; omega))
  have hkv' : k.val = i.val + n.val := by change k.val = ij.val + 1 at hkv; omega
  have hjU : j.val < 32 := by
    dsimp [j]
    have h := next_val n hn
    omega
  have ha : i.val < a.val.length := by simpa using hi
  have hb : j.val < b.val.length := by
    simpa [WordBytes] using hjU
  have hacc : k.val < acc.val.length := by
    have haLen : acc.val.length = 64 := by simp
    rw [haLen]
    rw [hkv']
    omega
  obtain ⟨d, c, he, hv, hcarry⟩ := digit_correct acc.val[k.val] a.val[i.val] b.val[j.val] carry hc
  have hupdate (x : U8) : acc.update k x = ok (acc.set k x) := by
    simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hacc]
  have readAt {N : Usize} (xs : Aeneas.Std.Array U8 N) (idx : Usize)
      (h : idx.val < xs.val.length) : xs.index_usize idx = ok xs.val[idx.val] := by
    simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem h]
  refine ⟨k, d, c, hkv', hcarry, fun _ => hv, ?_⟩
  have hnext : next (reverseTo n) = ok (some j, reverseTo j) := next_sub n hn
  unfold evm_ref.wrapping_mul_loop0_loop0.body
  simp only [hnext, bind_ok]
  change (do
    let ij' ← i + j
    let k' ← ij' + 1#usize
    let v ← acc.index_usize k'
    let v' ← lift (UScalar.cast .U32 v)
    let x ← a.index_usize i
    let x' ← lift (UScalar.cast .U32 x)
    let y ← b.index_usize j
    let y' ← lift (UScalar.cast .U32 y)
    let p ← x' * y'
    let s ← v' + p
    let t ← s + carry
    let d' ← lift (UScalar.cast .U8 t)
    let out ← acc.update k' d'
    let c' ← t >>> 8#i32
    ok (ControlFlow.cont (reverseTo j, out, c') :
      ControlFlow (ReverseRange × Acc × U32) (Acc × U32))) = _
  simp only [hij, readAt a i ha, readAt b j hb, lift, Bind.bind]
  simp only [hk, readAt acc k hacc, bind_ok, hupdate]
  let finish (p : U8 × U32) : RustM (ControlFlow (ReverseRange × Acc × U32) (Acc × U32)) :=
    ok (.cont (reverseTo j, acc.set k p.1, p.2))
  have h := congrArg (fun m => Aeneas.Std.bind m finish) he
  simpa only [digit, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, finish] using h

/-- The extracted inner loop is total under the byte-sized bounds: every row
iteration succeeds, preserves the 64-byte accumulator shape, and returns a
carry bounded by one byte. This is the composition boundary for the later
word-value theorem. -/
theorem inner_loop_total (a b : WordBytes) (i n : Usize) (acc : Acc) (carry : U32)
    (hi : i.val < 32) (hn : n.val ≤ 32) (hc : carry.val ≤ 255) :
    ∃ out finalCarry,
      evm_ref.wrapping_mul_loop0_loop0 (reverseTo n) a b acc i carry =
        ok (out, finalCarry) ∧ finalCarry.val ≤ 255 := by
  unfold evm_ref.wrapping_mul_loop0_loop0
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 0
  · have hn' : n = 0#usize := UScalar.eq_of_val_eq hn0
    subst n
    refine ⟨acc, carry, ?_, hc⟩
    simp [evm_ref.wrapping_mul_loop0_loop0.body, next_zero]
  · let j := n.wrapping_sub 1#usize
    have hj : j.val + 1 = n.val := by
      dsimp [j]
      have h := next_val n (by omega)
      omega
    have hjlt : j.val < n.val := by omega
    obtain ⟨k, d, c, hk, hcarry, hd, hbody⟩ :=
      inner_body a b i n acc carry hi (by omega) hn hc
    obtain ⟨out, finalCarry, hloop, hfinal⟩ :=
      inner_loop_total a b i j (acc.set k d) c hi (by omega) hcarry
    refine ⟨out, finalCarry, ?_, hfinal⟩
    have hnext : next (reverseTo n) = ok (.Some j, reverseTo j) :=
      next_sub n (by omega)
    have hbody' : evm_ref.wrapping_mul_loop0_loop0.body a b i
        (reverseTo n) acc carry =
        ok (.cont (reverseTo j, acc.set k d, c)) := hbody
    simpa [hnext, hbody', evm_ref.wrapping_mul_loop0_loop0] using hloop
termination_by n.val
decreasing_by
  change j.val < n.val
  omega

/-- The checked arithmetic used by carry propagation always has a result byte
and a bounded next carry. -/
theorem carry_arithmetic (byte : U8) (carry : U32) (hc : carry.val ≤ 255) :
    ∃ prod next, (UScalar.cast .U32 byte + carry = ok prod) ∧
      (prod >>> 8#i32 = ok next) ∧ next.val ≤ 255 := by
  have hb : byte.val < 256 := byte.bv.isLt
  have hcast : (UScalar.cast .U32 byte).val = byte.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by
      have hpow : 256 < 2^UScalarTy.U32.numBits := by decide
      omega)
  have hsum : (UScalar.cast .U32 byte).val + carry.val < 2^32 := by
    rw [hcast]
    omega
  obtain ⟨prod, hp, hpv⟩ := add (UScalar.cast .U32 byte) carry hsum
  let next : U32 := ⟨prod.bv >>> 8⟩
  have hs : prod >>> 8#i32 = ok next := by
    change UScalar.shiftRight_IScalar prod 8#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, next]
  have hnext : next.val = prod.val / 256 := by
    change (prod.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hn : next.val ≤ 255 := by
    rw [hnext]
    have hpbound : prod.val < 2^32 := prod.bv.isLt
    omega
  exact ⟨prod, next, hp, hs, hn⟩

end PicoEvm.MulReference
