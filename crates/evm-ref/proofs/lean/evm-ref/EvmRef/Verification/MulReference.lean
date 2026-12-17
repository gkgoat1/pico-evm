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

end PicoEvm.MulReference
