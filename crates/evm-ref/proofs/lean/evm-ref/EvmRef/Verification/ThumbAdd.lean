module

public import EvmRef.Extraction

@[expose] public section

namespace PicoEvm.ThumbAdd
open Aeneas.Std RustM

/-- Arithmetic projection of the body of `evm_u256_add` in arith.S, after
both bytes are loaded. The machine uses 32-bit ADD, masks with 0xff and
logically shifts the sum right by eight. Memory and ABI are outside this model. -/
def digit (a b : BitVec 8) (c : Nat) : BitVec 8 × Nat :=
  let sum := a.zeroExtend 32 + b.zeroExtend 32 + BitVec.ofNat 32 c
  ((sum &&& 255).setWidth 8, (sum >>> 8).toNat)

/-- The mask and shift split the same exact sum, without overflowing a
machine word. The carry bound closes the induction across byte positions. -/
theorem digit_parts (a b : BitVec 8) (c : Nat) (hc : c ≤ 1) :
    (digit a b c).1.toNat = (a.toNat + b.toNat + c) % 256 ∧
    (digit a b c).2 = (a.toNat + b.toNat + c) / 256 := by
  have ha := a.isLt
  have hb := b.isLt
  have hm (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
  simp only [digit, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change a.toNat < 256 at ha
  change b.toNat < 256 at hb
  let sum := ((a.toNat % (2^32) + b.toNat % (2^32)) % (2^32) + c % (2^32)) % (2^32)
  change (sum &&& 255) % 256 = (a.toNat + b.toNat + c) % 256 ∧
    sum / 256 = (a.toNat + b.toNat + c) / 256
  dsimp only [sum]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show c < 2^32 by omega),
    Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show a.toNat + b.toNat + c < 2^32 by omega), hm]
  simp

theorem digit_correct (a b : BitVec 8) (c : Nat) (hc : c ≤ 1) :
    (digit a b c).1.toNat + 256 * (digit a b c).2 = a.toNat + b.toNat + c ∧
    (digit a b c).2 ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := digit_parts a b c hc
  have ha : a.toNat < 256 := a.isLt
  have hb : b.toNat < 256 := b.isLt
  rw [hlo, hhi]
  omega

private theorem add16 (x y : U16) (h : x.val + y.val < 2^16) :
    ∃ z : U16, x + y = ok z ∧ z.val = x.val + y.val := by
  have hs := UScalar.add_equiv x y
  cases hm : (x + y).match with
  | ok z =>
    rw [hm] at hs
    exact ⟨z, RustM.match.isOk.mp hm, hs.2.1⟩
  | vis e k => cases e; simp_all
  | div => simp_all

/-- The extracted Rust limb computes exactly the same low byte and carry as
 the Thumb arithmetic projection, despite using a 16-bit temporary. -/
theorem extracted_digit_agrees (a b : U8) (c : U16) (hc : c.val ≤ 1) :
    ∃ out : U8 × U16, evm_ref.add_digit a b c = ok out ∧
      out.1.bv = (digit a.bv b.bv c.val).1 ∧ out.2.val = (digit a.bv b.bv c.val).2 := by
  have ha : a.val < 256 := a.bv.isLt
  have hb : b.val < 256 := b.bv.isLt
  let x := UScalar.cast .U16 a
  let y := UScalar.cast .U16 b
  have hx : x.val = a.val := U8.cast_U16_val_eq a
  have hy : y.val = b.val := U8.cast_U16_val_eq b
  obtain ⟨z, hz, hzv⟩ := add16 x y (by rw [hx, hy]; omega)
  obtain ⟨sum, hsum, hsv⟩ := add16 z c (by rw [hzv, hx, hy]; omega)
  have hval : sum.val = a.val + b.val + c.val := by rw [hsv, hzv, hx, hy]
  have hshr : (sum >>> 8#i32 : RustM U16) = ok ⟨sum.bv >>> 8⟩ := by
    change UScalar.shiftRight_IScalar sum 8#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  obtain ⟨hlo, hhi⟩ := digit_parts a.bv b.bv c.val hc
  refine ⟨(UScalar.cast .U8 sum, ⟨sum.bv >>> 8⟩), ?_, ?_, ?_⟩
  · unfold evm_ref.add_digit
    simp only [lift, bind_ok]
    change Aeneas.Std.bind (x + y) _ = _
    rw [hz, bind_ok, hsum, bind_ok, hshr, bind_ok]
  · change (UScalar.cast .U8 sum).bv = (digit a.bv b.bv c.val).1
    apply BitVec.eq_of_toNat_eq
    rw [hlo, UScalar.cast_bv_eq, BitVec.toNat_setWidth]
    exact congrArg (· % 256) hval
  · rw [hhi]
    change (sum.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact congrArg (· / 256) hval

/-- Interpret bytes in the order the assembly loop visits them, from least
to most significant. -/
def value : List (BitVec 8) → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

/-- The arithmetic loop on pairs of bytes, in visitation order. -/
def addDigits : List (BitVec 8 × BitVec 8) → Nat → List (BitVec 8) × Nat
  | [], c => ([], c)
  | (a, b) :: tail, c =>
    let d := digit a b c
    let (bytes, carry) := addDigits tail d.2
    (d.1 :: bytes, carry)

/-- Exact reconstruction across any number of limbs. Taking the first
projection for 32 limbs discards the carry, as EVM ADD does. -/
theorem addDigits_correct (zs : List (BitVec 8 × BitVec 8)) (c : Nat) (hc : c ≤ 1) :
    let out := addDigits zs c
    out.1.length = zs.length ∧ out.2 ≤ 1 ∧
      value out.1 + 256 ^ zs.length * out.2 =
        value (zs.map Prod.fst) + value (zs.map Prod.snd) + c := by
  induction zs generalizing c with
  | nil => simpa [addDigits, value] using hc
  | cons z zs ih =>
    obtain ⟨a, b⟩ := z
    obtain ⟨hd, hc'⟩ := digit_correct a b c hc
    obtain ⟨hl, hco, hf⟩ := ih (digit a b c).2 hc'
    refine ⟨by simp [addDigits, hl], hco, ?_⟩
    simp only [addDigits, List.length_cons, List.map_cons, value, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ zs.length) 256, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hf]
    omega

/-- The 32 output bytes alone represent the modular 256-bit sum. -/
theorem addDigits_word (zs : List (BitVec 8 × BitVec 8)) (h : zs.length = 32) :
    BitVec.ofNat 256 (value (addDigits zs 0).1) =
      BitVec.ofNat 256 (value (zs.map Prod.fst)) +
      BitVec.ofNat 256 (value (zs.map Prod.snd)) := by
  obtain ⟨_, _, hs⟩ := addDigits_correct zs 0 (by decide)
  rw [h, Nat.add_zero] at hs
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [← hs]
  let out := addDigits zs 0
  change value out.1 % 256^32 = (value out.1 + 256^32 * out.2) % 256^32
  exact (Nat.add_mul_mod_self_left _ _ _).symm

example : digit 255 0 1 = (0, 1) := by decide

end PicoEvm.ThumbAdd
