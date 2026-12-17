module

public import EvmRef.Verification.ThumbAdd

@[expose] public section

namespace PicoEvm.ThumbMul

open ThumbAdd (value)

/-- `MULS` on the two zero-extended bytes loaded by `evm_u256_mul_full`. -/
def byteProduct (a b : BitVec 8) : Nat := (a.zeroExtend 32 * b.zeroExtend 32).toNat

theorem byteProduct_exact (a b : BitVec 8) : byteProduct a b = a.toNat * b.toNat := by
  have ha : a.toNat ≤ 255 := by have := a.isLt; omega
  have hb : b.toNat ≤ 255 := by have := b.isLt; omega
  have hp := Nat.mul_le_mul ha hb
  simp only [byteProduct, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega), Nat.mod_eq_of_lt (by omega)]

theorem byteProduct_bound (a b : BitVec 8) : byteProduct a b ≤ 65025 := by
  rw [byteProduct_exact]
  exact Nat.mul_le_mul (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)

/-- `ADDS`, byte mask, and `LSRS #8` in `evm_ripple`, after the load. -/
def rippleDigit (a : BitVec 8) (c : Nat) : BitVec 8 × Nat :=
  let sum := a.zeroExtend 32 + BitVec.ofNat 32 c
  ((sum &&& 255).setWidth 8, (sum >>> 8).toNat)

theorem rippleDigit_exact (a : BitVec 8) (c : Nat) (hc : c ≤ 65025) :
    (rippleDigit a c).1.toNat + 256 * (rippleDigit a c).2 = a.toNat + c ∧
    (rippleDigit a c).2 ≤ 255 := by
  have ha : a.toNat < 256 := a.isLt
  simp only [rippleDigit, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show c < 2^32 by omega), Nat.mod_eq_of_lt (show a.toNat + c < 2^32 by omega)]
  change ((a.toNat + c) &&& 255) % 256 + 256 * ((a.toNat + c) / 256) = a.toNat + c ∧
    (a.toNat + c) / 256 ≤ 255
  rw [show ∀ n : Nat, n &&& 255 = n % 256 from fun n => Nat.and_two_pow_sub_one_eq_mod n 8,
    Nat.mod_mod]
  omega

example : byteProduct 255 255 = 65025 ∧ rippleDigit 255 65025 = (0, 255) := by decide

end PicoEvm.ThumbMul
