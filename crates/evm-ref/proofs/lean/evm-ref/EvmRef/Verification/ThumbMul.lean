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

/-- A suffix of the little-endian product buffer, starting at the current
index. Empty means the assembly reached index 64; a zero carry stops early. -/
def ripple : List (BitVec 8) → Nat → List (BitVec 8)
  | [], _ => []
  | a :: tail, c =>
    if c = 0 then a :: tail else
      let d := rippleDigit a c
      d.1 :: ripple tail d.2

/-- Add into the buffer at index `i`, leaving earlier bytes alone. -/
def rippleAt : List (BitVec 8) → Nat → Nat → List (BitVec 8)
  | bs, 0, c => ripple bs c
  | [], _ + 1, _ => []
  | a :: tail, i + 1, c => a :: rippleAt tail i c

@[simp] theorem ripple_length (bs : List (BitVec 8)) (c : Nat) :
    (ripple bs c).length = bs.length := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => by_cases h : c = 0 <;> simp [ripple, h, ih]

@[simp] theorem rippleAt_length (bs : List (BitVec 8)) (i c : Nat) :
    (rippleAt bs i c).length = bs.length := by
  induction bs generalizing i with
  | nil => cases i <;> rfl
  | cons b bs ih => cases i <;> simp [rippleAt, ih]

private theorem ripple_value (bs : List (BitVec 8)) (c : Nat) (hc : c ≤ 65025) :
    Nat.ModEq (256 ^ bs.length) (value (ripple bs c)) (value bs + c) := by
  induction bs generalizing c with
  | nil => change 0 % 1 = (0 + c) % 1; simp [Nat.mod_one]
  | cons b bs ih =>
    by_cases hz : c = 0
    · subst c
      simp [ripple, Nat.ModEq]
    · let d := rippleDigit b c
      have ⟨hval, hbound⟩ : d.1.toNat + 256 * d.2 = b.toNat + c ∧ d.2 ≤ 255 :=
        rippleDigit_exact b c hc
      have h := (ih d.2 (hbound.trans (by decide))).mul_left' 256
      have h' := (Nat.ModEq.refl (n := 256 * 256 ^ bs.length) d.1.toNat).add h
      simp only [List.length_cons, Nat.pow_succ', ripple, ite_eq_right hz, value]
      convert h' using 1
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm d.1.toNat, hval, Nat.add_right_comm]

/-- The ripple inserts one weighted value modulo the product buffer width. -/
theorem rippleAt_value (bs : List (BitVec 8)) (i c : Nat) (hc : c ≤ 65025) :
    Nat.ModEq (256 ^ bs.length) (value (rippleAt bs i c)) (value bs + 256 ^ i * c) := by
  induction bs generalizing i with
  | nil => cases i <;> simp [rippleAt, ripple, value, Nat.ModEq, Nat.mod_one]
  | cons b bs ih =>
    cases i with
    | zero => simpa [rippleAt] using ripple_value (b :: bs) c hc
    | succ i =>
      have h := (ih i).mul_left' 256
      have h' := (Nat.ModEq.refl (n := 256 * 256 ^ bs.length) b.toNat).add h
      simp only [rippleAt, List.length_cons, Nat.pow_succ', value]
      simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using h'

example : rippleAt [255, 255] 0 1 = [0, 0] := by decide

end PicoEvm.ThumbMul
