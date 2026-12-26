module

public import EvmRef.Verification.AddReference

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

/-- One pass of the inner multiplication loop. `i` is the current product
index, starting at the outer-loop index. The right operand is low byte first. -/
def productRow (a : BitVec 8) : List (BitVec 8) → List (BitVec 8) → Nat → List (BitVec 8)
  | [], acc, _ => acc
  | b :: bs, acc, i => productRow a bs (rippleAt acc i (byteProduct a b)) (i + 1)

@[simp] theorem productRow_length (a : BitVec 8) (bs acc : List (BitVec 8)) (i : Nat) :
    (productRow a bs acc i).length = acc.length := by
  induction bs generalizing acc i with
  | nil => rfl
  | cons b bs ih => simp [productRow, ih]

/-- One row adds the product of one byte and the entire right operand,
shifted to the row's starting index. -/
theorem productRow_value (a : BitVec 8) (bs acc : List (BitVec 8)) (i : Nat) :
    Nat.ModEq (256 ^ acc.length) (value (productRow a bs acc i))
      (value acc + 256 ^ i * a.toNat * value bs) := by
  induction bs generalizing acc i with
  | nil => simp [productRow, value, Nat.ModEq]
  | cons b bs ih =>
    let next := rippleAt acc i (byteProduct a b)
    have h := ih next (i + 1)
    have hlen : next.length = acc.length := rippleAt_length ..
    rw [hlen] at h
    have hstep := (rippleAt_value acc i (byteProduct a b) (byteProduct_bound a b)).add
      (Nat.ModEq.refl (256 ^ (i + 1) * a.toNat * value bs))
    change Nat.ModEq (256 ^ acc.length) (value (productRow a bs next (i + 1))) _
    refine (h.trans hstep).trans ?_
    rw [byteProduct_exact, value, Nat.pow_succ]
    congr 1
    ring

example : value (productRow 2 [255, 1] [0, 0] 0) = 1022 := by decide

/-- The outer loop adds one row per byte of the left operand. -/
def productRows (bs : List (BitVec 8)) : List (BitVec 8) → List (BitVec 8) → Nat → List (BitVec 8)
  | [], acc, _ => acc
  | a :: tail, acc, i => productRows bs tail (productRow a bs acc i) (i + 1)

@[simp] theorem productRows_length (as₀ bs acc : List (BitVec 8)) (i : Nat) :
    (productRows bs as₀ acc i).length = acc.length := by
  induction as₀ generalizing acc i with
  | nil => rfl
  | cons a tail ih => simp [productRows, ih]

theorem productRows_value (as₀ bs acc : List (BitVec 8)) (i : Nat) :
    Nat.ModEq (256 ^ acc.length) (value (productRows bs as₀ acc i))
      (value acc + 256 ^ i * value as₀ * value bs) := by
  induction as₀ generalizing acc i with
  | nil => simp [productRows, value, Nat.ModEq]
  | cons a tail ih =>
    let next := productRow a bs acc i
    have ht := ih next (i + 1)
    rw [show next.length = acc.length from productRow_length ..] at ht
    have hs := (productRow_value a bs acc i).add
      (Nat.ModEq.refl (256 ^ (i + 1) * value tail * value bs))
    change Nat.ModEq (256 ^ acc.length) (value (productRows bs tail next (i + 1))) _
    refine (ht.trans hs).trans ?_
    rw [value, Nat.pow_succ]
    congr 1
    ring

/-- The initialized 64-byte little-endian product buffer. -/
def product (as₀ bs : List (BitVec 8)) : List (BitVec 8) :=
  productRows bs as₀ (List.replicate 64 0) 0

@[simp] theorem product_length (as₀ bs : List (BitVec 8)) : (product as₀ bs).length = 64 := by
  simp [product]

private theorem value_zeros (n : Nat) : value (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, value, ih]
    rfl

theorem value_lt (bs : List (BitVec 8)) : value bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    simp only [value, List.length_cons, Nat.pow_succ']
    omega

/-- Both 32-byte inputs fit without truncation in the full product buffer. -/
theorem product_exact (as₀ bs : List (BitVec 8)) (ha : as₀.length = 32) (hb : bs.length = 32) :
    value (product as₀ bs) = value as₀ * value bs := by
  have h := productRows_value as₀ bs (List.replicate 64 0) 0
  simp only [List.length_replicate, value_zeros, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
  change value (product as₀ bs) % 256^64 = (value as₀ * value bs) % 256^64 at h
  have hout := value_lt (product as₀ bs)
  rw [product_length] at hout
  have h₁ := value_lt as₀
  have h₂ := value_lt bs
  rw [ha] at h₁
  rw [hb] at h₂
  have hfit : value as₀ * value bs < 256^64 := calc
    _ < 256^32 * 256^32 := Nat.mul_lt_mul_of_lt_of_le h₁ (Nat.le_of_lt h₂) (by decide)
    _ = 256^64 := (Nat.pow_add 256 32 32).symm
  rwa [Nat.mod_eq_of_lt hout, Nat.mod_eq_of_lt hfit] at h

theorem value_append (xs ys : List (BitVec 8)) :
    value (xs ++ ys) = value xs + 256 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, value, List.length_cons, Nat.pow_succ', ih,
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The first `n` little-endian bytes give the value modulo their width. -/
theorem value_take (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    value (bs.take n) = value bs % 256 ^ n := by
  have hl : (bs.take n).length = n := by simp [Nat.min_eq_left hn]
  have h := value_append (bs.take n) (bs.drop n)
  rw [List.take_append_drop, hl] at h
  have hv := value_lt (bs.take n)
  rw [hl] at hv
  rw [h, Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hv]

/-- The wrapper writes the low 32 product bytes to the destination in reverse order. -/
def lowProductBE (a b : List (BitVec 8)) : List (BitVec 8) :=
  ((product a.reverse b.reverse).take 32).reverse

@[simp] theorem lowProductBE_length (a b : List (BitVec 8)) : (lowProductBE a b).length = 32 := by
  simp [lowProductBE]

/-- The projected big-endian output decodes to standard modular EVM MUL. -/
theorem lowProductBE_correct (a b : List (BitVec 8)) (ha : a.length = 32) (hb : b.length = 32) :
    (BitVec.fromBEBytes (lowProductBE a b)).setWidth 256 =
      (BitVec.fromBEBytes a).setWidth 256 * (BitVec.fromBEBytes b).setWidth 256 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.fromBEBytes, BitVec.toNat_cast,
    AddReference.fromLEBytes_value]
  simp only [lowProductBE, List.reverse_reverse]
  rw [value_take _ 32 (by simp), product_exact _ _ (by simpa using ha) (by simpa using hb)]
  change (value a.reverse * value b.reverse % 2^256) % 2^256 =
    ((value a.reverse % 2^256) * (value b.reverse % 2^256)) % 2^256
  rw [Nat.mod_mod, Nat.mul_mod]

end PicoEvm.ThumbMul
