module

public import EvmRef.Verification.AddReference
public import EvmRef.Verification.MulReference

/-!
# The SUB arithmetic projection

`evm_u256_sub` in `arith.S` walks bytes 31→0 with a borrow in `r3`:

```asm
1:  ldrb r0, [r5, r7]     @ a[i]
    ldrb r1, [r6, r7]     @ b[i]
    adds r1, r1, r3       @ b[i] + borrow
    cmp r0, r1
    blo 3f                @ a[i] < b[i]+borrow: borrow out
    subs r0, r0, r1
    movs r3, #0
    b 4f
3:  movs r2, #1
    lsls r2, r2, #8
    adds r0, r0, r2       @ a[i] + 256
    subs r0, r0, r1
    movs r3, #1
4:  movs r2, #0xff
    ands r0, r2
    strb r0, [r4, r7]
```

The `blo` branch adds 256 before subtracting, so `r0` before the mask always
holds a nonnegative `Nat`; the mask then reduces it mod 256 and the branch
condition is the outgoing borrow. The extracted Rust `wrapping_sub` computes the
same thing with an i16 temporary.

Scope: this module covers the Thumb-side digit arithmetic only. Agreement with
the extracted Rust loop, the EVM model bridge, and the `evm_binop` handler
composition are separate obligations.
-/

@[expose] public section

namespace PicoEvm.ThumbSub

open PicoEvm.AddReference (WordBytes bytes)

/-- The value `r0` holds after the branch and before the mask. Exact in `Nat`
because both paths stay nonnegative once `b < 256` and `borrow ≤ 1`. -/
def preMask (a b : BitVec 8) (borrow : Nat) : Nat := a.toNat + 256 - b.toNat - borrow

/-- Arithmetic projection of one SUB limb: the stored byte and the outgoing
borrow. The borrow is the `cmp`/`blo` condition, i.e. `a[i] < b[i] + borrow`. -/
def digit (a b : BitVec 8) (borrow : Nat) : BitVec 8 × Nat :=
  (BitVec.ofNat 8 (preMask a b borrow), if a.toNat < b.toNat + borrow then 1 else 0)

/-- The stored byte is the masked value, and the borrow is the branch test. -/
theorem digit_parts (a b : BitVec 8) (borrow : Nat) (_ : borrow ≤ 1) :
    (digit a b borrow).1.toNat = (a.toNat + 256 - b.toNat - borrow) % 256 ∧
    (digit a b borrow).2 = if a.toNat < b.toNat + borrow then 1 else 0 := by
  refine ⟨?_, rfl⟩
  simp only [digit, preMask, BitVec.toNat_ofNat]

/-- Exact reconstruction: the stored byte plus the subtrahend and borrow equals
the minuend plus 256 times the outgoing borrow. This is the limb-level fact a
multi-limb induction needs. -/
theorem digit_correct (a b : BitVec 8) (borrow : Nat) (hb : borrow ≤ 1) :
    (digit a b borrow).1.toNat + b.toNat + borrow =
      a.toNat + 256 * (digit a b borrow).2 := by
  have ha : a.toNat < 256 := a.isLt
  have hb' : b.toNat < 256 := b.isLt
  obtain ⟨hlo, hhi⟩ := digit_parts a b borrow hb
  rw [hlo, hhi]
  by_cases h : a.toNat < b.toNat + borrow
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

end PicoEvm.ThumbSub
namespace PicoEvm.ThumbSub
open PicoEvm.AddReference (WordBytes)


/-! ## The extracted loop's signed casts

The extracted `wrapping_sub_loop.body` widens each byte to `I16` before
subtracting. This section pins down that cast so the extracted-digit bridge can
reason in `Int`. -/

open Aeneas.Std RustM

/-- A `U8` widened to `I16` keeps its value: the byte is far below `I16`'s
half-range, so the balanced-modulo cast is the identity. -/
public theorem u8_hcast_i16_val (a : U8) : (UScalar.hcast .I16 a).val = (a.val : Int) := by
  rw [UScalar.hcast_val_eq]
  show (a.val : Int).bmod 65536 = (a.val : Int)
  have h256 : a.val < 256 := a.bv.isLt
  have hlt : (a.val : Int) < 65536 := by omega
  rw [Int.bmod_def]
  norm_num only [Nat.cast_ofNat]
  rw [Int.emod_eq_of_lt (by simp) hlt]
  have hsmall : (a.val : Int) < 32768 := by omega
  simp [hsmall]

/-- A nonnegative `I16` below 256 narrows to `U8` as its own natural value. This is
the return leg of the extracted loop's temporary arithmetic. -/
public theorem i16_to_u8_val (x : I16) (h0 : 0 ≤ x.val) (h1 : x.val < 256) :
    (IScalar.hcast .U8 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  have hbits : (2 : Int) ^ UScalarTy.U8.numBits = 256 := by decide
  rw [hbits]
  exact congrArg Int.toNat (Int.emod_eq_of_lt h0 (by omega))

/-- Signed subtraction succeeds whenever both operands fit `I16`'s range; the
extracted Rust loop relies on this for its temporary. -/
public theorem i16_sub_val (x y : I16) (h : IScalar.inBounds .I16 (x.val - y.val)) :
    ∃ z : I16, x - y = ok z ∧ z.val = x.val - y.val := by
  have hs := IScalar.sub_equiv x y
  split at hs
  · rename_i z hz
    exact ⟨z, RustM.match.isOk.mp hz, hs.2.1⟩
  · rename_i e k he
    exact absurd h hs.2
  · exact absurd hs (by simp)

/-- Subtracting one widened byte from another stays inside `I16`, because each
byte is below 256. -/
public theorem hcast_pair_inbounds (a b : U8) :
    IScalar.inBounds .I16 ((UScalar.hcast .I16 a).val - (UScalar.hcast .I16 b).val) := by
  rw [u8_hcast_i16_val a, u8_hcast_i16_val b]
  simp only [IScalar.inBounds]
  have hpow : (2 : Int) ^ (IScalarTy.I16.numBits - 1) = 32768 := by decide
  rw [hpow]
  have ha : (a.val : Int) < 256 := by exact_mod_cast a.bv.isLt
  have hb : (b.val : Int) < 256 := by exact_mod_cast b.bv.isLt
  omega

/-- `digit` stated directly over the extracted `U8` operands, so the extraction
bridge does not have to transport `.bv`/`.val` facts at every use. -/
public theorem digit_at (a b : U8) (bw : Nat) :
    (digit a.bv b.bv bw).1.toNat = (a.val + 256 - b.val - bw) % 256 ∧
    (digit a.bv b.bv bw).2 = if a.val < b.val + bw then 1 else 0 := by
  have ha : a.bv.toNat = a.val := rfl
  have hbb : b.bv.toNat = b.val := rfl
  simp only [digit, preMask, BitVec.toNat_ofNat, ha, hbb]
  exact ⟨trivial, trivial⟩

/-- On the borrow-out branch the extracted code forms `diff + 256`, which is
exactly `preMask`: the value `r0` holds before the mask. -/
public theorem preMask_eq_int (a b : U8) (bw : Nat) (hb : bw ≤ 1) (diff : Int)
    (hdiff : diff = (a.val : Int) - (b.val : Int) - bw) (hneg : diff < 0) :
    ((diff + 256) % 256).toNat = (a.val + 256 - b.val - bw) := by
  have ha : (a.val : Int) < 256 := by exact_mod_cast a.bv.isLt
  have hb' : (b.val : Int) < 256 := by exact_mod_cast b.bv.isLt
  have h1 : diff + 256 = (a.val : Int) + 256 - b.val - bw := by omega
  have hpos : 0 ≤ diff + 256 := by omega
  have hlt : diff + 256 < 256 := by omega
  rw [Int.emod_eq_of_lt hpos hlt, h1]
  have h2 : 0 ≤ (a.val : Int) + 256 - b.val - bw := by omega
  omega

/-- On the fall-through branch the byte is `diff` itself, and the borrow test
that would have taken the other branch is false. -/
public theorem noBorrow_eq_int (a b : U8) (bw : Nat) (hb : bw ≤ 1) (diff : Int)
    (hdiff : diff = (a.val : Int) - (b.val : Int) - bw) (hnn : ¬ diff < 0) :
    diff.toNat = (a.val + 256 - b.val - bw) % 256 ∧ ¬ (a.val < b.val + bw) := by
  have ha : (a.val : Int) < 256 := by exact_mod_cast a.bv.isLt
  have hb' : (b.val : Int) < 256 := by exact_mod_cast b.bv.isLt
  have hge : 0 ≤ (a.val : Int) - (b.val : Int) - bw := by omega
  refine ⟨by omega, by omega⟩

/-- Signed addition succeeds whenever the sum fits `I16`. -/
public theorem i16_add_val (x y : I16) (h : IScalar.inBounds .I16 (x.val + y.val)) :
    ∃ z : I16, x + y = ok z ∧ z.val = x.val + y.val := by
  have hs := IScalar.add_equiv x y
  split at hs
  · rename_i z hz
    exact ⟨z, RustM.match.isOk.mp hz, hs.2.1⟩
  · rename_i e k he
    exact absurd h hs.2
  · exact absurd hs (by simp)

/-- The extracted loop narrows its nonnegative `I16` back to a byte. -/
public theorem u8_narrow_eq (z : I16) (h0 : 0 ≤ z.val) (h1 : z.val < 256) :
    (IScalar.hcast .U8 z).bv = BitVec.ofNat 8 (z.val.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  have h := i16_to_u8_val z h0 h1
  rw [show (IScalar.hcast .U8 z).bv.toNat = (IScalar.hcast .U8 z).val from rfl, h]
  simp [BitVec.toNat_ofNat]
  omega

/-- **Borrow-out branch.** When `diff` is negative the extracted code adds 256
and reports borrow 1; that is exactly `digit`'s byte and borrow. -/
public theorem limb_borrow (a b : U8) (bw : I16) (hb0 : 0 ≤ bw.val) (hb1 : bw.val ≤ 1)
    (diff : I16) (hd : diff.val = (a.val : Int) - (b.val : Int) - bw.val)
    (hneg : diff.val < 0) :
    ∃ (d : U8) (c : I16),
      c.val = (digit a.bv b.bv bw.val.toNat).2 ∧
      d.bv = (digit a.bv b.bv bw.val.toNat).1 := by
  have ha : (a.val : Int) < 256 := by exact_mod_cast a.bv.isLt
  have hbb : (b.val : Int) < 256 := by exact_mod_cast b.bv.isLt
  have hlt : (a.val : Nat) < b.val + bw.val.toNat := by
    have : (a.val : Int) < (b.val : Int) + bw.val := by omega
    omega
  have hv256 : (256#i16).val = 256 := by decide
  have hin : IScalar.inBounds .I16 (diff.val + (256#i16).val) := by
    rw [hv256, hd]
    simp only [IScalar.inBounds]
    have hpow : (2 : Int) ^ (IScalarTy.I16.numBits - 1) = 32768 := by decide
    rw [hpow]
    omega
  obtain ⟨z, hz, hzv⟩ := i16_add_val diff 256#i16 hin
  have hz0 : 0 ≤ z.val := by rw [hzv, hv256, hd]; omega
  have hz1 : z.val < 256 := by rw [hzv, hv256, hd]; omega
  refine ⟨IScalar.hcast .U8 z, 1#i16, ?_, ?_⟩
  · have h1v : (1#i16).val = 1 := by decide
    have dp := digit_at a b bw.val.toNat
    rw [h1v, dp.2, ite_eq_left hlt]
    norm_num
  · have dp := digit_at a b bw.val.toNat
    apply BitVec.eq_of_toNat_eq
    rw [show (IScalar.hcast .U8 z).bv.toNat = (IScalar.hcast .U8 z).val from rfl,
        i16_to_u8_val z hz0 hz1, hzv, hv256, hd, dp.1]
    omega

/-- **Fall-through branch.** When `diff` is nonnegative the byte is `diff`
itself and the borrow test is false, again matching `digit`. -/
public theorem limb_noBorrow (a b : U8) (bw : I16) (hb0 : 0 ≤ bw.val) (hb1 : bw.val ≤ 1)
    (diff : I16) (hd : diff.val = (a.val : Int) - (b.val : Int) - bw.val)
    (hnn : ¬ diff.val < 0) :
    ∃ (d : U8) (c : I16),
      c.val = (digit a.bv b.bv bw.val.toNat).2 ∧
      d.bv = (digit a.bv b.bv bw.val.toNat).1 := by
  have ha : (a.val : Int) < 256 := by exact_mod_cast a.bv.isLt
  have hbb : (b.val : Int) < 256 := by exact_mod_cast b.bv.isLt
  have hge : 0 ≤ diff.val := by omega
  have hlt256 : diff.val < 256 := by omega
  have hnb : ¬ ((a.val : Nat) < b.val + bw.val.toNat) := by
    intro hc
    have : (a.val : Int) < (b.val : Int) + bw.val := by omega
    omega
  refine ⟨IScalar.hcast .U8 diff, 0#i16, ?_, ?_⟩
  · have h0v : (0#i16).val = 0 := by decide
    have dp := digit_at a b bw.val.toNat
    rw [h0v, dp.2, ite_eq_right hnb]
    norm_num
  · have dp := digit_at a b bw.val.toNat
    apply BitVec.eq_of_toNat_eq
    rw [show (IScalar.hcast .U8 diff).bv.toNat = (IScalar.hcast .U8 diff).val from rfl,
        i16_to_u8_val diff hge hlt256, dp.1, hd]
    omega

/-- The extracted loop's inner chain reduces in one step. `wrapping_sub`'s body
inlines six RustM steps (two array reads, two casts, two subtractions); stating
them as one equation gives the step lemma the same single-hypothesis shape that
`AddReference` gets from the `add_digit` helper. -/
public theorem chain_eq (a b : WordBytes) (i : Usize) (ai bi : U8) (i5 diff : I16) (bw : I16)
    (ha : a.index_usize i = ok ai) (hb : b.index_usize i = ok bi)
    (h5 : UScalar.hcast .I16 ai - UScalar.hcast .I16 bi = ok i5)
    (hd : i5 - bw = ok diff) :
    (do let i1 ← a.index_usize i
        let i2 ← lift (UScalar.hcast .I16 i1)
        let i3 ← b.index_usize i
        let i4 ← lift (UScalar.hcast .I16 i3)
        let i5 ← i2 - i4
        let diff ← i5 - bw
        ok diff) = ok diff := by
  have hl1 : (lift (UScalar.hcast .I16 ai) : RustM I16) = ok (UScalar.hcast .I16 ai) := rfl
  have hl2 : (lift (UScalar.hcast .I16 bi) : RustM I16) = ok (UScalar.hcast .I16 bi) := rfl
  simp only [ha, hb, bind_ok, hl1, hl2, h5, hd]

/-! ## The 32-byte loop contract

The limb facts above lift to the whole word: visiting byte pairs from least to
most significant, the visited bytes and the final borrow satisfy the same
reconstruction identity the limb does. This is the shape a multi-limb induction
needs; the extracted Rust loop and the EVM bridge follow separately.
-/

/-- The subtraction loop over byte pairs, in visitation order. -/
def subDigits : List (BitVec 8 × BitVec 8) → Nat → List (BitVec 8) × Nat
  | [], c => ([], c)
  | (a, b) :: tail, c =>
    let d := digit a b c
    let (bs, borrow) := subDigits tail d.2
    (d.1 :: bs, borrow)

/-- The outgoing borrow of a limb is always 0 or 1. -/
public theorem digit_borrow_le (a b : BitVec 8) (c : Nat) : (digit a b c).2 ≤ 1 := by
  simp only [digit]
  split <;> simp

/-- Exact reconstruction across any number of limbs. -/
public theorem subDigits_correct (zs : List (BitVec 8 × BitVec 8)) (c : Nat) (hc : c ≤ 1) :
    let out := subDigits zs c
    out.1.length = zs.length ∧ out.2 ≤ 1 ∧
      PicoEvm.ThumbAdd.value out.1 + PicoEvm.ThumbAdd.value (zs.map Prod.snd) + c =
        PicoEvm.ThumbAdd.value (zs.map Prod.fst) + 256 ^ zs.length * out.2 := by
  induction zs generalizing c with
  | nil => simpa [subDigits, PicoEvm.ThumbAdd.value] using hc
  | cons z zs ih =>
    obtain ⟨a, b⟩ := z
    have hd : (digit a b c).1.toNat + b.toNat + c = a.toNat + 256 * (digit a b c).2 :=
      digit_correct a b c hc
    have hc' : (digit a b c).2 ≤ 1 := digit_borrow_le a b c
    obtain ⟨hl, hco, hf⟩ := ih (digit a b c).2 hc'
    refine ⟨by simp [subDigits, hl], hco, ?_⟩
    simp only [subDigits, List.map_cons, PicoEvm.ThumbAdd.value, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ zs.length) 256] at *
    nlinarith [hd, hf]

/-- The 32 output bytes represent modular 256-bit subtraction. The final borrow
is discarded exactly as the EVM SUB operation requires. -/
public theorem subDigits_word (zs : List (BitVec 8 × BitVec 8)) (h : zs.length = 32) :
    BitVec.ofNat 256 (PicoEvm.ThumbAdd.value (subDigits zs 0).1) =
      BitVec.ofNat 256 (PicoEvm.ThumbAdd.value (zs.map Prod.fst)) -
      BitVec.ofNat 256 (PicoEvm.ThumbAdd.value (zs.map Prod.snd)) := by
  obtain ⟨hl, hc, hs⟩ := subDigits_correct zs 0 (by decide)
  rw [h, Nat.add_zero] at hs
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.add_mod_mod]
  omega

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open PicoEvm.AddReference (WordBytes ReverseRange next reverseTo next_sub next_val next_zero bytes pairs pairs_succ updated_suffix decode decode_value)

/-- Generic borrow-out step of the extracted body. Separating the RustM
reduction from the byte arithmetic keeps the loop induction independent of the
iterator and array implementation details. -/
public theorem body_borrow (a b : WordBytes) (iter iter1 : ReverseRange)
    (out out1 : WordBytes) (bw : I16) (i : Usize) (ai bi : U8) (i5 diff i6 : I16)
    (d : U8) (hnext : next iter = ok (.Some i, iter1))
    (ha : a.index_usize i = ok ai) (hb : b.index_usize i = ok bi)
    (h5 : UScalar.hcast .I16 ai - UScalar.hcast .I16 bi = ok i5)
    (hd : i5 - bw = ok diff) (h6 : diff + 256#i16 = ok i6)
    (h7 : lift (IScalar.hcast .U8 i6) = ok d)
    (hu : out.update i d = ok out1) (hneg : diff < 0#i16) :
    evm_ref.wrapping_sub_loop.body a b iter out bw =
      ok (ControlFlow.cont (iter1, out1, 1#i16)) := by
  have hl1 : lift (UScalar.hcast .I16 ai) = ok (UScalar.hcast .I16 ai) := rfl
  have hl2 : lift (UScalar.hcast .I16 bi) = ok (UScalar.hcast .I16 bi) := rfl
  have hneg' : diff.val < 0 := (IScalar.lt_equiv diff 0#i16).mp hneg
  simp [evm_ref.wrapping_sub_loop.body, hnext, ha, hb]
  simp only [hl1, hl2, bind_ok, h5, hd, h6, h7, hu]
  rw [ite_eq_left hneg']

/-- Generic fall-through step of the extracted body. -/
public theorem body_noBorrow (a b : WordBytes) (iter iter1 : ReverseRange)
    (out out1 : WordBytes) (bw : I16) (i : Usize) (ai bi : U8) (i5 diff : I16)
    (d : U8) (hnext : next iter = ok (.Some i, iter1))
    (ha : a.index_usize i = ok ai) (hb : b.index_usize i = ok bi)
    (h5 : UScalar.hcast .I16 ai - UScalar.hcast .I16 bi = ok i5)
    (hd : i5 - bw = ok diff)
    (h7 : lift (IScalar.hcast .U8 diff) = ok d)
    (hu : out.update i d = ok out1) (hnn : ¬ diff < 0#i16) :
    evm_ref.wrapping_sub_loop.body a b iter out bw =
      ok (ControlFlow.cont (iter1, out1, 0#i16)) := by
  have hl1 : lift (UScalar.hcast .I16 ai) = ok (UScalar.hcast .I16 ai) := rfl
  have hl2 : lift (UScalar.hcast .I16 bi) = ok (UScalar.hcast .I16 bi) := rfl
  have hnn' : ¬ diff.val < 0 := fun h => hnn ((IScalar.lt_equiv diff 0#i16).mpr h)
  simp [evm_ref.wrapping_sub_loop.body, hnext, ha, hb]
  simp only [hl1, hl2, bind_ok, h5, hd, h7, hu]
  rw [ite_eq_right hnn']

/-- A concrete extracted body step agrees with the arithmetic `digit` on the
two bytes it reads. The index/read equations are premises so the loop induction
can choose its own array-index representation. -/
public theorem body_digit (a b : WordBytes) (n : Usize) (hn0 : n.val ≠ 0) (hn : n.val ≤ 32)
    (out : WordBytes) (bw : I16) (hb0 : 0 ≤ bw.val) (hb1 : bw.val ≤ 1)
    (ai bi : U8) (ha : a.index_usize (n.wrapping_sub 1#usize) = ok ai)
    (hb : b.index_usize (n.wrapping_sub 1#usize) = ok bi) :
    ∃ (d : U8) (c : I16), evm_ref.wrapping_sub_loop.body a b (reverseTo n) out bw =
      ok (ControlFlow.cont (reverseTo (n.wrapping_sub 1#usize),
        out.set (n.wrapping_sub 1#usize) d, c)) ∧
      c.val = (digit ai.bv bi.bv bw.val.toNat).2 ∧
      d.bv = (digit ai.bv bi.bv bw.val.toNat).1 := by
  let i := n.wrapping_sub 1#usize
  have hi : i.val = n.val - 1 := next_val n (by omega)
  have hidx : i.val < 32 := by omega
  have ho : i.val < out.val.length := by rwa [out.property]
  have hnext : next (reverseTo n) = ok (.Some i, reverseTo i) := next_sub n (by omega)
  obtain ⟨i5, hi5, hi5v⟩ := i16_sub_val (UScalar.hcast .I16 ai) (UScalar.hcast .I16 bi)
    (hcast_pair_inbounds ai bi)
  obtain ⟨diff, hdiff, hdiffv⟩ := i16_sub_val i5 bw (by
    rw [hi5v, u8_hcast_i16_val, u8_hcast_i16_val]
    simp only [IScalar.inBounds]
    have hpow : (2 : Int) ^ (IScalarTy.I16.numBits - 1) = 32768 := by decide
    rw [hpow]
    have ha8 : (ai.val : Int) < 256 := by exact_mod_cast ai.bv.isLt
    have hb8 : (bi.val : Int) < 256 := by exact_mod_cast bi.bv.isLt
    omega)
  have hbw_nat : ((bw.val.toNat : Nat) : Int) = bw.val := by omega
  have hdiff' : diff.val = (ai.val : Int) - (bi.val : Int) - bw.val := by
    rw [hdiffv, hi5v, u8_hcast_i16_val, u8_hcast_i16_val]
  have hdiff_nat : diff.val = (ai.val : Int) - (bi.val : Int) - (bw.val.toNat : Int) := by omega
  by_cases hneg : diff.val < 0
  · obtain ⟨d, c, hcv, hdv⟩ := limb_borrow ai bi bw hb0 hb1 diff hdiff' hneg
    refine ⟨d, c, ?_, hcv, hdv⟩
    have hv256 : (256#i16).val = 256 := by decide
    obtain ⟨i6, hi6, hi6v⟩ := i16_add_val diff 256#i16 (by
      rw [hv256, hdiff']
      simp only [IScalar.inBounds]
      have hpow : (2 : Int) ^ (IScalarTy.I16.numBits - 1) = 32768 := by decide
      rw [hpow]
      have ha8 : (ai.val : Int) < 256 := by exact_mod_cast ai.bv.isLt
      have hb8 : (bi.val : Int) < 256 := by exact_mod_cast bi.bv.isLt
      omega)
    have hi6sum : i6.val = diff.val + 256 := by rw [hi6v, hv256]
    have ha8 : (ai.val : Int) < 256 := by exact_mod_cast ai.bv.isLt
    have hb8 : (bi.val : Int) < 256 := by exact_mod_cast bi.bv.isLt
    have hi60 : 0 ≤ i6.val := by omega
    have hi61 : i6.val < 256 := by omega
    have hd_eq : d = IScalar.hcast .U8 i6 := by
      apply UScalar.eq_of_val_eq
      change d.bv.toNat = (IScalar.hcast .U8 i6).bv.toNat
      rw [hdv, u8_narrow_eq i6 hi60 hi61]
      change (digit ai.bv bi.bv bw.val.toNat).1.toNat = (BitVec.ofNat 8 (i6.val.toNat % 256)).toNat
      rw [(digit_at ai bi bw.val.toNat).1, BitVec.toNat_ofNat]
      have hlt : (ai.val : Nat) < bi.val + bw.val.toNat := by
        have : (ai.val : Int) < (bi.val : Int) + bw.val := by omega
        omega
      have hpm := preMask_eq_int ai bi bw.val.toNat (by omega) diff.val hdiff_nat hneg
      rw [hi6sum]
      omega
    subst d
    have hcv0 : c = 1#i16 := by
      apply IScalar.eq_of_val_eq
      rw [hcv, (digit_at ai bi bw.val.toNat).2]
      have hlt : (ai.val : Nat) < bi.val + bw.val.toNat := by
        have : (ai.val : Int) < (bi.val : Int) + bw.val := by omega
        omega
      rw [ite_eq_left hlt]
      decide
    subst c
    have hu : out.update i (IScalar.hcast .U8 i6) = ok (out.set i (IScalar.hcast .U8 i6)) := by
      simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
    exact body_borrow a b (reverseTo n) (reverseTo i) out (out.set i (IScalar.hcast .U8 i6))
      bw i ai bi i5 diff i6 (IScalar.hcast .U8 i6) hnext ha hb hi5 hdiff hi6 rfl hu
      ((IScalar.lt_equiv diff 0#i16).mpr hneg)
  · obtain ⟨d, c, hcv, hdv⟩ := limb_noBorrow ai bi bw hb0 hb1 diff hdiff' hneg
    have ha8 : (ai.val : Int) < 256 := by exact_mod_cast ai.bv.isLt
    have hb8 : (bi.val : Int) < 256 := by exact_mod_cast bi.bv.isLt
    have hdiff0 : 0 ≤ diff.val := by omega
    have hdiff256 : diff.val < 256 := by omega
    refine ⟨d, c, ?_, hcv, hdv⟩
    have hd_eq : d = IScalar.hcast .U8 diff := by
      apply UScalar.eq_of_val_eq
      change d.bv.toNat = (IScalar.hcast .U8 diff).bv.toNat
      rw [hdv, u8_narrow_eq diff hdiff0 hdiff256]
      change (digit ai.bv bi.bv bw.val.toNat).1.toNat = (BitVec.ofNat 8 (diff.val.toNat % 256)).toNat
      rw [(digit_at ai bi bw.val.toNat).1, BitVec.toNat_ofNat]
      have hnb : ¬ (ai.val < bi.val + bw.val.toNat) := by
        intro hc
        have : (ai.val : Int) < (bi.val : Int) + bw.val := by omega
        omega
      have ha8 : (ai.val : Int) < 256 := by exact_mod_cast ai.bv.isLt
      have hb8 : (bi.val : Int) < 256 := by exact_mod_cast bi.bv.isLt
      have hpm := noBorrow_eq_int ai bi bw.val.toNat (by omega) diff.val hdiff_nat hneg
      omega
    subst d
    have hcv0 : c = 0#i16 := by
      apply IScalar.eq_of_val_eq
      rw [hcv, (digit_at ai bi bw.val.toNat).2]
      have hnb : ¬ (ai.val < bi.val + bw.val.toNat) := by
        intro hc
        have : (ai.val : Int) < (bi.val : Int) + bw.val := by omega
        omega
      rw [ite_eq_right hnb]
      decide
    subst c
    have hu : out.update i (IScalar.hcast .U8 diff) = ok (out.set i (IScalar.hcast .U8 diff)) := by
      simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
    exact body_noBorrow a b (reverseTo n) (reverseTo i) out (out.set i (IScalar.hcast .U8 diff))
      bw i ai bi i5 diff (IScalar.hcast .U8 diff) hnext ha hb hi5 hdiff rfl hu
      (fun h => hneg ((IScalar.lt_equiv diff 0#i16).mp h))

/-- The extracted SUB loop preserves the unvisited output suffix and appends
exactly the arithmetic `subDigits` bytes for the pairs it visits. -/
theorem subloop (a b : WordBytes) (n : Usize) (hn : n.val ≤ 32)
    (out : WordBytes) (bw : I16) (hb0 : 0 ≤ bw.val) (hb1 : bw.val ≤ 1) :
    ∃ result, evm_ref.wrapping_sub_loop (reverseTo n) a b out bw = ok result ∧
      (bytes result).reverse = ((bytes out).drop n.val).reverse ++
        (subDigits (pairs a b n.val) bw.val.toNat).1 := by
  unfold evm_ref.wrapping_sub_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 0
  · have hn' : n = 0#usize := by scalar_tac
    subst n
    refine ⟨out, ?_, ?_⟩
    · simp [evm_ref.wrapping_sub_loop.body, next_zero]
    · simp [pairs, subDigits]
  · let i := n.wrapping_sub 1#usize
    have hi : i.val + 1 = n.val := by
      have he : i.val = n.val - 1 := next_val n (by omega)
      omega
    have hidx : i.val < 32 := by omega
    have ha : i.val < a.val.length := by rwa [PicoEvm.AddReference.size]
    have hb : i.val < b.val.length := by rwa [PicoEvm.AddReference.size]
    have ho : i.val < out.val.length := by rwa [PicoEvm.AddReference.size]
    set ai := a.val[i.val]'ha with hai
    set bi := b.val[i.val]'hb with hbi
    have hreada : a.index_usize i = ok ai := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem ha, hai]
    have hreadb : b.index_usize i = ok bi := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hb, hbi]
    obtain ⟨d, c, hbody, hcv, hdv⟩ := body_digit a b n hn0 hn out bw hb0 hb1 ai bi hreada hreadb
    have hcb0 : 0 ≤ c.val := by omega
    have hcb1 : c.val ≤ 1 := by
      rw [hcv]
      exact_mod_cast digit_borrow_le ai.bv bi.bv bw.val.toNat
    have hcnat : c.val.toNat = (digit ai.bv bi.bv bw.val.toNat).2 := by omega
    obtain ⟨r, hr, hbytes⟩ := subloop a b i (by omega) (out.set i d) c hcb0 hcb1
    refine ⟨r, ?_, ?_⟩
    · simpa [hbody, evm_ref.wrapping_sub_loop] using hr
    · rw [hbytes, updated_suffix out i hidx d, ← hi, pairs_succ a b i.val hidx]
      simp only [subDigits, List.append_assoc, List.singleton_append]
      rw [← hai, ← hbi, hdv, hcnat]
termination_by n.val
decreasing_by
  change i.val < n.val
  omega

/-- The complete extracted word operation agrees with the arithmetic SUB loop
on all 32 input byte pairs. -/
theorem wrapping_sub_agrees (a b : WordBytes) :
    ∃ result, evm_ref.wrapping_sub a b = ok result ∧
      (bytes result).reverse = (subDigits (pairs a b 32) 0).1 := by
  obtain ⟨out, hout⟩ : ∃ out, core.array.repeat 32#usize core.U8.Insts.CoreCloneClone 0#u8 = ok out :=
    ⟨Aeneas.Std.Array.repeat 32#usize 0#u8, PicoEvm.MulReference.repeat_zero 32#usize⟩
  obtain ⟨r, hr, hbytes⟩ := subloop a b 32#usize (by simp) out 0#i16 (by decide) (by decide)
  refine ⟨r, ?_, ?_⟩
  · unfold evm_ref.wrapping_sub
    simp [hout, CoreModels.core.iter.traits.iterator.Iterator.rev.default,
      CoreModels.core.iter.adapters.rev.Rev.new]
    exact hr
  · simpa [bytes, PicoEvm.AddReference.size] using hbytes

theorem wrapping_sub_word (a b : WordBytes) :
    ∃ result, evm_ref.wrapping_sub a b = ok result ∧ decode result = decode a - decode b := by
  obtain ⟨r, hr, he⟩ := wrapping_sub_agrees a b
  have hl (w : WordBytes) : (bytes w).length = 32 := by simp [bytes]
  have hp : pairs a b 32 = (bytes a).reverse.zip (bytes b).reverse := by
    unfold pairs
    rw [← hl a, List.take_length, List.take_of_length_le (by rw [hl b, hl a])]
  have hlen (w : WordBytes) : (bytes w).reverse.length = 32 := by simpa using hl w
  have h := subDigits_word (pairs a b 32) (by simp [hp, hlen])
  refine ⟨r, hr, ?_⟩
  rw [decode_value r, he, h, hp, List.map_fst_zip (by simp [hlen]),
    List.map_snd_zip (by simp [hlen]), ← decode_value, ← decode_value]

end PicoEvm.ThumbSub
