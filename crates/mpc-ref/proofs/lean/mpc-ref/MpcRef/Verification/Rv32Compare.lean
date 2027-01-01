module

public import MpcRef.Extraction

@[expose] public section
open Aeneas.Std RustM

namespace MpcRef.Rv32Compare

/-- The Rust comparison used by BLT and BGE agrees with signed RV32 order.
This bridge covers the comparison helper, not decoding, PC update or Sail. -/
theorem signed_lt_correct (a b : U32) :
    mpc_ref.rv32.signed_lt a b = ok (a.bv.slt b.bv) := by
  unfold mpc_ref.rv32.signed_lt
  simp only [lift]
  have hlt (x y : U32) : decide (x < y) = x.bv.ult y.bv := by
    simp only [UScalar.lt_equiv, BitVec.ult, UScalar.val]
  have hmask (x : U32) : (x &&& 2147483648#u32).bv =
      if x.bv.msb then 2147483648#32 else 0#32 := by
    rw [UScalar.bv_and]
    exact BitVec.and_twoPow x.bv 31
  have heq (x y : U32) : x = y ↔ x.bv = y.bv := by
    cases x
    cases y
    simp
  have hu := @BitVec.ult_eq_msb_of_msb_neq 32 a.bv b.bv
  have hs := @BitVec.slt_eq_ult_of_msb_eq 32 a.bv b.bv
  have ht := @BitVec.slt_eq_not_ult_of_msb_neq 32 a.bv b.bv
  simp only [bind_ok, bne_iff_ne, ne_eq, heq, gt_iff_lt, hlt]
  simp only [U32.bv, hmask]
  cases ha : a.bv.msb <;> cases hb : b.bv.msb <;> simp_all [BitVec.ult]

end MpcRef.Rv32Compare
