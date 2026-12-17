import MpcRef.Extraction

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32Pool

/-- An in-bounds cursor can subtract its index without underflow. The
extracted guard compares the request with the exact remaining length. -/
theorem ensure_eq (pool : rv32.Pool) (n : Usize) (hi : pool.i.val ≤ pool.triples.val.length) :
    rv32.Pool.ensure pool n =
      ok (if pool.triples.val.length - pool.i.val < n.val then .Err .ShortTriples else .Ok ()) := by
  let len := Slice.len pool.triples
  have hlen : len.val = pool.triples.val.length := Slice.len_val _
  let remaining : Usize := ⟨BitVec.ofNat _ (len.val - pool.i.val)⟩
  have hsub : len - pool.i = ok remaining := by
    change UScalar.sub len pool.i = _
    rw [UScalar.sub, ite_eq_right (by omega : ¬ len.val < pool.i.val)]
  have hrem : remaining.val = pool.triples.val.length - pool.i.val := by
    change (BitVec.ofNat _ (len.val - pool.i.val)).toNat = _
    have hb := len.bv.isLt
    change len.val < 2^UScalarTy.Usize.numBits at hb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]
  simp only [rv32.Pool.ensure, core.slice.Slice.len, rust_primitives.slice.slice_length,
    bind_ok, ← show len = Slice.len pool.triples from rfl, hsub]
  simp only [UScalar.lt_equiv, hrem]
  split <;> rfl

end MpcRef.Rv32Pool
