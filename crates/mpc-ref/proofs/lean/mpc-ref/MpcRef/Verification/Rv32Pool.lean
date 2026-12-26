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

private theorem successor (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    ∃ k : Usize, i + 1#usize = ok k ∧ k.val = i.val + 1 := by
  have hspec := Usize.add_bv_spec (x := i) (y := 1#usize) (by simpa using h)
  have heq := UScalar.add_equiv i 1#usize
  cases hm : (i + 1#usize : RustM Usize).match with
  | ok k =>
    rw [hm] at heq
    exact ⟨k, RustM.match.isOk.mp hm, by simpa using heq.2.1⟩
  | vis e k =>
    rw [RustM.match.isVis.mp hm] at hspec
    simp at hspec
  | div =>
    rw [hm] at heq
    contradiction

/-- A successful take returns the current entry and advances exactly once. -/
theorem take_at (pool : rv32.Pool) (triple : Triple)
    (hread : pool.triples.val[pool.i.val]? = some triple) :
    ∃ k : Usize, k.val = pool.i.val + 1 ∧
      rv32.Pool.take pool = ok (.Ok triple, {pool with i := k}) := by
  have hi := (List.getElem?_eq_some_iff.mp hread).1
  obtain ⟨k, hk, hkv⟩ := successor pool.i (Nat.le_trans hi pool.triples.property)
  have hen : rv32.Pool.ensure pool 1#usize = ok (.Ok ()) := by
    rw [ensure_eq pool _ (Nat.le_of_lt hi)]
    have h : ¬ pool.triples.val.length - pool.i.val < (1#usize).val := by
      have h1 : (1#usize).val = 1 := by scalar_tac
      rw [h1]
      omega
    rw [ite_eq_right h]
  have hindex : Slice.index_usize pool.triples pool.i = ok triple := by
    simp [Slice.index_usize, hread]
  refine ⟨k, hkv, ?_⟩
  simp [rv32.Pool.take, hen, hindex, hk,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

/-- Exhaustion returns the Rust error and does not advance the cursor. -/
theorem take_end (pool : rv32.Pool) (hi : pool.i.val = pool.triples.val.length) :
    rv32.Pool.take pool = ok (.Err .ShortTriples, pool) := by
  have hen : rv32.Pool.ensure pool 1#usize = ok (.Err .ShortTriples) := by
    rw [ensure_eq pool _ (Nat.le_of_eq hi), hi, Nat.sub_self]
    have h : 0 < (1#usize).val := by scalar_tac
    rw [ite_eq_left h]
  simp [rv32.Pool.take, hen,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

/-- The suffix returned by the guest starts at the number of used triples. -/
theorem suffix_at (ts : Slice Triple) (i : Usize) (hi : i.val ≤ ts.val.length) :
    ∃ rest : Slice Triple, rest.val = ts.val.drop i.val ∧
      core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Triple)
        ts {start := i} = ok rest := by
  let rest := Slice.from (ts.val.drop i.val) (by
    rw [List.length_drop]
    exact (Nat.sub_le ..).trans ts.property)
  have ht : (ts.val.drop i.val).take (ts.val.length - i.val) = ts.val.drop i.val := by
    rw [← List.length_drop]
    simp
  refine ⟨rest, Slice.from_val _ _, ?_⟩
  simp [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice,
    hi, List.slice, ht, rest]

end MpcRef.Rv32Pool
