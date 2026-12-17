import MpcRef.Verification.Rv32Pool
import MpcRef.Verification.Rv32Mask
import MpcRef.Verification.BeaverBytes
import MpcRef.Verification.ShareEncoding

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32And

/-- On the two-secret path, AND takes the indexed triple before masking or
calling the Beaver gate. This theorem describes the call sequence, not the
correctness or privacy of the gate itself. -/
theorem and_regs_private (a b : Share) (pool : rv32.Pool) (triple : Triple)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hread : pool.triples.val[pool.i.val]? = some triple) :
    ∃ k : Usize, k.val = pool.i.val + 1 ∧
      rv32.and_regs a b pool = (do
        let x ← rv32.mask_low32 a
        let y ← rv32.mask_low32 b
        let z ← rv32.beaver_and x y triple
        let out ← rv32.mask_low32 z
        ok (core.result.Result.Ok out, {pool with i := k})) := by
  obtain ⟨k, hk, ht⟩ := Rv32Pool.take_at pool triple hread
  exact ⟨k, hk, by
    simp [rv32.and_regs, ha, hb, ht,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]⟩

/-- A private AND with an exhausted pool never reaches the gate. -/
theorem and_regs_private_end (a b : Share) (pool : rv32.Pool)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hi : pool.i.val = pool.triples.val.length) :
    rv32.and_regs a b pool = ok (.Err .ShortTriples, pool) := by
  simp [rv32.and_regs, ha, hb, Rv32Pool.take_end pool hi,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

/-- Given a valid indexed triple, the two-secret helper succeeds, consumes
exactly that entry, and reconstructs the AND of the original RV32 operands. -/
theorem and_regs_private_correct (a b : Share) (pool : rv32.Pool) (triple : Triple)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hread : pool.triples.val[pool.i.val]? = some triple)
    (valid : ∀ j : Fin 32, BeaverBytes.openedByte triple.c j =
      BeaverBytes.openedByte triple.a j &&& BeaverBytes.openedByte triple.b j) :
    ∃ (out : Share) (k : Usize), k.val = pool.i.val + 1 ∧
      rv32.and_regs a b pool = ok (.Ok out, {pool with i := k}) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
  obtain ⟨k, hk, hpath⟩ := and_regs_private a b pool triple ha hb hread
  obtain ⟨x, hx, _, hcx⟩ := Rv32Mask.mask_low32_open a
  obtain ⟨y, hy, _, hcy⟩ := Rv32Mask.mask_low32_open b
  obtain ⟨z, hz, hc⟩ := BeaverBytes.beaver_open_low32 x y triple valid
  obtain ⟨out, ho, _, hco⟩ := Rv32Mask.mask_low32_open z
  exact ⟨out, k, hk, by simp only [hpath, hx, hy, hz, ho, bind_ok],
    by rw [hco, hc, hcx, hcy]⟩

/-- With a public left operand, register AND needs no dealer entry. -/
theorem and_regs_public_left (a b : Share) (pool : rv32.Pool)
    (ha : rv32.is_public a = ok true) :
    ∃ out, rv32.and_regs a b pool = ok (.Ok out, pool) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
  let x := RegisterLogic.lowWord a.device ^^^ RegisterLogic.lowWord a.server
  have hx : rv32.clear_u32 a = ok x := RegisterLogic.clear_u32_correct a
  obtain ⟨out, y, hy, he, ho⟩ := ShareEncoding.and_imm_open b x
  refine ⟨out, by simp [rv32.and_regs, ha, hx, he], ?_⟩
  simp only [hx, hy, bind_ok]
  rw [ho]
  congr 1
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (BitVec.and_comm _ _))

/-- The right public fast path is used when the left test is false. -/
theorem and_regs_public_right (a b : Share) (pool : rv32.Pool)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok true) :
    ∃ out, rv32.and_regs a b pool = ok (.Ok out, pool) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
  let y := RegisterLogic.lowWord b.device ^^^ RegisterLogic.lowWord b.server
  have hy : rv32.clear_u32 b = ok y := RegisterLogic.clear_u32_correct b
  obtain ⟨out, x, hx, he, ho⟩ := ShareEncoding.and_imm_open a y
  exact ⟨out, by simp [rv32.and_regs, ha, hb, hy, he], by simp only [hx, hy, bind_ok, ho]⟩

end MpcRef.Rv32And
