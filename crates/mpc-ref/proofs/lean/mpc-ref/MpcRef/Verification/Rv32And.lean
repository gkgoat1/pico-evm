import MpcRef.Verification.Rv32Pool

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

end MpcRef.Rv32And
