import LeanRV32IM.Prelude
import MpcRef.Verification.Rv32Compare
import Lean.Util.CollectAxioms

/-! Bridge to the actual comparison operators used by Sail's RV32 BLT and BGE
execution clauses. This does not relate register reads, branch decoding,
exceptions, or the next PC. Build this file with `scripts/check-sail-rv32.sh`. -/

open Aeneas.Std RustM

namespace MpcRef.SailCompare

open LeanRV32IM.Functions

theorem blt_agrees (a b : U32) :
    mpc_ref.rv32.signed_lt a b = ok (zopz0zI_s a.bv b.bv) := by
  rw [Rv32Compare.signed_lt_correct]
  rfl

theorem bge_agrees (a b : U32) :
    (do let lt ← mpc_ref.rv32.signed_lt a b; ok (!lt)) = ok (zopz0zKzJ_s a.bv b.bv) := by
  rw [blt_agrees, Aeneas.Std.bind_ok]
  congr 1
  simp [zopz0zI_s, zopz0zKzJ_s]

end MpcRef.SailCompare

open Lean in
run_cmd do
  for theoremName in [``MpcRef.SailCompare.blt_agrees, ``MpcRef.SailCompare.bge_agrees] do
    for axiomName in ← collectAxioms theoremName do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains axiomName do
        throwError "Unexpected axiom in {theoremName}: {axiomName}"
