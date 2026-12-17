import LeanRV32D.InstsEnd
import MpcRef.Verification.Rv32Xor
import Lean.Util.CollectAxioms

/-! Connect the extracted XOR path to the generated execution clause. The
register-read effects remain explicit; this is not fetch or state refinement. -/

open Aeneas.Std RustM
open LeanRV32D LeanRV32D.Functions
open Sail.ArchSem

namespace MpcRef.SailXor

private theorem free_bind_assoc {Eff : Type v} [Sail.ArchSem.Effect Eff]
    (x : Sail.ArchSem.FreeM Eff α) (f : α → Sail.ArchSem.FreeM Eff β)
    (g : β → Sail.ArchSem.FreeM Eff γ) :
    (x >>= f) >>= g = x >>= (fun a => f a >>= g) := by
  induction x with
  | pure a => rfl
  | impure op k ih =>
    change Sail.ArchSem.FreeM.impure op _ = Sail.ArchSem.FreeM.impure op _
    congr 1
    funext r
    exact ih r

theorem execute_xor (rs2 rs1 rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, .XOR)) = (do
      let a ← rX_bits rs1
      let b ← rX_bits rs2
      wX_bits rd (a ^^^ b)
      pure RETIRE_SUCCESS) := by
  unfold execute_Make_instruction_R
  simp only [free_bind_assoc]
  rfl

private theorem lift_bind {Eff : Type} [Effect Eff] {M : Type → Type} [Monad M] [LawfulMonad M]
    (handle : (e : Eff) → M (Effect.ret e)) (x : FreeM Eff α) (f : α → FreeM Eff β) :
    FreeM.liftM handle (x >>= f) = (FreeM.liftM handle x >>= fun a => FreeM.liftM handle (f a)) := by
  induction x with
  | pure a =>
    change FreeM.liftM handle (f a) = (pure a >>= fun a => FreeM.liftM handle (f a))
    simp
  | impure op k ih =>
    change (handle op >>= fun r => FreeM.liftM handle (k r >>= f)) =
      ((handle op >>= fun r => FreeM.liftM handle (k r)) >>= fun a => FreeM.liftM handle (f a))
    simp only [LawfulMonad.bind_assoc, ih]

/-- Compare the Rust result with the generated XOR clause under an effect
handler. The assumptions concern interpreted register reads, not equality
of a raw register-read effect with a pure value. -/
theorem execute_xor_agrees {M : Type → Type} [Monad M] [LawfulMonad M]
    (handle : (e : (Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice) → M (Effect.ret e))
    (g : mpc_ref.rv32.RvGuest) (inst : U32) (pool : mpc_ref.rv32.Pool)
    (h : Rv32Xor.IsXor inst) (rs2 rs1 rd : regidx)
    (h1 : ∀ a, mpc_ref.rv32.clear_u32 (Rv32Xor.readField g inst 15) = ok a →
      FreeM.liftM handle (rX_bits rs1) = pure a.bv)
    (h2 : ∀ b, mpc_ref.rv32.clear_u32 (Rv32Xor.readField g inst 20) = ok b →
      FreeM.liftM handle (rX_bits rs2) = pure b.bv) :
    ∃ out value,
      mpc_ref.rv32.RvGuest.op_reg g inst pool = ok (.Ok out, pool) ∧
      mpc_ref.rv32.clear_u32 out = ok value ∧
      FreeM.liftM handle (execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, .XOR))) = (do
        FreeM.liftM handle (wX_bits rd value.bv)
        pure RETIRE_SUCCESS) := by
  obtain ⟨out, a, b, ha, hb, hreg, ho⟩ := Rv32Xor.op_reg_xor g inst pool h
  refine ⟨out, a ^^^ b, hreg, ho, ?_⟩
  rw [execute_xor]
  simp only [lift_bind, h1 a ha, h2 b hb, pure_bind]
  rfl

end MpcRef.SailXor

open Lean in
run_cmd do
  for theoremName in [``MpcRef.SailXor.execute_xor, ``MpcRef.SailXor.execute_xor_agrees] do
    for axiomName in ← collectAxioms theoremName do
      -- InstsEnd combines integer and floating-point instruction bodies in
      -- one definition. Only this external-model gate permits that footprint.
      unless [``propext, ``Quot.sound, ``Classical.choice,
          `riscv_f16Add, `riscv_f16Lt_quiet, `riscv_f16ToF32, `riscv_f32Add,
          `riscv_f32Lt_quiet, `riscv_f32ToF64, `riscv_f64Add, `riscv_f64Lt_quiet,
          `sys_enable_experimental_extensions].contains axiomName do
        throwError "Unexpected axiom in {theoremName}: {axiomName}"
