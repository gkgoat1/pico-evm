import LeanRV32IM.MextInsts
import MpcRef.Verification.Rv32Xor
import Lean.Util.CollectAxioms

/-! Connect the extracted XOR path to the generated execution clause. The
register-read effects remain explicit; this is not fetch or state refinement. -/

open Aeneas.Std RustM
open LeanRV32IM LeanRV32IM.Functions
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
    execute_RTYPE rs2 rs1 rd .XOR = (do
      let a ← rX_bits rs1
      let b ← rX_bits rs2
      wX_bits rd (a ^^^ b)
      pure RETIRE_SUCCESS) := by
  unfold execute_RTYPE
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
      FreeM.liftM handle (execute_RTYPE rs2 rs1 rd .XOR) = (do
        FreeM.liftM handle (wX_bits rd value.bv)
        pure RETIRE_SUCCESS) := by
  obtain ⟨out, a, b, ha, hb, hreg, ho⟩ := Rv32Xor.op_reg_xor g inst pool h
  refine ⟨out, a ^^^ b, hreg, ho, ?_⟩
  rw [execute_xor]
  simp only [lift_bind, h1 a ha, h2 b hb, pure_bind]
  rfl

private theorem slice_mask (x : BitVec 32) (lo hi : Nat) :
    (Sail.BitVec.extractLsb x hi lo).toNat =
      (((x >>> lo).toNat) &&& (2^(hi-lo+1)-1)) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem reg_backwards (x : BitVec 5) :
    encdec_reg_backwards x = pure (.Regidx x) := by
  simp [encdec_reg_backwards, Functions.base_E_enabled, Functions.regidx_bit_width, LeanRV32IM.not]
  congr 2
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt x.isLt

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem decode_xor (inst : U32) (h : Rv32Xor.IsXor inst) :
    encdec_backwards inst.bv = pure (.RTYPE
      (.Regidx (Sail.BitVec.extractLsb inst.bv 24 20),
       .Regidx (Sail.BitVec.extractLsb inst.bv 19 15),
       .Regidx (Sail.BitVec.extractLsb inst.bv 11 7), .XOR)) := by
  have hop : Sail.BitVec.extractLsb inst.bv 6 0 = (0x33 : BitVec 7) := by
    apply BitVec.eq_of_toNat_eq
    rw [slice_mask]
    exact congrArg BitVec.toNat h.1
  have h3 : Sail.BitVec.extractLsb inst.bv 14 12 = (4 : BitVec 3) := by
    apply BitVec.eq_of_toNat_eq
    rw [slice_mask]
    exact congrArg BitVec.toNat h.2.1
  have h7 : Sail.BitVec.extractLsb inst.bv 31 25 = (0 : BitVec 7) := by
    apply BitVec.eq_of_toNat_eq
    rw [slice_mask]
    exact congrArg BitVec.toNat h.2.2
  simp [encdec_backwards, hop, h3, h7, encdec_uop_backwards_matches,
    encdec_reg_backwards_matches, Functions.base_E_enabled, LeanRV32IM.not,
    reg_backwards, pure, Bind.bind, FreeM.bind]

/-- Both decoders take each register number from the same five bits. -/
theorem reg_field_agrees (inst : U32) (lo : Nat) :
    (Rv32Xor.regField inst lo).val = (Sail.BitVec.extractLsb inst.bv (lo+4) lo).toNat := by
  unfold Rv32Xor.regField
  rw [UScalar.cast_val_eq]
  have hw : lo + 4 - lo + 1 = 5 := by omega
  have hs : (Sail.BitVec.extractLsb inst.bv (lo + 4) lo).toNat =
      ((inst.bv >>> lo).toNat &&& 31) :=
    (slice_mask inst.bv lo (lo + 4)).trans
      (congrArg (fun n => (inst.bv >>> lo).toNat &&& (2^n-1)) hw)
  change (((inst.bv >>> lo).toNat &&& 31) % (2^UScalarTy.Usize.numBits)) = _
  rw [hs]
  apply Nat.mod_eq_of_lt
  have hm : (inst.bv >>> lo).toNat &&& 31 < 32 := by
    rw [show ∀ n : Nat, n &&& 31 = n % 32 from
      fun n => Nat.and_two_pow_sub_one_eq_mod n 5]
    exact Nat.mod_lt _ (by decide)
  exact Nat.lt_of_lt_of_le hm (by
    change 32 ≤ 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide)

/-- Sail decodes and executes XOR on the same bytes used by the extracted
Rust operation. The state handler must still supply matching source reads. -/
theorem decoded_xor_agrees {M : Type → Type} [Monad M] [LawfulMonad M]
    (handle : (e : (Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice) → M (Effect.ret e))
    (g : mpc_ref.rv32.RvGuest) (inst : U32) (pool : mpc_ref.rv32.Pool)
    (h : Rv32Xor.IsXor inst)
    (h1 : ∀ a, mpc_ref.rv32.clear_u32 (Rv32Xor.readField g inst 15) = ok a →
      FreeM.liftM handle (rX_bits (.Regidx (Sail.BitVec.extractLsb inst.bv 19 15))) = pure a.bv)
    (h2 : ∀ b, mpc_ref.rv32.clear_u32 (Rv32Xor.readField g inst 20) = ok b →
      FreeM.liftM handle (rX_bits (.Regidx (Sail.BitVec.extractLsb inst.bv 24 20))) = pure b.bv) :
    ∃ out value,
      mpc_ref.rv32.RvGuest.op_reg g inst pool = ok (.Ok out, pool) ∧
      mpc_ref.rv32.clear_u32 out = ok value ∧
      encdec_backwards inst.bv = pure (.RTYPE
        (.Regidx (Sail.BitVec.extractLsb inst.bv 24 20),
         .Regidx (Sail.BitVec.extractLsb inst.bv 19 15),
         .Regidx (Sail.BitVec.extractLsb inst.bv 11 7), .XOR)) ∧
      FreeM.liftM handle (execute_RTYPE
        (.Regidx (Sail.BitVec.extractLsb inst.bv 24 20))
        (.Regidx (Sail.BitVec.extractLsb inst.bv 19 15))
        (.Regidx (Sail.BitVec.extractLsb inst.bv 11 7)) .XOR) = (do
        FreeM.liftM handle (wX_bits (.Regidx (Sail.BitVec.extractLsb inst.bv 11 7)) value.bv)
        pure RETIRE_SUCCESS) := by
  obtain ⟨out, value, hrust, hopen, hsail⟩ := execute_xor_agrees handle g inst pool h _ _ _ h1 h2
  exact ⟨out, value, hrust, hopen, decode_xor inst h, hsail⟩

end MpcRef.SailXor

open Lean in
run_cmd do
  for theoremName in [``MpcRef.SailXor.execute_xor, ``MpcRef.SailXor.execute_xor_agrees,
      ``MpcRef.SailXor.decode_xor, ``MpcRef.SailXor.reg_field_agrees,
      ``MpcRef.SailXor.decoded_xor_agrees] do
    for axiomName in ← collectAxioms theoremName do
      -- The full decoder includes experimental encodings. Even for XOR,
      -- its syntactic footprint includes this upstream platform query.
      let usesDecoder := theoremName == ``MpcRef.SailXor.decode_xor ||
        theoremName == ``MpcRef.SailXor.decoded_xor_agrees
      unless [``propext, ``Quot.sound, ``Classical.choice].contains axiomName ||
          (usesDecoder && axiomName == `sys_enable_experimental_extensions) do
        throwError "Unexpected axiom in {theoremName}: {axiomName}"
