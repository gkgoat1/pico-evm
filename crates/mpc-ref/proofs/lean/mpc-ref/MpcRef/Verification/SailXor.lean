import LeanRV32IM.MextInsts
import MpcRef.Verification.Rv32Xor
import Lean.Util.CollectAxioms
import Sail.ArchSemSequential
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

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

abbrev State := SequentialState LeanRV32IM.RegisterType

private def slot : Nat → Register
  | 1 => .x1
  | 2 => .x2
  | 3 => .x3
  | 4 => .x4
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 8 => .x8
  | 9 => .x9
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 15 => .x15
  | 16 => .x16
  | 17 => .x17
  | 18 => .x18
  | 19 => .x19
  | 20 => .x20
  | 21 => .x21
  | 22 => .x22
  | 23 => .x23
  | 24 => .x24
  | 25 => .x25
  | 26 => .x26
  | 27 => .x27
  | 28 => .x28
  | 29 => .x29
  | 30 => .x30
  | _ => .x31

private theorem slot_type (i : Fin 32) : RegisterType (slot i.val) = BitVec 32 := by
  fin_cases i <;> rfl

private def cell (s : State) (i : Fin 32) : Option (BitVec 32) :=
  (s.regs.get? (slot i.val)).map (cast (slot_type i))

def put (s : State) (i : Fin 32) (w : BitVec 32) : State :=
  if i.val = 0 then s
  else {s with regs := s.regs.insert (slot i.val) (cast (slot_type i).symm w)}

def value (s : State) (i : BitVec 5) : Option (BitVec 32) :=
  if i = 0 then some 0 else cell s i.toFin

private def slotNumber : Register → Nat
  | .x1 => 1
  | .x2 => 2
  | .x3 => 3
  | .x4 => 4
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27
  | .x28 => 28
  | .x29 => 29
  | .x30 => 30
  | .x31 => 31
  | _ => 0

private theorem slotNumber_slot (i : Fin 32) (hi : i.val ≠ 0) :
    slotNumber (slot i.val) = i.val := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals rfl

private theorem slot_injective_nonzero (i j : Fin 32) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (h : slot i.val = slot j.val) : i = j :=
  Fin.ext ((slotNumber_slot i hi).symm.trans ((congrArg slotNumber h).trans (slotNumber_slot j hj)))

/-- A write updates only the selected nonzero register. -/
theorem value_put (s : State) (i j : BitVec 5) (w : BitVec 32) :
    value (put s i.toFin w) j = if i ≠ 0 ∧ i = j then some w else value s j := by
  by_cases hi : i = 0
  · subst i
    simp [put]
  have hin : i.toNat ≠ 0 := by
    intro h
    apply hi
    exact BitVec.eq_of_toNat_eq h
  by_cases hj : j = 0
  · subst j
    simp [value]
  have hjn : j.toNat ≠ 0 := by
    intro h
    apply hj
    exact BitVec.eq_of_toNat_eq h
  by_cases h : i = j
  · subst j
    change i ≠ (0#5) at hi
    simp [value, put, hi, hin, cell]
  have hne : slot i.toNat ≠ slot j.toNat := by
    intro he
    exact h (BitVec.eq_of_toNat_eq (congrArg Fin.val (slot_injective_nonzero _ _ hin hjn he)))
  change j ≠ (0#5) at hj
  simp [value, put, hj, hin, h, cell, Std.ExtDHashMap.get?_insert, hne]

set_option maxHeartbeats 2500000 in
theorem read_rule (s : State) (i : BitVec 5) (w : BitVec 32)
    (h : value s i = some w) :
    interpretSailEffects (rX_bits (.Regidx i)) s = .ok w s := by
  rcases i with ⟨i⟩
  fin_cases i <;>
    simp [value, cell] at h <;>
    (try dsimp [slot] at h) <;>
    simp [rX_bits, rX, Sail.BitVec.toNatInt, interpretSailEffects, interpretInstructionEffect,
      PreSail.readReg, FreeM.liftM, FreeM.bind, zero_reg, regval_from_reg, pure, EStateM.pure,
      Bind.bind, EStateM.bind, MonadStateOf.get, get, getThe, EStateM.get]
  · exact h
  all_goals
    obtain ⟨v, hv, hvw⟩ := h
    change v = w at hvw
    subst w
    erw [hv]
    rfl

set_option maxHeartbeats 2500000 in
theorem write_rule (s : State) (i : BitVec 5) (w : BitVec 32) :
    interpretSailEffects (wX_bits (.Regidx i) w) s = .ok () (put s i.toFin w) := by
  rcases i with ⟨i⟩
  fin_cases i <;>
    simp [put, slot, wX_bits, wX, Sail.BitVec.toNatInt, interpretSailEffects, interpretInstructionEffect,
      PreSail.writeReg, FreeM.liftM, FreeM.bind, regval_into_reg, xreg_write_callback, pure, EStateM.pure,
      Bind.bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] <;> rfl

/-- The sequential Sail interpreter retires XOR and changes only its
specified destination. For x0, there is no register-store update. -/
theorem execute_xor_state (s : State) (rs2 rs1 rd : BitVec 5) (a b : BitVec 32)
    (ha : value s rs1 = some a) (hb : value s rs2 = some b) :
    interpretSailEffects (execute_RTYPE (.Regidx rs2) (.Regidx rs1) (.Regidx rd) .XOR) s =
      .ok RETIRE_SUCCESS (put s rd.toFin (a ^^^ b)) := by
  rw [execute_xor]
  unfold interpretSailEffects
  simp only [lift_bind]
  let step : ArchSemSeqM exception ExecutionResult := do
    let x ← interpretSailEffects (rX_bits (.Regidx rs1))
    let y ← interpretSailEffects (rX_bits (.Regidx rs2))
    interpretSailEffects (wX_bits (.Regidx rd) (x ^^^ y))
    pure RETIRE_SUCCESS
  change step s = _
  simp only [step, Bind.bind, EStateM.bind, read_rule s rs1 a ha,
    read_rule s rs2 b hb, write_rule]
  rfl

private abbrev Guest := mpc_ref.rv32.RvGuest
private abbrev Regs := Aeneas.Std.Array mpc_ref.Share 32#usize

private def opened (r : mpc_ref.Share) : BitVec 32 :=
  (RegisterLogic.lowWord r.device ^^^ RegisterLogic.lowWord r.server).bv

private def raw (rs : Regs) (i : BitVec 5) : mpc_ref.Share :=
  rs.val[i.toNat]'(by simpa using i.isLt)

/-- Architectural x0 is independent of the backing Rust array slot. -/
def RegMatch (g : Guest) (s : State) : Prop :=
  ∀ i : BitVec 5, value s i = some (if i = 0 then 0 else opened (raw g.regs i))

private theorem raw_set (rs : Regs) (d : Usize) (out : mpc_ref.Share) (i : BitVec 5) :
    raw (rs.set d out) i = if d.val = i.toNat then out else raw rs i := by
  unfold raw
  simp only [Aeneas.Std.Array.set_val_eq]
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact List.getElem_set_ne h _

private theorem normalized_read (g : Guest) (s : State) (hs : RegMatch g s)
    (zero : mpc_ref.Share) (hz : opened zero = 0)
    (inst : U32) (k : Nat) (i : BitVec 5) (hi : (Rv32Xor.regField inst k).val = i.toNat)
    (a : U32)
    (ha : mpc_ref.rv32.clear_u32
      (Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst k) = ok a) :
    value s i = some a.bv := by
  rw [RegisterLogic.clear_u32_correct] at ha
  have hop := congrArg U32.bv (RustM.ok_injective ha)
  have hr : Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst k =
      raw (g.regs.set 0#usize zero) i := by
    unfold Rv32Xor.readField raw
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hi]
  change opened (Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst k) = a.bv at hop
  rw [hr, raw_set] at hop
  rw [hs i, ← hop]
  by_cases h : i = 0
  · subst i
    simp [hz]
  · have hn : i.toNat ≠ 0 := fun he => h (BitVec.eq_of_toNat_eq he)
    change i ≠ 0#5 at h
    simp [h, hn]

/-- Starting from matching register files, the extracted XOR step and
Sail's sequential XOR clause produce matching integer registers. Rust
advances its PC by four; Sail's outer retirement step is not modeled here. -/
theorem step_xor_registers (g : Guest) (s : State) (hs : RegMatch g s) (inst : U32)
    (ts : Slice mpc_ref.Triple) (h : Rv32Xor.IsXor inst) :
    ∃ g' s',
      mpc_ref.rv32.RvGuest.step g inst ts = ok (.Ok (), g', ts) ∧
      interpretSailEffects (execute_RTYPE
        (.Regidx (Sail.BitVec.extractLsb inst.bv 24 20))
        (.Regidx (Sail.BitVec.extractLsb inst.bv 19 15))
        (.Regidx (Sail.BitVec.extractLsb inst.bv 11 7)) .XOR) s = .ok RETIRE_SUCCESS s' ∧
      RegMatch g' s' ∧ g'.pc = g.pc.wrapping_add 4#u32 := by
  obtain ⟨zero, hz, hzero⟩ := ShareEncoding.from_u32_shares_open 0#u32 0#u32
  have hinit : mpc_ref.rv32.zero_share = ok zero := by simpa [mpc_ref.rv32.zero_share] using hz
  rw [RegisterLogic.clear_u32_correct] at hzero
  have hzero' : opened zero = 0 := congrArg U32.bv (RustM.ok_injective hzero)
  obtain ⟨out, a, b, ha, hb, ho, hstep⟩ := Rv32Xor.step_xor g inst ts h zero hinit
  let d : BitVec 5 := Sail.BitVec.extractLsb inst.bv 11 7
  let rd := Rv32Xor.regField inst 7
  have hd : rd.val = d.toNat := reg_field_agrees inst 7
  have h1 := normalized_read g s hs zero hzero' inst 15 _ (reg_field_agrees inst 15) a ha
  have h2 := normalized_read g s hs zero hzero' inst 20 _ (reg_field_agrees inst 20) b hb
  refine ⟨_, put s d.toFin (a.bv ^^^ b.bv), hstep,
    execute_xor_state s _ _ d a.bv b.bv h1 h2, ?_, rfl⟩
  intro i
  change value (put s d.toFin (a.bv ^^^ b.bv)) i = some (if i = 0 then 0 else
    opened (raw ((if rd = 0#usize then g.regs.set 0#usize zero
      else (g.regs.set 0#usize zero).set rd out).set 0#usize zero) i))
  rw [value_put]
  by_cases hi : i = 0
  · subst i
    simp [value]
  have hin : (0#usize).val ≠ i.toNat := fun he => hi (BitVec.eq_of_toNat_eq he.symm)
  rw [ite_eq_right hi, raw_set, ite_eq_right hin]
  by_cases hr : rd = 0#usize
  · have hd0 : d = 0 := BitVec.eq_of_toNat_eq (by rw [← hd, hr]; rfl)
    rw [ite_eq_left hr, raw_set, ite_eq_right hin, hd0, hs i, ite_eq_right hi]
    simp
  · have hn : d ≠ 0#5 := by
      intro he
      apply hr
      apply UScalar.eq_of_val_eq
      rw [hd, he]
      rfl
    rw [ite_eq_right hr, raw_set, hd]
    rw [RegisterLogic.clear_u32_correct] at ho
    have hout : opened out = a.bv ^^^ b.bv := congrArg U32.bv (RustM.ok_injective ho)
    by_cases he : d = i
    · subst i
      simp [hn, hout]
    · have hn' : d.toNat ≠ i.toNat := fun he' => he (BitVec.eq_of_toNat_eq he')
      rw [ite_eq_right hn', raw_set, ite_eq_right hin, hs i, ite_eq_right hi]
      simp [he]

end MpcRef.SailXor

open Lean in
run_cmd do
  for theoremName in [``MpcRef.SailXor.execute_xor, ``MpcRef.SailXor.execute_xor_agrees,
      ``MpcRef.SailXor.decode_xor, ``MpcRef.SailXor.reg_field_agrees,
      ``MpcRef.SailXor.decoded_xor_agrees, ``MpcRef.SailXor.read_rule,
      ``MpcRef.SailXor.write_rule, ``MpcRef.SailXor.value_put, ``MpcRef.SailXor.execute_xor_state,
      ``MpcRef.SailXor.step_xor_registers] do
    for axiomName in ← collectAxioms theoremName do
      -- The full decoder includes experimental encodings. Even for XOR,
      -- its syntactic footprint includes this upstream platform query.
      let usesDecoder := theoremName == ``MpcRef.SailXor.decode_xor ||
        theoremName == ``MpcRef.SailXor.decoded_xor_agrees
      unless [``propext, ``Quot.sound, ``Classical.choice].contains axiomName ||
          (usesDecoder && axiomName == `sys_enable_experimental_extensions) do
        throwError "Unexpected axiom in {theoremName}: {axiomName}"
