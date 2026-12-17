import MpcRef.Verification.Rv32XorClear

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32Immediate

inductive Logic where
  | xor | or | and

def Logic.funct3 : Logic → U32
  | .xor => 4#u32
  | .or => 6#u32
  | .and => 7#u32

def Logic.eval : Logic → Share → U32 → RustM Share
  | .xor => rv32.xor_imm
  | .or => rv32.or_imm
  | .and => rv32.and_imm

/-- The immediate is the sign-extended high twelve bits of the word. -/
def immediate (inst : U32) : U32 := ⟨inst.bv.sshiftRight 20⟩

def IsLogic (op : Logic) (inst : U32) : Prop :=
  inst.bv &&& 127 = 0x13 ∧ (inst.bv >>> 12) &&& 7 = op.funct3.bv

theorem imm_i_correct (inst : U32) :
    rv32.imm_i inst = ok (⟨(immediate inst).bv⟩ : I32) := by
  unfold rv32.imm_i
  rw [show lift (UScalar.hcast .I32 inst) = ok (UScalar.hcast .I32 inst) from rfl, bind_ok]
  change IScalar.shiftRight_IScalar (UScalar.hcast .I32 inst) 20#i32 = _
  rw [IScalar.shiftRight_IScalar, ite_eq_left (show 0 ≤ (20#i32).val by decide)]
  change IScalar.shiftRight (UScalar.hcast .I32 inst) 20 = _
  rw [IScalar.shiftRight, ite_eq_left (show 20 < IScalarTy.I32.numBits by decide)]
  congr 2

theorem op_imm_logic (op : Logic) (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool)
    (h : IsLogic op inst) (out : Share)
    (he : op.eval (Rv32Xor.readField g inst 15) (immediate inst) = ok out) :
    rv32.RvGuest.op_imm g inst pool = ok (.Ok out, pool) := by
  have hb : (Rv32Xor.regField inst 15).val < g.regs.val.length := by simpa using Rv32Xor.regField_lt inst 15
  have hread : Array.index_usize g.regs (Rv32Xor.regField inst 15) = ok (Rv32Xor.readField g inst 15) := by
    simp [Array.index_usize, Rv32Xor.readField, List.getElem?_eq_getElem hb]
  have hshr : (inst >>> 12#i32 : RustM U32) = ok ⟨inst.bv >>> 12⟩ := by
    change UScalar.shiftRight_IScalar inst 12#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  have hf : rv32.funct3 inst = ok op.funct3 := by
    simp [rv32.funct3, hshr]
    exact congrArg (@UScalar.mk .U32) h.2
  have hcast : IScalar.hcast .U32 (⟨(immediate inst).bv⟩ : I32) = immediate inst := by
    apply UScalar.eq_of_val_eq
    change (IScalar.hcast .U32 (⟨(immediate inst).bv⟩ : I32)).bv.toNat = _
    rw [IScalar.hcast_bv_eq]
    simp
  cases op <;>
    simp [rv32.RvGuest.op_imm, Rv32Xor.rs1_of_correct, hread, imm_i_correct, lift, hcast, hf,
      Logic.funct3, Logic.eval] at he ⊢ <;>
    rw [he, bind_ok] <;> rfl

/-- Local output word for the device lane. -/
def Logic.deviceWord : Logic → U32 → U32 → U32
  | .xor, x, imm => x ^^^ imm
  | .or, x, imm => x ^^^ imm ^^^ (x &&& imm)
  | .and, x, imm => x &&& imm

/-- Local output word for the server lane. -/
def Logic.serverWord : Logic → U32 → U32 → U32
  | .xor, x, _ => x
  | .or, x, imm => x ^^^ (x &&& imm)
  | .and, x, imm => x &&& imm

/-- The public mask and one input lane determine that lane's encoded output. -/
theorem logic_encoded (op : Logic) (s : Share) (imm : U32) :
    ∃ out, op.eval s imm = ok out ∧
      out.device.val = List.replicate 28 (0#u8) ++
        ShareEncoding.lowBytes (op.deviceWord (RegisterLogic.lowWord s.device) imm) ∧
      out.server.val = List.replicate 28 (0#u8) ++
        ShareEncoding.lowBytes (op.serverWord (RegisterLogic.lowWord s.server) imm) := by
  obtain ⟨out, he, hd, hs⟩ := ShareEncoding.from_u32_shares_correct
    (op.deviceWord (RegisterLogic.lowWord s.device) imm)
    (op.serverWord (RegisterLogic.lowWord s.server) imm)
  refine ⟨out, ?_, hd, hs⟩
  cases op <;> simpa [Logic.eval, Logic.deviceWord, Logic.serverWord, rv32.xor_imm,
    rv32.or_imm, rv32.and_imm, RegisterLogic.low32_pair_correct, lift] using he

/-- A valid immediate-logic word decodes to a register write without
consuming any triples. -/
theorem decode_logic (op : Logic) (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool)
    (h : IsLogic op inst) (out : Share)
    (he : op.eval (Rv32Xor.readField g inst 15) (immediate inst) = ok out) :
    rv32.RvGuest.decode g inst pool = ok (.Ok (.Write (.Some (Rv32Xor.regField inst 7)) out
      (g.pc.wrapping_add 4#u32)), pool) := by
  have hop : rv32.opcode inst = ok 19#u32 :=
    congrArg (fun v : BitVec 32 => ok (@UScalar.mk .U32 v)) h.1
  have himm := op_imm_logic op g inst pool h out he
  simp [rv32.RvGuest.decode, Rv32Xor.rd_of_correct, core.num.U32.wrapping_add,
    rust_primitives.arithmetic.wrapping_add_u32, hop, himm,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, rv32.finish]
  rfl

/-- Exact encoded lane results extend through the whole extracted step.
Sources are read after normalizing x0; a write to x0 is discarded. -/
theorem step_logic_encoded (op : Logic) (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (h : IsLogic op inst) :
    ∃ zero : Share, zero.device.val = List.replicate 32 (0#u8) ∧
      zero.server.val = List.replicate 32 (0#u8) ∧
      let before := {g with regs := g.regs.set 0#usize zero}
      let src := Rv32Xor.readField before inst 15
      let imm := immediate inst
      let rd := Rv32Xor.regField inst 7
      ∃ out : Share, out.device.val = List.replicate 28 (0#u8) ++
        ShareEncoding.lowBytes (op.deviceWord (RegisterLogic.lowWord src.device) imm) ∧
        out.server.val = List.replicate 28 (0#u8) ++
          ShareEncoding.lowBytes (op.serverWord (RegisterLogic.lowWord src.server) imm) ∧
        let regs := if rd = 0#usize then before.regs else before.regs.set rd out
        rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
          regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, ts) := by
  obtain ⟨zero, hz, hd, hs⟩ := Rv32Xor.zero_share_correct
  let before := {g with regs := g.regs.set 0#usize zero}
  obtain ⟨out, he, hdev, hserver⟩ := logic_encoded op (Rv32Xor.readField before inst 15) (immediate inst)
  exact ⟨zero, hd, hs, out, hdev, hserver,
    Rv32Xor.step_write_no_triples g inst ts zero out hz (decode_logic op before inst _ h out he)⟩

open Rv32Xor (lane laneRegisters LaneRegisters zeroLane regField readField)

/-- Replay one immediate-logic instruction using only one party's register bytes. -/
def simulateLogicLane (op : Logic) (server : Bool) (inst : U32) (input : LaneRegisters) : LaneRegisters :=
  let before := input.set 0 zeroLane
  let src := RegisterLogic.lowWord (before[(regField inst 15).val]?.getD zeroLane)
  let value := if server then op.serverWord src (immediate inst) else op.deviceWord src (immediate inst)
  let out := Array.make 32#usize (List.replicate 28 (0#u8) ++ ShareEncoding.lowBytes value)
    (by simp [ShareEncoding.lowBytes, BitVec.toBEBytes_length])
  let rd := (regField inst 7).val
  if rd = 0 then before else before.set rd out

/-- Replay agrees with the full register file of either party after writeback. -/
theorem simulate_logic_lane (op : Logic) (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (h : IsLogic op inst) :
    ∃ after, rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      after.pc = g.pc.wrapping_add 4#u32 ∧
      ∀ server, laneRegisters server after = simulateLogicLane op server inst (laneRegisters server g) := by
  obtain ⟨zero, hd, hs, out, hOutD, hOutS, hstep⟩ := step_logic_encoded op g inst ts h
  let before := {g with regs := g.regs.set 0#usize zero}
  let rd := regField inst 7
  let regs := if rd = 0#usize then before.regs else before.regs.set rd out
  refine ⟨{g with regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, hstep, rfl, ?_⟩
  intro server
  have hz : lane server zero = zeroLane := by
    apply Aeneas.Std.Array.ext
    cases server <;> simp [lane, zeroLane, hd, hs]
  have hBefore : (laneRegisters server g).set 0 zeroLane = laneRegisters server before := by
    simp [laneRegisters, before, List.map_set, hz]
  have hi : (regField inst 15).val < before.regs.val.length := by
    simpa using Rv32Xor.regField_lt inst 15
  have hRead : (laneRegisters server before)[(regField inst 15).val]?.getD zeroLane =
      lane server (readField before inst 15) := by
    simp only [laneRegisters, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, readField]
  let src := RegisterLogic.lowWord (lane server (readField before inst 15))
  let value := if server then op.serverWord src (immediate inst) else op.deviceWord src (immediate inst)
  have hOut : Array.make 32#usize (List.replicate 28 (0#u8) ++ ShareEncoding.lowBytes value)
      (by simp [ShareEncoding.lowBytes, BitVec.toBEBytes_length]) = lane server out := by
    apply Aeneas.Std.Array.ext
    rw [Array.make_val]
    cases server
    · exact hOutD.symm
    · exact hOutS.symm
  unfold simulateLogicLane
  simp only [hBefore, hRead]
  rw [hOut]
  by_cases hr : rd.val = 0
  · have he : rd = 0#usize := UScalar.eq_of_val_eq hr
    simp [laneRegisters, regs, rd, he, before, List.map_set, hz]
  · have he : rd ≠ 0#usize := fun he => hr (congrArg UScalar.val he)
    simp only [hr, ite_false, laneRegisters, regs, rd, he, Array.set_val_eq, List.map_set, hz]
    rw [List.set_comm _ _ (show (regField inst 7).val ≠ (0#usize).val from hr)]
    simp [before, List.map_set, hz]

/-- The clear RV32 word operation for each immediate-logic instruction. -/
def Logic.clearWord : Logic → U32 → U32 → U32
  | .xor, x, imm => x ^^^ imm
  | .or, x, imm => x ||| imm
  | .and, x, imm => x &&& imm

private theorem logic_open (op : Logic) (src : Share) (imm : U32) :
    ∃ out, op.eval src imm = ok out ∧
      Rv32Xor.openRegister out = op.clearWord (Rv32Xor.openRegister src) imm := by
  have bridge (f : Share → U32 → RustM Share) (clear : U32 → U32 → U32)
      (h : ∃ out x, rv32.clear_u32 src = ok x ∧ f src imm = ok out ∧
        rv32.clear_u32 out = ok (clear x imm)) :
      ∃ out, f src imm = ok out ∧
        Rv32Xor.openRegister out = clear (Rv32Xor.openRegister src) imm := by
    obtain ⟨out, x, hx, he, ho⟩ := h
    rw [RegisterLogic.clear_u32_correct] at hx ho
    have hsrc : Rv32Xor.openRegister src = x := RustM.ok_injective hx
    refine ⟨out, he, ?_⟩
    rw [hsrc]
    exact RustM.ok_injective ho
  cases op with
  | xor => exact bridge _ _ (ShareEncoding.xor_imm_open src imm)
  | or => exact bridge _ _ (ShareEncoding.or_imm_open src imm)
  | and => exact bridge _ _ (ShareEncoding.and_imm_open src imm)

/-- Clear immediate-logic transition with architectural x0 behavior. -/
def clearLogic (op : Logic) (inst : U32) (rs : List U32) : List U32 :=
  let before := rs.set 0 0#u32
  let src := before[(regField inst 15).val]?.getD 0#u32
  let rd := (regField inst 7).val
  if rd = 0 then before else before.set rd (op.clearWord src (immediate inst))

theorem step_logic_clear (op : Logic) (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (h : IsLogic op inst) :
    ∃ after, rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      Rv32Xor.clearRegisters after = clearLogic op inst (Rv32Xor.clearRegisters g) := by
  obtain ⟨zero, hinit, hz⟩ := ShareEncoding.from_u32_shares_open 0#u32 0#u32
  have hinit' : rv32.zero_share = ok zero := by simpa [rv32.zero_share] using hinit
  rw [RegisterLogic.clear_u32_correct] at hz
  have hzero : Rv32Xor.openRegister zero = 0#u32 := (RustM.ok_injective hz).trans (by decide)
  let before := {g with regs := g.regs.set 0#usize zero}
  let rd := regField inst 7
  obtain ⟨out, he, hOut⟩ := logic_open op (readField before inst 15) (immediate inst)
  let regs := if rd = 0#usize then before.regs else before.regs.set rd out
  refine ⟨{g with regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32},
    Rv32Xor.step_write_no_triples g inst ts zero out hinit' (decode_logic op before inst _ h out he), ?_⟩
  have hBefore : (Rv32Xor.clearRegisters g).set 0 0#u32 = Rv32Xor.clearRegisters before := by
    simp [Rv32Xor.clearRegisters, before, List.map_set, hzero]
  have hi : (regField inst 15).val < before.regs.val.length := by
    simpa using Rv32Xor.regField_lt inst 15
  have hRead : (Rv32Xor.clearRegisters before)[(regField inst 15).val]?.getD 0#u32 =
      Rv32Xor.openRegister (readField before inst 15) := by
    simp only [Rv32Xor.clearRegisters, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, readField]
  unfold clearLogic
  simp only [hBefore, hRead, ← hOut]
  by_cases hr : rd.val = 0
  · have he : rd = 0#usize := UScalar.eq_of_val_eq hr
    simp [Rv32Xor.clearRegisters, regs, rd, he, before, List.map_set, hzero]
  · have he : rd ≠ 0#usize := fun he => hr (congrArg UScalar.val he)
    simp only [hr, ite_false, Rv32Xor.clearRegisters, regs, rd, he, Array.set_val_eq, List.map_set, hzero]
    rw [List.set_comm _ _ (show (regField inst 7).val ≠ (0#usize).val from hr)]
    simp [before, List.map_set, hzero]

end MpcRef.Rv32Immediate
