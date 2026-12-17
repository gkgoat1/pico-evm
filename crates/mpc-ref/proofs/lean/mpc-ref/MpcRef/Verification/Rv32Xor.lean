module

public import MpcRef.Verification.ShareEncoding

@[expose] public section
open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32Xor

/-- RV32 register indices are five-bit fields. -/
def regField (inst : U32) (shift : Nat) : Usize :=
  UScalar.cast .Usize (@UScalar.mk .U32 ((inst.bv >>> shift) &&& (31 : BitVec 32)))

theorem shr (v : U32) (i : I32) (hn : 0 ≤ i.val) (hb : i.toNat < 32) :
    (v >>> i : RustM U32) = ok ⟨v.bv >>> i.toNat⟩ := by
  change UScalar.shiftRight_IScalar v i = _
  simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, hn, hb]

theorem rs1_of_correct (inst : U32) : rv32.rs1_of inst = ok (regField inst 15) := by
  simp [rv32.rs1_of, regField, shr inst 15#i32 (by decide) (by decide), lift]
  rfl

theorem rs2_of_correct (inst : U32) : rv32.rs2_of inst = ok (regField inst 20) := by
  simp [rv32.rs2_of, regField, shr inst 20#i32 (by decide) (by decide), lift]
  rfl

theorem rd_of_correct (inst : U32) : rv32.rd_of inst = ok (regField inst 7) := by
  simp [rv32.rd_of, regField, shr inst 7#i32 (by decide) (by decide), lift]
  rfl

theorem regField_lt (inst : U32) (shift : Nat) : (regField inst shift).val < 32 := by
  unfold regField
  rw [UScalar.cast_val_eq]
  change (((inst.bv >>> shift) &&& 31).toNat % 2^UScalarTy.Usize.numBits) < 32
  have hm : ((inst.bv >>> shift) &&& 31).toNat < 32 := by
    rw [BitVec.toNat_and]
    change (inst.bv >>> shift).toNat &&& 31 < 32
    rw [show ∀ n : Nat, n &&& 31 = n % 32 from fun n => Nat.and_two_pow_sub_one_eq_mod n 5]
    exact Nat.mod_lt _ (by decide)
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hm

/-- Standard R-type XOR encoding. -/
def IsXor (inst : U32) : Prop :=
  inst.bv &&& 127 = 0x33 ∧ (inst.bv >>> 12) &&& 7 = 4 ∧ (inst.bv >>> 25) &&& 127 = 0

def readField (g : rv32.RvGuest) (inst : U32) (shift : Nat) : Share :=
  g.regs.val[(regField inst shift).val]'(by simpa using regField_lt inst shift)

theorem index_reg (g : rv32.RvGuest) (inst : U32) (shift : Nat) :
    Array.index_usize g.regs (regField inst shift) = ok (readField g inst shift) := by
  have h : (regField inst shift).val < g.regs.val.length := by simpa using regField_lt inst shift
  simp [Array.index_usize, readField, List.getElem?_eq_getElem h]

private theorem op_reg_xor_eq (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool) (h : IsXor inst)
    (out : Share) (hx : rv32.xor_regs (readField g inst 15) (readField g inst 20) = ok out) :
    rv32.RvGuest.op_reg g inst pool = ok (.Ok out, pool) := by
  have h1 := index_reg g inst 15
  have h2 := index_reg g inst 20
  have h3 : rv32.funct3 inst = ok 4#u32 := by
    simp [rv32.funct3, shr inst 12#i32 (by decide) (by decide)]
    exact congrArg (@UScalar.mk .U32) h.2.1
  have h7 : rv32.funct7 inst = ok 0#u32 := by
    simp [rv32.funct7, shr inst 25#i32 (by decide) (by decide)]
    exact congrArg (@UScalar.mk .U32) h.2.2
  simp [rv32.RvGuest.op_reg, rs1_of_correct, rs2_of_correct, h1, h2, h3, h7]
  change (do let x ← rv32.xor_regs _ _; ok (core.result.Result.Ok x, pool)) = _
  rw [hx]
  exact bind_ok _ _

/-- The extracted R-type path reads the encoded source registers, reconstructs
XOR and leaves its triple pool unchanged. This does not commit the destination. -/
theorem op_reg_xor (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool) (h : IsXor inst) :
    ∃ (out : Share) (a b : U32),
      rv32.clear_u32 (readField g inst 15) = ok a ∧
      rv32.clear_u32 (readField g inst 20) = ok b ∧
      rv32.RvGuest.op_reg g inst pool = ok (.Ok out, pool) ∧
      rv32.clear_u32 out = ok (a ^^^ b) := by
  obtain ⟨out, a, b, ha, hb, hx, ho⟩ := ShareEncoding.xor_regs_open
    (readField g inst 15) (readField g inst 20)
  exact ⟨out, a, b, ha, hb, op_reg_xor_eq g inst pool h out hx, ho⟩

private theorem decode_xor_eq (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool) (h : IsXor inst)
    (out : Share) (hreg : rv32.RvGuest.op_reg g inst pool = ok (.Ok out, pool)) :
    rv32.RvGuest.decode g inst pool = ok (.Ok (.Write (.Some (regField inst 7)) out
      (g.pc.wrapping_add 4#u32)), pool) := by
  have hop : rv32.opcode inst = ok 51#u32 :=
    congrArg (fun v : BitVec 32 => ok (@UScalar.mk .U32 v)) h.1
  simp [rv32.RvGuest.decode, rd_of_correct, core.num.U32.wrapping_add,
    rust_primitives.arithmetic.wrapping_add_u32, hop]
  change (do
    let (r, p) ← rv32.RvGuest.op_reg g inst pool
    let c ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    match c with
    | .Continue v => do
      let o ← rv32.finish (regField inst 7) v (g.pc.wrapping_add 4#u32)
      ok (core.result.Result.Ok o, p)
    | .Break res => do
      let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
        rv32.Outcome (core.convert.From.Blanket rv32.StepError) res
      ok (e, p)) = _
  simp [hreg, core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, rv32.finish]

/-- Decode a valid XOR into the exact writeback outcome, without consuming triples. -/
theorem decode_xor (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool) (h : IsXor inst) :
    ∃ (out : Share) (a b : U32),
      rv32.clear_u32 (readField g inst 15) = ok a ∧
      rv32.clear_u32 (readField g inst 20) = ok b ∧
      rv32.RvGuest.decode g inst pool = ok (.Ok (.Write (.Some (regField inst 7)) out
        (g.pc.wrapping_add 4#u32)), pool) ∧
      rv32.clear_u32 out = ok (a ^^^ b) := by
  obtain ⟨out, a, b, ha, hb, hreg, ho⟩ := op_reg_xor g inst pool h
  exact ⟨out, a, b, ha, hb, decode_xor_eq g inst pool h out hreg, ho⟩

/-- The writeback rule for XOR: x0 discards the result, all other destinations
write exactly one in-bounds array slot, and both paths advance the PC. -/
theorem commit_xor (g : rv32.RvGuest) (inst : U32) (out : Share) :
    let rd := regField inst 7
    let regs := if rd = 0#usize then g.regs else g.regs.set rd out
    rv32.RvGuest.commit g (.Write (.Some rd) out (g.pc.wrapping_add 4#u32)) =
      ok (.Ok (), {g with regs := regs, pc := g.pc.wrapping_add 4#u32}) := by
  dsimp only
  have hi : (regField inst 7).val < g.regs.val.length := by simpa using regField_lt inst 7
  have hu : g.regs.update (regField inst 7) out = ok (g.regs.set (regField inst 7) out) := by
    simp [Array.update, List.getElem?_eq_getElem hi]
    apply Aeneas.Std.Array.ext
    simp [Aeneas.Std.Array.set_val_eq]
  by_cases hz : regField inst 7 = 0#usize
  · simp [rv32.RvGuest.commit, hz]
  · simp [rv32.RvGuest.commit, hz, hu]

private theorem update_reg (g : rv32.RvGuest) (i : Usize) (w : Share) (h : i.val < 32) :
    g.regs.update i w = ok (g.regs.set i w) := by
  have hi : i.val < g.regs.val.length := by simpa using h
  simp [Array.update, List.getElem?_eq_getElem hi]
  apply Aeneas.Std.Array.ext
  simp [Aeneas.Std.Array.set_val_eq]

/-- A Rust decode error returns before commit or triple consumption. -/
theorem step_decode_error (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero : Share) (err : rv32.StepError) (used : rv32.Pool)
    (hz : rv32.zero_share = ok zero)
    (hdec : rv32.RvGuest.decode {g with regs := g.regs.set 0#usize zero} inst
      ⟨ts, 0#usize⟩ = ok (.Err err, used)) :
    rv32.RvGuest.step g inst ts = ok (.Err err, {g with regs := g.regs.set 0#usize zero}, ts) := by
  simp [rv32.RvGuest.step, hz, update_reg g 0#usize zero (by decide), rv32.Pool.new, hdec,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

private theorem full_suffix (ts : Slice Triple) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Triple)
      ts {start := 0#usize} = ok ts := by
  simp [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice]

/-- Commit a decoded register write and return the slice at its pool cursor. -/
theorem step_write_suffix (g : rv32.RvGuest) (inst : U32) (ts rest : Slice Triple)
    (zero out : Share) (used : rv32.Pool) (hz : rv32.zero_share = ok zero)
    (hsuffix : core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Triple)
      ts {start := used.i} = ok rest)
    (hdec : let before := {g with regs := g.regs.set 0#usize zero}
      let pool : rv32.Pool := {triples := ts, i := 0#usize}
      rv32.RvGuest.decode before inst pool = ok (.Ok (.Write (.Some (regField inst 7)) out
        (g.pc.wrapping_add 4#u32)), used)) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let rd := regField inst 7
    let regs := if rd = 0#usize then before.regs else before.regs.set rd out
    rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
      regs := regs.set 0#usize zero
      pc := g.pc.wrapping_add 4#u32 }, rest) := by
  let before := {g with regs := g.regs.set 0#usize zero}
  let pool : rv32.Pool := {triples := ts, i := 0#usize}
  change rv32.RvGuest.decode before inst pool = _ at hdec
  let regs := if regField inst 7 = 0#usize then before.regs else before.regs.set (regField inst 7) out
  let after := {before with regs := regs, pc := g.pc.wrapping_add 4#u32}
  have hcommit : rv32.RvGuest.commit before (.Write (.Some (regField inst 7)) out
      (g.pc.wrapping_add 4#u32)) = ok (.Ok (), after) := commit_xor before inst out
  have hinit := update_reg g 0#usize zero (by decide)
  have hfinal := update_reg after 0#usize zero (by decide)
  unfold rv32.RvGuest.step
  simp [hz, hinit, rv32.Pool.new, hdec, before, pool,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    hcommit, rv32.Pool.used, hsuffix, hfinal]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Specialization to a decoded write that consumes no triples. -/
theorem step_write_no_triples (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero out : Share) (hz : rv32.zero_share = ok zero)
    (hdec : let before := {g with regs := g.regs.set 0#usize zero}
      let pool : rv32.Pool := {triples := ts, i := 0#usize}
      rv32.RvGuest.decode before inst pool = ok (.Ok (.Write (.Some (regField inst 7)) out
        (g.pc.wrapping_add 4#u32)), pool)) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let rd := regField inst 7
    let regs := if rd = 0#usize then before.regs else before.regs.set rd out
    rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
      regs := regs.set 0#usize zero
      pc := g.pc.wrapping_add 4#u32 }, ts) :=
  step_write_suffix g inst ts ts zero out ⟨ts, 0#usize⟩ hz (full_suffix ts) hdec

private theorem step_xor_eq (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst)
    (zero out : Share) (hz : rv32.zero_share = ok zero)
    (hx : let before := {g with regs := g.regs.set 0#usize zero}
      rv32.xor_regs (readField before inst 15) (readField before inst 20) = ok out) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let rd := regField inst 7
    let regs := if rd = 0#usize then before.regs else before.regs.set rd out
    rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
      regs := regs.set 0#usize zero
      pc := g.pc.wrapping_add 4#u32 }, ts) :=
  step_write_no_triples g inst ts zero out hz
    (decode_xor_eq _ inst _ h out (op_reg_xor_eq _ inst _ h out hx))

/-- Complete extracted XOR step, given the shared zero returned by the
initializer. Read sources after resetting x0, discard a write to x0, and
leave RAM, seed state and the entire triple slice unchanged. -/
theorem step_xor (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst)
    (zero : Share) (hz : rv32.zero_share = ok zero) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let rd := regField inst 7
    ∃ (out : Share) (a b : U32),
      rv32.clear_u32 (readField before inst 15) = ok a ∧
      rv32.clear_u32 (readField before inst 20) = ok b ∧
      rv32.clear_u32 out = ok (a ^^^ b) ∧
      let regs := if rd = 0#usize then before.regs else before.regs.set rd out
      rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
        regs := regs.set 0#usize zero
        pc := g.pc.wrapping_add 4#u32 }, ts) := by
  let before := {g with regs := g.regs.set 0#usize zero}
  obtain ⟨out, a, b, ha, hb, hx, ho⟩ := ShareEncoding.xor_regs_open
    (readField before inst 15) (readField before inst 20)
  exact ⟨out, a, b, ha, hb, ho, step_xor_eq g inst ts h zero out hz hx⟩

/-- The shared x0 initializer returns zero in both lanes. -/
theorem zero_share_correct : ∃ zero : Share, rv32.zero_share = ok zero ∧
    zero.device.val = List.replicate 32 (0#u8) ∧ zero.server.val = List.replicate 32 (0#u8) := by
  obtain ⟨z, hz, hd, hs⟩ := ShareEncoding.from_u32_shares_correct 0#u32 0#u32
  have hb : ShareEncoding.lowBytes 0#u32 = List.replicate 4 (0#u8) := by
    simp [ShareEncoding.lowBytes, BitVec.toBEBytes, BitVec.toLEBytes, List.replicate_succ]
    rfl
  refine ⟨z, by simpa [rv32.zero_share] using hz, ?_, ?_⟩
  · rw [hd, hb, ← List.replicate_add]
  · rw [hs, hb, ← List.replicate_add]

/-- Discharge the initializer premise in `step_xor` for every valid XOR word. -/
theorem step_xor_total (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst) :
    ∃ zero : Share, zero.device.val = List.replicate 32 (0#u8) ∧
      zero.server.val = List.replicate 32 (0#u8) ∧
      let before := {g with regs := g.regs.set 0#usize zero}
      let rd := regField inst 7
      ∃ (out : Share) (a b : U32),
        rv32.clear_u32 (readField before inst 15) = ok a ∧
        rv32.clear_u32 (readField before inst 20) = ok b ∧
        rv32.clear_u32 out = ok (a ^^^ b) ∧
        let regs := if rd = 0#usize then before.regs else before.regs.set rd out
        rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
          regs := regs.set 0#usize zero
          pc := g.pc.wrapping_add 4#u32 }, ts) := by
  obtain ⟨zero, hz, hd, hs⟩ := zero_share_correct
  exact ⟨zero, hd, hs, step_xor g inst ts h zero hz⟩

/-- The exact two lanes survive decode and writeback. If rd is x0 the result
is discarded, and both lanes of x0 are normalized in either case. -/
theorem step_xor_encoded (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst) :
    ∃ zero : Share, zero.device.val = List.replicate 32 (0#u8) ∧
      zero.server.val = List.replicate 32 (0#u8) ∧
      let before := {g with regs := g.regs.set 0#usize zero}
      let a := readField before inst 15
      let b := readField before inst 20
      let rd := regField inst 7
      ∃ out : Share, out.device.val = List.replicate 28 (0#u8) ++
        ShareEncoding.lowBytes (RegisterLogic.lowWord a.device ^^^ RegisterLogic.lowWord b.device) ∧
        out.server.val = List.replicate 28 (0#u8) ++
          ShareEncoding.lowBytes (RegisterLogic.lowWord a.server ^^^ RegisterLogic.lowWord b.server) ∧
        let regs := if rd = 0#usize then before.regs else before.regs.set rd out
        rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
          regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, ts) := by
  obtain ⟨zero, hz, hd, hs⟩ := zero_share_correct
  let before := {g with regs := g.regs.set 0#usize zero}
  obtain ⟨out, hx, hdev, hsrv⟩ := ShareEncoding.xor_regs_encoded
    (readField before inst 15) (readField before inst 20)
  exact ⟨zero, hd, hs, out, hdev, hsrv, step_xor_eq g inst ts h zero out hz hx⟩

/-- Select only the register bytes held by the named observer. -/
def lane (server : Bool) (s : Share) : Array U8 32#usize :=
  if server then s.server else s.device

abbrev LaneRegisters := List (Array U8 32#usize)

def laneRegisters (server : Bool) (g : rv32.RvGuest) : LaneRegisters :=
  g.regs.val.map (lane server)

def zeroLane : Array U8 32#usize := Array.make 32#usize (List.replicate 32 (0#u8))

/-- Compute the resulting register file from only one party's registers and
the public instruction. Normalize x0 before reading either source. -/
def simulateXorLane (inst : U32) (input : LaneRegisters) : LaneRegisters :=
  let before := input.set 0 zeroLane
  let a := RegisterLogic.lowWord (before[(regField inst 15).val]?.getD zeroLane)
  let b := RegisterLogic.lowWord (before[(regField inst 20).val]?.getD zeroLane)
  let rd := (regField inst 7).val
  let out := Array.make 32#usize (List.replicate 28 (0#u8) ++ ShareEncoding.lowBytes (a ^^^ b))
    (by simp [ShareEncoding.lowBytes, BitVec.toBEBytes_length])
  if rd = 0 then before else before.set rd out

/-- Byte view of the local register transition. -/
def simulateXorRegisters (inst : U32) (input : LaneRegisters) : List (List U8) :=
  (simulateXorLane inst input).map Array.val

theorem simulateXorLane_length (inst : U32) (input : LaneRegisters) :
    (simulateXorLane inst input).length = input.length := by
  unfold simulateXorLane
  dsimp only
  split <;> simp

private theorem laneRead (server : Bool) (g : rv32.RvGuest) (inst : U32) (shift : Nat) :
    (laneRegisters server g)[(regField inst shift).val]?.getD zeroLane = lane server (readField g inst shift) := by
  have h : (regField inst shift).val < g.regs.val.length := by simpa using regField_lt inst shift
  simp only [laneRegisters, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rfl

/-- An extracted XOR step has a deterministic register-view simulator for
both observers. No shares of the other party or triple values are inputs
to the simulator. This is a register projection, not a transport theorem. -/
theorem simulate_xor_registers (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst) :
    ∃ after, rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      after.pc = g.pc.wrapping_add 4#u32 ∧
      ∀ server, (laneRegisters server after).map Array.val =
        simulateXorRegisters inst (laneRegisters server g) := by
  obtain ⟨zero, hd, hs, out, hOutD, hOutS, hstep⟩ := step_xor_encoded g inst ts h
  let before := {g with regs := g.regs.set 0#usize zero}
  let rd := regField inst 7
  let regs := if rd = 0#usize then before.regs else before.regs.set rd out
  refine ⟨{g with regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, hstep, rfl, ?_⟩
  intro server
  have hz : lane server zero = zeroLane := by
    apply Aeneas.Std.Array.ext
    cases server <;> simp [lane, zeroLane, Array.make, hd, hs]
  have hBefore : (laneRegisters server g).set 0 zeroLane = laneRegisters server before := by
    simp [laneRegisters, before, Array.set_val_eq, List.map_set, hz]
  have hOut : (lane server out).val = List.replicate 28 (0#u8) ++ ShareEncoding.lowBytes
      (RegisterLogic.lowWord (lane server (readField before inst 15)) ^^^
       RegisterLogic.lowWord (lane server (readField before inst 20))) := by
    cases server
    · simpa only [lane, Bool.false_eq_true, ite_false] using hOutD
    · simpa only [lane, ite_true] using hOutS
  unfold simulateXorRegisters simulateXorLane
  simp only [hBefore, laneRead]
  by_cases hr : (regField inst 7).val = 0
  · have he : rd = 0#usize := UScalar.eq_of_val_eq hr
    simp [laneRegisters, regs, rd, he, Array.set_val_eq, List.map_set, hz, before]
  · have he : rd ≠ 0#usize := fun he => hr (congrArg UScalar.val he)
    simp only [hr, ite_false, List.map_set, Array.make_val, ← hOut,
      laneRegisters, regs, rd, he, Array.set_val_eq, hz]
    rw [List.set_comm _ _ (show (regField inst 7).val ≠ (0#usize).val from hr)]
    simp [before, Array.set_val_eq, List.map_set, hz]

/-- The same one-step simulator returns a register file usable as the input
of the next step. -/
theorem simulate_xor_lane (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst) :
    ∃ after, rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      after.pc = g.pc.wrapping_add 4#u32 ∧
      ∀ server, laneRegisters server after = simulateXorLane inst (laneRegisters server g) := by
  obtain ⟨after, hstep, hpc, hview⟩ := simulate_xor_registers g inst ts h
  refine ⟨after, hstep, hpc, fun server => ?_⟩
  exact (List.map_inj_right (f := fun a : Array U8 32#usize => a.val) Aeneas.Std.Array.ext).mp (hview server)

/-- Execute a supplied list of instruction words using the extracted step.
The caller supplies the words: this is not the extracted fetch loop. -/
def runSupplied (g : rv32.RvGuest) (ts : Slice Triple) : List U32 →
    RustM (core.result.Result Unit rv32.StepError × rv32.RvGuest × Slice Triple)
  | [] => ok (.Ok (), g, ts)
  | inst :: tail => do
    let (result, next, rest) ← rv32.RvGuest.step g inst ts
    match result with
    | .Ok () => runSupplied next rest tail
    | .Err err => ok (.Err err, next, rest)

/-- Public PC progression with the guest's wrapping RV32 arithmetic. -/
def advancePC (pc : U32) : Nat → U32
  | 0 => pc
  | n + 1 => advancePC (pc.wrapping_add 4#u32) n

/-- Replay a supplied sequence from one party's initial register file. -/
def simulateXorSequence (words : List U32) (input : LaneRegisters) : LaneRegisters :=
  words.foldl (fun regs inst => simulateXorLane inst regs) input

/-- Both register views are reproduced by the local replay. The same
execution also advances the public PC and retains the entire triple slice. -/
theorem run_supplied_xor_views (words : List U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (valid : ∀ inst ∈ words, IsXor inst) :
    ∃ after, runSupplied g ts words = ok (.Ok (), after, ts) ∧
      after.pc = advancePC g.pc words.length ∧
      ∀ server, laneRegisters server after = simulateXorSequence words (laneRegisters server g) := by
  induction words generalizing g with
  | nil => exact ⟨g, rfl, rfl, fun _ => rfl⟩
  | cons inst tail ih =>
    obtain ⟨next, hstep, hpc, hview⟩ := simulate_xor_lane g inst ts (valid inst (by simp))
    obtain ⟨after, hrun, hafter, hviews⟩ := ih next (fun word hm => valid word (List.mem_cons_of_mem _ hm))
    refine ⟨after, ?_, ?_, fun server => ?_⟩
    · rw [runSupplied, hstep, bind_ok]
      exact hrun
    · rw [hafter, hpc]
      rfl
    · rw [hviews server, hview server]
      rfl

/-- A list of valid XOR words runs to completion, advances the PC once per
word, and never consumes a triple. -/
theorem run_supplied_xor_total (words : List U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (valid : ∀ inst ∈ words, IsXor inst) :
    ∃ after, runSupplied g ts words = ok (.Ok (), after, ts) ∧
      after.pc = advancePC g.pc words.length := by
  obtain ⟨after, hrun, hpc, _⟩ := run_supplied_xor_views words g ts valid
  exact ⟨after, hrun, hpc⟩

/-- For a fixed public schedule, changing the other party's lane (or the
unused triples) does not change the observer's final register view. -/
theorem run_supplied_xor_same_view (words : List U32) (valid : ∀ inst ∈ words, IsXor inst)
    (server : Bool) (a b a' b' : rv32.RvGuest) (ta tb : Slice Triple)
    (hinput : laneRegisters server a = laneRegisters server b)
    (ha : runSupplied a ta words = ok (.Ok (), a', ta))
    (hb : runSupplied b tb words = ok (.Ok (), b', tb)) :
    laneRegisters server a' = laneRegisters server b' := by
  obtain ⟨x, hx, _, hvx⟩ := run_supplied_xor_views words a ta valid
  obtain ⟨y, hy, _, hvy⟩ := run_supplied_xor_views words b tb valid
  have hxa := congrArg (fun r => r.2.1) (RustM.ok_injective (hx.symm.trans ha))
  have hyb := congrArg (fun r => r.2.1) (RustM.ok_injective (hy.symm.trans hb))
  change x = a' at hxa
  change y = b' at hyb
  rw [← hxa, ← hyb, hvx server, hvy server, hinput]

end MpcRef.Rv32Xor
