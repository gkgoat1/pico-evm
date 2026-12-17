import MpcRef.Verification.Rv32Immediate

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32LocalLogic

open Rv32Xor (LaneRegisters laneRegisters clearRegisters runSupplied advancePC)

/-- Public instruction classification for the triple-free logic subset. -/
inductive Op where
  | xor
  | immediate (logic : Rv32Immediate.Logic)

def Op.Matches (op : Op) (inst : U32) : Prop :=
  match op with
  | .xor => Rv32Xor.IsXor inst
  | .immediate logic => Rv32Immediate.IsLogic logic inst

def Op.clear (op : Op) (inst : U32) : List U32 → List U32 :=
  match op with
  | .xor => Rv32Xor.clearXor inst
  | .immediate logic => Rv32Immediate.clearLogic logic inst

def Op.replay (op : Op) (server : Bool) (inst : U32) : LaneRegisters → LaneRegisters :=
  match op with
  | .xor => Rv32Xor.simulateXorLane inst
  | .immediate logic => Rv32Immediate.simulateLogicLane logic server inst

private theorem agreeResult {α : Type} {a b : α} {m : RustM α}
    (ha : m = ok a) (hb : m = ok b) : a = b := RustM.ok_injective (ha.symm.trans hb)

/-- Clear correctness and both local views refer to the same extracted step. -/
theorem step_correct (op : Op) (inst : U32) (valid : op.Matches inst)
    (g : rv32.RvGuest) (ts : Slice Triple) :
    ∃ next, rv32.RvGuest.step g inst ts = ok (.Ok (), next, ts) ∧
      next.pc = g.pc.wrapping_add 4#u32 ∧
      clearRegisters next = op.clear inst (clearRegisters g) ∧
      ∀ server, laneRegisters server next = op.replay server inst (laneRegisters server g) := by
  cases op with
  | xor =>
    obtain ⟨next, hstep, hpc, hv⟩ := Rv32Xor.simulate_xor_lane g inst ts valid
    obtain ⟨other, ho, hc⟩ := Rv32Xor.step_xor_clear g inst ts valid
    have he : other = next := congrArg (fun r => r.2.1) (agreeResult ho hstep)
    exact ⟨next, hstep, hpc, he ▸ hc, hv⟩
  | immediate op =>
    obtain ⟨next, hstep, hpc, hv⟩ := Rv32Immediate.simulate_logic_lane op g inst ts valid
    obtain ⟨other, ho, hc⟩ := Rv32Immediate.step_logic_clear op g inst ts valid
    have he : other = next := congrArg (fun r => r.2.1) (agreeResult ho hstep)
    exact ⟨next, hstep, hpc, he ▸ hc, hv⟩

abbrev Schedule := List (U32 × Op)

def clearSchedule (schedule : Schedule) (rs : List U32) : List U32 :=
  schedule.foldl (fun acc (inst, op) => op.clear inst acc) rs

def replaySchedule (schedule : Schedule) (server : Bool) (rs : LaneRegisters) : LaneRegisters :=
  schedule.foldl (fun acc (inst, op) => op.replay server inst acc) rs

/-- The schedule carries public classifications, not secret execution choices. -/
theorem run_supplied_correct (schedule : Schedule) (g : rv32.RvGuest) (ts : Slice Triple)
    (valid : ∀ x ∈ schedule, x.2.Matches x.1) :
    ∃ after, runSupplied g ts (schedule.map Prod.fst) = ok (.Ok (), after, ts) ∧
      after.pc = advancePC g.pc schedule.length ∧
      clearRegisters after = clearSchedule schedule (clearRegisters g) ∧
      ∀ server, laneRegisters server after = replaySchedule schedule server (laneRegisters server g) := by
  induction schedule generalizing g with
  | nil => exact ⟨g, rfl, rfl, rfl, fun _ => rfl⟩
  | cons word tail ih =>
    obtain ⟨next, hs, hp, hc, hv⟩ := step_correct word.2 word.1 (valid word (by simp)) g ts
    obtain ⟨after, hr, hap, hac, hav⟩ := ih next (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    refine ⟨after, ?_, ?_, ?_, fun server => ?_⟩
    · rw [List.map_cons, runSupplied, hs, bind_ok]
      exact hr
    · rw [hap, hp]
      rfl
    · rw [hac, hc]
      rfl
    · rw [hav server, hv server]
      rfl

/-- Bounded fetched programs made up of XOR, XORI, ORI and ANDI produce
both the clear result and each party's independently replayable register
file, without consuming triples. This is not a full guest leakage theorem. -/
theorem run_correct (program : Slice U32) (schedule : Schedule) (g : rv32.RvGuest) (ts : Slice Triple)
    (hwords : schedule.map Prod.fst = program.val) (hcap : program.val.length ≤ 10000)
    (hp : g.pc.val = 0) (valid : ∀ x ∈ schedule, x.2.Matches x.1) :
    ∃ after, rv32.RvGuest.run g program ts = ok (.Ok (), after, ts) ∧
      after.pc.val = 4 * program.val.length ∧
      clearRegisters after = clearSchedule schedule (clearRegisters g) ∧
      ∀ server, laneRegisters server after = replaySchedule schedule server (laneRegisters server g) := by
  obtain ⟨after, hr, hap, hc, hv⟩ := run_supplied_correct schedule g ts valid
  have he : rv32.RvGuest.run g program ts = runSupplied g ts program.val := by
    apply Rv32Xor.run_loop_linear_suffix program g ts 0#usize 0 hcap (Nat.zero_le _) hp rfl
    intro state inst hm
    rw [← hwords] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨next, hn, hpc, _, _⟩ := step_correct x.2 x.1 (valid x hx) state ts
    exact ⟨next, hn, hpc⟩
  rw [hwords] at hr
  have hlen : schedule.length = program.val.length := by simpa using congrArg List.length hwords
  refine ⟨after, he.trans hr, ?_, hc, hv⟩
  rw [hap, hlen, Rv32Xor.advancePC_val _ _ (by omega), hp, Nat.zero_add]

end MpcRef.Rv32LocalLogic
