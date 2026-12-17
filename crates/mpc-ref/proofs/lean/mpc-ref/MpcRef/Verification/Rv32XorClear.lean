import MpcRef.Verification.Rv32XorFetch

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32Xor

/-- Interpret a register by XORing its two low words. -/
def openRegister (s : Share) : U32 :=
  RegisterLogic.lowWord s.device ^^^ RegisterLogic.lowWord s.server

def clearRegisters (g : rv32.RvGuest) : List U32 := g.regs.val.map openRegister

/-- Clear register transition, with x0 read as zero and write-protected. -/
def clearBinary (op : U32 → U32 → U32) (inst : U32) (rs : List U32) : List U32 :=
  let before := rs.set 0 0#u32
  let a := before[(regField inst 15).val]?.getD 0#u32
  let b := before[(regField inst 20).val]?.getD 0#u32
  let d := (regField inst 7).val
  if d = 0 then before else before.set d (op a b)

def clearXor := clearBinary (· ^^^ ·)

private theorem clearRead (g : rv32.RvGuest) (inst : U32) (shift : Nat) :
    (clearRegisters g)[(regField inst shift).val]?.getD 0#u32 = openRegister (readField g inst shift) := by
  have h : (regField inst shift).val < g.regs.val.length := by simpa using regField_lt inst shift
  simp only [readField, clearRegisters, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some]

theorem open_zero_share (zero : Share) (hz : rv32.zero_share = ok zero) : openRegister zero = 0#u32 := by
  obtain ⟨z, he, ho⟩ := ShareEncoding.from_u32_shares_open 0#u32 0#u32
  have hi : rv32.zero_share = ok z := by simpa [rv32.zero_share] using he
  have h : z = zero := RustM.ok_injective (hi.symm.trans hz)
  subst zero
  rw [RegisterLogic.clear_u32_correct] at ho
  exact (RustM.ok_injective ho).trans (by decide)

/-- Opening the writeback agrees with the clear binary register transition. -/
theorem clear_binary_writeback (op : U32 → U32 → U32) (g : rv32.RvGuest) (inst : U32)
    (zero out : Share) (hz : rv32.zero_share = ok zero)
    (ho : let before := {g with regs := g.regs.set 0#usize zero}
      openRegister out = op (openRegister (readField before inst 15)) (openRegister (readField before inst 20))) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let rd := regField inst 7
    let regs := if rd = 0#usize then before.regs else before.regs.set rd out
    clearRegisters {g with regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32} =
      clearBinary op inst (clearRegisters g) := by
  have hzero := open_zero_share zero hz
  let before := {g with regs := g.regs.set 0#usize zero}
  let rd := regField inst 7
  change openRegister out = op (openRegister (readField before inst 15)) (openRegister (readField before inst 20)) at ho
  have hBefore : (clearRegisters g).set 0 0#u32 = clearRegisters before := by
    simp [clearRegisters, before, Array.set_val_eq, List.map_set, hzero]
  unfold clearBinary
  simp only [hBefore, clearRead, ← ho]
  by_cases hr : rd.val = 0
  · have he : rd = 0#usize := UScalar.eq_of_val_eq hr
    simp [clearRegisters, rd, he, before, Array.set_val_eq, List.map_set, hzero]
  · have he : rd ≠ 0#usize := fun he => hr (congrArg UScalar.val he)
    simp only [clearRegisters, rd, he, hr, ite_false, Array.set_val_eq, List.map_set, hzero]
    rw [List.set_comm _ _ (show (regField inst 7).val ≠ (0#usize).val from hr)]
    simp [before, Array.set_val_eq, List.map_set, hzero]

/-- Open every register after the extracted step, not just the destination. -/
theorem step_xor_clear (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple) (h : IsXor inst) :
    ∃ after, rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      clearRegisters after = clearXor inst (clearRegisters g) := by
  obtain ⟨zero, hz, _, _⟩ := zero_share_correct
  obtain ⟨out, a, b, ha, hb, ho, hstep⟩ := step_xor g inst ts h zero hz
  rw [RegisterLogic.clear_u32_correct] at ha hb ho
  refine ⟨_, hstep, clear_binary_writeback (· ^^^ ·) g inst zero out hz ?_⟩
  dsimp only
  rw [show openRegister _ = a from RustM.ok_injective ha,
    show openRegister _ = b from RustM.ok_injective hb]
  exact RustM.ok_injective ho

/-- Evaluate public XOR instructions in order on clear registers. -/
def clearXorSequence (words : List U32) (regs : List U32) : List U32 :=
  words.foldl (fun rs inst => clearXor inst rs) regs

/-- Reconstruct the entire final register file after executing a supplied
list of valid XOR instructions. -/
theorem run_supplied_xor_clear (words : List U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (valid : ∀ inst ∈ words, IsXor inst) :
    ∃ after, runSupplied g ts words = ok (.Ok (), after, ts) ∧
      clearRegisters after = clearXorSequence words (clearRegisters g) := by
  induction words generalizing g with
  | nil => exact ⟨g, rfl, rfl⟩
  | cons inst tail ih =>
    obtain ⟨next, hstep, hclear⟩ := step_xor_clear g inst ts (valid inst (by simp))
    obtain ⟨after, hrun, hafter⟩ := ih next (fun word hm => valid word (List.mem_cons_of_mem _ hm))
    refine ⟨after, ?_, ?_⟩
    · rw [runSupplied, hstep, bind_ok]
      exact hrun
    · rw [hafter, hclear]
      rfl

/-- One bounded fetched XOR execution satisfies both clear correctness and
register-view replay. Uniqueness of the successful extracted result makes
both claims about the same final state. -/
theorem run_xor_clear_and_views (program : Slice U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (hcap : program.val.length ≤ 10000) (hp : g.pc.val = 0)
    (valid : ∀ inst ∈ program.val, IsXor inst) :
    ∃ after, rv32.RvGuest.run g program ts = ok (.Ok (), after, ts) ∧
      after.pc.val = 4 * program.val.length ∧
      clearRegisters after = clearXorSequence program.val (clearRegisters g) ∧
      ∀ server, laneRegisters server after = simulateXorSequence program.val (laneRegisters server g) := by
  obtain ⟨after, hrun, hpc, hview⟩ := run_xor_views program g ts hcap hp valid
  obtain ⟨opened, hsupplied, hclear⟩ := run_supplied_xor_clear program.val g ts valid
  have he := (run_xor_eq program g ts hcap hp valid).trans hsupplied
  have hs : opened = after := congrArg (fun r => r.2.1) (RustM.ok_injective (he.symm.trans hrun))
  exact ⟨after, hrun, hpc, hs ▸ hclear, hview⟩

end MpcRef.Rv32Xor
