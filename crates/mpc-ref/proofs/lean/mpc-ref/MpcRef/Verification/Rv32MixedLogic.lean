import MpcRef.Verification.Rv32And
import MpcRef.Verification.Rv32LocalLogic

open Aeneas.Std hiding namespace core alloc
open RustM mpc_ref

namespace MpcRef.Rv32MixedLogic

open Rv32Xor (LinearTrace advancePC clearRegisters)

inductive Op where
  | localLogic (op : Rv32LocalLogic.Op)
  | regAnd

structure Entry where
  word : U32
  op : Op
  used : Nat

def Entry.clear (entry : Entry) : List U32 → List U32 :=
  match entry.op with
  | .localLogic op => op.clear entry.word
  | .regAnd => Rv32Xor.clearBinary (· &&& ·) entry.word

def Entry.Budget (entry : Entry) (zero : Share) (g : rv32.RvGuest) (ts : Slice Triple) : Prop :=
  match entry.op with
  | .localLogic op => op.Matches entry.word ∧ entry.used = 0
  | .regAnd => Rv32And.IsAnd entry.word ∧
      let before := {g with regs := g.regs.set 0#usize zero}
      Rv32And.AndBudget (Rv32Xor.readField before entry.word 15)
        (Rv32Xor.readField before entry.word 20) ts entry.used

/-- Budgets apply at each reached state. The continuation is an implication:
no successful step, final state, or register result is assumed to exist. -/
def Budgeted (zero : Share) (g : rv32.RvGuest) (ts : Slice Triple) : List Entry → Prop
  | [] => True
  | entry :: tail => entry.Budget zero g ts ∧
      ∀ next rest, rv32.RvGuest.step g entry.word ts = ok (.Ok (), next, rest) →
        Budgeted zero next rest tail

def clearSchedule (entries : List Entry) (rs : List U32) : List U32 :=
  entries.foldl (fun acc entry => entry.clear acc) rs

def cost (entries : List Entry) : Nat := (entries.map Entry.used).sum

theorem step_correct (entry : Entry) (zero : Share) (g : rv32.RvGuest) (ts : Slice Triple)
    (hz : rv32.zero_share = ok zero) (budget : entry.Budget zero g ts) :
    ∃ (next : rv32.RvGuest) (rest : Slice Triple),
      rv32.RvGuest.step g entry.word ts = ok (.Ok (), next, rest) ∧
      next.pc = g.pc.wrapping_add 4#u32 ∧ rest.val = ts.val.drop entry.used ∧
      clearRegisters next = entry.clear (clearRegisters g) := by
  rcases entry with ⟨word, op, used⟩
  cases op with
  | localLogic op =>
    obtain ⟨h, rfl⟩ := budget
    obtain ⟨next, hs, hp, hc, _⟩ := Rv32LocalLogic.step_correct op word h g ts
    exact ⟨next, ts, hs, hp, by simp, hc⟩
  | regAnd =>
    obtain ⟨h, hb⟩ := budget
    obtain ⟨next, rest, hs, hr, hp, hc⟩ := Rv32And.step_and_clear g word ts zero used h hz hb
    exact ⟨next, rest, hs, hp, hr, hc⟩

/-- Construct the successful trace and account for every consumed triple. -/
theorem build_trace (entries : List Entry) (zero : Share) (g : rv32.RvGuest) (ts : Slice Triple)
    (hz : rv32.zero_share = ok zero) (budget : Budgeted zero g ts entries) :
    ∃ (after : rv32.RvGuest) (rest : Slice Triple),
      LinearTrace g ts (entries.map Entry.word) after rest ∧ rest.val = ts.val.drop (cost entries) ∧
      clearRegisters after = clearSchedule entries (clearRegisters g) := by
  induction entries generalizing g ts with
  | nil => exact ⟨g, ts, .nil g ts, by simp [cost], rfl⟩
  | cons entry tail ih =>
    obtain ⟨head, htail⟩ := budget
    obtain ⟨next, mid, hs, hp, hm, hc⟩ := step_correct entry zero g ts hz head
    obtain ⟨after, rest, ht, hr, hclear⟩ := ih next mid (htail next mid hs)
    refine ⟨after, rest, .cons hs hp ht, ?_, ?_⟩
    · rw [hr, hm, List.drop_drop]
      simp [cost]
    · exact hclear.trans (congrArg (clearSchedule tail) hc)

/-- The extracted fetch loop implements the mixed clear schedule from PC zero.
A budget describes each actual public/private AND path and the required triple. -/
theorem run_correct (program : Slice U32) (entries : List Entry) (zero : Share)
    (g : rv32.RvGuest) (ts : Slice Triple) (hz : rv32.zero_share = ok zero)
    (hwords : entries.map Entry.word = program.val) (hcap : program.val.length ≤ 10000)
    (hpc : g.pc.val = 0) (budget : Budgeted zero g ts entries) :
    ∃ (after : rv32.RvGuest) (rest : Slice Triple),
      rv32.RvGuest.run g program ts = ok (.Ok (), after, rest) ∧
      after.pc.val = 4 * program.val.length ∧ rest.val = ts.val.drop (cost entries) ∧
      clearRegisters after = clearSchedule entries (clearRegisters g) := by
  obtain ⟨after, rest, trace, hr, hc⟩ := build_trace entries zero g ts hz budget
  rw [hwords] at trace
  refine ⟨after, rest, trace.fetched program 0#usize 0 hcap rfl hpc rfl, ?_, hr, hc⟩
  rw [trace.pc_eq, Rv32Xor.advancePC_val _ _ (by omega), hpc, Nat.zero_add]

end MpcRef.Rv32MixedLogic
