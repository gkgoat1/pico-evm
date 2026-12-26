import MpcRef.Verification.Rv32And
import MpcRef.Verification.Rv32LocalLogic
import MpcRef.Verification.DealerBytes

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

abbrev Schedule := List (U32 × Op)

def Op.Matches (op : Op) (word : U32) : Prop :=
  match op with
  | .localLogic logic => logic.Matches word
  | .regAnd => Rv32And.IsAnd word

private instance (word : U32) : Decidable (Rv32And.IsAnd word) := by
  unfold Rv32And.IsAnd
  infer_instance

/-- Classify public instruction bits, never the share-dependent AND path. -/
def classify (word : U32) : Option Op :=
  if Rv32And.IsAnd word then some .regAnd
  else (Rv32LocalLogic.classify word).map Op.localLogic

private theorem not_and_of_local (word : U32) (logic : Rv32LocalLogic.Op)
    (hl : logic.Matches word) (ha : Rv32And.IsAnd word) : False := by
  cases logic with
  | xor => have h := hl.2.1.symm.trans ha.2.1; contradiction
  | immediate op => have h := hl.1.symm.trans ha.1; contradiction

theorem classify_eq_some (word : U32) (op : Op) : classify word = some op ↔ op.Matches word := by
  unfold classify
  cases op with
  | regAnd =>
    by_cases h : Rv32And.IsAnd word
    · simp [h, Op.Matches]
    · cases Rv32LocalLogic.classify word <;> simp [h, Op.Matches]
  | localLogic logic =>
    by_cases h : Rv32And.IsAnd word
    · simp [h, Op.Matches, show ¬logic.Matches word from fun hl => not_and_of_local word logic hl h]
    · rw [ite_eq_right h]
      cases he : Rv32LocalLogic.classify word with
      | none => simp [Op.Matches, ← Rv32LocalLogic.classify_eq_some, he]
      | some found => simp [Op.Matches, ← Rv32LocalLogic.classify_eq_some, he]

/-- Pair each fetched word with its public classification, rejecting unsupported words. -/
def classifySchedule : List U32 → Option Schedule
  | [] => some []
  | word :: tail => do
    let op ← classify word
    let rest ← classifySchedule tail
    some ((word, op) :: rest)

theorem classifySchedule_sound (words : List U32) (schedule : Schedule)
    (h : classifySchedule words = some schedule) :
    schedule.map Prod.fst = words ∧ ∀ s ∈ schedule, s.2.Matches s.1 := by
  induction words generalizing schedule with
  | nil =>
    have he : [] = schedule := Option.some.inj h
    subst schedule
    simp
  | cons word tail ih =>
    cases hc : classify word with
    | none => simp [classifySchedule, hc] at h
    | some op =>
      cases ht : classifySchedule tail with
      | none => simp [classifySchedule, hc, ht] at h
      | some rest =>
        have he : (word, op) :: rest = schedule := by simpa [classifySchedule, hc, ht] using h
        subst schedule
        obtain ⟨hw, hv⟩ := ih rest ht
        refine ⟨by simp [hw], fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (classify_eq_some word op).mp hc
        · exact hv s hs

def Op.reserve : Op → Nat
  | .localLogic _ => 0
  | .regAnd => 1

def reserve (schedule : Schedule) : Nat := (schedule.map fun s => s.2.reserve).sum

def clearProgram (schedule : Schedule) (rs : List U32) : List U32 :=
  schedule.foldl (fun acc (word, op) => (Entry.mk word op 0).clear acc) rs

private theorem budget_from_reserve (word : U32) (op : Op) (zero : Share)
    (g : rv32.RvGuest) (ts : Slice Triple) (valid : op.Matches word)
    (hlen : op.reserve ≤ ts.val.length) (hpool : ∀ t ∈ ts.val, Rv32And.ValidTriple t) :
    ∃ used ≤ op.reserve, (Entry.mk word op used).Budget zero g ts := by
  cases op with
  | localLogic op => exact ⟨0, Nat.le_refl _, valid, rfl⟩
  | regAnd =>
    have h : 0 < ts.val.length := hlen
    let t := ts.val[0]
    have ht : ts.val[0]? = some t := List.getElem?_eq_getElem h
    let before := {g with regs := g.regs.set 0#usize zero}
    obtain ⟨used, hused, hb⟩ := Rv32And.budget_of_available
      (Rv32Xor.readField before word 15) (Rv32Xor.readField before word 20) ts t ht
      (hpool t (List.mem_of_getElem? ht))
    exact ⟨used, hused, valid, hb⟩

/-- One valid triple per register AND suffices without knowing its fast-path
choice in advance. The actual consumption can be smaller than the reserve. -/
theorem build_reserved_trace (schedule : Schedule) (zero : Share) (g : rv32.RvGuest)
    (ts : Slice Triple) (hz : rv32.zero_share = ok zero)
    (valid : ∀ s ∈ schedule, s.2.Matches s.1)
    (hlen : reserve schedule ≤ ts.val.length) (hpool : ∀ t ∈ ts.val, Rv32And.ValidTriple t) :
    ∃ (after : rv32.RvGuest) (rest : Slice Triple) (used : Nat),
      LinearTrace g ts (schedule.map Prod.fst) after rest ∧ used ≤ reserve schedule ∧
      rest.val = ts.val.drop used ∧ clearRegisters after = clearProgram schedule (clearRegisters g) := by
  induction schedule generalizing g ts with
  | nil => exact ⟨g, ts, 0, .nil g ts, Nat.zero_le _, rfl, rfl⟩
  | cons s tail ih =>
    have hsum : reserve (s :: tail) = s.2.reserve + reserve tail := rfl
    obtain ⟨n, hn, hb⟩ := budget_from_reserve s.1 s.2 zero g ts (valid s (by simp)) (by omega) hpool
    obtain ⟨next, mid, hs, hp, hm, hc⟩ := step_correct ⟨s.1, s.2, n⟩ zero g ts hz hb
    change mid.val = ts.val.drop n at hm
    have hmid : reserve tail ≤ mid.val.length := by rw [hm, List.length_drop]; omega
    have hvalid : ∀ t ∈ mid.val, Rv32And.ValidTriple t := by
      intro t ht
      rw [hm] at ht
      exact hpool t (List.mem_of_mem_drop ht)
    obtain ⟨after, rest, m, htrace, hused, hr, hclear⟩ := ih next mid
      (fun w hw => valid w (List.mem_cons_of_mem _ hw)) hmid hvalid
    refine ⟨after, rest, n + m, .cons hs hp htrace, by omega, ?_, ?_⟩
    · rw [hr, hm, List.drop_drop]
    · exact hclear.trans (congrArg (clearProgram tail) hc)

/-- Bounded extracted mixed-logic execution needs only valid instruction
labels and a valid worst-case reserve, not a state-dependent budget premise. -/
theorem run_reserved (program : Slice U32) (schedule : Schedule) (g : rv32.RvGuest)
    (ts : Slice Triple) (hwords : schedule.map Prod.fst = program.val)
    (hcap : program.val.length ≤ 10000) (hpc : g.pc.val = 0)
    (valid : ∀ s ∈ schedule, s.2.Matches s.1)
    (hlen : reserve schedule ≤ ts.val.length) (hpool : ∀ t ∈ ts.val, Rv32And.ValidTriple t) :
    ∃ (after : rv32.RvGuest) (rest : Slice Triple) (used : Nat),
      rv32.RvGuest.run g program ts = ok (.Ok (), after, rest) ∧
      after.pc.val = 4 * program.val.length ∧ used ≤ reserve schedule ∧
      rest.val = ts.val.drop used ∧ clearRegisters after = clearProgram schedule (clearRegisters g) := by
  obtain ⟨zero, hz, _, _⟩ := Rv32Xor.zero_share_correct
  obtain ⟨after, rest, used, trace, hu, hr, hc⟩ :=
    build_reserved_trace schedule zero g ts hz valid hlen hpool
  rw [hwords] at trace
  refine ⟨after, rest, used, trace.fetched program 0#usize 0 hcap rfl hpc rfl, ?_, hu, hr, hc⟩
  rw [trace.pc_eq, Rv32Xor.advancePC_val _ _ (by omega), hpc, Nat.zero_add]

/-- Every ideal dealer sample sequence of sufficient length gives the same
clear result on this bounded fragment. Only the shares and pool use can vary. -/
theorem run_ideal {n : Nat} (program : Slice U32) (schedule : Schedule) (g : rv32.RvGuest)
    (coins : Fin n → DealerBytes.Samples) (hn : n ≤ Usize.max)
    (hclass : classifySchedule program.val = some schedule)
    (hcap : program.val.length ≤ 10000) (hpc : g.pc.val = 0) (hreserve : reserve schedule ≤ n) :
    let ts := DealerBytes.encodePool coins hn
    ∃ (after : rv32.RvGuest) (rest : Slice Triple) (used : Nat),
      rv32.RvGuest.run g program ts = ok (.Ok (), after, rest) ∧
      after.pc.val = 4 * program.val.length ∧ used ≤ reserve schedule ∧
      rest.val = ts.val.drop used ∧ clearRegisters after = clearProgram schedule (clearRegisters g) := by
  obtain ⟨hwords, valid⟩ := classifySchedule_sound program.val schedule hclass
  exact run_reserved program schedule g (DealerBytes.encodePool coins hn) hwords hcap hpc valid
    (by simpa using hreserve) (DealerBytes.encodePool_valid coins hn)

end MpcRef.Rv32MixedLogic
