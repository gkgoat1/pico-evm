module

public import MpcRef.Verification.IdealDealer

@[expose] public section

namespace MpcRef.ScheduledCircuit

open BitwiseCircuit IdealDealer
open IdealMasks (Rounds)

/-- A public register schedule indexed by the number of AND gates. -/
inductive Program (regs : Nat) : Nat → Type where
  | done : Program regs 0
  | xor {n} (dst a b : Fin regs) (tail : Program regs n) : Program regs n
  | band {n} (dst a b : Fin regs) (tail : Program regs n) : Program regs (n + 1)

def put (r : Fin regs → α) (i : Fin regs) (x : α) : Fin regs → α :=
  fun j => if j = i then x else r j

private theorem put_reveal (r : Fin regs → Shared w) (i : Fin regs) (x : Shared w) :
    (fun j => reveal (put r i x j)) = put (fun j => reveal (r j)) i (reveal x) := by
  funext j
  by_cases h : j = i <;> simp [put, h]

/-- The same register schedule evaluated on clear words. -/
def clear (r : Fin regs → BitVec w) : Program regs n → Fin regs → BitVec w
  | .done => r
  | .xor dst a b tail => clear (put r dst (r a ^^^ r b)) tail
  | .band dst a b tail => clear (put r dst (r a &&& r b)) tail

/-- Execute the shared schedule, consuming one fresh dealer sample at each
AND and recording the observer's view before that gate's local update. -/
def run (right : Bool) (r : Fin regs → Shared w) : Program regs n → Rounds (Coins w) n →
    (Fin regs → Shared w) × Rounds (View w) n
  | .done, _ => (r, ())
  | .xor dst a b tail, coins => run right (put r dst (xorShares (r a) (r b))) tail coins
  | .band dst a b tail, (coin, coins) =>
    let msg := view right (select (!right) (r a), select (!right) (r b)) coin
    let (out, msgs) := run right (put r dst (andShares (r a) (r b) (triple coin))) tail coins
    (out, (msg, msgs))

/-- Reconstruction commutes with the entire schedule, including overwrites. -/
theorem reconstruct (right : Bool) (p : Program regs n) (r : Fin regs → Shared w)
    (coins : Rounds (Coins w) n) :
    (fun i => reveal ((run right r p coins).1 i)) = clear (fun i => reveal (r i)) p := by
  induction p generalizing r with
  | done => rfl
  | xor dst a b tail ih =>
    simp only [run, clear, ih, put_reveal, reveal_xor]
  | band dst a b tail ih =>
    obtain ⟨c, cs⟩ := coins
    simp only [run, clear, ih, put_reveal, reveal_and]

/-- Reindex a sample and then use the recovered sample to select the tail
bijection. The family may depend on the full sample, not only on its view. -/
def reindexRound (e : α ≃ β) (tail : α → γ ≃ δ) : (α × γ) ≃ (β × δ) where
  toFun := fun (c, cs) => (e c, tail c cs)
  invFun := fun (v, vs) => let c := e.symm v; (c, (tail c).symm vs)
  left_inv := by rintro ⟨c, cs⟩; simp
  right_inv := by rintro ⟨v, vs⟩; simp

/-- The complete pre-opening observer transcript has a strategy-independent
uniform simulator. Each full joint state update uses only earlier coins, so
recovery first inverts the current view and then recurses on the updated state. -/
def transcriptEquiv (right : Bool) (r : Fin regs → Shared w) : (p : Program regs n) →
    Rounds (Coins w) n ≃ Rounds (View w) n
  | .done => Equiv.refl Unit
  | .xor dst a b tail => transcriptEquiv right (put r dst (xorShares (r a) (r b))) tail
  | .band dst a b tail =>
    let e := viewEquiv right (select (!right) (r a), select (!right) (r b))
    reindexRound e (fun c => transcriptEquiv right
      (put r dst (andShares (r a) (r b) (triple c))) tail)

theorem transcriptEquiv_run (right : Bool) (p : Program regs n) (r : Fin regs → Shared w)
    (coins : Rounds (Coins w) n) : (run right r p coins).2 = transcriptEquiv right r p coins := by
  induction p generalizing r with
  | done => cases coins; rfl
  | xor dst a b tail ih => simpa only [run, transcriptEquiv] using ih _ coins
  | band dst a b tail ih =>
    obtain ⟨c, cs⟩ := coins
    simp only [run, transcriptEquiv, reindexRound, ih, viewEquiv_apply]
    rfl

/-- Exact coupling of schedule transcripts over the original uniform dealer
coins. This claim does not include declassification of the circuit output. -/
theorem views_coupled (right : Bool) (p : Program regs n) (r s : Fin regs → Shared w) :
    ∃ reindex : Rounds (Coins w) n ≃ Rounds (Coins w) n,
      ∀ coins, (run right r p coins).2 = (run right s p (reindex coins)).2 := by
  refine ⟨(transcriptEquiv right r p).trans (transcriptEquiv right s p).symm, ?_⟩
  intro coins
  rw [transcriptEquiv_run, transcriptEquiv_run]
  exact ((transcriptEquiv right s p).apply_symm_apply _).symm

/-- Replay an observer's final registers and sent masks using only its
initial register shares and the incoming dealer/opening transcript. -/
def replay (right : Bool) (r : Fin regs → BitVec w) : (p : Program regs n) →
    Rounds (View w) n → (Fin regs → BitVec w) × Rounds (BitVec w × BitVec w) n
  | .done, _ => (r, ())
  | .xor dst a b tail, views => replay right (put r dst (r a ^^^ r b)) tail views
  | .band dst a b tail, (v, views) =>
    let input := (r a, r b)
    let (out, sent) := replay right (put r dst (localResult right input v)) tail views
    (out, (outgoing input v, sent))

private theorem select_put (right : Bool) (r : Fin regs → Shared w) (i : Fin regs) (x : Shared w) :
    (fun j => select right (put r i x j)) = put (fun j => select right (r j)) i (select right x) := by
  funext j
  by_cases h : j = i <;> simp [put, h]

private theorem select_xor (right : Bool) (x y : Shared w) :
    select right (xorShares x y) = select right x ^^^ select right y := by
  cases right <;> rfl

/-- Compute the actual observer's sent masks from the joint run. -/
def sentMasks (right : Bool) (r : Fin regs → Shared w) : (p : Program regs n) →
    Rounds (Coins w) n → Rounds (BitVec w × BitVec w) n
  | .done, _ => ()
  | .xor dst a b tail, coins => sentMasks right (put r dst (xorShares (r a) (r b))) tail coins
  | .band dst a b tail, (c, coins) =>
    let v := view right (select (!right) (r a), select (!right) (r b)) c
    (outgoing (select right (r a), select right (r b)) v,
      sentMasks right (put r dst (andShares (r a) (r b) (triple c))) tail coins)

theorem replay_correct (right : Bool) (p : Program regs n) (r : Fin regs → Shared w)
    (coins : Rounds (Coins w) n) :
    replay right (fun i => select right (r i)) p (run right r p coins).2 =
      ((fun i => select right ((run right r p coins).1 i)), sentMasks right r p coins) := by
  induction p generalizing r with
  | done => rfl
  | xor dst a b tail ih =>
    simpa only [run, replay, sentMasks, select_put, select_xor] using
      ih (put r dst (xorShares (r a) (r b))) coins
  | band dst a b tail ih =>
    obtain ⟨c, cs⟩ := coins
    simp only [run, replay, sentMasks, localResult_correct,
      ← select_put, ih]

/-- Final messages sent by the peer to open just the listed registers. -/
def outputShares (right : Bool) (r : Fin regs → Shared w) (outputs : List (Fin regs)) :
    List (BitVec w) := outputs.map (fun i => select (!right) (r i))

/-- Simulate the incoming gate views, outgoing masks, final local registers,
and peer output shares. The caller supplies clear outputs only at the public
list of authorized registers. The simulator does not need dealer coins. -/
def simulate (right : Bool) (r : Fin regs → BitVec w) (p : Program regs n)
    (outputs : List (Fin regs)) (result : (i : Fin regs) → i ∈ outputs → BitVec w)
    (views : Rounds (View w) n) :=
  let (localRegs, sent) := replay right r p views
  (views, sent, localRegs, outputs.attach.map (fun i : { i // i ∈ outputs } =>
    result i.val i.property ^^^ localRegs i.val))

private theorem reveal_xor_select (right : Bool) (x : Shared w) :
    reveal x ^^^ select right x = select (!right) x := by
  cases right
  · simp only [reveal, select, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    rw [BitVec.xor_comm x.1 x.2, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp only [reveal, select, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Reindexing independent uniform dealer coins gives independent uniform
views. Replaying them with the authorized clear outputs exactly reproduces
one party's honest view, including the peer shares it receives at opening. -/
theorem simulate_outputs (right : Bool) (p : Program regs n) (r : Fin regs → Shared w)
    (outputs : List (Fin regs)) :
    ∃ e : Rounds (Coins w) n ≃ Rounds (View w) n, ∀ coins,
      let (out, views) := run right r p coins
      let result := clear (fun i => reveal (r i)) p
      simulate right (fun i => select right (r i)) p outputs (fun i _ => result i) (e coins) =
        (views, sentMasks right r p coins, (fun i => select right (out i)), outputShares right out outputs) := by
  refine ⟨transcriptEquiv right r p, fun coins => ?_⟩
  change simulate right (fun i => select right (r i)) p outputs
    (fun i _ => clear (fun j => reveal (r j)) p i) (transcriptEquiv right r p coins) = _
  rw [← transcriptEquiv_run, ← reconstruct right p r coins]
  simp [simulate, replay_correct, outputShares, reveal_xor_select]

end MpcRef.ScheduledCircuit
