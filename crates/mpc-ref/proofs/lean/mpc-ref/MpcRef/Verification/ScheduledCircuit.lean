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

end MpcRef.ScheduledCircuit
