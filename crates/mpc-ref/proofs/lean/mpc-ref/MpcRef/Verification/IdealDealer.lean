module

public import MpcRef.Verification.BitwiseCircuit
public import MpcRef.Verification.IdealMasks

@[expose] public section

namespace MpcRef.IdealDealer

open BitwiseCircuit

/-- Independent uniform words in the dealer's sampling space: two clear
operands and three left-party share masks. -/
structure Coins (w : Nat) where
  a : BitVec w
  b : BitVec w
  a₀ : BitVec w
  b₀ : BitVec w
  c₀ : BitVec w

/-- Coordinates as seen from one party: its own three triple shares and
both hidden operand shares. The hidden product share is determined. -/
structure Coordinates (w : Nat) where
  aLocal : BitVec w
  bLocal : BitVec w
  cLocal : BitVec w
  aPeer : BitVec w
  bPeer : BitVec w

/-- The dealer shares the pointwise product. The proof field is the only
condition required by the fixed-schedule circuit evaluator. -/
def triple (s : Coins w) : Triple w where
  a := (s.a₀, s.a ^^^ s.a₀)
  b := (s.b₀, s.b ^^^ s.b₀)
  c := (s.c₀, (s.a &&& s.b) ^^^ s.c₀)
  valid := by
    simp only [reveal]
    have xor_cancel (x y : BitVec w) : x ^^^ (y ^^^ x) = y := by
      rw [BitVec.xor_comm y x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    simp only [xor_cancel]

/-- In left-party coordinates the same coins are uniform on five words. -/
def leftCoordinates : Coins w ≃ Coordinates w where
  toFun s := ⟨s.a₀, s.b₀, s.c₀, s.a ^^^ s.a₀, s.b ^^^ s.b₀⟩
  invFun s := ⟨s.aPeer ^^^ s.aLocal, s.bPeer ^^^ s.bLocal, s.aLocal, s.bLocal, s.cLocal⟩
  left_inv := by rintro ⟨a, b, ad, bd, cd⟩; simp [BitVec.xor_assoc]
  right_inv := by rintro ⟨ad, bd, cd, ap, bp⟩; simp [BitVec.xor_assoc]

/-- Switching observers preserves uniformity as well. Swapping twice
restores the old product share because the reconstructed product is unchanged. -/
def swap (s : Coordinates w) : Coordinates w :=
  ⟨s.aPeer, s.bPeer, ((s.aLocal ^^^ s.aPeer) &&& (s.bLocal ^^^ s.bPeer)) ^^^ s.cLocal,
    s.aLocal, s.bLocal⟩

theorem swap_swap (s : Coordinates w) : swap (swap s) = s := by
  rcases s with ⟨a, b, c, x, y⟩
  simp only [swap, Coordinates.mk.injEq, true_and, and_true]
  rw [BitVec.xor_comm x a, BitVec.xor_comm y b, ← BitVec.xor_assoc,
    BitVec.xor_self, BitVec.zero_xor]

def observerCoordinates (right : Bool) : Coins w ≃ Coordinates w :=
  if right then leftCoordinates.trans ⟨swap, swap, swap_swap, swap_swap⟩ else leftCoordinates

def select (right : Bool) (s : Shared w) : BitVec w := if right then s.2 else s.1

/-- The coordinate change describes the actual triple delivered by the dealer. -/
theorem observerCoordinates_triple (right : Bool) (s : Coins w) :
    observerCoordinates right s = ⟨select right (triple s).a, select right (triple s).b,
      select right (triple s).c, select (!right) (triple s).a, select (!right) (triple s).b⟩ := by
  cases right <;> simp [observerCoordinates, leftCoordinates, swap, select, triple]
  rw [BitVec.xor_comm s.a s.a₀, BitVec.xor_comm s.b s.b₀,
    ← BitVec.xor_assoc s.a₀ s.a₀, ← BitVec.xor_assoc s.b₀ s.b₀]
  simp

/-- The observer retains its triple shares and receives the two masked
operand messages. Its local inputs are held fixed in the comparison. -/
def view (right : Bool) (input : BitVec w × BitVec w) (s : Coins w) :
    (BitVec w × BitVec w × BitVec w) × (BitVec w × BitVec w) :=
  let c := observerCoordinates right s
  ((c.aLocal, c.bLocal, c.cLocal), IdealMasks.openings input (c.aPeer, c.bPeer))

private def changeInputs (x y : BitVec w × BitVec w) : Coordinates w ≃ Coordinates w where
  toFun s := {s with aPeer := (y.1 ^^^ x.1) ^^^ s.aPeer, bPeer := (y.2 ^^^ x.2) ^^^ s.bPeer}
  invFun s := {s with aPeer := (y.1 ^^^ x.1) ^^^ s.aPeer, bPeer := (y.2 ^^^ x.2) ^^^ s.bPeer}
  left_inv := by
    rintro ⟨a, b, c, p, q⟩
    simp [← BitVec.xor_assoc]
  right_inv := by
    rintro ⟨a, b, c, p, q⟩
    simp [← BitVec.xor_assoc]

/-- For either observer, the joint law of its triple shares and incoming
openings does not depend on peer inputs. The coupling is over the original
five dealer coins, not an extra independent-mask assumption. -/
theorem views_coupled (right : Bool) (x y : BitVec w × BitVec w) :
    ∃ reindex : Coins w ≃ Coins w, ∀ s, view right y (reindex s) = view right x s := by
  let obs : Coins w ≃ Coordinates w := observerCoordinates right
  refine ⟨(obs.trans (changeInputs x y)).trans obs.symm, ?_⟩
  intro s
  have he : obs (((obs.trans (changeInputs x y)).trans obs.symm) s) = changeInputs x y (obs s) :=
    obs.apply_symm_apply _
  unfold view
  change (((obs _).aLocal, (obs _).bLocal, (obs _).cLocal),
      IdealMasks.openings y ((obs _).aPeer, (obs _).bPeer)) =
    (((obs s).aLocal, (obs s).bLocal, (obs s).cLocal),
      IdealMasks.openings x ((obs s).aPeer, (obs s).bPeer))
  rw [he]
  simp [changeInputs, IdealMasks.openings, ← BitVec.xor_assoc]

/-- Everything observed in a round before applying the local gate update. -/
abbrev View (w : Nat) := (BitVec w × BitVec w × BitVec w) × (BitVec w × BitVec w)

/-- Reindex the dealer's five coins as the observer's five visible words.
For uniform coins, the simulator can therefore sample the five words directly. -/
def viewEquiv (right : Bool) (input : BitVec w × BitVec w) : Coins w ≃ View w :=
  (observerCoordinates right).trans {
    toFun := fun c => ((c.aLocal, c.bLocal, c.cLocal), IdealMasks.openings input (c.aPeer, c.bPeer))
    invFun := fun ((a, b, c), msg) =>
      let p := (IdealMasks.uniformOpenings input).symm msg
      ⟨a, b, c, p.1, p.2⟩
    left_inv := by
      intro c
      have h := (IdealMasks.uniformOpenings input).symm_apply_apply (c.aPeer, c.bPeer)
      change (IdealMasks.uniformOpenings input).symm (IdealMasks.openings input (c.aPeer, c.bPeer)) = _ at h
      rcases c with ⟨a, b, c, p, q⟩
      simp only [h]
    right_inv := by
      rintro ⟨⟨a, b, c⟩, msg⟩
      exact congrArg (fun m => ((a, b, c), m)) ((IdealMasks.uniformOpenings input).apply_symm_apply msg) }

theorem viewEquiv_apply (right : Bool) (input : BitVec w × BitVec w) (coins : Coins w) :
    viewEquiv right input coins = view right input coins := rfl

/-- The peer's next pair of input shares may depend on the entire previous
observed view, including local triple shares, not just on the openings. -/
inductive ViewStrategy (w : Nat) : Nat → Type where
  | done : ViewStrategy w 0
  | ask {n : Nat} (input : BitVec w × BitVec w) (next : View w → ViewStrategy w n) :
      ViewStrategy w (n + 1)

/-- Sample a fresh dealer triple at each round and record the observer's view. -/
def transcript (right : Bool) : ViewStrategy w n → IdealMasks.Rounds (Coins w) n →
    IdealMasks.Rounds (View w) n
  | .done, _ => ()
  | .ask input next, (coins, rest) =>
      let msg := view right input coins
      (msg, transcript right (next msg) rest)

private def recoverCoins (right : Bool) : ViewStrategy w n → IdealMasks.Rounds (View w) n →
    IdealMasks.Rounds (Coins w) n
  | .done, _ => ()
  | .ask input next, (msg, rest) =>
      ((viewEquiv right input).symm msg, recoverCoins right (next msg) rest)

/-- With independent uniform dealer coins, a fixed number of adaptive rounds
is simulated by independent uniform view samples. This equivalence is over
the entire transcript including the observer's local triple shares. -/
theorem adaptive_view_simulator (right : Bool) (s : ViewStrategy w n) :
    ∃ reindex : IdealMasks.Rounds (Coins w) n ≃ IdealMasks.Rounds (View w) n,
      ∀ coins, transcript right s coins = reindex coins := by
  refine ⟨⟨transcript right s, recoverCoins right s, ?_, ?_⟩, fun _ => rfl⟩
  · intro coins
    induction s with
    | done => cases coins; rfl
    | ask input next ih =>
      obtain ⟨c, rest⟩ := coins
      simp only [transcript, recoverCoins, ih, ← viewEquiv_apply, Equiv.symm_apply_apply]
      rfl
  · intro msgs
    induction s with
    | done => cases msgs; rfl
    | ask input next ih =>
      obtain ⟨msg, rest⟩ := msgs
      have hm : view right input ((viewEquiv right input).symm msg) = msg :=
        (viewEquiv right input).apply_symm_apply msg
      simp only [transcript, recoverCoins, hm, ih]
      rfl

/-- The observer computes its sent masks using only its input and its local
triple shares. -/
def outgoing (input : BitVec w × BitVec w) (observed : View w) : BitVec w × BitVec w :=
  IdealMasks.openings input (observed.1.1, observed.1.2.1)

/-- XOR the two parties' messages and apply the local Beaver update. The
left party alone adds the public product of the opened masks. -/
def localResult (right : Bool) (input : BitVec w × BitVec w) (observed : View w) : BitVec w :=
  let sent := outgoing input observed
  let e := sent.1 ^^^ observed.2.1
  let f := sent.2 ^^^ observed.2.2
  Algebra.beaver_share observed.1.2.2 observed.1.1 observed.1.2.1 e f (!right)

/-- Honest local execution returns precisely the corresponding share of the
circuit evaluator's AND gate. -/
theorem localResult_correct (right : Bool) (s : Coins w) (x y : Shared w) :
    localResult right (select right x, select right y)
      (view right (select (!right) x, select (!right) y) s) =
    select right (andShares x y (triple s)) := by
  unfold localResult outgoing view
  rw [observerCoordinates_triple]
  have mask (p q a b : BitVec w) : (p ^^^ a) ^^^ (q ^^^ b) = (p ^^^ q) ^^^ (a ^^^ b) := by
    ac_rfl
  cases right
  · simp [select, IdealMasks.openings, andShares, reveal, mask]
  · simp [select, IdealMasks.openings, andShares, reveal, mask,
      BitVec.xor_comm x.2 x.1, BitVec.xor_comm y.2 y.1,
      BitVec.xor_comm (triple s).a.2 (triple s).a.1,
      BitVec.xor_comm (triple s).b.2 (triple s).b.1]

/-- The two honest parties' local results reconstruct the clear AND. -/
theorem localResults_reconstruct (s : Coins w) (x y : Shared w) :
    localResult false (x.1, y.1) (view false (x.2, y.2) s) ^^^
      localResult true (x.2, y.2) (view true (x.1, y.1) s) = reveal x &&& reveal y := by
  have h₀ := localResult_correct false s x y
  have h₁ := localResult_correct true s x y
  simp only [select, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h₀ h₁
  rw [h₀, h₁]
  exact reveal_and x y (triple s)

/-- The sent messages and output share add no information to the incoming
view for a fixed local input. No clear output is opened here. -/
theorem local_gate_views_coupled (right : Bool) (input peer other : BitVec w × BitVec w) :
    ∃ reindex : Coins w ≃ Coins w, ∀ s,
      let a := view right peer s
      let b := view right other (reindex s)
      (a, outgoing input a, localResult right input a) =
        (b, outgoing input b, localResult right input b) := by
  obtain ⟨reindex, h⟩ := views_coupled right peer other
  exact ⟨reindex, fun s => congrArg (fun v => (v, outgoing input v, localResult right input v)) (h s).symm⟩

end MpcRef.IdealDealer
