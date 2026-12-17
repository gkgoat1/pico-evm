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

end MpcRef.IdealDealer
