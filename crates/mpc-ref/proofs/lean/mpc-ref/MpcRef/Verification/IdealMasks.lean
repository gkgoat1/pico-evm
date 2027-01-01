module

public import Mathlib.Logic.Equiv.Defs
public section

/-! The ideal AND gate's opening messages. Fix either party's input and
triple shares. Given fresh independent uniform hidden shares for the two
triple operands, the other party's two opening messages are uniform.

A bijection on the finite sample space witnesses exact distribution equality.
This is a single-gate statement, not a simulation of the guest's complete view.
It does not assume or prove security of a concrete triple refill or DPF. -/

namespace MpcRef.IdealMasks

/-- The other party sends its input shares masked by its triple shares. -/
@[expose] def openings {w : Nat} (input masks : BitVec w × BitVec w) : BitVec w × BitVec w :=
  (input.1 ^^^ masks.1, input.2 ^^^ masks.2)

/-- Independent uniform hidden masks give independent uniform opening messages. -/
@[expose] def uniformOpenings {w : Nat} (input : BitVec w × BitVec w) :
    (BitVec w × BitVec w) ≃ (BitVec w × BitVec w) where
  toFun := openings input
  invFun := openings input
  left_inv := by
    rintro ⟨a, b⟩
    simp [openings, ← BitVec.xor_assoc]
  right_inv := by
    rintro ⟨a, b⟩
    simp [openings, ← BitVec.xor_assoc]

/-- The same observable messages under any other hidden input: reindex the
uniform samples bijectively, without changing the observer's local state. -/
theorem openings_coupled {w : Nat} (input other : BitVec w × BitVec w) :
    ∃ reindex : (BitVec w × BitVec w) ≃ (BitVec w × BitVec w),
      ∀ masks, openings other (reindex masks) = openings input masks := by
  refine ⟨(uniformOpenings input).trans (uniformOpenings other).symm, ?_⟩
  intro masks
  exact (uniformOpenings other).apply_symm_apply ((uniformOpenings input) masks)

/-- One query per round for a fixed number of rounds. A query can depend on
all earlier messages, including through the continuation chosen by the strategy. -/
inductive Strategy (α : Type) : Nat → Type where
  | done : Strategy α 0
  | ask {n : Nat} (input : α) (next : α → Strategy α n) : Strategy α (n + 1)

/-- A fixed-length vector, represented as nested pairs for recursive sampling. -/
@[expose] def Rounds (α : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => α × Rounds α n

/-- Replay a strategy with one independent pair of masks at each round. -/
def transcript {w n : Nat} : Strategy (BitVec w × BitVec w) n →
    Rounds (BitVec w × BitVec w) n → Rounds (BitVec w × BitVec w) n
  | .done, _ => ()
  | .ask input next, (mask, tail) =>
    let msg := openings input mask
    (msg, transcript (next msg) tail)

/-- Recover the unique mask sequence for a transcript. For a uniform mask
sequence this witnesses a uniform transcript, even for adaptive queries. -/
def recoverMasks {w n : Nat} : Strategy (BitVec w × BitVec w) n →
    Rounds (BitVec w × BitVec w) n → Rounds (BitVec w × BitVec w) n
  | .done, _ => ()
  | .ask input next, (msg, tail) =>
    ((uniformOpenings input).symm msg, recoverMasks (next msg) tail)

theorem recoverMasks_transcript {w n : Nat} (s : Strategy (BitVec w × BitVec w) n)
    (masks : Rounds (BitVec w × BitVec w) n) : recoverMasks s (transcript s masks) = masks := by
  induction s with
  | done => cases masks; rfl
  | ask input next ih =>
    obtain ⟨mask, tail⟩ := masks
    simp only [transcript, recoverMasks, ih]
    exact congrArg (fun x => (x, tail)) ((uniformOpenings input).symm_apply_apply mask)

theorem transcript_recoverMasks {w n : Nat} (s : Strategy (BitVec w × BitVec w) n)
    (msgs : Rounds (BitVec w × BitVec w) n) : transcript s (recoverMasks s msgs) = msgs := by
  induction s with
  | done => cases msgs; rfl
  | ask input next ih =>
    obtain ⟨msg, tail⟩ := msgs
    have h : openings input ((uniformOpenings input).symm msg) = msg :=
      (uniformOpenings input).apply_symm_apply msg
    simp only [transcript, recoverMasks, h, ih]
    rfl

def uniformTranscript {w n : Nat} (s : Strategy (BitVec w × BitVec w) n) :
    Rounds (BitVec w × BitVec w) n ≃ Rounds (BitVec w × BitVec w) n where
  toFun := transcript s
  invFun := recoverMasks s
  left_inv := recoverMasks_transcript s
  right_inv := transcript_recoverMasks s

/-- A fixed public number of ideal opening rounds has the same transcript
law for any two hidden input strategies. This does not hide scheduling,
address or branch disclosures, or establish the concrete protocol's view. -/
theorem adaptive_openings_coupled {w n : Nat}
    (s t : Strategy (BitVec w × BitVec w) n) :
    ∃ reindex : Rounds (BitVec w × BitVec w) n ≃ Rounds (BitVec w × BitVec w) n,
      ∀ masks, transcript t (reindex masks) = transcript s masks := by
  refine ⟨(uniformTranscript s).trans (uniformTranscript t).symm, ?_⟩
  intro masks
  exact (uniformTranscript t).apply_symm_apply ((uniformTranscript s) masks)

end MpcRef.IdealMasks
