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
def openings {w : Nat} (input masks : BitVec w × BitVec w) : BitVec w × BitVec w :=
  (input.1 ^^^ masks.1, input.2 ^^^ masks.2)

/-- Independent uniform hidden masks give independent uniform opening messages. -/
def uniformOpenings {w : Nat} (input : BitVec w × BitVec w) :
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

end MpcRef.IdealMasks
