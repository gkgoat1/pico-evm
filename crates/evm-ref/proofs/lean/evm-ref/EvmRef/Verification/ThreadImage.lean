import EvmRef.Verification.JumpScan

namespace PicoEvm.ThreadImage

/-- Instruction starts used by `materialize`. A truncated PUSH contributes
its own handler word, then ends the walk. This models the offsets, not the
runtime's pointer writes or scratch budget. -/
def walk (bs : List UInt8) (pc : Nat) : List (Nat × UInt8) :=
  match bs with
  | [] => []
  | op :: tail =>
    let n := EvmSpec.Bytecode.immediateSize op
    (pc, op) :: walk (tail.drop n) (pc + 1 + n)
termination_by bs.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

private theorem scan_skip (bs : List UInt8) (pc k : Nat) :
    EvmSpec.Bytecode.scan bs pc k = EvmSpec.Bytecode.scan (bs.drop k) (pc + k) 0 := by
  induction k generalizing bs pc with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b tail =>
      simp only [EvmSpec.Bytecode.scan, List.drop_succ_cons]
      rw [ih, show pc + 1 + k = pc + (k + 1) by omega]

/-- The threaded walk and the EVM model agree which JUMPDEST bytes are
instructions rather than PUSH immediate data. -/
theorem walk_jumpdests (bs : List UInt8) (pc : Nat) :
    ((walk bs pc).filterMap fun (p, op) => if op.toNat = 91 then some p else none) =
      EvmSpec.Bytecode.scan bs pc 0 := by
  cases bs with
  | nil => rw [walk]; rfl
  | cons op tail =>
    rw [walk, List.filterMap_cons, EvmSpec.Bytecode.scan]
    by_cases h : op.toNat = 91
    · have hn : EvmSpec.Bytecode.immediateSize op = 0 := by simp [EvmSpec.Bytecode.immediateSize, h]
      simp only [h, ite_true, hn, List.drop_zero, Nat.add_zero]
      rw [walk_jumpdests tail (pc + 1)]
    · simp only [h, ite_false]
      rw [walk_jumpdests, scan_skip tail (pc + 1)]
termination_by bs.length
decreasing_by all_goals simp only [List.length_cons, List.length_drop]; omega

example : (walk [0x5f, 0x60, 0x5b, 0x5b, 0x61] 0).map Prod.fst = [0, 1, 3, 4] := by
  simp [walk, EvmSpec.Bytecode.immediateSize]

end PicoEvm.ThreadImage
