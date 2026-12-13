module

public import Std.Tactic

@[expose] public section

namespace PicoEvm.ThumbStop

/-- Projection of ARMv6-M state needed between `op_stop` and `evm_halt`.
The PC is the instruction address (without the Thumb tag). This model assumes
Thumb thread execution without interrupts; it does not model the epilogue. -/
structure State where
  pc : BitVec 32
  r0 : BitVec 32
  r1 : BitVec 32
  n : Bool
  z : Bool
  c : Bool
  v : Bool

inductive Instr where
  | movsR0 (imm : BitVec 8)
  | ldrLiteralR1 (immWords : BitVec 8)
  | bxR1

/-- The literal pool is little-endian word memory, supplied by the caller.
`none` means a missing word or an invalid exchange target in this fragment. -/
def step (readWord : BitVec 32 → Option (BitVec 32)) (i : Instr) (s : State) :
    Option State :=
  match i with
  | .movsR0 imm =>
    let value : BitVec 32 := imm.zeroExtend 32
    some { s with pc := s.pc + 2, r0 := value, n := value.msb, z := value == 0 }
  | .ldrLiteralR1 immWords => do
    let address := ((s.pc + 4) &&& 0xfffffffc) + (immWords.zeroExtend 32 <<< 2)
    let value ← readWord address
    pure { s with pc := s.pc + 2, r1 := value }
  | .bxR1 =>
    if s.r1.getLsbD 0 then some { s with pc := s.r1 &&& 0xfffffffe } else none

/-- `movs r0,#0; ldr r1,=evm_halt+1; bx r1` from `evm.S`.
The assembler must bind the pseudo-instruction to the supplied literal. -/
def stopHandler (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (s : State) : Option State := do
  let s ← step readWord (.movsR0 0) s
  let s ← step readWord (.ldrLiteralR1 poolOffset) s
  step readWord .bxR1 s

theorem stopHandler_correct (s : State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false) :
    stopHandler readWord poolOffset s =
      some { s with pc := halt, r0 := 0, r1 := halt ||| 1, n := false, z := true } := by
  have hmask : ∀ i : Fin 32, (0xfffffffe#32).getLsbD i = (i.val != 0) := by decide
  have htag : ∀ i : Fin 32, (1#32).getLsbD i = (i.val == 0) := by decide
  have hclear : (halt ||| 1) &&& 0xfffffffe = halt := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    change ((halt.getLsbD i || (1#32).getLsbD i) && (0xfffffffe#32).getLsbD i) =
      halt.getLsbD i
    have hm := hmask ⟨i, hi⟩
    have ht := htag ⟨i, hi⟩
    dsimp at hm ht
    rw [hm, ht]
    by_cases hz : i = 0
    · subst i
      rw [halign]
      decide
    · have hne : (i != 0) = true := bne_iff_ne.mpr hz
      have he : (i == 0) = false := beq_eq_false_iff_ne.mpr hz
      rw [hne, he]
      simp
  have hbranch : (halt ||| (1 : BitVec 32)).getLsbD 0 = true := by
    simp only [BitVec.getLsbD_or]
    change (halt.getLsbD 0 || (1#32).getLsbD 0) = true
    rw [halign]
    decide
  unfold stopHandler
  simp only [step, Bind.bind, Option.bind, Pure.pure]
  erw [hpool]
  change (if (halt ||| (1 : BitVec 32)).getLsbD 0 then _ else none) = _
  rw [ite_eq_left hbranch]
  erw [hclear]
  rfl

example (s : State) (readWord : BitVec 32 → Option (BitVec 32))
    (h : s.r1.getLsbD 0 = false) : step readWord .bxR1 s = none := by
  simp only [step, h, Bool.false_eq_true, ite_false]

end PicoEvm.ThumbStop
