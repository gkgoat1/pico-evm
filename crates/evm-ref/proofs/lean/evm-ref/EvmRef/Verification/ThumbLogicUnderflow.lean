import EvmRef.Verification.ThumbLogicBody
import EvmRef.Verification.ThumbPop
import EvmRef.Verification.ThumbMemory
import EvmRef.Verification.StopRefinement

/-! Empty-stack (underflow) halts for the Thumb binary logic handlers
(`op_and` 0x16, `op_or` 0x17, `op_xor` 0x18). -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbLogicUnderflow

/-- An empty stack makes `pop2FromFrame` return status 3 without touching memory. -/
theorem pop2FromFrame_empty (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0) :
    PicoEvm.ThumbPop.pop2FromFrame mem readable frame = some ⟨3, 0, mem⟩ := by
  unfold PicoEvm.ThumbPop.pop2FromFrame
  rw [hsFrame]
  simp only [Bind.bind, Option.bind]
  rw [PicoEvm.ThumbPop.popWordFromFrame_empty mem readable frame scratch hhFrame]
  simp

theorem logicBody_empty (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0) :
    PicoEvm.ThumbLogicBody.logicBody op mem readable frame scratch = some ⟨3, 0, mem⟩ := by
  unfold PicoEvm.ThumbLogicBody.logicBody
  rw [pop2FromFrame_empty mem readable frame scratch hsFrame hhFrame]
  simp

theorem logic_underflow_to_halt (op : BitVec 8 → BitVec 8 → BitVec 8)
    (m : evm_ref.Machine)
    (href : ∃ stk : alloc.vec.Vec PicoEvm.AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}))
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool) (frame scratch : Word)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp)
    (hreadSp : PicoEvm.ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, (∃ stk : alloc.vec.Vec PicoEvm.AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow})) ∧
      PicoEvm.ThumbLogicBody.logicBody op mem readable frame scratch = some ⟨3, 0, mem⟩ ∧
      PicoEvm.ThumbLogicBody.logicDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral =
        some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) := by
  have hbody := logicBody_empty op mem readable frame scratch hsFrame hhFrame
  have hn : (3 : Word) ≠ 0 := by decide
  have hexit : PicoEvm.ThumbLogicBody.logicDone ⟨3, 0, mem⟩ readable cpu sp succLiteral
      haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) :=
    PicoEvm.ThumbLogicBody.logicDone_error ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral
      savedLR target hn ha hreadSp hlit htag
  exact ⟨_, href, hbody, hexit, rfl⟩

/-- Empty-stack AND halts with status 3. -/
theorem and_underflow_to_halt (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 22#u8)
    (hs : m.stack.val = [])
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool) (frame scratch : Word)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp)
    (hreadSp : PicoEvm.ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, (∃ stk : alloc.vec.Vec PicoEvm.AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow})) ∧
      PicoEvm.ThumbLogicBody.logicBody (fun x y => x &&& y) mem readable frame scratch =
        some ⟨3, 0, mem⟩ ∧
      PicoEvm.ThumbLogicBody.logicDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral =
        some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) :=
  logic_underflow_to_halt (fun x y => x &&& y) m
    (PicoEvm.StopRefinement.reference_and_underflow m hrun hpc hop
      (by simpa [hs] using show (0 : Nat) < 2 by decide))
    mem readable frame scratch cpu sp succLiteral haltLiteral savedLR target hsFrame hhFrame ha
    hreadSp hlit htag

/-- Empty-stack OR halts with status 3. -/
theorem or_underflow_to_halt (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 23#u8)
    (hs : m.stack.val = [])
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool) (frame scratch : Word)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp)
    (hreadSp : PicoEvm.ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, (∃ stk : alloc.vec.Vec PicoEvm.AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow})) ∧
      PicoEvm.ThumbLogicBody.logicBody (fun x y => x ||| y) mem readable frame scratch =
        some ⟨3, 0, mem⟩ ∧
      PicoEvm.ThumbLogicBody.logicDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral =
        some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) :=
  logic_underflow_to_halt (fun x y => x ||| y) m
    (PicoEvm.StopRefinement.reference_or_underflow m hrun hpc hop
      (by simpa [hs] using show (0 : Nat) < 2 by decide))
    mem readable frame scratch cpu sp succLiteral haltLiteral savedLR target hsFrame hhFrame ha
    hreadSp hlit htag

/-- Empty-stack XOR halts with status 3. -/
theorem xor_underflow_to_halt (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 24#u8)
    (hs : m.stack.val = [])
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool) (frame scratch : Word)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp)
    (hreadSp : PicoEvm.ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, (∃ stk : alloc.vec.Vec PicoEvm.AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow})) ∧
      PicoEvm.ThumbLogicBody.logicBody (fun x y => x ^^^ y) mem readable frame scratch =
        some ⟨3, 0, mem⟩ ∧
      PicoEvm.ThumbLogicBody.logicDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral =
        some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) :=
  logic_underflow_to_halt (fun x y => x ^^^ y) m
    (PicoEvm.StopRefinement.reference_xor_underflow m hrun hpc hop
      (by simpa [hs] using show (0 : Nat) < 2 by decide))
    mem readable frame scratch cpu sp succLiteral haltLiteral savedLR target hsFrame hhFrame ha
    hreadSp hlit htag

end PicoEvm.ThumbLogicUnderflow
