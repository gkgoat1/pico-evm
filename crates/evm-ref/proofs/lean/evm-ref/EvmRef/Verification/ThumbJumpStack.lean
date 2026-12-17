import EvmRef.Verification.JumpScan
import EvmRef.Verification.ThumbPop

open Aeneas.Std RustM

namespace PicoEvm.ThumbJump

/-- Byte-mode JUMPI from the loaded stack frame to the input of `DONE`.
The projection keeps the two operand copies and the resulting stack height,
but not the write to scratch+224 inside `evm_take_jump` or the helper ABI. -/
def byteJumpiStack (mem : ThumbByteLoop.Memory) (base height : BitVec 32)
    (scratch bitmap : Nat) (len next : BitVec 32) : (BitVec 32 × BitVec 32) × ThumbPop.Outcome :=
  let popped := ThumbPop.pop2 mem base height scratch
  let decision := if popped.status = 0 then
    byteJumpi popped.mem (scratch + 32) scratch bitmap len next
    else (popped.status, next)
  (decision, popped)

/-- The operand copies supply the inputs to the branch decision without
changing any byte read by the destination bitmap lookup. -/
theorem byteJumpiStack_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest])
    (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32) (scratch bitmap : Nat)
    (model : EvmSpec.Code) (hlen : len.toNat = model.size) (hnext : next.toNat = m.pc.val + 1)
    (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max) (hbitmap : BitmapMatch mem bitmap model)
    (hh : height.toNat = pre.length + 2)
    (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch)
    (hbitmapSep : ∀ i < model.size, bitmap + i / 8 < scratch ∨ scratch + 64 ≤ bitmap + i / 8)
    (hstack : ThumbPush.StackMatch mem base.toNat m.stack.val) :
    let ((status, pc), popped) := byteJumpiStack mem base height scratch bitmap len next
    ∃ m',
      popped.height.toNat = m'.stack.val.length ∧ ThumbPush.StackMatch popped.mem base.toNat m'.stack.val ∧
      ((status = 0 ∧ evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = pc.toNat) ∨
       (status = 6 ∧ evm_ref.step m = ok (.Invalid, m') ∧ pc = next ∧ m'.pc = m.pc)) := by
  rw [hs] at hstack
  obtain ⟨hstatus, hheight, hremain, hdest, hcond, hframe⟩ :=
    ThumbPop.pop2_success mem base height scratch pre cond dest hh hfit hsep hstack
  let popped := ThumbPop.pop2 mem base height scratch
  have hbitmap' : BitmapMatch popped.mem bitmap model := by
    intro i hi
    rw [hframe _ (hbitmapSep i hi)]
    exact hbitmap i hi
  have hd := byteJumpi_agrees m hrun hpc hop pre cond dest hs popped.mem
    (scratch + 32) scratch bitmap len next model hlen hnext hcode hcap hbitmap' hcond hdest
  unfold byteJumpiStack
  dsimp only
  rw [ite_eq_left hstatus]
  cases he : byteJumpi popped.mem (scratch + 32) scratch bitmap len next with
  | mk status pc =>
    rw [he] at hd
    dsimp only at hd ⊢
    rcases hd with ⟨hst, m', hr, hwords, hpc'⟩ | ⟨hst, hpc', m', hr, hwords, hm'⟩
    · exact ⟨m', by rw [hwords]; exact hheight, hwords.symm ▸ hremain, Or.inl ⟨hst, hr, hpc'⟩⟩
    · exact ⟨m', by rw [hwords]; exact hheight, hwords.symm ▸ hremain, Or.inr ⟨hst, hr, hpc', hm'⟩⟩

/-- Initialize the bitmap from arbitrary bytes and use it for the projected
JUMPI step. The builder cannot overwrite the live stack, and the pop copies
cannot overwrite the bitmap. Code fetch and frame loads are still premises. -/
theorem byteJumpiStack_withBitmap (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest])
    (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32) (scratch bitmap count : Nat)
    (model : EvmSpec.Code) (hlen : len.toNat = model.size) (hnext : next.toNat = m.pc.val + 1)
    (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max) (hcount : model.size ≤ 8 * count)
    (hh : height.toNat = pre.length + 2)
    (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch)
    (hbitmapStack : bitmap + count ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ bitmap)
    (hbitmapScratch : bitmap + count ≤ scratch ∨ scratch + 64 ≤ bitmap)
    (hstack : ThumbPush.StackMatch mem base.toNat m.stack.val) :
    let initial := buildBitmap mem bitmap count model
    let ((status, pc), popped) := byteJumpiStack initial base height scratch bitmap len next
    ∃ m',
      popped.height.toNat = m'.stack.val.length ∧ ThumbPush.StackMatch popped.mem base.toNat m'.stack.val ∧
      ((status = 0 ∧ evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = pc.toNat) ∨
       (status = 6 ∧ evm_ref.step m = ok (.Invalid, m') ∧ pc = next ∧ m'.pc = m.pc)) := by
  have hlength : m.stack.val.length = height.toNat := by
    rw [hs, hh]
    simp
  refine byteJumpiStack_agrees m hrun hpc hop pre cond dest hs _ base height len next scratch bitmap
    model hlen hnext hcode hcap (buildBitmap_match mem bitmap count model hcount) hh hfit hsep ?_ ?_
  · intro i hi
    omega
  · intro i w hw j
    have hi := (List.getElem?_eq_some_iff.mp hw).1
    have hj := j.isLt
    rw [buildBitmap_outside mem bitmap count model hcount _ (by omega)]
    exact hstack i w hw j

/-- Both short-stack paths report underflow. Neither executes the branch decision. -/
theorem byteJumpiStack_underflow (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (hs : m.stack.val.length < 2)
    (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32) (scratch bitmap : Nat)
    (hh : height.toNat = m.stack.val.length) :
    let ((status, pc), popped) := byteJumpiStack mem base height scratch bitmap len next
    status = 3 ∧ pc = next ∧ popped.height = 0 ∧
      ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧ m'.pc = m.pc := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_two_pop_underflow m hrun hpc (.inr hop) hs
  have hr : height = 0 ∨ height = 1 := by
    have hn : height.toNat = 0 ∨ height.toNat = 1 := by omega
    exact hn.imp (fun h => BitVec.eq_of_toNat_eq h) (fun h => BitVec.eq_of_toNat_eq h)
  rcases hr with he | he <;> subst height
  · unfold byteJumpiStack
    rw [ThumbPop.pop2_empty]
    exact ⟨rfl, rfl, rfl, _, hstep, hstk, rfl⟩
  · unfold byteJumpiStack
    rw [ThumbPop.pop2_singleton]
    exact ⟨rfl, rfl, rfl, _, hstep, hstk, rfl⟩

/-- The endpoint of the projected handler, including the shared `DONE` tail. -/
inductive JumpiExit where
  | resume (cpu : ThumbStop.State) (sp bytePC : BitVec 32)
  | halt (result : ThumbReturn.Returned)

/-- At this seam byte memory describes operand copies, while word memory is
supplied at `DONE`. Establishing their consistency is outside the projection. -/
def finishJumpi (decision : BitVec 32 × BitVec 32) (cpu : ThumbStop.State)
    (sp frame succLiteral haltLiteral : BitVec 32) (mem : ThumbReturn.Memory) : Option JumpiExit :=
  let tail := ThumbReturn.doneTail {cpu with r0 := decision.1} sp succLiteral haltLiteral mem
  if decision.1 = 0 then
    tail.map (fun (c, sp') => .resume c sp' decision.2)
  else
    (tail.bind (fun (c, sp') => ThumbReturn.haltReturn c frame sp' mem)).map JumpiExit.halt

/-- A successful projected decision selects the supplied continuation and
retains the next bytecode PC certified by `byteJumpiStack_agrees`. -/
theorem finishJumpi_resume (decision : BitVec 32 × BitVec 32) (cpu : ThumbStop.State)
    (sp frame succLiteral haltLiteral : BitVec 32) (mem : ThumbReturn.Memory)
    (savedLR succSlot target : BitVec 32) (hz : decision.1 = 0)
    (ha : ThumbReturn.aligned sp) (hs : mem (sp + 4) = some savedLR)
    (hlit : mem succLiteral = some succSlot) (haSlot : ThumbReturn.aligned succSlot)
    (htarget : mem succSlot = some target) (htag : target.getLsbD 0 = true) :
    ∃ c, finishJumpi decision cpu sp frame succLiteral haltLiteral mem =
      some (.resume c (sp + 8) decision.2) ∧ c.pc = target &&& 0xfffffffe := by
  unfold finishJumpi
  dsimp only
  rw [ite_eq_left hz, ThumbReturn.doneTail_success _ sp succLiteral haltLiteral mem savedLR succSlot target
    hz ha hs hlit haSlot htarget htag]
  exact ⟨_, rfl, rfl⟩

/-- Either error certified by the stack projection (3 or 6) propagates
unchanged through the same return path. The halt literal is assumed resolved
against the linked image, as in `ThumbReturn.doneTail_halt_returns`. -/
theorem finishJumpi_halt (decision : BitVec 32 × BitVec 32) (cpu : ThumbStop.State)
    (sp frame succLiteral haltLiteral halt : BitVec 32) (mem : ThumbReturn.Memory)
    (saved : ThumbReturn.Saved) (savedLR old : BitVec 32) (hn : decision.1 ≠ 0)
    (hsp : ThumbReturn.aligned sp) (hpop : mem (sp + 4) = some savedLR)
    (hlit : mem haltLiteral = some halt) (htag : halt.getLsbD 0 = true)
    (hwrite : mem (frame + 80) = some old)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned (sp + 8))
    (hs : ThumbReturn.stackMatch mem (sp + 8) saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), sp + 8 + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true) :
    finishJumpi decision cpu sp frame succLiteral haltLiteral mem = some (.halt {
      status := decision.1
      pc := saved.lr &&& 0xfffffffe
      sp := sp + 8 + 24
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := ThumbReturn.writeWord mem (frame + 80) decision.1 }) := by
  unfold finishJumpi
  dsimp only
  rw [ite_eq_right hn]
  have h := ThumbReturn.doneTail_halt_returns {cpu with r0 := decision.1} sp frame succLiteral haltLiteral halt
    mem saved savedLR old hn hsp hpop hlit htag hwrite ha hs hne hreturn
  exact congrArg (fun r => r.map JumpiExit.halt) h

end PicoEvm.ThumbJump
