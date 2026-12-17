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

end PicoEvm.ThumbJump
