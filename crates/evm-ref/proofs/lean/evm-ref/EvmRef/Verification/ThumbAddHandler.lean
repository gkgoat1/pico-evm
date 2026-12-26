module

public import EvmRef.Verification.ThumbAddSuccess
public import EvmRef.Verification.ThumbAddExit

/-!
# End-to-end ADD handler success

`ThumbAddSuccess.ordered_success` proves the ordered ADD body agrees with the
extracted Rust step. `ThumbAddExit.fromFrame_resume` proves the projected tail,
given a successful body. Neither connects them: a caller with a running machine
still had to wire the two by hand.

This module composes them into one theorem — from a running machine and the
frame layout, the projected ADD handler reads its post-body memory, reaches the
tagged continuation, and agrees with `evm_ref.step` on the live stack.

Scope: the handler body and the shared `evm_binop` tail. The wrapper's own
`push {r0, lr}` and status routing are `ThumbBinop`; the helper ABI is
`ThumbPushWord`. Neither is re-proved here.
-/

@[expose] public section

namespace PicoEvm.ThumbAddHandler

open ThumbReturn (Word aligned)
open ThumbByteLoop (Memory)
open PicoEvm.ThumbAddMemory
open PicoEvm.ThumbAddExit
open Aeneas.Std RustM

/-- The full ADD handler: on a two-word live stack with the documented frame
layout, the body plus tail agrees with the extracted Rust step and resumes to the
tagged continuation.

The body premises are `ordered_success`'s; the exit premises are the post-body
readability of the wrapper's two saved words and the continuation literal. -/
theorem success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : BitVec 32)
    (pre : List ThumbPop.StackWord) (second top : ThumbPop.StackWord)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (fn savedLR slot target : Word)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (hasp : aligned sp)
    (hfn : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable sp = some fn)
    (hlr : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable (sp + 4) = some savedLR)
    (hlit : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hslotRead : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ m' r, evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val ∧
      ThumbAddExit.fromFrame mem readable frame cpu sp succLiteral haltLiteral =
        some (r, ({ cpu with
          pc := target &&& 0xfffffffe
          r0 := target
          r1 := savedLR
          n := false
          z := true
          c := true
          v := false }, sp + 8)) := by
  obtain ⟨m', r, hbody, hstep, hpc', hstatus, hheight, _, hmatch'⟩ :=
    PicoEvm.ThumbAddSuccess.ordered_success m hrun hpc hop mem readable frame base height cap
      scratch pre second top hstack hlen hcap hfit hsep hmatch hh hb hc hs halign hread hsfit
      hscratch hother hframe
  refine ⟨m', r, hstep, hpc', hstatus, hheight, hmatch', ?_⟩
  exact PicoEvm.ThumbAddExit.fromFrame_resume mem readable frame cpu sp succLiteral haltLiteral
    r fn savedLR slot target hbody hstatus hasp (hfn r hstatus) (hlr r hstatus)
    (hlit r hstatus) hslot (hslotRead r hstatus) htag

end PicoEvm.ThumbAddHandler