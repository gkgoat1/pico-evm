module

public import EvmRef.Verification.ThumbMulStack
public import EvmRef.Verification.ThumbMulExit

/-!
# End-to-end MUL handler success

`ThumbMulStack.ordered_success` proves the ordered MUL body agrees with the
extracted Rust step. `ThumbMulExit.fromFrame_resume` proves the projected tail,
given a successful body. Neither connects them.

This module composes them into one theorem, mirroring
`ThumbAddHandler.success_to_continuation` for the MUL handler.

Scope: the handler body and the shared `evm_binop` tail. The product-buffer
layout is `ThumbMulAbi`; the helper ABI is `ThumbPushWord`. Neither is re-proved
here.
-/

@[expose] public section

namespace PicoEvm.ThumbMulHandler

open ThumbReturn (Word aligned)
open ThumbByteLoop (Memory)
open PicoEvm.ThumbMulAbi (callSp productSp)
open Aeneas.Std RustM

/-- The full MUL handler: on a two-word live stack with the documented frame
layout and an ABI-supplied product buffer, the body plus tail agrees with the
extracted Rust step and resumes to the tagged continuation.

The body premises are `ThumbMulStack.ordered_success`'s; the exit premises are
the post-body readability of the wrapper's two saved words and the continuation
literal. -/
theorem success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word) (prod : Nat)
    (pre : List ThumbPop.StackWord) (second top : ThumbPop.StackWord)
    (handlerSp : Word) (cpu : ThumbStop.State) (succLiteral haltLiteral : Word)
    (fn savedLR slot target : Word)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hscratch : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hprod : prod + 64 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ prod)
    (hprodStack : prod + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ prod)
    (hmatch : ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hframe : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hproduct : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ prod ∨ prod + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframeStack : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (haspm : aligned (callSp handlerSp))
    (hprodEq : prod = (productSp handlerSp).toNat)
    (hfn : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable (callSp handlerSp) = some fn)
    (hlr : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable (callSp handlerSp + 4) = some savedLR)
    (hlit : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hslotRead : ∀ r : ThumbPop.Outcome, r.status = 0 →
      ThumbMemory.wordView r.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ m' r, evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val ∧
      ThumbMulExit.fromFrame mem readable frame handlerSp cpu succLiteral haltLiteral =
        some (r, ({ cpu with
          pc := target &&& 0xfffffffe
          r0 := target
          r1 := savedLR
          n := false
          z := true
          c := true
          v := false }, handlerSp)) := by
  obtain ⟨m', r, hbody, hstep, hpc', hstatus, hheight, _, hmatch'⟩ :=
    PicoEvm.ThumbMulStack.ordered_success m hrun hpc hop mem readable frame base height cap
      scratch prod pre second top hstack hlen hcap hfit hscratch hprod hprodStack hmatch
      hh hb hc hs halign hread hsfit hframe hproduct hother hframeStack
  rw [hprodEq] at hbody
  refine ⟨m', r, hstep, hpc', hstatus, hheight, hmatch', ?_⟩
  exact PicoEvm.ThumbMulExit.fromFrame_resume mem readable frame handlerSp cpu
    succLiteral haltLiteral r fn savedLR slot target hbody hstatus haspm
    (hfn r hstatus) (hlr r hstatus) (hlit r hstatus) hslot (hslotRead r hstatus) htag

end PicoEvm.ThumbMulHandler