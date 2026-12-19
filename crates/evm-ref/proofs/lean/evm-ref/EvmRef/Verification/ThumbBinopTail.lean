module

public import EvmRef.Verification.ThumbBinop
public import EvmRef.Verification.ThumbAddExit

/-!
# Consistency of the two `evm_binop` tail models

Two modules independently project the same `evm.S` block — the tail of
`evm_binop` after the helper returns:

```asm
    pop {r0, r1}
    ldr r0, =evm_succ
    ldr r0, [r0]
    bx r0
1:  mov r3, r0
    pop {r0, r1}
    mov r0, r3
    ldr r1, =evm_halt+1
    bx r1
```

- `ThumbAddExit.tail` models it with the full register effects the ADD handler
  needs (flags, `r0`/`r1` assignment, `pc`).
- `ThumbBinop.route` models the same block as a status router.

A disagreement between them would mean one projection is wrong about the
firmware. This module proves they select the same branch and the same control
transfer, so the ADD projection and the wrapper compose.

Scope: branch selection and the resulting `pc`. The register data
(`r0`/`r1`/flags) belongs to `tail` and is stated where it is used.

## On the lint suppression below

`linter.unusedSimpArgs` flags the `Bind.bind`/`Option.bind` arguments in the
`simp only [...]` calls below as unused. They are not: those calls are what
beta-reduces the residual `Option.bind` lambdas that `cases` leaves in the
do-notation goal (see observation on do-notation + `Bind.bind`). Removing them
makes `rw [ite_eq_left ...]` fail to find the `ite`, because it is still
trapped under an unreduced lambda. The linter does not model that reduction, so
it is disabled here rather than deleting working proof steps.
-/

@[expose] public section

namespace PicoEvm.ThumbBinopTail

set_option linter.unusedSimpArgs false

open ThumbReturn (Word aligned)

/-- The projected success branch of the tail: given the saved pair and a tagged
continuation entry, `tail` reaches `sp + 8` with `pc` at the masked target.

This is the concrete state `tail` produces, stated separately so the two
agreement theorems below can cite it. -/
theorem tail_success_value (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn savedLR slot t : Word)
    (hsp : aligned sp) (hf : mem sp = some fn) (hlr : mem (sp + 4) = some savedLR)
    (hz : cpu.r0 = 0) (h1 : mem succLiteral = some slot)
    (ha : aligned slot) (h2 : mem slot = some t)
    (ht : t.getLsbD 0 = true) :
    ThumbAddExit.tail cpu sp succLiteral haltLiteral mem =
      some ({ pc := t &&& 0xfffffffe, r0 := t, r1 := savedLR, n := cpu.r0.msb,
              z := cpu.r0 == 0, c := true, v := false }, sp + 8) := by
  unfold ThumbAddExit.tail
  rw [ite_eq_left hsp]
  simp only [Bind.bind, Option.bind, hf, hlr, hz, ite_eq_left, h1, h2]
  rw [ite_eq_left ha, ite_eq_left ht]

/-- The projected error branch of the tail: a nonzero status loads the halt
literal, keeps `r0` as the status, and places it in `r1`. -/
theorem tail_error_value (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn savedLR : Word) (target : Word)
    (hsp : aligned sp) (hf : mem sp = some fn) (hlr : mem (sp + 4) = some savedLR)
    (hnz : cpu.r0 ≠ 0) (h1 : mem haltLiteral = some target)
    (ht : target.getLsbD 0 = true) :
    ThumbAddExit.tail cpu sp succLiteral haltLiteral mem =
      some ({ pc := target &&& 0xfffffffe, r0 := cpu.r0, r1 := target, n := cpu.r0.msb,
              z := cpu.r0 == 0, c := true, v := false }, sp + 8) := by
  unfold ThumbAddExit.tail
  rw [ite_eq_left hsp]
  simp only [Bind.bind, Option.bind, hf, hlr, ite_eq_right hnz, h1]
  rw [ite_eq_left ht]

/-- Both models of the `evm_binop` tail agree on whether the tail succeeds.

`tail` additionally requires an aligned `sp` and two readable save words, which
are exactly the reads `pop {r0, r1}` makes; `route` does not model those reads
because the wrapper's own route proof consumes them separately. -/
theorem tail_route_isSome (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn savedLR : Word)
    (hsp : aligned sp) (hf : mem sp = some fn) (hlr : mem (sp + 4) = some savedLR) :
    (ThumbAddExit.tail cpu sp succLiteral haltLiteral mem).isSome =
      (ThumbBinop.route cpu.r0 succLiteral haltLiteral mem).isSome := by
  unfold ThumbAddExit.tail ThumbBinop.route
  rw [ite_eq_left hsp]
  simp only [Bind.bind, Option.bind, hf, hlr]
  by_cases hz : cpu.r0 = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
    cases h1 : mem succLiteral with
    | none => simp
    | some slot =>
      simp only [Bind.bind, Option.bind]
      by_cases ha : aligned slot
      · rw [ite_eq_left ha, ite_eq_left ha]
        cases h2 : mem slot with
        | none => simp
        | some t =>
          simp only [Bind.bind, Option.bind]
          by_cases ht : t.getLsbD 0 = true
          · rw [ite_eq_left ht, ite_eq_left ht]; rfl
          · rw [ite_eq_right ht, ite_eq_right ht]; rfl
      · rw [ite_eq_right ha, ite_eq_right ha]
        rfl
  · rw [ite_eq_right hz, ite_eq_right hz]
    cases h1 : mem haltLiteral with
    | none => simp
    | some t =>
      simp only [Bind.bind, Option.bind]
      by_cases ht : t.getLsbD 0 = true
      · rw [ite_eq_left ht, ite_eq_left ht]; rfl
      · rw [ite_eq_right ht, ite_eq_right ht]; rfl

/-- On the success branch both models transfer control to the same masked
continuation address. -/
theorem tail_route_continue (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn savedLR target : Word)
    (hsp : aligned sp) (hf : mem sp = some fn) (hlr : mem (sp + 4) = some savedLR)
    (hc : ThumbBinop.route cpu.r0 succLiteral haltLiteral mem =
      some (.continue target)) :
    ∃ s, ThumbAddExit.tail cpu sp succLiteral haltLiteral mem = some (s, sp + 8) ∧
      s.pc = target := by
  unfold ThumbBinop.route at hc
  by_cases hz : cpu.r0 = 0
  · rw [ite_eq_left hz] at hc
    cases h1 : mem succLiteral with
    | none => rw [h1] at hc; simp at hc
    | some slot =>
      simp only [h1, Bind.bind, Option.bind] at hc
      by_cases ha : aligned slot
      · rw [ite_eq_left ha] at hc
        cases h2 : mem slot with
        | none => rw [h2] at hc; simp at hc
        | some t =>
          simp only [h2, Option.bind] at hc
          by_cases ht : t.getLsbD 0 = true
          · rw [ite_eq_left ht] at hc
            simp only [Option.some.injEq, ThumbBinop.Routed.continue.injEq] at hc
            refine ⟨_, tail_success_value cpu sp succLiteral haltLiteral mem fn savedLR
              slot t hsp hf hlr hz h1 ha h2 ht, ?_⟩
            rw [hc]
          · rw [ite_eq_right ht] at hc; simp at hc
      · rw [ite_eq_right ha] at hc; simp at hc
  · rw [ite_eq_right hz] at hc
    cases h1 : mem haltLiteral with
    | none => rw [h1] at hc; simp at hc
    | some t =>
      simp only [h1, Bind.bind, Option.bind] at hc
      by_cases ht : t.getLsbD 0 = true
      · rw [ite_eq_left ht] at hc
        simp [ThumbBinop.Routed.halt, ThumbBinop.Routed.continue] at hc
      · rw [ite_eq_right ht] at hc; simp at hc

/-- On the error branch both models reach the halt entry with the same masked
return address. -/
theorem tail_route_halt (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn savedLR : Word) (status : Word)
    (hsp : aligned sp) (hf : mem sp = some fn) (hlr : mem (sp + 4) = some savedLR)
    (hc : ThumbBinop.route cpu.r0 succLiteral haltLiteral mem = some (.halt status)) :
    ∃ s, ThumbAddExit.tail cpu sp succLiteral haltLiteral mem = some (s, sp + 8) ∧
      ∃ target, mem haltLiteral = some target ∧ s.pc = target &&& 0xfffffffe := by
  unfold ThumbBinop.route at hc
  by_cases hz : cpu.r0 = 0
  · rw [ite_eq_left hz] at hc
    cases h1 : mem succLiteral with
    | none => rw [h1] at hc; simp at hc
    | some slot =>
      simp only [h1, Bind.bind, Option.bind] at hc
      by_cases ha : aligned slot
      · rw [ite_eq_left ha] at hc
        cases h2 : mem slot with
        | none => rw [h2] at hc; simp at hc
        | some t =>
          simp only [h2, Option.bind] at hc
          by_cases ht : t.getLsbD 0 = true
          · rw [ite_eq_left ht] at hc
            simp [ThumbBinop.Routed.halt, ThumbBinop.Routed.continue] at hc
          · rw [ite_eq_right ht] at hc; simp at hc
      · rw [ite_eq_right ha] at hc; simp at hc
  · rw [ite_eq_right hz] at hc
    cases h1 : mem haltLiteral with
    | none => rw [h1] at hc; simp at hc
    | some t =>
      simp only [h1, Bind.bind, Option.bind] at hc
      by_cases ht : t.getLsbD 0 = true
      · rw [ite_eq_left ht] at hc
        refine ⟨_, tail_error_value cpu sp succLiteral haltLiteral mem fn savedLR
          t hsp hf hlr hz h1 ht, t, rfl, rfl⟩
      · rw [ite_eq_right ht] at hc; simp at hc

end PicoEvm.ThumbBinopTail