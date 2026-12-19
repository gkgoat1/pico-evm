module

public import EvmRef.Verification.ThumbPushWord

/-!
# The `evm_binop` wrapper

`evm_binop` at `evm.S:800` is the shared wrapper for two-operand handlers. It
saves the arithmetic function pointer and the return address, pops two operands,
calls the function on the scratch area, pushes the result, and then routes the
status: zero goes to `evm_succ`, nonzero to `evm_halt`.

The ADD and MUL projections currently start after the entry `push {r0, lr}` and
stop before the status routing. This module closes both ends so a handler proof
can be placed inside the wrapper.

```asm
evm_binop:
    push {r0, lr}      @ save fn and LR
    bl pop2
    cmp r0, #0
    bne 1f             @ pop failed: keep status
    ldr r3, [sp]
    ldr r0, [r4, #48]
    mov r1, r0
    mov r2, r0
    adds r2, #32
    blx r3
    ldr r0, [r4, #48]
    bl push_word
    cmp r0, #0
    bne 1f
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

Scope: the entry saves and the status routing. The pops, the arithmetic call,
and the `push_word` call are modeled elsewhere; this module supplies the frame
they sit in and the routing that follows them.
-/

@[expose] public section

namespace PicoEvm.ThumbBinop

open ThumbReturn (Word aligned)
open ThumbByteLoop (Memory)

/-- Frame offset the wrapper uses for the operand scratch pointer, from
`ldr r0, [r4, #48]`. -/
def scratchOff : Word := 48

/-- `push {r0, lr}` leaves SP 8 bytes below the handler entry and writes both
words at the new SP: the arithmetic function pointer and the return address. -/
def entrySave (mem : Memory) (handlerSp fn lr : Word) : Memory × Word :=
  let sp := handlerSp - 8
  (ThumbMemory.storeWord (ThumbMemory.storeWord mem sp.toNat fn) (sp.toNat + 4) lr, sp)

/-- After the entry save, both words are readable at the wrapper SP from byte
memory. -/
theorem entrySave_fn (mem : Memory) (handlerSp fn lr : Word) :
    ThumbMemory.load (entrySave mem handlerSp fn lr).1
        ((handlerSp - 8).toNat) = fn := by
  dsimp only [entrySave]
  rw [ThumbMemory.load_storeWord_outside _ _ _ _ (by omega)]
  exact ThumbMemory.load_store_same _ _ _

/-- The saved return address sits at the wrapper SP plus four. -/
theorem entrySave_lr (mem : Memory) (handlerSp fn lr : Word) :
    ThumbMemory.load (entrySave mem handlerSp fn lr).1
        ((handlerSp - 8).toNat + 4) = lr := by
  dsimp only [entrySave]
  exact ThumbMemory.load_store_same _ _ _

/-- `pop {r0, r1}` reads the two saved words at SP and returns SP + 8. -/
structure Popped where
  r0 : Word
  r1 : Word
  sp : Word

/-- `pop {r0, r1}` from word memory. -/
def popPair (mem : ThumbReturn.Memory) (sp : Word) : Option Popped := do
  let a ← mem sp
  let b ← mem (sp + 4)
  some ⟨a, b, sp + 8⟩

/-- `pop {r0, r1}` recovers exactly the two saved words. -/
theorem popPair_saved (mem : ThumbReturn.Memory) (sp fn lr : Word)
    (ha : mem sp = some fn) (hb : mem (sp + 4) = some lr) :
    popPair mem sp = some ⟨fn, lr, sp + 8⟩ := by
  dsimp only [popPair]
  rw [ha]
  simp only [Bind.bind, Option.bind, hb]

/-- The operand scratch pointer the wrapper passes to the arithmetic function.
The firmware reads it once into `r0` and derives both operand addresses from
that same value, so the operands are 32 bytes apart. -/
def operandAddresses (mem : Memory) (frame : Word) : Nat × Nat :=
  let base := (ThumbMemory.load mem (frame + scratchOff).toNat).toNat
  (base, base + 32)

/-- Both operand addresses come from one frame read, so they differ by exactly
32. -/
theorem operandAddresses_eq (mem : Memory) (frame : Word) (base : Word)
    (hb : ThumbMemory.load mem (frame + scratchOff).toNat = base) :
    (operandAddresses mem frame).1 = base.toNat ∧
      (operandAddresses mem frame).2 = base.toNat + 32 := by
  dsimp only [operandAddresses]
  rw [hb]
  exact ⟨rfl, rfl⟩

/-- The wrapper's status routing. -/
inductive Routed
  | continue (target : Word)
  | halt (status : Word)

/-- The tail of `evm_binop` from `pop {r0, r1}` onward. A zero status follows
`evm_succ` through its literal slot; a nonzero status is preserved and routed to
the halt entry. -/
def route (status : Word) (succLiteral : Word) (haltLiteral : Word)
    (mem : ThumbReturn.Memory) : Option Routed := do
  if status = 0 then
    let slot ← mem succLiteral
    if aligned slot then
      let target ← mem slot
      if target.getLsbD 0 then
        some (.continue (target &&& 0xfffffffe))
      else none
    else none
  else
    let target ← mem haltLiteral
    if target.getLsbD 0 then some (.halt status) else none

/-- A nonzero status is preserved exactly and the continuation slot is not
consulted. -/
theorem route_error (status : Word) (succLiteral : Word) (mem : ThumbReturn.Memory)
    (hstatus : status ≠ 0) (haltLiteral : Word) :
    route status succLiteral haltLiteral mem =
      (match mem haltLiteral with
       | some target => if target.getLsbD 0 then some (.halt status) else none
       | none => none) := by
  dsimp only [route]
  rw [ite_eq_right hstatus]
  cases mem haltLiteral <;> rfl

/-- A tagged halt entry routes a nonzero status to the halt handler. -/
theorem route_error_halt (status target : Word) (succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (hstatus : status ≠ 0)
    (hentry : mem haltLiteral = some target) (htag : target.getLsbD 0 = true) :
    route status succLiteral haltLiteral mem = some (.halt status) := by
  rw [route_error status succLiteral mem hstatus haltLiteral, hentry]
  simp only [htag, ite_true]

/-- The success path needs a readable, aligned continuation slot whose entry is
a tagged address. -/
theorem route_success (succLiteral slot target : Word) (mem : ThumbReturn.Memory)
    (haltLiteral : Word) (hslot : mem succLiteral = some slot)
    (ha : aligned slot) (hentry : mem slot = some target)
    (htag : target.getLsbD 0 = true) :
    route 0 succLiteral haltLiteral mem = some (.continue (target &&& 0xfffffffe)) := by
  dsimp only [route]
  rw [ite_eq_left rfl]
  simp only [Bind.bind, Option.bind, hslot, hentry, htag, ite_true]
  rw [ite_eq_left ha]

/-- A success status whose continuation entry is untagged does not route
anywhere, so the wrapper cannot continue. -/
theorem route_success_untagged (succLiteral slot target : Word) (mem : ThumbReturn.Memory)
    (haltLiteral : Word) (hslot : mem succLiteral = some slot)
    (ha : aligned slot) (hentry : mem slot = some target)
    (htag : target.getLsbD 0 = false) :
    route 0 succLiteral haltLiteral mem = none := by
  dsimp only [route]
  rw [ite_eq_left rfl]
  simp only [Bind.bind, Option.bind, hslot, hentry, htag, Bool.false_eq_true, ite_false]
  rw [ite_eq_left ha]

end PicoEvm.ThumbBinop