module

public import EvmRef.Verification.ThumbAddMemory

/-!
# The native `push_word` helper

`push_word` at `evm.S:119` is a leaf `PRO`/`EPI` function shared by the ADD and
MUL handlers. It reads the height, capacity, and base words from the saved
interpreter frame, checks capacity, copies 32 bytes from `r0` into the slot at
`base + (height << 5)`, and increments the stored height. On a full stack it
returns status 4 without touching memory.

This module states the helper's effect contract and proves it is the same
contract the ordered ADD and MUL handlers already use
(`ThumbAddMemory.pushFromFrame`), so both handlers discharge one seam.

Scope: byte-memory effects at the frame. The callee's own `PRO`/`EPI` saves,
the `bx lr` transfer, and instruction-level decoding are separate.
-/

@[expose] public section

namespace PicoEvm.ThumbPushWord

open ThumbReturn (Word)
open ThumbByteLoop (Memory)

/-- Frame offsets used by `push_word`, matching `ldr r0,[r6,#36]`,
`ldr r1,[r6,#32]`, and `ldr r1,[r6,#28]`. -/
def heightOff : Word := 36
def capOff : Word := 32
def baseOff : Word := 28

/-- The helper's result: the status left in `r0`, the helper's copy of the
entry height, and the byte memory afterwards. -/
structure Result where
  status : Word
  height : Word
  mem : Memory

/-- The height write `push_word` performs after the copy. -/
def saveWord (r : Result) (addr : Nat) : Result :=
  {r with mem := ThumbMemory.storeWord r.mem addr r.height}

/-- `push_word` over byte memory, with the frame words read by direct lookup.
`src` is the caller's `r0` word address; `evm_memcpy` copies exactly 32 bytes
from it into the slot. -/
def pushWord (mem : Memory) (frame : Word) (src : Nat) : Option Result :=
  let height := ThumbMemory.load mem (frame + heightOff).toNat
  let cap := ThumbMemory.load mem (frame + capOff).toNat
  if cap ≤ height then some ⟨4, height, mem⟩ else
    let base := ThumbMemory.load mem (frame + baseOff).toNat
    let dst := (ThumbPush.slotAddress base height).toNat
    let after := ThumbByteLoop.copy mem dst src 32
    some (saveWord ⟨0, height + 1, after⟩ (frame + heightOff).toNat)

/-- The same helper reached through `wordView`, which is how the ordered
handlers read their frame. -/
def pushWordView (mem : Memory) (readable : Word → Bool) (frame : Word) (src : Word) :
    Option ThumbPop.Outcome := do
  let height ← ThumbMemory.wordView mem readable (frame + heightOff)
  let cap ← ThumbMemory.wordView mem readable (frame + capOff)
  if cap ≤ height then pure ⟨4, height, mem⟩ else
    let base ← ThumbMemory.wordView mem readable (frame + baseOff)
    let dst := (ThumbPush.slotAddress base height).toNat
    let after := ThumbByteLoop.copy mem dst src.toNat 32
    let height' ← ThumbMemory.wordView after readable (frame + heightOff)
    pure (ThumbAddMemory.saveHeight ⟨0, height' + 1, after⟩ (frame + heightOff).toNat)

/-- The view form is exactly the helper the ordered ADD and MUL handlers
already call, so one proven contract serves both. -/
theorem pushWordView_eq_pushFromFrame (mem : Memory) (readable : Word → Bool)
    (frame src : Word) :
    pushWordView mem readable frame src = ThumbAddMemory.pushFromFrame mem readable frame src := by
  dsimp only [pushWordView, ThumbAddMemory.pushFromFrame, heightOff, capOff, baseOff]

/-- `push_word` decides on the height and capacity words it names, before any
write. -/
theorem pushWord_reads (mem : Memory) (frame : Word) (src : Nat) (height cap : Word)
    (hh : ThumbMemory.load mem (frame + heightOff).toNat = height)
    (hc : ThumbMemory.load mem (frame + capOff).toNat = cap) :
    pushWord mem frame src =
      if cap ≤ height then some ⟨4, height, mem⟩ else
        some (saveWord ⟨0, height + 1, ThumbByteLoop.copy mem
          (ThumbPush.slotAddress (ThumbMemory.load mem (frame + baseOff).toNat) height).toNat
          src 32⟩ (frame + heightOff).toNat) := by
  dsimp only [pushWord]
  rw [hh, hc]

/-- A full stack leaves memory untouched and reports status 4. -/
theorem pushWord_full (mem : Memory) (frame : Word) (src : Nat) (height cap : Word)
    (hh : ThumbMemory.load mem (frame + heightOff).toNat = height)
    (hc : ThumbMemory.load mem (frame + capOff).toNat = cap)
    (hfull : cap ≤ height) :
    pushWord mem frame src = some ⟨4, height, mem⟩ := by
  rw [pushWord_reads mem frame src height cap hh hc, ite_eq_left hfull]

/-- With room for one more word, the helper copies the source bytes into the
slot at `base + 32*height` and stores the incremented height. -/
theorem pushWord_success (mem : Memory) (frame : Word) (src : Nat) (height cap base : Word)
    (hh : ThumbMemory.load mem (frame + heightOff).toNat = height)
    (hc : ThumbMemory.load mem (frame + capOff).toNat = cap)
    (hb : ThumbMemory.load mem (frame + baseOff).toNat = base)
    (hroom : ¬ cap ≤ height) :
    pushWord mem frame src = some (saveWord ⟨0, height + 1,
      ThumbByteLoop.copy mem (ThumbPush.slotAddress base height).toNat src 32⟩
      (frame + heightOff).toNat) := by
  rw [pushWord_reads mem frame src height cap hh hc, ite_eq_right hroom, hb]

/-- On success the helper leaves the source bytes in the slot the stack
relation expects, provided the slot and the source do not overlap. -/
theorem pushWord_copies_at (mem : Memory) (frame : Word) (src : Nat) (height cap base : Word)
    (hh : ThumbMemory.load mem (frame + heightOff).toNat = height)
    (hc : ThumbMemory.load mem (frame + capOff).toNat = cap)
    (hb : ThumbMemory.load mem (frame + baseOff).toNat = base)
    (hroom : ¬ cap ≤ height)
    (hsep : (ThumbPush.slotAddress base height).toNat + 32 ≤ src ∨
      src + 32 ≤ (ThumbPush.slotAddress base height).toNat)
    (hheight : (ThumbPush.slotAddress base height).toNat + 32 ≤ (frame + heightOff).toNat ∨
      (frame + heightOff).toNat + 4 ≤ (ThumbPush.slotAddress base height).toNat)
    (i : Nat) (hi : i < 32) :
    ∃ r, pushWord mem frame src = some r ∧
      r.mem ((ThumbPush.slotAddress base height).toNat + i) = mem (src + i) := by
  refine ⟨_, pushWord_success mem frame src height cap base hh hc hb hroom, ?_⟩
  dsimp only [saveWord]
  rw [ThumbMemory.storeWord_outside _ _ _ _ (by rcases hheight with h | h <;> omega)]
  rw [ThumbByteLoop.copy_at _ _ _ _ _ hsep]
  rw [ite_eq_left ⟨by omega, by omega⟩]
  congr 1
  omega

/-- The increment is visible at the height word after the helper runs. -/
theorem pushWord_height (mem : Memory) (frame : Word) (src : Nat) (height cap base : Word)
    (hh : ThumbMemory.load mem (frame + heightOff).toNat = height)
    (hc : ThumbMemory.load mem (frame + capOff).toNat = cap)
    (hb : ThumbMemory.load mem (frame + baseOff).toNat = base)
    (hroom : ¬ cap ≤ height) :
    (pushWord mem frame src).map (fun r => r.height) = some (height + 1) := by
  rw [pushWord_success mem frame src height cap base hh hc hb hroom]
  rfl

end PicoEvm.ThumbPushWord