module

public import EvmRef.Verification.ThumbStop

@[expose] public section

namespace PicoEvm.ThumbReturn

abbrev Word := BitVec 32
abbrev Memory := Word → Option Word

/-- Word-aligned, little-endian memory projection. A writable cell is an
explicit precondition; no other cell changes on a store. -/
def writeWord (mem : Memory) (addr value : Word) : Memory :=
  fun a => if a = addr then some value else mem a

abbrev aligned (addr : Word) : Prop := addr.toNat % 4 = 0

structure Saved where
  r4 : Word
  r5 : Word
  r6 : Word
  r7 : Word
  lr : Word

/-- Saved slots after `push {r4-r7, lr}` and four padding bytes from `PRO`. -/
def stackMatch (mem : Memory) (sp : Word) (saved : Saved) : Prop :=
  mem (sp + 4) = some saved.r4 ∧ mem (sp + 8) = some saved.r5 ∧
  mem (sp + 12) = some saved.r6 ∧ mem (sp + 16) = some saved.r7 ∧
  mem (sp + 20) = some saved.lr

structure Returned where
  status : Word
  pc : Word
  sp : Word
  r4 : Word
  r5 : Word
  r6 : Word
  r7 : Word
  memory : Memory

/-- `evm_halt`: `str r0,[r4,#80]; add sp,#4; pop {r4-r7,pc}`.
Models successful aligned thread-mode access with no exceptions or interleaving.
`none` rejects missing memory, unaligned access or a non-Thumb return. -/
def haltReturn (cpu : ThumbStop.State) (frame sp : Word) (mem : Memory) : Option Returned :=
  let addr := frame + 80
  if aligned addr ∧ aligned sp then do
    let _ ← mem addr
    let mem := writeWord mem addr cpu.r0
    let base := sp + 4
    let r4 ← mem base
    let r5 ← mem (base + 4)
    let r6 ← mem (base + 8)
    let r7 ← mem (base + 12)
    let lr ← mem (base + 16)
    if lr.getLsbD 0 then
      some {
        status := cpu.r0
        pc := lr &&& 0xfffffffe
        sp := base + 20
        r4 := r4
        r5 := r5
        r6 := r6
        r7 := r7
        memory := mem }
    else none
  else none

/-- The local ABI return lemma. It assumes the saved-frame layout, and does
not claim that dispatch or a suspended resume establishes it. -/
theorem haltReturn_correct (cpu : ThumbStop.State) (frame sp : Word) (mem : Memory)
    (saved : Saved) (old : Word) (hwrite : mem (frame + 80) = some old)
    (ha : aligned (frame + 80) ∧ aligned sp) (hs : stackMatch mem sp saved)
    (hne : ∀ offset ∈ ([4, 8, 12, 16, 20] : List Word), sp + offset ≠ frame + 80)
    (hthumb : saved.lr.getLsbD 0 = true) :
    haltReturn cpu frame sp mem = some {
      status := cpu.r0
      pc := saved.lr &&& 0xfffffffe
      sp := sp + 24
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := writeWord mem (frame + 80) cpu.r0 } := by
  obtain ⟨h4, h5, h6, h7, hlr⟩ := hs
  have n0 := hne 4 (by simp)
  have n1 := hne 8 (by simp)
  have n2 := hne 12 (by simp)
  have n3 := hne 16 (by simp)
  have n4 := hne 20 (by simp)
  unfold haltReturn
  erw [ite_eq_left ha]
  simp only [Bind.bind, Option.bind, BitVec.add_assoc]
  erw [hwrite]
  simp only [show (4 + 4 : Word) = 8 by decide, show (4 + 8 : Word) = 12 by decide,
    show (4 + 12 : Word) = 16 by decide, show (4 + 16 : Word) = 20 by decide,
    show (4 + 20 : Word) = 24 by decide, writeWord,
    ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3,
    ite_eq_right n4, h4, h5, h6, h7, hlr, hthumb, ite_eq_left]

/-- Taken path of the byte-mode `LDR; CMP; BHS` at `evm_loop`, followed
by `evm_implicit_stop` and `evm_halt`. Only the return state is observable
here; the nonterminal path and intermediate flags are not modeled. -/
def byteEofReturn (cpu : ThumbStop.State) (frame sp bytePC : Word) (mem : Memory) :
    Option Returned := do
  if aligned (frame + 4) then
    let len ← mem (frame + 4)
    if len.toNat ≤ bytePC.toNat then
      haltReturn {cpu with r0 := 0} frame sp mem
    else none
  else none

theorem byteEofReturn_eq (cpu : ThumbStop.State) (frame sp bytePC len : Word) (mem : Memory)
    (ha : aligned (frame + 4)) (hread : mem (frame + 4) = some len)
    (hpc : len.toNat ≤ bytePC.toNat) :
    byteEofReturn cpu frame sp bytePC mem = haltReturn {cpu with r0 := 0} frame sp mem := by
  unfold byteEofReturn
  erw [ite_eq_left ha]
  simp only [Bind.bind, Option.bind]
  erw [hread]
  exact ite_eq_left hpc

end PicoEvm.ThumbReturn
