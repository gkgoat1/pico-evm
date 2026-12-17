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

/-- `PRO` saves the five registers in architectural register order, then
reserves one padding word without writing it. Stores assume writable memory. -/
def prologue (sp : Word) (mem : Memory) (saved : Saved) : Word × Memory :=
  let padded := sp - 24
  let mem := writeWord mem (padded + 4) saved.r4
  let mem := writeWord mem (padded + 8) saved.r5
  let mem := writeWord mem (padded + 12) saved.r6
  let mem := writeWord mem (padded + 16) saved.r7
  let mem := writeWord mem (padded + 20) saved.lr
  (padded, mem)

/-- Relate the projected addresses to the actual pre-decrement by 20 for
`PUSH`, followed by the four-byte SP subtraction. -/
theorem prologue_addresses (sp i : Word) :
    sp - 20 - 4 = sp - 24 ∧ (sp - 24) + (4 + i) = (sp - 20) + i := by
  have he : sp - 20 - 4 = sp - 24 := by rw [BitVec.sub_sub]; rfl
  refine ⟨he, ?_⟩
  rw [← he, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The prologue establishes the saved-slot relation and only writes those
five slots. The padding word remains untouched. -/
theorem prologue_correct (sp : Word) (mem : Memory) (saved : Saved) :
    let p := prologue sp mem saved
    p.1 = sp - 24 ∧ stackMatch p.2 p.1 saved ∧
      (∀ addr, (∀ i ∈ ([4, 8, 12, 16, 20] : List Word), addr ≠ p.1 + i) →
        p.2 addr = mem addr) := by
  dsimp only [prologue]
  refine ⟨rfl, ?_, ?_⟩
  · simp (disch := decide) only [stackMatch, writeWord, BitVec.add_right_inj, ite_eq_left,
      ite_eq_right, true_and]
  · intro addr hn
    simp only [writeWord, ite_eq_right (hn 4 (by simp)), ite_eq_right (hn 8 (by simp)),
      ite_eq_right (hn 12 (by simp)), ite_eq_right (hn 16 (by simp)),
      ite_eq_right (hn 20 (by simp))]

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

/-- The halt path restores the caller's registers and stack pointer when
intervening work preserves `PRO`'s saved words. The status write must not
alias the save area. -/
theorem prologue_halt_restores (cpu : ThumbStop.State) (frame sp : Word)
    (before after : Memory) (saved : Saved) (old : Word)
    (hpreserve : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word),
      after ((prologue sp before saved).1 + i) = (prologue sp before saved).2 ((prologue sp before saved).1 + i))
    (hwrite : after (frame + 80) = some old)
    (ha : aligned (frame + 80) ∧ aligned (prologue sp before saved).1)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word), (prologue sp before saved).1 + i ≠ frame + 80)
    (hthumb : saved.lr.getLsbD 0 = true) :
    haltReturn cpu frame (prologue sp before saved).1 after = some {
      status := cpu.r0
      pc := saved.lr &&& 0xfffffffe
      sp := sp
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := writeWord after (frame + 80) cpu.r0 } := by
  obtain ⟨hsp, hs, _⟩ := prologue_correct sp before saved
  have hs' : stackMatch after (prologue sp before saved).1 saved := by
    unfold stackMatch at hs ⊢
    rwa [hpreserve 4 (by simp), hpreserve 8 (by simp), hpreserve 12 (by simp),
      hpreserve 16 (by simp), hpreserve 20 (by simp)]
  rw [haltReturn_correct _ _ _ _ saved old hwrite ha hs' hne hthumb, hsp, BitVec.sub_add_cancel]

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

/-- `DONE` begins with `cmp r0,#0`, removes the handler's padding and saved
LR, and branches through `evm_succ` or to `evm_halt`. The literal addresses
are already resolved. The returned stack pointer is that of the interpreter
frame, not the interpreter's caller. -/
def doneTail (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) (mem : Memory) :
    Option (ThumbStop.State × Word) := do
  if aligned sp then
    let savedLR ← mem (sp + 4)
    let c := {cpu with r1 := savedLR, n := cpu.r0.msb, z := cpu.r0 == 0, c := true, v := false}
    if cpu.r0 = 0 then
      let succSlot ← mem succLiteral
      if aligned succSlot then
        let target ← mem succSlot
        if target.getLsbD 0 then
          some ({c with pc := target &&& 0xfffffffe, r0 := target}, sp + 8)
        else none
      else none
    else
      let target ← mem haltLiteral
      if target.getLsbD 0 then
        some ({c with pc := target &&& 0xfffffffe, r1 := target}, sp + 8)
      else none
  else none

theorem doneTail_success (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) (mem : Memory)
    (savedLR succSlot target : Word) (hz : cpu.r0 = 0)
    (ha : aligned sp) (hs : mem (sp + 4) = some savedLR)
    (hlit : mem succLiteral = some succSlot) (haSlot : aligned succSlot)
    (htarget : mem succSlot = some target) (htag : target.getLsbD 0 = true) :
    doneTail cpu sp succLiteral haltLiteral mem = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false }, sp + 8) := by
  unfold doneTail
  erw [ite_eq_left ha]
  simp only [Bind.bind, Option.bind]
  erw [hs]
  simp only [hz, ite_true]
  erw [hlit]
  change (if aligned succSlot then _ else none) = _
  rw [ite_eq_left haSlot]
  erw [htarget]
  change (if target.getLsbD 0 then _ else none) = _
  rw [ite_eq_left htag]
  rfl

theorem doneTail_error (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) (mem : Memory)
    (savedLR target : Word) (hn : cpu.r0 ≠ 0)
    (ha : aligned sp) (hs : mem (sp + 4) = some savedLR)
    (hlit : mem haltLiteral = some target) (htag : target.getLsbD 0 = true) :
    doneTail cpu sp succLiteral haltLiteral mem = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r1 := target
        n := cpu.r0.msb
        z := false
        c := true
        v := false }, sp + 8) := by
  unfold doneTail
  erw [ite_eq_left ha]
  simp only [Bind.bind, Option.bind]
  erw [hs]
  change (if cpu.r0 = 0 then _ else _) = _
  rw [ite_eq_right hn]
  erw [hlit]
  change (if target.getLsbD 0 then _ else none) = _
  rw [ite_eq_left htag]
  simp only [beq_eq_false_iff_ne.mpr hn]

theorem doneTail_untagged_error (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : Memory) (savedLR target : Word) (hn : cpu.r0 ≠ 0)
    (ha : aligned sp) (hs : mem (sp + 4) = some savedLR)
    (hlit : mem haltLiteral = some target) (htag : target.getLsbD 0 = false) :
    doneTail cpu sp succLiteral haltLiteral mem = none := by
  unfold doneTail
  erw [ite_eq_left ha]
  simp only [Bind.bind, Option.bind]
  erw [hs]
  change (if cpu.r0 = 0 then _ else _) = _
  rw [ite_eq_right hn]
  erw [hlit]
  change (if target.getLsbD 0 then _ else none) = _
  rw [ite_eq_right (by simp only [htag, Bool.false_eq_true, not_false_eq_true])]

/-- On a nonzero handler result, `DONE` unwinds its save area and enters
`evm_halt`, which returns the same status through the interpreter frame.
The resolved tagged target must be the address of `evm_halt`. -/
theorem doneTail_halt_returns (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral halt : Word)
    (mem : Memory) (saved : Saved) (savedLR old : Word) (hn : cpu.r0 ≠ 0)
    (hsp : aligned sp) (hpop : mem (sp + 4) = some savedLR)
    (hlit : mem haltLiteral = some halt) (htag : halt.getLsbD 0 = true)
    (hwrite : mem (frame + 80) = some old)
    (ha : aligned (frame + 80) ∧ aligned (sp + 8))
    (hs : stackMatch mem (sp + 8) saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word), sp + 8 + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true) :
    (do
      let (c, sp') ← doneTail cpu sp succLiteral haltLiteral mem
      haltReturn c frame sp' mem) = some {
        status := cpu.r0
        pc := saved.lr &&& 0xfffffffe
        sp := sp + 8 + 24
        r4 := saved.r4
        r5 := saved.r5
        r6 := saved.r6
        r7 := saved.r7
        memory := writeWord mem (frame + 80) cpu.r0 } := by
  rw [doneTail_error _ sp succLiteral haltLiteral mem savedLR halt hn hsp hpop hlit htag]
  exact haltReturn_correct _ frame (sp + 8) mem saved old hwrite ha hs hne hreturn

end PicoEvm.ThumbReturn
