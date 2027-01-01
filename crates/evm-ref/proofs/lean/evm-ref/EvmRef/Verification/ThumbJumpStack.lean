import EvmRef.Verification.JumpScan
import EvmRef.Verification.ThumbPop
import EvmRef.Verification.ThumbMemory
import EvmRef.Verification.ThumbDispatch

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

/-- The byte-mode decision with the frame-height stores included. -/
def byteJumpiStackStore (mem : ThumbByteLoop.Memory) (base height : BitVec 32)
    (heightAddr scratch bitmap : Nat) (len next : BitVec 32) : (BitVec 32 × BitVec 32) × ThumbPop.Outcome :=
  let popped := ThumbPop.pop2Store mem base height heightAddr scratch
  let decision := if popped.status = 0 then
    byteJumpi popped.mem (scratch + 32) scratch bitmap len next
    else (popped.status, next)
  (decision, popped)

/-- The frame stores leave the branch decision unchanged when disjoint from
its reads. The final byte memory includes the height store iff a pop succeeded. -/
theorem byteJumpiStackStore_eq (mem : ThumbByteLoop.Memory) (base height : BitVec 32)
    (heightAddr scratch bitmap : Nat) (len next : BitVec 32)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height heightAddr scratch)
    (hsecond : height - 1 ≠ 0 → ThumbPop.PopStoreLayout base (height - 1) heightAddr (scratch + 32))
    (hscratch : heightAddr + 4 ≤ scratch ∨ scratch + 64 ≤ heightAddr)
    (hbitmap : ∀ i < len.toNat, bitmap + i / 8 < heightAddr ∨ heightAddr + 4 ≤ bitmap + i / 8) :
    byteJumpiStackStore mem base height heightAddr scratch bitmap len next =
      let r := byteJumpiStack mem base height scratch bitmap len next
      if height = 0 then r else
        (r.1, {r.2 with mem := ThumbMemory.storeWord r.2.mem heightAddr r.2.height}) := by
  unfold byteJumpiStackStore byteJumpiStack
  rw [ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond]
  by_cases hz : height = 0
  · simp only [hz, ite_true]
  · rw [ite_eq_right hz, ite_eq_right hz]
    dsimp only
    have hbranch := byteJumpi_congr
      (ThumbMemory.storeWord (ThumbPop.pop2 mem base height scratch).mem heightAddr
        (ThumbPop.pop2 mem base height scratch).height)
      (ThumbPop.pop2 mem base height scratch).mem (scratch + 32) scratch bitmap len next
      (fun i hi => ThumbMemory.storeWord_outside _ _ _ _ (by omega))
      (fun i hi => ThumbMemory.storeWord_outside _ _ _ _ (by omega))
      (fun i hi => ThumbMemory.storeWord_outside _ _ _ _ (hbitmap i hi))
    rw [hbranch]

/-- Run the byte-mode body with both the frame-height updates and the target
save. On underflow, keep the memory of the attempted pops. -/
def byteJumpiStackWrites (mem : ThumbByteLoop.Memory) (base height : BitVec 32)
    (heightAddr scratch bitmap : Nat) (len next : BitVec 32) : (BitVec 32 × BitVec 32) × ThumbPop.Outcome :=
  let popped := ThumbPop.pop2Store mem base height heightAddr scratch
  if popped.status = 0 then
    let result := byteJumpiSaveTarget popped.mem (scratch + 32) scratch bitmap len next
    (result.1, {popped with mem := result.2})
  else ((popped.status, next), popped)

/-- The target store composes with the height stores without changing the
certified status or next PC. All bytes written by both models are retained. -/
theorem byteJumpiStackWrites_eq (mem : ThumbByteLoop.Memory) (base height : BitVec 32)
    (heightAddr scratch bitmap : Nat) (len next : BitVec 32)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height heightAddr scratch)
    (hsecond : height - 1 ≠ 0 → ThumbPop.PopStoreLayout base (height - 1) heightAddr (scratch + 32))
    (hscratch : heightAddr + 4 ≤ scratch ∨ scratch + 64 ≤ heightAddr)
    (hbitmap : ∀ i < len.toNat, bitmap + i / 8 < heightAddr ∨ heightAddr + 4 ≤ bitmap + i / 8)
    (htarget : ∀ i < len.toNat, bitmap + i / 8 < scratch + 224 ∨ scratch + 228 ≤ bitmap + i / 8) :
    byteJumpiStackWrites mem base height heightAddr scratch bitmap len next =
      let r := byteJumpiStackStore mem base height heightAddr scratch bitmap len next
      let after := r.2.mem
      let fits := fitU32 after scratch
      ( (byteJumpiStack mem base height scratch bitmap len next).1,
        if r.2.status = 0 ∧ (iszero after (scratch + 32) 32 == 0) = true ∧ fits.1 = true then
          {r.2 with mem := ThumbMemory.storeWord after (scratch + 224) fits.2}
        else r.2 ) := by
  have hdec : (byteJumpiStackStore mem base height heightAddr scratch bitmap len next).1 =
      (byteJumpiStack mem base height scratch bitmap len next).1 := by
    rw [byteJumpiStackStore_eq _ _ _ _ _ _ _ _ hfirst hsecond hscratch hbitmap]
    split <;> rfl
  rw [← hdec]
  unfold byteJumpiStackWrites byteJumpiStackStore
  dsimp only
  generalize ThumbPop.pop2Store mem base height heightAddr scratch = p
  rcases p with ⟨status, remaining, bytes⟩
  dsimp only
  by_cases hp : status = 0
  · rw [ite_eq_left hp, ite_eq_left hp, byteJumpiSaveTarget_eq _ _ _ _ _ _ htarget]
    dsimp only
    by_cases hc : (iszero bytes (scratch + 32) 32 == 0) = true
    · simp only [hp, hc, true_and, ite_true]
      split <;> rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2.1)]
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right (fun h => hp h.1)]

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

/-- Snapshot of the five frame fields used by the byte-mode projection.
The real helper calls read these at different points in the handler. -/
structure JumpiFrame where
  len : BitVec 32
  base : BitVec 32
  height : BitVec 32
  bitmap : BitVec 32
  scratch : BitVec 32

def loadJumpiFrame (mem : ThumbReturn.Memory) (frame : BitVec 32) : Option JumpiFrame := do
  let len ← mem (frame + 4)
  let base ← mem (frame + 28)
  let height ← mem (frame + 36)
  let bitmap ← mem (frame + 40)
  let scratch ← mem (frame + 48)
  pure ⟨len, base, height, bitmap, scratch⟩

/-- Frame correspondence at entry to the projected handler. -/
def JumpiFrame.Matches (f : JumpiFrame) (mem : ThumbReturn.Memory) (frame : BitVec 32) : Prop :=
  mem (frame + 4) = some f.len ∧ mem (frame + 28) = some f.base ∧
    mem (frame + 36) = some f.height ∧ mem (frame + 40) = some f.bitmap ∧
    mem (frame + 48) = some f.scratch

theorem loadJumpiFrame_correct (mem : ThumbReturn.Memory) (frame : BitVec 32) (f : JumpiFrame)
    (h : f.Matches mem frame) : loadJumpiFrame mem frame = some f := by
  obtain ⟨hLen, hBase, hHeight, hBitmap, hScratch⟩ := h
  cases f
  simp only [loadJumpiFrame, hLen, hBase, hHeight, hBitmap, hScratch, Bind.bind,
    Option.bind, Option.pure_def]

/-- Layout conditions for the writes in the loaded-input body. -/
structure JumpiWriteLayout (base height : BitVec 32) (heightAddr scratch bitmap : Nat)
    (len : BitVec 32) : Prop where
  first : height ≠ 0 → ThumbPop.PopStoreLayout base height heightAddr scratch
  second : height - 1 ≠ 0 → ThumbPop.PopStoreLayout base (height - 1) heightAddr (scratch + 32)
  scratchSep : heightAddr + 4 ≤ scratch ∨ scratch + 64 ≤ heightAddr
  heightBitmap : ∀ i < len.toNat, bitmap + i / 8 < heightAddr ∨ heightAddr + 4 ≤ bitmap + i / 8
  targetBitmap : ∀ i < len.toNat, bitmap + i / 8 < scratch + 224 ∨ scratch + 228 ≤ bitmap + i / 8

/-- The frame words and bitmap used by validation survive the operand copies
and height stores. The height word itself is allowed to change. -/
theorem orderedPop_validationInputs (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame : BitVec 32) (f : JumpiFrame) (code : EvmSpec.Code)
    (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 32 < 2^32) (hlen : f.len.toNat = code.size)
    (layout : JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat f.bitmap.toNat f.len)
    (hsep : ∀ addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat)
    (hbitmap : BitmapMatch mem f.bitmap.toNat code)
    (hbits : ∀ i < code.size, f.bitmap.toNat + i / 8 < f.scratch.toNat ∨
      f.scratch.toNat + 64 ≤ f.bitmap.toNat + i / 8) :
    let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
    ThumbPop.pop2FromFrame mem readable frame = some p ∧
      ThumbMemory.wordView p.mem readable (frame + 48) = some f.scratch ∧
      ThumbMemory.wordView p.mem readable (frame + 4) = some f.len ∧
      ThumbMemory.wordView p.mem readable (frame + 40) = some f.bitmap ∧
      BitmapMatch p.mem f.bitmap.toNat code := by
  obtain ⟨hl, hb, hh, hm, hs⟩ := hf
  let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
  have hpop := ThumbPop.pop2FromFrame_eq mem readable frame f.base f.height f.scratch hh (fun _ => hb)
    hs ha hr hfit (by
      intro addr h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have hh := hsep addr (by rcases h with h | h | h <;> simp [h])
      omega)
  have keep (addr value : BitVec 32) (hread : ThumbMemory.wordView mem readable addr = some value)
      (hmem : addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48])
      (hne : addr ≠ frame + 36) : ThumbMemory.wordView p.mem readable addr = some value := by
    have halign : ThumbReturn.aligned addr := by
      by_contra hn
      unfold ThumbMemory.wordView at hread
      rw [ite_eq_right (fun h => hn h.1)] at hread
      contradiction
    have hdiff : addr.toNat ≠ (frame + 36).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    change addr.toNat % 4 = 0 at halign
    have h36 : (frame + 36).toNat % 4 = 0 := ha
    exact (ThumbPop.pop2Store_preserves_word _ _ _ _ _ _ addr layout.first layout.second
      (hsep addr hmem) (by omega)).trans hread
  refine ⟨hpop, keep _ _ hs (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide),
    keep _ _ hl (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide),
    keep _ _ hm (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide), ?_⟩
  intro i hi
  change (p.mem (f.bitmap.toNat + i / 8)).getLsbD (i % 8) = _
  rw [show p.mem (f.bitmap.toNat + i / 8) = mem (f.bitmap.toNat + i / 8) from
    ThumbPop.pop2Store_outside _ _ _ _ _ _ layout.first layout.second (hbits i hi)
      (layout.heightBitmap i (by rwa [hlen]))]
  exact hbitmap i hi

/-- On the taken path, the copied condition selects validation and the copied
fitting destination becomes the saved byte PC. -/
theorem orderedPop_validates (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) (f : JumpiFrame) (code : EvmSpec.Code)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 224 < 2^32) (hlen : f.len.toNat = code.size)
    (hSaveAligned : ThumbReturn.aligned (f.scratch + 224))
    (hSaveReadable : readable (f.scratch + 224) = true)
    (hSaveSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ f.scratch + 224)
    (layout : JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat f.bitmap.toNat f.len)
    (hsep : ∀ addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat)
    (hbitmap : BitmapMatch mem f.bitmap.toNat code)
    (hbits : ∀ i < code.size, f.bitmap.toNat + i / 8 < f.scratch.toNat ∨
      f.scratch.toNat + 64 ≤ f.bitmap.toNat + i / 8)
    (hh : f.height.toNat = pre.length + 2)
    (hStackFit : f.base.toNat + 32 * f.height.toNat < 2^32)
    (hStackSep : f.scratch.toNat + 64 ≤ f.base.toNat ∨
      f.base.toNat + 32 * f.height.toNat ≤ f.scratch.toNat)
    (hstack : ThumbPush.StackMatch mem f.base.toNat ((pre ++ [cond]) ++ [dest]))
    (hcond : cond.val.any (fun b => b != 0#u8) = true)
    (hhigh : (dest.val.take 28).any (fun b => b != 0#u8) = false)
    (hdest : (StopRefinement.targetLow dest).bv.toNat ∈ EvmSpec.Bytecode.validJumpdests code) :
    let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
    let target := (StopRefinement.targetLow dest).bv
    let after := ThumbMemory.storeWord p.mem (f.scratch.toNat + 224) target
    ThumbPop.pop2FromFrame mem readable frame = some p ∧ p.status = 0 ∧ p.height.toNat = pre.length ∧
      ThumbMemory.wordView p.mem readable (frame + 48) = some f.scratch ∧
      iszero p.mem (f.scratch + 32).toNat 32 = 0 ∧
      takeJumpFromFrame p.mem readable frame f.scratch next = some ((0, target), after) ∧
      BitmapMatch after f.bitmap.toNat code := by
  let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
  have h32 : f.scratch.toNat + 32 < 2^32 := by omega
  obtain ⟨hp, hs, hl, hb, hm⟩ := orderedPop_validationInputs mem readable frame f code hf ha hr h32 hlen
    layout hsep hbitmap hbits
  obtain ⟨hstatus, hheight, hd, hc⟩ := ThumbPop.pop2Store_operands mem f.base f.height (frame + 36).toNat
    f.scratch.toNat pre cond dest hh hStackFit hStackSep layout.scratchSep hstack layout.first layout.second
  have haddr : (f.scratch + 32).toNat = f.scratch.toNat + 32 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt h32
  have htaken : iszero p.mem (f.scratch + 32).toNat 32 = 0 := by
    rw [haddr]
    exact beq_iff_eq.mp ((condition_agrees p.mem (f.scratch.toNat + 32) cond hc).trans hcond)
  have hdecoded : fitU32 p.mem f.scratch.toNat = (true, (StopRefinement.targetLow dest).bv) := by
    rw [fitU32_word p.mem f.scratch.toNat dest hd, hhigh]
    rfl
  obtain ⟨hvalid, hbitmapAfter⟩ := takeJumpFromFrame_accepts p.mem readable frame f.scratch next f.len
    f.bitmap (StopRefinement.targetLow dest).bv code hs hl hb hSaveAligned hSaveReadable hSaveSep hfit hlen
    hm (fun i hi => layout.targetBitmap i (by rwa [hlen])) hdecoded hdest
  exact ⟨hp, hstatus, hheight, hs, htaken, hvalid, hbitmapAfter⟩

/-- Use ordered frame-backed pops, and reload the scratch pointer only if
both pops succeed. Code length and bitmap base remain resolved inputs. -/
def byteJumpiWithPopReloads (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame len next : BitVec 32) (bitmap : Nat) : Option ((BitVec 32 × BitVec 32) × ThumbPop.Outcome) := do
  let popped ← ThumbPop.pop2FromFrame mem readable frame
  if popped.status = 0 then
    let scratch ← ThumbMemory.wordView popped.mem readable (frame + 48)
    let result := byteJumpiSaveTarget popped.mem (scratch + 32).toNat scratch.toNat bitmap len next
    pure (result.1, {popped with mem := result.2})
  else pure ((popped.status, next), popped)

/-- With disjoint frame and scratch regions, the ordered pop loads and the
condition-pointer reload refine the resolved-input body, including its writes. -/
theorem byteJumpiWithPopReloads_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) (f : JumpiFrame) (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 32 < 2^32)
    (layout : JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat f.bitmap.toNat f.len)
    (hsep : ∀ addr ∈ [frame + 28, frame + 36, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat) :
    byteJumpiWithPopReloads mem readable frame f.len next f.bitmap.toNat =
      some (byteJumpiStackWrites mem f.base f.height (frame + 36).toNat f.scratch.toNat
        f.bitmap.toNat f.len next) := by
  obtain ⟨_, hb, hh, _, hs⟩ := hf
  rw [byteJumpiWithPopReloads, ThumbPop.pop2FromFrame_eq _ _ _ _ _ _ hh (fun _ => hb) hs ha hr hfit
    (fun addr hm => by have := hsep addr hm; omega)]
  let popped := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
  have hwordSep : (frame + 48).toNat + 4 ≤ (frame + 36).toNat ∨
      (frame + 36).toNat + 4 ≤ (frame + 48).toNat := by
    have h48 : ThumbReturn.aligned (frame + 48) := by
      by_contra h
      unfold ThumbMemory.wordView at hs
      rw [ite_eq_right (fun hh => h hh.1)] at hs
      contradiction
    have hn : (frame + (48 : BitVec 32)).toNat ≠ (frame + (36 : BitVec 32)).toNat := by
      intro h
      have he := BitVec.eq_of_toNat_eq h
      rw [BitVec.add_right_inj] at he
      contradiction
    change (frame + 48).toNat % 4 = 0 at h48
    change (frame + 36).toNat % 4 = 0 at ha
    omega
  have hreload : ThumbMemory.wordView popped.mem readable (frame + 48) = some f.scratch :=
    (ThumbPop.pop2Store_preserves_word _ _ _ _ _ _ _ layout.first layout.second
      (hsep _ (by simp)) hwordSep).trans hs
  have haddr : (f.scratch + 32).toNat = f.scratch.toNat + 32 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hfit
  unfold byteJumpiStackWrites
  change (if popped.status = 0 then _ else _) = some (if popped.status = 0 then _ else _)
  by_cases hp : popped.status = 0
  · rw [ite_eq_left hp, ite_eq_left hp, hreload]
    simp only [Bind.bind, Option.bind, haddr]
    rfl
  · rw [ite_eq_right hp, ite_eq_right hp]
    rfl

/-- Shared ordered frame-backed body. Short-stack and fall-through paths
never invoke the supplied jump helper. -/
private def jumpiOrderedBody (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32)
    (takeJump : ThumbByteLoop.Memory → BitVec 32 →
      Option ((BitVec 32 × BitVec 32) × ThumbByteLoop.Memory)) :
    Option ((BitVec 32 × BitVec 32) × ThumbPop.Outcome) := do
  let popped ← ThumbPop.pop2FromFrame mem readable frame
  if popped.status = 0 then
    let scratch ← ThumbMemory.wordView popped.mem readable (frame + 48)
    if iszero popped.mem (scratch + 32).toNat 32 == 0 then
      let result ← takeJump popped.mem scratch
      some (result.1, {popped with mem := result.2})
    else some ((0, next), popped)
  else some ((popped.status, next), popped)

/-- Ordered byte-mode body specialized to a null map. -/
def byteJumpiOrdered (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) : Option ((BitVec 32 × BitVec 32) × ThumbPop.Outcome) :=
  jumpiOrderedBody mem readable frame next (fun m s => takeJumpFromFrame m readable frame s next)

/-- Ordered body with a resolved jump-map global address. The result's PC
component is r7, which indexes the stream rather than bytecode in threaded mode. -/
def jumpiOrderedWithMap (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot next : BitVec 32) : Option ((BitVec 32 × BitVec 32) × ThumbPop.Outcome) :=
  jumpiOrderedBody mem readable frame next (fun m s => takeJumpWithMap m readable frame mapSlot s next)

/-- On underflow the ordered handler returns the failed pop without reading
its condition or consulting the jump helper. -/
theorem jumpiOrderedWithMap_underflow (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot next : BitVec 32) (popped : ThumbPop.Outcome)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hn : popped.status ≠ 0) :
    jumpiOrderedWithMap mem readable frame mapSlot next = some ((popped.status, next), popped) := by
  unfold jumpiOrderedWithMap jumpiOrderedBody
  rw [hpop]
  change (if popped.status = 0 then _ else _) = _
  rw [ite_eq_right hn]

/-- A zero condition leaves the stream PC at the next word and never
consults the jump map. -/
theorem jumpiOrderedWithMap_fallthrough (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot next scratch : BitVec 32) (popped : ThumbPop.Outcome)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hstatus : popped.status = 0)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (hzero : iszero popped.mem (scratch + 32).toNat 32 ≠ 0) :
    jumpiOrderedWithMap mem readable frame mapSlot next = some ((0, next), popped) := by
  unfold jumpiOrderedWithMap jumpiOrderedBody
  rw [hpop]
  change (if popped.status = 0 then _ else _) = _
  rw [ite_eq_left hstatus, hs]
  simp only [Bind.bind, Option.bind, beq_iff_eq, ite_eq_right hzero]

/-- A nonzero condition passes the post-pop memory and destination scratch
address to the jump helper. A missing helper read propagates as failure. -/
theorem jumpiOrderedWithMap_taken (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot next scratch : BitVec 32) (popped : ThumbPop.Outcome)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hstatus : popped.status = 0)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (hnonzero : iszero popped.mem (scratch + 32).toNat 32 = 0) :
    jumpiOrderedWithMap mem readable frame mapSlot next =
      (takeJumpWithMap popped.mem readable frame mapSlot scratch next).map
        (fun r => (r.1, {popped with mem := r.2})) := by
  unfold jumpiOrderedWithMap jumpiOrderedBody
  rw [hpop]
  change (if popped.status = 0 then _ else _) = _
  rw [ite_eq_left hstatus, hs]
  simp only [Bind.bind, Option.bind, hnonzero, beq_self_eq_true, ite_true]
  cases takeJumpWithMap popped.mem readable frame mapSlot scratch next <;> rfl

/-- After a routed, taken JUMPI and successful NEXT bounds check, the
stream word selects the next handler. The saved byte PC advances separately.
This starts at the NEXT tail, after `DONE` and `evm_ensure_pc`. -/
theorem jumpiOrderedWithMap_next (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (cpu : ThumbStop.State) (frame mapSlot next scratch target map entry tagged : BitVec 32)
    (popped : ThumbPop.Outcome)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hstatus : popped.status = 0)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (htaken : iszero popped.mem (scratch + 32).toNat 32 = 0)
    (hvalid : takeJumpFromFrame popped.mem readable frame scratch next = some ((0, target), after))
    (hmap : ThumbMemory.wordView after readable mapSlot = some map) (hmapNonzero : map ≠ 0)
    (hentry : ThumbMemory.wordView after readable (map + (target <<< 2)) = some entry)
    (hentryNonzero : entry ≠ 0) (hentrySep : entry ≠ frame + 84)
    (ha : ThumbReturn.aligned entry ∧ ThumbReturn.aligned (frame + 84))
    (hr : readable (frame + 84) = true)
    (hstream : ThumbMemory.wordView after readable entry = some tagged)
    (htag : tagged.getLsbD 0 = true) :
    ∃ body, jumpiOrderedWithMap mem readable frame mapSlot next = some ((0, entry), body) ∧
      let view := ThumbMemory.wordView body.mem readable
      view (frame + 84) = some target ∧
      ∃ t, ThumbDispatch.threadedTail target ⟨cpu, frame, entry, view⟩ = some t ∧
        t.cpu.pc = tagged &&& 0xfffffffe ∧ t.streamPC = entry + 4 ∧
        t.mem (frame + 84) = some (target + 1) := by
  let body := {popped with mem := ThumbMemory.storeWord after (frame + 84).toNat target}
  refine ⟨body, ?_, ?_⟩
  · rw [jumpiOrderedWithMap_taken mem readable frame mapSlot next scratch popped hpop hstatus hs htaken,
      takeJumpWithMap_threaded popped.mem after readable frame mapSlot scratch next target map entry
        hmapNonzero hvalid hmap hentry, ite_eq_right hentryNonzero]
    rfl
  · dsimp only
    have hview := ThumbMemory.wordView_storeWord after readable (frame + 84) target ha.2 hr
    have hpc : ThumbMemory.wordView body.mem readable (frame + 84) = some target := by
      change ThumbMemory.wordView (ThumbMemory.storeWord after (frame + 84).toNat target)
        readable (frame + 84) = some target
      rw [hview]
      exact ite_eq_left rfl
    have htagged : ThumbMemory.wordView body.mem readable entry = some tagged := by
      change ThumbMemory.wordView (ThumbMemory.storeWord after (frame + 84).toNat target)
        readable entry = some tagged
      rw [hview]
      exact (ite_eq_right hentrySep).trans hstream
    obtain ⟨t, he, hp, hn, _, hm, _⟩ := ThumbDispatch.threadedTail_correct
      ⟨cpu, frame, entry, ThumbMemory.wordView body.mem readable⟩ target tagged ha htagged hpc htag
    exact ⟨hpc, t, he, hp, hn, hm⟩

/-- Ordered validation sees the same length and bitmap as the resolved-body
projection when the operand, height, and target writes leave those words intact. -/
theorem byteJumpiOrdered_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) (f : JumpiFrame) (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 224 < 2^32)
    (hTargetAlign : ThumbReturn.aligned (f.scratch + 224)) (hTargetRead : readable (f.scratch + 224) = true)
    (hTargetSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ f.scratch + 224)
    (layout : JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat f.bitmap.toNat f.len)
    (hsep : ∀ addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat) :
    byteJumpiOrdered mem readable frame next =
      some (byteJumpiStackWrites mem f.base f.height (frame + 36).toNat f.scratch.toNat
        f.bitmap.toNat f.len next) := by
  have h32 : f.scratch.toNat + 32 < 2^32 := by omega
  have hpopSep : ∀ addr ∈ [frame + 28, frame + 36, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat := by
    intro addr hm
    apply hsep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h <;> simp [h]
  rw [← byteJumpiWithPopReloads_eq mem readable frame next f hf ha hr h32 layout hpopSep]
  obtain ⟨hl, hb, hh, hm, hs⟩ := hf
  have hpop := ThumbPop.pop2FromFrame_eq mem readable frame f.base f.height f.scratch hh (fun _ => hb)
    hs ha hr h32 (fun addr h => by have := hpopSep addr h; omega)
  unfold byteJumpiOrdered jumpiOrderedBody byteJumpiWithPopReloads
  rw [hpop]
  let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
  have keep (addr value : BitVec 32) (hread : ThumbMemory.wordView mem readable addr = some value)
      (hmem : addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48])
      (hne : addr ≠ frame + 36) : ThumbMemory.wordView p.mem readable addr = some value := by
    have hAlign : ThumbReturn.aligned addr := by
      by_contra hn
      unfold ThumbMemory.wordView at hread
      rw [ite_eq_right (fun h => hn h.1)] at hread
      contradiction
    have hDiff : addr.toNat ≠ (frame + 36).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    change addr.toNat % 4 = 0 at hAlign
    have h36 : (frame + 36).toNat % 4 = 0 := ha
    exact (ThumbPop.pop2Store_preserves_word mem f.base f.height (frame + 36).toNat f.scratch.toNat
      readable addr layout.first layout.second (hsep addr hmem) (by omega)).trans hread
  have hScratch := keep _ _ hs (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide)
  have hLen := keep _ _ hl (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide)
  have hBitmap := keep _ _ hm (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide)
  change (if p.status = 0 then _ else _) = (if p.status = 0 then _ else _)
  by_cases hp : p.status = 0
  · rw [ite_eq_left hp, ite_eq_left hp, hScratch]
    simp only [Bind.bind, Option.bind]
    unfold byteJumpiSaveTarget
    dsimp only
    split
    · rw [takeJumpFromFrame_eq p.mem readable frame f.scratch next f.len f.bitmap
        hScratch hLen hBitmap hTargetAlign hTargetRead hTargetSep hfit]
      cases fitU32 p.mem f.scratch.toNat with
      | mk fits target =>
        cases fits
        · rfl
        · simp only [ThumbMemory.load_store_same]
          rfl
    · rfl
  · rw [ite_eq_right hp, ite_eq_right hp]
    rfl

/-- The ordered map-backed handler specializes to byte mode if the operand
copies and height and target stores preserve a readable null map pointer. -/
theorem jumpiOrderedWithMap_byte (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot next : BitVec 32) (f : JumpiFrame)
    (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 224 < 2^32)
    (hTargetAlign : ThumbReturn.aligned (f.scratch + 224)) (hTargetRead : readable (f.scratch + 224) = true)
    (hTargetSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ f.scratch + 224)
    (layout : JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat f.bitmap.toNat f.len)
    (hsep : ∀ addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48, mapSlot],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat)
    (hmap : ThumbMemory.wordView mem readable mapSlot = some 0)
    (hMapHeight : mapSlot ≠ frame + 36) (hMapTarget : mapSlot ≠ f.scratch + 224) :
    jumpiOrderedWithMap mem readable frame mapSlot next = byteJumpiOrdered mem readable frame next := by
  obtain ⟨hl, hb, hh, hm, hs⟩ := hf
  have h32 : f.scratch.toNat + 32 < 2^32 := by omega
  have hpopSep (addr : BitVec 32) (h : addr ∈ [frame + 28, frame + 36, frame + 48]) :
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 32 ≤ addr.toNat := by
    have he := hsep addr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h <;> simp [h])
    omega
  have hpop := ThumbPop.pop2FromFrame_eq mem readable frame f.base f.height f.scratch hh (fun _ => hb)
    hs ha hr h32 hpopSep
  unfold jumpiOrderedWithMap byteJumpiOrdered jumpiOrderedBody
  rw [hpop]
  let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
  have keep (addr value : BitVec 32) (hread : ThumbMemory.wordView mem readable addr = some value)
      (hmem : addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48, mapSlot])
      (hne : addr ≠ frame + 36) : ThumbMemory.wordView p.mem readable addr = some value := by
    have hAlign : ThumbReturn.aligned addr := by
      by_contra hn
      unfold ThumbMemory.wordView at hread
      rw [ite_eq_right (fun h => hn h.1)] at hread
      contradiction
    have hDiff : addr.toNat ≠ (frame + 36).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    change addr.toNat % 4 = 0 at hAlign
    have h36 : (frame + 36).toNat % 4 = 0 := ha
    exact (ThumbPop.pop2Store_preserves_word mem f.base f.height (frame + 36).toNat f.scratch.toNat
      readable addr layout.first layout.second (hsep addr hmem) (by omega)).trans hread
  have hScratch := keep _ _ hs (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide)
  have hLen := keep _ _ hl (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide)
  have hBitmap := keep _ _ hm (by simp) (by rw [ne_eq, BitVec.add_right_inj]; decide)
  change (if p.status = 0 then _ else _) = (if p.status = 0 then _ else _)
  by_cases hp : p.status = 0
  · rw [ite_eq_left hp, ite_eq_left hp, hScratch]
    simp only [Bind.bind, Option.bind]
    rw [takeJumpWithMap_byte p.mem readable frame mapSlot f.scratch next f.len f.bitmap
      hScratch hLen hBitmap hTargetAlign hTargetRead hTargetSep hfit
      (keep _ _ hmap (by simp) hMapHeight) hMapTarget]
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- Run the JUMPI projection from a snapshot read out of the byte memory. -/
def byteJumpiFromFrame (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) : Option ((BitVec 32 × BitVec 32) × ThumbPop.Outcome) := do
  let f ← loadJumpiFrame (ThumbMemory.wordView mem readable) frame
  pure (byteJumpiStack mem f.base f.height f.scratch.toNat f.bitmap.toNat f.len next)

theorem byteJumpiFromFrame_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) (f : JumpiFrame) (h : f.Matches (ThumbMemory.wordView mem readable) frame) :
    byteJumpiFromFrame mem readable frame next =
      some (byteJumpiStack mem f.base f.height f.scratch.toNat f.bitmap.toNat f.len next) := by
  unfold byteJumpiFromFrame
  rw [loadJumpiFrame_correct _ _ f h]
  rfl

/-- With two operands, the snapshot-backed handler preserves the stack
relation and agrees on successful and rejected jumps. -/
theorem byteJumpiFromFrame_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest])
    (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool) (frame next : BitVec 32)
    (f : JumpiFrame) (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (model : EvmSpec.Code) (hlen : f.len.toNat = model.size) (hnext : next.toNat = m.pc.val + 1)
    (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max)
    (hbitmap : BitmapMatch mem f.bitmap.toNat model)
    (hh : f.height.toNat = pre.length + 2)
    (hfit : f.base.toNat + 32 * f.height.toNat < 2^32)
    (hsep : f.scratch.toNat + 64 ≤ f.base.toNat ∨
      f.base.toNat + 32 * f.height.toNat ≤ f.scratch.toNat)
    (hbitmapSep : ∀ i < model.size, f.bitmap.toNat + i / 8 < f.scratch.toNat ∨
      f.scratch.toNat + 64 ≤ f.bitmap.toNat + i / 8)
    (hstack : ThumbPush.StackMatch mem f.base.toNat m.stack.val) :
    ∃ status pc popped m', byteJumpiFromFrame mem readable frame next = some ((status, pc), popped) ∧
      popped.height.toNat = m'.stack.val.length ∧ ThumbPush.StackMatch popped.mem f.base.toNat m'.stack.val ∧
      ((status = 0 ∧ evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = pc.toNat) ∨
       (status = 6 ∧ evm_ref.step m = ok (.Invalid, m') ∧ pc = next ∧ m'.pc = m.pc)) := by
  rw [byteJumpiFromFrame_eq _ _ _ _ f hf]
  have hr := byteJumpiStack_agrees m hrun hpc hop pre cond dest hs mem f.base f.height f.len next
    f.scratch.toNat f.bitmap.toNat model hlen hnext hcode hcap hbitmap hh hfit hsep hbitmapSep hstack
  generalize he : byteJumpiStack mem f.base f.height f.scratch.toNat f.bitmap.toNat f.len next = r at hr ⊢
  rcases r with ⟨⟨status, pc⟩, popped⟩
  obtain ⟨m', hp, hm, hout⟩ := hr
  exact ⟨status, pc, popped, m', rfl, hp, hm, hout⟩

/-- A missing scratch-pointer read prevents construction of the snapshot. -/
theorem loadJumpiFrame_missing_scratch (mem : ThumbReturn.Memory) (frame : BitVec 32)
    (h : mem (frame + 48) = none) : loadJumpiFrame mem frame = none := by
  unfold loadJumpiFrame
  simp only [h, Bind.bind, Option.bind]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Short-stack behavior with the pre-pop height read from the real frame offsets. -/
theorem byteJumpiFromFrame_underflow (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (hs : m.stack.val.length < 2) (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame next : BitVec 32) (f : JumpiFrame) (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (hh : f.height.toNat = m.stack.val.length) :
    ∃ popped m', byteJumpiFromFrame mem readable frame next = some ((3, next), popped) ∧
      popped.height = 0 ∧ evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧ m'.pc = m.pc := by
  rw [byteJumpiFromFrame_eq _ _ _ _ f hf]
  have hr := byteJumpiStack_underflow m hrun hpc hop hs mem f.base f.height f.len next
    f.scratch.toNat f.bitmap.toNat hh
  generalize he : byteJumpiStack mem f.base f.height f.scratch.toNat f.bitmap.toNat f.len next = r at hr ⊢
  rcases r with ⟨⟨status, pc⟩, popped⟩
  obtain ⟨rfl, rfl, hp, m', hm, hStack, hPC⟩ := hr
  exact ⟨popped, m', rfl, hp, hm, hStack, hPC⟩

/-- The endpoint of the projected handler, including the shared `DONE` tail. -/
inductive JumpiExit where
  | resume (cpu : ThumbStop.State) (sp r7 : BitVec 32)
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

/-- Start at a successful map-backed handler body. Preserve its r7 as the
stream PC while DONE unwinds the handler and selects the NEXT continuation.
Nonzero status and paged execution are outside this success projection. -/
def resumeThreadedJumpi (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (cpu : ThumbStop.State) (frame mapSlot next sp succLiteral haltLiteral nextTag counter paged : BitVec 32) :
    Option (BitVec 32 × ThumbDispatch.NextOutcome) := do
  let (decision, body) ← jumpiOrderedWithMap mem readable frame mapSlot next
  if decision.1 ≠ 0 then none else
    let view := ThumbMemory.wordView body.mem readable
    match ← finishJumpi decision cpu sp frame succLiteral haltLiteral view with
    | .halt _ => none
    | .resume c sp' stream =>
      if c.pc = nextTag &&& 0xfffffffe then
        (ThumbDispatch.nonpagedNext counter paged ⟨c, frame, stream, view⟩).map (fun r => (sp', r))
      else none

/-- The resolved NEXT continuation receives the post-body memory and stream
PC, with the handler's eight-byte save area removed. -/
theorem resumeThreadedJumpi_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (cpu : ThumbStop.State) (frame mapSlot next sp succLiteral haltLiteral nextTag counter paged : BitVec 32)
    (entry savedLR succSlot : BitVec 32) (body : ThumbPop.Outcome)
    (hbody : jumpiOrderedWithMap mem readable frame mapSlot next = some ((0, entry), body))
    (ha : ThumbReturn.aligned sp)
    (hs : ThumbMemory.wordView body.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView body.mem readable succLiteral = some succSlot)
    (haSlot : ThumbReturn.aligned succSlot)
    (htarget : ThumbMemory.wordView body.mem readable succSlot = some nextTag)
    (htag : nextTag.getLsbD 0 = true) :
    ∃ c, c.pc = nextTag &&& 0xfffffffe ∧
      resumeThreadedJumpi mem readable cpu frame mapSlot next sp succLiteral haltLiteral nextTag counter paged =
        (ThumbDispatch.nonpagedNext counter paged
          ⟨c, frame, entry, ThumbMemory.wordView body.mem readable⟩).map (fun r => (sp + 8, r)) := by
  obtain ⟨c, hc, hpc⟩ := finishJumpi_resume (0, entry) cpu sp frame succLiteral haltLiteral
    (ThumbMemory.wordView body.mem readable) savedLR succSlot nextTag rfl ha hs hlit haSlot htarget htag
  refine ⟨c, hpc, ?_⟩
  unfold resumeThreadedJumpi
  rw [hbody]
  simp only [Bind.bind, Option.bind, ne_eq, not_true_eq_false, ite_false, hc, hpc, ite_true]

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

/-- A word read is protected from the two operand copies when none of its
four bytes lies in their scratch range. -/
def OutsidePopScratch (scratch : Nat) (addr : BitVec 32) : Prop :=
  addr.toNat + 4 ≤ scratch ∨ scratch + 64 ≤ addr.toNat

/-- The word view at `DONE` is derived from the memory after the operand
copies. This holds even when the second pop underflows. -/
theorem pop2_word_preserved (mem : ThumbByteLoop.Memory) (base height : BitVec 32)
    (scratch : Nat) (readable : BitVec 32 → Bool) (addr : BitVec 32)
    (hout : OutsidePopScratch scratch addr) :
    ThumbMemory.wordView (ThumbPop.pop2 mem base height scratch).mem readable addr =
      ThumbMemory.wordView mem readable addr := by
  apply ThumbMemory.wordView_congr
  intro i hi
  exact ThumbPop.pop2_outside mem base height scratch _ (by unfold OutsidePopScratch at hout; omega)

/-- Run the projected byte-mode body and use its resulting byte memory as
the source of aligned word reads in `DONE`. The body does not yet model
helper save areas, frame-height stores, or the scratch+224 write. -/
def byteJumpiExit (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (scratch bitmap : Nat) (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral : BitVec 32)
    (readable : BitVec 32 → Bool) : Option JumpiExit :=
  let r := byteJumpiStack mem base height scratch bitmap len next
  finishJumpi r.1 cpu sp frame succLiteral haltLiteral (ThumbMemory.wordView r.2.mem readable)

/-- A successful projected JUMPI uses the continuation from the initial
word view if each of its reads is disjoint from the operand copies. -/
theorem byteJumpiExit_resume (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (scratch bitmap : Nat) (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral : BitVec 32)
    (readable : BitVec 32 → Bool) (savedLR succSlot target : BitVec 32)
    (hz : (byteJumpiStack mem base height scratch bitmap len next).1.1 = 0)
    (ha : ThumbReturn.aligned sp) (haSlot : ThumbReturn.aligned succSlot)
    (hs : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView mem readable succLiteral = some succSlot)
    (htarget : ThumbMemory.wordView mem readable succSlot = some target) (htag : target.getLsbD 0 = true)
    (hsep : ∀ addr ∈ [sp + 4, succLiteral, succSlot], OutsidePopScratch scratch addr) :
    ∃ c, byteJumpiExit mem base height len next scratch bitmap cpu sp frame succLiteral haltLiteral readable =
      some (.resume c (sp + 8) (byteJumpiStack mem base height scratch bitmap len next).1.2) ∧
      c.pc = target &&& 0xfffffffe := by
  have preserve (addr : BitVec 32) (h : addr ∈ [sp + 4, succLiteral, succSlot]) :=
    pop2_word_preserved mem base height scratch readable addr (hsep addr h)
  unfold byteJumpiExit
  exact finishJumpi_resume _ cpu sp frame succLiteral haltLiteral _ savedLR succSlot target hz ha
    ((preserve _ (by simp)).trans hs) ((preserve _ (by simp)).trans hlit) haSlot
    ((preserve _ (by simp)).trans htarget) htag

/-- Errors restore the saved frame from the post-copy byte memory. The
returned word view is exactly that of a four-byte status store. -/
theorem byteJumpiExit_halt (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (scratch bitmap : Nat) (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral halt : BitVec 32)
    (readable : BitVec 32 → Bool) (saved : ThumbReturn.Saved) (savedLR old : BitVec 32)
    (hn : (byteJumpiStack mem base height scratch bitmap len next).1.1 ≠ 0)
    (hsp : ThumbReturn.aligned sp)
    (hpop : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView mem readable haltLiteral = some halt) (htag : halt.getLsbD 0 = true)
    (hwrite : ThumbMemory.wordView mem readable (frame + 80) = some old)
    (hread : readable (frame + 80) = true)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned (sp + 8))
    (hs : ThumbReturn.stackMatch (ThumbMemory.wordView mem readable) (sp + 8) saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), sp + 8 + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true)
    (hsep : ∀ addr ∈ [sp + 4, haltLiteral, frame + 80], OutsidePopScratch scratch addr)
    (hssep : ∀ i ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), OutsidePopScratch scratch (sp + 8 + i)) :
    let status := (byteJumpiStack mem base height scratch bitmap len next).1.1
    byteJumpiExit mem base height len next scratch bitmap cpu sp frame succLiteral haltLiteral readable =
      some (.halt {
        status := status
        pc := saved.lr &&& 0xfffffffe
        sp := sp + 8 + 24
        r4 := saved.r4
        r5 := saved.r5
        r6 := saved.r6
        r7 := saved.r7
        memory := ThumbMemory.wordView
          (ThumbMemory.storeWord (ThumbPop.pop2 mem base height scratch).mem (frame + 80).toNat status)
          readable }) := by
  let after := (ThumbPop.pop2 mem base height scratch).mem
  have preserve (addr : BitVec 32) (h : OutsidePopScratch scratch addr) :
      ThumbMemory.wordView after readable addr = ThumbMemory.wordView mem readable addr :=
    pop2_word_preserved mem base height scratch readable addr h
  have hs' : ThumbReturn.stackMatch (ThumbMemory.wordView after readable) (sp + 8) saved := by
    unfold ThumbReturn.stackMatch at hs ⊢
    rwa [preserve _ (hssep 4 (by simp)), preserve _ (hssep 8 (by simp)), preserve _ (hssep 12 (by simp)),
      preserve _ (hssep 16 (by simp)), preserve _ (hssep 20 (by simp))]
  unfold byteJumpiExit
  dsimp only
  rw [ThumbMemory.wordView_storeWord _ _ _ _ ha.1 hread]
  exact finishJumpi_halt _ cpu sp frame succLiteral haltLiteral halt _ saved savedLR old hn hsp
    ((preserve _ (hsep _ (by simp))).trans hpop) ((preserve _ (hsep _ (by simp))).trans hlit) htag
    ((preserve _ (hsep _ (by simp))).trans hwrite) ha hs' hne hreturn

/-- Reads outside both scratch ranges and the height word survive the body. -/
def OutsideJumpiWrites (heightAddr scratch : Nat) (addr : BitVec 32) : Prop :=
  OutsidePopScratch scratch addr ∧
  (addr.toNat + 4 ≤ heightAddr ∨ heightAddr + 4 ≤ addr.toNat) ∧
  (addr.toNat + 4 ≤ scratch + 224 ∨ scratch + 228 ≤ addr.toNat)

theorem byteJumpiStackWrites_preserves_word (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (heightAddr scratch bitmap : Nat) (readable : BitVec 32 → Bool) (addr : BitVec 32)
    (layout : JumpiWriteLayout base height heightAddr scratch bitmap len)
    (hout : OutsideJumpiWrites heightAddr scratch addr) :
    ThumbMemory.wordView (byteJumpiStackWrites mem base height heightAddr scratch bitmap len next).2.mem
      readable addr = ThumbMemory.wordView mem readable addr := by
  apply ThumbMemory.wordView_congr
  intro j hj
  obtain ⟨hs, hh, ht⟩ := hout
  unfold OutsidePopScratch at hs
  rw [byteJumpiStackWrites_eq _ _ _ _ _ _ _ _ layout.first layout.second layout.scratchSep
    layout.heightBitmap layout.targetBitmap]
  dsimp only
  have hpop : (ThumbPop.pop2 mem base height scratch).mem (addr.toNat + j) = mem (addr.toNat + j) :=
    ThumbPop.pop2_outside mem base height scratch _ (by omega)
  have hheight : (ThumbPop.pop2Store mem base height heightAddr scratch).mem (addr.toNat + j) =
      mem (addr.toNat + j) := by
    rw [ThumbPop.pop2Store_eq _ _ _ _ _ layout.first layout.second]
    split
    · exact hpop
    · exact (ThumbMemory.storeWord_outside _ _ _ _ (by omega)).trans hpop
  unfold byteJumpiStackStore
  dsimp only
  split
  · exact (ThumbMemory.storeWord_outside _ _ _ _ (by omega)).trans hheight
  · exact hheight

/-- Run `DONE` on the same byte memory as the projected JUMPI body, including
its height stores and conditional target save. -/
def byteJumpiExitWrites (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (heightAddr scratch bitmap : Nat) (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral : BitVec 32)
    (readable : BitVec 32 → Bool) : Option JumpiExit :=
  let r := byteJumpiStackWrites mem base height heightAddr scratch bitmap len next
  finishJumpi r.1 cpu sp frame succLiteral haltLiteral (ThumbMemory.wordView r.2.mem readable)

/-- The continuation reads the same literal and saved LR after all projected
body writes, and keeps the certified next bytecode PC. -/
theorem byteJumpiExitWrites_resume (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (heightAddr scratch bitmap : Nat) (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral : BitVec 32)
    (readable : BitVec 32 → Bool) (savedLR succSlot target : BitVec 32)
    (layout : JumpiWriteLayout base height heightAddr scratch bitmap len)
    (hz : (byteJumpiStack mem base height scratch bitmap len next).1.1 = 0)
    (ha : ThumbReturn.aligned sp) (haSlot : ThumbReturn.aligned succSlot)
    (hs : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView mem readable succLiteral = some succSlot)
    (htarget : ThumbMemory.wordView mem readable succSlot = some target) (htag : target.getLsbD 0 = true)
    (hsep : ∀ addr ∈ [sp + 4, succLiteral, succSlot], OutsideJumpiWrites heightAddr scratch addr) :
    ∃ c, byteJumpiExitWrites mem base height len next heightAddr scratch bitmap cpu sp frame succLiteral
      haltLiteral readable = some (.resume c (sp + 8) (byteJumpiStack mem base height scratch bitmap len next).1.2) ∧
      c.pc = target &&& 0xfffffffe := by
  let r := byteJumpiStackWrites mem base height heightAddr scratch bitmap len next
  have hdec : r.1 = (byteJumpiStack mem base height scratch bitmap len next).1 := by
    dsimp only [r]
    rw [byteJumpiStackWrites_eq mem base height heightAddr scratch bitmap len next
      layout.first layout.second layout.scratchSep layout.heightBitmap layout.targetBitmap]
  have preserve (addr : BitVec 32) (h : addr ∈ [sp + 4, succLiteral, succSlot]) :=
    byteJumpiStackWrites_preserves_word mem base height len next heightAddr scratch bitmap readable addr layout
      (hsep addr h)
  obtain ⟨c, hc, hpc⟩ := finishJumpi_resume r.1 cpu sp frame succLiteral haltLiteral
    (ThumbMemory.wordView r.2.mem readable) savedLR succSlot target (by rw [hdec]; exact hz) ha
    ((preserve _ (by simp)).trans hs) ((preserve _ (by simp)).trans hlit) haSlot
    ((preserve _ (by simp)).trans htarget) htag
  rw [hdec] at hc
  refine ⟨c, ?_, hpc⟩
  change finishJumpi r.1 cpu sp frame succLiteral haltLiteral _ = _
  rwa [hdec]

/-- The halt path keeps the final body memory and adds the status store. -/
theorem byteJumpiExitWrites_halt (mem : ThumbByteLoop.Memory) (base height len next : BitVec 32)
    (heightAddr scratch bitmap : Nat) (cpu : ThumbStop.State)
    (sp frame succLiteral haltLiteral halt : BitVec 32) (readable : BitVec 32 → Bool)
    (saved : ThumbReturn.Saved) (savedLR old : BitVec 32)
    (layout : JumpiWriteLayout base height heightAddr scratch bitmap len)
    (hn : (byteJumpiStack mem base height scratch bitmap len next).1.1 ≠ 0)
    (hsp : ThumbReturn.aligned sp)
    (hpop : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView mem readable haltLiteral = some halt) (htag : halt.getLsbD 0 = true)
    (hwrite : ThumbMemory.wordView mem readable (frame + 80) = some old)
    (hread : readable (frame + 80) = true)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned (sp + 8))
    (hs : ThumbReturn.stackMatch (ThumbMemory.wordView mem readable) (sp + 8) saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), sp + 8 + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true)
    (hsep : ∀ addr ∈ [sp + 4, haltLiteral, frame + 80], OutsideJumpiWrites heightAddr scratch addr)
    (hssep : ∀ i ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), OutsideJumpiWrites heightAddr scratch (sp + 8 + i)) :
    let r := byteJumpiStackWrites mem base height heightAddr scratch bitmap len next
    let status := (byteJumpiStack mem base height scratch bitmap len next).1.1
    byteJumpiExitWrites mem base height len next heightAddr scratch bitmap cpu sp frame succLiteral haltLiteral
      readable = some (.halt {
        status := status
        pc := saved.lr &&& 0xfffffffe
        sp := sp + 8 + 24
        r4 := saved.r4
        r5 := saved.r5
        r6 := saved.r6
        r7 := saved.r7
        memory := ThumbMemory.wordView (ThumbMemory.storeWord r.2.mem (frame + 80).toNat status) readable }) := by
  let r := byteJumpiStackWrites mem base height heightAddr scratch bitmap len next
  have hdec : r.1 = (byteJumpiStack mem base height scratch bitmap len next).1 := by
    dsimp only [r]
    rw [byteJumpiStackWrites_eq mem base height heightAddr scratch bitmap len next
      layout.first layout.second layout.scratchSep layout.heightBitmap layout.targetBitmap]
  have preserve (addr : BitVec 32) (h : OutsideJumpiWrites heightAddr scratch addr) :=
    byteJumpiStackWrites_preserves_word mem base height len next heightAddr scratch bitmap readable addr layout h
  have hs' : ThumbReturn.stackMatch (ThumbMemory.wordView r.2.mem readable) (sp + 8) saved := by
    unfold ThumbReturn.stackMatch at hs ⊢
    rwa [preserve _ (hssep 4 (by simp)), preserve _ (hssep 8 (by simp)), preserve _ (hssep 12 (by simp)),
      preserve _ (hssep 16 (by simp)), preserve _ (hssep 20 (by simp))]
  have result := finishJumpi_halt r.1 cpu sp frame succLiteral haltLiteral halt
    (ThumbMemory.wordView r.2.mem readable) saved savedLR old (by rw [hdec]; exact hn) hsp
    ((preserve _ (hsep _ (by simp))).trans hpop) ((preserve _ (hsep _ (by simp))).trans hlit) htag
    ((preserve _ (hsep _ (by simp))).trans hwrite) ha hs' hne hreturn
  rw [hdec] at result
  unfold byteJumpiExitWrites
  dsimp only
  change finishJumpi r.1 cpu sp frame succLiteral haltLiteral _ = _
  rw [hdec, ThumbMemory.wordView_storeWord _ _ _ _ ha.1 hread]
  exact result

/-- Continue or return using the memory produced by the ordered handler body.
A missing read in the body prevents the tail from running. -/
def byteJumpiOrderedExit (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (cpu : ThumbStop.State) (frame next sp succLiteral haltLiteral : BitVec 32) : Option JumpiExit := do
  let r ← byteJumpiOrdered mem readable frame next
  finishJumpi r.1 cpu sp frame succLiteral haltLiteral (ThumbMemory.wordView r.2.mem readable)

theorem byteJumpiOrderedExit_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (cpu : ThumbStop.State) (frame next sp succLiteral haltLiteral : BitVec 32)
    (f : JumpiFrame) (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 224 < 2^32)
    (hTargetAlign : ThumbReturn.aligned (f.scratch + 224)) (hTargetRead : readable (f.scratch + 224) = true)
    (hTargetSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ f.scratch + 224)
    (layout : JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat f.bitmap.toNat f.len)
    (hsep : ∀ addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat) :
    byteJumpiOrderedExit mem readable cpu frame next sp succLiteral haltLiteral =
      byteJumpiExitWrites mem f.base f.height f.len next (frame + 36).toNat f.scratch.toNat
        f.bitmap.toNat cpu sp frame succLiteral haltLiteral readable := by
  unfold byteJumpiOrderedExit
  rw [byteJumpiOrdered_eq mem readable frame next f hf ha hr hfit hTargetAlign hTargetRead
    hTargetSep layout hsep]
  rfl

theorem byteJumpiOrderedExit_missing (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (cpu : ThumbStop.State) (frame next sp succLiteral haltLiteral : BitVec 32)
    (h : byteJumpiOrdered mem readable frame next = none) :
    byteJumpiOrderedExit mem readable cpu frame next sp succLiteral haltLiteral = none := by
  unfold byteJumpiOrderedExit
  rw [h]
  rfl

end PicoEvm.ThumbJump
