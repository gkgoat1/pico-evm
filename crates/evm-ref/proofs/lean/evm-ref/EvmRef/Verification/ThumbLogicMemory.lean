import EvmRef.Verification.ThumbLogicBody
import EvmRef.Verification.ThumbLogicMatch
import EvmRef.Verification.ThumbMemory
import EvmRef.Verification.ThumbPop
import EvmRef.Verification.ThumbPush
import EvmRef.Verification.ThumbPushStack

/-!
# Memory commutation for the Thumb binary logic helpers

The logic helper writes `scratch..scratch+32` from the operands at
`scratch` and `scratch+32`. The frame height store at a disjoint address
commutes with it.
-/

namespace PicoEvm.ThumbLogicMemory

open PicoEvm.ThumbByteLoop (Memory store)
open PicoEvm.ThumbReturn (Word)

/-- A disjoint word store commutes with the in-place logic helper. -/
theorem logicWord_storeWord (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : Memory) (scratch : Word) (hs2 : (scratch + 32).toNat = scratch.toNat + 32)
    (addr : Nat) (v : Word)
    (haddr : addr + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ addr) :
    PicoEvm.ThumbLogicHelper.logicWord op
        (PicoEvm.ThumbMemory.storeWord mem addr v) scratch scratch (scratch + 32) =
      PicoEvm.ThumbMemory.storeWord
        (PicoEvm.ThumbLogicHelper.logicWord op mem scratch scratch (scratch + 32)) addr v := by
  funext i
  have hsep1 : scratch.toNat + 32 ≤ scratch.toNat ∨
      scratch.toNat + 32 ≤ scratch.toNat ∨ scratch.toNat = scratch.toNat := Or.inr (Or.inr rfl)
  have hsep2 : scratch.toNat + 32 ≤ (scratch + 32).toNat ∨
      (scratch + 32).toNat + 32 ≤ scratch.toNat ∨ scratch.toNat = (scratch + 32).toNat :=
    Or.inl (by omega)
  have hout : ∀ j, scratch.toNat ≤ j → j < scratch.toNat + 64 →
      PicoEvm.ThumbMemory.storeWord mem addr v j = mem j := by
    intro j hj0 hj1
    exact PicoEvm.ThumbMemory.storeWord_outside mem addr v j (by omega)
  by_cases hi : scratch.toNat ≤ i ∧ i < scratch.toNat + 32
  · have hi' : i < addr ∨ addr + 4 ≤ i := by
      rcases hi with ⟨hi0, hi1⟩
      rcases haddr with h|h <;> omega
    have hL := PicoEvm.ThumbLogicHelper.logicWord_at op
      (PicoEvm.ThumbMemory.storeWord mem addr v) scratch scratch (scratch + 32) i hsep1 hsep2
    rw [ite_eq_left hi] at hL
    rw [hL]
    have hR := PicoEvm.ThumbMemory.storeWord_outside
      (PicoEvm.ThumbLogicHelper.logicWord op mem scratch scratch (scratch + 32)) addr v i hi'
    rw [hR]
    have hA := PicoEvm.ThumbLogicHelper.logicWord_at op mem scratch scratch (scratch + 32) i hsep1 hsep2
    rw [ite_eq_left hi] at hA
    rw [hA]
    rw [hs2] at hL
    rw [hs2]
    have he1 : PicoEvm.ThumbMemory.storeWord mem addr v
        (scratch.toNat + (i - scratch.toNat)) = mem (scratch.toNat + (i - scratch.toNat)) :=
      PicoEvm.ThumbMemory.storeWord_outside mem addr v _ (by omega)
    have he2 : PicoEvm.ThumbMemory.storeWord mem addr v
        (scratch.toNat + 32 + (i - scratch.toNat)) =
        mem (scratch.toNat + 32 + (i - scratch.toNat)) :=
      PicoEvm.ThumbMemory.storeWord_outside mem addr v _ (by omega)
    rw [he1, he2]
  · rw [PicoEvm.ThumbLogicHelper.logicWord_at op
      (PicoEvm.ThumbMemory.storeWord mem addr v) scratch scratch (scratch + 32) i hsep1 hsep2,
      ite_eq_right hi]
    by_cases haddr' : i < addr ∨ addr + 4 ≤ i
    · rw [PicoEvm.ThumbMemory.storeWord_outside _ addr v i haddr',
        PicoEvm.ThumbMemory.storeWord_outside _ addr v i haddr',
        PicoEvm.ThumbLogicHelper.logicWord_at op mem scratch scratch (scratch + 32) i hsep1 hsep2,
        ite_eq_right hi]
    · rw [PicoEvm.ThumbMemory.storeWord_at, PicoEvm.ThumbMemory.storeWord_at]
      by_cases h3 : i = addr + 3
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]
        by_cases h2 : i = addr + 2
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
          by_cases h1 : i = addr + 1
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h0 : i = addr
            · rw [if_pos h0, if_pos h0]
            · rw [if_neg h0, if_neg h0]
              rw [PicoEvm.ThumbLogicHelper.logicWord_at op mem scratch scratch (scratch + 32) i
                hsep1 hsep2, ite_eq_right hi]

end PicoEvm.ThumbLogicMemory

namespace PicoEvm.ThumbLogicMemory

open Aeneas CoreModels
open PicoEvm.ThumbByteLoop (Memory store)
open PicoEvm.ThumbReturn (Word)

/-- The projected logic body after the two pops: run the logic helper on the
scratch area and push the result, with the stack-limit check. -/
def finishBody (op : BitVec 8 → BitVec 8 → BitVec 8)
    (popped : PicoEvm.ThumbPop.Outcome) (base cap scratch : Word) :
    PicoEvm.ThumbPop.Outcome :=
  if popped.status ≠ 0 then popped else
    let computed := PicoEvm.ThumbLogicHelper.logicWord op popped.mem scratch scratch (scratch + 32)
    if cap ≤ popped.height then ⟨4, popped.height, computed⟩ else
      let dst := (PicoEvm.ThumbPush.slotAddress base popped.height).toNat
      ⟨0, popped.height + 1, PicoEvm.ThumbByteLoop.copy computed dst scratch.toNat 32⟩

/-- The logic body over the `pop2` model. -/
def stackBody (op : BitVec 8 → BitVec 8 → BitVec 8) (mem : Memory)
    (base height cap scratch : Word) : PicoEvm.ThumbPop.Outcome :=
  finishBody op (PicoEvm.ThumbPop.pop2 mem base height scratch.toNat) base cap scratch

open Aeneas.Std RustM in
/-- With two operands and a valid frame layout, the projected logic body
preserves the live stack and pushes the exact word the reference returns. -/
theorem stackBody_agrees (op : BitVec 8 → BitVec 8 → BitVec 8)
    (m : evm_ref.Machine) (_hrun : m.status = .Running)
    (_hpc : m.pc.val < m.code.val.length)
    (mem : Memory) (base height cap scratch : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (second top w : PicoEvm.ThumbPop.StackWord)
    (p : Usize) (stk : CoreModels.alloc.vec.Vec PicoEvm.AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top])
    (hh : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hs2 : (scratch + 32).toNat = scratch.toNat + 32)
    (hstep : evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}))
    (hpv : p.val = m.pc.val + 1)
    (hstk : stk.val = pre ++ [w])
    (hdec : PicoEvm.AddReference.decode w =
      PicoEvm.AddReference.decode (PicoEvm.ThumbLogicMatch.logicWordWord op top second)) :
    let r := stackBody op mem base height cap scratch
    ∃ m', evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  let popped := PicoEvm.ThumbPop.pop2 mem base height scratch.toNat
  obtain ⟨hp, hheight, hstack, htop, hsecond, _⟩ :=
    PicoEvm.ThumbPop.pop2_success mem base height scratch.toNat pre second top hh hfit hsep
      (hs ▸ hmatch)
  change popped.status = 0 at hp
  change popped.height.toNat = pre.length at hheight
  let dst := (PicoEvm.ThumbPush.slotAddress base popped.height).toNat
  have hdst : dst = base.toNat + 32 * pre.length :=
    (PicoEvm.ThumbPush.slotAddress_toNat base popped.height (by omega)).trans (by rw [hheight])
  have hroom : ¬ cap ≤ popped.height := by
    change ¬ cap.toNat ≤ popped.height.toNat
    have hc : height.toNat ≤ cap.toNat := hcap
    omega
  have hwmatch := PicoEvm.ThumbLogicMatch.wordMatch_logic op popped.mem scratch top second hs2
    htop hsecond
  have hwbytes : PicoEvm.AddReference.bytes w =
      PicoEvm.AddReference.bytes (PicoEvm.ThumbLogicMatch.logicWordWord op top second) :=
    PicoEvm.StopRefinement.decode_inj hdec
  have hweq : w = PicoEvm.ThumbLogicMatch.logicWordWord op top second := by
    have hwval : w.val = (PicoEvm.ThumbLogicMatch.logicWordWord op top second).val := by
      apply List.ext_getElem
      · have hlen := congrArg List.length hwbytes
        simpa [PicoEvm.AddReference.bytes] using hlen
      · intro i h1 h2
        have hb := congrArg (fun l : List (BitVec 8) => l[i]?) hwbytes
        simp only [PicoEvm.AddReference.bytes, List.getElem?_map] at hb
        have hlt1 : i < w.val.length := h1
        have hlt2 : i < (PicoEvm.ThumbLogicMatch.logicWordWord op top second).val.length := h2
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hb
        have hbv : (w.val[i]'hlt1).bv =
            ((PicoEvm.ThumbLogicMatch.logicWordWord op top second).val[i]'hlt2).bv :=
          Option.some.inj hb
        exact Aeneas.Std.U8.bv_eq_imp_eq _ _ hbv
    exact Aeneas.Std.Array.ext _ _ hwval
  have hstk' : stk.val = pre ++ [PicoEvm.ThumbLogicMatch.logicWordWord op top second] := by
    rw [hstk, hweq]
  have hr : stackBody op mem base height cap scratch =
      ⟨0, popped.height + 1,
        PicoEvm.ThumbByteLoop.copy
          (PicoEvm.ThumbLogicHelper.logicWord op popped.mem scratch scratch (scratch + 32))
          dst scratch.toNat 32⟩ := by
    unfold stackBody finishBody
    simp only [← show popped = PicoEvm.ThumbPop.pop2 mem base height scratch.toNat from rfl,
      ite_eq_right (show ¬ popped.status ≠ 0 from fun hn => hn hp), ite_eq_right hroom]
    rfl
  rw [hr]
  refine ⟨{m with pc := p, stack := stk}, hstep, hpv, rfl, ?_, ?_⟩
  · change (popped.height + 1).toNat = stk.val.length
    have hc : height.toNat ≤ cap.toNat := hcap
    rw [BitVec.toNat_add, hheight, hstk, List.length_append, List.length_singleton]
    change (pre.length + 1) % 2^32 = pre.length + 1
    exact Nat.mod_eq_of_lt (by have := cap.isLt; omega)
  · change PicoEvm.ThumbPush.StackMatch
      (PicoEvm.ThumbByteLoop.copy
        (PicoEvm.ThumbLogicHelper.logicWord op popped.mem scratch scratch (scratch + 32))
        dst scratch.toNat 32) base.toNat stk.val
    rw [hstk']
    intro i word hword j
    have hj := j.isLt
    have hcopy : dst + 32 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ dst := by
      rw [hdst]
      have hc : height.toNat ≤ cap.toNat := hcap
      omega
    rw [PicoEvm.ThumbByteLoop.copy_at _ _ _ _ _ hcopy]
    by_cases hold : i < pre.length
    · rw [List.getElem?_append_left hold] at hword
      rw [ite_eq_right (by omega)]
      have hf := PicoEvm.ThumbLogicHelper.logicStage op popped.mem scratch scratch (scratch + 32)
        (base.toNat + 32 * i + j.val) (Or.inr (Or.inr rfl)) (Or.inl (by omega))
        (by omega)
      exact hf.trans (hstack i word hword j)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hold)] at hword
      have hi : i = pre.length := by
        have := (List.getElem?_eq_some_iff.mp hword).1
        simp only [List.length_singleton] at this
        omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hword
      subst word
      rw [ite_eq_left (by omega),
        show base.toNat + 32 * pre.length + j.val - dst = j.val by omega]
      exact hwmatch j

end PicoEvm.ThumbLogicMemory
namespace PicoEvm.ThumbLogicMemory

open Aeneas CoreModels
open PicoEvm.ThumbByteLoop (Memory store)
open PicoEvm.ThumbReturn (Word)

end PicoEvm.ThumbLogicMemory

namespace PicoEvm.ThumbLogicMemory

open Aeneas CoreModels
open PicoEvm.ThumbByteLoop (Memory store)
open PicoEvm.ThumbReturn (Word)

/-- Overwrite the frame height word with the projected height. -/
def saveHeight (r : PicoEvm.ThumbPop.Outcome) (addr : Nat) : PicoEvm.ThumbPop.Outcome :=
  {r with mem := PicoEvm.ThumbMemory.storeWord r.mem addr r.height}

end PicoEvm.ThumbLogicMemory

namespace PicoEvm.ThumbLogicMemory

open PicoEvm.ThumbReturn (Word)

theorem finishBody_status (op : BitVec 8 → BitVec 8 → BitVec 8)
    (popped : PicoEvm.ThumbPop.Outcome) (base cap scratch : Word)
    (h : popped.status ≠ 0) :
    finishBody op popped base cap scratch = popped := by
  unfold finishBody
  rw [ite_eq_left h]

theorem finishBody_high (op : BitVec 8 → BitVec 8 → BitVec 8)
    (popped : PicoEvm.ThumbPop.Outcome) (base cap scratch : Word)
    (h : popped.status = 0) (hc : cap ≤ popped.height) :
    finishBody op popped base cap scratch =
      ⟨4, popped.height, PicoEvm.ThumbLogicHelper.logicWord op popped.mem scratch scratch
        (scratch + 32)⟩ := by
  unfold finishBody
  rw [ite_eq_right (fun hn => hn h), ite_eq_left hc]

theorem finishBody_low (op : BitVec 8 → BitVec 8 → BitVec 8)
    (popped : PicoEvm.ThumbPop.Outcome) (base cap scratch : Word)
    (h : popped.status = 0) (hc : ¬ cap ≤ popped.height) :
    finishBody op popped base cap scratch =
      ⟨0, popped.height + 1,
        PicoEvm.ThumbByteLoop.copy
          (PicoEvm.ThumbLogicHelper.logicWord op popped.mem scratch scratch (scratch + 32))
          (PicoEvm.ThumbPush.slotAddress base popped.height).toNat scratch.toNat 32⟩ := by
  unfold finishBody
  rw [ite_eq_right (fun hn => hn h), ite_eq_right hc]

end PicoEvm.ThumbLogicMemory

namespace PicoEvm.ThumbLogicMemory

open PicoEvm.ThumbReturn (Word)
open PicoEvm.ThumbByteLoop (Memory)

/-- Resolved-input logic body with the two pop stores and the final push store. -/
def stackBodyStore (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : Memory) (base height cap scratch : Word) (addr : Nat) :
    PicoEvm.ThumbPop.Outcome :=
  let result := finishBody op (PicoEvm.ThumbPop.pop2Store mem base height addr scratch.toNat)
    base cap scratch
  if result.status = 0 then saveHeight result addr else result

/-- The frame writes commute with the disjoint operands and result. -/
theorem stackBodyStore_eq (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : Memory) (base height cap scratch : Word) (addr : Nat)
    (hs2 : (scratch + 32).toNat = scratch.toNat + 32)
    (hfirst : height ≠ 0 → PicoEvm.ThumbPop.PopStoreLayout base height addr scratch.toNat)
    (hsecond : height - 1 ≠ 0 →
      PicoEvm.ThumbPop.PopStoreLayout base (height - 1) addr (scratch.toNat + 32))
    (hs : addr + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ addr)
    (hpush : let p := PicoEvm.ThumbPop.pop2 mem base height scratch.toNat
      let dst := (PicoEvm.ThumbPush.slotAddress base p.height).toNat
      (dst + 32 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ dst) ∧
      (addr + 4 ≤ dst ∨ dst + 32 ≤ addr)) :
    stackBodyStore op mem base height cap scratch addr =
      let r := stackBody op mem base height cap scratch
      if height = 0 then r else saveHeight r addr := by
  by_cases hz : height = 0
  · subst height
    simp only [stackBodyStore, stackBody, finishBody, PicoEvm.ThumbPop.pop2_empty,
      ite_eq_left (show (3 : Word) ≠ 0 by decide), ite_true]
    rfl
  set p := PicoEvm.ThumbPop.pop2 mem base height scratch.toNat with hpdef
  set computed := PicoEvm.ThumbLogicHelper.logicWord op p.mem scratch scratch (scratch + 32) with hcdef
  set dst := (PicoEvm.ThumbPush.slotAddress base p.height).toNat with hddef
  obtain ⟨hcopy, hd⟩ := hpush
  unfold stackBodyStore stackBody
  rw [PicoEvm.ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond, ite_eq_right hz, ite_eq_right hz]
  change (let result := finishBody op (saveHeight p addr) base cap scratch
      if result.status = 0 then saveHeight result addr else result) =
    saveHeight (finishBody op p base cap scratch) addr
  by_cases hp : p.status = 0
  · have hmem : PicoEvm.ThumbLogicHelper.logicWord op
        (PicoEvm.ThumbMemory.storeWord p.mem addr p.height) scratch scratch (scratch + 32) =
        PicoEvm.ThumbMemory.storeWord computed addr p.height :=
      logicWord_storeWord op p.mem scratch hs2 addr p.height hs
    by_cases hc : cap ≤ p.height
    · rw [finishBody_high op (saveHeight p addr) base cap scratch hp hc,
        finishBody_high op p base cap scratch hp hc]
      dsimp only [saveHeight]
      rw [hmem]
      rw [ite_eq_right (show (4 : Word) ≠ 0 by decide)]
    · rw [finishBody_low op (saveHeight p addr) base cap scratch hp hc,
        finishBody_low op p base cap scratch hp hc]
      dsimp only [saveHeight]
      rw [hmem]
      rw [PicoEvm.ThumbMemory.copy_storeWord _ dst scratch.toNat 32 _ _ hcopy hd (by omega),
        PicoEvm.ThumbMemory.storeWord_overwrite]
      rfl
  · rw [finishBody_status op (saveHeight p addr) base cap scratch hp,
      finishBody_status op p base cap scratch hp]
    dsimp only [saveHeight]
    rw [ite_eq_right hp]

end PicoEvm.ThumbLogicMemory

namespace PicoEvm.ThumbLogicMemory

open Aeneas CoreModels
open PicoEvm.ThumbByteLoop (Memory)
open PicoEvm.ThumbReturn (Word)

open PicoEvm.ThumbReturn (aligned)

/-- Ordered accesses in the logic specialization of `evm_binop`. -/
def stackBodyFromFrame (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : Memory) (readable : Word → Bool) (frame : Word) :
    Option PicoEvm.ThumbPop.Outcome := do
  let p ← PicoEvm.ThumbPop.pop2FromFrame mem readable frame
  if p.status ≠ 0 then pure p else
    let scratch ← PicoEvm.ThumbMemory.wordView p.mem readable (frame + 48)
    let computed := PicoEvm.ThumbLogicHelper.logicWord op p.mem scratch scratch (scratch + 32)
    let scratch' ← PicoEvm.ThumbMemory.wordView computed readable (frame + 48)
    PicoEvm.ThumbAddMemory.pushFromFrame computed readable frame scratch'

/-- A failed pop leaves the logic helper and all push reads unexecuted. -/
theorem stackBodyFromFrame_pop_error (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : Memory) (readable : Word → Bool) (frame : Word)
    (p : PicoEvm.ThumbPop.Outcome)
    (hp : PicoEvm.ThumbPop.pop2FromFrame mem readable frame = some p) (he : p.status ≠ 0) :
    stackBodyFromFrame op mem readable frame = some p := by
  simp only [stackBodyFromFrame, hp, Bind.bind, Option.bind, ite_eq_left he]
  rfl

/-- With a separated frame, the ordered loads see the same inputs as the
resolved body, and the final push reloads and stores the updated height. -/
theorem stackBodyFromFrame_eq (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : Memory) (readable : Word → Bool)
    (frame base height cap scratch : Word)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hframe : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hfirst : height ≠ 0 →
      PicoEvm.ThumbPop.PopStoreLayout base height (frame + 36).toNat scratch.toNat)
    (hsecond : height - 1 ≠ 0 →
      PicoEvm.ThumbPop.PopStoreLayout base (height - 1) (frame + 36).toNat (scratch.toNat + 32))
    (hpush : let p := PicoEvm.ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
      let dst := (PicoEvm.ThumbPush.slotAddress base p.height).toNat
      (frame + 36).toNat + 4 ≤ dst ∨ dst + 32 ≤ (frame + 36).toNat) :
    stackBodyFromFrame op mem readable frame =
      some (stackBodyStore op mem base height cap scratch (frame + 36).toNat) := by
  let p := PicoEvm.ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
  have he : PicoEvm.ThumbPop.pop2FromFrame mem readable frame = some p := by
    apply PicoEvm.ThumbPop.pop2FromFrame_eq mem readable frame base height scratch hh (fun _ => hb) hs ha hr hfit
    intro a hm
    have hm' : a ∈ [frame + 28, frame + 32, frame + 36, frame + 48] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      exact hm.imp id (Or.inr)
    have h := hframe a hm'
    omega
  by_cases hp : p.status ≠ 0
  · rw [stackBodyFromFrame_pop_error op mem readable frame p he hp]
    change some p = some (let r := finishBody op p base cap scratch
      if r.status = 0 then saveHeight r (frame + 36).toNat else r)
    have hf : finishBody op p base cap scratch = p := finishBody_status op p base cap scratch hp
    rw [hf]
    exact congrArg some (ite_eq_right hp).symm
  let computed := PicoEvm.ThumbLogicHelper.logicWord op p.mem scratch scratch (scratch + 32)
  have hn : (scratch + 32).toNat = scratch.toNat + 32 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hfit
  have preserve (a : Word)
      (h : a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat) :
      PicoEvm.ThumbMemory.wordView computed readable a =
        PicoEvm.ThumbMemory.wordView p.mem readable a := by
    apply PicoEvm.ThumbMemory.wordView_congr
    intro i hi
    dsimp only [computed]
    rw [PicoEvm.ThumbLogicHelper.logicWord_at op p.mem scratch scratch (scratch + 32)
      (a.toNat + i) (Or.inr (Or.inr rfl)) (Or.inl (by rw [hn]))]
    exact ite_eq_right (by omega)
  have other (a : Word) (h : a ∈ [frame + 28, frame + 32, frame + 48]) :
      PicoEvm.ThumbMemory.wordView p.mem readable a =
        PicoEvm.ThumbMemory.wordView mem readable a := by
    apply PicoEvm.ThumbPop.pop2Store_preserves_word _ _ _ _ _ _ _ hfirst hsecond _ (hother a h)
    apply hframe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    exact h.imp id (fun h => h.imp id Or.inr)
  have hScratch := (other (frame + 48) (by simp)).trans hs
  have hScratch' := (preserve (frame + 48) (hframe _ (by simp))).trans hScratch
  have hHeight := (preserve (frame + 36) (hframe _ (by simp))).trans
    (PicoEvm.ThumbPop.pop2Store_height mem base height (frame + 36) scratch.toNat readable ha hr hh hfirst hsecond)
  have hCap := (preserve (frame + 32) (hframe _ (by simp))).trans ((other _ (by simp)).trans hc)
  have hBase := (preserve (frame + 28) (hframe _ (by simp))).trans ((other _ (by simp)).trans hb)
  have hbody : stackBodyFromFrame op mem readable frame =
      PicoEvm.ThumbAddMemory.pushFromFrame computed readable frame scratch := by
    simp only [stackBodyFromFrame, he, Bind.bind, Option.bind, ite_eq_right hp, hScratch, hn]
    exact congrArg (fun o => o.bind (PicoEvm.ThumbAddMemory.pushFromFrame computed readable frame)) hScratch'
  rw [hbody, PicoEvm.ThumbAddMemory.pushFromFrame_eq _ _ _ _ base p.height cap hHeight hCap
    (fun _ => hBase) hpush]
  unfold stackBodyStore finishBody
  change some (if cap ≤ p.height then _ else _) =
    some (let result := if p.status ≠ 0 then p else
      if cap ≤ p.height then ⟨4, p.height, computed⟩ else
        ⟨0, p.height + 1, PicoEvm.ThumbByteLoop.copy computed
          (PicoEvm.ThumbPush.slotAddress base p.height).toNat scratch.toNat 32⟩
      if result.status = 0 then saveHeight result (frame + 36).toNat else result)
  simp only [ite_eq_right hp]
  by_cases hcap : cap ≤ p.height
  · rw [ite_eq_left hcap, ite_eq_left hcap]
    rfl
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    rfl

end PicoEvm.ThumbLogicMemory
