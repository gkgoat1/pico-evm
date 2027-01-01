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
