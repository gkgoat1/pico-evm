import EvmRef.Verification.ThumbLogicMemory
import EvmRef.Verification.ThumbPushStack

/-!
# Ordered success composition for the Thumb binary logic handlers

Composes the ordered frame loads (`pop2FromFrame`), the in-place logic helper,
the frame height store and the push against the extracted reference step.
-/

namespace PicoEvm.ThumbLogicSuccess

open Aeneas CoreModels
open PicoEvm.ThumbByteLoop (Memory)
open PicoEvm.ThumbReturn (Word aligned)
open Aeneas.Std RustM

/-- Logic analogue of `ThumbAddSuccess.ordered_success`. -/
theorem ordered_success (op : BitVec 8 → BitVec 8 → BitVec 8)
    (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (second top w : PicoEvm.ThumbPop.StackWord)
    (p : Usize) (stk : CoreModels.alloc.vec.Vec PicoEvm.AddReference.WordBytes)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hs2 : (scratch + 32).toNat = scratch.toNat + 32)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (hstep : evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}))
    (hpv : p.val = m.pc.val + 1)
    (hstk : stk.val = pre ++ [w])
    (hdec : PicoEvm.AddReference.decode w =
      PicoEvm.AddReference.decode (PicoEvm.ThumbLogicMatch.logicWordWord op top second)) :
    ∃ m' r, PicoEvm.ThumbLogicMemory.stackBodyFromFrame op mem readable frame = some r ∧
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbMemory.wordView r.mem readable (frame + 36) = some r.height ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  let addr := (frame + 36).toNat
  have haddr : addr + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ addr := hscratch _ (by simp)
  have hlayout (h : Word) (d : Nat) (hn' : h ≠ 0) (hle : h.toNat ≤ height.toNat)
      (hd₀ : scratch.toNat ≤ d) (hd₁ : d + 32 ≤ scratch.toNat + 64) :
      PicoEvm.ThumbPop.PopStoreLayout base h addr d := by
    have hpos : 0 < h.toNat := Nat.pos_of_ne_zero (fun he => hn' (BitVec.eq_of_toNat_eq he))
    have hsub : (h - 1).toNat = h.toNat - 1 := BitVec.toNat_sub_of_le (show 1 ≤ h from hpos)
    have hslot := PicoEvm.ThumbPush.slotAddress_toNat base (h - 1) (by omega)
    unfold PicoEvm.ThumbPop.PopStoreLayout
    rw [hslot, hsub]
    exact ⟨by omega, by omega, by omega⟩
  have hge : (1 : Word) ≤ height := by change 1 ≤ height.toNat; omega
  have hn : height ≠ 0 := by
    intro he
    rw [he] at hlen
    change 0 = pre.length + 2 at hlen
    omega
  have hfirst : height ≠ 0 → PicoEvm.ThumbPop.PopStoreLayout base height addr scratch.toNat :=
    fun h => hlayout height scratch.toNat h (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hsecond : height - 1 ≠ 0 →
      PicoEvm.ThumbPop.PopStoreLayout base (height - 1) addr (scratch.toNat + 32) := by
    intro h
    apply hlayout _ _ h _ (by omega) (by omega)
    rw [BitVec.toNat_sub_of_le hge]
    omega
  let q := PicoEvm.ThumbPop.pop2 mem base height scratch.toNat
  have hq : q.height.toNat = pre.length := (PicoEvm.ThumbPop.pop2_success mem base height scratch.toNat
    pre second top hlen hfit hsep (hstack ▸ hmatch)).2.1
  let dst := (PicoEvm.ThumbPush.slotAddress base q.height).toNat
  have hdst : dst = base.toNat + 32 * pre.length :=
    (PicoEvm.ThumbPush.slotAddress_toNat base q.height (by omega)).trans (by rw [hq])
  have hdstSep : addr + 4 ≤ dst ∨ dst + 32 ≤ addr := by omega
  have hpush : let qq := PicoEvm.ThumbPop.pop2Store mem base height addr scratch.toNat
      let dst' := (PicoEvm.ThumbPush.slotAddress base qq.height).toNat
      addr + 4 ≤ dst' ∨ dst' + 32 ≤ addr := by
    rw [PicoEvm.ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond, ite_eq_right hn]
    exact hdstSep
  have hordered := PicoEvm.ThumbLogicMemory.stackBodyFromFrame_eq op mem readable frame base height
    cap scratch hh hb hc hs halign hread (by omega) hscratch hother hfirst hsecond hpush
  have hstore := PicoEvm.ThumbLogicMemory.stackBodyStore_eq op mem base height cap scratch addr hs2
    hfirst hsecond haddr ⟨show dst + 32 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ dst by omega,
      hdstSep⟩
  let r := PicoEvm.ThumbLogicMemory.stackBody op mem base height cap scratch
  change PicoEvm.ThumbLogicMemory.stackBodyStore op mem base height cap scratch addr =
    (if height = 0 then r else PicoEvm.ThumbLogicMemory.saveHeight r addr) at hstore
  rw [ite_eq_right hn] at hstore
  rw [hstore] at hordered
  obtain ⟨m', hstep', hnext, hstatus, hlen', hstack'⟩ :=
    PicoEvm.ThumbLogicMemory.stackBody_agrees op m hrun hpc mem base height cap scratch
      pre second top w p stk hstack hlen hcap hfit hsep hmatch hs2 hstep hpv hstk hdec
  have hfinal := congrArg (fun x : evm_ref.Status × evm_ref.Machine => x.2.stack.val.length)
    (RustM.ok_injective (hstep'.symm.trans hstep))
  refine ⟨m', PicoEvm.ThumbLogicMemory.saveHeight r addr, hordered, hstep', hnext, hstatus,
    hlen', ?_, ?_⟩
  · change PicoEvm.ThumbMemory.wordView
      (PicoEvm.ThumbMemory.storeWord r.mem addr r.height) readable (frame + 36) = _
    rw [PicoEvm.ThumbMemory.wordView_storeWord _ _ _ _ halign hread]
    simp only [PicoEvm.ThumbLogicMemory.saveHeight, PicoEvm.ThumbReturn.writeWord, ite_true]
  · intro i word hw j
    have hi := (List.getElem?_eq_some_iff.mp hw).1
    rw [hfinal, hstk, List.length_append, List.length_singleton] at hi
    let qq := base.toNat + 32 * i + j.val
    have hq0 : base.toNat ≤ qq := by omega
    have hq1 : qq < base.toNat + 32 * height.toNat := by
      have hj := j.isLt
      dsimp only [qq]
      omega
    have hout : qq < addr ∨ addr + 4 ≤ qq :=
      hframe.elim (fun h => Or.inr (Nat.le_trans h hq0)) (fun h => Or.inl (Nat.lt_of_lt_of_le hq1 h))
    change PicoEvm.ThumbMemory.storeWord r.mem addr r.height qq = _
    rw [PicoEvm.ThumbMemory.storeWord_outside r.mem addr r.height qq hout]
    exact hstack' i word hw j

end PicoEvm.ThumbLogicSuccess
