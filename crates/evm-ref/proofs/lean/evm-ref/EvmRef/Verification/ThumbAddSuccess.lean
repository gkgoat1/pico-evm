module

public import EvmRef.Verification.ThumbAddMemory

@[expose] public section

namespace PicoEvm.ThumbAddSuccess

open PicoEvm.ThumbAddMemory
open ThumbByteLoop (Memory)
open Aeneas.Std RustM

/-- Compose ordered frame accesses with ADD stack refinement. The layout
keeps the scratch copies and frame height stores out of the live stack. -/
theorem ordered_success (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (mem : Memory) (readable : BitVec 32 → Bool) (frame base height cap scratch : BitVec 32)
    (pre : List ThumbPop.StackWord) (second top : ThumbPop.StackWord)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : ThumbReturn.aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat) :
    ∃ m' r, stackBodyFromFrame mem readable frame = some r ∧
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbMemory.wordView r.mem readable (frame + 36) = some r.height ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  let addr := (frame + 36).toNat
  have haddr : addr + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ addr := hscratch _ (by simp)
  have hlayout (h : BitVec 32) (d : Nat) (hn : h ≠ 0) (hle : h.toNat ≤ height.toNat)
      (hd₀ : scratch.toNat ≤ d) (hd₁ : d + 32 ≤ scratch.toNat + 64) :
      ThumbPop.PopStoreLayout base h addr d := by
    have hpos : 0 < h.toNat := Nat.pos_of_ne_zero (fun he => hn (BitVec.eq_of_toNat_eq he))
    have hsub : (h - 1).toNat = h.toNat - 1 := BitVec.toNat_sub_of_le (show 1 ≤ h from hpos)
    have hslot := ThumbPush.slotAddress_toNat base (h - 1) (by omega)
    unfold ThumbPop.PopStoreLayout
    rw [hslot, hsub]
    exact ⟨by omega, by omega, by omega⟩
  have hge : (1 : BitVec 32) ≤ height := by change 1 ≤ height.toNat; omega
  have hn : height ≠ 0 := by
    intro he
    rw [he] at hlen
    change 0 = pre.length + 2 at hlen
    omega
  have hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height addr scratch.toNat :=
    fun h => hlayout height scratch.toNat h (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hsecond : height - 1 ≠ 0 →
      ThumbPop.PopStoreLayout base (height - 1) addr (scratch.toNat + 32) := by
    intro h
    apply hlayout _ _ h _ (by omega) (by omega)
    rw [BitVec.toNat_sub_of_le hge]
    omega
  let p := ThumbPop.pop2 mem base height scratch.toNat
  have hp : p.height.toNat = pre.length := (ThumbPop.pop2_success mem base height scratch.toNat
    pre second top hlen hfit hsep (hstack ▸ hmatch)).2.1
  let dst := (ThumbPush.slotAddress base p.height).toNat
  have hdst : dst = base.toNat + 32 * pre.length :=
    (ThumbPush.slotAddress_toNat base p.height (by omega)).trans (by rw [hp])
  have hdstSep : addr + 4 ≤ dst ∨ dst + 32 ≤ addr := by omega
  have hpush : let q := ThumbPop.pop2Store mem base height addr scratch.toNat
      let dst' := (ThumbPush.slotAddress base q.height).toNat
      addr + 4 ≤ dst' ∨ dst' + 32 ≤ addr := by
    rw [ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond, ite_eq_right hn]
    exact hdstSep
  have hordered := stackBodyFromFrame_eq mem readable frame base height cap scratch hh hb hc hs
    halign hread (by omega) hscratch hother hfirst hsecond hpush
  have hstore := stackBodyStore_eq mem base height cap addr scratch.toNat hfirst hsecond haddr
    ⟨show dst + 32 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ dst by omega, hdstSep⟩
  let r := stackBody mem base height cap scratch.toNat
  change stackBodyStore mem base height cap addr scratch.toNat = (if height = 0 then r else saveHeight r addr) at hstore
  rw [ite_eq_right hn] at hstore
  rw [hstore] at hordered
  obtain ⟨m', hstep, hnext, hstatus, hlen', hstack'⟩ := stackBody_agrees m hrun hpc hop
    mem base height cap scratch.toNat pre second top hstack hlen hcap hfit hsep hmatch
  obtain ⟨_, stk, _, _, hvals, _, _, hstep'⟩ :=
    StopRefinement.reference_add_exact m hrun hpc hop pre second top hstack
  have hfinal := congrArg (fun x : evm_ref.Status × evm_ref.Machine => x.2.stack.val.length)
    (RustM.ok_injective (hstep.symm.trans hstep'))
  change m'.stack.val.length = stk.val.length at hfinal
  rw [hvals, List.length_append, List.length_singleton] at hfinal
  refine ⟨m', saveHeight r addr, hordered, hstep, hnext, hstatus, hlen', ?_, ?_⟩
  · change ThumbMemory.wordView (ThumbMemory.storeWord r.mem addr r.height) readable (frame + 36) = _
    rw [ThumbMemory.wordView_storeWord _ _ _ _ halign hread]
    simp only [saveHeight, ThumbReturn.writeWord, ite_true]
  · intro i word hw j
    have hi := (List.getElem?_eq_some_iff.mp hw).1
    rw [hfinal] at hi
    let q := base.toNat + 32 * i + j.val
    have hq₀ : base.toNat ≤ q := by omega
    have hq₁ : q < base.toNat + 32 * height.toNat := by
      have hj := j.isLt
      dsimp only [q]
      omega
    have hout : q < addr ∨ addr + 4 ≤ q :=
      hframe.elim (fun h => Or.inr (Nat.le_trans h hq₀)) (fun h => Or.inl (Nat.lt_of_lt_of_le hq₁ h))
    change ThumbMemory.storeWord r.mem addr r.height q = _
    rw [ThumbMemory.storeWord_outside r.mem addr r.height q hout]
    exact hstack' i word hw j

end PicoEvm.ThumbAddSuccess
