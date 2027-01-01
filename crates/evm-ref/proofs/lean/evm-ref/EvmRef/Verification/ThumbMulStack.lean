module

public import EvmRef.Verification.ThumbMulMemory
public import EvmRef.Verification.ThumbPop
public import EvmRef.Verification.ThumbAddMemory

@[expose] public section

open Aeneas.Std RustM

namespace PicoEvm.ThumbMulStack

open ThumbByteLoop (Memory copy)
open ThumbPop (Word StackWord WordMatch Outcome pop2)
open ThumbMulMemory (readBytes readBytes_length readBytes_at lowMem)

private theorem wordMatch_iff (mem : Memory) (addr : Nat) (w : StackWord) :
    WordMatch mem addr w ↔ readBytes mem addr 32 = AddReference.bytes w := by
  have hlen : (AddReference.bytes w).length = 32 := by simp [AddReference.bytes]
  have hbyte (i : Nat) (hi : i < 32) :
    (AddReference.bytes w)[i]'(by simp [AddReference.bytes]; exact hi) =
      (w.val[i]'(by simpa using hi)).bv :=
    List.getElem_map U8.bv
  constructor
  · intro h
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi₀ : i < 32 := by simpa using hi
    rw [readBytes_at mem addr 32 i hi₀, hbyte i hi₀]
    exact h ⟨i, hi₀⟩
  · intro h j
    have he := congrArg (fun bs : List (BitVec 8) => bs[j.val]?) h
    have hj₀ : j.val < 32 := j.isLt
    rw [List.getElem?_eq_getElem (by simp [hj₀]),
      List.getElem?_eq_getElem (by simp [AddReference.bytes, hj₀])] at he
    simpa only [readBytes_at mem addr 32 j.val j.isLt,
      hbyte j.val j.isLt] using Option.some.inj he

/-- The MUL specialization of `evm_binop` after the frame fields are resolved.
The native-stack product buffer's base is supplied separately from operand scratch. -/
def stackBody (mem : Memory) (base height cap : Word) (scratch prod : Nat) : Outcome :=
  let popped := pop2 mem base height scratch
  if popped.status ≠ 0 then popped else
    let computed := lowMem popped.mem prod scratch scratch (scratch + 32)
    if cap ≤ popped.height then ⟨4, popped.height, computed⟩ else
      let dst := (ThumbPush.slotAddress base popped.height).toNat
      ⟨0, popped.height + 1, copy computed dst scratch 32⟩

/-- With two operands and separated regions, the projected MUL body pushes
exactly the extracted result and leaves the lower live stack unchanged. -/
theorem stackBody_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (mem : Memory) (base height cap : Word) (scratch prod : Nat)
    (pre : List StackWord) (second top : StackWord)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hh : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch)
    (hprod : prod + 64 ≤ scratch ∨ scratch + 64 ≤ prod)
    (hprodStack : prod + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ prod)
    (hmatch : ThumbPush.StackMatch mem base.toNat m.stack.val) :
    let r := stackBody mem base height cap scratch prod
    ∃ m', evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  let popped := pop2 mem base height scratch
  obtain ⟨hp, hheight, hstack, htop, hsecond, _⟩ :=
    ThumbPop.pop2_success mem base height scratch pre second top hh hfit hsep (hs ▸ hmatch)
  change popped.status = 0 at hp
  change popped.height.toNat = pre.length at hheight
  let computed := lowMem popped.mem prod scratch scratch (scratch + 32)
  let dst := (ThumbPush.slotAddress base popped.height).toNat
  have hdst : dst = base.toNat + 32 * pre.length := by
    dsimp only [dst]
    rw [ThumbPush.slotAddress_toNat _ _ (by omega), hheight]
  have hc : height.toNat ≤ cap.toNat := hcap
  have hroom : ¬ cap ≤ popped.height := by
    change ¬ cap.toNat ≤ popped.height.toNat
    omega
  obtain ⟨p, stk, w, hnext, hstk, hw, _, hstep⟩ :=
    StopRefinement.reference_mul_exact m hrun hpc hop pre second top hs
  have hwritten := ThumbMulMemory.lowMem_correct popped.mem prod scratch scratch (scratch + 32)
    (by omega) (by omega) (by omega)
  rw [(wordMatch_iff _ _ _).mp htop, (wordMatch_iff _ _ _).mp hsecond] at hwritten
  have hdecoded : (BitVec.fromBEBytes (readBytes computed scratch 32)).setWidth 256 =
      AddReference.decode w := by
    change AddReference.decode w = AddReference.decode second * AddReference.decode top at hw
    exact hwritten.trans ((BitVec.mul_comm (AddReference.decode top) (AddReference.decode second)).trans hw.symm)
  have hout : WordMatch computed scratch w := (wordMatch_iff _ _ _).mpr
    (ThumbMulMemory.decoded_bytes_eq _ _ (readBytes_length ..) (by simp [AddReference.bytes]) hdecoded)
  have hr : stackBody mem base height cap scratch prod = ⟨0, popped.height + 1, copy computed dst scratch 32⟩ := by
    unfold stackBody
    change (if popped.status ≠ 0 then popped else
      if cap ≤ popped.height then ⟨4, popped.height, computed⟩
      else ⟨0, popped.height + 1, copy computed dst scratch 32⟩) = _
    simp [hp, hroom]
  rw [hr]
  refine ⟨_, hstep, hnext, rfl, ?_, ?_⟩
  · change (popped.height + 1).toNat = stk.val.length
    rw [BitVec.toNat_add, hheight, hstk, List.length_append, List.length_singleton]
    change (pre.length + 1) % 2^32 = pre.length + 1
    exact Nat.mod_eq_of_lt (by have := height.isLt; omega)
  · change ThumbPush.StackMatch (copy computed dst scratch 32) base.toNat stk.val
    rw [hstk]
    intro i word hword j
    have hj := j.isLt
    have hcopy : dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst := by omega
    rw [ThumbByteLoop.copy_at _ _ _ _ _ hcopy]
    by_cases hold : i < pre.length
    · rw [List.getElem?_append_left hold] at hword
      rw [ite_eq_right (by omega)]
      have hf := ThumbMulMemory.lowMem_outside popped.mem prod scratch scratch (scratch + 32)
        (base.toNat + 32 * i + j.val) (by omega) (by omega)
      exact hf.trans (hstack i word hword j)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hold)] at hword
      have hi : i = pre.length := by
        have := (List.getElem?_eq_some_iff.mp hword).1
        simp only [List.length_singleton] at this
        omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hword
      subst word
      rw [ite_eq_left (by omega), show base.toNat + 32 * pre.length + j.val - dst = j.val by omega]
      exact hout j

/-- An empty or singleton stack exits before touching the product buffer. -/
theorem stackBody_short (mem : Memory) (base height cap : Word) (scratch prod : Nat)
    (h : height.toNat < 2) :
    stackBody mem base height cap scratch prod =
      ⟨3, 0, if height = 0 then mem else copy mem scratch base.toNat 32⟩ := by
  have hn : height.toNat = 0 ∨ height.toNat = 1 := by omega
  rcases hn.imp (fun hz => BitVec.eq_of_toNat_eq (y := (0 : Word)) hz)
    (fun ho => BitVec.eq_of_toNat_eq (y := (1 : Word)) ho) with rfl | rfl
  · unfold stackBody
    rw [ThumbPop.pop2_empty]
    simp
  · unfold stackBody
    rw [ThumbPop.pop2_singleton]
    simp

/-- Both short-stack cases match the extracted status and remaining live stack. -/
theorem stackBody_underflow (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (mem : Memory) (base height cap : Word) (scratch prod : Nat)
    (hh : height.toNat = m.stack.val.length) (hshort : m.stack.val.length < 2) :
    let r := stackBody mem base height cap scratch prod
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.pc = m.pc ∧
      r.status = 3 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_mul_underflow m hrun hpc hop hshort
  dsimp only
  rw [stackBody_short _ _ _ _ _ _ (hh ▸ hshort)]
  refine ⟨_, hstep, rfl, rfl, ?_, ?_⟩
  · rw [hstk]; rfl
  · intro i w hw
    rw [hstk] at hw
    simp at hw

/-- Ordered frame entry for MUL. The product-buffer address is supplied by the
helper-ABI seam; no arithmetic or output reads occur after a failed pop. -/
def frameBodyFromFrame (mem : Memory) (readable : BitVec 32 → Bool)
    (frame : Word) (prod : Nat) : Option Outcome := do
  let p ← ThumbPop.pop2FromFrame mem readable frame
  if p.status ≠ 0 then pure p else
    let scratch ← ThumbMemory.wordView p.mem readable (frame + 48)
    let computed := lowMem p.mem prod scratch.toNat scratch.toNat (scratch + 32).toNat
    let scratch' ← ThumbMemory.wordView computed readable (frame + 48)
    ThumbAddMemory.pushFromFrame computed readable frame scratch'

/-- A failed frame-backed pop prevents MUL arithmetic and push-word traffic. -/
theorem frameBodyFromFrame_pop_error (mem : Memory) (readable : BitVec 32 → Bool)
    (frame : Word) (prod : Nat) (p : Outcome)
    (hp : ThumbPop.pop2FromFrame mem readable frame = some p) (he : p.status ≠ 0) :
    frameBodyFromFrame mem readable frame prod = some p := by
  simp only [frameBodyFromFrame, hp, Bind.bind, Option.bind, ite_eq_left he]
  rfl

/-- With disjoint frame, operand and product writes, each ordered reload sees
its entry value except for the height, which reflects both pops and the push. -/
theorem frameBodyFromFrame_eq (mem : Memory) (readable : Word → Bool)
    (frame base height cap scratch : Word) (prod : Nat)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hframe : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hproduct : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ prod ∨ prod + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height (frame + 36).toNat scratch.toNat)
    (hsecond : height - 1 ≠ 0 →
      ThumbPop.PopStoreLayout base (height - 1) (frame + 36).toNat (scratch.toNat + 32))
    (hpush : let p := ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
      let dst := (ThumbPush.slotAddress base p.height).toNat
      (frame + 36).toNat + 4 ≤ dst ∨ dst + 32 ≤ (frame + 36).toNat) :
    let p := ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
    let computed := lowMem p.mem prod scratch.toNat scratch.toNat (scratch.toNat + 32)
    frameBodyFromFrame mem readable frame prod = some
      (if p.status ≠ 0 then p else if cap ≤ p.height then ⟨4, p.height, computed⟩ else
        ThumbAddMemory.saveHeight ⟨0, p.height + 1, copy computed
          (ThumbPush.slotAddress base p.height).toNat scratch.toNat 32⟩ (frame + 36).toNat) := by
  let p := ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
  let computed := lowMem p.mem prod scratch.toNat scratch.toNat (scratch.toNat + 32)
  have popMember (a : Word) (hm : a ∈ [frame + 28, frame + 36, frame + 48]) :
      a ∈ [frame + 28, frame + 32, frame + 36, frame + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    exact hm.imp id Or.inr
  have he : ThumbPop.pop2FromFrame mem readable frame = some p := by
    apply ThumbPop.pop2FromFrame_eq mem readable frame base height scratch hh (fun _ => hb) hs ha hr hfit
    intro a hm
    have := hframe a (popMember a hm)
    omega
  change frameBodyFromFrame mem readable frame prod = some (if p.status ≠ 0 then p else _)
  by_cases hp : p.status ≠ 0
  · rw [ite_eq_left hp]
    exact frameBodyFromFrame_pop_error _ _ _ _ _ he hp
  have keep (a : Word) (hm : a ∈ [frame + 28, frame + 32, frame + 36, frame + 48]) :
      ThumbMemory.wordView computed readable a = ThumbMemory.wordView p.mem readable a := by
    have hd := hframe a hm
    have ht := hproduct a hm
    apply ThumbMemory.wordView_congr
    intro i hi
    exact ThumbMulMemory.lowMem_outside _ _ _ _ _ _ (by omega) (by omega)
  have other (a : Word) (hm : a ∈ [frame + 28, frame + 32, frame + 48]) :
      ThumbMemory.wordView p.mem readable a = ThumbMemory.wordView mem readable a := by
    apply ThumbPop.pop2Store_preserves_word _ _ _ _ _ _ _ hfirst hsecond _ (hother a hm)
    apply hframe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    exact hm.imp id (fun h => h.imp id Or.inr)
  have hScratch := (other (frame + 48) (by simp)).trans hs
  have hScratch' := (keep (frame + 48) (by simp)).trans hScratch
  have hHeight := (keep (frame + 36) (by simp)).trans
    (ThumbPop.pop2Store_height mem base height (frame + 36) scratch.toNat readable ha hr hh hfirst hsecond)
  have hCap := (keep (frame + 32) (by simp)).trans ((other _ (by simp)).trans hc)
  have hBase := (keep (frame + 28) (by simp)).trans ((other _ (by simp)).trans hb)
  have hn : (scratch + 32).toNat = scratch.toNat + 32 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hfit
  have hbody : frameBodyFromFrame mem readable frame prod =
      ThumbAddMemory.pushFromFrame computed readable frame scratch := by
    simp only [frameBodyFromFrame, he, Bind.bind, Option.bind, ite_eq_right hp, hScratch, hn]
    exact congrArg (fun o => o.bind (ThumbAddMemory.pushFromFrame computed readable frame)) hScratch'
  rw [ite_eq_right hp, hbody]
  exact ThumbAddMemory.pushFromFrame_eq _ _ _ _ base p.height cap hHeight hCap (fun _ => hBase) hpush

/-- The resolved frame result is the stack body plus the final height store
(on any nonempty entry). This includes the singleton underflow and full-push
paths as well as successful multiplication. -/
theorem frameResult_eq_stackBody (mem : Memory) (base height cap : Word)
    (addr scratch prod : Nat)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height addr scratch)
    (hsecond : height - 1 ≠ 0 → ThumbPop.PopStoreLayout base (height - 1) addr (scratch + 32))
    (hs : addr + 4 ≤ scratch ∨ scratch + 64 ≤ addr)
    (ht : addr + 4 ≤ prod ∨ prod + 64 ≤ addr)
    (hprod : prod + 64 ≤ scratch ∨ scratch + 64 ≤ prod)
    (hpush : let p := pop2 mem base height scratch
      let dst := (ThumbPush.slotAddress base p.height).toNat
      (dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst) ∧ (addr + 4 ≤ dst ∨ dst + 32 ≤ addr)) :
    let p := ThumbPop.pop2Store mem base height addr scratch
    let computed := lowMem p.mem prod scratch scratch (scratch + 32)
    (if p.status ≠ 0 then p else if cap ≤ p.height then ⟨4, p.height, computed⟩ else
      ThumbAddMemory.saveHeight ⟨0, p.height + 1, copy computed
        (ThumbPush.slotAddress base p.height).toNat scratch 32⟩ addr) =
      let r := stackBody mem base height cap scratch prod
      if height = 0 then r else ThumbAddMemory.saveHeight r addr := by
  let p := pop2 mem base height scratch
  let dst := (ThumbPush.slotAddress base p.height).toNat
  let computed := lowMem p.mem prod scratch scratch (scratch + 32)
  have ⟨hcopy, hd⟩ := hpush
  dsimp only
  rw [ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond]
  by_cases hz : height = 0
  · subst height
    simp only [ite_true, ThumbPop.pop2_empty, stackBody, ite_eq_left (show (3 : Word) ≠ 0 by decide)]
  · rw [ite_eq_right hz, ite_eq_right hz]
    change (if p.status ≠ 0 then ThumbAddMemory.saveHeight p addr else _) =
      ThumbAddMemory.saveHeight (stackBody mem base height cap scratch prod) addr
    unfold stackBody
    change (if p.status ≠ 0 then ThumbAddMemory.saveHeight p addr else _) =
      ThumbAddMemory.saveHeight (if p.status ≠ 0 then p else
        if cap ≤ p.height then ⟨4, p.height, computed⟩ else
          ⟨0, p.height + 1, copy computed dst scratch 32⟩) addr
    by_cases hp : p.status ≠ 0
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
      have hmem := ThumbMulMemory.lowMem_storeWord p.mem prod scratch scratch (scratch + 32) addr
        p.height (by omega) (by omega) (by omega) (by omega) (by omega) ht
      -- Name the computed buffer so rewriting does not unfold either loop.
      change (if cap ≤ p.height then Outcome.mk 4 p.height (lowMem (ThumbMemory.storeWord p.mem addr p.height)
          prod scratch scratch (scratch + 32)) else
        ThumbAddMemory.saveHeight ⟨0, p.height + 1,
          copy (lowMem (ThumbMemory.storeWord p.mem addr p.height) prod scratch scratch (scratch + 32))
            dst scratch 32⟩ addr) = _
      rw [hmem]
      by_cases hc : cap ≤ p.height
      · rw [ite_eq_left hc, ite_eq_left hc]
        rfl
      · rw [ite_eq_right hc, ite_eq_right hc]
        change ThumbPop.Outcome.mk 0 (p.height + 1)
          (ThumbMemory.storeWord (copy (ThumbMemory.storeWord computed addr p.height) dst scratch 32)
            addr (p.height + 1)) = _
        rw [ThumbMemory.copy_storeWord _ dst scratch 32 _ _ hcopy hd (by omega),
          ThumbMemory.storeWord_overwrite]
        rfl

/-- An ordered successful MUL retains the exact Rust stack, the updated frame
height, and the reference PC advance. The buffer address is still supplied. -/
theorem ordered_success (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word) (prod : Nat)
    (pre : List StackWord) (second top : StackWord)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hscratch : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hprod : prod + 64 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ prod)
    (hprodStack : prod + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ prod)
    (hmatch : ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hframe : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hproduct : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ prod ∨ prod + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframeStack : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat) :
    ∃ m' r, frameBodyFromFrame mem readable frame prod = some r ∧
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbMemory.wordView r.mem readable (frame + 36) = some r.height ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  let addr := (frame + 36).toNat
  have haddr : addr + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ addr := hframe _ (by simp)
  have ht : addr + 4 ≤ prod ∨ prod + 64 ≤ addr := hproduct _ (by simp)
  have layout (h : Word) (d : Nat) (hn : h ≠ 0) (hle : h.toNat ≤ height.toNat)
      (hd₀ : scratch.toNat ≤ d) (hd₁ : d + 32 ≤ scratch.toNat + 64) :
      ThumbPop.PopStoreLayout base h addr d := by
    have hpos : 0 < h.toNat := Nat.pos_of_ne_zero (fun he => hn (BitVec.eq_of_toNat_eq he))
    have hsub : (h - 1).toNat = h.toNat - 1 := BitVec.toNat_sub_of_le (show 1 ≤ h from hpos)
    have hslot := ThumbPush.slotAddress_toNat base (h - 1) (by omega)
    unfold ThumbPop.PopStoreLayout
    rw [hslot, hsub]
    exact ⟨by omega, by omega, by omega⟩
  have hge : (1 : Word) ≤ height := by change 1 ≤ height.toNat; omega
  have hn : height ≠ 0 := by
    intro he
    rw [he] at hlen
    change 0 = pre.length + 2 at hlen
    omega
  have hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height addr scratch.toNat :=
    fun h => layout height scratch.toNat h (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hsecond : height - 1 ≠ 0 →
      ThumbPop.PopStoreLayout base (height - 1) addr (scratch.toNat + 32) := by
    intro h
    apply layout _ _ h _ (by omega) (by omega)
    rw [BitVec.toNat_sub_of_le hge]
    omega
  let p := pop2 mem base height scratch.toNat
  have hp : p.height.toNat = pre.length := (ThumbPop.pop2_success mem base height scratch.toNat
    pre second top hlen hfit hscratch (hstack ▸ hmatch)).2.1
  let dst := (ThumbPush.slotAddress base p.height).toNat
  have hdst : dst = base.toNat + 32 * pre.length :=
    (ThumbPush.slotAddress_toNat base p.height (by omega)).trans (by rw [hp])
  have hd : addr + 4 ≤ dst ∨ dst + 32 ≤ addr := by omega
  have hpush : let q := ThumbPop.pop2Store mem base height addr scratch.toNat
      let pushDst := (ThumbPush.slotAddress base q.height).toNat
      addr + 4 ≤ pushDst ∨ pushDst + 32 ≤ addr := by
    rw [ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond, ite_eq_right hn]
    exact hd
  have hordered := frameBodyFromFrame_eq mem readable frame base height cap scratch prod hh hb hc hs
    ha hr (by omega) hframe hproduct hother hfirst hsecond hpush
  let r := stackBody mem base height cap scratch.toNat prod
  have hstore := frameResult_eq_stackBody mem base height cap addr scratch.toNat prod
    hfirst hsecond haddr ht hprod
    ⟨show dst + 32 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ dst by omega, hd⟩
  change _ = (if height = 0 then r else ThumbAddMemory.saveHeight r addr) at hstore
  rw [ite_eq_right hn] at hstore
  have hbody := hordered.trans (congrArg some hstore)
  obtain ⟨m', hstep, hnext, hstatus, hlen', hstack'⟩ := stackBody_agrees m hrun hpc hop
    mem base height cap scratch.toNat prod pre second top hstack hlen hcap hfit hscratch hprod hprodStack hmatch
  obtain ⟨_, stk, _, _, hvals, _, _, hstep'⟩ :=
    StopRefinement.reference_mul_exact m hrun hpc hop pre second top hstack
  have hfinal := congrArg (fun x : evm_ref.Status × evm_ref.Machine => x.2.stack.val.length)
    (RustM.ok_injective (hstep.symm.trans hstep'))
  change m'.stack.val.length = stk.val.length at hfinal
  rw [hvals, List.length_append, List.length_singleton] at hfinal
  refine ⟨m', ThumbAddMemory.saveHeight r addr, hbody, hstep, hnext, hstatus, hlen', ?_, ?_⟩
  · change ThumbMemory.wordView (ThumbMemory.storeWord r.mem addr r.height) readable (frame + 36) = _
    rw [ThumbMemory.wordView_storeWord _ _ _ _ ha hr]
    simp only [ThumbAddMemory.saveHeight, ThumbReturn.writeWord, ite_true]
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
      hframeStack.elim (fun h => Or.inr (Nat.le_trans h hq₀)) (fun h => Or.inl (Nat.lt_of_lt_of_le hq₁ h))
    change ThumbMemory.storeWord r.mem addr r.height q = _
    rw [ThumbMemory.storeWord_outside _ _ _ _ hout]
    exact hstack' i word hw j

/-- For a short stack neither the product address nor the capacity affects
MUL. The frame result preserves the singleton pop's exact writes. -/
theorem ordered_underflow (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height scratch : Word) (prod : Nat)
    (hlen : height.toNat = m.stack.val.length) (hshort : m.stack.val.length < 2)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hsep : ∀ a ∈ [frame + 28, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ a.toNat)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height (frame + 36).toNat scratch.toNat) :
    let after := if height = 0 then mem else ThumbMemory.storeWord
      (copy mem scratch.toNat base.toNat 32) (frame + 36).toNat 0
    frameBodyFromFrame mem readable frame prod = some ⟨3, 0, after⟩ ∧
      ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.pc = m.pc ∧ m'.stack.val = [] := by
  dsimp only
  have hp := ThumbPop.pop2FromFrame_short mem readable frame base height scratch hh hb hs ha hr
    hfit hsep hfirst (hlen ▸ hshort)
  refine ⟨frameBodyFromFrame_pop_error _ _ _ _ _ hp (show (3 : Word) ≠ 0 by decide), ?_⟩
  obtain ⟨_, hstk, hstep⟩ := StopRefinement.reference_mul_underflow m hrun hpc hop hshort
  exact ⟨_, hstep, rfl, hstk⟩

end PicoEvm.ThumbMulStack
