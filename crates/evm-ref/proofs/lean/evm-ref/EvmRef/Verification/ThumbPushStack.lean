import EvmRef.Verification.ThumbPushWord
import EvmRef.Verification.ThumbMemory
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbStackStage

open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbPushStack

/-- Appending a 32-byte word to the stack relation. Used by every opcode whose
result is pushed from scratch. -/
theorem stackMatch_append (mem : PicoEvm.ThumbByteLoop.Memory) (base : Nat)
    (pre : List PicoEvm.AddReference.WordBytes) (w : PicoEvm.AddReference.WordBytes)
    (hm : PicoEvm.ThumbPush.StackMatch mem base pre)
    (hn : ∀ j : Fin 32, mem (base + 32 * pre.length + j.val) = (w.val[j.val]'(by simp)).bv) :
    PicoEvm.ThumbPush.StackMatch mem base (pre ++ [w]) := by
  intro i x hx j
  rw [List.getElem?_append] at hx
  by_cases hi : i < pre.length
  · rw [if_pos hi] at hx
    rw [List.getElem?_eq_getElem hi] at hx
    have hxi : pre[i]'(hi) = x := Option.some.inj hx
    rw [← hxi]
    exact hm i (pre[i]'(hi)) (List.getElem?_eq_getElem hi) j
  · rw [if_neg hi] at hx
    have hge : pre.length ≤ i := Nat.not_lt.mp hi
    have hlen : (pre ++ [w]).length = pre.length + 1 := by simp
    have hix : i - pre.length < 1 := by
      rw [List.getElem?_eq_some_iff] at hx
      simpa using hx.1
    have heq : i = pre.length := by omega
    subst heq
    have hx' : x = w := by
      have h0 : ([w] : List PicoEvm.AddReference.WordBytes)[pre.length - pre.length]? = some x := by
        simpa using hx
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0.symm
    subst hx'
    exact hn j

end PicoEvm.ThumbPushStack

namespace PicoEvm.ThumbPushStack

/-- A successful `push_word` appends the source word to the stack relation when
the written slot lies past the live stack and the height field is disjoint
from both the slot and the live stack. -/
theorem pushWord_stack (mem : PicoEvm.ThumbByteLoop.Memory) (frame : Word) (src : Nat)
    (height cap base : Word) (pre : List PicoEvm.AddReference.WordBytes)
    (w : PicoEvm.AddReference.WordBytes)
    (hh : PicoEvm.ThumbMemory.load mem (frame + PicoEvm.ThumbPushWord.heightOff).toNat = height)
    (hc : PicoEvm.ThumbMemory.load mem (frame + PicoEvm.ThumbPushWord.capOff).toNat = cap)
    (hb : PicoEvm.ThumbMemory.load mem (frame + PicoEvm.ThumbPushWord.baseOff).toNat = base)
    (hroom : ¬ cap ≤ height)
    (hlen : height.toNat = pre.length)
    (hfit : base.toNat + 32 * (pre.length + 1) < 2^32)
    (hsep : (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤ src ∨
      src + 32 ≤ (PicoEvm.ThumbPush.slotAddress base height).toNat)
    (hhF : (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤
        (frame + PicoEvm.ThumbPushWord.heightOff).toNat ∨
      (frame + PicoEvm.ThumbPushWord.heightOff).toNat + 4 ≤
        (PicoEvm.ThumbPush.slotAddress base height).toNat)
    (hhS : (frame + PicoEvm.ThumbPushWord.heightOff).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * pre.length ≤ (frame + PicoEvm.ThumbPushWord.heightOff).toNat)
    (hstack : PicoEvm.ThumbPush.StackMatch mem base.toNat pre)
    (hsrc : ∀ j : Fin 32, mem (src + j.val) = (w.val[j.val]'(by simp)).bv) :
    ∃ r, PicoEvm.ThumbPushWord.pushWord mem frame src = some r ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat (pre ++ [w]) := by
  let after := PicoEvm.ThumbByteLoop.copy mem
    (PicoEvm.ThumbPush.slotAddress base height).toNat src 32
  let r : PicoEvm.ThumbPushWord.Result :=
    PicoEvm.ThumbPushWord.saveWord ⟨0, height + 1, after⟩
      (frame + PicoEvm.ThumbPushWord.heightOff).toNat
  have hr : PicoEvm.ThumbPushWord.pushWord mem frame src = some r :=
    PicoEvm.ThumbPushWord.pushWord_success mem frame src height cap base hh hc hb hroom
  refine ⟨r, hr, ?_⟩
  have hslot : (PicoEvm.ThumbPush.slotAddress base height).toNat = base.toNat + 32 * pre.length := by
    have hf : base.toNat + 32 * height.toNat < 2^32 := by omega
    rw [PicoEvm.ThumbPush.slotAddress_toNat base height hf, hlen]
  have hlive : ∀ (i : Nat), i < pre.length → ∀ j : Fin 32,
      base.toNat + 32 * i + j.val < (PicoEvm.ThumbPush.slotAddress base height).toNat ∨
        (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤ base.toNat + 32 * i + j.val := by
    intro i hli j
    rw [hslot]
    have hj := j.isLt
    have : 32 * i + j.val < 32 * pre.length := by omega
    omega
  have hliveF : ∀ (i : Nat), i < pre.length → ∀ j : Fin 32,
      base.toNat + 32 * i + j.val < (frame + PicoEvm.ThumbPushWord.heightOff).toNat ∨
        (frame + PicoEvm.ThumbPushWord.heightOff).toNat + 4 ≤ base.toNat + 32 * i + j.val := by
    intro i hli j
    unfold PicoEvm.ThumbPushWord.heightOff at hhS ⊢
    have hj := j.isLt
    have hlt : base.toNat + 32 * i + j.val < base.toNat + 32 * pre.length := by omega
    rcases hhS with h | h <;> omega
  have hslotF : ∀ j : Fin 32,
      base.toNat + 32 * pre.length + j.val < (frame + PicoEvm.ThumbPushWord.heightOff).toNat ∨
        (frame + PicoEvm.ThumbPushWord.heightOff).toNat + 4 ≤
          base.toNat + 32 * pre.length + j.val := by
    intro j
    unfold PicoEvm.ThumbPushWord.heightOff at hhF ⊢
    rw [← hslot]
    exact hhF.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  apply stackMatch_append
  · intro i x hx j
    have hli : i < pre.length := by
      rw [List.getElem?_eq_some_iff] at hx
      exact hx.1
    have hkeep : r.mem (base.toNat + 32 * i + j.val) = mem (base.toNat + 32 * i + j.val) := by
      show PicoEvm.ThumbMemory.storeWord after
        (frame + PicoEvm.ThumbPushWord.heightOff).toNat (height + 1)
        (base.toNat + 32 * i + j.val) = _
      rw [PicoEvm.ThumbMemory.storeWord_outside _ _ _ _ (hliveF i hli j)]
      exact PicoEvm.ThumbByteLoop.copy_outside _ _ _ _ _ (hlive i hli j)
    rw [hkeep]
    exact hstack i x hx j
  · intro j
    show PicoEvm.ThumbMemory.storeWord after
        (frame + PicoEvm.ThumbPushWord.heightOff).toNat (height + 1)
        (base.toNat + 32 * pre.length + j.val) = (w.val[j.val]'(by simp)).bv
    rw [PicoEvm.ThumbMemory.storeWord_outside _ _ _ _ (hslotF j)]
    show PicoEvm.ThumbByteLoop.copy mem (PicoEvm.ThumbPush.slotAddress base height).toNat src 32
        (base.toNat + 32 * pre.length + j.val) = _
    rw [PicoEvm.ThumbByteLoop.copy_at _ _ _ _ _ hsep]
    have hinside : (PicoEvm.ThumbPush.slotAddress base height).toNat ≤
        base.toNat + 32 * pre.length + j.val ∧
        base.toNat + 32 * pre.length + j.val <
          (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 := by
      rw [hslot]; have := j.isLt; omega
    rw [ite_eq_left hinside]
    have hidx : (PicoEvm.ThumbPush.slotAddress base height).toNat ≤
        base.toNat + 32 * pre.length + j.val ∧
        base.toNat + 32 * pre.length + j.val <
          (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 := hinside
    have hsub : src + (base.toNat + 32 * pre.length + j.val -
        (PicoEvm.ThumbPush.slotAddress base height).toNat) = src + j.val := by
      rw [hslot]; omega
    rw [hsub]
    exact hsrc j

end PicoEvm.ThumbPushStack

namespace PicoEvm.ThumbPushStack

/-- Frame-level push appends the word read from `src` to the stack relation. -/
theorem pushFromFrame_stack (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame : Word) (scratch : Word)
    (height cap base : Word) (pre : List PicoEvm.AddReference.WordBytes)
    (w : PicoEvm.AddReference.WordBytes)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hroom : ¬ cap ≤ height)
    (hlen : height.toNat = pre.length)
    (hfit : base.toNat + 32 * (pre.length + 1) < 2^32)
    (hsep : (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤ scratch.toNat ∨
      scratch.toNat + 32 ≤ (PicoEvm.ThumbPush.slotAddress base height).toNat)
    (hhF : (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤ (frame + 36).toNat ∨
      (frame + 36).toNat + 4 ≤ (PicoEvm.ThumbPush.slotAddress base height).toNat)
    (hhS : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * pre.length ≤ (frame + 36).toNat)
    (hstack : PicoEvm.ThumbPush.StackMatch mem base.toNat pre)
    (hsrc : ∀ j : Fin 32, mem (scratch.toNat + j.val) = (w.val[j.val]'(by simp)).bv) :
    ∃ b, PicoEvm.ThumbAddMemory.pushFromFrame mem readable frame scratch = some b ∧
      PicoEvm.ThumbPush.StackMatch b.mem base.toNat (pre ++ [w]) := by
  have hd : let dst := (PicoEvm.ThumbPush.slotAddress base height).toNat
      (frame + 36).toNat + 4 ≤ dst ∨ dst + 32 ≤ (frame + 36).toNat := by
    dsimp only
    exact hhF.elim (fun h => Or.inr h) (fun h => Or.inl h)
  have h_eq := PicoEvm.ThumbAddMemory.pushFromFrame_eq mem readable frame scratch base height cap
    hh hc (fun _ => hb) hd
  have hloadH : PicoEvm.ThumbMemory.load mem (frame + PicoEvm.ThumbPushWord.heightOff).toNat = height := by
    unfold PicoEvm.ThumbPushWord.heightOff
    exact PicoEvm.ThumbMemory.load_of_wordView mem readable (frame + 36) height hh
  have hloadC : PicoEvm.ThumbMemory.load mem (frame + PicoEvm.ThumbPushWord.capOff).toNat = cap := by
    unfold PicoEvm.ThumbPushWord.capOff
    exact PicoEvm.ThumbMemory.load_of_wordView mem readable (frame + 32) cap hc
  have hloadB : PicoEvm.ThumbMemory.load mem (frame + PicoEvm.ThumbPushWord.baseOff).toNat = base := by
    unfold PicoEvm.ThumbPushWord.baseOff
    exact PicoEvm.ThumbMemory.load_of_wordView mem readable (frame + 28) base hb
  obtain ⟨r, hpr, hstackR⟩ := pushWord_stack mem frame scratch.toNat height cap base pre w
    hloadH hloadC hloadB hroom hlen hfit hsep hhF hhS hstack hsrc
  refine ⟨_, h_eq, ?_⟩
  have hbr : (if cap ≤ height then
      (⟨4, height, mem⟩ : PicoEvm.ThumbPop.Outcome)
      else PicoEvm.ThumbAddMemory.saveHeight
        ⟨0, height + 1, PicoEvm.ThumbByteLoop.copy mem
          (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32⟩
        (frame + 36).toNat).mem
      = (PicoEvm.ThumbAddMemory.saveHeight
        ⟨0, height + 1, PicoEvm.ThumbByteLoop.copy mem
          (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32⟩
        (frame + 36).toNat).mem := by
    rw [ite_eq_right hroom]
  rw [hbr]
  have hmemR : r.mem = (PicoEvm.ThumbAddMemory.saveHeight
      ⟨0, height + 1, PicoEvm.ThumbByteLoop.copy mem
        (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32⟩
      (frame + 36).toNat).mem := by
    simp only [PicoEvm.ThumbPushWord.pushWord_success mem frame scratch.toNat height cap base
      hloadH hloadC hloadB hroom, PicoEvm.ThumbPushWord.saveWord,
      PicoEvm.ThumbAddMemory.saveHeight] at hpr ⊢
    exact (congrArg (fun x => x.mem) (Option.some.inj hpr)).symm
  rw [← hmemR]
  exact hstackR

end PicoEvm.ThumbPushStack
