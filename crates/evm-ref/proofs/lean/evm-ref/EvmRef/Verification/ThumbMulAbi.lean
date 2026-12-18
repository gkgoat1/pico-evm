module

public import EvmRef.Verification.ThumbMulMemory

@[expose] public section

namespace PicoEvm.ThumbMulAbi

open ThumbReturn (Word)

/-- SP at the call to `evm_u256_mul` is SP after `evm_binop` saves two words.
`PRO` saves five words and reserves one pad; the wrapper then reserves 64 bytes. -/
def callSp (handlerSp : Word) : Word := handlerSp - 8

def productSp (handlerSp : Word) : Word := callSp handlerSp - 24 - 64

/-- `evm_u256_mul_full` saves five words, pads, and reserves two local words.
Both of its leaf calls (`evm_bzero`, `evm_ripple`) use just `PRO`. -/
def fullSp (handlerSp : Word) : Word := productSp handlerSp - 24 - 8

def deepestSp (handlerSp : Word) : Word := fullSp handlerSp - 24

/-- No stack address wraps given 152 bytes of address space below handler
entry SP. The separately allocated product is below all wrapper saves. -/
theorem layout (handlerSp : Word) (h : 152 ≤ handlerSp.toNat) :
    (callSp handlerSp).toNat = handlerSp.toNat - 8 ∧
    (productSp handlerSp).toNat = handlerSp.toNat - 96 ∧
    (fullSp handlerSp).toNat = handlerSp.toNat - 128 ∧
    (deepestSp handlerSp).toNat = handlerSp.toNat - 152 ∧
    (productSp handlerSp).toNat + 64 + 24 = (callSp handlerSp).toNat := by
  have sub (x : Word) (n : Nat) (hn : n ≤ x.toNat) :
      (x - BitVec.ofNat 32 n).toNat = x.toNat - n := by
    have hf : n < 2^32 := Nat.lt_of_le_of_lt hn x.isLt
    have hv : (BitVec.ofNat 32 n).toNat = n := Nat.mod_eq_of_lt hf
    rw [BitVec.toNat_sub_of_le (show (BitVec.ofNat 32 n).toNat ≤ x.toNat by rw [hv]; exact hn), hv]
  have hc : (callSp handlerSp).toNat = handlerSp.toNat - 8 := sub _ 8 (by omega)
  have hw : (callSp handlerSp - 24).toNat = handlerSp.toNat - 32 :=
    (sub _ 24 (by omega)).trans (by omega)
  have hp : (productSp handlerSp).toNat = handlerSp.toNat - 96 :=
    (sub _ 64 (by omega)).trans (by omega)
  have hf : (productSp handlerSp - 24).toNat = handlerSp.toNat - 120 :=
    (sub _ 24 (by omega)).trans (by omega)
  have hl : (fullSp handlerSp).toNat = handlerSp.toNat - 128 :=
    (sub _ 8 (by omega)).trans (by omega)
  have hb : (deepestSp handlerSp).toNat = handlerSp.toNat - 152 :=
    (sub _ 24 (by omega)).trans (by omega)
  exact ⟨hc, hp, hl, hb, by omega⟩

/-- Every modeled call boundary retains the AAPCS eight-byte SP alignment. -/
theorem aligned_calls (handlerSp : Word) (h : 152 ≤ handlerSp.toNat)
    (ha : handlerSp.toNat % 8 = 0) :
    (callSp handlerSp).toNat % 8 = 0 ∧ (productSp handlerSp).toNat % 8 = 0 ∧
    (fullSp handlerSp).toNat % 8 = 0 ∧ (deepestSp handlerSp).toNat % 8 = 0 := by
  obtain ⟨hc, hp, hf, hd, _⟩ := layout handlerSp h
  rw [hc, hp, hf, hd]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- An external region disjoint from the reserved native stack is disjoint
from the product buffer. The upper boundary is the handler's entry SP. -/
theorem product_disjoint (handlerSp : Word) (h : 152 ≤ handlerSp.toNat) (addr len : Nat)
    (hsep : addr + len ≤ (deepestSp handlerSp).toNat ∨ handlerSp.toNat ≤ addr) :
    addr + len ≤ (productSp handlerSp).toNat ∨ (productSp handlerSp).toNat + 64 ≤ addr := by
  obtain ⟨_, hp, _, hd, _⟩ := layout handlerSp h
  rw [hd] at hsep
  rw [hp]
  omega

/-- Byte-memory projection of the wrapper's `PRO`, addressed from the
end of the 64-byte product and its four-byte pad. `BL` itself saves no bytes. -/
def wrapperSave (mem : ThumbByteLoop.Memory) (handlerSp : Word) (saved : ThumbReturn.Saved) :
    ThumbByteLoop.Memory :=
  ThumbMemory.storeWords mem ((productSp handlerSp).toNat + 68)
    [saved.r4, saved.r5, saved.r6, saved.r7, saved.lr]

/-- The active wrapper save area does not interfere with the output or
product writes. Each saved register remains readable by the wrapper `EPI`.
The inner call's save traffic below the product is not executed here. -/
theorem wrapper_saves_survive (mem : ThumbByteLoop.Memory) (readable : Word → Bool)
    (handlerSp : Word) (saved : ThumbReturn.Saved) (dst a b : Nat)
    (hsp : 152 ≤ handlerSp.toNat) (halign : handlerSp.toNat % 8 = 0)
    (hd : dst + 32 ≤ (deepestSp handlerSp).toNat ∨ handlerSp.toNat ≤ dst)
    (hr : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word),
      readable (productSp handlerSp + 64 + i) = true) :
    let prod := (productSp handlerSp).toNat
    let after := ThumbMulMemory.lowMem (wrapperSave mem handlerSp saved) prod dst a b
    ThumbReturn.stackMatch (ThumbMemory.wordView after readable) (productSp handlerSp + 64) saved := by
  let prod := (productSp handlerSp).toNat
  let after := ThumbMulMemory.lowMem (wrapperSave mem handlerSp saved) prod dst a b
  obtain ⟨_, hp, _, hl, _⟩ := layout handlerSp hsp
  change prod = handlerSp.toNat - 96 at hp
  rw [hl] at hd
  have readSaved (i : Nat) (hi : i < 5) (w : Word)
      (hw : [saved.r4, saved.r5, saved.r6, saved.r7, saved.lr][i]? = some w) :
      ThumbMemory.wordView after readable (productSp handlerSp + 64 + BitVec.ofNat 32 (4 + 4 * i)) = some w := by
    let offset := BitVec.ofNat 32 (4 + 4 * i)
    let addr := productSp handlerSp + 64 + offset
    have hoff : offset.toNat = 4 + 4 * i := Nat.mod_eq_of_lt (by omega)
    have haddr : addr.toNat = prod + 68 + 4 * i := by
      dsimp only [addr]
      rw [BitVec.toNat_add, BitVec.toNat_add, hoff]
      change ( (prod + 64) % 2^32 + (4 + 4 * i)) % 2^32 = _
      have hb := handlerSp.isLt
      rw [Nat.mod_eq_of_lt (show prod + 64 < 2^32 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have ha : ThumbReturn.aligned addr := by
      change addr.toNat % 4 = 0
      rw [haddr]
      omega
    have hm : offset ∈ ([4, 8, 12, 16, 20] : List Word) := by
      have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases casesI with rfl | rfl | rfl | rfl | rfl <;> decide
    have hread := hr offset hm
    change readable addr = true at hread
    change ThumbMemory.wordView after readable addr = some w
    have he : ThumbMemory.wordView after readable addr =
        ThumbMemory.wordView (wrapperSave mem handlerSp saved) readable addr := by
      apply ThumbMemory.wordView_congr
      intro j hj
      rw [haddr]
      exact ThumbMulMemory.lowMem_outside _ _ _ _ _ _ (by omega) (by omega)
    rw [he]
    unfold ThumbMemory.wordView
    rw [ite_eq_left ⟨ha, hread⟩, haddr]
    exact congrArg some (ThumbMemory.load_storeWords _ _ _ _ _ hw)
  exact ⟨readSaved 0 (by decide) _ rfl, readSaved 1 (by decide) _ rfl,
    readSaved 2 (by decide) _ rfl, readSaved 3 (by decide) _ rfl, readSaved 4 (by decide) _ rfl⟩

structure WrapperReturn where
  pc : Word
  sp : Word
  r4 : Word
  r5 : Word
  r6 : Word
  r7 : Word

/-- Project `add sp,#64; EPI` from the product-buffer SP. A tagged return
and readable, aligned save slots are required. No memory is written. -/
def wrapperReturn (mem : ThumbReturn.Memory) (prodSp : Word) : Option WrapperReturn := do
  let padded := prodSp + 64
  if ThumbReturn.aligned padded then
    let r4 ← mem (padded + 4)
    let r5 ← mem (padded + 8)
    let r6 ← mem (padded + 12)
    let r7 ← mem (padded + 16)
    let lr ← mem (padded + 20)
    if lr.getLsbD 0 then
      some ⟨lr &&& 0xfffffffe, padded + 24, r4, r5, r6, r7⟩
    else none
  else none

/-- After the projected MUL writes, its own save-and-return sequence
restores r4–r7 and the SP at the call, and returns to the tagged LR. -/
theorem wrapper_returns (mem : ThumbByteLoop.Memory) (readable : Word → Bool)
    (handlerSp : Word) (saved : ThumbReturn.Saved) (dst a b : Nat)
    (hsp : 152 ≤ handlerSp.toNat) (halign : handlerSp.toNat % 8 = 0)
    (hd : dst + 32 ≤ (deepestSp handlerSp).toNat ∨ handlerSp.toNat ≤ dst)
    (hr : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word),
      readable (productSp handlerSp + 64 + i) = true)
    (htag : saved.lr.getLsbD 0 = true) :
    let prod := productSp handlerSp
    let after := ThumbMulMemory.lowMem (wrapperSave mem handlerSp saved) prod.toNat dst a b
    wrapperReturn (ThumbMemory.wordView after readable) prod =
      some ⟨saved.lr &&& 0xfffffffe, callSp handlerSp, saved.r4, saved.r5, saved.r6, saved.r7⟩ := by
  obtain ⟨_, hp, _, _, _⟩ := layout handlerSp hsp
  have hcancel : productSp handlerSp + 64 + 24 = callSp handlerSp := by
    simp only [productSp, BitVec.sub_add_cancel]
  have haligned : ThumbReturn.aligned (productSp handlerSp + 64) := by
    change (productSp handlerSp + 64).toNat % 4 = 0
    rw [BitVec.toNat_add]
    have h64 : (64 : Word).toNat = 64 := rfl
    have hfit : (productSp handlerSp).toNat + 64 < 2^32 := by
      have := handlerSp.isLt
      omega
    rw [h64, Nat.mod_eq_of_lt hfit]
    omega
  obtain ⟨h4, h5, h6, h7, hlr⟩ := wrapper_saves_survive mem readable handlerSp saved dst a b hsp halign hd hr
  dsimp only [wrapperReturn]
  rw [ite_eq_left haligned]
  simp only [Bind.bind, Option.bind, h4, h5, h6, h7, hlr, htag, ite_true, hcancel]

end PicoEvm.ThumbMulAbi
