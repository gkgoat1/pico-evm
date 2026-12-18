module

public import EvmRef.Verification.ThumbMulStack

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

end PicoEvm.ThumbMulAbi
