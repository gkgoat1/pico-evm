module

public import EvmRef.Verification.ThumbMul
public import EvmRef.Verification.ThumbByteLoop

@[expose] public section

namespace PicoEvm.ThumbMulMemory

open ThumbByteLoop (Memory store)
open ThumbMul (rippleDigit ripple rippleAt)

/-- Read a contiguous byte buffer in ascending address order. -/
def readBytes (mem : Memory) (addr : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => mem addr :: readBytes mem (addr + 1) n

@[simp] theorem readBytes_length (mem : Memory) (addr n : Nat) :
    (readBytes mem addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

private theorem readBytes_congr (mem other : Memory) (addr n : Nat)
    (h : ∀ q, addr ≤ q → q < addr + n → mem q = other q) :
    readBytes mem addr n = readBytes other addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    rw [readBytes, readBytes, h addr (by omega) (by omega)]
    rw [ih (addr + 1) (fun q h₁ h₂ => h q (by omega) (by omega))]

/-- `evm_ripple` from the current byte to the end of the buffer. The count
represents the remaining space before the cursor reaches 64. Addresses
are natural numbers on the non-wrapping, successful-access path. -/
def rippleMem (mem : Memory) (addr : Nat) : Nat → Nat → Memory
  | 0, _ => mem
  | n + 1, c => if c = 0 then mem else
    let d := rippleDigit (mem addr) c
    rippleMem (store mem addr d.1) (addr + 1) n d.2

/-- No byte outside the visited suffix can change. -/
theorem rippleMem_outside (mem : Memory) (addr n c q : Nat)
    (h : q < addr ∨ addr + n ≤ q) : rippleMem mem addr n c q = mem q := by
  induction n generalizing mem addr c with
  | zero => rfl
  | succ n ih =>
    by_cases hz : c = 0
    · simp only [rippleMem, ite_eq_left hz]
    · rw [rippleMem, ite_eq_right hz, ih _ _ _ (by omega)]
      exact ite_eq_right (by omega)

/-- Each byte of the memory suffix reflects the corresponding ripple digit. -/
theorem rippleMem_reads (mem : Memory) (addr n c : Nat) :
    readBytes (rippleMem mem addr n c) addr n = ripple (readBytes mem addr n) c := by
  induction n generalizing mem addr c with
  | zero => rfl
  | succ n ih =>
    by_cases hz : c = 0
    · simp only [rippleMem, ite_eq_left hz, readBytes, ripple]
    · let d := rippleDigit (mem addr) c
      let updated := store mem addr d.1
      have head : rippleMem updated (addr + 1) n d.2 addr = d.1 :=
        (rippleMem_outside updated (addr + 1) n d.2 addr (Or.inl (by omega))).trans (ite_eq_left rfl)
      have keep : readBytes updated (addr + 1) n = readBytes mem (addr + 1) n := by
        apply readBytes_congr
        intro q hq _
        exact ite_eq_right (by omega)
      have hh := ih updated (addr + 1) d.2
      rw [keep] at hh
      simp only [rippleMem, ite_eq_right hz, readBytes, ripple]
      change rippleMem updated (addr + 1) n d.2 addr ::
        readBytes (rippleMem updated (addr + 1) n d.2) (addr + 1) n =
        d.1 :: ripple (readBytes mem (addr + 1) n) d.2
      rw [head, hh]

/-- The complete buffer view preserves the prefix before the entry cursor. -/
theorem rippleMem_at (mem : Memory) (base n i c : Nat) (hi : i ≤ n) :
    readBytes (rippleMem mem (base + i) (n - i) c) base n = rippleAt (readBytes mem base n) i c := by
  induction i generalizing base n with
  | zero => simpa only [Nat.add_zero, Nat.sub_zero, rippleAt] using rippleMem_reads mem base n c
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have haddr : base + (i + 1) = (base + 1) + i := by omega
      rw [readBytes, readBytes, rippleAt, Nat.succ_sub_succ_eq_sub, haddr,
        ih (base + 1) n (by omega)]
      rw [rippleMem_outside _ _ _ _ _ (Or.inl (by omega))]

/-- A cursor at or beyond 64 returns without touching memory. -/
theorem rippleMem_end (mem : Memory) (base i c : Nat) (hi : 64 ≤ i) :
    rippleMem mem (base + i) (64 - i) c = mem := by
  rw [Nat.sub_eq_zero_of_le hi]
  rfl

end PicoEvm.ThumbMulMemory
