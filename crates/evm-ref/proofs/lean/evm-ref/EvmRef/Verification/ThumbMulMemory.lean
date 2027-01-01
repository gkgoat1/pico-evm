module

public import EvmRef.Verification.MulReference
public import EvmRef.Verification.ThumbMemory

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

/-- Load a big-endian operand in the descending order used by the loops. -/
def descending (mem : Memory) (base : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => mem (base + n) :: descending mem base n

private theorem descending_congr (mem other : Memory) (base n : Nat)
    (h : ∀ q, base ≤ q → q < base + n → mem q = other q) :
    descending mem base n = descending other base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descending, descending, h _ (by omega) (by omega), ih (fun q h₁ h₂ => h q h₁ (by omega))]

/-- A single partial product update, starting at accumulator index `i`. -/
def addAt (mem : Memory) (prod i c : Nat) : Memory :=
  rippleMem mem (prod + i) (64 - i) c

theorem addAt_outside (mem : Memory) (prod i c q : Nat) (hq : q < prod ∨ prod + 64 ≤ q) :
    addAt mem prod i c q = mem q := by
  by_cases hi : 64 ≤ i
  · exact congrFun (rippleMem_end mem prod i c hi) q
  · apply rippleMem_outside
    omega

/-- One inner loop reads the left byte afresh and visits the right operand
from its lowest byte towards its highest byte. -/
def rowMem (mem : Memory) (prod a b : Nat) : Nat → Nat → Memory
  | 0, _ => mem
  | n + 1, i => rowMem
      (addAt mem prod i (ThumbMul.byteProduct (mem a) (mem (b + n)))) prod a b n (i + 1)

theorem rowMem_outside (mem : Memory) (prod a b n i q : Nat) (hq : q < prod ∨ prod + 64 ≤ q) :
    rowMem mem prod a b n i q = mem q := by
  induction n generalizing mem i with
  | zero => rfl
  | succ n ih =>
    rw [rowMem, ih]
    exact addAt_outside _ _ _ _ _ hq

/-- When neither operand overlaps the product buffer, the checked arithmetic
row applies to the original operands and the entry buffer. -/
theorem rowMem_reads (mem : Memory) (prod a b n i : Nat)
    (ha : a < prod ∨ prod + 64 ≤ a)
    (hb : b + n ≤ prod ∨ prod + 64 ≤ b) (hi : i + n ≤ 64) :
    readBytes (rowMem mem prod a b n i) prod 64 =
      ThumbMul.productRow (mem a) (descending mem b n) (readBytes mem prod 64) i := by
  induction n generalizing mem i with
  | zero => rfl
  | succ n ih =>
    let c := ThumbMul.byteProduct (mem a) (mem (b + n))
    let next := addAt mem prod i c
    have h := ih next (i + 1) (by omega) (by omega)
    have hleft : next a = mem a := addAt_outside _ _ _ _ _ ha
    have hright : descending next b n = descending mem b n := by
      apply descending_congr
      intro q hq hq'
      exact addAt_outside _ _ _ _ _ (by omega)
    have hacc : readBytes next prod 64 = rippleAt (readBytes mem prod 64) i c :=
      rippleMem_at _ _ _ _ _ (by omega)
    rw [hleft, hright, hacc] at h
    exact h

/-- Outer loop of `evm_u256_mul_full`, with its right operand fixed at 32 bytes. -/
def rowsMem (mem : Memory) (prod a b : Nat) : Nat → (Nat → Memory)
  | 0 => fun _ => mem
  | n + 1 => fun i => rowsMem (rowMem mem prod (a + n) b 32 i) prod a b n (i + 1)

theorem rowsMem_unfold (mem : Memory) (prod a b n i : Nat) :
    rowsMem mem prod a b (n + 1) i =
      rowsMem (rowMem mem prod (a + n) b 32 i) prod a b n (i + 1) := by
  delta rowsMem
  rw [Nat.brecOn]

theorem rowsMem_outside (mem : Memory) (prod a b n i q : Nat) (hq : q < prod ∨ prod + 64 ≤ q) :
    rowsMem mem prod a b n i q = mem q := by
  induction n generalizing mem i with
  | zero => rfl
  | succ n ih =>
    rw [rowsMem_unfold]
    exact (ih _ _).trans (rowMem_outside mem prod (a + n) b 32 i q hq)

theorem rowsMem_reads (mem : Memory) (prod a b n i : Nat)
    (ha : a + n ≤ prod ∨ prod + 64 ≤ a)
    (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b) (hi : i + n ≤ 32) :
    readBytes (rowsMem mem prod a b n i) prod 64 =
      ThumbMul.productRows (descending mem b 32) (descending mem a n) (readBytes mem prod 64) i := by
  induction n generalizing mem i with
  | zero => rfl
  | succ n ih =>
    rw [rowsMem_unfold]
    let next := rowMem mem prod (a + n) b 32 i
    have h := ih next (i + 1) (by omega) (by omega)
    have keep (base len : Nat) (hs : base + len ≤ prod ∨ prod + 64 ≤ base) :
        descending next base len = descending mem base len := by
      apply descending_congr
      intro q hq hq'
      exact rowMem_outside _ _ _ _ _ _ _ (by omega)
    rw [keep b 32 hb, keep a n (by omega), rowMem_reads mem prod (a + n) b 32 i (by omega) hb (by omega)] at h
    exact h

/-- Clear the temporary product and run both multiplication loops. -/
def fullMem (mem : Memory) (prod a b : Nat) : Memory :=
  rowsMem (ThumbByteLoop.zero mem prod 64) prod a b 32 0

/-- The product buffer is the exact checked list product of the entry operands. -/
theorem fullMem_reads (mem : Memory) (prod a b : Nat)
    (ha : a + 32 ≤ prod ∨ prod + 64 ≤ a) (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b) :
    readBytes (fullMem mem prod a b) prod 64 =
      ThumbMul.product (descending mem a 32) (descending mem b 32) := by
  let cleared := ThumbByteLoop.zero mem prod 64
  have keep (base : Nat) (hs : base + 32 ≤ prod ∨ prod + 64 ≤ base) :
      descending cleared base 32 = descending mem base 32 := by
    apply descending_congr
    intro q hq hq'
    exact (ThumbByteLoop.zero_at mem prod 64 q).trans (ite_eq_right (by omega))
  have hz (base n : Nat) : readBytes (fun _ => 0) base n = List.replicate n 0 := by
    induction n generalizing base with
    | zero => rfl
    | succ n ih => rw [readBytes, ih, List.replicate_succ]
  have zeros : readBytes cleared prod 64 = List.replicate 64 0 := by
    rw [← hz prod 64]
    apply readBytes_congr
    intro q hq hq'
    exact (ThumbByteLoop.zero_at mem prod 64 q).trans (ite_eq_left ⟨hq, hq'⟩)
  unfold fullMem
  change readBytes (rowsMem cleared prod a b 32 0) prod 64 = _
  rw [rowsMem_reads _ _ _ _ _ _ ha hb (by decide), keep a ha, keep b hb, zeros]
  rfl

theorem fullMem_outside (mem : Memory) (prod a b q : Nat) (hq : q < prod ∨ prod + 64 ≤ q) :
    fullMem mem prod a b q = mem q := by
  exact (rowsMem_outside _ _ _ _ _ _ _ hq).trans
    ((ThumbByteLoop.zero_at mem prod 64 q).trans (ite_eq_right (by omega)))

private theorem readBytes_take (mem : Memory) (base n k : Nat) (hk : k ≤ n) :
    (readBytes mem base n).take k = readBytes mem base k := by
  induction k generalizing n base with
  | zero => simp [readBytes]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [readBytes, List.take_succ_cons, ih _ _ (by omega : k ≤ n)]

private theorem readBytes_snoc (mem : Memory) (base n : Nat) :
    readBytes mem base (n + 1) = readBytes mem base n ++ [mem (base + n)] := by
  induction n generalizing base with
  | zero => simp [readBytes]
  | succ n ih =>
    rw [readBytes, ih (base + 1), readBytes, List.cons_append]
    rw [show base + 1 + n = base + (n + 1) by omega]

theorem descending_eq_reverse (mem : Memory) (base n : Nat) :
    descending mem base n = (readBytes mem base n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descending, readBytes_snoc, List.reverse_append, ih]
    rfl

/-- The wrapper reads low product bytes in ascending order and writes the
result from its lowest byte to its highest byte (descending addresses). -/
def reverseCopy (mem : Memory) (dst src : Nat) : Nat → Memory
  | 0 => mem
  | n + 1 => reverseCopy (store mem (dst + n) (mem src)) dst (src + 1) n

theorem reverseCopy_outside (mem : Memory) (dst src n q : Nat)
    (h : q < dst ∨ dst + n ≤ q) : reverseCopy mem dst src n q = mem q := by
  induction n generalizing mem src with
  | zero => rfl
  | succ n ih =>
    rw [reverseCopy, ih _ _ (by omega)]
    exact ite_eq_right (by omega)

theorem reverseCopy_reads (mem : Memory) (dst src n : Nat)
    (hsep : dst + n ≤ src ∨ src + n ≤ dst) :
    descending (reverseCopy mem dst src n) dst n = readBytes mem src n := by
  induction n generalizing mem src with
  | zero => rfl
  | succ n ih =>
    let next := store mem (dst + n) (mem src)
    have htail := ih next (src + 1) (by omega)
    have hkeep : readBytes next (src + 1) n = readBytes mem (src + 1) n := by
      apply readBytes_congr
      intro q hq hq'
      exact ite_eq_right (by omega)
    have hhead : reverseCopy next dst (src + 1) n (dst + n) = mem src :=
      (reverseCopy_outside next dst (src + 1) n _ (Or.inr (Nat.le_refl _))).trans (ite_eq_left rfl)
    change reverseCopy next dst (src + 1) n (dst + n) ::
      descending (reverseCopy next dst (src + 1) n) dst n = mem src :: readBytes mem (src + 1) n
    rw [hhead, htail, hkeep]

/-- The wrapper finishes all operand reads before touching the destination. -/
def lowMem (mem : Memory) (prod dst a b : Nat) : Memory :=
  reverseCopy (fullMem mem prod a b) dst prod 32

/-- Only the product buffer and destination may change. -/
theorem lowMem_outside (mem : Memory) (prod dst a b q : Nat)
    (hp : q < prod ∨ prod + 64 ≤ q) (hd : q < dst ∨ dst + 32 ≤ q) :
    lowMem mem prod dst a b q = mem q :=
  (reverseCopy_outside _ _ _ _ _ hd).trans (fullMem_outside _ _ _ _ _ hp)

/-- The destination gets the modular product even when it aliases either
operand. The 64-byte temporary must be separate from both inputs and output. -/
theorem lowMem_reads (mem : Memory) (prod dst a b : Nat)
    (ha : a + 32 ≤ prod ∨ prod + 64 ≤ a) (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b)
    (hd : dst + 32 ≤ prod ∨ prod + 64 ≤ dst) :
    readBytes (lowMem mem prod dst a b) dst 32 =
      ThumbMul.lowProductBE (readBytes mem a 32) (readBytes mem b 32) := by
  have h := reverseCopy_reads (fullMem mem prod a b) dst prod 32 (by omega)
  change descending (lowMem mem prod dst a b) dst 32 = _ at h
  rw [descending_eq_reverse] at h
  have ha' := descending_eq_reverse mem a 32
  have hb' := descending_eq_reverse mem b 32
  have hp := fullMem_reads mem prod a b ha hb
  rw [ha', hb'] at hp
  rw [← readBytes_take (fullMem mem prod a b) prod 64 32 (by decide), hp] at h
  simpa only [List.reverse_reverse, ThumbMul.lowProductBE] using congrArg List.reverse h

/-- Decoding the destination word yields the modular product of the entry words. -/
theorem lowMem_correct (mem : Memory) (prod dst a b : Nat)
    (ha : a + 32 ≤ prod ∨ prod + 64 ≤ a) (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b)
    (hd : dst + 32 ≤ prod ∨ prod + 64 ≤ dst) :
    (BitVec.fromBEBytes (readBytes (lowMem mem prod dst a b) dst 32)).setWidth 256 =
      (BitVec.fromBEBytes (readBytes mem a 32)).setWidth 256 *
        (BitVec.fromBEBytes (readBytes mem b 32)).setWidth 256 := by
  rw [lowMem_reads mem prod dst a b ha hb hd]
  exact ThumbMul.lowProductBE_correct _ _ (readBytes_length ..) (readBytes_length ..)

/-- The projected Thumb writeback and the extracted Rust word operation agree.
The destination may alias either input; only the product buffer must be separate. -/
theorem lowMem_reference (mem : Memory) (prod dst a b : Nat) (x y : AddReference.WordBytes)
    (hx : readBytes mem a 32 = AddReference.bytes x)
    (hy : readBytes mem b 32 = AddReference.bytes y)
    (ha : a + 32 ≤ prod ∨ prod + 64 ≤ a) (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b)
    (hd : dst + 32 ≤ prod ∨ prod + 64 ≤ dst) :
    ∃ out, evm_ref.wrapping_mul x y = Aeneas.Std.RustM.ok out ∧
      (BitVec.fromBEBytes (readBytes (lowMem mem prod dst a b) dst 32)).setWidth 256 =
        AddReference.decode out := by
  obtain ⟨out, hr, hw⟩ := MulReference.wrapping_mul_word x y
  refine ⟨out, hr, ?_⟩
  rw [lowMem_correct mem prod dst a b ha hb hd, hx, hy]
  exact hw.symm

private theorem value_injective (xs ys : List (BitVec 8)) (hlen : xs.length = ys.length)
    (h : ThumbAdd.value xs = ThumbAdd.value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx := x.isLt
      have hy := y.isLt
      simp only [ThumbAdd.value] at h
      have he : x.toNat = y.toNat := by omega
      rw [BitVec.eq_of_toNat_eq he]
      congr 1
      exact ih ys (by simpa using hlen) (by omega)

/-- Equal decoded 32-byte words have equal big-endian byte lists. -/
theorem decoded_bytes_eq (xs ys : List (BitVec 8)) (hx : xs.length = 32) (hy : ys.length = 32)
    (h : (BitVec.fromBEBytes xs).setWidth 256 = (BitVec.fromBEBytes ys).setWidth 256) :
    xs = ys := by
  have hv := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.fromBEBytes, BitVec.toNat_cast,
    AddReference.fromLEBytes_value] at hv
  have hxs : ThumbAdd.value xs.reverse < 2^256 := by
    change ThumbAdd.value xs.reverse < 256^32
    simpa only [List.length_reverse, hx] using ThumbMul.value_lt xs.reverse
  have hys : ThumbAdd.value ys.reverse < 2^256 := by
    change ThumbAdd.value ys.reverse < 256^32
    simpa only [List.length_reverse, hy] using ThumbMul.value_lt ys.reverse
  rw [Nat.mod_eq_of_lt hxs, Nat.mod_eq_of_lt hys] at hv
  have he := value_injective xs.reverse ys.reverse (by simp [hx, hy]) hv
  simpa only [List.reverse_reverse] using congrArg List.reverse he

/-- A successful Rust MUL and the projected Thumb helper agree byte-for-byte. -/
theorem lowMem_reference_bytes (mem : Memory) (prod dst a b : Nat) (x y out : AddReference.WordBytes)
    (hx : readBytes mem a 32 = AddReference.bytes x)
    (hy : readBytes mem b 32 = AddReference.bytes y)
    (ha : a + 32 ≤ prod ∨ prod + 64 ≤ a) (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b)
    (hd : dst + 32 ≤ prod ∨ prod + 64 ≤ dst)
    (hr : evm_ref.wrapping_mul x y = Aeneas.Std.RustM.ok out) :
    readBytes (lowMem mem prod dst a b) dst 32 = AddReference.bytes out := by
  obtain ⟨w, he, hw⟩ := lowMem_reference mem prod dst a b x y hx hy ha hb hd
  have e := Aeneas.Std.RustM.ok_injective (he.symm.trans hr)
  subst out
  exact decoded_bytes_eq _ _ (readBytes_length ..) (by simp [AddReference.bytes]) hw

/-- A contiguous read returns the byte at the corresponding memory address. -/
theorem readBytes_at (mem : Memory) (addr n i : Nat) (hi : i < n) :
    (readBytes mem addr n)[i]'(by simpa using hi) = mem (addr + i) := by
  induction n generalizing addr i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      simp only [readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1) i (by omega)]
      congr 1
      omega

/-- A store outside both operands and the MUL writes cannot affect the
computation. The store can therefore be moved after the helper. -/
theorem lowMem_storeWord (mem : Memory) (prod dst a b addr : Nat) (v : BitVec 32)
    (ha : a + 32 ≤ prod ∨ prod + 64 ≤ a) (hb : b + 32 ≤ prod ∨ prod + 64 ≤ b)
    (haddrA : addr + 4 ≤ a ∨ a + 32 ≤ addr) (haddrB : addr + 4 ≤ b ∨ b + 32 ≤ addr)
    (haddrD : addr + 4 ≤ dst ∨ dst + 32 ≤ addr) (haddrP : addr + 4 ≤ prod ∨ prod + 64 ≤ addr) :
    lowMem (ThumbMemory.storeWord mem addr v) prod dst a b =
      ThumbMemory.storeWord (lowMem mem prod dst a b) addr v := by
  let saved := ThumbMemory.storeWord mem addr v
  have keep (base : Nat) (hs : addr + 4 ≤ base ∨ base + 32 ≤ addr) :
      readBytes saved base 32 = readBytes mem base 32 := by
    apply readBytes_congr
    intro q hq hq'
    exact ThumbMemory.storeWord_outside _ _ _ _ (by omega)
  have he : fullMem saved prod a b = ThumbMemory.storeWord (fullMem mem prod a b) addr v := by
    have hbytes : readBytes (fullMem saved prod a b) prod 64 = readBytes (fullMem mem prod a b) prod 64 := by
      rw [fullMem_reads _ _ _ _ ha hb, fullMem_reads _ _ _ _ ha hb, descending_eq_reverse,
        descending_eq_reverse, keep a haddrA, keep b haddrB, ← descending_eq_reverse, ← descending_eq_reverse]
    funext q
    by_cases hq : prod ≤ q ∧ q < prod + 64
    · rw [ThumbMemory.storeWord_outside _ _ _ _ (by omega)]
      have hi : q - prod < 64 := by omega
      have e := congrArg (fun xs : List (BitVec 8) => xs[q - prod]?) hbytes
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi),
        readBytes_at _ _ _ _ hi, readBytes_at _ _ _ _ hi, Nat.add_sub_of_le hq.1] at e
      exact Option.some.inj e
    · rw [fullMem_outside _ _ _ _ _ (by omega)]
      dsimp only [saved]
      simp only [ThumbMemory.storeWord_at, fullMem_outside mem prod a b q (by omega)]
  have commute (before : Memory) (src n : Nat)
      (hs : addr + 4 ≤ src ∨ src + n ≤ addr)
      (ht : addr + 4 ≤ dst ∨ dst + n ≤ addr) :
      reverseCopy (ThumbMemory.storeWord before addr v) dst src n =
        ThumbMemory.storeWord (reverseCopy before dst src n) addr v := by
    induction n generalizing before src with
    | zero => rfl
    | succ n ih =>
      simp only [reverseCopy]
      rw [ThumbMemory.storeWord_outside _ _ _ _ (by omega : src < addr ∨ addr + 4 ≤ src)]
      have e : store (ThumbMemory.storeWord before addr v) (dst + n) (before src) =
          ThumbMemory.storeWord (store before (dst + n) (before src)) addr v := by
        funext q
        by_cases hq : q = dst + n
        · subst q
          rw [ThumbMemory.storeWord_outside _ _ _ _ (by omega)]
          simp [store]
        · simp only [store, hq, ite_false, ThumbMemory.storeWord_at]
      rw [e]
      exact ih _ _ (by omega) (by omega)
  unfold lowMem
  change reverseCopy (fullMem saved prod a b) dst prod 32 = _
  rw [he]
  exact commute _ _ _ (by omega) haddrD

end PicoEvm.ThumbMulMemory
