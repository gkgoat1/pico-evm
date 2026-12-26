module

public import EvmRef.Verification.ThumbMemory
public import EvmRef.Verification.StopRefinement

@[expose] public section

open Aeneas.Std

namespace PicoEvm.ThumbJump

/-- The `evm_u256_iszero` loop returns 1 on exhaustion and 0 at the first
nonzero byte. The caller supplies successful loads from a non-wrapping range. -/
def iszero (mem : ThumbByteLoop.Memory) (addr : Nat) : Nat → BitVec 32
  | 0 => 1
  | n + 1 => if mem addr = 0 then iszero mem (addr + 1) n else 0

private theorem iszero_list (mem : ThumbByteLoop.Memory) (addr : Nat) (bs : List U8)
    (hmem : ∀ i (hi : i < bs.length), mem (addr + i) = bs[i].bv) :
    iszero mem addr bs.length = if bs.any (fun b => b != 0#u8) then 0 else 1 := by
  induction bs generalizing addr with
  | nil => rfl
  | cons b bs ih =>
    have hb : mem addr = b.bv := hmem 0 (by simp)
    have ht : ∀ i (hi : i < bs.length), mem (addr + 1 + i) = bs[i].bv := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact hmem (i + 1) (Nat.succ_lt_succ hi)
    by_cases hz : b = 0#u8
    · subst b
      simp only [List.length_cons, iszero, hb, List.any_cons, bne_self_eq_false,
        Bool.false_or, ite_eq_left (show (0#u8).bv = 0 from rfl)]
      exact ih (addr + 1) ht
    · have hne : b.bv ≠ 0 := fun h => hz (U8.bv_eq_imp_eq _ _ h)
      rw [List.length_cons, iszero, hb, ite_eq_right hne]
      simp [List.any_cons, bne_iff_ne.mpr hz]

/-- At the JUMPI call site, the helper's return is zero exactly when the
extracted Rust condition calls for checking the destination. -/
theorem condition_agrees (mem : ThumbByteLoop.Memory) (addr : Nat) (cond : AddReference.WordBytes)
    (hmem : ∀ j : Fin 32, mem (addr + j.val) = (cond.val[j.val]'(by simp)).bv) :
    (iszero mem addr 32 == 0) = cond.val.any (fun b => b != 0#u8) := by
  have hlen : cond.val.length = 32 := cond.property
  have h := iszero_list mem addr cond.val (fun i hi => hmem ⟨i, by omega⟩)
  rw [hlen] at h
  rw [h]
  cases cond.val.any (fun b => b != 0#u8) <;> rfl

/-- Byte OR accumulation used by `evm_fit_u32` to check the upper bytes. -/
def orBytes (mem : ThumbByteLoop.Memory) (addr : Nat) (acc : BitVec 8) : Nat → BitVec 8
  | 0 => acc
  | n + 1 => orBytes mem (addr + 1) (acc ||| mem addr) n

private theorem orBytes_zero (mem : ThumbByteLoop.Memory) (addr : Nat) (bs : List U8)
    (hmem : ∀ i (hi : i < bs.length), mem (addr + i) = bs[i].bv) (acc : BitVec 8) :
    orBytes mem addr acc bs.length = 0 ↔
      acc = 0 ∧ bs.any (fun b => b != 0#u8) = false := by
  induction bs generalizing addr acc with
  | nil => simp [orBytes]
  | cons b bs ih =>
    have hb : mem addr = b.bv := hmem 0 (by simp)
    have ht : ∀ i (hi : i < bs.length), mem (addr + 1 + i) = bs[i].bv := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact hmem (i + 1) (Nat.succ_lt_succ hi)
    rw [List.length_cons, orBytes, ih _ ht, hb]
    erw [BitVec.or_eq_zero_iff]
    have hz : b.bv = 0 ↔ b = 0#u8 := ⟨U8.bv_eq_imp_eq _ _, fun h => h ▸ rfl⟩
    simp only [List.any_cons, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← and_assoc]
    exact and_congr (and_congr Iff.rfl hz) Iff.rfl

/-- The low-word assembly uses three shifts and three ORs. -/
def pack (a b c d : BitVec 8) : BitVec 32 :=
  (((a.zeroExtend 32 <<< 24) ||| (b.zeroExtend 32 <<< 16)) ||| (c.zeroExtend 32 <<< 8)) |||
    d.zeroExtend 32

private theorem pack_eq (a b c d : BitVec 8) :
    pack a b c d = BitVec.fromBEBytes [a, b, c, d] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (pack a b c d).getLsbD i = (BitVec.fromLEBytes [d, c, b, a]).getLsbD i
  simp only [pack, BitVec.fromLEBytes.eq_2, BitVec.fromLEBytes.eq_1, List.length_cons,
    List.length_nil, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  simp only [show 8 * (0 + 1) = 8 by decide, show 8 * (0 + 1 + 1) = 16 by decide,
    show 8 * (0 + 1 + 1 + 1) = 24 by decide, show 8 * (0 + 1 + 1 + 1 + 1) = 32 by decide]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, hi]
  · have hd := BitVec.getLsbD_of_ge d i (by omega)
    by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, hi, show i - 8 < 8 by omega,
        show i - 8 < 24 by omega, show i - 8 < 32 by omega, hd]
    · have hc := BitVec.getLsbD_of_ge c (i - 8) (by omega)
      by_cases h24 : i < 24
      · simp [h8, h16, h24, hi, hd, hc, show i - 8 < 32 by omega,
          show i - 8 < 24 by omega, show ¬ i - 8 < 8 by omega,
          show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
          show i - 16 < 16 by omega, show i - 16 < 24 by omega, show i - 16 < 32 by omega]
      · have hb := BitVec.getLsbD_of_ge b (i - 16) (by omega)
        simp [h8, h16, h24, hi, hd, hc, hb, show i - 8 < 24 by omega,
          show i - 8 < 32 by omega, show ¬ i - 8 < 8 by omega,
          show i - 8 - 8 = i - 16 by omega, show i - 16 < 16 by omega,
          show i - 16 < 24 by omega, show i - 16 < 32 by omega, show ¬ i - 16 < 8 by omega,
          show i - 16 - 8 = i - 24 by omega, show i - 24 < 8 by omega,
          show i - 24 < 16 by omega, show i - 24 < 32 by omega]

/-- Project `evm_fit_u32` to its two returned values. The OR accumulation
can use eight bits because every byte load is zero-extended. -/
def fitU32 (mem : ThumbByteLoop.Memory) (addr : Nat) : Bool × BitVec 32 :=
  (orBytes mem addr 0 28 == 0,
    pack (mem (addr + 28)) (mem (addr + 29)) (mem (addr + 30)) (mem (addr + 31)))

/-- The helper's fit flag tests the high bytes, and its low word is the
big-endian address used by the extracted decoder. -/
theorem fitU32_word (mem : ThumbByteLoop.Memory) (addr : Nat) (word : AddReference.WordBytes)
    (hmem : ∀ j : Fin 32, mem (addr + j.val) = (word.val[j.val]'(by simp)).bv) :
    fitU32 mem addr = (!(word.val.take 28).any (fun b => b != 0#u8),
      (StopRefinement.targetLow word).bv) := by
  have hlen : (word.val.take 28).length = 28 := by simp
  have h := orBytes_zero mem addr (word.val.take 28) (fun i hi => by
    rw [List.getElem_take]
    exact hmem ⟨i, by omega⟩) 0
  rw [hlen] at h
  have hor : orBytes mem addr 0 28 = 0 ↔ ((word.val.take 28).any fun b => b != 0#u8) = false :=
    h.trans ⟨And.right, fun hb => ⟨rfl, hb⟩⟩
  have hflag : (orBytes mem addr 0 28 == 0) = !(word.val.take 28).any (fun b => b != 0#u8) := by
    cases hb : (word.val.take 28).any (fun b => b != 0#u8)
    · exact beq_iff_eq.mpr (hor.mpr hb)
    · have hn : orBytes mem addr 0 28 ≠ 0 := fun he => Bool.noConfusion (hb.symm.trans (hor.mp he))
      exact beq_eq_false_iff_ne.mpr hn
  have hbyte (i : Nat) (hi : i < 32) : mem (addr + i) = (word.val[i]'(by simp [hi])).bv :=
    hmem ⟨i, hi⟩
  have hlo : pack (mem (addr + 28)) (mem (addr + 29)) (mem (addr + 30)) (mem (addr + 31)) =
      (StopRefinement.targetLow word).bv := by
    rw [hbyte 28 (by decide), hbyte 29 (by decide), hbyte 30 (by decide), hbyte 31 (by decide), pack_eq]
    unfold StopRefinement.targetLow Aeneas.Std.core.num.U32.from_be_bytes
    rfl
  dsimp only [fitU32]
  rw [hlo, hflag]

/-- The helper reports fit exactly when the extracted decoder accepts. -/
theorem fitU32_agrees (mem : ThumbByteLoop.Memory) (addr : Nat) (word : AddReference.WordBytes)
    (hmem : ∀ j : Fin 32, mem (addr + j.val) = (word.val[j.val]'(by simp)).bv) :
    let (fits, low) := fitU32 mem addr
    evm_ref.dest_index word = if fits then RustM.ok (.Some (UScalar.cast .Usize (⟨low⟩ : U32)))
      else RustM.ok .None := by
  rw [fitU32_word mem addr word hmem, StopRefinement.target_decode]
  cases (word.val.take 28).any (fun b => b != 0#u8) <;> rfl

/-- Bounds check and `LSRS; ANDS; LDRB; LSLS; TST` of `evm_is_dest`,
with the length and bitmap base supplied by the frame loads. -/
def isDest (mem : ThumbByteLoop.Memory) (base : Nat) (len target : BitVec 32) : BitVec 32 :=
  if len.toNat ≤ target.toNat then 6 else
    let b := mem (base + (target >>> 3).toNat)
    let mask := (1 : BitVec 32) <<< (target &&& 7).toNat
    if (b.zeroExtend 32 &&& mask) = 0 then 6 else 0

private theorem masked_nonzero (b : BitVec 8) (k : Nat) (hk : k < 8) :
    (b.zeroExtend 32 &&& ((1 : BitVec 32) <<< k)) ≠ 0 ↔ b.getLsbD k = true := by
  have hbit (i : Nat) (hi : i < 32) :
      (b.zeroExtend 32 &&& ((1 : BitVec 32) <<< k)).getLsbD i =
        (b.getLsbD i && decide (i = k)) := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      hi, decide_true, Bool.true_and]
    by_cases e : i = k
    · subst i
      simp
    · by_cases hl : i < k
      · simp [e, hl]
      · simp [e, hl, show i - k ≠ 0 by omega]
  constructor
  · intro hn
    cases h : b.getLsbD k with
    | true => rfl
    | false =>
      exact (hn (by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [hbit _ hi]
        have hz : (0 : BitVec 32).getLsbD i = false := BitVec.getLsbD_zero
        rw [hz]
        by_cases e : i = k <;> simp [e, h])).elim
  · intro hb he
    have h := congrArg (fun v : BitVec 32 => v.getLsbD k) he
    rw [hbit _ (by omega), hb] at h
    have hz : (0 : BitVec 32).getLsbD k = false := BitVec.getLsbD_zero
    rw [hz] at h
    simp at h

/-- Out-of-bounds targets bypass the bitmap. In bounds, the byte and bit
indices are quotient and remainder by eight. -/
theorem isDest_eq (mem : ThumbByteLoop.Memory) (base : Nat) (len target : BitVec 32) :
    isDest mem base len target =
      if target.toNat < len.toNat ∧
          (mem (base + target.toNat / 8)).getLsbD (target.toNat % 8) = true
      then 0 else 6 := by
  unfold isDest
  have hi : (target >>> 3).toNat = target.toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hk : (target &&& 7).toNat = target.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod target.toNat 3
  rw [hi, hk]
  by_cases h : target.toNat < len.toNat
  · rw [ite_eq_right (Nat.not_le.mpr h)]
    have hm := masked_nonzero (mem (base + target.toNat / 8)) (target.toNat % 8) (by omega)
    by_cases b : (mem (base + target.toNat / 8)).getLsbD (target.toNat % 8) = true
    · rw [ite_eq_right (hm.mpr b), ite_eq_left ⟨h, b⟩]
    · rw [ite_eq_left (Classical.byContradiction (fun hn => b (hm.mp hn))),
        ite_eq_right (fun hb => b hb.2)]
  · rw [ite_eq_left (Nat.le_of_not_gt h), ite_eq_right (fun hb => h hb.1)]

/-- Project byte-mode JUMPI after `pop2` succeeds. The first result is the
status passed to `DONE`; the second is r7. This projection excludes writes
through the scratch pointer and any threaded jump-map lookup. -/
def byteJumpi (mem : ThumbByteLoop.Memory) (condAddr destAddr bitmap : Nat)
    (len next : BitVec 32) : BitVec 32 × BitVec 32 :=
  if iszero mem condAddr 32 == 0 then
    let (fits, target) := fitU32 mem destAddr
    if fits then
      let status := isDest mem bitmap len target
      (status, if status = 0 then target else next)
    else (6, next)
  else (0, next)

private theorem iszero_congr (m n : ThumbByteLoop.Memory) (addr count : Nat)
    (h : ∀ i < count, m (addr + i) = n (addr + i)) :
    iszero m addr count = iszero n addr count := by
  induction count generalizing addr with
  | zero => rfl
  | succ k ih =>
    have h0 : m addr = n addr := h 0 (by omega)
    have ht : ∀ i < k, m (addr + 1 + i) = n (addr + 1 + i) := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact h (i + 1) (by omega)
    rw [iszero, iszero, h0, ih _ ht]

private theorem orBytes_congr (m n : ThumbByteLoop.Memory) (addr count : Nat) (acc : BitVec 8)
    (h : ∀ i < count, m (addr + i) = n (addr + i)) :
    orBytes m addr acc count = orBytes n addr acc count := by
  induction count generalizing addr acc with
  | zero => rfl
  | succ k ih =>
    have h0 : m addr = n addr := h 0 (by omega)
    have ht : ∀ i < k, m (addr + 1 + i) = n (addr + 1 + i) := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact h (i + 1) (by omega)
    rw [orBytes, orBytes, h0, ih _ _ ht]

/-- The byte-mode branch observes only the two scratch operands and, for an
in-bounds destination, the corresponding byte in the bitmap. -/
theorem byteJumpi_congr (m n : ThumbByteLoop.Memory) (cond dest bitmap : Nat)
    (len next : BitVec 32)
    (hc : ∀ i < 32, m (cond + i) = n (cond + i))
    (hd : ∀ i < 32, m (dest + i) = n (dest + i))
    (hb : ∀ i < len.toNat, m (bitmap + i / 8) = n (bitmap + i / 8)) :
    byteJumpi m cond dest bitmap len next = byteJumpi n cond dest bitmap len next := by
  have hf : fitU32 m dest = fitU32 n dest := by
    unfold fitU32
    rw [orBytes_congr m n dest 28 0 (fun i hi => hd i (by omega)),
      hd 28 (by decide), hd 29 (by decide), hd 30 (by decide), hd 31 (by decide)]
  have hlookup (target : BitVec 32) : isDest m bitmap len target = isDest n bitmap len target := by
    rw [isDest_eq, isDest_eq]
    by_cases h : target.toNat < len.toNat
    · rw [hb _ h]
    · simp only [h, false_and, ite_false]
  unfold byteJumpi
  rw [iszero_congr m n cond 32 hc, hf]
  split
  · rcases fitU32 n dest with ⟨fits, target⟩
    dsimp only
    rw [hlookup target]
  · rfl

/-- Byte-mode branch with the target save and reload in `evm_take_jump`.
The resolved target slot is scratch+224; helper stack traffic is omitted. -/
def byteJumpiSaveTarget (mem : ThumbByteLoop.Memory) (cond dest bitmap : Nat)
    (len next : BitVec 32) : (BitVec 32 × BitVec 32) × ThumbByteLoop.Memory :=
  if iszero mem cond 32 == 0 then
    let (fits, target) := fitU32 mem dest
    if fits then
      let after := ThumbMemory.storeWord mem (dest + 224) target
      let status := isDest after bitmap len target
      ((status, if status = 0 then ThumbMemory.load after (dest + 224) else next), after)
    else ((6, next), mem)
  else ((0, next), mem)

/-- Validation still sees the same bitmap after the target save. A successful
reload gives the exact target; a rejected fitting target still writes it. -/
theorem byteJumpiSaveTarget_eq (mem : ThumbByteLoop.Memory) (cond dest bitmap : Nat)
    (len next : BitVec 32)
    (hsep : ∀ i < len.toNat, bitmap + i / 8 < dest + 224 ∨ dest + 228 ≤ bitmap + i / 8) :
    byteJumpiSaveTarget mem cond dest bitmap len next =
      (byteJumpi mem cond dest bitmap len next,
       if iszero mem cond 32 == 0 then
         if (fitU32 mem dest).1 then ThumbMemory.storeWord mem (dest + 224) (fitU32 mem dest).2 else mem
       else mem) := by
  have hlookup (target : BitVec 32) :
      isDest (ThumbMemory.storeWord mem (dest + 224) target) bitmap len target =
        isDest mem bitmap len target := by
    rw [isDest_eq, isDest_eq]
    by_cases h : target.toNat < len.toNat
    · rw [ThumbMemory.storeWord_outside _ _ _ _ (by simpa [Nat.add_assoc] using hsep _ h)]
    · simp only [h, false_and, ite_false]
  unfold byteJumpiSaveTarget byteJumpi
  split
  · rcases fitU32 mem dest with ⟨fits, target⟩
    dsimp only
    rw [hlookup target, ThumbMemory.load_store_same]
    cases fits <;> rfl
  · rfl

/-- `evm_is_dest` reads the code length first, and only reads the bitmap
pointer if the target is in bounds. Byte accesses are assumed successful. -/
def isDestFromFrame (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame target : BitVec 32) : Option (BitVec 32) := do
  let len ← ThumbMemory.wordView mem readable (frame + 4)
  if len.toNat ≤ target.toNat then some 6 else
    let bitmap ← ThumbMemory.wordView mem readable (frame + 40)
    some (isDest mem bitmap.toNat len target)

theorem isDestFromFrame_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame target len bitmap : BitVec 32)
    (hlen : ThumbMemory.wordView mem readable (frame + 4) = some len)
    (hbitmap : target.toNat < len.toNat → ThumbMemory.wordView mem readable (frame + 40) = some bitmap) :
    isDestFromFrame mem readable frame target = some (isDest mem bitmap.toNat len target) := by
  unfold isDestFromFrame
  rw [hlen]
  change (if len.toNat ≤ target.toNat then _ else _) = _
  by_cases h : len.toNat ≤ target.toNat
  · rw [ite_eq_left h]
    simp only [isDest, ite_eq_left h]
  · rw [ite_eq_right h, hbitmap (Nat.lt_of_not_ge h)]
    rfl

theorem isDestFromFrame_oob (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame target len : BitVec 32)
    (hlen : ThumbMemory.wordView mem readable (frame + 4) = some len)
    (h : len.toNat ≤ target.toNat) : isDestFromFrame mem readable frame target = some 6 := by
  rw [isDestFromFrame_eq mem readable frame target len 0 hlen (fun hin => (Nat.not_lt_of_ge h hin).elim)]
  simp only [isDest, ite_eq_left h]

/-- The byte-mode `evm_take_jump` body with ordered frame reads. This is
specialized to a null jump map; helper stack traffic is not modeled. -/
def takeJumpFromFrame (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame dest next : BitVec 32) : Option ((BitVec 32 × BitVec 32) × ThumbByteLoop.Memory) := do
  let (fits, target) := fitU32 mem dest.toNat
  if fits then
    let scratch ← ThumbMemory.wordView mem readable (frame + 48)
    let after := ThumbMemory.storeWord mem (scratch + 224).toNat target
    let status ← isDestFromFrame after readable frame target
    if status = 0 then
      let scratch' ← ThumbMemory.wordView after readable (frame + 48)
      let saved ← ThumbMemory.wordView after readable (scratch' + 224)
      some ((status, saved), after)
    else some ((status, next), after)
  else some ((6, next), mem)

/-- A fitting destination is saved before validation. With disjoint frame
words, validation sees the original fields and a successful reload sees
exactly the target stored at scratch+224. -/
theorem takeJumpFromFrame_eq (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame scratch next len bitmap : BitVec 32)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hl : ThumbMemory.wordView mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView mem readable (frame + 40) = some bitmap)
    (ha : ThumbReturn.aligned (scratch + 224)) (hr : readable (scratch + 224) = true)
    (hne : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32) :
    takeJumpFromFrame mem readable frame scratch next = some
      (let (fits, target) := fitU32 mem scratch.toNat
       if fits then
         let after := ThumbMemory.storeWord mem (scratch.toNat + 224) target
         let status := isDest after bitmap.toNat len target
         ((status, if status = 0 then target else next), after)
       else ((6, next), mem)) := by
  unfold takeJumpFromFrame
  rcases fitU32 mem scratch.toNat with ⟨fits, target⟩
  cases fits
  · rfl
  · dsimp only
    simp only [ite_true]
    rw [hs]
    let after := ThumbMemory.storeWord mem (scratch + 224).toNat target
    have hv := ThumbMemory.wordView_storeWord mem readable (scratch + 224) target ha hr
    have keep (addr : BitVec 32) (h : addr ∈ [frame + 4, frame + 40, frame + 48]) :
        ThumbMemory.wordView after readable addr = ThumbMemory.wordView mem readable addr := by
      change ThumbMemory.wordView (ThumbMemory.storeWord mem (scratch + 224).toNat target) readable addr = _
      rw [hv]
      exact ite_eq_right (hne addr h)
    have hval := isDestFromFrame_eq after readable frame target len bitmap
      ((keep _ (by simp)).trans hl) (fun _ => (keep _ (by simp)).trans hb)
    change (do
      let status ← isDestFromFrame after readable frame target
      _) = _
    rw [hval]
    have haddr : (scratch + 224).toNat = scratch.toNat + 224 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hfit
    have he : after = ThumbMemory.storeWord mem (scratch.toNat + 224) target := by
      dsimp only [after]
      rw [haddr]
    rw [← he]
    change (if isDest after bitmap.toNat len target = 0 then _ else _) = _
    split <;> rename_i h
    · rw [(keep _ (by simp)).trans hs]
      change (do let saved ← ThumbMemory.wordView after readable (scratch + 224); _) = _
      rw [show ThumbMemory.wordView after readable (scratch + 224) = some target by
        dsimp only [after]
        rw [hv]
        exact ite_eq_left rfl]
      rfl
    · rfl

/-- The suffix of `evm_take_jump` after a validated target has been reloaded.
The jump-map literal is resolved to the address of the global pointer. The
result gives the status and r7 (a byte PC in byte mode, a stream PC otherwise).
The threaded frame store assumes write permission. -/
def routeJump (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot target next : BitVec 32) : Option ((BitVec 32 × BitVec 32) × ThumbByteLoop.Memory) := do
  let map ← ThumbMemory.wordView mem readable mapSlot
  if map = 0 then some ((0, target), mem) else
    let entry ← ThumbMemory.wordView mem readable (map + (target <<< 2))
    if entry = 0 then some ((6, next), mem)
    else some ((0, entry), ThumbMemory.storeWord mem (frame + 84).toNat target)

theorem routeJump_byte (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot target next : BitVec 32)
    (hmap : ThumbMemory.wordView mem readable mapSlot = some 0) :
    routeJump mem readable frame mapSlot target next = some ((0, target), mem) := by
  unfold routeJump
  rw [hmap]
  rfl

theorem routeJump_threaded (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot target next map entry : BitVec 32) (hn : map ≠ 0)
    (hmap : ThumbMemory.wordView mem readable mapSlot = some map)
    (hentry : ThumbMemory.wordView mem readable (map + (target <<< 2)) = some entry) :
    routeJump mem readable frame mapSlot target next =
      if entry = 0 then some ((6, next), mem)
      else some ((0, entry), ThumbMemory.storeWord mem (frame + 84).toNat target) := by
  unfold routeJump
  rw [hmap]
  change (if map = 0 then _ else _) = _
  rw [ite_eq_right hn, hentry]
  rfl

/-- Without address wrap, the `LSLS #2` indexes the dense word map. -/
theorem jumpMap_address (map target : BitVec 32)
    (hfit : map.toNat + 4 * target.toNat < 2^32) :
    (map + (target <<< 2)).toNat = map.toNat + 4 * target.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hs : target.toNat * 2^2 = 4 * target.toNat := by omega
  rw [hs, Nat.mod_eq_of_lt (show 4 * target.toNat < 2^32 by omega), Nat.mod_eq_of_lt hfit]

/-- Complete the projected validation prefix by reading the jump map only
on success. The first pair holds status and r7; memory contains any target
save and, for a successful threaded jump, the saved byte PC. -/
def takeJumpWithMap (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot dest next : BitVec 32) : Option ((BitVec 32 × BitVec 32) × ThumbByteLoop.Memory) := do
  let r ← takeJumpFromFrame mem readable frame dest next
  if r.1.1 = 0 then routeJump r.2 readable frame mapSlot r.1.2 next else some r

/-- A failed validation does not consult either jump-map word. -/
theorem takeJumpWithMap_rejected (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot dest next status pc : BitVec 32) (hne : status ≠ 0)
    (hvalid : takeJumpFromFrame mem readable frame dest next = some ((status, pc), after)) :
    takeJumpWithMap mem readable frame mapSlot dest next = some ((status, pc), after) := by
  unfold takeJumpWithMap
  rw [hvalid]
  change (if status = 0 then _ else _) = _
  rw [ite_eq_right hne]

/-- Route the validated byte target using the map in the post-validation
memory. A missing stream address does not overwrite the frame's byte PC. -/
theorem takeJumpWithMap_threaded (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot dest next target map entry : BitVec 32) (hn : map ≠ 0)
    (hvalid : takeJumpFromFrame mem readable frame dest next = some ((0, target), after))
    (hmap : ThumbMemory.wordView after readable mapSlot = some map)
    (hentry : ThumbMemory.wordView after readable (map + (target <<< 2)) = some entry) :
    takeJumpWithMap mem readable frame mapSlot dest next =
      if entry = 0 then some ((6, next), after)
      else some ((0, entry), ThumbMemory.storeWord after (frame + 84).toNat target) := by
  unfold takeJumpWithMap
  rw [hvalid]
  change routeJump after readable frame mapSlot target next = _
  exact routeJump_threaded after readable frame mapSlot target next map entry hn hmap hentry

/-- A null map still selects byte mode after any target save. Rejected targets
return exactly the validation result, without requiring a map read. -/
theorem takeJumpWithMap_byte (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame mapSlot scratch next len bitmap : BitVec 32)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hl : ThumbMemory.wordView mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView mem readable (frame + 40) = some bitmap)
    (ha : ThumbReturn.aligned (scratch + 224)) (hr : readable (scratch + 224) = true)
    (hne : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32)
    (hmap : ThumbMemory.wordView mem readable mapSlot = some 0)
    (hsep : mapSlot ≠ scratch + 224) :
    takeJumpWithMap mem readable frame mapSlot scratch next = takeJumpFromFrame mem readable frame scratch next := by
  unfold takeJumpWithMap
  rw [takeJumpFromFrame_eq mem readable frame scratch next len bitmap hs hl hb ha hr hne hfit]
  rcases fitU32 mem scratch.toNat with ⟨fits, target⟩
  cases fits
  · rfl
  · let after := ThumbMemory.storeWord mem (scratch.toNat + 224) target
    let status := isDest after bitmap.toNat len target
    change (if status = 0 then routeJump after readable frame mapSlot (if status = 0 then target else next) next
      else some ((status, if status = 0 then target else next), after)) =
      some ((status, if status = 0 then target else next), after)
    by_cases h : status = 0
    · have haddr : (scratch + 224).toNat = scratch.toNat + 224 := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt hfit
      have hread : ThumbMemory.wordView after readable mapSlot = some 0 := by
        dsimp only [after]
        rw [← haddr, ThumbMemory.wordView_storeWord _ _ _ _ ha hr]
        exact (ite_eq_right hsep).trans hmap
      simp only [h, ite_true, routeJump_byte _ _ _ _ _ _ hread]
    · simp only [h, ite_false]

end PicoEvm.ThumbJump
