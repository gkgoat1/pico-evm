import EvmSpec.Bytecode
import EvmRef.Verification.ThumbJump

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.JumpScan

private def byte (b : U8) : UInt8 := UInt8.ofNat b.val
private def bytes (code : Slice U8) : List UInt8 := code.val.map byte

private theorem byte_val (b : U8) : (byte b).toNat = b.val := by
  simp [byte, Nat.mod_eq_of_lt (show b.val < 256 from b.bv.isLt)]

private theorem scan_skip (bs : List UInt8) (pc k : Nat) :
    EvmSpec.Bytecode.scan bs pc k = EvmSpec.Bytecode.scan (bs.drop k) (pc + k) 0 := by
  induction k generalizing bs pc with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b tail =>
      simp only [EvmSpec.Bytecode.scan, List.drop_succ_cons]
      rw [ih, show pc + 1 + k = pc + (k + 1) by omega]

private theorem scan_before (bs : List UInt8) (pc k dest : Nat) (h : dest < pc) :
    dest ∉ EvmSpec.Bytecode.scan bs pc k := by
  induction bs generalizing pc k with
  | nil => simp [EvmSpec.Bytecode.scan]
  | cons b tail ih =>
    cases k with
    | zero =>
      by_cases hb : b.toNat = 91
      · simp [EvmSpec.Bytecode.scan, hb, Nat.ne_of_lt h, ih (pc+1) 0 (by omega)]
      · simp [EvmSpec.Bytecode.scan, hb, ih (pc+1) _ (by omega)]
    | succ k => simpa only [EvmSpec.Bytecode.scan] using ih (pc+1) k (by omega)

private theorem width (op : U8) : ∃ w : Usize,
    (if op ≥ 96#u8 then
      if op ≤ 127#u8 then do
        let i ← op - 95#u8
        let ix ← lift (UScalar.cast .Usize i)
        1#usize + ix
      else ok 1#usize
    else ok 1#usize) = ok w ∧
    w.val = 1 + EvmSpec.Bytecode.immediateSize (byte op) := by
  simp only [UScalar.le_equiv, EvmSpec.Bytecode.immediateSize, byte_val]
  change ∃ w : Usize, (if 96 ≤ op.val then if op.val ≤ 127 then do
    let i ← (op - 95#u8 : RustM U8)
    let ix ← lift (UScalar.cast .Usize i)
    1#usize + ix
    else ok 1#usize else ok 1#usize) = ok w ∧
      w.val = 1 + (if 96 ≤ op.val ∧ op.val ≤ 127 then op.val - 95 else 0)
  by_cases hl : 96 ≤ op.val
  · by_cases hh : op.val ≤ 127
    · let d : U8 := ⟨BitVec.ofNat 8 (op.val - 95)⟩
      have hsub : (op - 95#u8 : RustM U8) = ok d := by
        change UScalar.sub op 95#u8 = _
        rw [UScalar.sub, ite_eq_right (show ¬op.val < (95#u8).val from by change ¬op.val < 95; omega)]
        rfl
      have hd : d.val = op.val - 95 := by
        change (BitVec.ofNat 8 (op.val - 95)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let ix := UScalar.cast .Usize d
      have hbits : 256 ≤ 2^UScalarTy.Usize.numBits := by
        change 256 ≤ 2^System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      have hix : ix.val = d.val := by
        change (UScalar.cast .Usize d).val = _
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := d.bv.isLt; omega)]
      obtain ⟨w, hw, hwv⟩ := StopRefinement.pc_add 1#usize ix (by rw [hix, hd]; scalar_tac)
      exact ⟨w, by simp [hl, hh, hsub, lift, hw, ix], by simpa [hl, hh, hix, hd] using hwv⟩
    · exact ⟨1#usize, by simp [hl, hh], by simp [hh]⟩
  · exact ⟨1#usize, by simp [hl], by simp [hl]⟩

private theorem scan_hit (bs : List UInt8) (pc k dest : Nat) :
    dest ∈ EvmSpec.Bytecode.scan bs pc k → ∃ j, pc + j = dest ∧ bs[j]? = some 91 := by
  induction bs generalizing pc k with
  | nil => simp [EvmSpec.Bytecode.scan]
  | cons b tail ih =>
    have later (skip : Nat) (h : dest ∈ EvmSpec.Bytecode.scan tail (pc + 1) skip) :
        ∃ j, pc + j = dest ∧ (b :: tail)[j]? = some 91 := by
      obtain ⟨j, hj, hb⟩ := ih (pc + 1) skip h
      exact ⟨j+1, by omega, hb⟩
    cases k with
    | zero =>
      by_cases hb : b.toNat = 91
      · simp only [EvmSpec.Bytecode.scan, hb, ite_true, List.mem_cons]
        rintro (rfl | h)
        · exact ⟨0, by simp, congrArg some (UInt8.toNat_inj.mp hb)⟩
        · exact later 0 h
      · simpa only [EvmSpec.Bytecode.scan, hb, ite_false] using later (EvmSpec.Bytecode.immediateSize b)
    | succ k => simpa only [EvmSpec.Bytecode.scan] using later k

private theorem scan_advance (b : UInt8) (tail : List UInt8) (pc dest : Nat) (h : pc < dest) :
    dest ∈ EvmSpec.Bytecode.scan (b :: tail) pc 0 ↔
      dest ∈ EvmSpec.Bytecode.scan (tail.drop (EvmSpec.Bytecode.immediateSize b))
        (pc + (1 + EvmSpec.Bytecode.immediateSize b)) 0 := by
  by_cases hb : b.toNat = 91
  · have hs : EvmSpec.Bytecode.immediateSize b = 0 := by simp [EvmSpec.Bytecode.immediateSize, hb]
    simp [EvmSpec.Bytecode.scan, hb, hs, Nat.ne_of_gt h]
  · rw [EvmSpec.Bytecode.scan, ite_eq_right hb, scan_skip, Nat.add_assoc]

private theorem loop_agrees (code : Slice U8) (target pc : Usize)
    (ht : target.val < code.val.length) (hb : code.val[target.val] = 91#u8)
    (hcap : code.val.length + 32 ≤ Usize.max) :
    ∃ p, evm_ref.is_jumpdest_loop code target pc = ok p ∧
      (p = target ↔ target.val ∈ EvmSpec.Bytecode.scan ((bytes code).drop pc.val) pc.val 0) := by
  unfold evm_ref.is_jumpdest_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hp : pc.val < target.val
  · have hbnd : pc.val < code.val.length := by omega
    let b := code.val[pc.val]
    obtain ⟨w, hw, hwv⟩ := width b
    have hwidth : EvmSpec.Bytecode.immediateSize (byte b) ≤ 32 := by
      unfold EvmSpec.Bytecode.immediateSize
      split <;> omega
    let next := UScalar.saturating_add pc w
    have hn : next.val = pc.val + w.val := by
      have hf : pc.val + w.val ≤ UScalar.max .Usize := by scalar_tac
      have hlt : pc.val + w.val < 2^UScalarTy.Usize.numBits := by scalar_tac
      unfold next UScalar.saturating_add
      change (BitVec.ofNat UScalarTy.Usize.numBits (min (UScalar.max .Usize) (pc.val + w.val))).toNat = _
      rw [min_eq_right hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hdrop : (bytes code).drop pc.val = byte b :: (bytes code).drop (pc.val + 1) := by
      rw [List.drop_eq_getElem_cons (show pc.val < (bytes code).length by simpa [bytes] using hbnd)]
      simp [bytes, b]
    obtain ⟨p, hloop, hres⟩ := loop_agrees code target next ht hb hcap
    refine ⟨p, ?_, ?_⟩
    · have hbody : evm_ref.is_jumpdest_loop.body code target pc = ok (ControlFlow.cont next) := by
        simp only [UScalar.le_equiv] at hw
        change (if 96 ≤ b.val then if b.val ≤ 127 then do
          let i ← (b - 95#u8 : RustM U8)
          let ix ← lift (UScalar.cast .Usize i)
          1#usize + ix
          else ok 1#usize else ok 1#usize) = ok w at hw
        simp [evm_ref.is_jumpdest_loop.body, UScalar.lt_equiv, hp, Slice.index_usize,
          List.getElem?_eq_getElem hbnd, ← show b = code.val[pc.val] from rfl, hw,
          core.num.Usize.saturating_add, rust_primitives.arithmetic.saturating_add_usize, next]
      simpa [hbody, evm_ref.is_jumpdest_loop] using hloop
    · rw [hres, hn, hwv, hdrop, scan_advance _ _ _ _ hp, List.drop_drop, Nat.add_assoc]
  · refine ⟨pc, ?_, ?_⟩
    · simp [evm_ref.is_jumpdest_loop.body, UScalar.lt_equiv, hp]
    · by_cases he : pc = target
      · subst pc
        have hdrop : (bytes code).drop target.val = 91 :: (bytes code).drop (target.val + 1) := by
          rw [List.drop_eq_getElem_cons (show target.val < (bytes code).length by simpa [bytes] using ht)]
          simp [bytes, hb, byte]
        simp [hdrop, EvmSpec.Bytecode.scan]
      · have hne : pc.val ≠ target.val := fun h => he (UScalar.eq_of_val_eq h)
        simp [he, scan_before _ _ _ _ (show target.val < pc.val by omega)]
termination_by target.val - pc.val
decreasing_by
  change target.val - next.val < target.val - pc.val
  omega

/-- The extracted check and the model's PUSH-aware scan accept exactly the
same targets for code small enough that advancing a PUSH cannot overflow. -/
theorem agrees (code : Slice U8) (target : Usize) (s : EvmSpec.Code)
    (hcode : s.toList = code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : code.val.length + 32 ≤ Usize.max) :
    evm_ref.is_jumpdest code target = ok (decide (target.val ∈ EvmSpec.Bytecode.validJumpdests s)) := by
  have he : s.toList = bytes code := hcode
  unfold EvmSpec.Bytecode.validJumpdests
  rw [he]
  have hmatch (h : target.val ∈ EvmSpec.Bytecode.scan (bytes code) 0 0) :
      (bytes code)[target.val]? = some 91 := by
    obtain ⟨i, hi, hh⟩ := scan_hit _ 0 0 _ h
    simpa using (show (bytes code)[target.val]? = some 91 from by
      rwa [show target.val = i by omega])
  have hlen : (Slice.len code).val = code.val.length := Slice.len_val code
  by_cases ht : target.val < code.val.length
  · have hr : Slice.index_usize code target = ok code.val[target.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem ht]
    by_cases hb : code.val[target.val] = 91#u8
    · obtain ⟨p, hp, hm⟩ := loop_agrees code target 0#usize ht hb hcap
      simp [evm_ref.is_jumpdest, core.slice.Slice.len, rust_primitives.slice.slice_length,
        UScalar.le_equiv, hlen, Nat.not_le.mpr ht, hr, hb, hp]
      rw [show (p = target) ↔ target.val ∈ EvmSpec.Bytecode.scan (bytes code) 0 0 by simpa using hm]
    · have hn : target.val ∉ EvmSpec.Bytecode.scan (bytes code) 0 0 := by
        intro hx
        have h := hmatch hx
        simp [bytes, List.getElem?_eq_getElem ht] at h
        apply hb
        apply UScalar.eq_of_val_eq
        simpa [byte_val] using congrArg UInt8.toNat h
      have hne : code.val[target.val].val ≠ 91 := fun h => hb (UScalar.eq_of_val_eq h)
      simp [evm_ref.is_jumpdest, core.slice.Slice.len, rust_primitives.slice.slice_length, UScalar.le_equiv,
        hr, hne, hn]
  · have hn : target.val ∉ EvmSpec.Bytecode.scan (bytes code) 0 0 := by
      intro hx
      have h := hmatch hx
      simp [bytes, List.getElem?_eq_none (Nat.le_of_not_gt ht)] at h
    simp [evm_ref.is_jumpdest, core.slice.Slice.len, rust_primitives.slice.slice_length,
      UScalar.le_equiv, hlen, Nat.le_of_not_gt ht, hn]

private theorem table_fold (dests : List Nat) (table : _root_.Array Bool) (target : Nat) :
    (dests.foldl (fun t i => t.setIfInBounds i true) table).getD target false =
      (table.getD target false || decide (target < table.size ∧ target ∈ dests)) := by
  induction dests generalizing table with
  | nil => simp
  | cons i tail ih =>
    rw [List.foldl_cons, ih, _root_.Array.size_setIfInBounds]
    by_cases he : i = target
    · subst i
      by_cases h : target < table.size
      · simp [h, _root_.Array.getD_eq_getD_getElem?]
      · simp [h, _root_.Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt h)]
    · simp [he, Ne.symm he, _root_.Array.getD_eq_getD_getElem?]

/-- The model's lookup table exposes exactly the destinations in its scan. -/
theorem table_agrees (code : EvmSpec.Code) (target : Nat) :
    (EvmSpec.Bytecode.jumpdestTable code).getD target false =
      decide (target ∈ EvmSpec.Bytecode.validJumpdests code) := by
  unfold EvmSpec.Bytecode.jumpdestTable
  rw [table_fold]
  have hbound (h : target ∈ EvmSpec.Bytecode.validJumpdests code) : target < code.size := by
    obtain ⟨i, he, hi⟩ := scan_hit code.toList 0 0 target h
    have ht := List.getElem?_eq_some_iff.mp hi
    simpa [← he] using ht.1
  simp only [_root_.Array.getD_eq_getD_getElem?, _root_.Array.size_replicate,
    _root_.Array.getElem?_replicate]
  by_cases h : target ∈ EvmSpec.Bytecode.validJumpdests code
  · simp [h, hbound h]
  · by_cases ht : target < code.size <;> simp [h, ht]

/-- A validated destination names an actual JUMPDEST byte in the code. -/
theorem validJumpdest_fetch (code : EvmSpec.Code) (target : Nat)
    (h : target ∈ EvmSpec.Bytecode.validJumpdests code) : code.toList[target]? = some 91 := by
  obtain ⟨i, hi, hb⟩ := scan_hit code.toList 0 0 target h
  rw [← hi, Nat.zero_add]
  exact hb

/-- Positions beyond the code cannot be valid jump destinations. -/
theorem lookup_out_of_bounds (code : EvmSpec.Code) (target : Nat)
    (h : code.size ≤ target) : (EvmSpec.Bytecode.jumpdestTable code).getD target false = false := by
  rw [table_agrees]
  apply decide_eq_false_iff_not.mpr
  intro hm
  obtain ⟨i, hi, hb⟩ := scan_hit code.toList 0 0 target hm
  have hi' := (List.getElem?_eq_some_iff.mp hb).1
  simp only [Array.length_toList, Nat.zero_add] at hi hi'
  omega

/-- Bridge the extracted validator to the initialized lookup used by JUMP and JUMPI. -/
theorem lookup_agrees (code : Slice U8) (target : Usize) (s : EvmSpec.Code)
    (hcode : s.toList = code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : code.val.length + 32 ≤ Usize.max) :
    evm_ref.is_jumpdest code target = ok ((EvmSpec.Bytecode.jumpdestTable s).getD target.val false) := by
  rw [table_agrees, agrees code target s hcode hcap]

end PicoEvm.JumpScan

namespace PicoEvm.ThumbJump

/-- A populated bitmap represents the model table on in-bounds byte offsets.
The firmware's bounds check handles the other offsets independently. -/
def BitmapMatch (mem : ThumbByteLoop.Memory) (base : Nat) (code : EvmSpec.Code) : Prop :=
  ∀ i < code.size, (mem (base + i / 8)).getLsbD (i % 8) =
    (EvmSpec.Bytecode.jumpdestTable code).getD i false

/-- The immediate width used by `evm_build_jd`, which also admits PUSH0 in
its range check. PUSH0 subtracts 0x5f and therefore skips no payload. -/
def buildSkip (op : UInt8) : Nat :=
  if 95 ≤ op.toNat ∧ op.toNat < 128 then op.toNat - 95 else 0

private theorem buildSkip_eq (op : UInt8) : buildSkip op = EvmSpec.Bytecode.immediateSize op := by
  unfold buildSkip EvmSpec.Bytecode.immediateSize
  split <;> split <;> omega

/-- OR the selected bit into its bitmap byte, preserving the other bits. -/
def markDest (mem : ThumbByteLoop.Memory) (base pc : Nat) : ThumbByteLoop.Memory :=
  let addr := base + pc / 8
  ThumbByteLoop.store mem addr (mem addr ||| ((1 : BitVec 8) <<< (pc % 8)))

private theorem markDest_bit (mem : ThumbByteLoop.Memory) (base pc i : Nat) :
    (markDest mem base pc (base + i / 8)).getLsbD (i % 8) =
      ((mem (base + i / 8)).getLsbD (i % 8) || decide (i = pc)) := by
  unfold markDest ThumbByteLoop.store
  by_cases h : i / 8 = pc / 8
  · have ha : base + i / 8 = base + pc / 8 := by omega
    rw [ite_eq_left ha, ← ha, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hi : i % 8 < 8 := by omega
    simp only [hi, decide_true, Bool.true_and]
    by_cases he : i = pc
    · subst i
      simp
    · by_cases hl : i % 8 < pc % 8
      · simp [he, hl]
      · have hn : i % 8 - pc % 8 ≠ 0 := by omega
        simp [he, hl, hn]
  · have ha : base + i / 8 ≠ base + pc / 8 := by omega
    rw [ite_eq_right ha]
    simp [show i ≠ pc by omega]

/-- The bitmap scan, projected onto a stable code view and non-wrapping
addresses. The head is the opcode at r7; `drop` advances over its payload. -/
def buildLoop (mem : ThumbByteLoop.Memory) (base pc : Nat) : List UInt8 → ThumbByteLoop.Memory
  | [] => mem
  | op :: tail =>
    let mem' := if op.toNat = 91 then markDest mem base pc else mem
    buildLoop mem' base (pc + 1 + buildSkip op) (tail.drop (buildSkip op))
termination_by bs => bs.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

private theorem buildLoop_bit (mem : ThumbByteLoop.Memory) (base pc i : Nat) (bs : List UInt8) :
    (buildLoop mem base pc bs (base + i / 8)).getLsbD (i % 8) =
      ((mem (base + i / 8)).getLsbD (i % 8) || decide (i ∈ EvmSpec.Bytecode.scan bs pc 0)) := by
  cases bs with
  | nil => simp [buildLoop, EvmSpec.Bytecode.scan]
  | cons op tail =>
    rw [buildLoop, buildSkip_eq, buildLoop_bit]
    by_cases hop : op.toNat = 91
    · have hs : EvmSpec.Bytecode.immediateSize op = 0 := by simp [EvmSpec.Bytecode.immediateSize, hop]
      simp [hop, hs, EvmSpec.Bytecode.scan, markDest_bit, Bool.or_assoc]
    · simp only [hop, ite_false, EvmSpec.Bytecode.scan]
      rw [JumpScan.scan_skip tail (pc + 1) (EvmSpec.Bytecode.immediateSize op)]
termination_by bs.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

/-- First clear the allocated bitmap, then mark instruction-start JUMPDESTs. -/
def buildBitmap (mem : ThumbByteLoop.Memory) (base count : Nat) (code : EvmSpec.Code) :
    ThumbByteLoop.Memory := buildLoop (ThumbByteLoop.zero mem base count) base 0 code.toList

/-- With enough allocated bytes to cover the code, the projected builder
establishes the exact bitmap relation required by `isDest_agrees`. -/
theorem buildBitmap_match (mem : ThumbByteLoop.Memory) (base count : Nat) (code : EvmSpec.Code)
    (hcount : code.size ≤ 8 * count) : BitmapMatch (buildBitmap mem base count code) base code := by
  intro i hi
  have hbyte : base ≤ base + i / 8 ∧ base + i / 8 < base + count := by omega
  rw [buildBitmap, buildLoop_bit, ThumbByteLoop.zero_at, ite_eq_left hbyte, JumpScan.table_agrees]
  have hz : (0 : BitVec 8).getLsbD (i % 8) = false := BitVec.getLsbD_zero
  rw [hz]
  rfl

private theorem buildLoop_outside (mem : ThumbByteLoop.Memory) (base pc count addr : Nat)
    (bs : List UInt8) (hsize : pc + bs.length ≤ 8 * count)
    (hout : addr < base ∨ base + count ≤ addr) :
    buildLoop mem base pc bs addr = mem addr := by
  cases bs with
  | nil => simp [buildLoop]
  | cons op tail =>
    rw [buildLoop]
    have hmark : markDest mem base pc addr = mem addr := by
      unfold markDest ThumbByteLoop.store
      simp only [List.length_cons] at hsize
      rw [ite_eq_right (by omega)]
    by_cases hdone : tail.length ≤ buildSkip op
    · rw [List.drop_eq_nil_iff.mpr hdone, buildLoop]
      split <;> simp only [hmark]
    · rw [buildLoop_outside _ base _ count addr _ (by
        simp only [List.length_cons] at hsize
        simp only [List.length_drop]
        omega) hout]
      split <;> simp only [hmark]
termination_by bs.length
decreasing_by
  subst bs
  simp only [List.length_cons, List.length_drop]
  omega

/-- The builder writes only within the allocated bitmap. -/
theorem buildBitmap_outside (mem : ThumbByteLoop.Memory) (base count : Nat) (code : EvmSpec.Code)
    (hcount : code.size ≤ 8 * count) (addr : Nat) (hout : addr < base ∨ base + count ≤ addr) :
    buildBitmap mem base count code addr = mem addr := by
  unfold buildBitmap
  rw [buildLoop_outside _ base 0 count addr _ (by simpa using hcount) hout,
    ThumbByteLoop.zero_at, ite_eq_right (by omega)]

-- The byte 0x5b at offset 3 is PUSH1 data; offsets 1 and 4 are both
-- destinations in the same bitmap byte. Start with every bit set.
example : buildBitmap (fun _ => 0xff) 0 1 #[0x5f, 0x5b, 0x60, 0x5b, 0x5b, 0x61] 0 = 0x12 := by
  simp [buildBitmap, buildLoop, buildSkip, markDest, ThumbByteLoop.store, ThumbByteLoop.zero]

/-- With a matching bitmap, the Thumb destination check succeeds exactly at
instruction-start JUMPDESTs. The code-length check covers out-of-bounds targets. -/
theorem isDest_success_iff (mem : ThumbByteLoop.Memory) (base : Nat) (len target : BitVec 32)
    (code : EvmSpec.Code) (hlen : len.toNat = code.size) (hbitmap : BitmapMatch mem base code) :
    isDest mem base len target = 0 ↔ target.toNat ∈ EvmSpec.Bytecode.validJumpdests code := by
  rw [isDest_eq, hlen]
  by_cases h : target.toNat < code.size
  · rw [hbitmap _ h, JumpScan.table_agrees]
    by_cases hm : target.toNat ∈ EvmSpec.Bytecode.validJumpdests code <;> simp [h, hm]
  · have hn : target.toNat ∉ EvmSpec.Bytecode.validJumpdests code := by
      have hlookup := JumpScan.lookup_out_of_bounds code target.toNat (Nat.le_of_not_gt h)
      simpa only [JumpScan.table_agrees, decide_eq_false_iff_not] using hlookup
    simp [h, hn]

/-- A matching bitmap survives a word store disjoint from its consulted bytes. -/
theorem BitmapMatch.storeWord (mem : ThumbByteLoop.Memory) (base addr : Nat)
    (value : BitVec 32) (code : EvmSpec.Code) (hbitmap : BitmapMatch mem base code)
    (hsep : ∀ i < code.size, base + i / 8 < addr ∨ addr + 4 ≤ base + i / 8) :
    BitmapMatch (ThumbMemory.storeWord mem addr value) base code := by
  intro i hi
  rw [ThumbMemory.storeWord_outside _ _ _ _ (hsep i hi)]
  exact hbitmap i hi

/-- A fitting instruction-start JUMPDEST passes the ordered validation.
The target store leaves the bitmap intact, which also supplies the lookup
invariant for the continuation. -/
theorem takeJumpFromFrame_accepts (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame scratch next len bitmap target : BitVec 32) (code : EvmSpec.Code)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hl : ThumbMemory.wordView mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView mem readable (frame + 40) = some bitmap)
    (ha : ThumbReturn.aligned (scratch + 224)) (hr : readable (scratch + 224) = true)
    (hne : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32) (hlen : len.toNat = code.size)
    (hbitmap : BitmapMatch mem bitmap.toNat code)
    (hsep : ∀ i < code.size, bitmap.toNat + i / 8 < scratch.toNat + 224 ∨
      scratch.toNat + 228 ≤ bitmap.toNat + i / 8)
    (hdecoded : fitU32 mem scratch.toNat = (true, target))
    (hdest : target.toNat ∈ EvmSpec.Bytecode.validJumpdests code) :
    let after := ThumbMemory.storeWord mem (scratch.toNat + 224) target
    takeJumpFromFrame mem readable frame scratch next = some ((0, target), after) ∧
      BitmapMatch after bitmap.toNat code := by
  dsimp only
  have hm := BitmapMatch.storeWord mem bitmap.toNat (scratch.toNat + 224) target code hbitmap hsep
  refine ⟨?_, hm⟩
  have hz := (isDest_success_iff _ bitmap.toNat len target code hlen hm).mpr hdest
  rw [takeJumpFromFrame_eq mem readable frame scratch next len bitmap hs hl hb ha hr hne hfit, hdecoded]
  dsimp only
  simp only [hz, ite_true]

/-- Successful ordered validation returns the decoded target and the target
save. If the bitmap still matches after the save, the target is an EVM
instruction-start JUMPDEST. -/
theorem takeJumpFromFrame_valid (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (frame scratch next len bitmap target : BitVec 32) (code : EvmSpec.Code)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hl : ThumbMemory.wordView mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView mem readable (frame + 40) = some bitmap)
    (ha : ThumbReturn.aligned (scratch + 224)) (hr : readable (scratch + 224) = true)
    (hne : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32) (hlen : len.toNat = code.size)
    (hbitmap : BitmapMatch after bitmap.toNat code)
    (hvalid : takeJumpFromFrame mem readable frame scratch next = some ((0, target), after)) :
    fitU32 mem scratch.toNat = (true, target) ∧
      after = ThumbMemory.storeWord mem (scratch.toNat + 224) target ∧
      target.toNat ∈ EvmSpec.Bytecode.validJumpdests code := by
  rw [takeJumpFromFrame_eq mem readable frame scratch next len bitmap hs hl hb ha hr hne hfit] at hvalid
  rcases he : fitU32 mem scratch.toNat with ⟨fits, decoded⟩
  rw [he] at hvalid
  cases fits with
  | false => simp at hvalid
  | true =>
    let saved := ThumbMemory.storeWord mem (scratch.toNat + 224) decoded
    let status := isDest saved bitmap.toNat len decoded
    change some ((status, if status = 0 then decoded else next), saved) = some ((0, target), after) at hvalid
    have hp := Option.some.inj hvalid
    have hz : status = 0 := congrArg (fun r => r.1.1) hp
    have hd : decoded = target := by
      have h := congrArg (fun r => r.1.2) hp
      change (if status = 0 then decoded else next) = target at h
      simpa only [ite_eq_left hz] using h
    have hm : saved = after := congrArg Prod.snd hp
    subst target after
    exact ⟨rfl, rfl, (isDest_success_iff saved bitmap.toNat len decoded code hlen hbitmap).mp hz⟩

/-- Under the bitmap relation, the modeled Thumb helper returns zero exactly
when the extracted Rust validator accepts the same address. -/
theorem isDest_agrees (mem : ThumbByteLoop.Memory) (base : Nat) (len target : BitVec 32)
    (code : Slice U8) (model : EvmSpec.Code) (p : Usize)
    (hlen : len.toNat = model.size) (hp : p.val = target.toNat)
    (hcode : model.toList = code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : code.val.length + 32 ≤ Usize.max) (hbitmap : BitmapMatch mem base model) :
    evm_ref.is_jumpdest code p = ok (isDest mem base len target == 0) := by
  rw [JumpScan.lookup_agrees code p model hcode hcap, hp, isDest_eq, hlen]
  by_cases h : target.toNat < model.size
  · rw [hbitmap _ h]
    cases (EvmSpec.Bytecode.jumpdestTable model).getD target.toNat false <;> simp [h]
  · rw [JumpScan.lookup_out_of_bounds _ _ (Nat.le_of_not_gt h)]
    simp [h]

/-- The extracted taken JUMPI removes both operands and sets its bytecode PC
to the fitting, validated destination. -/
theorem reference_jumpi_taken (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest]) (model : EvmSpec.Code)
    (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max)
    (hcond : cond.val.any (fun b => b.val != 0) = true)
    (hhigh : (dest.val.take 28).any (fun b => b.val != 0) = false)
    (hdest : (StopRefinement.targetLow dest).bv.toNat ∈ EvmSpec.Bytecode.validJumpdests model) :
    ∃ m', evm_ref.step m = ok (.Running, m') ∧ m'.status = .Running ∧
      m'.code = m.code ∧ m'.stack.val = pre ∧ m'.pc.val = (StopRefinement.targetLow dest).bv.toNat := by
  obtain ⟨stk, _, hstk, _, hstep⟩ := StopRefinement.reference_jumpi m hrun hpc hop pre cond dest hs
  let pc := UScalar.cast .Usize (StopRefinement.targetLow dest)
  have hv : pc.val = (StopRefinement.targetLow dest).bv.toNat := by
    unfold pc
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have hu : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
      change 2^32 ≤ 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h
      · rw [h]
      · rw [h]
        decide
    exact Nat.lt_of_lt_of_le (StopRefinement.targetLow dest).bv.isLt hu
  have hlook : evm_ref.is_jumpdest m.code pc = ok true := by
    rw [JumpScan.agrees m.code pc model hcode hcap, hv, decide_eq_true hdest]
  have hc : cond.val.any (fun b => b != 0#u8) = true := by simpa using hcond
  have hh : (dest.val.take 28).any (fun b => b != 0#u8) = false := by simpa using hhigh
  have hd : evm_ref.dest_index dest = ok (.Some pc) := by
    rw [StopRefinement.target_decode, hh]
    rfl
  refine ⟨{m with stack := stk, pc := pc}, ?_, hrun, rfl, hstk, hv⟩
  simpa [hc, hd, hlook] using hstep

/-- The Rust reference can execute the validated JUMPDEST immediately after
JUMPI. The second step advances by one without changing the remaining stack. -/
theorem reference_jumpdest_at_valid_target (m : evm_ref.Machine) (hrun : m.status = .Running)
    (model : EvmSpec.Code) (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max)
    (hdest : m.pc.val ∈ EvmSpec.Bytecode.validJumpdests model) :
    ∃ m', evm_ref.step m = ok (.Running, m') ∧ m'.status = .Running ∧
      m'.code = m.code ∧ m'.stack = m.stack ∧ m'.pc.val = m.pc.val + 1 := by
  have hfetch := JumpScan.validJumpdest_fetch model m.pc.val hdest
  rw [hcode, List.getElem?_map] at hfetch
  have hpc : m.pc.val < m.code.val.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hfetch
    contradiction
  rw [List.getElem?_eq_getElem hpc] at hfetch
  have hop : m.code.val[m.pc.val] = 91#u8 := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg UInt8.toNat (Option.some.inj hfetch)
    have hf : m.code.val[m.pc.val].val < 256 := m.code.val[m.pc.val].bv.isLt
    simpa [Nat.mod_eq_of_lt hf] using hv
  obtain ⟨pc', hnext, hval⟩ := StopRefinement.pc_add m.pc 1#usize (by
    change m.pc.val + 1 ≤ Usize.max
    omega)
  exact ⟨{m with pc := pc'}, StopRefinement.reference_jumpdest m hrun hpc hop pc' hnext,
    hrun, rfl, rfl, hval⟩

/-- The extracted JUMPI and its target JUMPDEST compose without a second
fetch assumption. -/
theorem reference_jumpi_jumpdest (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest]) (model : EvmSpec.Code)
    (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max)
    (hcond : cond.val.any (fun b => b.val != 0) = true)
    (hhigh : (dest.val.take 28).any (fun b => b.val != 0) = false)
    (hdest : (StopRefinement.targetLow dest).bv.toNat ∈ EvmSpec.Bytecode.validJumpdests model) :
    ∃ m' m'', evm_ref.step m = ok (.Running, m') ∧ evm_ref.step m' = ok (.Running, m'') ∧
      m''.status = .Running ∧ m''.code = m.code ∧ m''.stack.val = pre ∧
      m''.pc.val = (StopRefinement.targetLow dest).bv.toNat + 1 := by
  obtain ⟨m', hstep, hrun', hcode', hstk, htarget⟩ := reference_jumpi_taken m hrun hpc hop pre cond dest
    hs model hcode hcap hcond hhigh hdest
  obtain ⟨m'', hd, hr, hc, hs, hp⟩ := reference_jumpdest_at_valid_target m' hrun' model
    (by rw [hcode']; exact hcode) (by rwa [hcode']) (by rwa [htarget])
  exact ⟨m', m'', hstep, hd, hr, hc.trans hcode', (congrArg (·.val) hs).trans hstk,
    hp.trans (congrArg (· + 1) htarget)⟩

/-- The byte-mode branch decision matches the extracted step after two successful
pops. A rejected jump passes status 6 to DONE and keeps the post-dispatch r7;
the reference reports Invalid and keeps its original opcode PC. -/
theorem byteJumpi_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest])
    (mem : ThumbByteLoop.Memory) (condAddr destAddr bitmap : Nat) (len next : BitVec 32)
    (model : EvmSpec.Code) (hlen : len.toNat = model.size) (hnext : next.toNat = m.pc.val + 1)
    (hcode : model.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Usize.max) (hbitmap : BitmapMatch mem bitmap model)
    (hc : ∀ j : Fin 32, mem (condAddr + j.val) = (cond.val[j.val]'(by simp)).bv)
    (hd : ∀ j : Fin 32, mem (destAddr + j.val) = (dest.val[j.val]'(by simp)).bv) :
    let (status, pc) := byteJumpi mem condAddr destAddr bitmap len next
    (status = 0 ∧ ∃ m', evm_ref.step m = ok (.Running, m') ∧
      m'.stack.val = pre ∧ m'.pc.val = pc.toNat) ∨
    (status = 6 ∧ pc = next ∧ ∃ m', evm_ref.step m = ok (.Invalid, m') ∧
      m'.stack.val = pre ∧ m'.pc = m.pc) := by
  obtain ⟨stk, rn, hstk, hrn, hstep⟩ := StopRefinement.reference_jumpi m hrun hpc hop pre cond dest hs
  have hcond := condition_agrees mem condAddr cond hc
  unfold byteJumpi
  rw [hcond]
  cases hb : cond.val.any (fun b => b != 0#u8) with
  | false =>
    exact Or.inl ⟨rfl, {m with stack := stk, pc := rn}, by simpa only [hb, Bool.false_eq_true, ite_false] using hstep,
      hstk, hrn.trans hnext.symm⟩
  | true =>
    have hfit := fitU32_agrees mem destAddr dest hd
    cases hf : fitU32 mem destAddr with
    | mk fits target =>
      rw [hf] at hfit
      cases fits with
      | false =>
        have hbad : evm_ref.dest_index dest = ok .None := hfit
        exact Or.inr ⟨rfl, rfl, {m with stack := stk, status := .Invalid},
          by simpa [hb, hbad] using hstep, hstk, rfl⟩
      | true =>
        let p := UScalar.cast .Usize (⟨target⟩ : U32)
        have hsome : evm_ref.dest_index dest = ok (.Some p) := hfit
        have hp : p.val = target.toNat := by
          unfold p
          rw [UScalar.cast_val_eq]
          apply Nat.mod_eq_of_lt
          have ht := target.isLt
          have hu : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
            change 2^32 ≤ 2^System.Platform.numBits
            rcases System.Platform.numBits_eq with h | h <;> (rw [h]; try decide)
          exact Nat.lt_of_lt_of_le ht hu
        have hlook := isDest_agrees mem bitmap len target m.code model p hlen hp hcode hcap hbitmap
        have hstatus : isDest mem bitmap len target = 0 ∨ isDest mem bitmap len target = 6 := by
          rw [isDest_eq]
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
        simp only [ite_true]
        rcases hstatus with hv | hv
        · rw [hv]
          exact Or.inl ⟨rfl, {m with stack := stk, pc := p},
            by simpa [hb, hsome, hlook, hv] using hstep, hstk, hp⟩
        · rw [hv]
          exact Or.inr ⟨rfl, rfl, {m with stack := stk, status := .Invalid},
            by simpa [hb, hsome, hlook, hv] using hstep, hstk, rfl⟩

end PicoEvm.ThumbJump
