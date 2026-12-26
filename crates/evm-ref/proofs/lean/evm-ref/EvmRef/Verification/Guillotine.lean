import EvmSpec.Machine
import EvmRef.Verification.StopRefinement
import EvmRef.Verification.JumpScan
import EvmRef.Verification.SignExtendModel
import EvmRef.Verification.ThumbPush
import EvmRef.Verification.PushImmediateReference
import EvmSpec.Bytecode

/-! Bridge to the pinned guillotine-mini single-frame model. Gas, storage and
other fields not represented in `evm_ref.Machine` are not part of the relation.
This bridge covers selected single-frame opcodes; it does not identify
capped firmware execution with Ethereum transaction semantics. -/

open Aeneas.Std RustM
open PicoEvm.StopRefinement

namespace PicoEvm.Guillotine

/-- Interpret the reference's big-endian stack encoding. -/
def decodeWord (w : Aeneas.Std.Array U8 32#usize) : EvmSpec.Word :=
  (BitVec.fromBEBytes (w.val.map U8.bv)).setWidth 256

/-- Relate the bytecode and operand stack, with both stacks stored bottom-first. -/
def FrameMatch (m : evm_ref.Machine) (s : EvmSpec.State) : Prop :=
  s.pc = m.pc.val ∧
  s.code.toList = m.code.val.map (fun b => UInt8.ofNat b.val) ∧
  s.stack.toList = m.stack.val.map decodeWord

private theorem fetched_byte (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (i : Nat) (hi : i < m.code.val.length) :
    s.code.getD i 0 = UInt8.ofNat m.code.val[i].val := by
  have hget := congrArg (fun l : List UInt8 => l[i]?) h.2.1
  change s.code.toList[i]? = (m.code.val.map (fun b => UInt8.ofNat b.val))[i]? at hget
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hget
  rw [_root_.Array.getD_eq_getD_getElem?, ← _root_.Array.getElem?_toList, hget]
  rfl

private theorem fetched_opcode (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hpc : m.pc.val < m.code.val.length) :
    s.code.getD s.pc 0 = UInt8.ofNat m.code.val[m.pc.val].val := by
  rw [h.1, fetched_byte m s h _ hpc]

private theorem decode_word_u8 (b : U8) (w : Aeneas.Std.Array U8 32#usize)
    (hw : evm_ref.word_u8 b = ok w) : decodeWord w = EvmSpec.Word.ofNat b.val := by
  unfold evm_ref.word_u8 at hw
  have he := RustM.ok_injective hw
  subst w
  apply BitVec.eq_of_toNat_eq
  simp only [decodeWord, EvmSpec.Word.ofNat,
    BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (BitVec.fromLEBytes (b.bv :: List.replicate 31 (0#8))).toNat % 2^256 = b.val % 2^256
  rw [BitVec.fromLEBytes.eq_2, show BitVec.fromLEBytes (List.replicate 31 (0#8)) = 0 by decide]
  simp [BitVec.toNat_setWidth]


/-! ### PUSH2..PUSH32 -/

namespace PushModel

open PicoEvm.ThumbAdd (value)
open PicoEvm.ThumbMul (value_append)
open PicoEvm.SignExtendModel (beVal)
open PicoEvm.PushImmediate (loopWord loopWord_length)

/-- A foldl of a big-endian shift starts at `x` by shifting `x` up. -/
private theorem foldl_shift (xs : List U8) (x : Nat) :
    List.foldl (fun acc b => acc * 256 + b.val) x xs =
      x * 256 ^ xs.length + List.foldl (fun acc b => acc * 256 + b.val) 0 xs := by
  induction xs generalizing x with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih (x * 256 + a.val)]
    have hrest := ih a.val
    have hstep : List.foldl (fun acc b => acc * 256 + b.val) 0 (a :: rest) =
        List.foldl (fun acc b => acc * 256 + b.val) a.val rest := by
      rw [List.foldl_cons]
      have hz : (0 * 256 + a.val) = a.val := by omega
      rw [hz]
    rw [hstep, hrest, List.length_cons, Nat.pow_succ']
    have harith : (x * 256 + a.val) * 256 ^ rest.length =
        x * (256 * 256 ^ rest.length) + a.val * 256 ^ rest.length := by ring
    omega

private theorem foldl_zeros (k : Nat) :
    List.foldl (fun acc b => acc * 256 + b.val) 0 (List.replicate k 0#u8) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hz : (0 * 256 + (0#u8).val) = 0 := by decide
    rw [hz, ih]

private theorem foldl_app (f : Nat → U8 → Nat) (xs ys : List U8) :
    List.foldl f 0 (xs ++ ys) = List.foldl f (List.foldl f 0 xs) ys := by
  rw [List.foldl_append]

/-- `beVal` agrees with the left fold `bytesToNat` uses. -/
theorem beVal_foldl (l : List U8) :
    beVal l = List.foldl (fun acc b => acc * 256 + b.val) 0 l := by
  unfold beVal
  induction l with
  | nil => simp [value]
  | cons x xs ih =>
    rw [List.map_cons, List.reverse_cons, value_append]
    simp only [List.length_map, List.length_reverse]
    have hx : value [U8.bv x] = x.val := rfl
    rw [hx, ih, List.foldl_cons]
    have h0 : (0 * 256 + x.val) = x.val := by omega
    rw [h0, foldl_shift xs x.val]
    ring

/-- The immediate word's value equals the model's padded big-endian read. -/
theorem beVal_loopWord (c : CoreModels.alloc.vec.Vec U8) (s n : Nat) (_hn : n ≤ 32) :
    beVal (loopWord c s n n) =
      List.foldl (fun acc i => acc * 256 + (c.val.getD (s + 1 + i) 0#u8).val) 0
        (List.range n) := by
  rw [beVal_foldl]
  unfold loopWord
  rw [Nat.sub_self, List.replicate_zero, List.append_nil, foldl_app, foldl_zeros]
  rw [List.foldl_map]

/-- The model's padded immediate read is the same left fold. -/
theorem bytesToNat_readPadded (code : EvmSpec.Code) (s n : Nat) :
    EvmSpec.Bytecode.bytesToNat (EvmSpec.Bytecode.readPadded code (s + 1) n) =
      List.foldl (fun acc i => acc * 256 + (code.getD (s + 1 + i) 0).toNat) 0
        (List.range n) := by
  unfold EvmSpec.Bytecode.bytesToNat EvmSpec.Bytecode.readPadded
  rw [← Array.foldl_toList]
  have h1 : (Array.ofFn fun i : Fin n => code.getD (s + 1 + i.val) 0).toList =
      (List.range n).map (fun i => code.getD (s + 1 + i) 0) := by
    rw [Array.toList_ofFn]
    apply List.ext_getElem
    · simp [List.length_ofFn, List.length_map, List.length_range]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [h1, List.foldl_map]

/-- Pointwise-equal index maps give the same big-endian fold. -/
private theorem foldl_map_congr (A B : Nat → Nat) (l : List Nat)
    (h : ∀ i ∈ l, A i = B i) (init : Nat) :
    List.foldl (fun acc i => acc * 256 + A i) init l =
      List.foldl (fun acc i => acc * 256 + B i) init l := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have ha : A a = B a := h a (by simp)
    rw [ha]
    exact ih (fun i hi => h i (by simp [hi])) (init * 256 + B a)

theorem push_loopValue (m : evm_ref.Machine) (n : Nat) (hn : n ≤ 32) :
    beVal (loopWord m.code m.pc.val n n) =
      (EvmSpec.Bytecode.readPush
        (m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray m.pc.val n).toNat := by
  rw [beVal_loopWord m.code m.pc.val n hn]
  unfold EvmSpec.Bytecode.readPush
  rw [show EvmSpec.Word.ofNat (EvmSpec.Bytecode.bytesToNat
      (EvmSpec.Bytecode.readPadded ((m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray)
        (m.pc.val + 1) n)) =
      BitVec.ofNat 256 (EvmSpec.Bytecode.bytesToNat
        (EvmSpec.Bytecode.readPadded ((m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray)
          (m.pc.val + 1) n)) from rfl]
  rw [BitVec.toNat_ofNat, bytesToNat_readPadded]
  have hget : ∀ i, ((m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray.getD
      (m.pc.val + 1 + i) 0).toNat = (m.code.val.getD (m.pc.val + 1 + i) 0#u8).val := by
    intro i
    set t : List UInt8 := m.code.val.map (fun b : U8 => UInt8.ofNat b.val)
    have hlist : t.toArray.getD (m.pc.val + 1 + i) 0 = t.getD (m.pc.val + 1 + i) 0 := by
      rw [_root_.Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_toArray]
    rw [hlist]
    by_cases hi : m.pc.val + 1 + i < m.code.val.length
    · have htlen : m.pc.val + 1 + i < t.length := by simp [t]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlen]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [t, List.getElem_map]
      refine UInt8.toNat_ofNat_of_lt ?_
      have hbu : (m.code.val[m.pc.val + 1 + i]).val < 256 := by
        have hb := (m.code.val[m.pc.val + 1 + i]).bv.isLt
        simpa [UScalarTy.numBits] using hb
      simpa [UInt8.size] using hbu
    · have htlen : ¬ m.pc.val + 1 + i < t.length := by simp [t]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp htlen)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  have hcongr := foldl_map_congr
    (fun i => ((m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray.getD
      (m.pc.val + 1 + i) 0).toNat)
    (fun i => (m.code.val.getD (m.pc.val + 1 + i) 0#u8).val)
    (List.range n) (fun i _ => hget i) 0
  rw [hcongr]
  rw [Nat.mod_eq_of_lt]
  have hlenN : n ≤ 32 := hn
  have hbound : ∀ i, (m.code.val.getD (m.pc.val + 1 + i) 0#u8).val < 256 := by
    intro i
    by_cases hi : m.pc.val + 1 + i < m.code.val.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hb := (m.code.val[m.pc.val + 1 + i]).bv.isLt
      simpa [UScalarTy.numBits] using hb
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      decide
  have hlt : ∀ k, List.foldl (fun acc i => acc * 256 + (m.code.val.getD (m.pc.val + 1 + i) 0#u8).val)
      0 (List.range k) < 256 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [Nat.pow_succ']
      have hb := hbound k
      have hpos : 0 < 256 ^ k := Nat.pow_pos (by decide)
      nlinarith
  have hlt' := hlt n
  have hpow : 256 ^ n ≤ 2 ^ 256 := by
    have h1 : 256 ^ n = 2 ^ (8 * n) := by
      rw [show (256 : Nat) = 2^8 from rfl, Nat.pow_mul]
    rw [h1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end PushModel

/-- Complete PUSH1, below the stack cap and with gas for the model step.
The reference and firmware reject a missing immediate; Ethereum zero-pads it. -/
theorem push1_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hi : m.pc.val + 1 < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 96#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) :
    let w := EvmSpec.Word.ofNat m.code.val[m.pc.val + 1].val
    let s' := { s with pc := s.pc + 2, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := s.stack.push w }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hbound : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have : s.stack.size < 1024 := hspace
    scalar_tac
  obtain ⟨rwrd, p, stk, hw, hp, hstk, hstep⟩ :=
    StopRefinement.reference_push1 m hrun hi hop hbound
  have hpc : m.pc.val < m.code.val.length := by omega
  have hbyte : s.code.getD s.pc 0 = 96 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hb : s.code.getD (s.pc + 1) 0 = UInt8.ofNat m.code.val[m.pc.val + 1].val := by
    rw [h.1, fetched_byte m s h _ hi]
  have hread : EvmSpec.Bytecode.readPush s.code s.pc 1 =
      EvmSpec.Word.ofNat m.code.val[m.pc.val + 1].val := by
    simp [EvmSpec.Bytecode.readPush, EvmSpec.Bytecode.readPadded,
      EvmSpec.Bytecode.bytesToNat, _root_.Array.ofFn_succ, hb]
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
      EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, Nat.not_le.mpr hspace,
      hread, pure, Except.pure, Bind.bind, Except.bind]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 2 = p.val
      rw [h.1, hp]
    · change (s.stack.push _).toList = stk.val.map decodeWord
      rw [_root_.Array.toList_push, h.2.2, hstk, List.map_append]
      simp [decode_word_u8 _ _ hw]

/-- Complete PUSH2..PUSH32: the reference pushes the big-endian right-aligned
immediate and advances `n + 1`; the model zero-pads a truncated immediate, so
this agreement requires all `n` immediate bytes to be present. -/
theorem push_range_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127)
    (hpresent : m.pc.val + (op.val - 95) < m.code.val.length)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit)
    (hfit : m.pc.val + (op.val - 95) + 1 ≤ Usize.max) :
    let n := op.val - 95
    let w := EvmSpec.Bytecode.readPush s.code s.pc n
    let s' := { s with pc := s.pc + (n + 1), gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := s.stack.push w }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hstack : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have : s.stack.size < 1024 := hspace
    have h64 : Usize.max = 4294967295 ∨ Usize.max = 18446744073709551615 := by
      rcases System.Platform.numBits_eq with hb | hb
      · left; simp [Usize.max, Usize.numBits, UScalarTy.numBits, hb]
      · right; simp [Usize.max, Usize.numBits, UScalarTy.numBits, hb]
    rcases h64 with h64 | h64 <;> omega
  obtain ⟨n, hn, hcase⟩ :=
    PicoEvm.PushImmediate.reference_push_immediate m hrun hpc op hop hlo hhi hstack hfit
  have hnle : n.val ≤ 32 := by rw [hn]; omega
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  -- the inner branch: enough immediate bytes
  have hdeep : m.pc.val + n.val < m.code.val.length := by rw [hn]; exact hpresent
  have hbranch : ∃ (w : PicoEvm.PushImmediate.WB) (p : Usize)
      (stk : Slice (PicoEvm.PushImmediate.WB)),
      w.val = PicoEvm.PushImmediate.loopWord m.code m.pc.val n.val n.val ∧
      p.val = m.pc.val + n.val + 1 ∧ stk.val = m.stack.val ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
    cases hcase with
    | inl hL => exact hL.2
    | inr hR =>
      rw [hn] at hR
      exact absurd hpresent (Nat.not_lt.mpr hR.1)
  obtain ⟨w, p, stk, hwv, hpv, hstk, hstep⟩ := hbranch
  have hpcode : s.code.toList = m.code.val.map (fun b : U8 => UInt8.ofNat b.val) := h.2.1
  have hsrc : s.code = (m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray := by
    rw [← hpcode]
  have hwModel : decodeWord w = EvmSpec.Bytecode.readPush s.code s.pc (op.val - 95) := by
    have hdv : decodeWord w = BitVec.ofNat 256 (PicoEvm.SignExtendModel.beVal w.val) := by
      change AddReference.decode w = _
      rw [AddReference.decode_value]; rfl
    rw [hdv, hwv, hn]
    have hval := PushModel.push_loopValue m (op.val - 95) (by omega)
    have hcast : EvmSpec.Bytecode.readPush
        (m.code.val.map (fun b : U8 => UInt8.ofNat b.val)).toArray m.pc.val (op.val - 95) =
        EvmSpec.Bytecode.readPush s.code s.pc (op.val - 95) := by
      rw [hsrc, h.1]
    rw [hcast] at hval
    rw [hval]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by
      have := (EvmSpec.Bytecode.readPush s.code s.pc (op.val - 95)).isLt
      simpa using this)
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by
    have hlt : op.val < 256 := by
      have := op.bv.isLt
      simpa [UScalarTy.numBits] using this
    exact UInt8.toNat_ofNat_of_lt (by simpa [UInt8.size] using hlt)
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hpush : 0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f := by
    rw [htoNat]; omega
  have hnotdup : ¬ (0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f) := by
    rw [htoNat]; omega
  have hnotswap : ¬ (0x90 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x9f) := by
    rw [htoNat]; omega
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · have hgas3 : ¬ s.gas < EvmSpec.Gas.veryLow := Nat.not_lt.mpr hgas
    have hcap : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
    simp only [EvmSpec.step, hbyte, hnotword, hpush, hnotdup, hnotswap,
      EvmSpec.Gas.veryLow, EvmSpec.State.charge, EvmSpec.State.push, EvmSpec.State.next,
      ite_false, and_self, Bool.false_eq_true,
      pure, Except.pure, Bind.bind, Except.bind, ite_true]
    rw [htoNat]
    have h3 : ¬ (s.gas < (3 : Nat)) := by
      have hb : EvmSpec.Gas.veryLow = 3 := rfl
      omega
    simp only [h3, ite_false, hcap]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + (op.val - 95 + 1) = p.val
      rw [h.1, hpv, hn]
      omega
    · have hmapstk : s.stack.toList = m.stack.val.map decodeWord := h.2.2
      change (s.stack.push (EvmSpec.Bytecode.readPush s.code s.pc (op.val - 95))).toList =
        stk.val.map decodeWord
      rw [_root_.Array.toList_push, hmapstk, hstk, List.map_append]
      simp only [List.map_singleton]
      congr 1
      rw [hwModel]

/-- A truncated immediate is an intentional mismatch: the reference (like the
firmware) rejects the missing bytes, while the model zero-pads them and pushes
the result. -/
theorem truncated_push_range_outcomes (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127)
    (htrunc : m.code.val.length ≤ m.pc.val + (op.val - 95))
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hspace : s.stack.size < EvmSpec.stackLimit)
    (hfit : m.pc.val + (op.val - 95) + 1 ≤ Usize.max) :
    evm_ref.step m = ok (.Invalid, { m with status := .Invalid }) ∧
    EvmSpec.step s = .ok (.running, { s with
      pc := s.pc + ((op.val - 95) + 1)
      gas := s.gas - EvmSpec.Gas.veryLow
      stack := s.stack.push (EvmSpec.Bytecode.readPush s.code s.pc (op.val - 95)) }) := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hstack : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have h1024 : s.stack.size < 1024 := hspace
    have h64 : Usize.max = 4294967295 ∨ Usize.max = 18446744073709551615 := by
      rcases System.Platform.numBits_eq with hb | hb
      · left; simp [Usize.max, Usize.numBits, UScalarTy.numBits, hb]
      · right; simp [Usize.max, Usize.numBits, UScalarTy.numBits, hb]
    rcases h64 with h64 | h64 <;> omega
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn, hcase⟩ :=
      PicoEvm.PushImmediate.reference_push_immediate m hrun hpc op hop hlo hhi hstack hfit
    exact Or.elim hcase
      (fun hL => absurd htrunc (by have := hL.1; omega))
      (fun hR => hR.2)
  · have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
      rw [fetched_opcode m s h hpc, hop]
    have htoNat : (UInt8.ofNat op.val).toNat = op.val := by
      have hlt : op.val < 256 := by
        have := op.bv.isLt
        simpa [UScalarTy.numBits] using this
      exact UInt8.toNat_ofNat_of_lt (by simpa [UInt8.size] using hlt)
    have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
      rw [htoNat]
      unfold EvmSpec.wordOpAvailable
      have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
      have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
      have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
      have h4 : ¬ op.val = 0x1e := by omega
      simp [h1, h2, h3, h4]
    have hpush : 0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f := by
      rw [htoNat]; omega
    have hnotdup : ¬ (0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f) := by
      rw [htoNat]; omega
    have hnotswap : ¬ (0x90 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x9f) := by
      rw [htoNat]; omega
    have h3 : ¬ (s.gas < (3 : Nat)) := by
      have hb : EvmSpec.Gas.veryLow = 3 := rfl
      omega
    have hcap : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
    simp only [EvmSpec.step, hbyte, hnotword, hpush, hnotdup, hnotswap,
      EvmSpec.Gas.veryLow, EvmSpec.State.charge, EvmSpec.State.push, EvmSpec.State.next,
      h3, ite_false, hcap, and_self, Bool.false_eq_true,
      pure, Except.pure, Bind.bind, Except.bind, ite_true]
    rw [htoNat]

/-- At the model's stack limit, the model rejects PUSH2..PUSH32 with stack
overflow while the reference (which has no cap) still appends the word. -/
theorem push_range_overflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127)
    (hpresent : m.pc.val + (op.val - 95) < m.code.val.length)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hfull : s.stack.size ≥ EvmSpec.stackLimit)
    (hbound : s.stack.size + 1 ≤ Usize.max)
    (hfit : m.pc.val + (op.val - 95) + 1 ≤ Usize.max) :
    EvmSpec.step s = .error .stackOverflow ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hstack : m.stack.val.length + 1 ≤ Usize.max := by rw [hlen]; exact hbound
  obtain ⟨n, hn, hcase⟩ :=
    PicoEvm.PushImmediate.reference_push_immediate m hrun hpc op hop hlo hhi hstack hfit
  have hpresent' : m.pc.val + n.val < m.code.val.length := by rw [hn]; exact hpresent
  have hres : ∃ m', evm_ref.step m = ok (.Running, m') :=
    Or.elim hcase
      (fun hL => Exists.elim hL.2 fun w hw =>
        Exists.elim hw fun p hp =>
          Exists.elim hp fun stk hs =>
            ⟨{ m with pc := p, stack := stk }, hs.2.2.2⟩)
      (fun hR => absurd hpresent' (by
        have h := hR.1
        rw [hn] at h
        omega))
  refine ⟨?_, hres⟩
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by
    have hlt : op.val < 256 := by
      have := op.bv.isLt
      simpa [UScalarTy.numBits] using this
    exact UInt8.toNat_ofNat_of_lt (by simpa [UInt8.size] using hlt)
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hpush : 0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f := by
    rw [htoNat]; omega
  have hnotdup : ¬ (0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f) := by
    rw [htoNat]; omega
  have hnotswap : ¬ (0x90 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x9f) := by
    rw [htoNat]; omega
  have h3 : ¬ (s.gas < (3 : Nat)) := by
    have hb : EvmSpec.Gas.veryLow = 3 := rfl
    omega
  simp only [EvmSpec.step, hbyte, hnotword, hpush, hnotdup, hnotswap,
    EvmSpec.Gas.veryLow, EvmSpec.State.charge, EvmSpec.State.push, EvmSpec.State.next,
    h3, ite_false, hfull, ite_true, and_self, Bool.false_eq_true,
    pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Below `Gas.veryLow` only the model rejects PUSH2..PUSH32; the reference has
no gas meter and still executes (or rejects a truncated immediate). -/
theorem push_range_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127)
    (hgas : s.gas < EvmSpec.Gas.veryLow)
    (hspace : s.stack.size < EvmSpec.stackLimit)
    (hfit : m.pc.val + (op.val - 95) + 1 ≤ Usize.max) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ st r, evm_ref.step m = ok (st, r) := by
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by
    have hlt : op.val < 256 := by
      have := op.bv.isLt
      simpa [UScalarTy.numBits] using this
    exact UInt8.toNat_ofNat_of_lt (by simpa [UInt8.size] using hlt)
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hpush : 0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f := by
    rw [htoNat]; omega
  have hnotdup : ¬ (0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f) := by
    rw [htoNat]; omega
  have hnotswap : ¬ (0x90 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x9f) := by
    rw [htoNat]; omega
  have hshow : s.gas < (3 : Nat) := by
    have hb : EvmSpec.Gas.veryLow = 3 := rfl
    omega
  refine ⟨?_, ?_⟩
  · simp only [EvmSpec.step, hbyte, hnotword, hpush, hnotdup, hnotswap,
      EvmSpec.Gas.veryLow, EvmSpec.State.charge, hshow, ite_true]
    rfl
  · have hlen : m.stack.val.length = s.stack.size := by
      have := congrArg List.length h.2.2
      simpa using this.symm
    have hstack : m.stack.val.length + 1 ≤ Usize.max := by
      rw [hlen]
      have h1024 : s.stack.size < 1024 := hspace
      have h64 : Usize.max = 4294967295 ∨ Usize.max = 18446744073709551615 := by
        rcases System.Platform.numBits_eq with hb | hb
        · left; simp [Usize.max, Usize.numBits, UScalarTy.numBits, hb]
        · right; simp [Usize.max, Usize.numBits, UScalarTy.numBits, hb]
      rcases h64 with h64 | h64 <;> omega
    obtain ⟨n, hn, hcase⟩ :=
      PicoEvm.PushImmediate.reference_push_immediate m hrun hpc op hop hlo hhi hstack hfit
    have hres : ∃ st r, evm_ref.step m = ok (st, r) :=
      Or.elim hcase
        (fun hL => Exists.elim hL.2 fun w hw =>
          Exists.elim hw fun p hp =>
            Exists.elim hp fun stk hs =>
              ⟨.Running, _, hs.2.2.2⟩)
        (fun hR => ⟨.Invalid, _, hR.2⟩)
    exact hres

/-- Complete PUSH0 charges the model's `Gas.base`, pushes zero, and advances the
bytecode PC by one. The model requires SHANGHAI; the reference has no fork. -/
theorem push0_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 95#u8) (hgas : EvmSpec.Gas.base ≤ s.gas)
    (hfork : ¬ s.fork.isBefore .SHANGHAI) (hspace : s.stack.size < EvmSpec.stackLimit) :
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.base,
                       stack := s.stack.push 0 }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hbound : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have : s.stack.size < 1024 := hspace
    scalar_tac
  obtain ⟨w, p, stk, hw, hp, hstk, hstep⟩ :=
    StopRefinement.reference_push0 m hrun hpc hop hbound
  have hbyte : s.code.getD s.pc 0 = 95 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · have hnot : ¬ s.gas ≤ 1 := by
      have hb : EvmSpec.Gas.base = 2 := rfl
      omega
    have hsize : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, hfork, EvmSpec.State.charge,
      EvmSpec.State.push, EvmSpec.State.next, EvmSpec.Gas.base, hnot, hsize,
      pure, Except.pure, Bind.bind, Except.bind]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (s.stack.push _).toList = stk.val.map decodeWord
      rw [_root_.Array.toList_push, h.2.2, hstk, List.map_append]
      simp only [List.map_singleton]
      rw [decode_word_u8 0#u8 w hw]
      rfl

/-- Before SHANGHAI the model rejects PUSH0 while the reference executes it. -/
theorem push0_before_shanghai (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 95#u8) (hfork : s.fork.isBefore .SHANGHAI)
    (hspace : s.stack.size < EvmSpec.stackLimit) :
    EvmSpec.step s = .error .invalidOpcode ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hbound : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have : s.stack.size < 1024 := hspace
    scalar_tac
  obtain ⟨w, p, stk, hw, hp, hstk, hstep⟩ :=
    StopRefinement.reference_push0 m hrun hpc hop hbound
  have hbyte : s.code.getD s.pc 0 = 95 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hfor : s.fork.isBefore .SHANGHAI = true := hfork
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, hfor, pure, Except.pure,
    Bind.bind, Except.bind]
  rfl

/-- At the model's stack limit, the model rejects PUSH0 with stack overflow
while the reference still appends the word. -/
theorem push0_overflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 95#u8) (hgas : EvmSpec.Gas.base ≤ s.gas)
    (hfork : ¬ s.fork.isBefore .SHANGHAI) (hfull : s.stack.size ≥ EvmSpec.stackLimit)
    (hbound : s.stack.size + 1 ≤ Usize.max) :
    EvmSpec.step s = .error .stackOverflow ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hbound' : m.stack.val.length + 1 ≤ Usize.max := by rw [hlen]; exact hbound
  obtain ⟨w, p, stk, hw, hp, hstk, hstep⟩ :=
    StopRefinement.reference_push0 m hrun hpc hop hbound'
  have hbyte : s.code.getD s.pc 0 = 95 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hnot : ¬ s.gas ≤ 1 := by
    have hb : EvmSpec.Gas.base = 2 := rfl
    omega
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, hfork, EvmSpec.State.charge,
    EvmSpec.State.push, EvmSpec.State.next, EvmSpec.Gas.base, hnot, hfull,
    pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Truncated PUSH1 is an intentional mismatch: Pico rejects the missing
immediate, while the EVM model pads it with zero. -/
theorem truncated_push1_outcomes (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hlast : m.pc.val + 1 = m.code.val.length) (hop : m.code.val[m.pc.val] = 96#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hspace : s.stack.size < EvmSpec.stackLimit) :
    evm_ref.step m = ok (.Invalid, {m with status := .Invalid}) ∧
    EvmSpec.step s = .ok (.running, { s with
      pc := s.pc + 2
      gas := s.gas - EvmSpec.Gas.veryLow
      stack := s.stack.push 0 }) := by
  refine ⟨StopRefinement.reference_truncated_push1 m hrun hpc hlast hop, ?_⟩
  have hbyte : s.code.getD s.pc 0 = 96 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hsize : s.code.size = s.pc + 1 := by
    rw [← _root_.Array.length_toList, h.2.1, List.length_map, h.1, hlast]
  have hb : s.code.getD (s.pc + 1) 0 = 0 := by
    rw [_root_.Array.getD_eq_getD_getElem?, ← hsize]
    simp
  have hread : EvmSpec.Bytecode.readPush s.code s.pc 1 = 0 := by
    simp [EvmSpec.Bytecode.readPush, EvmSpec.Bytecode.readPadded, EvmSpec.Bytecode.bytesToNat,
      _root_.Array.ofFn_succ, hb, EvmSpec.Word.ofNat]
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
    EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, Nat.not_le.mpr hspace,
    hread, pure, Except.pure, Bind.bind, Except.bind]

/-- At the model's stack limit, the model rejects PUSH1 with stack overflow
while the firmware's `push_word` returns status 4. The reference has no cap,
so it still appends the word. This is a permanent scope boundary: the
firmware cap is 128 words and the model's is 1024. -/
theorem push1_overflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hi : m.pc.val + 1 < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 96#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (hfull : EvmSpec.stackLimit ≤ s.stack.size)
    (cap : Nat) (hcap : cap ≤ m.stack.val.length) :
    EvmSpec.step s = .error .stackOverflow ∧
    ThumbPush.push1Effect m.code.val (m.pc.val + 1) cap (m.stack.val.map (·.val)) =
      ⟨4, m.pc.val + 2, m.stack.val.map (·.val)⟩ := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hpc : m.pc.val < m.code.val.length := by omega
  have hbyte : s.code.getD s.pc 0 = 96 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hb : s.code.getD (s.pc + 1) 0 = UInt8.ofNat m.code.val[m.pc.val + 1].val :=
    by rw [h.1, fetched_byte m s h _ hi]
  refine ⟨?_, ?_⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
      EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hfull,
      pure, Except.pure, Bind.bind, Except.bind]
    rfl
  · simpa only using ThumbPush.full_stack m.code.val (m.pc.val + 1) cap (m.stack.val.map (·.val))
      hi (by simpa only [List.length_map] using hcap)

-- The explicit `Except.bind` reduction exposes the stack-capacity branch for
-- the following rewrite; removing it leaves an opaque nested match.
set_option linter.unusedSimpArgs false in
/-- SLOAD is the host-callback boundary. The reference returns `Pending`
unchanged, while the model pops the key, marks its slot warm, and pushes the
storage value. This theorem records that divergence rather than claiming that
the extracted machine implements storage. -/
theorem sload_pending_boundary (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 84#u8)
    (pre : List AddReference.WordBytes) (key : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [key])
    (cost : Nat) (hcost : cost = EvmSpec.sloadGas s.fork (!s.warm.contains (decodeWord key).toNat))
    (hgas : cost ≤ s.gas) (hspace : pre.length < EvmSpec.stackLimit) :
    let s' := { s with
      pc := s.pc + 1
      gas := s.gas - cost
      warm := s.warm.insert (decodeWord key).toNat
      stack := (pre.map decodeWord).toArray.push (s.storage.getD (decodeWord key).toNat 0) }
    EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Pending, { m with status := .Pending }) := by
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord key) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 84 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ (pre.map decodeWord).toArray.size ≥ EvmSpec.stackLimit := by
    simpa using Nat.not_le.mpr hspace
  refine ⟨?_, PicoEvm.StopRefinement.reference_sload_pending m hrun hpc hop⟩
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, hst, EvmSpec.State.pop,
    EvmSpec.State.charge, EvmSpec.State.push, EvmSpec.State.next, hcost,
    pure, Except.pure, Bind.bind, Except.bind]
  rw [if_neg (show ¬ s.gas < EvmSpec.sloadGas s.fork (!s.warm.contains (decodeWord key).toNat) from by
    rw [← hcost]; exact Nat.not_lt.mpr hgas)]
  simp only [Except.bind]
  rw [if_neg hcap]
  simp

/-- Successful ADD replaces two operands by their modular sum, preserves
all lower stack entries, and advances the bytecode PC by one. -/
theorem add_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 1#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (decodeWord second + decodeWord top) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ := StopRefinement.reference_add m hrun hpc hop pre second top hs
  have hw' : decodeWord w = decodeWord second + decodeWord top := hw
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 1 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.add, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind, BitVec.add_comm (decodeWord top)]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- Successful XOR replaces two operands by their bitwise XOR, preserves
all lower stack entries, and advances the bytecode PC by one. -/
theorem xor_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 24#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (decodeWord second ^^^ decodeWord top) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, _, hstep⟩ :=
    StopRefinement.reference_xor_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = decodeWord second ^^^ decodeWord top := hw
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 24 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.xor, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind, BitVec.xor_comm (decodeWord top)]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- Successful NOT replaces its operand by the 256-bit bitwise complement,
preserves the lower stack, and advances the bytecode PC by one. -/
theorem not_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 25#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := {s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (~~~decodeWord a)}
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_not_exact m hrun hpc hop pre a hs
  have hw' : decodeWord w = ~~~decodeWord a := hw
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = base.push (decodeWord a) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 25 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{m with pc := p, stack := stk}, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.not, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

theorem sub_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 3#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (decodeWord top - decodeWord second) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, _, hstep⟩ :=
    StopRefinement.reference_sub_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = decodeWord top - decodeWord second := hw
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 3 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.sub, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- With enough model gas, MUL replaces the top two words by their modular
product, preserves lower entries, and advances both PCs. -/
theorem mul_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 2#u8) (hgas : EvmSpec.Gas.low ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.low,
                       stack := base.push (decodeWord second * decodeWord top) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, _, hstep⟩ :=
    StopRefinement.reference_mul_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = decodeWord second * decodeWord top := hw
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 2 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.mul, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind, BitVec.mul_comm (decodeWord top)]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- Gas is outside `FrameMatch`: with two operands but too little model gas,
only the model rejects MUL. The extracted reference still executes the opcode. -/
theorem mul_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 2#u8) (hgas : s.gas < EvmSpec.Gas.low)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_mul_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 2 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{ code := m.code, pc := p, stack := stk, status := m.status }, hstep⟩⟩
  have hlt : s.gas < 5 := by simpa [EvmSpec.Gas.low] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.low, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Gas is outside `FrameMatch`: with two operands but too little model gas,
only the model rejects SUB. The extracted reference still executes the opcode. -/
theorem sub_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 3#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_sub_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 3 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{ code := m.code, pc := p, stack := stk, status := m.status }, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Gas is outside `FrameMatch`: with two operands but too little model gas,
only the model rejects XOR. The extracted reference still executes the opcode. -/
theorem xor_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 24#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_xor_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 24 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{ code := m.code, pc := p, stack := stk, status := m.status }, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With an operand but too little model gas, only the model rejects NOT. -/
theorem not_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 25#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ := StopRefinement.reference_not_exact m hrun hpc hop pre a hs
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord a) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 25 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Empty-stack NOT underflows before charging gas. -/
theorem not_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 25#u8) (hs : m.stack.val = []) :
    EvmSpec.step s = .error .stackUnderflow ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  refine ⟨?_, StopRefinement.reference_not_underflow m hrun hpc hop hs⟩
  have hbyte : s.code.getD s.pc 0 = 25 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hst : s.stack = #[] := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
    EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects BYTE. -/
theorem byte_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 26#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (a index : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [a]) ++ [index]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_byte_exact m hrun hpc hop pre a index hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord a)).push (decodeWord index) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 26 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects EQ. -/
theorem eq_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 20#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_eq_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 20 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With an operand but too little model gas, only the model rejects ISZERO. -/
theorem iszero_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 21#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_iszero_exact m hrun hpc hop pre a hs
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord a) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 21 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects AND. -/
theorem and_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 22#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_and_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 22 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects OR. -/
theorem or_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 23#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_or_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 23 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects LT. -/
theorem lt_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 16#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_lt_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 16 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects GT. -/
theorem gt_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 17#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_gt_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 17 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects SLT. -/
theorem slt_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 18#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_slt_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 18 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects SGT. -/
theorem sgt_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 19#u8) (hgas : s.gas < EvmSpec.Gas.veryLow)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_sgt_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 19 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 3 := by simpa [EvmSpec.Gas.veryLow] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.veryLow, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With operands but too little model gas, only the model rejects SIGNEXTEND. -/
theorem signextend_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 11#u8) (hgas : s.gas < EvmSpec.Gas.low)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, _, _, _, hstep⟩ :=
    StopRefinement.reference_signextend_exact m hrun hpc hop pre second top hs
  have hst : s.stack = ((pre.map decodeWord).toArray.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 11 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas < 5 := by simpa [EvmSpec.Gas.low] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
    EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas,
    EvmSpec.Gas.low, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

private theorem two_pop_underflow (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : (((m.code.val[m.pc.val] = 1#u8 ∨ m.code.val[m.pc.val] = 87#u8) ∨
      m.code.val[m.pc.val] = 2#u8) ∨ m.code.val[m.pc.val] = 3#u8) ∨ m.code.val[m.pc.val] = 24#u8)
    (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  have href := hop.elim (fun ho => ho.elim (fun ho => ho.elim
      (fun ho => StopRefinement.reference_two_pop_underflow m hrun hpc ho hs)
      (fun ho => StopRefinement.reference_mul_underflow m hrun hpc ho hs))
      (fun ho => StopRefinement.reference_sub_underflow m hrun hpc ho hs))
    (fun ho => StopRefinement.reference_xor_underflow m hrun hpc ho hs)
  obtain ⟨stk, hstk, hstep⟩ := href
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : (((s.code.getD s.pc 0 = 1 ∨ s.code.getD s.pc 0 = 87) ∨ s.code.getD s.pc 0 = 2) ∨
      s.code.getD s.pc 0 = 3) ∨ s.code.getD s.pc 0 = 24 := by
    rcases hop with (((hop | hop) | hop) | hop) | hop
    · exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [fetched_opcode m s h hpc, hop]; rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [fetched_opcode m s h hpc, hop]; rfl))))
    · exact Or.inl (Or.inl (Or.inr (by rw [fetched_opcode m s h hpc, hop]; rfl)))
    · exact Or.inl (Or.inr (by rw [fetched_opcode m s h hpc, hop]; rfl))
    · exact Or.inr (by rw [fetched_opcode m s h hpc, hop]; rfl)
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    rcases hbyte with (((hbyte | hbyte) | hbyte) | hbyte) | hbyte <;>
      (simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
        Bind.bind, Except.bind]; rfl)
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    rcases hbyte with (((hbyte | hbyte) | hbyte) | hbyte) | hbyte <;>
      (simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
        EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]; rfl)

/-- A short ADD stack produces underflow in both interpreters, even if the
model has no gas. The model reports an exception rather than a post-state. -/
theorem add_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 1#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow :=
  two_pop_underflow m s h hrun hpc (.inl (.inl (.inl (.inl hop)))) hs

/-- MUL reports stack underflow even with no gas. Only the reference
returns an exceptional machine snapshot, in which a lone operand is consumed. -/
theorem mul_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 2#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow :=
  two_pop_underflow m s h hrun hpc (.inl (.inl (.inr hop))) hs

/-- SUB reports stack underflow even with no gas. The reference consumes a lone
operand in its exceptional machine snapshot. -/
theorem sub_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 3#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow :=
  two_pop_underflow m s h hrun hpc (.inl (.inr hop)) hs

/-- XOR reports stack underflow even with no gas. The reference consumes a lone
operand in its exceptional machine snapshot. -/
theorem xor_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 24#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow :=
  two_pop_underflow m s h hrun hpc (.inr hop) hs

/-- With fewer than two operands, EQ underflows before charging gas. -/
theorem eq_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 20#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_eq_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 20 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, SIGNEXTEND underflows before charging gas. -/
theorem signextend_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 11#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_signextend_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 11 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, SLT underflows before charging gas. -/
theorem slt_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 18#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_slt_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 18 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, SGT underflows before charging gas. -/
theorem sgt_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 19#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_sgt_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 19 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, LT underflows before charging gas. -/
theorem lt_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 16#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_lt_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 16 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, GT underflows before charging gas. -/
theorem gt_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 17#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_gt_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 17 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, AND underflows before charging gas. -/
theorem and_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 22#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_and_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 22 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With fewer than two operands, OR underflows before charging gas. -/
theorem or_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 23#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_or_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 23 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

/-- With an empty stack, ISZERO underflows before charging gas. -/
theorem iszero_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 21#u8) (hs : m.stack.val = []) :
    EvmSpec.step s = .error .stackUnderflow ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  refine ⟨?_, StopRefinement.reference_iszero_underflow m hrun hpc hop hs⟩
  have hbyte : s.code.getD s.pc 0 = 21 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hst : s.stack = #[] := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
    EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With fewer than two operands, JUMPI underflows before checking gas or
the target. The reference consumes the destination if it was present. -/
theorem jumpi_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 87#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow :=
  two_pop_underflow m s h hrun hpc (.inl (.inl (.inl (.inr hop)))) hs

/-- With fewer than two operands, BYTE underflows before charging gas or
selecting a byte. The reference consumes a lone index if it was present. -/
theorem byte_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 26#u8) (hs : m.stack.val.length < 2) :
    EvmSpec.step s = .error .stackUnderflow ∧
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.stack.val = [] ∧
      m'.pc = m.pc ∧ m'.code = m.code ∧ m'.status = .Underflow := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_byte_underflow m hrun hpc hop hs
  refine ⟨?_, _, hstep, hstk, rfl, rfl, rfl⟩
  have hbyte : s.code.getD s.pc 0 = 26 := by rw [fetched_opcode m s h hpc, hop]; rfl
  cases he : m.stack.val with
  | nil =>
    have hst : s.stack = #[] := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
      Bind.bind, Except.bind]
    rfl
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    have hst : s.stack = (#[] : _root_.Array EvmSpec.Word).push (decodeWord top) := by
      apply _root_.Array.toList_inj.mp
      simp [h.2.2, he, hr]
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity,
      EvmSpec.State.pop, hst, pure, Except.pure, Bind.bind, Except.bind]
    rfl

private theorem value_zero (bs : List (BitVec 8)) :
    ThumbAdd.value bs = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction bs with
  | nil => simp [ThumbAdd.value]
  | cons b bs ih =>
    have he : ThumbAdd.value (b :: bs) = 0 ↔ b.toNat = 0 ∧ ThumbAdd.value bs = 0 := by
      simp only [ThumbAdd.value]
      omega
    rw [he, ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨hb, ht⟩
      exact ⟨BitVec.eq_of_toNat_eq hb, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨rfl, ht⟩

private theorem decoded_value (w : AddReference.WordBytes) :
    (decodeWord w).toNat = ThumbAdd.value (w.val.map U8.bv).reverse := by
  let bs := (w.val.map U8.bv).reverse
  have hlen : bs.length = 32 := by simp [bs]
  have hlt := Nat.lt_of_lt_of_eq (BitVec.fromLEBytes bs).isLt
    (congrArg (fun n => 2^(8*n)) hlen)
  simp only [decodeWord, BitVec.fromBEBytes, BitVec.toNat_setWidth, BitVec.toNat_cast]
  change (BitVec.fromLEBytes bs).toNat % 2^256 = _
  rw [Nat.mod_eq_of_lt hlt, AddReference.fromLEBytes_value]

private theorem bytes_zero (xs : List U8) :
    xs.any (fun b => b != 0#u8) = false ↔ ThumbAdd.value (xs.map U8.bv).reverse = 0 := by
    rw [value_zero, List.any_eq_false]
    simp only [List.mem_reverse, List.mem_map, Bool.not_eq_true, bne_eq_false_iff_eq]
    constructor
    · rintro h _ ⟨b, hb, rfl⟩
      rw [h b hb]; rfl
    · intro h b hb
      exact U8.bv_eq_imp_eq _ _ (h _ ⟨b, hb, rfl⟩)
private theorem nonzero_word (w : AddReference.WordBytes) :
    (w.val.any (fun b => b != 0#u8)) = decide ((decodeWord w).toNat ≠ 0) := by
  have hz : w.val.any (fun b => b != 0#u8) = false ↔ (decodeWord w).toNat = 0 := by
    rw [decoded_value, bytes_zero]
  cases ha : w.val.any (fun b => b != 0#u8) with
  | false => simp [hz.mp ha]
  | true =>
    have hn : (decodeWord w).toNat ≠ 0 := fun he => Bool.noConfusion (ha.symm.trans (hz.mpr he))
    simp [hn]

private theorem value_append (xs ys : List (BitVec 8)) :
    ThumbAdd.value (xs ++ ys) = ThumbAdd.value xs + 256^xs.length * ThumbAdd.value ys := by
  induction xs with
  | nil => simp [ThumbAdd.value]
  | cons x xs ih => simp [ThumbAdd.value, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_comm,
      Nat.mul_assoc, Nat.add_assoc]

private theorem low_bytes (w : AddReference.WordBytes) :
    w.val.drop 28 = [w.val[28]'(by simp), w.val[29]'(by simp),
      w.val[30]'(by simp), w.val[31]'(by simp)] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < 4 := by simpa using hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;> simp

private theorem target_value (w : AddReference.WordBytes) :
    (decodeWord w).toNat = (StopRefinement.targetLow w).val +
      2^32 * ThumbAdd.value ((w.val.take 28).map U8.bv).reverse := by
  have hlow : (StopRefinement.targetLow w).val = ThumbAdd.value ((w.val.drop 28).map U8.bv).reverse := by
    rw [low_bytes]
    unfold StopRefinement.targetLow Aeneas.Std.core.num.U32.from_be_bytes
    simp only [UScalar.val, BitVec.toNat_cast]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, AddReference.fromLEBytes_value]
    rfl
  rw [decoded_value, hlow]
  have he : (w.val.map U8.bv).reverse = ((w.val.drop 28).map U8.bv).reverse ++
      ((w.val.take 28).map U8.bv).reverse := by
    rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
  rw [he, value_append]
  simp

/-- The target decoder either supplies the exact address or rejects a word
outside the 32-bit range. -/
theorem target_decode_value (w : AddReference.WordBytes) :
    (∃ p : Usize, evm_ref.dest_index w = ok (.Some p) ∧ p.val = (decodeWord w).toNat) ∨
    (evm_ref.dest_index w = ok .None ∧ 2^32 ≤ (decodeWord w).toNat) := by
  have hv := target_value w
  cases hb : (w.val.take 28).any (fun b => b != 0#u8) with
  | false =>
    have hz := (bytes_zero _).mp hb
    refine Or.inl ⟨UScalar.cast .Usize (StopRefinement.targetLow w), ?_, ?_⟩
    · rw [StopRefinement.target_decode, hb]; rfl
    · rw [UScalar.cast_val_eq, hv, hz]
      have hbits : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
        change 2^32 ≤ 2^System.Platform.numBits
        rcases System.Platform.numBits_eq with hh | hh <;> (rw [hh]; try decide)
      simpa using Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (StopRefinement.targetLow w).bv.isLt hbits)
  | true =>
    have hn : ThumbAdd.value ((w.val.take 28).map U8.bv).reverse ≠ 0 := by
      intro he
      have hf := (bytes_zero _).mpr he
      rw [hb] at hf
      contradiction
    refine Or.inr ⟨?_, by omega⟩
    rw [StopRefinement.target_decode, hb]; rfl
/-- The plain-index array read, kept as a helper so the decoder's cast chain
never enters the simplifier. -/
private theorem indexRead (a : AddReference.WordBytes) (i : Usize) (hbl : i.val < a.val.length) :
    a.index_usize i = ok (a.val[i.val]'hbl) := by
  simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hbl]

/-- Successful BYTE replaces an index and source word by the selected
big-endian byte, preserving the lower stack and advancing both PCs. The
agreement is unconditional: oversized indices yield zero on both sides. -/
theorem byte_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 26#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (a index : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [a]) ++ [index])
    (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := {s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.byte (decodeWord index) (decodeWord a))}
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_byte_exact m hrun hpc hop pre a index hs
  have hw' : decodeWord w = EvmSpec.Word.byte (decodeWord index) (decodeWord a) := by
    have hda : decodeWord a = AddReference.decode a := rfl
    rcases target_decode_value index with ⟨target, hd, hn⟩ | ⟨hd, hn⟩
    · unfold evm_ref.byte_word at hw
      rw [hd] at hw
      simp only [bind_ok] at hw
      by_cases hlt : target < 32#usize
      · rw [if_pos hlt] at hw
        have hlt' : target.val < 32 := (UScalar.lt_equiv _ _).mp hlt
        rw [indexRead a target (by rw [AddReference.size]; exact hlt')] at hw
        simp only [bind_ok] at hw
        have hw8 := decode_word_u8 _ _ hw
        have hidx : ¬ (decodeWord index).toNat ≥ 32 := by omega
        simp only [EvmSpec.Word.byte, if_neg hidx, hda]
        rw [← hn, StopRefinement.decode_byte_value a target.val hlt']
        exact hw8
      · rw [if_neg hlt] at hw
        have hge : ¬ target.val < 32 := fun hc => hlt ((UScalar.lt_equiv _ _).mpr hc)
        have hidx : (decodeWord index).toNat ≥ 32 := by omega
        simp only [EvmSpec.Word.byte, if_pos hidx]
        rw [decode_word_u8 0#u8 _ hw]
        rfl
    · unfold evm_ref.byte_word at hw
      rw [hd] at hw
      simp only [bind_ok] at hw
      have hidx : (decodeWord index).toNat ≥ 32 :=
        Nat.le_trans (by decide : (32:Nat) ≤ 2^32) hn
      simp only [EvmSpec.Word.byte, if_pos hidx]
      rw [decode_word_u8 0#u8 _ hw]
      rfl
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord a)).push (decodeWord index) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 26 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{m with pc := p, stack := stk}, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.byte, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']


/-- Successful SIGNEXTEND extends the sign bit of the low bytes. -/
theorem signextend_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 11#u8) (hgas : EvmSpec.Gas.low ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.low,
                       stack := base.push (EvmSpec.Word.signextend (decodeWord top) (decodeWord second)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_signextend_exact m hrun hpc hop pre second top hs
  obtain ⟨r, hr, hrv⟩ := SignExtendReference.signextend_word_agrees top second
  have hwr : r = w := by
    rw [hw] at hr
    exact (RustM.ok_injective hr).symm
  subst r
  have hw' : decodeWord w = EvmSpec.Word.signextend (decodeWord top) (decodeWord second) := by
    have hd1 : decodeWord w = BitVec.ofNat 256 (SignExtendModel.beVal w.val) := by
      change AddReference.decode w = _
      rw [AddReference.decode_value]; rfl
    have hdt : decodeWord top = BitVec.ofNat 256 (SignExtendModel.beVal top.val) := by
      change AddReference.decode top = _
      rw [AddReference.decode_value]; rfl
    have hds : decodeWord second = BitVec.ofNat 256 (SignExtendModel.beVal second.val) := by
      change AddReference.decode second = _
      rw [AddReference.decode_value]; rfl
    rw [hd1, hrv, hdt, hds]
    exact SignExtendModel.decode_signextSpec top second
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 11 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.signextend, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- Successful SLT pushes 1 iff the top word is signed-less than the second. -/
theorem slt_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 18#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.slt (decodeWord top) (decodeWord second)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_slt_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.slt (decodeWord top) (decodeWord second) := by
    change AddReference.decode w =
      EvmSpec.Word.slt (AddReference.decode top) (AddReference.decode second)
    rw [hw]
    simp only [EvmSpec.Word.slt, EvmSpec.Word.ofBool]
    change (if EvmSpec.Word.toInt (AddReference.decode top) <
        EvmSpec.Word.toInt (AddReference.decode second) then (1 : BitVec 256) else 0) = _
    by_cases hq : EvmSpec.Word.toInt (AddReference.decode top) <
        EvmSpec.Word.toInt (AddReference.decode second)
    · simp [hq]
    · simp [hq]
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 18 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.slt, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw', EvmSpec.Word.slt]

/-- Successful SGT pushes 1 iff the top word is signed-greater than the second. -/
theorem sgt_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 19#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.sgt (decodeWord top) (decodeWord second)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_sgt_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.sgt (decodeWord top) (decodeWord second) := by
    change AddReference.decode w =
      EvmSpec.Word.sgt (AddReference.decode top) (AddReference.decode second)
    rw [hw]
    simp only [EvmSpec.Word.sgt, EvmSpec.Word.ofBool]
    change (if EvmSpec.Word.toInt (AddReference.decode top) >
        EvmSpec.Word.toInt (AddReference.decode second) then (1 : BitVec 256) else 0) = _
    by_cases hq : EvmSpec.Word.toInt (AddReference.decode top) >
        EvmSpec.Word.toInt (AddReference.decode second)
    · simp [hq]
    · simp [hq]
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 19 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.sgt, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw', EvmSpec.Word.sgt]

/-- Successful LT pushes 1 iff the top word is unsigned-less than the second. -/
theorem lt_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 16#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.lt (decodeWord top) (decodeWord second)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_lt_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.lt (decodeWord top) (decodeWord second) := by
    change AddReference.decode w =
      EvmSpec.Word.lt (AddReference.decode top) (AddReference.decode second)
    rw [hw]
    simp only [EvmSpec.Word.lt, EvmSpec.Word.ofBool]
    by_cases hq : AddReference.decode top < AddReference.decode second
    · have hq' : (AddReference.decode top).toNat < (AddReference.decode second).toNat := hq
      simp [hq, hq']
    · have hq' : ¬ (AddReference.decode top).toNat < (AddReference.decode second).toNat := hq
      simp [hq, hq']
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 16 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.lt, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw', EvmSpec.Word.lt]

/-- Successful GT pushes 1 iff the top word is unsigned-greater than the second. -/
theorem gt_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 17#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.gt (decodeWord top) (decodeWord second)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_gt_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.gt (decodeWord top) (decodeWord second) := by
    change AddReference.decode w =
      EvmSpec.Word.gt (AddReference.decode top) (AddReference.decode second)
    rw [hw]
    simp only [EvmSpec.Word.gt, EvmSpec.Word.ofBool]
    by_cases hq : AddReference.decode top > AddReference.decode second
    · have hq' : (AddReference.decode top).toNat > (AddReference.decode second).toNat := hq
      simp [hq, hq']
    · have hq' : ¬ (AddReference.decode top).toNat > (AddReference.decode second).toNat := hq
      simp [hq, hq']
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 17 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.gt, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw', EvmSpec.Word.gt]

/-- Successful AND replaces two operands by their bitwise AND. -/
theorem and_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 22#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (decodeWord top &&& decodeWord second) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_and_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.and (decodeWord top) (decodeWord second) := by
    change AddReference.decode w = EvmSpec.Word.and (AddReference.decode top) (AddReference.decode second)
    rw [hw]; rfl
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 22 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.and, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw', EvmSpec.Word.and]

/-- Successful OR replaces two operands by their bitwise OR. -/
theorem or_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 23#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (decodeWord top ||| decodeWord second) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_or_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.or (decodeWord top) (decodeWord second) := by
    change AddReference.decode w = EvmSpec.Word.or (AddReference.decode top) (AddReference.decode second)
    rw [hw]; rfl
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 23 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.or, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw', EvmSpec.Word.or]

/-- Successful EQ compares the two top words and pushes 1 or 0. -/
theorem eq_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 20#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.eq (decodeWord top) (decodeWord second)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_eq_exact m hrun hpc hop pre second top hs
  have hw' : decodeWord w = EvmSpec.Word.eq (decodeWord top) (decodeWord second) := by
    change AddReference.decode w = EvmSpec.Word.eq (AddReference.decode top) (AddReference.decode second)
    rw [hw]
    simp only [EvmSpec.Word.eq, EvmSpec.Word.ofBool]
    by_cases hq : AddReference.decode second = AddReference.decode top
    · have hb : AddReference.decode top = AddReference.decode second := hq.symm
      have hbe : (AddReference.decode top == AddReference.decode second) = true := by
        simp [beq_iff_eq, hb]
      simp [hq, hbe]
    · have hbe : (AddReference.decode top == AddReference.decode second) = false := by
        simp [beq_iff_eq]
        exact fun h => hq h.symm
      simp [hq, hbe]
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = (base.push (decodeWord second)).push (decodeWord top) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 20 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.eq, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- Successful ISZERO replaces the top word by 1 iff it is zero. -/
theorem iszero_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 21#u8) (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) (hspace : pre.length < EvmSpec.stackLimit) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                       stack := base.push (EvmSpec.Word.iszero (decodeWord a)) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, w, hp, hstk, hw, hstep⟩ :=
    StopRefinement.reference_iszero_exact m hrun hpc hop pre a hs
  have hw' : decodeWord w = EvmSpec.Word.iszero (decodeWord a) := by
    change AddReference.decode w = EvmSpec.Word.iszero (AddReference.decode a)
    rw [hw]
    simp only [EvmSpec.Word.iszero, EvmSpec.Word.ofBool]
    by_cases hq : AddReference.decode a = (0 : BitVec 256)
    · have htn : (AddReference.decode a).toNat = 0 := by rw [hq]; rfl
      rw [ite_eq_left hq, ite_eq_left (by rw [htn]; rfl)]
    · have htn : (AddReference.decode a).toNat ≠ 0 := by
        intro hc
        exact hq (BitVec.eq_of_toNat_eq (by rw [hc]; rfl))
      rw [ite_eq_right hq, ite_eq_right (by simp [htn])]
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = base.push (decodeWord a) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 21 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcap : ¬ base.size ≥ EvmSpec.stackLimit := by simpa [base] using Nat.not_le.mpr hspace
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.wordOpArity, hst,
      EvmSpec.State.pop, EvmSpec.State.charge, EvmSpec.wordOpGas, EvmSpec.wordOpResult,
      EvmSpec.Word.iszero, EvmSpec.State.push, EvmSpec.State.next, Nat.not_lt.mpr hgas, hcap,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (base.push _).toList = stk.val.map decodeWord
      simp [base, hstk, hw']

/-- A zero condition falls through without decoding the target. A taken
branch agrees on all 256-bit targets, including words too large for the
reference's 32-bit decoder, provided the code fits in that address space. -/
theorem jumpi_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 87#u8) (hgas : EvmSpec.Gas.high ≤ s.gas)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest])
    (hcap : m.code.val.length + 32 ≤ Usize.max)
    (hsize : s.code.size ≤ 2^32)
    (htable : s.jumpdests = EvmSpec.Bytecode.jumpdestTable s.code) :
    let base := {s with stack := (pre.map decodeWord).toArray, gas := s.gas - EvmSpec.Gas.high}
    if (decodeWord cond).toNat ≠ 0 ∧ s.jumpdests.getD (decodeWord dest).toNat false = false then
      EvmSpec.step s = .error .invalidJump ∧
        ∃ m', evm_ref.step m = ok (.Invalid, m') ∧ m'.status = .Invalid ∧
          m'.pc = m.pc ∧ m'.code = m.code ∧ m'.stack.val = pre
    else
      let s' := {base with pc := if (decodeWord cond).toNat = 0 then s.pc + 1 else (decodeWord dest).toNat}
      EvmSpec.step s = .ok (.running, s') ∧
        ∃ m', evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨stk, next, hstk, hnext, hstep⟩ := StopRefinement.reference_jumpi m hrun hpc hop pre cond dest hs
  have hbyte : s.code.getD s.pc 0 = 87 := by rw [fetched_opcode m s h hpc, hop]; rfl
  let stackBase := (pre.map decodeWord).toArray
  have hst : s.stack = (stackBase.push (decodeWord cond)).push (decodeWord dest) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, stackBase]
  rw [nonzero_word] at hstep
  by_cases hz : (decodeWord cond).toNat = 0
  · dsimp only
    rw [ite_eq_right (fun hh => hh.1 hz), ite_eq_left hz]
    refine ⟨?_, {m with stack := stk, pc := next}, ?_, ?_, hrun⟩
    · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst, stackBase,
        EvmSpec.State.charge, EvmSpec.State.next, Nat.not_lt.mpr hgas,
        hz, pure, Except.pure, Bind.bind, Except.bind]
    · simpa [hz] using hstep
    · exact ⟨by simp [hnext, h.1], h.2.1, by simp [hstk]⟩
  · have hcheck : (do
        let decoded ← evm_ref.dest_index dest
        match decoded with
        | .None => ok false
        | .Some target => evm_ref.is_jumpdest m.code target) =
        ok (s.jumpdests.getD (decodeWord dest).toNat false) := by
      rcases target_decode_value dest with ⟨target, hd, hn⟩ | ⟨hd, hn⟩
      · rw [hd, ← hn, htable]
        exact (Aeneas.Std.bind_ok _ _).trans (JumpScan.lookup_agrees m.code target s.code h.2.1 hcap)
      · rw [htable, JumpScan.lookup_out_of_bounds _ _ (Nat.le_trans hsize hn), hd]
        exact Aeneas.Std.bind_ok _ _
    by_cases hv : s.jumpdests.getD (decodeWord dest).toNat false = false
    · dsimp only
      rw [ite_eq_left ⟨hz, hv⟩]
      refine ⟨?_, {m with stack := stk, status := .Invalid}, ?_, rfl, rfl, rfl, hstk⟩
      · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
          EvmSpec.State.charge, Nat.not_lt.mpr hgas, hz, hv,
          pure, Except.pure, Bind.bind, Except.bind]
        rfl
      · rcases target_decode_value dest with ⟨target, hd, hn⟩ | ⟨hd, hn⟩
        · rw [hd, hv] at hcheck
          have ht : evm_ref.is_jumpdest m.code target = ok false :=
            (Aeneas.Std.bind_ok (CoreModels.core.option.Option.Some target) _).symm.trans hcheck
          simpa [hz, hd, ht] using hstep
        · simpa [hz, hd] using hstep
    · dsimp only
      rw [ite_eq_right (fun hh => hv hh.2), ite_eq_right hz]
      have hv' := Bool.eq_true_of_not_eq_false hv
      rcases target_decode_value dest with ⟨target, hd, hn⟩ | ⟨hd, hn⟩
      · rw [hd, hv'] at hcheck
        have ht : evm_ref.is_jumpdest m.code target = ok true :=
          (Aeneas.Std.bind_ok (CoreModels.core.option.Option.Some target) _).symm.trans hcheck
        refine ⟨?_, {m with stack := stk, pc := target}, ?_, ?_, hrun⟩
        · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst, stackBase,
            EvmSpec.State.charge, Nat.not_lt.mpr hgas, hz, hv',
            pure, Except.pure, Bind.bind, Except.bind]
        · simpa [hz, hd, ht] using hstep
        · exact ⟨hn.symm, h.2.1, by simp [hstk]⟩
      · exact (hv (by rw [htable, JumpScan.lookup_out_of_bounds _ _ (Nat.le_trans hsize hn)])).elim

/-- JUMP underflows before charging gas or looking up a target.
The destination scan is not reached on this path. -/
theorem jump_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 86#u8) (hs : m.stack.val = []) :
    EvmSpec.step s = .error .stackUnderflow ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  refine ⟨?_, StopRefinement.reference_jump_underflow m hrun hpc hop hs⟩
  have hbyte : s.code.getD s.pc 0 = 86 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hst : s.stack = #[] := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
    pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- JUMP agrees on every target accepted by the model's jump table, and on the
invalid-jump outcome. The reference has no gas meter, so the model's mid-gas
charge is explicit in the post-state. -/
theorem jump_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 86#u8) (hgas : EvmSpec.Gas.mid ≤ s.gas)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [dest])
    (hcap : m.code.val.length + 32 ≤ Usize.max)
    (hsize : s.code.size ≤ 2^32)
    (htable : s.jumpdests = EvmSpec.Bytecode.jumpdestTable s.code) :
    if s.jumpdests.getD (decodeWord dest).toNat false = false then
      EvmSpec.step s = .error .invalidJump ∧
        ∃ m', evm_ref.step m = ok (.Invalid, m') ∧ m'.status = .Invalid ∧
          m'.pc = m.pc ∧ m'.code = m.code ∧ m'.stack.val = pre
    else
      let s' := {s with
        pc := (decodeWord dest).toNat
        gas := s.gas - EvmSpec.Gas.mid
        stack := (pre.map decodeWord).toArray}
      EvmSpec.step s = .ok (.running, s') ∧
        ∃ m', evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  have hbyte : s.code.getD s.pc 0 = 86 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord dest) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hcheck : (do
      let decoded ← evm_ref.dest_index dest
      match decoded with
      | .None => ok false
      | .Some target => evm_ref.is_jumpdest m.code target) =
      ok (s.jumpdests.getD (decodeWord dest).toNat false) := by
    rcases target_decode_value dest with ⟨target, hd, hn⟩ | ⟨hd, hn⟩
    · rw [hd, ← hn, htable]
      exact (Aeneas.Std.bind_ok _ _).trans (JumpScan.lookup_agrees m.code target s.code h.2.1 hcap)
    · rw [htable, JumpScan.lookup_out_of_bounds _ _ (Nat.le_trans hsize hn), hd]
      exact Aeneas.Std.bind_ok _ _
  rcases target_decode_value dest with ⟨target, hd, hn⟩ | ⟨hd, hn⟩
  · have hcheck' := hcheck
    rw [hd] at hcheck'
    have ht : evm_ref.is_jumpdest m.code target =
        ok (s.jumpdests.getD (decodeWord dest).toNat false) :=
      (Aeneas.Std.bind_ok (CoreModels.core.option.Option.Some target) _).symm.trans hcheck'
    by_cases hv : s.jumpdests.getD (decodeWord dest).toNat false = false
    · dsimp only
      rw [ite_eq_left hv]
      obtain ⟨stk, hstk, hstep⟩ :=
        StopRefinement.reference_jump_invalid_target m hrun hpc hop pre dest target hs hd
          (ht.trans (congrArg ok hv))
      refine ⟨?_, {m with stack := stk, status := .Invalid}, ?_, rfl, rfl, rfl, hstk⟩
      · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
          EvmSpec.State.charge, Nat.not_lt.mpr hgas, hv, pure, Except.pure, Bind.bind, Except.bind]
        rfl
      · exact hstep
    · dsimp only
      rw [ite_eq_right hv]
      have hv' := Bool.eq_true_of_not_eq_false hv
      obtain ⟨stk, hstk, hstep⟩ :=
        StopRefinement.reference_jump_valid m hrun hpc hop pre dest target hs hd
          (ht.trans (congrArg ok hv'))
      refine ⟨?_, {m with stack := stk, pc := target}, hstep, ?_, hrun⟩
      · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
          EvmSpec.State.charge, Nat.not_lt.mpr hgas, hv', pure, Except.pure, Bind.bind, Except.bind]
      · exact ⟨hn.symm, h.2.1, by simp [hstk]⟩
  · dsimp only
    rw [ite_eq_left (by
      rw [htable, JumpScan.lookup_out_of_bounds _ _ (Nat.le_trans hsize hn)])]
    obtain ⟨stk, hstk, hstep⟩ :=
      StopRefinement.reference_jump_oversized m hrun hpc hop pre dest hs hd
    refine ⟨?_, {m with stack := stk, status := .Invalid}, ?_, rfl, rfl, rfl, hstk⟩
    · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
        EvmSpec.State.charge, Nat.not_lt.mpr hgas,
        show s.jumpdests.getD (decodeWord dest).toNat false = false by
          rw [htable, JumpScan.lookup_out_of_bounds _ _ (Nat.le_trans hsize hn)],
        pure, Except.pure, Bind.bind, Except.bind]
      rfl
    · exact hstep

/-- With a destination but too little model gas, only the model rejects JUMP.
The reference either jumps or reports an invalid target because it has no gas meter. -/
theorem jump_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 86#u8) (hgas : s.gas < EvmSpec.Gas.mid)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [dest]) :
    EvmSpec.step s = .error .outOfGas := by
  have hbyte : s.code.getD s.pc 0 = 86 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord dest) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hlt : s.gas < 8 := by simpa [EvmSpec.Gas.mid] using hgas
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
    EvmSpec.State.charge, EvmSpec.Gas.mid, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Both independent bytecode interpreters stop at STOP, without a gas or
stack-size precondition. The reference changes only its run status. -/
theorem stop_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 0#u8) :
    EvmSpec.step s = .ok (.stopped, s) ∧
    evm_ref.step m = ok (.Stop, { m with status := .Stop }) ∧
    FrameMatch { m with status := .Stop } s := by
  refine ⟨?_, StopRefinement.reference_stop m hrun hpc hop, h⟩
  have hbyte : s.code.getD s.pc 0 = 0 := by rw [fetched_opcode m s h hpc, hop]; rfl
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, pure, Except.pure]

/-- Explicit INVALID is an exceptional halt in the independent model and
sets the reference's invalid status. This does not cover native sentinels. -/
theorem invalid_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 254#u8) :
    EvmSpec.step s = .error .invalidOpcode ∧
    evm_ref.step m = ok (.Invalid, { m with status := .Invalid }) := by
  refine ⟨?_, StopRefinement.reference_invalid m hrun hpc hop⟩
  have hbyte : s.code.getD s.pc 0 = 254 := by rw [fetched_opcode m s h hpc, hop]; rfl
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.unsupportedOpcode]
  rfl

/-- JUMPDEST preserves the frame relation while advancing each bytecode PC.
The Ethereum side still charges gas; the Pico reference does not. -/
theorem jumpdest_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 91#u8) (hgas : EvmSpec.Gas.jumpdest ≤ s.gas) :
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest }
    ∃ pc' : Usize, EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, { m with pc := pc' }) ∧
      FrameMatch { m with pc := pc' } s' := by
  have hwithin := m.code.property
  have hspec := Usize.add_bv_spec (x := m.pc) (y := 1#usize) (by scalar_tac)
  have hbyte : s.code.getD s.pc 0 = 91 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hstep (pc' : Usize) (hnext : m.pc + 1#usize = ok pc') (hval : pc'.val = m.pc.val + 1) :
      EvmSpec.step s = .ok (.running, { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest }) ∧
      evm_ref.step m = ok (.Running, { m with pc := pc' }) ∧
      FrameMatch { m with pc := pc' } { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest } := by
    refine ⟨?_, StopRefinement.reference_jumpdest m hrun hpc hop pc' hnext, ?_⟩
    · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
        EvmSpec.State.next, Nat.not_lt.mpr hgas, pure, Except.pure, Bind.bind, Except.bind]
    · exact ⟨by change s.pc + 1 = pc'.val; rw [hval, h.1], h.2⟩
  have heq := UScalar.add_equiv m.pc 1#usize
  cases hm : (m.pc + 1#usize : RustM Usize).match with
  | ok pc' =>
    rw [hm] at heq
    exact ⟨pc', hstep pc' (RustM.match.isOk.mp hm) (by simpa using heq.2.1)⟩
  | vis e k =>
    rw [RustM.match.isVis.mp hm] at hspec
    exact (WP.spec_vis e k |>.mp hspec).elim
  | div =>
    rw [RustM.match.isDiv.mp hm] at hspec
    exact (WP.spec_div.mp hspec).elim

/-- There are enough successful iterator advances for the indicated run.
This is an input condition on the extracted bounded runner, not a claim
about the firmware's instruction budget. -/
def HasFuel (iter : CoreModels.core.ops.range.Range Usize) : Nat → Prop
  | 0 => True
  | n + 1 => ∃ tick next,
      CoreModels.core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        CoreModels.core.Usize.Insts.CoreIterRangeStep iter =
          ok (CoreModels.core.option.Option.Some tick, next) ∧ HasFuel next n

/-- Both bounded runners stop at or beyond end of code without a fetch. -/
theorem eof_runs (m : evm_ref.Machine) (s : EvmSpec.State)
    (iter : CoreModels.core.ops.range.Range Usize) (fuel : Nat)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.code.val.length ≤ m.pc.val) (hfuel : HasFuel iter 1) :
    evm_ref.run_loop iter m = ok (.Stop, {m with status := .Stop}) ∧
    EvmSpec.run (fuel + 1) s = .ok {
      status := .stop
      gasRemaining := s.gas
      refund := s.refund
      output := #[] } ∧ FrameMatch {m with status := .Stop} s := by
  obtain ⟨tick, next, hnext, _⟩ := hfuel
  refine ⟨StopRefinement.reference_loop_eof m hrun hpc iter next tick hnext, ?_, h⟩
  have hend : s.code.size ≤ s.pc := by
    rwa [← _root_.Array.length_toList, h.2.1, List.length_map, h.1]
  simp [EvmSpec.run, hend, pure, Except.pure]

/-- A straight-line block of JUMPDESTs ending in an explicit STOP. -/
def StopPrefix (code : List U8) (pc n : Nat) : Prop :=
  (∀ j < n, code[pc + j]? = some 91#u8) ∧ code[pc + n]? = some 0#u8

private theorem at_byte {code : List U8} {i : Nat} {b : U8}
    (h : code[i]? = some b) : ∃ hi : i < code.length, code[i]'hi = b := by
  by_cases hi : i < code.length
  · exact ⟨hi, Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)⟩
  · simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)] at h

private theorem model_pc_valid (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hpc : m.pc.val < m.code.val.length) : s.pc < s.code.size := by
  rw [← _root_.Array.length_toList, h.2.1, List.length_map, h.1]
  exact hpc

/-- The bounded runners agree on an arbitrary-length JUMPDEST prefix followed
by STOP. Both advance by `n` bytes; only the Ethereum model charges gas.
This is bytecode-loop agreement, not a firmware dispatch theorem. -/
theorem stop_prefix_runs (n : Nat) (m : evm_ref.Machine) (s : EvmSpec.State)
    (iter : CoreModels.core.ops.range.Range Usize)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hcode : StopPrefix m.code.val m.pc.val n) (hgas : n ≤ s.gas)
    (hfuel : HasFuel iter (n + 1)) :
    (∃ pc' : Usize, pc'.val = m.pc.val + n ∧
      evm_ref.run_loop iter m = ok (.Stop, { m with pc := pc', status := .Stop })) ∧
    EvmSpec.run (n + 1) s = .ok {
      status := .stop
      gasRemaining := s.gas - n
      refund := s.refund
      output := #[] } := by
  induction n generalizing m s iter with
  | zero =>
    obtain ⟨tick, next, hnext, _⟩ := hfuel
    obtain ⟨hpc, hop⟩ := at_byte (by simpa using hcode.2)
    refine ⟨⟨m.pc, by simp, StopRefinement.reference_loop_stop m hrun hpc hop iter next tick hnext⟩, ?_⟩
    simp [EvmSpec.run, Nat.not_le.mpr (model_pc_valid m s h hpc),
      (stop_agreement m s h hrun hpc hop).1, pure, Except.pure]
  | succ n ih =>
    obtain ⟨tick, next, hnext, hrest⟩ := hfuel
    obtain ⟨hpc, hop⟩ := at_byte (by simpa using hcode.1 0 (Nat.zero_lt_succ n))
    have hcharge : EvmSpec.Gas.jumpdest ≤ s.gas := by simp [EvmSpec.Gas.jumpdest]; omega
    obtain ⟨p, hev, hstep, hframe⟩ := jumpdest_agreement m s h hrun hpc hop hcharge
    have hp : p.val = m.pc.val + 1 := by
      have heq := hframe.1
      change s.pc + 1 = p.val at heq
      rw [← heq, h.1]
    have hprefix : StopPrefix m.code.val p.val n := by
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hp, show m.pc.val + 1 + j = m.pc.val + (j + 1) by omega]
        exact hcode.1 (j + 1) (by omega)
      · rw [hp, show m.pc.val + 1 + n = m.pc.val + (n + 1) by omega]
        exact hcode.2
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest }
    obtain ⟨⟨last, hlast, hl⟩, hr⟩ :=
      ih { m with pc := p } s' next hframe hrun hprefix
        (by dsimp [s', EvmSpec.Gas.jumpdest]; omega) hrest
    change last.val = p.val + n at hlast
    refine ⟨⟨last, by omega, ?_⟩, ?_⟩
    · rw [StopRefinement.reference_loop_continue _ _ hstep iter next tick hnext]
      exact hl
    · rw [EvmSpec.run]
      simp only [Nat.not_le.mpr (model_pc_valid m s h hpc), ite_false, hev]
      simpa only [s', EvmSpec.Gas.jumpdest, Nat.sub_sub, Nat.add_comm 1 n] using hr

/-- A finite, certified path to an explicit STOP. Intermediate steps carry
actual equations for both interpreters and preserve the frame relation. -/
inductive CheckedBlock (last : evm_ref.Machine) (finish : EvmSpec.State) :
    Nat → evm_ref.Machine → EvmSpec.State → Prop
  | stop (h : FrameMatch last finish) (hrun : last.status = .Running)
      (hpc : last.pc.val < last.code.val.length) (hop : last.code.val[last.pc.val] = 0#u8) :
      CheckedBlock last finish 1 last finish
  | advance {n m s m' s'} (h : FrameMatch m s)
      (hpc : m.pc.val < m.code.val.length)
      (href : evm_ref.step m = ok (.Running, m'))
      (hspec : EvmSpec.step s = .ok (.running, s'))
      (tail : CheckedBlock last finish n m' s') :
      CheckedBlock last finish (n + 1) m s

/-- The bounded runners follow a certified path to STOP. This includes the
frame relation at exit but does not assert that every program yields a path. -/
theorem CheckedBlock.runs {last finish n m s}
    (trace : CheckedBlock last finish n m s)
    (iter : CoreModels.core.ops.range.Range Usize) (hfuel : HasFuel iter n) :
    evm_ref.run_loop iter m = ok (.Stop, {last with status := .Stop}) ∧
    EvmSpec.run n s = .ok {
      status := .stop
      gasRemaining := finish.gas
      refund := finish.refund
      output := #[] } ∧ FrameMatch {last with status := .Stop} finish := by
  induction trace generalizing iter with
  | stop h hrun hpc hop =>
    obtain ⟨tick, next, hnext, _⟩ := hfuel
    refine ⟨StopRefinement.reference_loop_stop _ hrun hpc hop iter next tick hnext, ?_, h⟩
    simp [EvmSpec.run, Nat.not_le.mpr (model_pc_valid _ _ h hpc),
      (stop_agreement _ _ h hrun hpc hop).1, pure, Except.pure]
  | advance h hpc href hspec tail ih =>
    obtain ⟨tick, next, hnext, htail⟩ := hfuel
    obtain ⟨hr, hs, hf⟩ := ih next htail
    refine ⟨?_, ?_, hf⟩
    · rw [StopRefinement.reference_loop_continue _ _ href iter next tick hnext]
      exact hr
    · rwa [EvmSpec.run, ite_eq_right (Nat.not_le.mpr (model_pc_valid _ _ h hpc)), hspec]

/-- Complete PC charges the model's `Gas.base`, pushes the program counter, and
advances the bytecode PC by one. The reference truncates the counter to 32 bits,
so the theorem requires the model PC to fit. -/
theorem pc_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 88#u8) (hgas : EvmSpec.Gas.base ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) (hfit : m.pc.val < 2^32) :
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.base,
                       stack := s.stack.push (EvmSpec.Word.ofNat m.pc.val) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hbound : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have : s.stack.size < 1024 := hspace
    scalar_tac
  obtain ⟨w, p, stk, hw, hdec, hp, hstk, hstep⟩ :=
    StopRefinement.reference_pc_exact m hrun hpc hop hbound
  have hbyte : s.code.getD s.pc 0 = 88 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · have hnot : ¬ s.gas ≤ 1 := by
      have hb : EvmSpec.Gas.base = 2 := rfl
      omega
    have hsize : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
      EvmSpec.State.push, EvmSpec.State.next, EvmSpec.Gas.base, hnot, hsize,
      pure, Except.pure, Bind.bind, Except.bind]
    rw [h.1]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (s.stack.push _).toList = stk.val.map decodeWord
      rw [_root_.Array.toList_push, h.2.2, hstk, List.map_append]
      simp only [List.map_singleton]
      have hm : m.pc.val % 2^32 = m.pc.val := Nat.mod_eq_of_lt hfit
      have hpcw : EvmSpec.Word.ofNat m.pc.val = EvmSpec.Word.ofNat (m.pc.val % 2^32) := by
        rw [hm]
      rw [hpcw]
      have : decodeWord w = BitVec.ofNat 256 (m.pc.val % 2^32) := by
        change AddReference.decode w = _
        exact hdec
      rw [this]
      rfl


/-- Complete CODESIZE charges the model's `Gas.base`, pushes the code length,
and advances the bytecode PC by one. The reference truncates the length to 32
bits, so the theorem requires the length to fit. -/
theorem codesize_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 56#u8) (hgas : EvmSpec.Gas.base ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) (hfit : m.code.val.length < 2^32) :
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.base,
                       stack := s.stack.push (EvmSpec.Word.ofNat m.code.val.length) }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  have hlen : m.stack.val.length = s.stack.size := by
    have hlen := congrArg List.length h.2.2
    simpa using hlen.symm
  have hbound : m.stack.val.length + 1 ≤ Usize.max := by
    rw [hlen]
    have : s.stack.size < 1024 := hspace
    scalar_tac
  obtain ⟨w, p, stk, u, hu, huv, hw, hdec, hp, hstk, hstep⟩ :=
    StopRefinement.reference_codesize_exact m hrun hpc hop hbound
  have hbyte : s.code.getD s.pc 0 = 56 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hcodelen : s.code.size = m.code.val.length := by
    have := congrArg List.length h.2.1
    simpa using this
  have hm : m.code.val.length % 2^32 = m.code.val.length := Nat.mod_eq_of_lt hfit
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · have hnot : ¬ s.gas ≤ 1 := by
      have hb : EvmSpec.Gas.base = 2 := rfl
      omega
    have hsize : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
      EvmSpec.State.push, EvmSpec.State.next, EvmSpec.Gas.base, hnot, hsize, hcodelen,
      pure, Except.pure, Bind.bind, Except.bind]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change (s.stack.push (EvmSpec.Word.ofNat m.code.val.length)).toList =
        stk.val.map decodeWord
      rw [_root_.Array.toList_push, h.2.2, hstk, List.map_append]
      simp only [List.map_singleton]
      have hw' : decodeWord w = EvmSpec.Word.ofNat m.code.val.length := by
        change AddReference.decode w = EvmSpec.Word.ofNat m.code.val.length
        rw [hdec, hm]
        rfl
      rw [hw']

/-- Prepend a successful CODESIZE to a checked suffix. -/
theorem CheckedBlock.prepend_codesize {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 56#u8)
    (hgas : EvmSpec.Gas.base ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) (hfit : m.code.val.length < 2^32)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.base
        stack := s.stack.push (EvmSpec.Word.ofNat m.code.val.length) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ :=
    codesize_agreement m s h hrun hpc hop hgas hspace hfit
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a complete PUSH2..PUSH32 to a checked suffix. The immediate must be
present: the model zero-pads a truncated one while the reference rejects it. -/
theorem CheckedBlock.prepend_push {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127)
    (hpresent : m.pc.val + (op.val - 95) < m.code.val.length)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hspace : s.stack.size < EvmSpec.stackLimit)
    (hfit : m.pc.val + (op.val - 95) + 1 ≤ Usize.max)
    (suffix : let s' := { s with
        pc := s.pc + ((op.val - 95) + 1)
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := s.stack.push (EvmSpec.Bytecode.readPush s.code s.pc (op.val - 95)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ :=
    push_range_agreement m s h hrun hpc op hop hlo hhi hpresent hgas hspace hfit
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful PC to a checked suffix. -/
theorem CheckedBlock.prepend_pc {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 88#u8)
    (hgas : EvmSpec.Gas.base ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) (hfit : m.pc.val < 2^32)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.base
        stack := s.stack.push (EvmSpec.Word.ofNat m.pc.val) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ :=
    pc_agreement m s h hrun hpc hop hgas hspace hfit
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful PUSH0 (SHANGHAI and later) to a checked suffix. -/
theorem CheckedBlock.prepend_push0 {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 95#u8)
    (hgas : EvmSpec.Gas.base ≤ s.gas) (hfork : ¬ s.fork.isBefore .SHANGHAI)
    (hspace : s.stack.size < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.base
        stack := s.stack.push 0 }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ :=
    push0_agreement m s h hrun hpc hop hgas hfork hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful PUSH1 to any checked suffix for the resulting frame. -/
theorem CheckedBlock.prepend_push1 {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hi : m.pc.val + 1 < m.code.val.length) (hop : m.code.val[m.pc.val] = 96#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hspace : s.stack.size < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 2
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := s.stack.push (EvmSpec.Word.ofNat m.code.val[m.pc.val + 1].val) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := push1_agreement m s h hrun hi hop hgas hspace
  exact .advance h (by omega) href hspec (suffix m' hframe hstat)

/-- Prepend a successful ADD to a checked suffix. -/
theorem CheckedBlock.prepend_add {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (decodeWord second + decodeWord top) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := add_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful MUL to a checked suffix. -/
theorem CheckedBlock.prepend_mul {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (hgas : EvmSpec.Gas.low ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.low
        stack := (pre.map decodeWord).toArray.push (decodeWord second * decodeWord top) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := mul_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful BYTE to a checked suffix. -/
theorem CheckedBlock.prepend_byte {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 26#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (a index : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [a]) ++ [index]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := {s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.byte (decodeWord index) (decodeWord a))}
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := byte_agreement m s h hrun hpc hop hgas pre a index hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful SIGNEXTEND to a checked suffix. -/
theorem CheckedBlock.prepend_signextend {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 11#u8)
    (hgas : EvmSpec.Gas.low ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.low
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.signextend (decodeWord top) (decodeWord second)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := signextend_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful SLT to a checked suffix. -/
theorem CheckedBlock.prepend_slt {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 18#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.slt (decodeWord top) (decodeWord second)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := slt_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful SGT to a checked suffix. -/
theorem CheckedBlock.prepend_sgt {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 19#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.sgt (decodeWord top) (decodeWord second)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := sgt_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful LT to a checked suffix. -/
theorem CheckedBlock.prepend_lt {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 16#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.lt (decodeWord top) (decodeWord second)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := lt_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful GT to a checked suffix. -/
theorem CheckedBlock.prepend_gt {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 17#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.gt (decodeWord top) (decodeWord second)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := gt_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful AND to a checked suffix. -/
theorem CheckedBlock.prepend_and {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 22#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (decodeWord top &&& decodeWord second) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := and_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful OR to a checked suffix. -/
theorem CheckedBlock.prepend_or {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 23#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (decodeWord top ||| decodeWord second) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := or_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful EQ to a checked suffix. -/
theorem CheckedBlock.prepend_eq {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 20#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push
          (EvmSpec.Word.eq (decodeWord top) (decodeWord second)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := eq_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful ISZERO to a checked suffix. -/
theorem CheckedBlock.prepend_iszero {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 21#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (EvmSpec.Word.iszero (decodeWord a)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := iszero_agreement m s h hrun hpc hop hgas pre a hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful NOT to a checked suffix. -/
theorem CheckedBlock.prepend_not {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 25#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := {s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (~~~decodeWord a)}
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := not_agreement m s h hrun hpc hop hgas pre a hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful SUB to a checked suffix. -/
theorem CheckedBlock.prepend_sub {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 3#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (decodeWord top - decodeWord second) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := sub_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a successful XOR to a checked suffix. -/
theorem CheckedBlock.prepend_xor {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 24#u8)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hspace : pre.length < EvmSpec.stackLimit)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := (pre.map decodeWord).toArray.push (decodeWord second ^^^ decodeWord top) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := xor_agreement m s h hrun hpc hop hgas pre second top hs hspace
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend a valid JUMP to a checked suffix. The suffix begins at the target,
so both forward and backward control transfer are covered. -/
theorem CheckedBlock.prepend_jump {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 86#u8)
    (hgas : EvmSpec.Gas.mid ≤ s.gas)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [dest])
    (hcap : m.code.val.length + 32 ≤ Usize.max) (hsize : s.code.size ≤ 2^32)
    (htable : s.jumpdests = EvmSpec.Bytecode.jumpdestTable s.code)
    (hvalid : s.jumpdests.getD (decodeWord dest).toNat false = true)
    (suffix : let s' := {s with
        pc := (decodeWord dest).toNat
        stack := (pre.map decodeWord).toArray
        gas := s.gas - EvmSpec.Gas.mid}
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  have hj := jump_agreement m s h hrun hpc hop hgas pre dest hs hcap hsize htable
  rw [ite_eq_right (fun hv => Bool.noConfusion (hvalid.symm.trans hv))] at hj
  obtain ⟨hspec, m', href, hframe, hstat⟩ := hj
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Prepend JUMPDEST to a checked suffix. -/
theorem CheckedBlock.prepend_jumpdest {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 91#u8)
    (hgas : EvmSpec.Gas.jumpdest ≤ s.gas)
    (suffix : let s' := {s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest}
      ∀ p, FrameMatch {m with pc := p} s' → CheckedBlock last finish n {m with pc := p} s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨p, hspec, href, hframe⟩ := jumpdest_agreement m s h hrun hpc hop hgas
  exact .advance h hpc href hspec (suffix p hframe)

/-- Prepend either successful JUMPI branch to a checked suffix. The suffix
starts at the actual next PC, so a taken jump may also go backward. -/
theorem CheckedBlock.prepend_jumpi {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (hgas : EvmSpec.Gas.high ≤ s.gas)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest])
    (hcap : m.code.val.length + 32 ≤ Usize.max) (hsize : s.code.size ≤ 2^32)
    (htable : s.jumpdests = EvmSpec.Bytecode.jumpdestTable s.code)
    (hvalid : (decodeWord cond).toNat ≠ 0 → s.jumpdests.getD (decodeWord dest).toNat false = true)
    (suffix : let s' := {s with
        pc := if (decodeWord cond).toNat = 0 then s.pc + 1 else (decodeWord dest).toNat
        stack := (pre.map decodeWord).toArray
        gas := s.gas - EvmSpec.Gas.high}
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  have hj := jumpi_agreement m s h hrun hpc hop hgas pre cond dest hs hcap hsize htable
  dsimp only at hj
  rw [ite_eq_right (fun ⟨hc, ht⟩ => Bool.noConfusion ((hvalid hc).symm.trans ht))] at hj
  obtain ⟨hspec, m', href, hframe, hstat⟩ := hj
  exact .advance h hpc href hspec (suffix m' hframe hstat)

/-- Successful POP discards the top word, preserves the lower stack, and
advances the bytecode PC by one. -/
theorem pop_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 80#u8) (hgas : EvmSpec.Gas.base ≤ s.gas)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    let base := (pre.map decodeWord).toArray
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.base, stack := base }
    ∃ m', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  obtain ⟨p, stk, hp, hstk, hstep⟩ :=
    StopRefinement.reference_pop_exact m hrun hpc hop pre a hs
  let base := (pre.map decodeWord).toArray
  have hst : s.stack = base.push (decodeWord a) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs, base]
  have hbyte : s.code.getD s.pc 0 = 80 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
  · have hnot : ¬ s.gas ≤ 1 := by
      have hb : EvmSpec.Gas.base = 2 := rfl
      omega
    simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, hst, EvmSpec.State.pop,
      EvmSpec.State.charge, EvmSpec.State.next, EvmSpec.Gas.base, hnot,
      pure, Except.pure, Bind.bind, Except.bind]
    apply _root_.Array.toList_inj.mp
    simp [base]
  · refine ⟨?_, h.2.1, ?_⟩
    · change s.pc + 1 = p.val
      rw [h.1, hp]
    · change base.toList = stk.val.map decodeWord
      simp [base, hstk]

/-- Empty-stack POP underflows before charging gas. -/
theorem pop_underflow_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 80#u8) (hs : m.stack.val = []) :
    EvmSpec.step s = .error .stackUnderflow ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  refine ⟨?_, StopRefinement.reference_pop_underflow m hrun hpc hop hs⟩
  have hbyte : s.code.getD s.pc 0 = 80 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hst : s.stack = #[] := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.pop, hst,
    pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- With an operand but too little model gas, only the model rejects POP. -/
theorem pop_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 80#u8) (hgas : s.gas < EvmSpec.Gas.base)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    EvmSpec.step s = .error .outOfGas ∧ ∃ m', evm_ref.step m = ok (.Running, m') := by
  obtain ⟨p, stk, _, hstk, hstep⟩ :=
    StopRefinement.reference_pop_exact m hrun hpc hop pre a hs
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord a) := by
    apply _root_.Array.toList_inj.mp
    simp [h.2.2, hs]
  have hbyte : s.code.getD s.pc 0 = 80 := by rw [fetched_opcode m s h hpc, hop]; rfl
  refine ⟨?_, ⟨{m with pc := p, stack := stk}, hstep⟩⟩
  have hlt : s.gas ≤ 1 := by
    have hb : EvmSpec.Gas.base = 2 := rfl
    omega
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, hst, EvmSpec.State.pop,
    EvmSpec.State.charge, EvmSpec.Gas.base, hlt, pure, Except.pure, Bind.bind, Except.bind]
  rfl

/-- Prepend a successful POP to a checked suffix. -/
theorem CheckedBlock.prepend_pop {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 80#u8)
    (hgas : EvmSpec.Gas.base ≤ s.gas)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a])
    (suffix : let s' := {s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.base
        stack := (pre.map decodeWord).toArray}
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  obtain ⟨m', hspec, href, hframe, hstat⟩ := pop_agreement m s h hrun hpc hop hgas pre a hs
  exact .advance h hpc href hspec (suffix m' hframe hstat)

private theorem stack_getD (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (j : Nat) (hj : j < m.stack.val.length) :
    s.stack.getD j 0 = decodeWord m.stack.val[j] := by
  have hlen : s.stack.toList.length = m.stack.val.length := by
    rw [h.2.2, List.length_map]
  have hj' : j < s.stack.size := by
    rw [← _root_.Array.length_toList]
    omega
  have hget := congrArg (fun l : List EvmSpec.Word => l[j]?) h.2.2
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
    List.getElem?_eq_getElem hj] at hget
  rw [_root_.Array.getD_eq_getD_getElem?, ← _root_.Array.getElem?_toList]
  rw [List.getElem?_eq_getElem (by omega : j < s.stack.toList.length)]
  rw [Option.map_some] at hget
  have h2 : s.stack.toList[j] = decodeWord m.stack.val[j] := Option.some.inj hget
  simp [h2]

theorem dup_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) :
    let n := op.val - 127
    if s.stack.size < n then
      EvmSpec.step s = .error .stackUnderflow ∧
        evm_ref.step m = ok (.Underflow, {m with status := .Underflow})
    else
      let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                         stack := s.stack.push (s.stack.getD (s.stack.size - n) 0) }
      ∃ m', EvmSpec.step s = .ok (.running, s') ∧
        evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  intro n
  have hlen : m.stack.val.length = s.stack.size := by
    have := congrArg List.length h.2.2
    simpa using this.symm
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by simp
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hnotpush : ¬ (0x60 ≤ op.val ∧ op.val ≤ 0x7f) := by omega
  have hnotpush' : ¬ (0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f) := by
    rw [htoNat]; exact hnotpush
  have hdup : 0x80 ≤ op.val ∧ op.val ≤ 0x8f := by omega
  have hdup' : 0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f := by
    rw [htoNat]; exact hdup
  have h3 : 3 ≤ s.gas := hgas
  split
  · have hshort' : m.stack.val.length < op.val - 127 := by omega
    refine ⟨?_, reference_dup_underflow m hrun hpc op hop hlo hhi hshort'⟩
    have hgas3 : ¬ s.gas < 3 := by omega
    have hsize : s.stack.size < (UInt8.ofNat op.val).toNat - 127 := by
      rw [htoNat]; omega
    simp only [EvmSpec.step, hbyte, hnotword, hnotpush', hdup', EvmSpec.Gas.veryLow,
      EvmSpec.State.charge, hgas3, ite_false, hsize, ite_true, and_self, true_and,
      Bool.false_eq_true, pure, Except.pure, Bind.bind, Except.bind]
    show Except.error EvmSpec.Exception.stackUnderflow = _
    rfl
  · -- success
    have hnotshort : ¬ s.stack.size < n := by assumption
    have hlen_ok : op.val - 127 ≤ m.stack.val.length := by omega
    have hbound : m.stack.val.length + 1 ≤ Usize.max := by
      rw [hlen]
      have : s.stack.size < 1024 := hspace
      scalar_tac
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      reference_dup_exact m hrun hpc op hop hlo hhi hbound hlen_ok
    refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
    · have hgas3 : ¬ s.gas < 3 := by omega
      have hsize : ¬ s.stack.size < (UInt8.ofNat op.val).toNat - 127 := by
        rw [htoNat]; omega
      have hcap : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
      simp only [EvmSpec.step, hbyte, hnotword, hnotpush', hdup', EvmSpec.Gas.veryLow,
        EvmSpec.State.charge, EvmSpec.State.push, EvmSpec.State.next,
        hgas3, ite_false, hsize, hcap, and_self, true_and, Bool.false_eq_true,
        pure, Except.pure, Bind.bind, Except.bind, ite_true]
      have hnt : (UInt8.ofNat op.val).toNat - 127 = n := by rw [htoNat]
      rw [hnt]
    · refine ⟨?_, h.2.1, ?_⟩
      · change s.pc + 1 = p.val
        rw [h.1, hp]
      · change (s.stack.push (s.stack.getD (s.stack.size - (op.val - 127)) 0)).toList =
          stk.val.map decodeWord
        rw [_root_.Array.toList_push, h.2.2, hstk, List.map_append]
        simp only [List.map_singleton]
        congr 1
        have hidx : s.stack.size - (op.val - 127) = m.stack.val.length - (op.val - 127) := by
          omega
        rw [hidx]
        exact congrArg (fun x => [x]) (stack_getD m s h _ (by omega))


/-- `List.set` commutes with `List.map` at the mapped index. -/
private theorem map_set_eq {α β : Type} (l : List α) (i : Nat) (x : α) (f : α → β) :
    (l.map f).set i (f x) = (l.set i x).map f := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.map_cons, List.set_cons_succ, List.set_cons_succ, List.map_cons]
      rw [ih]

/-- SWAP1..SWAP16: the reference and model agree on both the short-stack
underflow and the exchange case. -/
theorem swap_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas)
    (hspace : s.stack.size < EvmSpec.stackLimit) :
    let n := op.val - 143
    if s.stack.size < n + 1 then
      EvmSpec.step s = .error .stackUnderflow ∧
        evm_ref.step m = ok (.Underflow, {m with status := .Underflow})
    else
      let top := s.stack.size - 1
      let other := top - n
      let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                         stack := ((s.stack.setIfInBounds top (s.stack.getD other 0)).setIfInBounds
                           other (s.stack.getD top 0)) }
      ∃ m', EvmSpec.step s = .ok (.running, s') ∧
        evm_ref.step m = ok (.Running, m') ∧ FrameMatch m' s' ∧ m'.status = .Running := by
  intro n
  have hlen : m.stack.val.length = s.stack.size := by
    have := congrArg List.length h.2.2
    simpa using this.symm
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by simp
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hnotpush : ¬ (0x60 ≤ op.val ∧ op.val ≤ 0x7f) := by omega
  have hnotpush' : ¬ (0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f) := by
    rw [htoNat]; exact hnotpush
  have hnotdup : ¬ (0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f) := by
    rw [htoNat]; omega
  have hswap : 0x90 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x9f := by
    rw [htoNat]; omega
  have h3 : 3 ≤ s.gas := hgas
  split
  · -- underflow
    have hshort' : m.stack.val.length < op.val - 143 + 1 := by omega
    refine ⟨?_, reference_swap_underflow m hrun hpc op hop hlo hhi hshort'⟩
    have hgas3 : ¬ s.gas < 3 := by omega
    have hsize : s.stack.size < (UInt8.ofNat op.val).toNat - 143 + 1 := by
      rw [htoNat]; omega
    simp only [EvmSpec.step, hbyte, hnotword, hnotpush', hnotdup, hswap, EvmSpec.Gas.veryLow,
      EvmSpec.State.charge, hgas3, ite_false, hsize, ite_true, and_self, true_and,
      Bool.false_eq_true, pure, Except.pure, Bind.bind, Except.bind]
    show Except.error EvmSpec.Exception.stackUnderflow = _
    rfl
  · -- success
    have hlen_ok : op.val - 143 + 1 ≤ m.stack.val.length := by omega
    have hbound : m.stack.val.length + 1 ≤ Usize.max := by
      rw [hlen]
      have : s.stack.size < 1024 := hspace
      scalar_tac
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      reference_swap_exact m hrun hpc op hop hlo hhi hbound hlen_ok
    refine ⟨{ m with pc := p, stack := stk }, ?_, hstep, ?_, hrun⟩
    · have hgas3 : ¬ s.gas < 3 := by omega
      have hsize : ¬ s.stack.size < (UInt8.ofNat op.val).toNat - 143 + 1 := by
        rw [htoNat]; omega
      have hcap : ¬ s.stack.size ≥ EvmSpec.stackLimit := Nat.not_le.mpr hspace
      have htop_lt : s.stack.size - 1 < s.stack.size := by omega
      have hother_lt : s.stack.size - 1 - (op.val - 143) < s.stack.size := by omega
      simp only [EvmSpec.step, hbyte, hnotword, hnotpush', hnotdup, hswap, EvmSpec.Gas.veryLow,
        EvmSpec.State.charge, EvmSpec.State.next,
        hgas3, ite_false, hsize, ite_true, and_self, Bool.false_eq_true,
        pure, Except.pure, Bind.bind, Except.bind]
      have hnt : (UInt8.ofNat op.val).toNat - 143 = n := by rw [htoNat]
      rw [hnt]
    · refine ⟨?_, h.2.1, ?_⟩
      · change s.pc + 1 = p.val
        rw [h.1, hp]
      · change (((s.stack.setIfInBounds (s.stack.size - 1)
            (s.stack.getD (s.stack.size - 1 - (op.val - 143)) 0)).setIfInBounds
            (s.stack.size - 1 - (op.val - 143)) (s.stack.getD (s.stack.size - 1) 0))).toList =
          stk.val.map decodeWord
        have hsz : s.stack.size = m.stack.val.length := hlen.symm
        have htop_eq : s.stack.size - 1 = m.stack.val.length - 1 := by omega
        have hother_eq : s.stack.size - 1 - (op.val - 143) =
            m.stack.val.length - 1 - (op.val - 143) := by omega
        have htop_lt : s.stack.size - 1 < s.stack.size := by omega
        have hother_lt : s.stack.size - 1 - (op.val - 143) < s.stack.size := by omega
        rw [hstk]
        rw [Array.toList_setIfInBounds, Array.toList_setIfInBounds]
        rw [h.2.2]
        have hidx_top : s.stack.size - 1 = m.stack.val.length - 1 := htop_eq
        have hidx_other : s.stack.size - 1 - (op.val - 143) =
            m.stack.val.length - 1 - (op.val - 143) := hother_eq
        rw [hidx_other, hidx_top]
        rw [stack_getD m s h (m.stack.val.length - 1 - (op.val - 143)) (by omega),
            stack_getD m s h (m.stack.val.length - 1) (by omega)]
        rw [map_set_eq, map_set_eq]

/-- With too little model gas, only the model rejects `DUP1..16`; the reference
still executes the duplicate (or the underflow). -/
theorem dup_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hgas : s.gas < EvmSpec.Gas.veryLow)
    (hspace : s.stack.size < EvmSpec.stackLimit) :
    EvmSpec.step s = .error .outOfGas ∧
      ∃ st r, evm_ref.step m = ok (st, r) := by
  have hlen : m.stack.val.length = s.stack.size := by
    have := congrArg List.length h.2.2
    simpa using this.symm
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by simp
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hnotpush' : ¬ (0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f) := by
    rw [htoNat]; omega
  have hdup' : 0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f := by
    rw [htoNat]; omega
  refine ⟨?_, ?_⟩
  · have hg : s.gas < 3 := hgas
    simp only [EvmSpec.step, hbyte, hnotword, hnotpush', hdup', EvmSpec.Gas.veryLow,
      EvmSpec.State.charge, hg, ite_true, and_self, Bool.false_eq_true,
      pure, Except.pure, Bind.bind, Except.bind]
    show Except.error EvmSpec.Exception.outOfGas = _
    rfl
  · by_cases hshort : m.stack.val.length < op.val - 127
    · exact ⟨_, _, reference_dup_underflow m hrun hpc op hop hlo hhi hshort⟩
    · have hlen_ok : op.val - 127 ≤ m.stack.val.length := by omega
      have hbound : m.stack.val.length + 1 ≤ Usize.max := by
        rw [hlen]
        have : s.stack.size < 1024 := hspace
        scalar_tac
      obtain ⟨p, stk, _, _, hstep⟩ :=
        reference_dup_exact m hrun hpc op hop hlo hhi hbound hlen_ok
      exact ⟨_, _, hstep⟩

/-- With too little model gas, only the model rejects `SWAP1..16`. -/
theorem swap_out_of_gas (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hgas : s.gas < EvmSpec.Gas.veryLow)
    (hspace : s.stack.size < EvmSpec.stackLimit) :
    EvmSpec.step s = .error .outOfGas ∧
      ∃ st r, evm_ref.step m = ok (st, r) := by
  have hlen : m.stack.val.length = s.stack.size := by
    have := congrArg List.length h.2.2
    simpa using this.symm
  have hbyte : s.code.getD s.pc 0 = UInt8.ofNat op.val := by
    rw [fetched_opcode m s h hpc, hop]
  have htoNat : (UInt8.ofNat op.val).toNat = op.val := by simp
  have hnotword : EvmSpec.wordOpAvailable s.fork (UInt8.ofNat op.val).toNat = false := by
    rw [htoNat]
    unfold EvmSpec.wordOpAvailable
    have h1 : ¬ (0x01 ≤ op.val ∧ op.val ≤ 0x0b) := by omega
    have h2 : ¬ (0x10 ≤ op.val ∧ op.val ≤ 0x1a) := by omega
    have h3 : ¬ (0x1b ≤ op.val ∧ op.val ≤ 0x1d) := by omega
    have h4 : ¬ op.val = 0x1e := by omega
    simp [h1, h2, h3, h4]
  have hnotpush' : ¬ (0x60 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x7f) := by
    rw [htoNat]; omega
  have hnotdup : ¬ (0x80 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x8f) := by
    rw [htoNat]; omega
  have hswap : 0x90 ≤ (UInt8.ofNat op.val).toNat ∧ (UInt8.ofNat op.val).toNat ≤ 0x9f := by
    rw [htoNat]; omega
  refine ⟨?_, ?_⟩
  · have hg : s.gas < 3 := hgas
    simp only [EvmSpec.step, hbyte, hnotword, hnotpush', hnotdup, hswap, EvmSpec.Gas.veryLow,
      EvmSpec.State.charge, hg, ite_true, and_self, Bool.false_eq_true,
      pure, Except.pure, Bind.bind, Except.bind]
    show Except.error EvmSpec.Exception.outOfGas = _
    rfl
  · by_cases hshort : m.stack.val.length < op.val - 143 + 1
    · exact ⟨_, _, reference_swap_underflow m hrun hpc op hop hlo hhi hshort⟩
    · have hlen_ok : op.val - 143 + 1 ≤ m.stack.val.length := by omega
      have hbound : m.stack.val.length + 1 ≤ Usize.max := by
        rw [hlen]
        have : s.stack.size < 1024 := hspace
        scalar_tac
      obtain ⟨p, stk, _, _, hstep⟩ :=
        reference_swap_exact m hrun hpc op hop hlo hhi hbound hlen_ok
      exact ⟨_, _, hstep⟩

set_option maxRecDepth 4000 in
/-- Prepend a successful DUP1..16 to a checked suffix. -/
theorem CheckedBlock.prepend_dup {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hspace : s.stack.size < EvmSpec.stackLimit)
    (hdeep : op.val - 127 ≤ s.stack.size)
    (suffix : let s' := { s with
        pc := s.pc + 1
        gas := s.gas - EvmSpec.Gas.veryLow
        stack := s.stack.push (s.stack.getD (s.stack.size - (op.val - 127)) 0) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  have hns : ¬ s.stack.size < op.val - 127 := Nat.not_lt.mpr hdeep
  have hagree := dup_agreement m s h hrun hpc op hop hlo hhi hgas hspace
  dsimp only at hagree
  rw [ite_eq_right hns] at hagree
  obtain ⟨m', hspec, href, hframe, hstat⟩ := hagree
  exact .advance h hpc href hspec (suffix m' hframe hstat)

set_option maxRecDepth 4000 in
/-- Prepend a successful SWAP1..16 to a checked suffix. -/
theorem CheckedBlock.prepend_swap {last finish n} (m : evm_ref.Machine) (s : EvmSpec.State)
    (h : FrameMatch m s) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : U8) (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hgas : EvmSpec.Gas.veryLow ≤ s.gas) (hspace : s.stack.size < EvmSpec.stackLimit)
    (hdeep : op.val - 143 + 1 ≤ s.stack.size)
    (suffix : let s' :=
        let top := s.stack.size - 1
        let other := top - (op.val - 143)
        { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.veryLow,
                 stack := ((s.stack.setIfInBounds top (s.stack.getD other 0)).setIfInBounds
                   other (s.stack.getD top 0)) }
      ∀ m', FrameMatch m' s' → m'.status = .Running → CheckedBlock last finish n m' s') :
    CheckedBlock last finish (n + 1) m s := by
  have hns : ¬ s.stack.size < op.val - 143 + 1 := Nat.not_lt.mpr hdeep
  have hagree := swap_agreement m s h hrun hpc op hop hlo hhi hgas hspace
  dsimp only at hagree
  rw [ite_eq_right hns] at hagree
  obtain ⟨m', hspec, href, hframe, hstat⟩ := hagree
  exact .advance h hpc href hspec (suffix m' hframe hstat)

end PicoEvm.Guillotine
