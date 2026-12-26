module

public import EvmRef.Verification.StopRefinement
public import EvmRef.Verification.ThumbByteLoop

@[expose] public section

open Aeneas.Std RustM

namespace PicoEvm.ThumbPush

abbrev WordBytes := List U8

structure Outcome where
  status : Nat
  nextPC : Nat
  stack : List WordBytes

/-- The `evm_bzero` effect followed by the single `strb` when the PUSH width
is one. This model projects away scratch addresses, aliasing and the ABI. -/
def scratchWord (b : U8) : WordBytes := (List.replicate 32 0#u8).set 31 b

/-- Byte-mode `op_push` specialized to PUSH1 after dispatch has advanced r7.
`nextPC` projects r7 without wraparound. Status zero means `DONE` selects the
continuation. The stack update is the abstract effect of `push_word`. -/
def push1Effect (code : List U8) (nextPC cap : Nat) (stack : List WordBytes) : Outcome :=
  match code[nextPC]? with
  | none => ⟨2, nextPC, stack⟩
  | some b =>
    if stack.length < cap then ⟨0, nextPC + 1, stack ++ [scratchWord b]⟩
    else ⟨4, nextPC + 1, stack⟩

private theorem scratch_agrees (b : U8) (w : AddReference.WordBytes)
    (hw : evm_ref.word_u8 b = ok w) : scratchWord b = w.val := by
  unfold evm_ref.word_u8 at hw
  have he := RustM.ok_injective hw
  subst w
  rfl

/-- With a present immediate and room in both stacks, the projected handler
and reference append identical bytes and agree on the next bytecode PC. -/
theorem push1_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hi : m.pc.val + 1 < m.code.val.length) (hop : m.code.val[m.pc.val] = 96#u8)
    (cap : Nat) (hroom : m.stack.val.length < cap)
    (hspace : m.stack.val.length + 1 ≤ Usize.max) :
    ∃ m', evm_ref.step m = ok (.Running, m') ∧
      push1Effect m.code.val (m.pc.val + 1) cap (m.stack.val.map (·.val)) =
        ⟨0, m'.pc.val, m'.stack.val.map (·.val)⟩ := by
  obtain ⟨w, p, stk, hw, hp, hstk, hstep⟩ := StopRefinement.reference_push1 m hrun hi hop hspace
  refine ⟨_, hstep, ?_⟩
  simp only [push1Effect, List.getElem?_eq_getElem hi, List.length_map, hroom, ite_true]
  simp [hp, hstk, scratch_agrees _ _ hw, Nat.add_assoc]

/-- A missing immediate produces status 2 with an unchanged stack. The
post-dispatch r7 is one past the opcode; the reference PC stays on it. -/
theorem truncated_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hlast : m.pc.val + 1 = m.code.val.length)
    (hop : m.code.val[m.pc.val] = 96#u8) (cap : Nat) :
    push1Effect m.code.val (m.pc.val + 1) cap (m.stack.val.map (·.val)) =
      ⟨2, m.pc.val + 1, m.stack.val.map (·.val)⟩ ∧
    evm_ref.step m = ok (.Invalid, {m with status := .Invalid}) := by
  refine ⟨?_, StopRefinement.reference_truncated_push1 m hrun hpc hlast hop⟩
  simp [push1Effect, List.getElem?_eq_none (Nat.le_of_eq hlast.symm)]

/-- From the truncated handler's projected status through `DONE` and
`evm_halt`, the interpreter returns status 2 and restores its saved registers.
The word-memory input is the layout at `DONE`, after the handler body. -/
theorem truncated_returns (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hlast : m.pc.val + 1 = m.code.val.length)
    (hop : m.code.val[m.pc.val] = 96#u8) (cap : Nat)
    (cpu : ThumbStop.State) (sp frame succLiteral haltLiteral target : ThumbReturn.Word)
    (mem : ThumbReturn.Memory) (saved : ThumbReturn.Saved) (savedLR old : ThumbReturn.Word)
    (hsp : ThumbReturn.aligned sp) (hpop : mem (sp + 4) = some savedLR)
    (hlit : mem haltLiteral = some target) (htag : target.getLsbD 0 = true)
    (hwrite : mem (frame + 80) = some old)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned (sp + 8))
    (hs : ThumbReturn.stackMatch mem (sp + 8) saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List ThumbReturn.Word), sp + 8 + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true) :
    let outcome := push1Effect m.code.val (m.pc.val + 1) cap (m.stack.val.map (·.val))
    (do
      let (c, sp') ← ThumbReturn.doneTail {cpu with r0 := BitVec.ofNat 32 outcome.status}
        sp succLiteral haltLiteral mem
      ThumbReturn.haltReturn c frame sp' mem) = some {
        status := 2
        pc := saved.lr &&& 0xfffffffe
        sp := sp + 8 + 24
        r4 := saved.r4
        r5 := saved.r5
        r6 := saved.r6
        r7 := saved.r7
        memory := ThumbReturn.writeWord mem (frame + 80) 2 } ∧
    evm_ref.step m = ok (.Invalid, {m with status := .Invalid}) := by
  obtain ⟨hout, href⟩ := truncated_agrees m hrun hpc hlast hop cap
  dsimp only
  rw [hout]
  refine ⟨?_, href⟩
  rw [ThumbReturn.doneTail_error _ sp succLiteral haltLiteral mem savedLR target
    (by change (2 : BitVec 32) ≠ 0; decide) hsp hpop hlit htag]
  exact ThumbReturn.haltReturn_correct _ frame (sp + 8) mem saved old hwrite ha hs hne hreturn

/-- `push_word` refuses the update at capacity, after `op_push` consumed the
immediate. This cap is not enforced by the extracted reference step. -/
theorem full_stack (code : List U8) (nextPC cap : Nat) (stack : List WordBytes)
    (hin : nextPC < code.length) (hcap : cap ≤ stack.length) :
    push1Effect code nextPC cap stack = ⟨4, nextPC + 1, stack⟩ := by
  simp [push1Effect, List.getElem?_eq_getElem hin, Nat.not_lt.mpr hcap]

/-- Successful PUSH1 memory effects, starting after the immediate read and
address calculation. The handler clears scratch, sets its last byte, then
copies the 32-byte word into the new stack slot. -/
def push1Bytes (mem : ThumbByteLoop.Memory) (scratch dst : Nat) (b : U8) : ThumbByteLoop.Memory :=
  ThumbByteLoop.copy (ThumbByteLoop.store (ThumbByteLoop.zero mem scratch 32) (scratch + 31) b.bv)
    dst scratch 32

theorem push1Bytes_at (mem : ThumbByteLoop.Memory) (scratch dst : Nat) (b : U8)
    (hsep : dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst) (i : Nat) :
    push1Bytes mem scratch dst b i =
      if dst ≤ i ∧ i < dst + 32 then (if i = dst + 31 then b.bv else 0)
      else if i = scratch + 31 then b.bv
      else if scratch ≤ i ∧ i < scratch + 32 then 0 else mem i := by
  rw [push1Bytes, ThumbByteLoop.copy_at _ _ _ _ _ hsep]
  simp only [ThumbByteLoop.store, ThumbByteLoop.zero_at]
  split <;> rename_i hi
  · have hlo : scratch ≤ scratch + (i - dst) := by omega
    have hhi : scratch + (i - dst) < scratch + 32 := by omega
    simp only [show (scratch + (i - dst) = scratch + 31) ↔ i = dst + 31 by omega,
      hlo, hhi, and_self, ite_true]
  · rfl

/-- The successful extracted step appends the exact 32 bytes written to the
new slot by the composed byte loops. The prefix is not copied or rewritten
by the abstract Rust step. The caller supplies a separate scratch region and
a valid slot; this does not establish the assembly's address or ABI premises. -/
theorem push1Bytes_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hi : m.pc.val + 1 < m.code.val.length) (hop : m.code.val[m.pc.val] = 96#u8)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (mem : ThumbByteLoop.Memory) (scratch dst : Nat)
    (hsep : dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst) :
    ∃ (m' : evm_ref.Machine) (w : AddReference.WordBytes), evm_ref.step m = ok (.Running, m') ∧
      m'.pc.val = m.pc.val + 2 ∧ m'.stack.val = m.stack.val ++ [w] ∧
      ∀ j : Fin 32, push1Bytes mem scratch dst m.code.val[m.pc.val + 1] (dst + j.val) =
        (w.val[j.val]'(by simp)).bv := by
  obtain ⟨w, p, stk, hw, hp, hstk, hstep⟩ := StopRefinement.reference_push1 m hrun hi hop hspace
  refine ⟨_, w, hstep, hp, hstk, ?_⟩
  intro j
  rw [push1Bytes_at _ _ _ _ hsep, ite_eq_left (by have := j.isLt; omega)]
  have hj : j.val < (scratchWord m.code.val[m.pc.val + 1]).length := by
    simp [scratchWord]
  have he := congrArg (fun l : List U8 => l[j.val]?) (scratch_agrees _ _ hw)
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by simp)] at he
  rw [← Option.some.inj he]
  change (if dst + j.val = dst + 31 then _ else 0) =
    (((List.replicate 32 0#u8).set 31 m.code.val[m.pc.val + 1])[j.val]'hj).bv
  have hget := List.getElem_set (l := List.replicate 32 0#u8) (i := 31)
    (j := j.val) (a := m.code.val[m.pc.val + 1]) hj
  rw [hget]
  by_cases h : j.val = 31
  · simp [h]
  · have hz := List.getElem_replicate (a := 0#u8) (n := 32) (i := j.val) (by simp)
    rw [ite_eq_right (Ne.symm h), hz]
    simp [h]

/-- The `LSLS #5; ADDS` in `push_word` uses the pre-push stack height. -/
def slotAddress (base height : BitVec 32) : BitVec 32 := base + (height <<< 5)

theorem slotAddress_toNat (base height : BitVec 32)
    (hfit : base.toNat + 32 * height.toNat < 2^32) :
    (slotAddress base height).toNat = base.toNat + 32 * height.toNat := by
  unfold slotAddress
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hshift : height.toNat * 2^5 < 2^32 := by omega
  rw [Nat.mod_eq_of_lt hshift]
  have hs : height.toNat * 2^5 = 32 * height.toNat := by omega
  rw [hs, Nat.mod_eq_of_lt hfit]

/-- The firmware's live stack stores each reference word in big-endian byte
order, starting at `base` and with a stride of 32. -/
def StackMatch (mem : ThumbByteLoop.Memory) (base : Nat)
    (words : List AddReference.WordBytes) : Prop :=
  ∀ i w, words[i]? = some w → ∀ j : Fin 32,
    mem (base + 32 * i + j.val) = (w.val[j.val]'(by simp)).bv

/-- With room for a word and a scratch range disjoint from the live and
appended slots, the computed destination preserves the entire stack relation.
This starts after frame loads and immediate fetch and does not model the ABI. -/
theorem push1_stack_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hi : m.pc.val + 1 < m.code.val.length) (hop : m.code.val[m.pc.val] = 96#u8)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (mem : ThumbByteLoop.Memory) (base height cap : BitVec 32) (scratch : Nat)
    (hheight : height.toNat = m.stack.val.length) (hroom : height.toNat < cap.toNat)
    (hfit : base.toNat + 32 * (height.toNat + 1) < 2^32) (hsfit : scratch + 32 < 2^32)
    (hsep : base.toNat + 32 * (height.toNat + 1) ≤ scratch ∨ scratch + 32 ≤ base.toNat)
    (hmatch : StackMatch mem base.toNat m.stack.val) :
    ∃ m', evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 2 ∧
      (height + 1).toNat = m'.stack.val.length ∧
      StackMatch
        (push1Bytes mem scratch (slotAddress base height).toNat m.code.val[m.pc.val + 1])
        base.toNat m'.stack.val := by
  have hdst := slotAddress_toNat base height (by omega)
  rw [hheight] at hdst
  let dst := (slotAddress base height).toNat
  have hsep' : dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst := by
    change (slotAddress base height).toNat + 32 ≤ scratch ∨
      scratch + 32 ≤ (slotAddress base height).toNat
    omega
  obtain ⟨m', w, hstep, hpc, hstack, hword⟩ :=
    push1Bytes_agrees m hrun hi hop hspace mem scratch dst hsep'
  refine ⟨m', hstep, hpc, ?_, ?_⟩
  · rw [hstack, List.length_append, BitVec.toNat_add]
    change (height.toNat + 1) % 2^32 = m.stack.val.length + 1
    rw [Nat.mod_eq_of_lt (by have := cap.isLt; omega), hheight]
  · intro i word hword' j
    rw [hstack] at hword'
    have he : dst = base.toNat + 32 * m.stack.val.length := hdst
    change push1Bytes mem scratch dst m.code.val[m.pc.val + 1] _ = _
    by_cases hold : i < m.stack.val.length
    · rw [List.getElem?_append_left hold] at hword'
      rw [push1Bytes_at _ _ _ _ hsep', ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact hmatch i word hword' j
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hold)] at hword'
      have hi' : i = m.stack.val.length := by
        have := (List.getElem?_eq_some_iff.mp hword').1
        simp only [List.length_singleton] at this
        omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hword'
      subst word
      rw [← he]
      exact hword j

end PicoEvm.ThumbPush
