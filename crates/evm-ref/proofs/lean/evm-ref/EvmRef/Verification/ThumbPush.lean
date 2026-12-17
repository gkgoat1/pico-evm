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

end PicoEvm.ThumbPush
