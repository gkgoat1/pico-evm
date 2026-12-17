module

public import EvmRef.Verification.StopRefinement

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

end PicoEvm.ThumbPush
