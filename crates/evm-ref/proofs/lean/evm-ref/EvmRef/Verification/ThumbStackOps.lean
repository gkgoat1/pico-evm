module

public import EvmRef.Verification.StopRefinement

/-!
# Projected Thumb `op_dup` / `op_swap` handler effects

`op_dup` (evm.S:1093) computes `n = opcode - 0x7f`, reports status 3 when the
stored stack height is below `n`, and otherwise copies the word at slot
`height - n` into the new slot `height` via `push_word`. `op_swap`
(evm.S:1122) computes `n = opcode - 0x8f`, reports status 3 when
`height < n + 1`, and otherwise exchanges the top word with the word `n` below
it through the 32-byte scratch buffer at `frame + 48`.

This module states the projected handler effects on the abstract operand stack
and ties them to the extracted reference's `dup`/`swap` results.  Byte memory,
frame loads and the instruction decoder are separate seams (the same ones the
other handler modules leave open).
-/

@[expose] public section

namespace PicoEvm.ThumbStackOps

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.StopRefinement

abbrev StackWord := Aeneas.Std.Array U8 32#usize
abbrev StackVec := CoreModels.alloc.vec.Vec StackWord

/-- `op_dup`: status 3 when `height < n`; otherwise status 0 and the stack with
the `height - n`-th word appended (the length grows by one). -/
def dupEffect (stack : List StackWord) (n : Nat) : Nat × List StackWord :=
  if stack.length < n then (3, stack)
  else (0, stack ++ [(stack[stack.length - n]?).getD default])

/-- `op_swap`: status 3 when `height < n + 1`; otherwise status 0 and the top
word exchanged with the `n`-th word below it. -/
def swapEffect (stack : List StackWord) (n : Nat) : Nat × List StackWord :=
  if stack.length < n + 1 then (3, stack)
  else
    let top := stack.length - 1
    let other := top - n
    (0, (stack.set top ((stack[other]?).getD default)).set other
          ((stack[top]?).getD default))

/-- The firmware's `DUP1..16` index: `opcode - 0x7f = opcode - 127`. -/
theorem dup_n_eq (op : U8) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143) :
    op.val - 127 = op.val - 0x7f := by omega

/-- The firmware's `SWAP1..16` index: `opcode - 0x8f = opcode - 143`. -/
theorem swap_n_eq (op : U8) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159) :
    op.val - 143 = op.val - 0x8f := by omega

/-- A short stack reports status 3 and is left unchanged. -/
theorem dup_underflow_effect (stack : List StackWord) (n : Nat)
    (hshort : stack.length < n) : dupEffect stack n = (3, stack) := by
  simp [dupEffect, hshort]

/-- With enough stack, `op_dup` appends the indexed word: the length grows by
one and the new top is the `height - n`-th existing word. -/
theorem dup_success_effect (stack : List StackWord) (n : Nat)
    (hn : 1 ≤ n) (hdeep : n ≤ stack.length) :
    dupEffect stack n =
      (0, stack ++ [stack[stack.length - n]'(by omega)]) := by
  have hnot : ¬ stack.length < n := by omega
  have hidx : stack.length - n < stack.length := by omega
  simp only [dupEffect, ite_eq_right hnot, List.getElem?_eq_getElem hidx, Option.getD_some]

/-- `op_swap` reports status 3 and leaves the stack unchanged when too short. -/
theorem swap_underflow_effect (stack : List StackWord) (n : Nat)
    (hshort : stack.length < n + 1) : swapEffect stack n = (3, stack) := by
  simp [swapEffect, hshort]

/-- With enough stack, `op_swap` exchanges the top word with the `n`-th word
below it (using bounded reads so both indices are in range). -/
theorem swap_success_effect (stack : List StackWord) (n : Nat)
    (hdeep : n + 1 ≤ stack.length) :
    swapEffect stack n =
      (0, let top := stack.length - 1
          let other := top - n
          (stack.set top (stack[other]'(by omega))).set other (stack[top]'(by omega))) := by
  have hnot : ¬ stack.length < n + 1 := by omega
  have htop : stack.length - 1 < stack.length := by omega
  have hother : stack.length - 1 - n < stack.length := by omega
  simp only [swapEffect, ite_eq_right hnot, List.getElem?_eq_getElem htop,
    List.getElem?_eq_getElem hother, Option.getD_some]

/-- `op_dup` on a short stack: both the projected Thumb effect and the
extracted reference report underflow. -/
theorem dup_agrees_short (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hshort : m.stack.val.length < op.val - 127) :
    dupEffect m.stack.val (op.val - 127) = (3, m.stack.val) ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) :=
  ⟨dup_underflow_effect m.stack.val (op.val - 127) hshort,
    reference_dup_underflow m hrun hpc op hop hlo hhi hshort⟩

/-- `op_dup` with enough stack: the projected Thumb effect appends the indexed
word, and the extracted reference does the same. -/
theorem dup_agrees_deep (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hdeep : op.val - 127 ≤ m.stack.val.length) :
    ∃ (stk : StackVec) (p : Usize),
      dupEffect m.stack.val (op.val - 127) = (0, stk.val) ∧
      stk.val = m.stack.val ++
        [m.stack.val[m.stack.val.length - (op.val - 127)]'(by omega)] ∧
      p.val = m.pc.val + 1 ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hn : 1 ≤ op.val - 127 := by omega
  obtain ⟨p, stk, hp, hstk, hstep⟩ :=
    reference_dup_exact m hrun hpc op hop hlo hhi hspace hdeep
  refine ⟨stk, p, ?_, hstk, hp, hstep⟩
  rw [hstk]
  exact dup_success_effect m.stack.val (op.val - 127) hn hdeep

/-- `op_swap` on a short stack: both the projected Thumb effect and the
extracted reference report underflow. -/
theorem swap_agrees_short (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hshort : m.stack.val.length < op.val - 143 + 1) :
    swapEffect m.stack.val (op.val - 143) = (3, m.stack.val) ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) :=
  ⟨swap_underflow_effect m.stack.val (op.val - 143) hshort,
    reference_swap_underflow m hrun hpc op hop hlo hhi hshort⟩

/-- `op_swap` with enough stack: the projected Thumb effect exchanges the top
word with the `n`-th word below it, matching the extracted reference. -/
theorem swap_agrees_deep (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hdeep : op.val - 143 + 1 ≤ m.stack.val.length) :
    ∃ (stk : StackVec) (p : Usize),
      swapEffect m.stack.val (op.val - 143) = (0, stk.val) ∧
      stk.val =
        (m.stack.val.set (m.stack.val.length - 1)
          (m.stack.val[m.stack.val.length - 1 - (op.val - 143)]'(by omega))).set
          (m.stack.val.length - 1 - (op.val - 143))
          (m.stack.val[m.stack.val.length - 1]'(by omega)) ∧
      p.val = m.pc.val + 1 ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨p, stk, hp, hstk, hstep⟩ :=
    reference_swap_exact m hrun hpc op hop hlo hhi hspace hdeep
  refine ⟨stk, p, ?_, hstk, hp, hstep⟩
  rw [hstk]
  exact swap_success_effect m.stack.val (op.val - 143) hdeep

end PicoEvm.ThumbStackOps
