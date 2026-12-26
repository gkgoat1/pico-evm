module

public import EvmRef.Verification.ThumbPush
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
abbrev Word := BitVec 32
abbrev ByteMemory := ThumbByteLoop.Memory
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

/-! ## Byte-memory level

The firmware's `op_dup` copies 32 bytes from slot `height - n` into the new
slot `height`; `op_swap` round-trips the top word through the scratch buffer at
`frame + 48`.  These are byte-memory effects on the Thumb memory model.
-/

namespace ByteMemory

open ThumbPush (StackMatch slotAddress slotAddress_toNat)
open ThumbByteLoop (Memory copy copy_at copy_outside)

/-- `op_dup` byte effect: copy 32 bytes from the source slot into the
destination slot; on a short stack nothing changes. -/
def dupMem (mem : Memory) (base height : BitVec 32) (n : Nat) : Memory :=
  if height.toNat < n then mem
  else copy mem (base.toNat + 32 * height.toNat)
              (base.toNat + 32 * (height.toNat - n)) 32

/-- `op_swap` byte effect: save top to scratch, copy the `n`-th word onto the
top, then restore the saved top from scratch. -/
def swapMem (mem : Memory) (base height : BitVec 32) (n : Nat) (scratch : Nat) : Memory :=
  if height.toNat < n + 1 then mem
  else
    let top := height.toNat - 1
    let other := top - n
    let m1 := copy mem scratch (base.toNat + 32 * top) 32
    let m2 := copy m1 (base.toNat + 32 * top) (base.toNat + 32 * other) 32
    copy m2 (base.toNat + 32 * other) scratch 32

/-- A `dup` slot copy never writes outside its destination slot. -/
theorem dupMem_outside (mem : Memory) (base height : BitVec 32) (n i : Nat)
    (hout : i < base.toNat + 32 * height.toNat ∨
      base.toNat + 32 * height.toNat + 32 ≤ i) :
    dupMem mem base height n i = mem i := by
  unfold dupMem
  split
  · rfl
  · exact copy_outside mem _ _ 32 i hout

/-- On a short stack `op_dup` leaves memory untouched. -/
theorem dupMem_underflow (mem : Memory) (base height : BitVec 32) (n : Nat)
    (hshort : height.toNat < n) : dupMem mem base height n = mem := by
  simp [dupMem, hshort]

/-- `op_dup`'s copy reads each destination byte from the source slot. -/
theorem dupMem_at (mem : Memory) (base height : BitVec 32) (n i : Nat)
    (hn : 1 ≤ n) (hdeep : n ≤ height.toNat) :
    dupMem mem base height n i =
      if base.toNat + 32 * height.toNat ≤ i ∧
          i < base.toNat + 32 * height.toNat + 32 then
        mem (base.toNat + 32 * (height.toNat - n) + (i - (base.toNat + 32 * height.toNat)))
      else mem i := by
  unfold dupMem
  rw [ite_eq_right (by omega : ¬ height.toNat < n)]
  have hsep : (base.toNat + 32 * height.toNat) + 32 ≤
      base.toNat + 32 * (height.toNat - n) ∨
      (base.toNat + 32 * (height.toNat - n)) + 32 ≤
      base.toNat + 32 * height.toNat := by
    right
    omega
  rw [copy_at mem _ _ 32 i hsep]

/-- The three-copy scratch round trip used by `op_swap`: with the three
32-byte slots `A`, `B`, `C` pairwise disjoint and copies `mem → A ← B`,
`→ B ← C`, `→ C ← A`, the `B` slot receives the old `C` word, the `C` slot
the old `B` word, and the scratch slot `A` ends up holding the old `B` word. -/
theorem copy_cycle (mem : Memory) (A B C : Nat)
    (hAB : A + 32 ≤ B ∨ B + 32 ≤ A)
    (hBC : B + 32 ≤ C ∨ C + 32 ≤ B)
    (hAC : A + 32 ≤ C ∨ C + 32 ≤ A) :
    copy (copy (copy mem A B 32) B C 32) C A 32 =
      fun i =>
        if B ≤ i ∧ i < B + 32 then mem (C + (i - B))
        else if C ≤ i ∧ i < C + 32 then mem (B + (i - C))
        else if A ≤ i ∧ i < A + 32 then mem (B + (i - A))
        else mem i := by
  funext i
  have hAB' : A + 32 ≤ B ∨ B + 32 ≤ A := hAB
  have hBC' : B + 32 ≤ C ∨ C + 32 ≤ B := hBC
  have hAC' : A + 32 ≤ C ∨ C + 32 ≤ A := hAC
  have inB : B ≤ i ∧ i < B + 32 → ¬ (A ≤ i ∧ i < A + 32) := by rintro ⟨a1,a2⟩ ⟨b1,b2⟩; omega
  have inB' : B ≤ i ∧ i < B + 32 → ¬ (C ≤ i ∧ i < C + 32) := by rintro ⟨a1,a2⟩ ⟨b1,b2⟩; omega
  have inC : C ≤ i ∧ i < C + 32 → ¬ (A ≤ i ∧ i < A + 32) := by rintro ⟨a1,a2⟩ ⟨b1,b2⟩; omega
  have inC' : C ≤ i ∧ i < C + 32 → ¬ (B ≤ i ∧ i < B + 32) := by rintro ⟨a1,a2⟩ ⟨b1,b2⟩; omega
  have hOuter := copy_at (copy (copy mem A B 32) B C 32) C A 32 i (by omega : C + 32 ≤ A ∨ A + 32 ≤ C)
  rw [hOuter]
  by_cases hC : C ≤ i ∧ i < C + 32
  · rw [ite_eq_left hC]
    have h1 := copy_at (copy mem A B 32) B C 32 (A + (i - C)) hBC
    rw [h1]
    have hB' : ¬ (B ≤ A + (i - C) ∧ A + (i - C) < B + 32) := by
      rintro ⟨h1, h2⟩; rcases hAC' with h | h <;> omega
    rw [ite_eq_right hB']
    have h2 := copy_at mem A B 32 (A + (i - C)) hAB
    rw [h2]
    have hA : A ≤ A + (i - C) ∧ A + (i - C) < A + 32 := by constructor <;> omega
    rw [ite_eq_left hA]
    simp only [hC, inC' hC, inC hC, true_and, ite_true, ite_false]
    congr 1
    omega
  · rw [ite_eq_right hC]
    have h1 := copy_at (copy mem A B 32) B C 32 i hBC
    rw [h1]
    by_cases hB : B ≤ i ∧ i < B + 32
    · rw [ite_eq_left hB]
      have h2 := copy_at mem A B 32 (C + (i - B)) hAB
      rw [h2]
      have hA' : ¬ (A ≤ C + (i - B) ∧ C + (i - B) < A + 32) := by
        rintro ⟨h1, h2⟩; rcases hAC' with h | h <;> omega
      rw [ite_eq_right hA']
      simp only [hB, hC, inB hB, true_and, ite_true, ite_false]
    · rw [ite_eq_right hB]
      have h2 := copy_at mem A B 32 i hAB
      rw [h2]
      by_cases hA : A ≤ i ∧ i < A + 32
      · rw [ite_eq_left hA]
        simp only [hB, hC, hA, true_and, ite_true, ite_false]
      · rw [ite_eq_right hA]
        simp only [hB, hC, hA, true_and, ite_true, ite_false]

/-- `op_swap` on a short stack leaves memory untouched. -/
theorem swapMem_underflow (mem : Memory) (base height : BitVec 32) (n : Nat) (scratch : Nat)
    (hshort : height.toNat < n + 1) :
    swapMem mem base height n scratch = mem := by
  simp [swapMem, hshort]

/-- The `op_swap` exchange, pointwise: the top slot receives the `n`-th word
below it, that slot receives the old top word, the scratch slot is left holding
the old top word, and no other byte changes. -/
theorem swapMem_at (mem : Memory) (base height : BitVec 32) (n i : Nat) (scratch : Nat)
    (hn : 1 ≤ n) (hdeep : n + 1 ≤ height.toNat)
    (hfit : base.toNat + 32 * height.toNat ≤ 2^32)
    (hsep : base.toNat + 32 * height.toNat ≤ scratch ∨
      scratch + 32 ≤ base.toNat)
    (hscratch : scratch + 32 ≤ 2^32) :
    swapMem mem base height n scratch i =
      let top := height.toNat - 1
      let other := top - n
      if base.toNat + 32 * top ≤ i ∧ i < base.toNat + 32 * top + 32 then
        mem (base.toNat + 32 * other + (i - (base.toNat + 32 * top)))
      else if base.toNat + 32 * other ≤ i ∧ i < base.toNat + 32 * other + 32 then
        mem (base.toNat + 32 * top + (i - (base.toNat + 32 * other)))
      else if scratch ≤ i ∧ i < scratch + 32 then
        mem (base.toNat + 32 * top + (i - scratch))
      else mem i := by
  unfold swapMem
  rw [ite_eq_right (by omega : ¬ height.toNat < n + 1)]
  let top := height.toNat - 1
  let other := top - n
  have hAB : scratch + 32 ≤ base.toNat + 32 * top ∨
      (base.toNat + 32 * top) + 32 ≤ scratch := by omega
  have hBC : (base.toNat + 32 * top) + 32 ≤ base.toNat + 32 * other ∨
      (base.toNat + 32 * other) + 32 ≤ base.toNat + 32 * top := by omega
  have hAC : scratch + 32 ≤ base.toNat + 32 * other ∨
      (base.toNat + 32 * other) + 32 ≤ scratch := by omega
  have hcyc := congrFun (copy_cycle mem scratch (base.toNat + 32 * top)
    (base.toNat + 32 * other) hAB hBC hAC) i
  show copy (copy (copy mem scratch (base.toNat + 32 * top) 32)
      (base.toNat + 32 * top) (base.toNat + 32 * other) 32)
      (base.toNat + 32 * other) scratch 32 i = _
  rw [hcyc]

/-- `op_dup` preserves the live-stack relation across the appended slot:
with `height = stack.length` and the source slot `height - n` in range, the
byte copy produces the stack `stack ++ [stack[height - n]]`. -/
theorem dupMem_stack (mem : Memory) (base height : BitVec 32) (n : Nat)
    (stack : List AddReference.WordBytes)
    (hn : 1 ≤ n) (hheight : height.toNat = stack.length)
    (hnle : n ≤ height.toNat) (hspace : stack.length + 1 ≤ Usize.max)
    (hmatch : StackMatch mem base.toNat stack) :
    StackMatch (dupMem mem base height n) base.toNat
      (stack ++ [stack[height.toNat - n]'(by omega)]) := by
  intro i w hw j
  have hj := j.isLt
  by_cases hlt : i < stack.length
  · -- old slot: untouched by the copy
    have hwi : stack[i]? = some w := by
      rw [List.getElem?_append_left hlt] at hw
      exact hw
    have hmem := hmatch i w hwi j
    have hout : base.toNat + 32 * i + j.val < base.toNat + 32 * height.toNat ∨
        base.toNat + 32 * height.toNat + 32 ≤ base.toNat + 32 * i + j.val := by
      rw [hheight]; omega
    rw [dupMem_outside mem base height n _ hout]
    exact hmem
  · -- the appended slot
    have hge : stack.length ≤ i := by omega
    rw [List.getElem?_append_right hge] at hw
    have hi : i = stack.length := by
      have := (List.getElem?_eq_some_iff.mp hw).1
      simp only [List.length_singleton] at this
      omega
    have hies : i = stack.length := hi
    subst hies
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hw
    subst w
    have hsrc : height.toNat - n < stack.length := by omega
    have hsrcidx : stack[height.toNat - n]? =
        some (stack[height.toNat - n]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    have hmem := hmatch (height.toNat - n) _ hsrcidx j
    rw [dupMem_at mem base height n (base.toNat + 32 * stack.length + j.val) hn hnle]
    have hin : base.toNat + 32 * height.toNat ≤ base.toNat + 32 * stack.length + j.val ∧
        base.toNat + 32 * stack.length + j.val <
          base.toNat + 32 * height.toNat + 32 := by
      rw [hheight] at *; omega
    rw [ite_eq_left hin]
    -- the offset lands back in the source slot
    have hidx : base.toNat + 32 * (height.toNat - n) +
        (base.toNat + 32 * stack.length + j.val - (base.toNat + 32 * height.toNat)) =
        base.toNat + 32 * (height.toNat - n) + j.val := by
      rw [hheight] at *; omega
    rw [hidx]
    exact hmem

/-- Looking up an entry of the double-`set` exchange: the two swapped slots
hold the exchanged words and every other slot is unchanged. -/
theorem dbl_set_getElem? (stack : List AddReference.WordBytes) (topI otherI : Nat)
    (htlt : topI < stack.length) (holt : otherI < stack.length) (hne : topI ≠ otherI)
    (i : Nat) :
    ((stack.set topI (stack[otherI]'holt)).set otherI (stack[topI]'htlt))[i]? =
      if i = topI then some (stack[otherI]'holt)
      else if i = otherI then some (stack[topI]'htlt)
      else stack[i]? := by
  by_cases h1 : i = topI
  · have hne' : otherI ≠ i := by omega
    rw [ite_eq_left h1, List.getElem?_set_ne hne']
    rw [h1]
    exact List.getElem?_set_self htlt
  · rw [ite_eq_right h1]
    by_cases h2 : i = otherI
    · rw [ite_eq_left h2]
      rw [h2, List.getElem?_set_self (by rw [List.length_set]; exact holt)]
    · rw [ite_eq_right h2]
      have hne1 : otherI ≠ i := Ne.symm h2
      have hne2 : topI ≠ i := Ne.symm h1
      rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]

/-- `op_swap` preserves the live-stack relation across the exchange: the top
word and the `n`-th word below it are swapped in byte memory. -/
theorem swapMem_stack (mem : Memory) (base height : BitVec 32) (n : Nat)
    (stack : List AddReference.WordBytes)
    (hn : 1 ≤ n) (hheight : height.toNat = stack.length)
    (hdeep : n + 1 ≤ stack.length)
    (hfit : base.toNat + 32 * height.toNat ≤ 2^32)
    (scratch : Nat)
    (hsep : base.toNat + 32 * height.toNat ≤ scratch ∨
      scratch + 32 ≤ base.toNat)
    (hscratch : scratch + 32 ≤ 2^32)
    (hmatch : StackMatch mem base.toNat stack) :
    StackMatch (swapMem mem base height n scratch) base.toNat
      ((stack.set (stack.length - 1)
          (stack[stack.length - 1 - n]'(by omega))).set
          (stack.length - 1 - n) (stack[stack.length - 1]'(by omega))) := by
  intro i w hw j
  have hj := j.isLt
  let topI := stack.length - 1
  let otherI := stack.length - 1 - n
  have htlt : topI < stack.length := by omega
  have holt : otherI < stack.length := by omega
  have hne : topI ≠ otherI := by omega
  have htopEq : height.toNat - 1 = topI := by omega
  have hotherEq : height.toNat - 1 - n = otherI := by omega
  have hlen : ((stack.set topI (stack[otherI]'holt)).set otherI
      (stack[topI]'htlt)).length = stack.length := by
    rw [List.length_set, List.length_set]
  have hi_lt : i < stack.length := by
    by_contra hc
    have hnone : ((stack.set topI (stack[otherI]'holt)).set otherI
        (stack[topI]'htlt))[i]? = none := by
      apply List.getElem?_eq_none
      simp only [List.length_set]
      omega
    rw [hnone] at hw
    cases hw
  rw [dbl_set_getElem? stack topI otherI htlt holt hne i] at hw
  rw [swapMem_at mem base height n (base.toNat + 32 * i + j.val) scratch hn (by omega)
    hfit hsep hscratch]
  dsimp only
  rw [htopEq]
  have hother' : topI - n = otherI := by omega
  rw [hother']
  by_cases h1 : i = topI
  · rw [ite_eq_left h1, Option.some.injEq] at hw
    subst hw
    have hmem := hmatch otherI _ (List.getElem?_eq_getElem (by omega)) j
    have hin : base.toNat + 32 * topI ≤ base.toNat + 32 * i + j.val ∧
        base.toNat + 32 * i + j.val < base.toNat + 32 * topI + 32 := by
      omega
    rw [ite_eq_left hin]
    have hidx : base.toNat + 32 * otherI +
        (base.toNat + 32 * i + j.val - (base.toNat + 32 * topI)) =
        base.toNat + 32 * otherI + j.val := by omega
    rw [hidx]
    exact hmem
  · rw [ite_eq_right h1] at hw
    by_cases h2 : i = otherI
    · rw [ite_eq_left h2, Option.some.injEq] at hw
      subst hw
      have hmem := hmatch topI _ (List.getElem?_eq_getElem (by omega)) j
      have hnot1 : ¬ (base.toNat + 32 * topI ≤ base.toNat + 32 * i + j.val ∧
          base.toNat + 32 * i + j.val < base.toNat + 32 * topI + 32) := by
        omega
      rw [ite_eq_right hnot1]
      have hin : base.toNat + 32 * otherI ≤ base.toNat + 32 * i + j.val ∧
          base.toNat + 32 * i + j.val < base.toNat + 32 * otherI + 32 := by
        omega
      rw [ite_eq_left hin]
      have hidx : base.toNat + 32 * topI +
          (base.toNat + 32 * i + j.val - (base.toNat + 32 * otherI)) =
          base.toNat + 32 * topI + j.val := by omega
      rw [hidx]
      exact hmem
    · rw [ite_eq_right h2] at hw
      have hmem := hmatch i w hw j
      have hnot1 : ¬ (base.toNat + 32 * topI ≤ base.toNat + 32 * i + j.val ∧
          base.toNat + 32 * i + j.val < base.toNat + 32 * topI + 32) := by
        omega
      rw [ite_eq_right hnot1]
      have hnot2 : ¬ (base.toNat + 32 * otherI ≤ base.toNat + 32 * i + j.val ∧
          base.toNat + 32 * i + j.val < base.toNat + 32 * otherI + 32) := by
        omega
      rw [ite_eq_right hnot2]
      have hnot3 : ¬ (scratch ≤ base.toNat + 32 * i + j.val ∧
          base.toNat + 32 * i + j.val < scratch + 32) := by
        rcases hsep with h | h <;> omega
      rw [ite_eq_right hnot3]
      exact hmem

/-- Byte-memory agreement for `op_dup`: on a short stack memory is untouched;
otherwise the projected byte copy preserves the live-stack relation for exactly
the stack the extracted reference step appends to. -/
theorem dup_byte_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (mem : Memory) (base height : BitVec 32)
    (hheight : height.toNat = m.stack.val.length)
    (hmatch : StackMatch mem base.toNat m.stack.val) :
    m.stack.val.length < op.val - 127 →
      dupMem mem base height (op.val - 127) = mem ∧
        evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  intro hshort
  exact ⟨dupMem_underflow mem base height (op.val - 127) (by omega),
    reference_dup_underflow m hrun hpc op hop hlo hhi hshort⟩

set_option maxRecDepth 4000 in
theorem dup_byte_agrees_deep (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (mem : Memory) (base height : BitVec 32)
    (hheight : height.toNat = m.stack.val.length)
    (hdeep : op.val - 127 ≤ m.stack.val.length)
    (hmatch : StackMatch mem base.toNat m.stack.val) :
    ∃ (stk : StackVec) (p : Usize),
      StackMatch (dupMem mem base height (op.val - 127)) base.toNat stk.val ∧
      stk.val = m.stack.val ++
        [m.stack.val[m.stack.val.length - (op.val - 127)]'(by omega)] ∧
      p.val = m.pc.val + 1 ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hn : 1 ≤ op.val - 127 := by omega
  obtain ⟨p, stk, hp, hstk, hstep⟩ :=
    reference_dup_exact m hrun hpc op hop hlo hhi hspace hdeep
  refine ⟨stk, p, ?_, hstk, hp, hstep⟩
  rw [hstk]
  have hdeep' : op.val - 127 ≤ height.toNat := by omega
  have h := dupMem_stack (mem := mem) (base := base) (height := height)
    (n := op.val - 127) (stack := m.stack.val) hn hheight hdeep' hspace hmatch
  simpa [hheight] using h

/-- Byte-memory agreement for `op_swap`: a short stack leaves memory untouched,
otherwise the scratch round trip preserves the live-stack relation for exactly
the exchanged stack the extracted reference step produces. -/
theorem swap_byte_agrees_short (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (mem : Memory) (base height : BitVec 32) (scratch : Nat)
    (hheight : height.toNat = m.stack.val.length)
    (hshort : m.stack.val.length < op.val - 143 + 1) :
    swapMem mem base height (op.val - 143) scratch = mem ∧
      evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) :=
  ⟨swapMem_underflow mem base height (op.val - 143) scratch (by
    show height.toNat < op.val - 143 + 1
    omega),
    reference_swap_underflow m hrun hpc op hop hlo hhi hshort⟩

set_option maxRecDepth 4000 in
theorem swap_byte_agrees_deep (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (mem : Memory) (base height : BitVec 32) (scratch : Nat)
    (hheight : height.toNat = m.stack.val.length)
    (hn : 1 ≤ op.val - 143)
    (hfit : base.toNat + 32 * height.toNat ≤ 2^32)
    (hsep : base.toNat + 32 * height.toNat ≤ scratch ∨ scratch + 32 ≤ base.toNat)
    (hscratch : scratch + 32 ≤ 2^32)
    (hdeep : op.val - 143 + 1 ≤ m.stack.val.length)
    (hmatch : StackMatch mem base.toNat m.stack.val) :
    ∃ (stk : StackVec) (p : Usize),
      StackMatch (swapMem mem base height (op.val - 143) scratch) base.toNat stk.val ∧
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
  exact swapMem_stack (mem := mem) (base := base) (height := height)
    (n := op.val - 143) (stack := m.stack.val) hn hheight hdeep
    hfit scratch hsep hscratch hmatch

end ByteMemory
end PicoEvm.ThumbStackOps
