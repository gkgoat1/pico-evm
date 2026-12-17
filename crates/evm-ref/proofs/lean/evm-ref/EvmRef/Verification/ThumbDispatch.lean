module

public import EvmRef.Verification.ThumbReturn

@[expose] public section

namespace PicoEvm.ThumbDispatch
open ThumbReturn (Word Memory aligned writeWord)

structure DispatchState where
  cpu : ThumbStop.State
  frame : Word
  bytePC : Word
  mem : Memory

/-- Byte dispatch after the optional trace callback in `evm_loop`. The opcode
is already zero-extended in r0. This model includes only the listed tail, not
fetch or the threaded `evm_next` path. -/
def dispatchTail (poolOffset : BitVec 8) (s : DispatchState) : Option DispatchState := do
  let cpu := s.cpu
  let slot := s.frame + 84
  if aligned slot then do
    let _ ← s.mem slot
    let mem := writeWord s.mem slot s.bytePC
    -- STR consumes one instruction, then ADDS and LSLS consume one each.
    let index := cpu.r0 <<< 2
    let ldrPC := cpu.pc + 6
    let table ← mem (((ldrPC + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2))
    if aligned (table + index) then do
      let tagged ← mem (table + index)
      if tagged.getLsbD 0 then
        some { s with
          cpu := { cpu with
            pc := tagged &&& 0xfffffffe
            r0 := tagged
            r1 := index
            n := index.msb
            z := index == 0
            c := cpu.r0.getLsbD 30
            v := s.bytePC == 0x7fffffff }
          bytePC := s.bytePC + 1
          mem := mem }
      else none
    else none
  else none

/-- A resolved literal and table entry determine the next handler. The frame
store must not alias either read. The result preserves the old bytecode PC in
frame+84 and carries the increment in r7. -/
theorem dispatchTail_correct (s : DispatchState) (off : BitVec 8) (table tagged old : Word)
    (hslot : aligned (s.frame + 84)) (hw : s.mem (s.frame + 84) = some old)
    (hpool : s.mem (((s.cpu.pc + 6 + 4) &&& 0xfffffffc) + (off.zeroExtend 32 <<< 2)) = some table)
    (hpoolne : ((s.cpu.pc + 6 + 4) &&& 0xfffffffc) + (off.zeroExtend 32 <<< 2) ≠ s.frame + 84)
    (hentry : s.mem (table + (s.cpu.r0 <<< 2)) = some tagged)
    (hentryne : table + (s.cpu.r0 <<< 2) ≠ s.frame + 84)
    (halign : aligned (table + (s.cpu.r0 <<< 2))) (htag : tagged.getLsbD 0 = true) :
    ∃ t, dispatchTail off s = some t ∧ t.cpu.pc = tagged &&& 0xfffffffe ∧
      t.bytePC = s.bytePC + 1 ∧ t.mem (s.frame + 84) = some s.bytePC ∧
      ∀ addr, addr ≠ s.frame + 84 → t.mem addr = s.mem addr := by
  unfold dispatchTail
  erw [ite_eq_left hslot]
  simp only [Bind.bind, Option.bind]
  erw [hw]
  unfold writeWord
  erw [ite_eq_right hpoolne, hpool]
  change ∃ t, (if aligned (table + (s.cpu.r0 <<< 2)) then _ else none) = some t ∧ _
  rw [ite_eq_left halign]
  erw [ite_eq_right hentryne, hentry]
  change ∃ t, (if tagged.getLsbD 0 then _ else none) = some t ∧ _
  rw [ite_eq_left htag]
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · simp
  · intro addr h
    exact ite_eq_right h

/-- Concrete aligned dispatch with a readable literal/table but an untagged
entry. A successful lookup alone cannot make the branch legal. -/
example : (dispatchTail 0 {
    cpu := { pc := 0x100, r0 := 0x5b, r1 := 0, n := false, z := false, c := false, v := false }
    frame := 0x20000000
    bytePC := 7
    mem := fun a => if a = 0x20000054 then some 0
      else if a = 0x108 then some 0x200
      else if a = 0x36c then some 0x500 else none }).isNone = true := by decide

/-- The two PCs of threaded dispatch have different roles: r7 indexes the
handler stream, and the bytecode PC is stored at frame+84. -/
structure ThreadState where
  cpu : ThumbStop.State
  frame : Word
  streamPC : Word
  mem : Memory

/-- Threaded NEXT after `evm_ensure_pc` and the successful bytecode bounds
check. `bytePC` is the value already loaded into r1 by that check. -/
def threadedTail (bytePC : Word) (s : ThreadState) : Option ThreadState := do
  if aligned s.streamPC ∧ aligned (s.frame + 84) then
    let tagged ← s.mem s.streamPC
    let _ ← s.mem (s.frame + 84)
    if tagged.getLsbD 0 then
      let pc' := bytePC + 1
      some { s with
        cpu := { s.cpu with
          pc := tagged &&& 0xfffffffe
          r0 := tagged
          r1 := pc'
          n := pc'.msb
          z := pc' == 0
          c := bytePC == 0xffffffff
          v := bytePC == 0x7fffffff }
        streamPC := s.streamPC + 4
        mem := writeWord s.mem (s.frame + 84) pc' }
    else none
  else none

/-- NEXT reads the target before the store, increments the stream PC by a
word and the frame's bytecode PC by one byte, then branches in Thumb state. -/
theorem threadedTail_correct (s : ThreadState) (bytePC tagged : Word)
    (ha : aligned s.streamPC ∧ aligned (s.frame + 84))
    (hread : s.mem s.streamPC = some tagged)
    (hpc : s.mem (s.frame + 84) = some bytePC) (htag : tagged.getLsbD 0 = true) :
    ∃ t, threadedTail bytePC s = some t ∧ t.cpu.pc = tagged &&& 0xfffffffe ∧
      t.streamPC = s.streamPC + 4 ∧ t.cpu.r1 = bytePC + 1 ∧
      t.mem (s.frame + 84) = some (bytePC + 1) ∧
      ∀ addr, addr ≠ s.frame + 84 → t.mem addr = s.mem addr := by
  unfold threadedTail
  erw [ite_eq_left ha]
  simp only [Bind.bind, Option.bind]
  erw [hread, hpc]
  change ∃ t, (if tagged.getLsbD 0 then _ else none) = some t ∧ _
  rw [ite_eq_left htag]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [writeWord]
  · intro addr h
    exact ite_eq_right h

example : (threadedTail 7 {
    cpu := { pc := 0x100, r0 := 0, r1 := 7, n := false, z := false, c := false, v := false }
    frame := 0x20000000
    streamPC := 0x30000000
    mem := fun a => if a = 0x20000054 then some 7
      else if a = 0x30000000 then some 0x500 else none }) = none := by decide

inductive NextOutcome where
  | dispatch (state : ThreadState)
  | eof (state : ThreadState)

/-- Project `evm_next` with resolved counter and paging globals. The
nonpaged `evm_ensure_pc` return does not alter memory. A nonzero paging
flag is outside this model; EOF stops at the implicit STOP cutpoint. -/
def nonpagedNext (counter paged : Word) (s : ThreadState) : Option NextOutcome := do
  if ¬ aligned counter then none else
    let count ← s.mem counter
    let s := {s with mem := writeWord s.mem counter (count + 1)}
    let _ ← s.mem (s.frame + 84)
    let flag ← s.mem paged
    if flag ≠ 0 then none else
      let len ← s.mem (s.frame + 4)
      let pc ← s.mem (s.frame + 84)
      if pc.toNat < len.toNat then
        (threadedTail pc s).map NextOutcome.dispatch
      else some (.eof s)

/-- The counter write precedes the bounds check. On EOF the stream need
not be readable. In bounds, control and memory pass to the same NEXT tail. -/
theorem nonpagedNext_eq (counter paged count len pc : Word) (s : ThreadState)
    (ha : aligned counter) (hc : s.mem counter = some count)
    (hpaged : s.mem paged = some 0) (hlen : s.mem (s.frame + 4) = some len)
    (hpc : s.mem (s.frame + 84) = some pc)
    (hsep : ∀ a ∈ [paged, s.frame + 4, s.frame + 84], a ≠ counter) :
    nonpagedNext counter paged s =
      let after := {s with mem := writeWord s.mem counter (count + 1)}
      if pc.toNat < len.toNat then (threadedTail pc after).map NextOutcome.dispatch
      else some (.eof after) := by
  unfold nonpagedNext
  rw [ite_eq_right (not_not_intro ha), hc]
  simp only [Bind.bind, Option.bind, writeWord,
    ite_eq_right (hsep _ (by simp : s.frame + 84 ∈ [paged, s.frame + 4, s.frame + 84])),
    ite_eq_right (hsep _ (by simp : s.frame + 4 ∈ [paged, s.frame + 4, s.frame + 84])),
    ite_eq_right (hsep _ (by simp : paged ∈ [paged, s.frame + 4, s.frame + 84])),
    hpc, hpaged, hlen, ne_eq, not_true_eq_false, ite_false]

end PicoEvm.ThumbDispatch
