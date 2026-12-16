module

public import EvmRef.Assumptions.EvmModel
public import EvmRef.Extraction
public import EvmRef.Verification.ThumbReturn

@[expose] public section
open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open evm_ref

namespace PicoEvm.StopRefinement

private theorem code_index (code : Slice U8) (pc : Usize) (h : pc.val < code.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) code pc =
      ok code.val[pc.val] := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
    UScalar.lt_equiv, Slice.index_usize, h]

/-- At a valid STOP byte, the extracted reference halts without modifying
its code, stack, or PC. The two PCs (bytecode and Thumb) are distinct. -/
theorem reference_stop (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8) :
    evm_ref.step m = ok (Status.Stop, { m with status := .Stop }) := by
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  rfl

/-- Extracted JUMPDEST advances the PC and preserves the stack. Its
instruction-boundary validity is a separate obligation for jump targets. -/
theorem reference_jumpdest (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 91#u8)
    (pc' : Usize) (hnext : m.pc + 1#usize = ok pc') :
    evm_ref.step m = ok (Status.Running, { m with pc := pc' }) := by
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change Aeneas.Std.bind (m.pc + 1#usize)
    (fun i => ok (Status.Running, { m with pc := i, status := .Running })) = _
  rw [hnext, Aeneas.Std.bind_ok]

/-- An explicit INVALID byte changes only the reference run status. -/
theorem reference_invalid (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 254#u8) :
    evm_ref.step m = ok (Status.Invalid, { m with status := .Invalid }) := by
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  rfl

/-- When the extracted dispatch loop has fuel and reaches STOP, it returns
immediately rather than recursing. This is a terminal case, not a loop invariant. -/
theorem reference_loop_stop (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    evm_ref.run_loop iter m = ok (Status.Stop, { m with status := .Stop }) := by
  unfold evm_ref.run_loop
  rw [Aeneas.Std.loop.eq_1]
  have hterminal : Status.Stop.read_discriminant.val ≠ Status.Running.read_discriminant.val := by
    simp [Status.read_discriminant]
  simp [evm_ref.run_loop.body, hfuel, reference_stop m hrun hpc hop,
    core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq, hterminal]

/-- One nonterminal reference step consumes one loop iteration. -/
theorem reference_loop_continue (m m' : Machine) (hstep : evm_ref.step m = ok (.Running, m'))
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    evm_ref.run_loop iter m = evm_ref.run_loop next m' := by
  unfold evm_ref.run_loop
  rw [Aeneas.Std.loop.eq_1]
  simp [evm_ref.run_loop.body, hfuel, hstep, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq]

/-- One-handler agreement from an already-dispatched STOP to halt entry.
This does not cover dispatch, the write to the frame, or the ABI epilogue. -/
theorem stop_agrees (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbStop.State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false) :
    ∃ t, ThumbStop.stopHandler readWord poolOffset s = some t ∧ t.pc = halt ∧ t.r0 = 0 ∧
      evm_ref.step m = ok (Status.Stop, { m with status := .Stop }) := by
  rw [ThumbStop.stopHandler_correct s readWord poolOffset halt hpool halign]
  exact ⟨_, rfl, rfl, rfl, reference_stop m hrun hpc hop⟩

/-- The handler and the extracted loop agree at the terminal cutpoint.
The firmware status is an ABI value, not a Rust enum discriminant. -/
theorem stop_agrees_with_reference_loop (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbStop.State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false)
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    ∃ t, ThumbStop.stopHandler readWord poolOffset s = some t ∧ t.pc = halt ∧
      t.r0.toNat = picoevm.ST_OK ∧
      evm_ref.run_loop iter m = ok (Status.Stop, { m with status := .Stop }) := by
  obtain ⟨t, hstep, hhalt, hstatus, _⟩ :=
    stop_agrees m hrun hpc hop s readWord poolOffset halt hpool halign
  exact ⟨t, hstep, hhalt, by simp [hstatus, picoevm.ST_OK],
    reference_loop_stop m hrun hpc hop iter next tick hfuel⟩

/-- Explicit INVALID agrees with `op_invalid` after dispatch. This does not
cover the special sentinel check performed before interpreter entry. -/
theorem invalid_agrees (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 254#u8)
    (s : ThumbStop.State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false) :
    ∃ t, ThumbStop.invalidHandler readWord poolOffset s = some t ∧ t.pc = halt ∧ t.r0 = 2 ∧
      evm_ref.step m = ok (Status.Invalid, { m with status := .Invalid }) := by
  change ∃ t, ThumbStop.haltHandler 2 readWord poolOffset s = some t ∧ _
  rw [ThumbStop.haltHandler_correct 2 s readWord poolOffset halt hpool halign]
  exact ⟨_, rfl, rfl, rfl, reference_invalid m hrun hpc hop⟩

/-- Compose the already-dispatched STOP with the halt epilogue. The stack
layout, literal pool and dispatch are preconditions, not proved here. -/
theorem stop_returns (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbStop.State) (poolOffset : BitVec 8) (halt frame sp : BitVec 32)
    (mem : ThumbReturn.Memory) (saved : ThumbReturn.Saved) (old : BitVec 32)
    (hpool : mem (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false)
    (hwrite : mem (frame + 80) = some old)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned sp)
    (hs : ThumbReturn.stackMatch mem sp saved)
    (hne : ∀ offset ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), sp + offset ≠ frame + 80)
    (hthumb : saved.lr.getLsbD 0 = true) :
    ((ThumbStop.stopHandler mem poolOffset s).bind fun t =>
        ThumbReturn.haltReturn t frame sp mem) = some {
      status := 0
      pc := saved.lr &&& 0xfffffffe
      sp := sp + 24
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := ThumbReturn.writeWord mem (frame + 80) 0 } ∧
    evm_ref.step m = ok (.Stop, { m with status := .Stop }) := by
  refine ⟨?_, reference_stop m hrun hpc hop⟩
  rw [ThumbStop.stopHandler_correct s mem poolOffset halt hpool halign]
  exact ThumbReturn.haltReturn_correct _ frame sp mem saved old hwrite ha hs hne hthumb

end PicoEvm.StopRefinement
