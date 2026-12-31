import EvmRef.Verification.F1600Memory
import EvmRef.Verification.Guillotine

/-! Memory-aware agreement between EvmSpec and the extracted F1600 frame. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open evm_ref
open PicoEvm.Guillotine (FrameMatch decodeWord target_decode_value)
open PicoEvm.F1600Memory (hostBytes hostBytes_size hostBytes_getD)

namespace PicoEvm.F1600Agreement

/-- Code, PC and stack use the existing frame relation; gas and every active
memory byte are related pointwise. -/
def MemoryFrameMatch (m : MemoryMachine) (s : EvmSpec.State) : Prop :=
  FrameMatch m.machine s ∧
  s.gas = m.gas.val ∧
  s.memory.size = m.memory.val.length ∧
  s.memory.data.size ≤ s.memory.size ∧
  ∀ i, i < s.memory.size →
    s.memory.data.getD i 0 = UInt8.ofNat (m.memory.val.getD i 0#u8).val

theorem memoryExtend_size (current offset rounded : Nat)
    (hrounded : rounded = EvmSpec.Memory.ceil32 (offset + 200)) :
    (EvmSpec.Memory.extend current [(offset, 200)]).2 = max rounded current := by
  rw [hrounded]
  simp [EvmSpec.Memory.extend]
  split <;> simp_all; omega

theorem memoryGrow_length (old : List U8) (rounded : Nat) (v : List U8)
    (hv : v = if rounded > old.length then old.resize rounded 0#u8 else old) :
    v.length = max rounded old.length := by
  rw [hv]
  by_cases h : rounded > old.length
  · rw [ite_eq_left h, List.resize_length, max_eq_left (by omega)]
  · rw [ite_eq_right h, max_eq_right (by omega)]

theorem memoryGrow_match (m : MemoryMachine) (s : EvmSpec.State)
    (rounded : Nat) (v : List U8) (i : Nat) (hmatch : MemoryFrameMatch m s)
    (hv : v = if rounded > m.memory.val.length then
      m.memory.val.resize rounded 0#u8 else m.memory.val)
    (hi : i < max rounded m.memory.val.length) :
    s.memory.data.getD i 0 = UInt8.ofNat (v.getD i 0#u8).val := by
  by_cases h : rounded > m.memory.val.length
  · rw [max_eq_left (by omega)] at hi
    rw [hv, ite_eq_left h]
    by_cases hiOld : i < m.memory.val.length
    · rw [PicoEvm.F1600Memory.listGetD_resize_of_lt _ _ _ hiOld hi]
      apply hmatch.2.2.2.2 i
      rwa [hmatch.2.2.1]
    · have hiOld' : m.memory.val.length ≤ i := by omega
      rw [PicoEvm.F1600Memory.listGetD_resize_of_ge _ _ _ hiOld' hi]
      have hdata : s.memory.data.size ≤ i := by
        have hle := hmatch.2.2.2.1
        rw [hmatch.2.2.1] at hle
        omega
      rw [PicoEvm.F1600Memory.arrayGetD_eq_zero_of_le _ _ hdata]
      rfl
  · rw [max_eq_right (by omega)] at hi
    rw [hv, ite_eq_right h]
    apply hmatch.2.2.2.2 i
    rwa [hmatch.2.2.1]

theorem stepKeccakF1600_eq (s : EvmSpec.State) (start : EvmSpec.Word)
    (s₁ s₂ : EvmSpec.State) (hpop : s.pop = .ok (start, s₁))
    (hcharge : s₁.chargeMemory EvmSpec.Gas.keccakF1600 [(start.toNat, 200)] = .ok s₂) :
    EvmSpec.stepKeccakF1600 s = .ok
      { s₂ with
        memory := s₂.memory.write start.toNat
          (EvmSpec.Keccak.permuteBytes (s₂.memory.read start.toNat 200))
        pc := s₂.pc + 1 } := by
  unfold EvmSpec.stepKeccakF1600
  simp [hpop, hcharge, Except.bind, Bind.bind, Pure.pure, Except.pure, EvmSpec.State.next]

theorem step_f1600_model_eq (s : EvmSpec.State) (start : EvmSpec.Word)
    (s₁ s₂ : EvmSpec.State) (hbyte : s.code.getD s.pc 0 = 0x21)
    (hfork : s.fork.isAtLeast .HEGOTA = true) (hpop : s.pop = .ok (start, s₁))
    (hcharge : s₁.chargeMemory EvmSpec.Gas.keccakF1600 [(start.toNat, 200)] = .ok s₂) :
    EvmSpec.step s = .ok (.running,
      { s₂ with
        memory := s₂.memory.write start.toNat
          (EvmSpec.Keccak.permuteBytes (s₂.memory.read start.toNat 200))
        pc := s₂.pc + 1 }) := by
  unfold EvmSpec.step
  simp [hbyte, hfork, EvmSpec.wordOpAvailable,
    stepKeccakF1600_eq s start s₁ s₂ hpop hcharge,
    Except.bind, Bind.bind, Pure.pure, Except.pure]

theorem fetched_byte (m : MemoryMachine) (s : EvmSpec.State)
    (h : FrameMatch m.machine s) (i : Nat) (hi : i < m.machine.code.val.length) :
    s.code.getD i 0 = UInt8.ofNat m.machine.code.val[i].val := by
  have hget := congrArg (fun l : List UInt8 => l[i]?) h.2.1
  change s.code.toList[i]? = (m.machine.code.val.map (fun b => UInt8.ofNat b.val))[i]? at hget
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hget
  rw [_root_.Array.getD_eq_getD_getElem?, ← _root_.Array.getElem?_toList, hget]
  rfl

theorem fetched_opcode (m : MemoryMachine) (s : EvmSpec.State)
    (h : FrameMatch m.machine s) (hpc : m.machine.pc.val < m.machine.code.val.length) :
    s.code.getD s.pc 0 = UInt8.ofNat m.machine.code.val[m.machine.pc.val].val := by
  rw [h.1, fetched_byte m s h _ hpc]

theorem f1600_model_after (s : EvmSpec.State) (pre : List (Array U8 32#usize))
    (word : Array U8 32#usize) (hbyte : s.code.getD s.pc 0 = 0x21)
    (hfork : s.fork.isAtLeast .HEGOTA = true)
    (hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord word))
    (hgas : 60 + (EvmSpec.Memory.extend s.memory.size
      [((decodeWord word).toNat, 200)]).1 ≤ s.gas) :
    let cost := (EvmSpec.Memory.extend s.memory.size [((decodeWord word).toNat, 200)]).1
    let newSize := (EvmSpec.Memory.extend s.memory.size [((decodeWord word).toNat, 200)]).2
    let s₁ := { s with stack := (pre.map decodeWord).toArray }
    let s₂ := { s₁ with gas := s.gas - (60 + cost), memory := { s.memory with size := newSize } }
    EvmSpec.step s = .ok (.running,
      { s₂ with
        memory := s₂.memory.write (decodeWord word).toNat
          (EvmSpec.Keccak.permuteBytes (s₂.memory.read (decodeWord word).toNat 200))
        pc := s₂.pc + 1 }) := by
  let base := (pre.map decodeWord).toArray
  let cost := (EvmSpec.Memory.extend s.memory.size [((decodeWord word).toNat, 200)]).1
  let newSize := (EvmSpec.Memory.extend s.memory.size [((decodeWord word).toNat, 200)]).2
  let s₁ := { s with stack := base }
  let s₂ := { s₁ with gas := s.gas - (60 + cost), memory := { s.memory with size := newSize } }
  change EvmSpec.step s = .ok (.running,
    { s₂ with
      memory := s₂.memory.write (decodeWord word).toNat
        (EvmSpec.Keccak.permuteBytes (s₂.memory.read (decodeWord word).toNat 200))
      pc := s₂.pc + 1 })
  have hpop : s.pop = .ok (decodeWord word, s₁) := by
    simp [EvmSpec.State.pop, s₁, base, hst, Pure.pure, Except.pure]
  have hnot : ¬ s.gas < 60 + cost := by
    dsimp [cost]
    omega
  dsimp [cost] at hnot
  have hcharge : s₁.chargeMemory EvmSpec.Gas.keccakF1600
      [((decodeWord word).toNat, 200)] = .ok s₂ := by
    simp [s₁, s₂, cost, newSize, EvmSpec.State.chargeMemory, EvmSpec.State.charge,
      EvmSpec.Gas.keccakF1600, hnot, Pure.pure, Except.pure, Except.bind, Bind.bind]
  exact step_f1600_model_eq s (decodeWord word) s₁ s₂ hbyte hfork hpop hcharge

/-- Writing bytes changes memory contents but not its active size. -/
theorem memoryWrite_size (m : EvmSpec.Memory) (start : Nat) (bytes : Array UInt8) :
    (m.write start bytes).size = m.size := by
  unfold EvmSpec.Memory.write
  split <;> rfl

/-- Successful KECCAKF1600 agreement in the resident memory window. The host
permutation is an explicit hypothesis, not an unmodelled side effect. -/
theorem f1600_agreement (m : MemoryMachine) (s : EvmSpec.State)
    (permuted : Array U8 200#usize) (pre : List PicoEvm.AddReference.WordBytes)
    (word : PicoEvm.AddReference.WordBytes) (hrun : m.machine.status = .Running)
    (hfork : s.fork.isAtLeast .HEGOTA = true)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hmatch : MemoryFrameMatch m s) (hs : m.machine.stack.val = pre ++ [word])
    (hoffset : (decodeWord word).toNat + 200 ≤ 8192)
    (hcurrent : m.memory.val.length ≤ 8192)
    (hgas : 60 + (EvmSpec.Memory.extend s.memory.size
      [((decodeWord word).toNat, 200)]).1 ≤ s.gas)
    (hhost : hostBytes permuted = EvmSpec.Keccak.permuteBytes
      (s.memory.read (decodeWord word).toNat 200))
    (hpcNext : m.machine.pc.val + 1 ≤ Usize.max) :
    ∃ m' s', EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step_f1600 m permuted = ok (.Running, m') ∧
      MemoryFrameMatch m' s' ∧ m'.machine.status = .Running := by
  have hbyte : s.code.getD s.pc 0 = 0x21 := by
    rw [fetched_opcode m s hmatch.1 hpc, hop]
    rfl
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord word) := by
    apply _root_.Array.toList_inj.mp
    simp [hmatch.1.2.2, hs]
  obtain ⟨offset, hdest, hoffsetVal⟩ : ∃ offset : Usize,
      evm_ref.dest_index word = ok (.Some offset) ∧
        offset.val = (decodeWord word).toNat := by
    rcases target_decode_value word with h | h
    · exact h
    · have hlt : (decodeWord word).toNat < 2^32 := by omega
      omega
  obtain ⟨stk, hstk, hpop⟩ := PicoEvm.StopRefinement.pop_last m.machine pre word hs
  let m₁ : Machine := { m.machine with stack := stk }
  have hpop' : evm_ref.pop m.machine = ok (.Ok word, m₁) := hpop
  have hgasRef : 60 + (EvmSpec.Memory.extend m.memory.val.length
      [(offset.val, 200)]).1 ≤ m.gas.val := by
    rw [← hmatch.2.2.1, ← hmatch.2.1, hoffsetVal]
    exact hgas
  obtain ⟨rounded, cost, gas', v, v1, pc, hroundedValue, hcostModel, hvval, hv1val,
    hpcVal, hgas'v, href⟩ := PicoEvm.F1600Reference.step_f1600_success
      m permuted word m₁ offset hrun hpc hop hpop' hdest (by rwa [hoffsetVal])
      hcurrent hgasRef (by simpa [m₁] using hpcNext)
  have hroundedValue' : rounded.val =
      EvmSpec.Memory.ceil32 ((decodeWord word).toNat + 200) := by
    rwa [hoffsetVal] at hroundedValue
  have hcostModel' : cost.val = 60 +
      (EvmSpec.Memory.extend s.memory.size [((decodeWord word).toNat, 200)]).1 := by
    rw [hcostModel, ← hmatch.2.2.1, hoffsetVal]
  have hmodel := f1600_model_after s pre word hbyte hfork hst hgas
  let base := (pre.map decodeWord).toArray
  let costModel := (EvmSpec.Memory.extend s.memory.size
    [((decodeWord word).toNat, 200)]).1
  let newSize := (EvmSpec.Memory.extend s.memory.size
    [((decodeWord word).toNat, 200)]).2
  let s₁ := { s with stack := base }
  let s₂ := { s₁ with gas := s.gas - (60 + costModel), memory := { s.memory with size := newSize } }
  let m' : MemoryMachine := { machine := { m₁ with pc := pc, status := .Running }, memory := v1, gas := gas' }
  let s' : EvmSpec.State := { s₂ with memory := s₂.memory.write (decodeWord word).toNat (hostBytes permuted), pc := s₂.pc + 1 }
  have hmodel' : EvmSpec.step s = .ok (.running, s') := by
    simpa [s', s₂, s₁, base, costModel, newSize, EvmSpec.Memory.read, hhost] using hmodel
  have href' : evm_ref.step_f1600 m permuted = ok (.Running, m') := by
    simpa [m', m₁] using href
  have hceil : (decodeWord word).toNat + 200 ≤ rounded.val := by
    rw [hroundedValue']
    simp [EvmSpec.Memory.ceil32, EvmSpec.ceilWords]
    omega
  have hsize : newSize = v1.val.length := by
    rw [hv1val, PicoEvm.F1600Memory.writeFrom_length]
    rw [memoryGrow_length _ _ _ hvval]
    dsimp [newSize]
    rw [memoryExtend_size _ _ _ hroundedValue']
    rw [hmatch.2.2.1]
  have hvbound : (decodeWord word).toNat + 200 ≤ v.val.length := by
    rw [memoryGrow_length _ _ _ hvval]
    omega
  refine ⟨m', s', hmodel', href', ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change s'.pc = pc.val
      simp [s', s₂, s₁, m₁, hmatch.1.1, hpcVal]
    · simp [s', s₂, s₁, m', m₁, hmatch.1.2.1]
    · change s'.stack.toList = m'.machine.stack.val.map decodeWord
      simp [s', s₂, s₁, m', m₁, base, hstk]
  · dsimp [s', s₂]
    change s.gas - (60 + costModel) = gas'.val
    rw [hgas'v, hcostModel', hmatch.2.1]
  · simpa [s', m', s₂, memoryWrite_size] using hsize
  · dsimp [s', s₂, newSize]
    rw [memoryWrite_size]
    apply PicoEvm.F1600Memory.memoryWrite_data_size_le
    · change s.memory.data.size ≤ newSize
      have hle := hmatch.2.2.2.1
      have hnew : s.memory.size ≤ newSize := by
        dsimp [newSize]
        rw [memoryExtend_size _ _ _ hroundedValue']
        exact Nat.le_max_right _ _
      omega
    · rw [hostBytes_size]
      have hnew : rounded.val ≤ newSize := by
        dsimp [newSize]
        rw [memoryExtend_size _ _ _ hroundedValue']
        exact Nat.le_max_left _ _
      exact hceil.trans hnew
  · intro i hi
    dsimp [s', s₂, newSize] at hi ⊢
    rw [memoryWrite_size] at hi
    change i < newSize at hi
    have hiRef : i < v1.val.length := by rwa [← hsize]
    have hvbound' : offset.val + 200 ≤ v.val.length := by rwa [hoffsetVal]
    rw [← hoffsetVal]
    rw [hv1val, PicoEvm.F1600Memory.memoryWrite_getD,
      PicoEvm.F1600Memory.writeFrom_getD _ _ _ _ hvbound']
    by_cases hwrite : offset.val ≤ i ∧ i < offset.val + 200
    · simp only [hostBytes_size, ite_eq_left hwrite]
      apply hostBytes_getD
      omega
    · simp only [hostBytes_size, ite_eq_right hwrite]
      have hiMax : i < max rounded.val m.memory.val.length := by
        rw [← memoryGrow_length _ _ _ hvval]
        rwa [hv1val, PicoEvm.F1600Memory.writeFrom_length] at hiRef
      simpa [s₂, s₁] using memoryGrow_match m s rounded.val v.val i hmatch hvval hiMax

theorem step_f1600_underflow (m : MemoryMachine) (permuted : Array U8 200#usize)
    (hrun : m.machine.status = .Running)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hs : m.machine.stack.val = []) :
    evm_ref.step_f1600 m permuted = ok (.Underflow,
      { m with machine := { m.machine with status := .Underflow }, gas := 0#u64 }) := by
  have hp : evm_ref.pop m.machine = ok (.Err .Underflow, m.machine) := by
    simp [evm_ref.pop, alloc.vec.Vec.pop, rust_primitives.sequence.seq_len, hs,
      core.option.Option.ok_or]
  have hcode := PicoEvm.StopRefinement.vec_index_ok m.machine.code m.machine.pc hpc
  simp [evm_ref.step_f1600, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    hcode, hop, hp, evm_ref.memory_fail]

theorem step_f1600_out_of_gas (m : MemoryMachine) (permuted : Array U8 200#usize)
    (word : Array U8 32#usize) (m1 : Machine) (offset : Usize)
    (hrun : m.machine.status = .Running)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hpop : evm_ref.pop m.machine = ok (.Ok word, m1))
    (hdest : evm_ref.dest_index word = ok (.Some offset))
    (hoffset : offset.val + 200 ≤ 8192) (hcurrent : m.memory.val.length ≤ 8192)
    (hgas : m.gas.val < 60 + (EvmSpec.Memory.extend m.memory.val.length
      [(offset.val, 200)]).1) :
    evm_ref.step_f1600 m permuted = ok (.OutOfGas,
      { m with machine := { m1 with status := .OutOfGas }, gas := 0#u64 }) := by
  obtain ⟨current, hcurrentLen, hcurrentVal⟩ := PicoEvm.StopRefinement.vec_len_ok m.memory
  have hcurrentEq : Slice.len m.memory = current := by
    apply UScalar.eq_of_val_eq
    exact (Slice.len_val m.memory).trans hcurrentVal.symm
  rw [← hcurrentVal] at hcurrent
  obtain ⟨rounded, cost, _, hcostModel, hfailure, _⟩ :=
    PicoEvm.F1600Reference.f1600_prepare_eq offset current m.gas hoffset hcurrent
  rw [hcurrentVal] at hcostModel
  have hlt : m.gas.val < cost.val := by rwa [hcostModel]
  have hprepare := hfailure hlt
  have hcode := PicoEvm.StopRefinement.vec_index_ok m.machine.code m.machine.pc hpc
  simp [evm_ref.step_f1600, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    hcode, hop, hpop, hdest, hcurrentEq, hprepare, evm_ref.memory_fail]

theorem f1600_underflow_agreement (m : MemoryMachine) (s : EvmSpec.State)
    (permuted : Array U8 200#usize) (hrun : m.machine.status = .Running)
    (hfork : s.fork.isAtLeast .HEGOTA = true)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hmatch : MemoryFrameMatch m s) (hs : m.machine.stack.val = []) :
    EvmSpec.step s = .error .stackUnderflow ∧
      evm_ref.step_f1600 m permuted = ok (.Underflow,
        { m with machine := { m.machine with status := .Underflow }, gas := 0#u64 }) := by
  have hbyte : s.code.getD s.pc 0 = 0x21 := by
    rw [fetched_opcode m s hmatch.1 hpc, hop]
    rfl
  have hsModel : s.stack = #[] := by
    apply _root_.Array.toList_inj.mp
    simp [hmatch.1.2.2, hs]
  have hpopError : s.pop = .error .stackUnderflow := by
    simp [EvmSpec.State.pop, hsModel]
    change Except.error _ = Except.error _
    rfl
  have hmodel : EvmSpec.step s = .error .stackUnderflow := by
    unfold EvmSpec.step
    simp [hbyte, hfork, EvmSpec.wordOpAvailable, EvmSpec.stepKeccakF1600,
      hpopError, Except.bind, Bind.bind]
  exact ⟨hmodel, step_f1600_underflow m permuted hrun hpc hop hs⟩

theorem f1600_out_of_gas_agreement (m : MemoryMachine) (s : EvmSpec.State)
    (permuted : Array U8 200#usize) (pre : List PicoEvm.AddReference.WordBytes)
    (word : PicoEvm.AddReference.WordBytes) (hrun : m.machine.status = .Running)
    (hfork : s.fork.isAtLeast .HEGOTA = true)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hmatch : MemoryFrameMatch m s) (hs : m.machine.stack.val = pre ++ [word])
    (hoffset : (decodeWord word).toNat + 200 ≤ 8192)
    (hcurrent : m.memory.val.length ≤ 8192)
    (hgas : s.gas < 60 + (EvmSpec.Memory.extend s.memory.size
      [((decodeWord word).toNat, 200)]).1) :
    ∃ m', EvmSpec.step s = .error .outOfGas ∧
      evm_ref.step_f1600 m permuted = ok (.OutOfGas, m') ∧
      m'.machine.status = .OutOfGas ∧ m'.gas = 0#u64 := by
  have hbyte : s.code.getD s.pc 0 = 0x21 := by
    rw [fetched_opcode m s hmatch.1 hpc, hop]
    rfl
  have hst : s.stack = (pre.map decodeWord).toArray.push (decodeWord word) := by
    apply _root_.Array.toList_inj.mp
    simp [hmatch.1.2.2, hs]
  obtain ⟨offset, hdest, hoffsetVal⟩ : ∃ offset : Usize,
      evm_ref.dest_index word = ok (.Some offset) ∧
        offset.val = (decodeWord word).toNat := by
    rcases target_decode_value word with h | h
    · exact h
    · have hlt : (decodeWord word).toNat < 2^32 := by omega
      omega
  obtain ⟨stk, hstk, hpop⟩ := PicoEvm.StopRefinement.pop_last m.machine pre word hs
  let m₁ : Machine := { m.machine with stack := stk }
  have hpop' : evm_ref.pop m.machine = ok (.Ok word, m₁) := hpop
  have hgasRef : m.gas.val < 60 + (EvmSpec.Memory.extend m.memory.val.length
      [(offset.val, 200)]).1 := by
    rw [← hmatch.2.2.1, ← hmatch.2.1, hoffsetVal]
    exact hgas
  let m' : MemoryMachine :=
    { m with machine := { m₁ with status := .OutOfGas }, gas := 0#u64 }
  have href : evm_ref.step_f1600 m permuted = ok (.OutOfGas, m') := by
    simpa [m', m₁] using step_f1600_out_of_gas m permuted word m₁ offset hrun hpc hop
      hpop' hdest (by rwa [hoffsetVal]) hcurrent hgasRef
  let base := (pre.map decodeWord).toArray
  let s₁ := { s with stack := base }
  have hpopModel : s.pop = .ok (decodeWord word, s₁) := by
    simp [EvmSpec.State.pop, s₁, base, hst, Pure.pure, Except.pure]
  let cost := (EvmSpec.Memory.extend s.memory.size [((decodeWord word).toNat, 200)]).1
  have hchargeOnly : EvmSpec.State.charge s₁ (60 + cost) = .error .outOfGas := by
    simp [EvmSpec.State.charge, s₁, cost, hgas]
    change Except.error _ = Except.error _
    rfl
  have hchargeError : s₁.chargeMemory EvmSpec.Gas.keccakF1600
      [((decodeWord word).toNat, 200)] = .error .outOfGas := by
    simp [EvmSpec.State.chargeMemory, EvmSpec.Gas.keccakF1600, s₁, cost, hchargeOnly,
      Except.bind, Bind.bind]
  have hmodel : EvmSpec.step s = .error .outOfGas := by
    unfold EvmSpec.step
    simp [hbyte, hfork, EvmSpec.wordOpAvailable, EvmSpec.stepKeccakF1600,
      hpopModel, hchargeError, Except.bind, Bind.bind]
  exact ⟨m', hmodel, href, rfl, rfl⟩

end PicoEvm.F1600Agreement
