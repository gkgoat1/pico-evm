import EvmRef.Verification.ThumbF1600
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.F1600Agreement

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)
open PicoEvm.ThumbF1600
open PicoEvm.ThumbF1600Handler

namespace PicoEvm.ThumbF1600HandlerAgreement

abbrev Memory := ThumbByteLoop.Memory

theorem exitReads (mem : Memory) (popped : ThumbPop.Outcome) (stored expanded after : Memory)
    (readable : Word → Bool)
    (base height : Word) (heightAddr scratch memoryBase cap len : Nat)
    (low : Word) (rounded : Nat) (page : Nat → Nat → Word) (permuted : Array U8 200#usize)
    (hpopDef : popped = ThumbPop.popWordStore mem base height heightAddr scratch)
    (hne : height ≠ 0)
    (hstored : stored = ThumbMemory.storeWord popped.mem (scratch + 224) low)
    (hexpandDef : expanded = (mexpand stored memoryBase cap len low.toNat 200 page).mem)
    (_hexpand : (mexpand stored memoryBase cap len low.toNat 200 page).status = 0)
    (hcap : rounded ≤ cap) (hround : rounded = EvmSpec.Memory.ceil32 (low.toNat + 200))
    (hoffset : low.toNat + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hhost : HostWrite expanded after memoryBase low.toNat permuted)
    (addrs : List Word) (hsurv : ∀ a ∈ addrs,
      ReadSurvives a.toNat [(scratch, 32), (heightAddr, 4)] ∧
      ReadSurvives a.toNat [(scratch + 224, 4)] ∧
      ReadSurvives a.toNat [(memoryBase + len, rounded - len)] ∧
      ReadSurvives a.toNat [(memoryBase + low.toNat, 200)]) :
    ∀ a ∈ addrs, ThumbMemory.wordView after readable a = ThumbMemory.wordView mem readable a := by
  intro a ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsurv a ha
  exact bodyReads mem popped stored expanded after readable a base height heightAddr scratch
    memoryBase cap len low rounded page permuted hpopDef hne hstored hexpandDef _hexpand
    hcap hround hoffset hlen hhost hs1 hs2 hs3 hs4


theorem f1600_handler_agreement (m : evm_ref.MemoryMachine) (s : EvmSpec.State)
    (permuted : Array U8 200#usize) (pre : List PicoEvm.AddReference.WordBytes)
    (word : PicoEvm.AddReference.WordBytes) (mem : Memory) (readable : Word → Bool)
    (frame scratch baseWord height : Word) (popped : ThumbPop.Outcome)
    (memoryBase cap len : Nat) (page : Nat → Nat → Word) (after : Memory)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hrun : m.machine.status = .Running) (hfork : s.fork.isAtLeast .HEGOTA = true)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hmatch : PicoEvm.F1600Agreement.MemoryFrameMatch m s)
    (hs : m.machine.stack.val = pre ++ [word])
    (hoffset : (PicoEvm.Guillotine.decodeWord word).toNat + 200 ≤ 8192)
    (hcurrent : m.memory.val.length ≤ 8192)
    (hgas : 60 + (EvmSpec.Memory.extend s.memory.size
      [((PicoEvm.Guillotine.decodeWord word).toNat, 200)]).1 ≤ s.gas)
    (hhostPerm : PicoEvm.F1600Memory.hostBytes permuted = EvmSpec.Keccak.permuteBytes
      (s.memory.read (PicoEvm.Guillotine.decodeWord word).toNat 200))
    (hpcNext : m.machine.pc.val + 1 ≤ Usize.max)
    (hpopDef : popped = ThumbPop.popWordStore mem baseWord height
      (frame + 36).toNat scratch.toNat)
    (hh : height.toNat = pre.length + 1)
    (hfitAddr : baseWord.toNat + 32 * height.toNat < 2^32)
    (hlenBytes : m.memory.val.length = len)
    (hcap : EvmSpec.Memory.ceil32
      ((PicoEvm.ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat + 200) ≤ cap)
    (hsFrame : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hbFrame : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some baseWord)
    (haHeight : aligned (frame + 36)) (hrHeight : readable (frame + 36) = true)
    (hpopLayout : PicoEvm.ThumbF1600.PopLayout baseWord.toNat height (frame + 36).toNat
      scratch.toNat memoryBase m.memory.val.length)
    (hscratchFrame : PicoEvm.ThumbF1600.Disjoint scratch.toNat 32 (frame + 48).toNat 4)
    (hheightFrame : PicoEvm.ThumbF1600.Disjoint (frame + 36).toNat 4 (frame + 48).toNat 4)
    (hmatchStack : ThumbPush.StackMatch mem baseWord.toNat (pre ++ [word]))
    (hmemBytes : PicoEvm.ThumbF1600.BytesMatch mem memoryBase m.memory.val)
    (hlayout : PicoEvm.ThumbF1600.BodyLayout baseWord.toNat memoryBase len scratch.toNat
      (PicoEvm.ThumbJump.fitU32 popped.mem scratch.toNat).2 pre m.memory.val.length)
    (hhost : PicoEvm.ThumbF1600.HostWrite
      (PicoEvm.ThumbF1600.expandedBody popped scratch.toNat memoryBase cap len page).mem after
      memoryBase (PicoEvm.ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat permuted)
    (ha : aligned sp)
    (hreadSp : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hreadLit : ThumbMemory.wordView mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hreadSlot : ThumbMemory.wordView mem readable slot = some target)
    (htag : target.getLsbD 0 = true)
    (hsurv : ∀ a ∈ ([sp + 4, succLiteral, slot] : List Word),
      PicoEvm.ThumbF1600Handler.ReadSurvives a.toNat
        [(scratch.toNat, 32), ((frame + 36).toNat, 4)] ∧
      PicoEvm.ThumbF1600Handler.ReadSurvives a.toNat [(scratch.toNat + 224, 4)] ∧
      PicoEvm.ThumbF1600Handler.ReadSurvives a.toNat [(memoryBase + len,
        EvmSpec.Memory.ceil32 ((PicoEvm.ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat + 200) - len)] ∧
      PicoEvm.ThumbF1600Handler.ReadSurvives a.toNat [(memoryBase +
        (PicoEvm.ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat, 200)]) :
    ∃ m' s' exit outcome, EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step_f1600 m permuted = ok (.Running, m') ∧
      PicoEvm.F1600Agreement.MemoryFrameMatch m' s' ∧
      handler mem readable frame memoryBase cap len page after 0 cpu sp succLiteral haltLiteral =
        some (outcome, exit) ∧
      outcome.status = 0 ∧ outcome.mem = after ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨offset, hdest, hoffsetVal⟩ : ∃ offset : Usize,
      evm_ref.dest_index word = ok (.Some offset) ∧
        offset.val = (PicoEvm.Guillotine.decodeWord word).toNat := by
    rcases PicoEvm.Guillotine.target_decode_value word with h | h
    · exact h
    · have hlt : (PicoEvm.Guillotine.decodeWord word).toNat < 2^32 := by omega
      omega
  have hoffsetVal' : offset.val + 200 ≤ 8192 := by rw [← hoffsetVal] at hoffset; exact hoffset
  have hgasRef : 60 + (EvmSpec.Memory.extend m.memory.val.length
      [(offset.val, 200)]).1 ≤ m.gas.val := by
    rw [← hmatch.2.2.1, ← hmatch.2.1, hoffsetVal]
    exact hgas
  obtain ⟨m's, s', hstepS, hstepR, hmatch'⟩ := PicoEvm.F1600Agreement.f1600_agreement
    m s permuted pre word hrun hfork hpc hop hmatch hs hoffset hcurrent hgas hhostPerm hpcNext
  have hcurrent' : m.memory.val.length ≤ 8192 := hcurrent
  have hlen' : len ≤ 8192 := by rw [← hlenBytes]; exact hcurrent'
  obtain ⟨hstatus, hheightPop, hstackPop, hwordPop, hmemPop⟩ :=
    PicoEvm.ThumbF1600.popWordStore_success mem baseWord height (frame + 36).toNat
      scratch.toNat memoryBase m.memory.val.length pre word hh hfitAddr hpopLayout hmatchStack
  rw [← hpopDef] at hstatus hheightPop hstackPop hwordPop hmemPop
  obtain ⟨hlowFit, hlowVal⟩ := PicoEvm.ThumbF1600.fitU32_of_dest popped.mem scratch.toNat word
    offset hwordPop hdest
  have hoffsetL : (ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat + 200 ≤ 8192 := by
    rw [hlowVal]; exact hoffsetVal'
  obtain ⟨m''t, outcome, hstepR2, hbody, hz, hmemEq1, hlenEq, hheightEq, hstackEq, hbytesEq,
      hoffsetEq⟩ := PicoEvm.ThumbF1600.body_agrees
    m permuted word offset mem readable frame scratch baseWord height popped hpopDef
    memoryBase cap len pre page after hrun hpc hop hdest hs hh hfitAddr hoffsetVal' hlen'
    hlenBytes (by rw [← hlowVal]; exact hcap) hgasRef hpcNext hsFrame hhFrame hbFrame haHeight hrHeight hpopLayout
    hscratchFrame hheightFrame hmatchStack hmemBytes hlayout hhost
  have hne : height ≠ 0 := by
    intro hz
    rw [hz] at hh
    change 0 = pre.length + 1 at hh
    omega
  have hstored : ThumbMemory.storeWord popped.mem (scratch.toNat + 224)
      (ThumbJump.fitU32 popped.mem scratch.toNat).2 =
      ThumbMemory.storeWord popped.mem (scratch.toNat + 224)
      (ThumbJump.fitU32 popped.mem scratch.toNat).2 := rfl
  let stored : Memory := ThumbMemory.storeWord popped.mem (scratch.toNat + 224)
    (ThumbJump.fitU32 popped.mem scratch.toNat).2
  let expanded : Memory :=
    (PicoEvm.ThumbF1600.mexpand stored memoryBase cap len
      (ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat 200 page).mem
  have hexpandDef : expanded =
      (PicoEvm.ThumbF1600.mexpand stored memoryBase cap len
        (ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat 200 page).mem := rfl
  obtain ⟨h0, _, _⟩ := PicoEvm.ThumbF1600.mexpand_resident stored memoryBase cap len
    (ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat page hoffsetL hlen' hcap
  have hexits : ∀ a ∈ ([sp + 4, succLiteral, slot] : List Word),
      ThumbMemory.wordView after readable a = ThumbMemory.wordView mem readable a :=
    exitReads mem popped stored expanded after readable
      baseWord height (frame + 36).toNat scratch.toNat memoryBase cap len
      (ThumbJump.fitU32 popped.mem scratch.toNat).2
      (EvmSpec.Memory.ceil32 ((ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat + 200))
      page permuted hpopDef hne hstored hexpandDef h0 hcap rfl hoffsetL hlen' hhost
      [sp + 4, succLiteral, slot] hsurv
  have hexitSp := hexits (sp + 4) (by simp)
  have hexitLit := hexits succLiteral (by simp)
  have hexitSlot := hexits slot (by simp)
  have hs' : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR := by
    rw [hmemEq1]
    exact hexitSp.trans hreadSp
  have hlit' : ThumbMemory.wordView outcome.mem readable succLiteral = some slot := by
    rw [hmemEq1]
    exact hexitLit.trans hreadLit
  have ht' : ThumbMemory.wordView outcome.mem readable slot = some target := by
    rw [hmemEq1]
    exact hexitSlot.trans hreadSlot
  obtain ⟨exit, hstepE, hhandler, hexitEq⟩ := PicoEvm.ThumbF1600.handler_success
    m permuted mem readable frame memoryBase cap len page after outcome m's cpu sp succLiteral
    haltLiteral savedLR slot target hstepR hbody hz ha hs' hlit' hslot ht' htag
  exact ⟨m's, s', exit, outcome, hstepS, hstepR, hmatch'.1, hhandler, hz, hmemEq1, hexitEq⟩

end PicoEvm.ThumbF1600HandlerAgreement
