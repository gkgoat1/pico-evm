import EvmRef.Verification.ThumbJumpStack

namespace PicoEvm.ThreadImage

/-- Instruction starts used by `materialize`. A truncated PUSH contributes
its own handler word, then ends the walk. This models the offsets, not the
runtime's pointer writes or scratch budget. -/
def walk (bs : List UInt8) (pc : Nat) : List (Nat × UInt8) :=
  match bs with
  | [] => []
  | op :: tail =>
    let n := EvmSpec.Bytecode.immediateSize op
    (pc, op) :: walk (tail.drop n) (pc + 1 + n)
termination_by bs.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

private theorem scan_skip (bs : List UInt8) (pc k : Nat) :
    EvmSpec.Bytecode.scan bs pc k = EvmSpec.Bytecode.scan (bs.drop k) (pc + k) 0 := by
  induction k generalizing bs pc with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b tail =>
      simp only [EvmSpec.Bytecode.scan, List.drop_succ_cons]
      rw [ih, show pc + 1 + k = pc + (k + 1) by omega]

/-- The threaded walk and the EVM model agree which JUMPDEST bytes are
instructions rather than PUSH immediate data. -/
theorem walk_jumpdests (bs : List UInt8) (pc : Nat) :
    ((walk bs pc).filterMap fun (p, op) => if op.toNat = 91 then some p else none) =
      EvmSpec.Bytecode.scan bs pc 0 := by
  cases bs with
  | nil => rw [walk]; rfl
  | cons op tail =>
    rw [walk, List.filterMap_cons, EvmSpec.Bytecode.scan]
    by_cases h : op.toNat = 91
    · have hn : EvmSpec.Bytecode.immediateSize op = 0 := by simp [EvmSpec.Bytecode.immediateSize, h]
      simp only [h, ite_true, hn, List.drop_zero, Nat.add_zero]
      rw [walk_jumpdests tail (pc + 1)]
    · simp only [h, ite_false]
      rw [walk_jumpdests, scan_skip tail (pc + 1)]
termination_by bs.length
decreasing_by all_goals simp only [List.length_cons, List.length_drop]; omega

example : (walk [0x5f, 0x60, 0x5b, 0x5b, 0x61] 0).map Prod.fst = [0, 1, 3, 4] := by
  simp [walk, EvmSpec.Bytecode.immediateSize]

/-- A recorded instruction always names the original byte at its PC. -/
theorem walk_fetch (bs : List UInt8) (pc target : Nat) (op : UInt8)
    (h : (target, op) ∈ walk bs pc) : ∃ j, target = pc + j ∧ bs[j]? = some op := by
  match bs with
  | [] => simp [walk] at h
  | b :: tail =>
    rw [walk, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact ⟨0, by simp, rfl⟩
    · let n := EvmSpec.Bytecode.immediateSize b
      obtain ⟨j, hp, hb⟩ := walk_fetch (tail.drop n) (pc + 1 + n) target op h
      rw [List.getElem?_drop] at hb
      exact ⟨n + j + 1, by omega, hb⟩
termination_by bs.length
decreasing_by simp only [List.length_cons, List.length_drop]; omega

/-- The projected dense map is zero at each non-instruction offset. An
instruction offset holds the address of its corresponding stream word. -/
def mapWord (starts : List (Nat × UInt8)) (stream : BitVec 32) (pc : Nat) : BitVec 32 :=
  ((starts.findIdx? fun x => x.1 == pc).map fun i => stream + BitVec.ofNat 32 (4 * i)).getD 0

theorem mapWord_gap (starts : List (Nat × UInt8)) (stream : BitVec 32) (pc : Nat)
    (h : ∀ op, (pc, op) ∉ starts) : mapWord starts stream pc = 0 := by
  have hn : (starts.findIdx? fun x => x.1 == pc) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    rintro ⟨p, op⟩ hm
    have hn : p ≠ pc := fun he => h op (he ▸ hm)
    exact Bool.eq_false_iff.mpr (fun he => hn (beq_iff_eq.mp he))
  simp [mapWord, hn]

/-- The runtime places the dense map directly after the stream. -/
def mapBase (stream : BitVec 32) (n : Nat) : BitVec 32 :=
  stream + BitVec.ofNat 32 (4 * n)

/-- In a fitting image the address of each word is its natural byte offset.
No word in either region wraps, even if the exclusive end is `2^32`. -/
theorem image_addresses (stream : BitVec 32) (n size : Nat)
    (hfit : stream.toNat + 4 * (n + size) ≤ 2^32) (hsize : 0 < size) :
    (mapBase stream n).toNat = stream.toNat + 4 * n ∧
    (∀ i < n, (stream + BitVec.ofNat 32 (4 * i)).toNat = stream.toNat + 4 * i) ∧
    (∀ pc : BitVec 32, pc.toNat < size →
      (mapBase stream n + (pc <<< 2)).toNat = stream.toNat + 4 * (n + pc.toNat)) := by
  have ha (i : Nat) (hi : i < n + size) :
      (stream + BitVec.ofNat 32 (4 * i)).toNat = stream.toNat + 4 * i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 4 * i < 2^32 by omega),
      Nat.mod_eq_of_lt (show stream.toNat + 4 * i < 2^32 by omega)]
  have hm : (mapBase stream n).toNat = stream.toNat + 4 * n := ha n (by omega)
  refine ⟨hm, fun i hi => ha i (by omega), ?_⟩
  intro pc hp
  rw [ThumbJump.jumpMap_address _ _ (by rw [hm]; omega), hm]
  omega

/-- Memory realizes the projected stream and map for one bytecode image.
This is a postcondition for a producer, not a proof of the unsafe Rust
writes or the AOT lookup. `handler` is the resolved Thumb table. -/
structure Matches (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (stream map : BitVec 32) (handler : UInt8 → BitVec 32) : Prop where
  mapRead : ∀ pc : BitVec 32, pc.toNat < code.size →
    ThumbMemory.wordView mem readable (map + (pc <<< 2)) =
      some (mapWord (walk code.toList 0) stream pc.toNat)
  streamRead : ∀ i p op, (walk code.toList 0)[i]? = some (p, op) →
    ThumbMemory.wordView mem readable (stream + BitVec.ofNat 32 (4 * i)) = some (handler op)
  streamNonzero : 0 < stream.toNat
  streamFits : stream.toNat + 4 * (walk code.toList 0).length ≤ 2^32

/-- The final words of the projected image, in stream-then-map order. -/
def imageWords (code : EvmSpec.Code) (stream : BitVec 32) (handler : UInt8 → BitVec 32) :
    List (BitVec 32) :=
  let starts := walk code.toList 0
  starts.map (fun x => handler x.2) ++ List.ofFn (n := code.size) (fun i => mapWord starts stream i.val)

/-- Install the projected final image. The zero-fill and scatter writes in
Rust are not modeled here, nor are the globals that publish the image. -/
def install (mem : ThumbByteLoop.Memory) (code : EvmSpec.Code) (stream : BitVec 32)
    (handler : UInt8 → BitVec 32) : ThumbByteLoop.Memory :=
  ThumbMemory.storeWords mem stream.toNat (imageWords code stream handler)

theorem install_outside (mem : ThumbByteLoop.Memory) (code : EvmSpec.Code) (stream : BitVec 32)
    (handler : UInt8 → BitVec 32) (addr : Nat)
    (h : addr < stream.toNat ∨ stream.toNat + 4 * ((walk code.toList 0).length + code.size) ≤ addr) :
    install mem code stream handler addr = mem addr := by
  apply ThumbMemory.storeWords_outside
  simpa only [imageWords, List.length_append, List.length_map, List.length_ofFn] using h

/-- The projected stores establish the consumer's image relation under
an aligned, non-wrapping layout and readable image allocation. -/
theorem install_matches (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (stream : BitVec 32) (handler : UInt8 → BitVec 32)
    (hsize : 0 < code.size) (hpos : 0 < stream.toNat) (ha : ThumbReturn.aligned stream)
    (hfit : stream.toNat + 4 * ((walk code.toList 0).length + code.size) ≤ 2^32)
    (hr : ∀ addr : BitVec 32, stream.toNat ≤ addr.toNat →
      addr.toNat < stream.toNat + 4 * ((walk code.toList 0).length + code.size) → readable addr = true) :
    Matches (install mem code stream handler) readable code stream
      (mapBase stream (walk code.toList 0).length) handler := by
  let starts := walk code.toList 0
  obtain ⟨_, hstream, hmap⟩ := image_addresses stream starts.length code.size hfit hsize
  have readAt (addr : BitVec 32) (i : Nat) (v : BitVec 32) (hi : i < starts.length + code.size)
      (haddr : addr.toNat = stream.toNat + 4 * i) (hw : (imageWords code stream handler)[i]? = some v) :
      ThumbMemory.wordView (install mem code stream handler) readable addr = some v := by
    have halign : ThumbReturn.aligned addr := by
      change addr.toNat % 4 = 0
      change stream.toNat % 4 = 0 at ha
      omega
    unfold ThumbMemory.wordView install
    have hlt : addr.toNat < stream.toNat + 4 * ((walk code.toList 0).length + code.size) := by
      change i < (walk code.toList 0).length + code.size at hi
      omega
    rw [ite_eq_left ⟨halign, hr addr (by omega) hlt⟩, haddr, ThumbMemory.load_storeWords _ _ _ _ _ hw]
  refine ⟨?_, ?_, hpos, by omega⟩
  · intro pc hp
    apply readAt _ (starts.length + pc.toNat) _ (by omega) (hmap pc hp)
    unfold imageWords
    rw [List.getElem?_append_right (by simp : (starts.map (fun x => handler x.2)).length ≤ starts.length + pc.toNat)]
    simp [starts, hp]
  · intro i p op hw
    have hi : i < starts.length := (List.getElem?_eq_some_iff.mp hw).1
    apply readAt _ i _ (by omega) (hstream i hi)
    unfold imageWords
    rw [List.getElem?_append_left (by simpa : i < (starts.map (fun x => handler x.2)).length),
      List.getElem?_map, hw]
    rfl

/-- A contiguous installed image survives updates that leave its byte interval
unchanged. The readable region is the same before and after the updates. -/
theorem matches_preserved (before after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (stream : BitVec 32) (handler : UInt8 → BitVec 32)
    (hsize : 0 < code.size)
    (hfit : stream.toNat + 4 * ((walk code.toList 0).length + code.size) ≤ 2^32)
    (hi : Matches before readable code stream (mapBase stream (walk code.toList 0).length) handler)
    (hbytes : ∀ addr, stream.toNat ≤ addr →
      addr < stream.toNat + 4 * ((walk code.toList 0).length + code.size) → after addr = before addr) :
    Matches after readable code stream (mapBase stream (walk code.toList 0).length) handler := by
  let n := (walk code.toList 0).length
  obtain ⟨_, hstream, hmap⟩ := image_addresses stream n code.size hfit hsize
  have keep (addr : BitVec 32) (i : Nat) (hidx : i < n + code.size)
      (haddr : addr.toNat = stream.toNat + 4 * i) :
      ThumbMemory.wordView after readable addr = ThumbMemory.wordView before readable addr := by
    apply ThumbMemory.wordView_congr
    intro j hj
    change i < (walk code.toList 0).length + code.size at hidx
    exact hbytes _ (by omega) (by omega)
  refine ⟨?_, ?_, hi.streamNonzero, hi.streamFits⟩
  · intro pc hp
    rw [keep _ (n + pc.toNat) (by omega) (hmap pc hp)]
    exact hi.mapRead pc hp
  · intro i p op hw
    have hb : i < n := (List.getElem?_eq_some_iff.mp hw).1
    rw [keep _ i (by omega) (hstream i hb)]
    exact hi.streamRead i p op hw

/-- The image present before the ordered pops is still valid after a successful
validation if the image is disjoint from the operand, height and target writes. -/
theorem matches_after_validation (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (stream : BitVec 32) (handler : UInt8 → BitVec 32)
    (frame base height scratch next len bitmap target : BitVec 32) (popped : ThumbPop.Outcome)
    (hsize : 0 < code.size)
    (hImageFit : stream.toNat + 4 * ((walk code.toList 0).length + code.size) ≤ 2^32)
    (hi : Matches mem readable code stream (mapBase stream (walk code.toList 0).length) handler)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height (frame + 36).toNat scratch.toNat)
    (hsecond : height - 1 ≠ 0 →
      ThumbPop.PopStoreLayout base (height - 1) (frame + 36).toNat (scratch.toNat + 32))
    (hpop : popped = ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (hl : ThumbMemory.wordView popped.mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView popped.mem readable (frame + 40) = some bitmap)
    (ha : ThumbReturn.aligned (scratch + 224)) (hr : readable (scratch + 224) = true)
    (hne : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32) (hlen : len.toNat = code.size)
    (hbitmap : ThumbJump.BitmapMatch after bitmap.toNat code)
    (hvalid : ThumbJump.takeJumpFromFrame popped.mem readable frame scratch next = some ((0, target), after))
    (hsep : ∀ addr, stream.toNat ≤ addr →
      addr < stream.toNat + 4 * ((walk code.toList 0).length + code.size) →
      (addr < scratch.toNat ∨ scratch.toNat + 64 ≤ addr) ∧
      (addr < (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ addr) ∧
      (addr < scratch.toNat + 224 ∨ scratch.toNat + 228 ≤ addr)) :
    Matches after readable code stream (mapBase stream (walk code.toList 0).length) handler ∧
      target.toNat ∈ EvmSpec.Bytecode.validJumpdests code := by
  obtain ⟨_, hsave, hdest⟩ := ThumbJump.takeJumpFromFrame_valid popped.mem after readable frame scratch next
    len bitmap target code hs hl hb ha hr hne hfit hlen hbitmap hvalid
  refine ⟨matches_preserved mem after readable code stream handler hsize hImageFit hi ?_, hdest⟩
  intro addr hf ht
  obtain ⟨hc, hh, hv⟩ := hsep addr hf ht
  rw [hsave, ThumbMemory.storeWord_outside _ _ _ _ (by omega), hpop]
  exact ThumbPop.pop2Store_outside mem base height (frame + 36).toNat scratch.toNat addr hfirst hsecond hc hh

/-- Every model JUMPDEST has a nonzero map entry whose stream word is the
resolved JUMPDEST handler. The image relation supplies the memory reads. -/
theorem destination (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (stream map pc : BitVec 32) (handler : UInt8 → BitVec 32)
    (hi : Matches mem readable code stream map handler)
    (hv : pc.toNat ∈ EvmSpec.Bytecode.validJumpdests code) :
    ∃ entry : BitVec 32, entry ≠ 0 ∧
      ThumbMemory.wordView mem readable (map + (pc <<< 2)) = some entry ∧
      ThumbMemory.wordView mem readable entry = some (handler 0x5b) := by
  let starts := walk code.toList 0
  have hmem : (pc.toNat, 0x5b) ∈ starts := by
    have h : pc.toNat ∈ starts.filterMap (fun (p, op) => if op.toNat = 91 then some p else none) := by
      rw [walk_jumpdests]; exact hv
    obtain ⟨⟨p, op⟩, hm, he⟩ := List.mem_filterMap.mp h
    change (if op.toNat = 91 then some p else none) = some pc.toNat at he
    by_cases hop : op.toNat = 91
    · rw [ite_eq_left hop] at he
      have hp : p = pc.toNat := Option.some.inj he
      have ho : op = 0x5b := UInt8.toNat_inj.mp hop
      simpa [hp, ho] using hm
    · rw [ite_eq_right hop] at he
      contradiction
  let i := starts.findIdx (fun x => x.1 == pc.toNat)
  have hn : (starts.findIdx? fun x => x.1 == pc.toNat) = some i :=
    List.findIdx?_eq_some_of_exists ⟨(pc.toNat, 0x5b), hmem, by simp⟩
  obtain ⟨hb, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hn
  let op := starts[i].2
  have hx : starts[i]? = some (pc.toNat, op) := by
    rw [List.getElem?_eq_getElem hb]
    exact congrArg some (Prod.ext (beq_iff_eq.mp hp) rfl)
  obtain ⟨j, hj, hcode⟩ := walk_fetch code.toList 0 pc.toNat op (List.mem_of_getElem? hx)
  obtain ⟨k, hk, hdest⟩ := walk_fetch code.toList 0 pc.toNat 0x5b hmem
  have hie : j = k := by omega
  rw [hie, hdest] at hcode
  have ho : op = 0x5b := (Option.some.inj hcode).symm
  have hpc : pc.toNat < code.size := by
    have h := (List.getElem?_eq_some_iff.mp hdest).1
    simp only [Array.length_toList] at h
    omega
  let entry := stream + BitVec.ofNat 32 (4 * i)
  refine ⟨entry, ?_, ?_, ?_⟩
  · have hf := hi.streamFits
    have hpos := hi.streamNonzero
    change stream.toNat + 4 * starts.length ≤ 2^32 at hf
    have haddr : entry.toNat = stream.toNat + 4 * i := by
      simp only [entry, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 4 * i < 2^32 by omega),
        Nat.mod_eq_of_lt (show stream.toNat + 4 * i < 2^32 by omega)]
    intro hz
    rw [hz] at haddr
    change 0 = stream.toNat + 4 * i at haddr
    omega
  · have hr := hi.mapRead pc hpc
    change _ = some (mapWord starts stream pc.toNat) at hr
    simpa [mapWord, hn, entry] using hr
  · rw [ho] at hx
    exact hi.streamRead i pc.toNat 0x5b hx

/-- A readable word necessarily has an aligned address. -/
private theorem aligned_of_read (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (addr value : BitVec 32) (h : ThumbMemory.wordView mem readable addr = some value) :
    ThumbReturn.aligned addr := by
  by_contra hn
  unfold ThumbMemory.wordView at h
  rw [ite_eq_right (fun ha => hn ha.1)] at h
  contradiction

/-- From a taken, validated JUMPI to the NEXT tail, the image relation
supplies both reads and selects the JUMPDEST handler. This does not prove
that the runtime constructed the image or that DONE reaches this cutpoint. -/
theorem jumpi_next (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (handler : UInt8 → BitVec 32) (cpu : ThumbStop.State)
    (frame mapSlot next scratch target stream map : BitVec 32) (popped : ThumbPop.Outcome)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hstatus : popped.status = 0)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (htaken : ThumbJump.iszero popped.mem (scratch + 32).toNat 32 = 0)
    (hvalid : ThumbJump.takeJumpFromFrame popped.mem readable frame scratch next = some ((0, target), after))
    (hdest : target.toNat ∈ EvmSpec.Bytecode.validJumpdests code)
    (hi : Matches after readable code stream map handler)
    (hmap : ThumbMemory.wordView after readable mapSlot = some map) (hmapNonzero : map ≠ 0)
    (hsep : ∀ entry, ThumbMemory.wordView after readable (map + (target <<< 2)) = some entry →
      entry ≠ frame + 84)
    (ha : ThumbReturn.aligned (frame + 84)) (hr : readable (frame + 84) = true)
    (htag : (handler 0x5b).getLsbD 0 = true) :
    ∃ entry body, ThumbJump.jumpiOrderedWithMap mem readable frame mapSlot next = some ((0, entry), body) ∧
      let view := ThumbMemory.wordView body.mem readable
      view (frame + 84) = some target ∧
      ∃ t, ThumbDispatch.threadedTail target ⟨cpu, frame, entry, view⟩ = some t ∧
        t.cpu.pc = handler 0x5b &&& 0xfffffffe ∧ t.streamPC = entry + 4 ∧
        t.mem (frame + 84) = some (target + 1) := by
  obtain ⟨entry, hn, he, hw⟩ := destination after readable code stream map target handler hi hdest
  exact ⟨entry, ThumbJump.jumpiOrderedWithMap_next mem after readable cpu frame mapSlot next scratch
    target map entry (handler 0x5b) popped hpop hstatus hs htaken hvalid hmap hmapNonzero he hn
    (hsep entry he) ⟨aligned_of_read after readable entry (handler 0x5b) hw, ha⟩ hr hw htag⟩

/-- A matching post-validation bitmap supplies the destination membership
needed by the threaded image, without assuming it independently. -/
theorem jumpi_next_of_bitmap (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (handler : UInt8 → BitVec 32) (cpu : ThumbStop.State)
    (frame mapSlot next scratch target stream map len bitmap : BitVec 32) (popped : ThumbPop.Outcome)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hstatus : popped.status = 0)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (htaken : ThumbJump.iszero popped.mem (scratch + 32).toNat 32 = 0)
    (hvalid : ThumbJump.takeJumpFromFrame popped.mem readable frame scratch next = some ((0, target), after))
    (hl : ThumbMemory.wordView popped.mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView popped.mem readable (frame + 40) = some bitmap)
    (hSaveAligned : ThumbReturn.aligned (scratch + 224)) (hSaveReadable : readable (scratch + 224) = true)
    (hSaveSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32) (hlen : len.toNat = code.size)
    (hbitmap : ThumbJump.BitmapMatch after bitmap.toNat code)
    (hi : Matches after readable code stream map handler)
    (hmap : ThumbMemory.wordView after readable mapSlot = some map) (hmapNonzero : map ≠ 0)
    (hsep : ∀ entry, ThumbMemory.wordView after readable (map + (target <<< 2)) = some entry →
      entry ≠ frame + 84)
    (ha : ThumbReturn.aligned (frame + 84)) (hr : readable (frame + 84) = true)
    (htag : (handler 0x5b).getLsbD 0 = true) :
    ∃ entry body, ThumbJump.jumpiOrderedWithMap mem readable frame mapSlot next = some ((0, entry), body) ∧
      let view := ThumbMemory.wordView body.mem readable
      view (frame + 84) = some target ∧
      ∃ t, ThumbDispatch.threadedTail target ⟨cpu, frame, entry, view⟩ = some t ∧
        t.cpu.pc = handler 0x5b &&& 0xfffffffe ∧ t.streamPC = entry + 4 ∧
        t.mem (frame + 84) = some (target + 1) := by
  obtain ⟨_, _, hd⟩ := ThumbJump.takeJumpFromFrame_valid popped.mem after readable frame scratch next
    len bitmap target code hs hl hb hSaveAligned hSaveReadable hSaveSep hfit hlen hbitmap hvalid
  exact jumpi_next mem after readable code handler cpu frame mapSlot next scratch target stream map popped
    hpop hstatus hs htaken hvalid hd hi hmap hmapNonzero hsep ha hr htag

/-- A taken JUMPI with successful validation reaches the JUMPDEST handler
through DONE and nonpaged NEXT. The caller supplies a populated image and
resolved global addresses; the counter write must spare the stream word. -/
theorem jumpi_nonpaged_of_bitmap (mem after : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (handler : UInt8 → BitVec 32) (cpu : ThumbStop.State)
    (frame mapSlot next scratch target stream map len bitmap : BitVec 32) (popped : ThumbPop.Outcome)
    (sp succLiteral haltLiteral nextTag counter paged savedLR succSlot count : BitVec 32)
    (hpop : ThumbPop.pop2FromFrame mem readable frame = some popped) (hstatus : popped.status = 0)
    (hs : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch)
    (htaken : ThumbJump.iszero popped.mem (scratch + 32).toNat 32 = 0)
    (hvalid : ThumbJump.takeJumpFromFrame popped.mem readable frame scratch next = some ((0, target), after))
    (hl : ThumbMemory.wordView popped.mem readable (frame + 4) = some len)
    (hb : ThumbMemory.wordView popped.mem readable (frame + 40) = some bitmap)
    (hSaveAligned : ThumbReturn.aligned (scratch + 224)) (hSaveReadable : readable (scratch + 224) = true)
    (hSaveSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ scratch + 224)
    (hfit : scratch.toNat + 224 < 2^32) (hlen : len.toNat = code.size)
    (hbitmap : ThumbJump.BitmapMatch after bitmap.toNat code)
    (hi : Matches after readable code stream map handler)
    (hmap : ThumbMemory.wordView after readable mapSlot = some map) (hmapNonzero : map ≠ 0)
    (hsep : ∀ entry, ThumbMemory.wordView after readable (map + (target <<< 2)) = some entry →
      entry ≠ frame + 84 ∧ entry ≠ counter)
    (hcounterSep : ∀ a ∈ [paged, frame + 4, frame + 84], a ≠ counter)
    (ha : ThumbReturn.aligned (frame + 84)) (hr : readable (frame + 84) = true)
    (hsp : ThumbReturn.aligned sp) (hSlotAligned : ThumbReturn.aligned succSlot)
    (hCounterAligned : ThumbReturn.aligned counter)
    (hNextTag : nextTag.getLsbD 0 = true) (hHandlerTag : (handler 0x5b).getLsbD 0 = true)
    (hreads : let view := ThumbMemory.wordView (ThumbMemory.storeWord after (frame + 84).toNat target) readable
      view (sp + 4) = some savedLR ∧ view succLiteral = some succSlot ∧ view succSlot = some nextTag ∧
      view counter = some count ∧ view paged = some 0 ∧ view (frame + 4) = some len) :
    ∃ entry t, ThumbJump.resumeThreadedJumpi mem readable cpu frame mapSlot next sp
      succLiteral haltLiteral nextTag counter paged = some (sp + 8, .dispatch t) ∧
      t.cpu.pc = handler 0x5b &&& 0xfffffffe ∧ t.streamPC = entry + 4 ∧
      t.mem (frame + 84) = some (target + 1) ∧ t.mem counter = some (count + 1) := by
  obtain ⟨_, _, hd⟩ := ThumbJump.takeJumpFromFrame_valid popped.mem after readable frame scratch next
    len bitmap target code hs hl hb hSaveAligned hSaveReadable hSaveSep hfit hlen hbitmap hvalid
  have hbound : target.toNat < len.toNat := by
    by_contra hn
    have hz := JumpScan.lookup_out_of_bounds code target.toNat (by omega)
    simp only [JumpScan.table_agrees, hd, decide_true, Bool.true_eq_false] at hz
  obtain ⟨entry, hn, he, hw⟩ := destination after readable code stream map target handler hi hd
  obtain ⟨hFrameSep, hStreamSep⟩ := hsep entry he
  let body := {popped with mem := ThumbMemory.storeWord after (frame + 84).toNat target}
  have hbody : ThumbJump.jumpiOrderedWithMap mem readable frame mapSlot next = some ((0, entry), body) := by
    rw [ThumbJump.jumpiOrderedWithMap_taken mem readable frame mapSlot next scratch popped hpop hstatus hs htaken,
      ThumbJump.takeJumpWithMap_threaded popped.mem after readable frame mapSlot scratch next target map entry
        hmapNonzero hvalid hmap he, ite_eq_right hn]
    rfl
  obtain ⟨hLR, hLit, hNext, hCount, hPaged, hLen⟩ := hreads
  obtain ⟨c, _, hResume⟩ := ThumbJump.resumeThreadedJumpi_eq mem readable cpu frame mapSlot next sp
    succLiteral haltLiteral nextTag counter paged entry savedLR succSlot body hbody hsp hLR hLit
    hSlotAligned hNext hNextTag
  let view := ThumbMemory.wordView body.mem readable
  have hv : view = ThumbReturn.writeWord (ThumbMemory.wordView after readable) (frame + 84) target :=
    ThumbMemory.wordView_storeWord after readable (frame + 84) target ha hr
  have hPC : view (frame + 84) = some target := by rw [hv]; exact ite_eq_left rfl
  have hWord : view entry = some (handler 0x5b) := by rw [hv]; exact (ite_eq_right hFrameSep).trans hw
  let s : ThumbDispatch.ThreadState := ⟨c, frame, entry, view⟩
  let updated := {s with mem := ThumbReturn.writeWord view counter (count + 1)}
  have hCounterFrame : frame + 84 ≠ counter := hcounterSep _ (by simp)
  have hUpdatedPC : updated.mem (frame + 84) = some target := (ite_eq_right hCounterFrame).trans hPC
  have hUpdatedWord : updated.mem entry = some (handler 0x5b) := (ite_eq_right hStreamSep).trans hWord
  obtain ⟨t, hTail, hCpu, hStream, _, hMem, hKeep⟩ := ThumbDispatch.threadedTail_correct updated
    target (handler 0x5b) ⟨aligned_of_read after readable entry (handler 0x5b) hw, ha⟩
    hUpdatedWord hUpdatedPC hHandlerTag
  refine ⟨entry, t, ?_, hCpu, hStream, hMem, (hKeep _ hCounterFrame.symm).trans (ite_eq_left rfl)⟩
  rw [hResume, ThumbDispatch.nonpagedNext_eq counter paged count len target s hCounterAligned hCount
    hPaged hLen hPC hcounterSep, ite_eq_left hbound]
  change ((ThumbDispatch.threadedTail target updated).map ThumbDispatch.NextOutcome.dispatch).map _ = _
  rw [hTail]
  rfl

/-- From a live stack with a nonzero condition and a fitting JUMPDEST,
ordered JUMPI pops both operands and dispatches that destination through
DONE and nonpaged NEXT. The image and map pointer are entry invariants. -/
theorem jumpi_nonpaged_of_stack (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool)
    (code : EvmSpec.Code) (handler : UInt8 → BitVec 32) (cpu : ThumbStop.State)
    (frame mapSlot next stream : BitVec 32) (f : ThumbJump.JumpiFrame)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (sp succLiteral haltLiteral nextTag counter paged savedLR succSlot count : BitVec 32)
    (hf : f.Matches (ThumbMemory.wordView mem readable) frame)
    (hHeightAligned : ThumbReturn.aligned (frame + 36)) (hHeightRead : readable (frame + 36) = true)
    (hfit : f.scratch.toNat + 224 < 2^32) (hlen : f.len.toNat = code.size)
    (hSaveAligned : ThumbReturn.aligned (f.scratch + 224))
    (hSaveReadable : readable (f.scratch + 224) = true)
    (hSaveSep : ∀ addr ∈ [frame + 4, frame + 40, frame + 48], addr ≠ f.scratch + 224)
    (layout : ThumbJump.JumpiWriteLayout f.base f.height (frame + 36).toNat f.scratch.toNat
      f.bitmap.toNat f.len)
    (hFrameScratch : ∀ addr ∈ [frame + 4, frame + 28, frame + 36, frame + 40, frame + 48],
      addr.toNat + 4 ≤ f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr.toNat)
    (hbitmap : ThumbJump.BitmapMatch mem f.bitmap.toNat code)
    (hbits : ∀ i < code.size, f.bitmap.toNat + i / 8 < f.scratch.toNat ∨
      f.scratch.toNat + 64 ≤ f.bitmap.toNat + i / 8)
    (hh : f.height.toNat = pre.length + 2)
    (hStackFit : f.base.toNat + 32 * f.height.toNat < 2^32)
    (hStackSep : f.scratch.toNat + 64 ≤ f.base.toNat ∨
      f.base.toNat + 32 * f.height.toNat ≤ f.scratch.toNat)
    (hstack : ThumbPush.StackMatch mem f.base.toNat ((pre ++ [cond]) ++ [dest]))
    (hcond : cond.val.any (fun b => b.val != 0) = true)
    (hhigh : (dest.val.take 28).any (fun b => b.val != 0) = false)
    (hdest : (StopRefinement.targetLow dest).bv.toNat ∈ EvmSpec.Bytecode.validJumpdests code)
    (hsize : 0 < code.size)
    (hImageFit : stream.toNat + 4 * ((walk code.toList 0).length + code.size) ≤ 2^32)
    (hi : Matches mem readable code stream (mapBase stream (walk code.toList 0).length) handler)
    (hmap : ThumbMemory.wordView mem readable mapSlot = some (mapBase stream (walk code.toList 0).length))
    (hImageSep : ∀ addr,
      (stream.toNat ≤ addr ∧ addr < stream.toNat + 4 * ((walk code.toList 0).length + code.size) ∨
        mapSlot.toNat ≤ addr ∧ addr < mapSlot.toNat + 4) →
      (addr < f.scratch.toNat ∨ f.scratch.toNat + 64 ≤ addr) ∧
      (addr < (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ addr) ∧
      (addr < f.scratch.toNat + 224 ∨ f.scratch.toNat + 228 ≤ addr))
    (hStreamSep : ∀ i < (walk code.toList 0).length,
      let entry := stream + BitVec.ofNat 32 (4 * i)
      entry ≠ frame + 84 ∧ entry ≠ counter)
    (hcounterSep : ∀ a ∈ [paged, frame + 4, frame + 84], a ≠ counter)
    (ha : ThumbReturn.aligned (frame + 84)) (hr : readable (frame + 84) = true)
    (hsp : ThumbReturn.aligned sp) (hSlotAligned : ThumbReturn.aligned succSlot)
    (hCounterAligned : ThumbReturn.aligned counter)
    (hNextTag : nextTag.getLsbD 0 = true) (hHandlerTag : (handler 0x5b).getLsbD 0 = true)
    (hreads : let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
      let target := (StopRefinement.targetLow dest).bv
      let after := ThumbMemory.storeWord p.mem (f.scratch.toNat + 224) target
      let view := ThumbMemory.wordView (ThumbMemory.storeWord after (frame + 84).toNat target) readable
      view (sp + 4) = some savedLR ∧ view succLiteral = some succSlot ∧ view succSlot = some nextTag ∧
      view counter = some count ∧ view paged = some 0 ∧ view (frame + 4) = some f.len) :
    ∃ entry t, ThumbJump.resumeThreadedJumpi mem readable cpu frame mapSlot next sp
      succLiteral haltLiteral nextTag counter paged = some (sp + 8, .dispatch t) ∧
      t.cpu.pc = handler 0x5b &&& 0xfffffffe ∧ t.streamPC = entry + 4 ∧
      t.mem (frame + 84) = some ((StopRefinement.targetLow dest).bv + 1) ∧
      t.mem counter = some (count + 1) ∧
      (ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat).height.toNat = pre.length := by
  let n := (walk code.toList 0).length
  let map := mapBase stream n
  let p := ThumbPop.pop2Store mem f.base f.height (frame + 36).toNat f.scratch.toNat
  let target := (StopRefinement.targetLow dest).bv
  let after := ThumbMemory.storeWord p.mem (f.scratch.toNat + 224) target
  obtain ⟨hp, hz, hheight, hs, htaken, hv, hbm⟩ := ThumbJump.orderedPop_validates mem readable
    frame next f code pre cond dest hf hHeightAligned hHeightRead hfit hlen hSaveAligned hSaveReadable
    hSaveSep layout hFrameScratch hbitmap hbits hh hStackFit hStackSep hstack
    (by simpa using hcond) (by simpa using hhigh) hdest
  obtain ⟨_, _, hl, hb, _⟩ := ThumbJump.orderedPop_validationInputs mem readable frame f code hf
    hHeightAligned hHeightRead (by omega) hlen layout hFrameScratch hbitmap hbits
  have keep (addr : Nat) (h : (stream.toNat ≤ addr ∧
      addr < stream.toNat + 4 * (n + code.size) ∨ mapSlot.toNat ≤ addr ∧ addr < mapSlot.toNat + 4)) :
      after addr = mem addr := by
    obtain ⟨hc, hh, ht⟩ := hImageSep addr h
    exact (ThumbMemory.storeWord_outside p.mem _ target addr (by omega)).trans
      (ThumbPop.pop2Store_outside _ _ _ _ _ addr layout.first layout.second hc hh)
  have hi' := matches_preserved mem after readable code stream handler hsize hImageFit hi
    (fun addr hlo hup => keep addr (Or.inl ⟨hlo, hup⟩))
  have hm : ThumbMemory.wordView after readable mapSlot = some map :=
    (ThumbMemory.wordView_congr mem after readable mapSlot (fun j hj =>
      keep _ (Or.inr ⟨by omega, by omega⟩))).trans hmap
  have hmne : map ≠ 0 := by
    have hval := (image_addresses stream n code.size hImageFit hsize).1
    change map.toNat = stream.toNat + 4 * n at hval
    have hpos := hi.streamNonzero
    intro he
    rw [he] at hval
    change 0 = stream.toNat + 4 * n at hval
    omega
  have hEntrySep (entry : BitVec 32)
      (he : ThumbMemory.wordView after readable (map + (target <<< 2)) = some entry) :
      entry ≠ frame + 84 ∧ entry ≠ counter := by
    have hbound : target.toNat < code.size := by
      by_contra hn
      have h := JumpScan.lookup_out_of_bounds code target.toNat (Nat.le_of_not_gt hn)
      rw [JumpScan.table_agrees, decide_eq_true hdest] at h
      contradiction
    have hw := (hi'.mapRead target hbound).symm.trans he
    unfold mapWord at hw
    cases hidx : ((walk code.toList 0).findIdx? fun x => x.1 == target.toNat) with
    | none =>
      obtain ⟨addr, hn, hread, _⟩ := destination after readable code stream map target handler hi' hdest
      have hzero : entry = 0 := (Option.some.inj (by simpa [hidx] using hw)).symm
      exact (hn (Option.some.inj (hread.symm.trans he) |>.trans hzero)).elim
    | some i =>
      have hlt := (List.findIdx?_eq_some_iff_getElem.mp hidx).choose
      have hentry : stream + BitVec.ofNat 32 (4 * i) = entry := Option.some.inj (by simpa [hidx] using hw)
      exact hentry ▸ hStreamSep i hlt
  obtain ⟨entry, t, hrun, hpc, hstream, hbyte, hcount⟩ := jumpi_nonpaged_of_bitmap mem after readable
    code handler cpu frame mapSlot next f.scratch target stream map f.len f.bitmap p
    sp succLiteral haltLiteral nextTag counter paged savedLR succSlot count hp hz hs htaken hv hl hb
    hSaveAligned hSaveReadable hSaveSep hfit hlen hbm hi' hm hmne hEntrySep hcounterSep ha hr hsp
    hSlotAligned hCounterAligned hNextTag hHandlerTag hreads
  exact ⟨entry, t, hrun, hpc, hstream, hbyte, hcount, hheight⟩

/-- Relate the two sides at the JUMPDEST handler entry. The extracted step
has not executed JUMPDEST; accordingly its PC is one byte behind the
frame PC already advanced by NEXT. Supply dispatch and its frame read from
`jumpi_nonpaged_of_stack`. -/
theorem jumpi_dispatch_agrees (m : evm_ref.Machine) (code : EvmSpec.Code)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val].val = 87)
    (hstack : m.stack.val = (pre ++ [cond]) ++ [dest])
    (hcode : code.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Aeneas.Std.Usize.max)
    (hcond : cond.val.any (fun b => b.val != 0) = true)
    (hhigh : (dest.val.take 28).any (fun b => b.val != 0) = false)
    (hdest : (StopRefinement.targetLow dest).bv.toNat ∈ EvmSpec.Bytecode.validJumpdests code)
    (mem : ThumbByteLoop.Memory) (readable : BitVec 32 → Bool) (cpu : ThumbStop.State)
    (frame mapSlot next sp succLiteral haltLiteral nextTag counter paged : BitVec 32)
    (t : ThumbDispatch.ThreadState)
    (hdispatch : ThumbJump.resumeThreadedJumpi mem readable cpu frame mapSlot next sp
      succLiteral haltLiteral nextTag counter paged = some (sp + 8, .dispatch t))
    (hbyte : t.mem (frame + 84) = some ((StopRefinement.targetLow dest).bv + 1)) :
    ∃ m', evm_ref.step m = Aeneas.Std.RustM.ok (.Running, m') ∧ m'.status = .Running ∧
      m'.code = m.code ∧ m'.stack.val = pre ∧
      ThumbJump.resumeThreadedJumpi mem readable cpu frame mapSlot next sp
        succLiteral haltLiteral nextTag counter paged = some (sp + 8, .dispatch t) ∧
      t.mem (frame + 84) = some (BitVec.ofNat 32 (m'.pc.val + 1)) := by
  obtain ⟨m', he, hs, hc, hstk, htarget⟩ := ThumbJump.reference_jumpi_taken m hrun hpc
    (Aeneas.Std.UScalar.eq_of_val_eq hop) pre cond dest hstack code hcode hcap hcond hhigh hdest
  refine ⟨m', he, hs, hc, hstk, hdispatch, ?_⟩
  rw [hbyte, htarget]
  congr 1

/-- Run the dispatched JUMPDEST body and stop at its continuation. EOF is
not a dispatch. The body changes CPU state, not the saved byte PC or r7. -/
def runDispatchedJumpdest (result : Option (BitVec 32 × ThumbDispatch.NextOutcome))
    (off : BitVec 8) : Option (BitVec 32 × ThumbDispatch.ThreadState) := do
  let (sp, out) ← result
  match out with
  | .eof _ => none
  | .dispatch t =>
    let c ← ThumbStop.jumpdestHandler t.mem off t.cpu
    some (sp, {t with cpu := c})

/-- At the continuation after JUMPDEST, the saved byte PC matches the Rust
PC after both steps. The caller supplies the dispatch result and resolved
JUMPDEST literal reads, not the outcome of the JUMPDEST body. -/
theorem jumpi_jumpdest_agrees (m : evm_ref.Machine) (code : EvmSpec.Code)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val].val = 87)
    (hstack : m.stack.val = (pre ++ [cond]) ++ [dest])
    (hcode : code.toList = m.code.val.map (fun b => UInt8.ofNat b.val))
    (hcap : m.code.val.length + 32 ≤ Aeneas.Std.Usize.max)
    (hcond : cond.val.any (fun b => b.val != 0) = true)
    (hhigh : (dest.val.take 28).any (fun b => b.val != 0) = false)
    (hdest : (StopRefinement.targetLow dest).bv.toNat ∈ EvmSpec.Bytecode.validJumpdests code)
    (result : Option (BitVec 32 × ThumbDispatch.NextOutcome))
    (sp : BitVec 32) (t : ThumbDispatch.ThreadState)
    (hdispatch : result = some (sp, .dispatch t))
    (hbyte : t.mem (t.frame + 84) = some ((StopRefinement.targetLow dest).bv + 1))
    (off : BitVec 8) (succSlot nextTag : BitVec 32)
    (hpool : t.mem (((t.cpu.pc + 4) &&& 0xfffffffc) + (off.zeroExtend 32 <<< 2)) = some succSlot)
    (ha : ThumbReturn.aligned succSlot) (hsucc : t.mem succSlot = some nextTag)
    (htag : nextTag.getLsbD 0 = true) :
    ∃ m' m'' u, evm_ref.step m = Aeneas.Std.RustM.ok (.Running, m') ∧
      evm_ref.step m' = Aeneas.Std.RustM.ok (.Running, m'') ∧
      m''.status = .Running ∧ m''.code = m.code ∧ m''.stack.val = pre ∧
      runDispatchedJumpdest result off = some (sp, u) ∧
      u.cpu.pc = nextTag &&& 0xfffffffe ∧ u.streamPC = t.streamPC ∧
      u.mem (t.frame + 84) = some (BitVec.ofNat 32 m''.pc.val) := by
  obtain ⟨m', m'', hfirst, hsecond, hs, hc, hstk, hval⟩ :=
    ThumbJump.reference_jumpi_jumpdest m hrun hpc (Aeneas.Std.UScalar.eq_of_val_eq hop)
      pre cond dest hstack code hcode hcap hcond hhigh hdest
  let u := {t with cpu := {t.cpu with pc := nextTag &&& 0xfffffffe, r0 := nextTag}}
  refine ⟨m', m'', u, hfirst, hsecond, hs, hc, hstk, ?_, rfl, rfl, ?_⟩
  · rw [hdispatch]
    change (ThumbStop.jumpdestHandler t.mem off t.cpu).bind _ = _
    rw [ThumbStop.jumpdestHandler_correct t.cpu t.mem off succSlot nextTag hpool ha hsucc htag]
    rfl
  · change t.mem (t.frame + 84) = _
    rw [hbyte, hval]
    congr 1

end PicoEvm.ThreadImage
