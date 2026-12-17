module

public import EvmRef.Verification.ThumbAdd
public import EvmRef.Verification.ThumbPop
public import EvmRef.Verification.StopRefinement

@[expose] public section

namespace PicoEvm.ThumbAddMemory

open ThumbByteLoop (Memory store)

/-- Bytes in descending address order, as visited by the ADD helper. -/
def readRev (mem : Memory) (base : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => mem (base + n) :: readRev mem base n

/-- Successful byte-access projection of the helper before its return. -/
def run (mem : Memory) (dst a b : Nat) : Nat → Nat → Memory × Nat
  | 0, c => (mem, c)
  | n + 1, c =>
    let d := ThumbAdd.digit (mem (a + n)) (mem (b + n)) c
    run (store mem (dst + n) d.1) dst a b n d.2

/-- A descending store must not change any operand byte still to be read. -/
def Safe (dst src n : Nat) : Prop :=
  ∀ j k : Nat, j < k → k < n → dst + k ≠ src + j

theorem Safe.exact (base n : Nat) : Safe base base n := by
  intro j k hj _ he
  omega

theorem Safe.disjoint (dst src n : Nat) (h : dst + n ≤ src ∨ src + n ≤ dst) : Safe dst src n := by
  intro j k hj hk he
  omega

private theorem readRev_congr (mem other : Memory) (base n : Nat)
    (h : ∀ j < n, mem (base + j) = other (base + j)) :
    readRev mem base n = readRev other base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readRev, readRev, h n (by omega), ih (fun j hj => h j (by omega))]

/-- The body writes only destination bytes, regardless of operand aliasing. -/
theorem run_outside (mem : Memory) (dst a b n c q : Nat)
    (h : q < dst ∨ dst + n ≤ q) : (run mem dst a b n c).1 q = mem q := by
  induction n generalizing mem c with
  | zero => rfl
  | succ n ih =>
    rw [run, ih _ _ (by omega)]
    exact ite_eq_right (by omega)

/-- The descending memory loop computes the arithmetic result on the entry
operands and leaves the final carry in the modeled return value. -/
theorem run_correct (mem : Memory) (dst a b n c : Nat)
    (ha : Safe dst a n) (hb : Safe dst b n) :
    let out := run mem dst a b n c
    let model := ThumbAdd.addDigits ((readRev mem a n).zip (readRev mem b n)) c
    readRev out.1 dst n = model.1 ∧ out.2 = model.2 := by
  induction n generalizing mem c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let d := ThumbAdd.digit (mem (a + n)) (mem (b + n)) c
    let next := store mem (dst + n) d.1
    have keep (src : Nat) (hs : Safe dst src (n + 1)) :
        readRev next src n = readRev mem src n := by
      apply readRev_congr
      intro j hj
      exact ite_eq_right (Ne.symm (hs j n hj (by omega)))
    obtain ⟨hout, hc⟩ := ih next d.2
      (fun j k hj hk => ha j k hj (by omega)) (fun j k hj hk => hb j k hj (by omega))
    rw [keep a ha, keep b hb] at hout hc
    have htop : (run next dst a b n d.2).1 (dst + n) = d.1 :=
      (run_outside next dst a b n d.2 (dst + n) (Or.inr (Nat.le_refl _))).trans
        (ite_eq_left rfl)
    change readRev (run next dst a b n d.2).1 dst (n + 1) = _ ∧ _
    simp only [readRev, List.zip_cons_cons, ThumbAdd.addDigits]
    exact ⟨by rw [htop, hout], hc⟩

private theorem readRev_take (mem : Memory) (base : Nat) (w : ThumbPop.StackWord)
    (h : ThumbPop.WordMatch mem base w) (n : Nat) (hn : n ≤ 32) :
    readRev mem base n = ((AddReference.bytes w).take n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hidx : n < (AddReference.bytes w).length := by
      simp [AddReference.bytes]; omega
    rw [readRev, List.take_succ_eq_append_getElem hidx, List.reverse_append, ih (by omega)]
    simp only [List.reverse_singleton, List.singleton_append]
    have hbyte := h ⟨n, by omega⟩
    have hindex : (AddReference.bytes w)[n] = (w.val[n]'(by simpa [AddReference.bytes] using hidx)).bv :=
      List.getElem_map Aeneas.Std.U8.bv
    rw [hindex, hbyte]

private theorem readRev_injective_at (mem other : Memory) (base n : Nat)
    (h : readRev mem base n = readRev other base n) :
    ∀ j < n, mem (base + j) = other (base + j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [readRev, List.cons.injEq] at h
    intro j hj
    by_cases he : j = n
    · simpa only [he] using h.1
    · exact ih h.2 j (by omega)

private theorem wordMatch_of_readRev (mem : Memory) (base : Nat) (w : ThumbPop.StackWord)
    (h : readRev mem base 32 = (AddReference.bytes w).reverse) :
    ThumbPop.WordMatch mem base w := by
  let other : Memory := fun i => (w.val[i - base]?.getD 0#u8).bv
  have ho : ThumbPop.WordMatch other base w := by
    intro j
    simp only [other, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simp), Option.getD_some]
  have he := readRev_take other base w ho 32 (by decide)
  have hlen : (AddReference.bytes w).length = 32 := by simp [AddReference.bytes]
  rw [List.take_of_length_le (by omega)] at he
  intro j
  exact (readRev_injective_at mem other base 32 (h.trans he.symm) j.val j.isLt).trans (ho j)

/-- The projected helper writes the extracted Rust word, even when the
  destination is exactly one of the source addresses. -/
theorem run_agrees (mem : Memory) (dst a b : Nat) (x y : ThumbPop.StackWord)
    (ha : Safe dst a 32) (hb : Safe dst b 32)
    (hx : ThumbPop.WordMatch mem a x) (hy : ThumbPop.WordMatch mem b y) :
    ∃ out, evm_ref.wrapping_add x y = Aeneas.Std.RustM.ok out ∧
      ThumbPop.WordMatch (run mem dst a b 32 0).1 dst out := by
  obtain ⟨out, hr, hbytes⟩ := AddReference.wrapping_add_agrees x y
  have he := (run_correct mem dst a b 32 0 ha hb).1
  rw [readRev_take mem a x hx 32 (by decide), readRev_take mem b y hy 32 (by decide)] at he
  exact ⟨out, hr, wordMatch_of_readRev _ _ _ (he.trans hbytes.symm)⟩

private theorem run_swap (mem : Memory) (dst a b n c : Nat) :
    run mem dst a b n c = run mem dst b a n c := by
  induction n generalizing mem c with
  | zero => rfl
  | succ n ih =>
    have hd : ThumbAdd.digit (mem (a + n)) (mem (b + n)) c =
        ThumbAdd.digit (mem (b + n)) (mem (a + n)) c := by
      unfold ThumbAdd.digit
      rw [BitVec.add_comm ((mem (a + n)).zeroExtend 32) ((mem (b + n)).zeroExtend 32)]
    simp only [run, hd]
    exact ih _ _

/-- The ADD specialization of `evm_binop`, projected after loading the frame
fields. The helper writes into the top operand's scratch slot. The next
push copies that result back to the stack, or reports a full stack. -/
def finishBody (popped : ThumbPop.Outcome) (base cap : BitVec 32) (scratch : Nat) : ThumbPop.Outcome :=
  if popped.status ≠ 0 then popped else
    let computed := (run popped.mem scratch scratch (scratch + 32) 32 0).1
    if cap ≤ popped.height then ⟨4, popped.height, computed⟩ else
      let dst := (ThumbPush.slotAddress base popped.height).toNat
      ⟨0, popped.height + 1, ThumbByteLoop.copy computed dst scratch 32⟩

def stackBody (mem : Memory) (base height cap : BitVec 32) (scratch : Nat) : ThumbPop.Outcome :=
  finishBody (ThumbPop.pop2 mem base height scratch) base cap scratch

open Aeneas.Std RustM in
/-- With two operands and a valid frame layout, the projected ADD body
preserves the live stack and pushes the exact word returned by Rust. The
Rust PC accounts for the fetched opcode; dispatch and ABI are not modeled. -/
theorem stackBody_agrees (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (mem : Memory) (base height cap : BitVec 32) (scratch : Nat)
    (pre : List ThumbPop.StackWord) (second top : ThumbPop.StackWord)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hh : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch)
    (hmatch : ThumbPush.StackMatch mem base.toNat m.stack.val) :
    let r := stackBody mem base height cap scratch
    ∃ m', evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  let popped := ThumbPop.pop2 mem base height scratch
  obtain ⟨hp, hheight, hstack, htop, hsecond, _⟩ :=
    ThumbPop.pop2_success mem base height scratch pre second top hh hfit hsep (hs ▸ hmatch)
  change popped.status = 0 at hp
  change popped.height.toNat = pre.length at hheight
  let computed := (run popped.mem scratch scratch (scratch + 32) 32 0).1
  let dst := (ThumbPush.slotAddress base popped.height).toNat
  have hdst : dst = base.toNat + 32 * pre.length := by
    rw [show dst = (ThumbPush.slotAddress base popped.height).toNat from rfl,
      ThumbPush.slotAddress_toNat _ _ (by omega), hheight]
  have hroom : ¬ cap ≤ popped.height := by
    change ¬ cap.toNat ≤ popped.height.toNat
    have hc : height.toNat ≤ cap.toNat := hcap
    omega
  obtain ⟨out, he, hout⟩ := run_agrees popped.mem scratch (scratch + 32) scratch second top
    (Safe.disjoint _ _ _ (Or.inl (Nat.le_refl _))) (Safe.exact _ _) hsecond htop
  rw [run_swap] at hout
  change ThumbPop.WordMatch computed scratch out at hout
  obtain ⟨p, stk, w, hnext, hstk, _, hadd, hstep⟩ :=
    StopRefinement.reference_add_exact m hrun hpc hop pre second top hs
  have hw := RustM.ok_injective (hadd.symm.trans he)
  subst w
  have hr : stackBody mem base height cap scratch =
      ⟨0, popped.height + 1, ThumbByteLoop.copy computed dst scratch 32⟩ := by
    unfold stackBody finishBody
    simp only [← show popped = ThumbPop.pop2 mem base height scratch from rfl,
      ite_eq_right (show ¬ popped.status ≠ 0 from fun hn => hn hp), ite_eq_right hroom, computed, dst]
  rw [hr]
  refine ⟨_, hstep, hnext, rfl, ?_, ?_⟩
  · change (popped.height + 1).toNat = stk.val.length
    have hc : height.toNat ≤ cap.toNat := hcap
    rw [BitVec.toNat_add, hheight, hstk, List.length_append, List.length_singleton]
    change (pre.length + 1) % 2^32 = pre.length + 1
    exact Nat.mod_eq_of_lt (by have := cap.isLt; omega)
  · change ThumbPush.StackMatch (ThumbByteLoop.copy computed dst scratch 32) base.toNat stk.val
    rw [hstk]
    intro i word hword j
    have hj := j.isLt
    have hcopy : dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst := by omega
    rw [ThumbByteLoop.copy_at _ _ _ _ _ hcopy]
    by_cases hold : i < pre.length
    · rw [List.getElem?_append_left hold] at hword
      rw [ite_eq_right (by omega)]
      have hf := run_outside popped.mem scratch scratch (scratch + 32) 32 0
        (base.toNat + 32 * i + j.val) (by omega)
      exact hf.trans (hstack i word hword j)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hold)] at hword
      have hi : i = pre.length := by
        have := (List.getElem?_eq_some_iff.mp hword).1
        simp only [List.length_singleton] at this
        omega
      subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hword
      subst word
      rw [ite_eq_left (by omega), show base.toNat + 32 * pre.length + j.val - dst = j.val by omega]
      exact hout j

/-- The ADD body returns as soon as either pop fails. A singleton has already
been copied to scratch; neither the ADD loop nor the push runs. -/
theorem stackBody_short (mem : Memory) (base height cap : BitVec 32) (scratch : Nat)
    (h : height.toNat < 2) :
    stackBody mem base height cap scratch =
      ⟨3, 0, if height = 0 then mem else ThumbByteLoop.copy mem scratch base.toNat 32⟩ := by
  have casesHeight : height = 0 ∨ height = 1 := by
    have he : height.toNat = 0 ∨ height.toNat = 1 := by omega
    exact he.imp (fun hz => BitVec.eq_of_toNat_eq hz) (fun ho => BitVec.eq_of_toNat_eq ho)
  rcases casesHeight with rfl | rfl
  · simp only [stackBody, finishBody, ThumbPop.pop2_empty, ite_eq_left (show (3 : BitVec 32) ≠ 0 by decide), ite_true]
  · simp only [stackBody, finishBody, ThumbPop.pop2_singleton, ite_eq_left (show (3 : BitVec 32) ≠ 0 by decide),
      ite_eq_right (show (1 : BitVec 32) ≠ 0 by decide)]

open Aeneas.Std RustM in
/-- Both short-stack cases match the extracted status and leave zero live
words. The Rust PC stays on the failing opcode. -/
theorem stackBody_underflow (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (mem : Memory) (base height cap : BitVec 32) (scratch : Nat)
    (hh : height.toNat = m.stack.val.length) (hshort : m.stack.val.length < 2) :
    let r := stackBody mem base height cap scratch
    ∃ m', evm_ref.step m = ok (.Underflow, m') ∧ m'.pc = m.pc ∧
      r.status = 3 ∧ r.height.toNat = m'.stack.val.length ∧
      ThumbPush.StackMatch r.mem base.toNat m'.stack.val := by
  obtain ⟨stk, hstk, hstep⟩ := StopRefinement.reference_two_pop_underflow m hrun hpc (.inl hop) hshort
  dsimp only
  rw [stackBody_short _ _ _ _ _ (hh ▸ hshort)]
  refine ⟨_, hstep, rfl, rfl, ?_, ?_⟩
  · rw [hstk]; rfl
  · intro i w hw
    rw [hstk] at hw
    simp at hw

private theorem store_storeWord (mem : Memory) (addr dst : Nat) (v : BitVec 32) (d : BitVec 8)
    (hd : dst < addr ∨ addr + 4 ≤ dst) :
    store (ThumbMemory.storeWord mem addr v) dst d = ThumbMemory.storeWord (store mem dst d) addr v := by
  funext q
  by_cases he : q = dst
  · subst q
    rw [ThumbMemory.storeWord_outside _ _ _ _ hd]
    simp [store]
  · simp only [store, he, ite_false, ThumbMemory.storeWord_at]

private theorem run_storeWord (mem : Memory) (dst a b n c addr : Nat) (v : BitVec 32)
    (hd : addr + 4 ≤ dst ∨ dst + n ≤ addr)
    (ha : addr + 4 ≤ a ∨ a + n ≤ addr)
    (hb : addr + 4 ≤ b ∨ b + n ≤ addr) :
    run (ThumbMemory.storeWord mem addr v) dst a b n c =
      (ThumbMemory.storeWord (run mem dst a b n c).1 addr v, (run mem dst a b n c).2) := by
  induction n generalizing mem c with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ThumbMemory.storeWord_outside mem addr v (a + n) (by omega),
      ThumbMemory.storeWord_outside mem addr v (b + n) (by omega),
      store_storeWord _ _ _ _ _ (by omega)]
    exact ih _ _ (by omega) (by omega) (by omega)

def saveHeight (r : ThumbPop.Outcome) (addr : Nat) : ThumbPop.Outcome :=
  {r with mem := ThumbMemory.storeWord r.mem addr r.height}

/-- Resolved-input ADD body with the two pop stores and the final push store. -/
def stackBodyStore (mem : Memory) (base height cap : BitVec 32) (addr scratch : Nat) : ThumbPop.Outcome :=
  let result := finishBody (ThumbPop.pop2Store mem base height addr scratch) base cap scratch
  if result.status = 0 then saveHeight result addr else result

/-- The frame writes commute with disjoint operand and result accesses. A
nonempty stack leaves the final projected height in the frame, even on error. -/
theorem stackBodyStore_eq (mem : Memory) (base height cap : BitVec 32) (addr scratch : Nat)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height addr scratch)
    (hsecond : height - 1 ≠ 0 → ThumbPop.PopStoreLayout base (height - 1) addr (scratch + 32))
    (hs : addr + 4 ≤ scratch ∨ scratch + 64 ≤ addr)
    (hpush : let p := ThumbPop.pop2 mem base height scratch
      let dst := (ThumbPush.slotAddress base p.height).toNat
      (dst + 32 ≤ scratch ∨ scratch + 32 ≤ dst) ∧ (addr + 4 ≤ dst ∨ dst + 32 ≤ addr)) :
    stackBodyStore mem base height cap addr scratch =
      let r := stackBody mem base height cap scratch
      if height = 0 then r else saveHeight r addr := by
  by_cases hz : height = 0
  · subst height
    simp only [stackBodyStore, stackBody, ThumbPop.pop2_empty, finishBody,
      ite_eq_left (show (3 : BitVec 32) ≠ 0 by decide), ite_true]
    rfl
  let p := ThumbPop.pop2 mem base height scratch
  let dst := (ThumbPush.slotAddress base p.height).toNat
  have ⟨hcopy, hd⟩ := hpush
  unfold stackBodyStore stackBody
  rw [ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond, ite_eq_right hz, ite_eq_right hz]
  change (let result := finishBody (saveHeight p addr) base cap scratch
    if result.status = 0 then saveHeight result addr else result) = saveHeight (finishBody p base cap scratch) addr
  let computed := (run p.mem scratch scratch (scratch + 32) 32 0).1
  by_cases hp : p.status = 0
  · have hrun := run_storeWord p.mem scratch scratch (scratch + 32) 32 0 addr p.height
      (by omega) (by omega) (by omega)
    have hmem : (run (saveHeight p addr).mem scratch scratch (scratch + 32) 32 0).1 =
        ThumbMemory.storeWord computed addr p.height := congrArg Prod.fst hrun
    have reduce (q : ThumbPop.Outcome) (hs : q.status = 0) :
        finishBody q base cap scratch =
          let m := (run q.mem scratch scratch (scratch + 32) 32 0).1
          if cap ≤ q.height then ⟨4, q.height, m⟩ else
            ⟨0, q.height + 1, ThumbByteLoop.copy m (ThumbPush.slotAddress base q.height).toNat scratch 32⟩ := by
      unfold finishBody
      rw [ite_eq_right (fun hn => hn hs)]
    rw [reduce p hp, reduce (saveHeight p addr) hp]
    dsimp only
    rw [hmem]
    change (let result : ThumbPop.Outcome := if cap ≤ p.height then
      ⟨4, p.height, ThumbMemory.storeWord computed addr p.height⟩ else
      ⟨0, p.height + 1, ThumbByteLoop.copy (ThumbMemory.storeWord computed addr p.height) dst scratch 32⟩
      if result.status = 0 then saveHeight result addr else result) =
        saveHeight (if cap ≤ p.height then ⟨4, p.height, computed⟩ else
          ⟨0, p.height + 1, ThumbByteLoop.copy computed dst scratch 32⟩) addr
    by_cases hc : cap ≤ p.height
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      change ThumbPop.Outcome.mk 0 (p.height + 1)
        (ThumbMemory.storeWord (ThumbByteLoop.copy (ThumbMemory.storeWord computed addr p.height) dst scratch 32)
          addr (p.height + 1)) = _
      rw [ThumbMemory.copy_storeWord _ dst scratch 32 _ _ hcopy hd (by omega),
        ThumbMemory.storeWord_overwrite]
      rfl
  · have reduce (q : ThumbPop.Outcome) (hq : q.status ≠ 0) :
        finishBody q base cap scratch = q := by simp only [finishBody, ite_eq_left hq]
    rw [reduce p hp, reduce (saveHeight p addr) hp]
    exact ite_eq_right hp

/-- `push_word` reads height and capacity, reads base on success, and
reloads height after the copy before storing its increment. -/
def pushFromFrame (mem : Memory) (readable : BitVec 32 → Bool)
    (frame scratch : BitVec 32) : Option ThumbPop.Outcome := do
  let height ← ThumbMemory.wordView mem readable (frame + 36)
  let cap ← ThumbMemory.wordView mem readable (frame + 32)
  if cap ≤ height then pure ⟨4, height, mem⟩ else
    let base ← ThumbMemory.wordView mem readable (frame + 28)
    let dst := (ThumbPush.slotAddress base height).toNat
    let after := ThumbByteLoop.copy mem dst scratch.toNat 32
    let height' ← ThumbMemory.wordView after readable (frame + 36)
    pure (saveHeight ⟨0, height' + 1, after⟩ (frame + 36).toNat)

/-- The second height read sees the first value if the copy is disjoint. -/
theorem pushFromFrame_eq (mem : Memory) (readable : BitVec 32 → Bool)
    (frame scratch base height cap : BitVec 32)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hb : ¬ cap ≤ height → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hd : let dst := (ThumbPush.slotAddress base height).toNat
      (frame + 36).toNat + 4 ≤ dst ∨ dst + 32 ≤ (frame + 36).toNat) :
    pushFromFrame mem readable frame scratch = some
      (if cap ≤ height then ⟨4, height, mem⟩ else
        saveHeight ⟨0, height + 1, ThumbByteLoop.copy mem
          (ThumbPush.slotAddress base height).toNat scratch.toNat 32⟩ (frame + 36).toNat) := by
  unfold pushFromFrame
  rw [hh]
  simp only [Bind.bind, Option.bind, hc]
  by_cases hcap : cap ≤ height
  · rw [ite_eq_left hcap, ite_eq_left hcap]
    rfl
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    simp only [hb hcap]
    have keep : ThumbMemory.wordView (ThumbByteLoop.copy mem
        (ThumbPush.slotAddress base height).toNat scratch.toNat 32) readable (frame + 36) =
        ThumbMemory.wordView mem readable (frame + 36) := by
      apply ThumbMemory.wordView_congr
      intro i hi
      exact ThumbByteLoop.copy_outside _ _ _ _ _ (by dsimp only at hd; omega)
    rw [keep, hh]
    rfl

/-- Ordered accesses in the ADD specialization of `evm_binop`. Saved LR,
function-pointer stack traffic, and the final transfer remain separate. -/
def stackBodyFromFrame (mem : Memory) (readable : BitVec 32 → Bool)
    (frame : BitVec 32) : Option ThumbPop.Outcome := do
  let p ← ThumbPop.pop2FromFrame mem readable frame
  if p.status ≠ 0 then pure p else
    let scratch ← ThumbMemory.wordView p.mem readable (frame + 48)
    let computed := (run p.mem scratch.toNat scratch.toNat (scratch + 32).toNat 32 0).1
    let scratch' ← ThumbMemory.wordView computed readable (frame + 48)
    pushFromFrame computed readable frame scratch'

/-- A failed pop leaves the ADD helper and all push reads unexecuted. -/
theorem stackBodyFromFrame_pop_error (mem : Memory) (readable : BitVec 32 → Bool)
    (frame : BitVec 32) (p : ThumbPop.Outcome)
    (hp : ThumbPop.pop2FromFrame mem readable frame = some p) (he : p.status ≠ 0) :
    stackBodyFromFrame mem readable frame = some p := by
  simp only [stackBodyFromFrame, hp, Bind.bind, Option.bind, ite_eq_left he]
  rfl

/-- With a separated frame, the ordered loads see the same inputs as the
resolved body, and the final push reloads and stores the updated height. -/
theorem stackBodyFromFrame_eq (mem : Memory) (readable : BitVec 32 → Bool)
    (frame base height cap scratch : BitVec 32)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hframe : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height (frame + 36).toNat scratch.toNat)
    (hsecond : height - 1 ≠ 0 →
      ThumbPop.PopStoreLayout base (height - 1) (frame + 36).toNat (scratch.toNat + 32))
    (hpush : let p := ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
      let dst := (ThumbPush.slotAddress base p.height).toNat
      (frame + 36).toNat + 4 ≤ dst ∨ dst + 32 ≤ (frame + 36).toNat) :
    stackBodyFromFrame mem readable frame =
      some (stackBodyStore mem base height cap (frame + 36).toNat scratch.toNat) := by
  let p := ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
  have he : ThumbPop.pop2FromFrame mem readable frame = some p := by
    apply ThumbPop.pop2FromFrame_eq mem readable frame base height scratch hh (fun _ => hb) hs ha hr hfit
    intro a hm
    have hm' : a ∈ [frame + 28, frame + 32, frame + 36, frame + 48] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      exact hm.imp id (Or.inr)
    have h := hframe a hm'
    omega
  by_cases hp : p.status ≠ 0
  · rw [stackBodyFromFrame_pop_error mem readable frame p he hp]
    change some p = some (let r := finishBody p base cap scratch.toNat
      if r.status = 0 then saveHeight r (frame + 36).toNat else r)
    have hf : finishBody p base cap scratch.toNat = p := by
      simp only [finishBody, ite_eq_left hp]
    rw [hf]
    exact congrArg some (ite_eq_right hp).symm
  let computed := (run p.mem scratch.toNat scratch.toNat (scratch.toNat + 32) 32 0).1
  have preserve (a : BitVec 32)
      (h : a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat) :
      ThumbMemory.wordView computed readable a = ThumbMemory.wordView p.mem readable a := by
    apply ThumbMemory.wordView_congr
    intro i hi
    exact run_outside _ _ _ _ _ _ _ (by omega)
  have other (a : BitVec 32) (h : a ∈ [frame + 28, frame + 32, frame + 48]) :
      ThumbMemory.wordView p.mem readable a = ThumbMemory.wordView mem readable a := by
    apply ThumbPop.pop2Store_preserves_word _ _ _ _ _ _ _ hfirst hsecond _ (hother a h)
    apply hframe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    exact h.imp id (fun h => h.imp id Or.inr)
  have hScratch := (other (frame + 48) (by simp)).trans hs
  have hScratch' := (preserve (frame + 48) (hframe _ (by simp))).trans hScratch
  have hHeight := (preserve (frame + 36) (hframe _ (by simp))).trans
    (ThumbPop.pop2Store_height mem base height (frame + 36) scratch.toNat readable ha hr hh hfirst hsecond)
  have hCap := (preserve (frame + 32) (hframe _ (by simp))).trans ((other _ (by simp)).trans hc)
  have hBase := (preserve (frame + 28) (hframe _ (by simp))).trans ((other _ (by simp)).trans hb)
  have hn : (scratch + 32).toNat = scratch.toNat + 32 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hfit
  have hbody : stackBodyFromFrame mem readable frame = pushFromFrame computed readable frame scratch := by
    simp only [stackBodyFromFrame, he, Bind.bind, Option.bind, ite_eq_right hp, hScratch, hn]
    exact congrArg (fun o => o.bind (pushFromFrame computed readable frame)) hScratch'
  rw [hbody, pushFromFrame_eq _ _ _ _ base p.height cap hHeight hCap (fun _ => hBase) hpush]
  unfold stackBodyStore finishBody
  change some (if cap ≤ p.height then _ else _) =
    some (let result := if p.status ≠ 0 then p else
      if cap ≤ p.height then ⟨4, p.height, computed⟩ else
        ⟨0, p.height + 1, ThumbByteLoop.copy computed (ThumbPush.slotAddress base p.height).toNat scratch.toNat 32⟩
      if result.status = 0 then saveHeight result (frame + 36).toNat else result)
  simp only [ite_eq_right hp]
  by_cases hcap : cap ≤ p.height
  · rw [ite_eq_left hcap, ite_eq_left hcap]
    rfl
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    rfl

/-- Short-stack ADD reads no capacity word. An empty stack leaves memory
unchanged; a singleton leaves its scratch copy and the zero height store. -/
theorem stackBodyFromFrame_short (mem : Memory) (readable : BitVec 32 → Bool)
    (frame base height scratch : BitVec 32)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hsep : ∀ a ∈ [frame + 28, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ a.toNat)
    (hfirst : height ≠ 0 → ThumbPop.PopStoreLayout base height (frame + 36).toNat scratch.toNat)
    (hshort : height.toNat < 2) :
    stackBodyFromFrame mem readable frame = some ⟨3, 0,
      if height = 0 then mem else ThumbMemory.storeWord
        (ThumbByteLoop.copy mem scratch.toNat base.toNat 32) (frame + 36).toNat 0⟩ := by
  have casesHeight : height = 0 ∨ height = 1 := by
    have h : height.toNat = 0 ∨ height.toNat = 1 := by omega
    exact h.imp (fun he => BitVec.eq_of_toNat_eq he) (fun he => BitVec.eq_of_toNat_eq he)
  let p := ThumbPop.pop2Store mem base height (frame + 36).toNat scratch.toNat
  have hpop : ThumbPop.pop2FromFrame mem readable frame = some p :=
    ThumbPop.pop2FromFrame_eq mem readable frame base height scratch hh hb hs ha hr hfit hsep
  have hresult : p = ⟨3, 0, if height = 0 then mem else ThumbMemory.storeWord
        (ThumbByteLoop.copy mem scratch.toNat base.toNat 32) (frame + 36).toNat 0⟩ := by
    rcases casesHeight with rfl | rfl
    · rfl
    · have hsecond : (1 : BitVec 32) - 1 ≠ 0 →
          ThumbPop.PopStoreLayout base (1 - 1) (frame + 36).toNat (scratch.toNat + 32) :=
        fun hn => (hn (by decide)).elim
      unfold p
      rw [ThumbPop.pop2Store_eq _ _ _ _ _ hfirst hsecond,
        ThumbPop.pop2_singleton, ite_eq_right (show (1 : BitVec 32) ≠ 0 by decide)]
      rfl
  have hn : p.status ≠ 0 := by
    rw [hresult]
    exact show (3 : BitVec 32) ≠ 0 by decide
  exact (stackBodyFromFrame_pop_error mem readable frame p hpop hn).trans (congrArg some hresult)

end PicoEvm.ThumbAddMemory
