/-
Beaver-triple algebra for the two-party XOR-shared machine (plan doc §3.2,
Phase B1, lemma 1).

The sharing is XOR over 256-bit words (the GF(2^256) additive group; the
field's carryless product enters only through triples, which this file
idealizes). What is proved here:

1. `share_open`: the opened word is the XOR of the two shares — definitional,
   pinned so the sharing is never left implicit.
2. `beaver_open`: given triple shares with `c0 ⊕ c1 = a·b`, the Beaver
   decomposition `z_i = c_i ⊕ (f·a_i) ⊕ (e·b_i) ⊕ [i=0] e·f` reconstructs
   `x·y` exactly, where `e = x ⊕ a` and `f = y ⊕ b` are the opened masks
   (XORs of the clear values with the triple's random values).
   The proof reduces the word equation to Boolean algebra at each bit.

The `TripleGen` idealization (Phase B1) sits above this file: it asserts that
such uniformly-shared triples exist. What is proved here is that consuming
them is correct, which is the part the shared machine's per-opcode lifting
(lemma 2) builds on.
-/
module

public import Std.Tactic

public section

namespace MpcRef.Algebra

/-! ## Sharing -/

/-- The opened value of an XOR-shared word: the XOR of the two shares. -/
public def open2 {w : Nat} (s0 s1 : BitVec w) : BitVec w := s0 ^^^ s1

/-- Share a clear word: the device share is the mask, the server share makes
the XOR of the two equal the clear value. -/
public def share {w : Nat} (clear mask : BitVec w) : BitVec w × BitVec w :=
  (mask, clear ^^^ mask)

theorem share_open (clear mask : BitVec 256) :
    open2 (share clear mask).1 (share clear mask).2 = clear := by
  change mask ^^^ (clear ^^^ mask) = clear
  rw [BitVec.xor_comm clear mask, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ## Beaver multiplication -/

/-- One party's Beaver output share. `isP0` selects the party: party 0 adds
the public `e·f` term, party 1 does not. -/
public def beaver_share {w : Nat} (c_i a_i b_i e f : BitVec w) (isP0 : Bool) :
    BitVec w :=
  c_i ^^^ (f &&& a_i) ^^^ (e &&& b_i) ^^^ (if isP0 then e &&& f else 0#w)

/-- The decomposition correctness: with triple shares satisfying
`c0 ⊕ c1 = a·b` (bitwise AND as the field product's degenerate form), and
opened masks `e = x ⊕ a`, `f = y ⊕ b` (XORs — the mask is the difference
between the secret and the triple's random value), the opened output shares
are exactly `x·y`, the AND of the opened inputs.

This proves bitwise AND, not carryless field multiplication or protocol
privacy. -/
public theorem beaver_open {w : Nat}
    (x0 x1 y0 y1 a0 a1 b0 b1 c0 c1 : BitVec w)
    (hc : c0 ^^^ c1 = (a0 ^^^ a1) &&& (b0 ^^^ b1)) :
    open2
      (beaver_share c0 a0 b0 ((x0 ^^^ x1) ^^^ (a0 ^^^ a1))
        ((y0 ^^^ y1) ^^^ (b0 ^^^ b1)) true)
      (beaver_share c1 a1 b1 ((x0 ^^^ x1) ^^^ (a0 ^^^ a1))
        ((y0 ^^^ y1) ^^^ (b0 ^^^ b1)) false)
      = (x0 ^^^ x1) &&& (y0 ^^^ y1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h := congrArg (fun v : BitVec w => v.getLsbD i) hc
  simp only [open2, beaver_share, ite_eq_left, ite_false, Bool.false_eq_true,
    BitVec.xor_zero, BitVec.getLsbD_xor, BitVec.getLsbD_and] at h ⊢
  clear hc
  generalize x0.getLsbD i = x₀, x1.getLsbD i = x₁,
    y0.getLsbD i = y₀, y1.getLsbD i = y₁,
    a0.getLsbD i = a₀, a1.getLsbD i = a₁,
    b0.getLsbD i = b₀, b1.getLsbD i = b₁,
    c0.getLsbD i = c₀, c1.getLsbD i = c₁ at h ⊢
  revert h
  revert x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ c₀ c₁
  decide

/-- The 8-bit instance, kept as a fast smoke check of the same statement
shape; the width-polymorphic theorem above is the one the machine lifts. -/
public theorem beaver_open_8 (x0 x1 y0 y1 a0 a1 b0 b1 c0 c1 : BitVec 8)
    (hc : c0 ^^^ c1 = (a0 ^^^ a1) &&& (b0 ^^^ b1)) :
    (beaver_share c0 a0 b0 ((x0 ^^^ x1) ^^^ (a0 ^^^ a1))
        ((y0 ^^^ y1) ^^^ (b0 ^^^ b1)) true) ^^^
      (beaver_share c1 a1 b1 ((x0 ^^^ x1) ^^^ (a0 ^^^ a1))
        ((y0 ^^^ y1) ^^^ (b0 ^^^ b1)) false)
      = (x0 ^^^ x1) &&& (y0 ^^^ y1) := by
  exact beaver_open x0 x1 y0 y1 a0 a1 b0 b1 c0 c1 hc

end MpcRef.Algebra
