# Proof checkpoint — 2026-12-17

Window: 2026-12-13 to 2026-12-17. Baseline: the first proof checkpoint at `0a7a17e`.

## 1. Headline

**Selected instruction and protocol proofs now compose. Neither interpreter has an end-to-end proof.**

| Phase | Checked result | Evidence |
| --- | --- | --- |
| 0–2: Toolchains and extraction | Rust 1.100.1 and both Lean packages build | `rust-toolchain.toml`, `hax.toml` |
| 3: EVM model | STOP, INVALID, EOF, JUMPDEST, ADD, MUL, SUB, XOR, PUSH1, and JUMPI, including underflow | `Guillotine.lean` |
| 4: RV32 model | Sail I/M export, signed comparison, XOR decode, and XOR register refinement | `SailCompare.lean`, `SailXor.lean` |
| 5–6: Thumb and handlers | Byte STOP and EOF returns; JUMPDEST dispatch; PUSH1 effects; ADD stack body | `StopRefinement.lean`, `ThumbDispatch.lean`, `ThumbAddMemory.lean` |
| 7: Loop composition | Both bytecode runners follow checked PUSH1, ADD, MUL, SUB, XOR, JUMPDEST, and JUMPI paths through STOP | `Guillotine.CheckedBlock.runs` |
| 8a: Ideal MPC | Extracted RV32 XOR step; public schedules reconstruct and simulate authorized output openings | `Rv32Xor.lean`, `IdealDealer.lean`, `ScheduledCircuit.lean` |

## 2. What it means

`scripts/check-lean-proofs.sh` builds both packages, checks assembly source drift, and audits listed theorems.
Its allowlist is `propext`, `Quot.sound`, and `Classical.choice`.
The separate `scripts/check-sail-rv32.sh` checks the generated Sail fragment and its two bridges.
The XOR execution clause does not pull in floating-point axioms. The generated decoder's audit allows one
extra declaration, `sys_enable_experimental_extensions`, from its other encoding cases.

The extracted decoder now proves the numeric value of representable targets and rejects oversized words.
The JUMPI step theorem uses that result and the checked jump table: taken branches use the same target rule
when the code fits in 32 bits, and untaken branches do not decode the target. Both interpreters report
underflow before checking gas or destination; the extracted Rust step consumes a lone operand.
Unconditional JUMP now reuses that decoder and checked table: the extracted reference and EVM model agree
on valid targets, invalid or oversized destinations, and empty-stack underflow. `CheckedBlock.prepend_jump`
composes valid forward and backward jumps. Below eight model gas only the model rejects JUMP, because the
reference has no gas meter. These theorems do not prove the firmware's jump-map routing or instruction decoding.
The projected byte-mode JUMPI now composes the operand copies with the branch decision up to `DONE`.
Success agrees on the next PC and the remaining stack. Status 6 corresponds to Rust `Invalid`, and status 3
corresponds to `Underflow` for both short-stack cases. Checked tail rules carry a successful decision to
the tagged continuation and preserve either error status through the interpreter return. The tail rules
assume the saved-frame layout and resolved literals. The JUMPI projection can use a freshly built bitmap
without assuming its initial contents. This composition requires stable code and disjoint bitmap, stack,
and scratch regions. A little-endian word view now connects aligned reads and stores to byte memory.
The tail now reads the post-copy byte memory, and the halt status update matches a four-byte store.
This requires disjoint scratch and return-frame reads. The JUMPI projection can now read its five inputs
from the frame snapshot in byte memory. When the height word is disjoint from the operand copies and
bitmap reads, the projected JUMPI keeps the same branch result with the `pop2` height stores included.
The projected body now combines the height stores with the target save and reload. It preserves the
previous branch result under the stated separation conditions and retains both sets of memory writes.
The continuation and halt rules now read that final memory. The halt rule adds the status store without
losing the body writes. The `pop2` model now reloads the frame fields in order and agrees with the
height-store model when the first copy preserves those fields. The JUMPI body uses those ordered pops and
reloads the scratch pointer on success. The ordered byte-mode body now also reads the length before the
bounds check, reads the bitmap pointer only for in-bounds targets, and reloads the saved target on success.
Under the layout premises it agrees with the resolved-input body, including memory writes. The ordered exit
now feeds that final memory into `DONE` for continuation or ABI return. The separate jump-map routing
proof distinguishes a null map, a zero entry, and a nonzero stream address. The map-backed helper reads
the map only after successful validation. A readable null pointer disjoint from the saved target recovers
the byte-mode helper. The ordered JUMPI body now uses this helper: when the pop and target writes
preserve a readable null map, its result and memory agree with the byte-mode body. For a valid taken
threaded jump, the routed stream address and stored byte PC feed the checked `NEXT` tail. The theorem
assumes entry after `evm_ensure_pc` and the bounds check. The projected image relation now supplies
both the map entry and the resolved JUMPDEST handler, using the same PUSH-aware walk as the EVM scan.
With a matching post-save bitmap, successful ordered validation establishes that the decoded target is
an instruction-start JUMPDEST; the threaded theorem no longer assumes that fact separately.
The nonpaged composition now includes `DONE`, the `NEXT` counter update and bounds check, and
dispatch to the JUMPDEST handler. The live-stack theorem derives the pops, successful validation, and
remaining height from the entry frame and operands. It carries the entry image and map pointer across
disjoint writes. The resolved `DONE` and `NEXT` reads remain premises. At the JUMPDEST handler entry,
the dispatch bridge relates the frame PC to the extracted Rust PC plus one: `NEXT` has dispatched
JUMPDEST, but the Rust step has not executed it. The two-step bridge executes the projected JUMPDEST
handler and the second Rust step, then matches the saved byte PC at the continuation. A projected installer
writes the contiguous stream
and map, establishes the image relation, and leaves unrelated bytes intact. Connecting the actual runtime
and AOT producers to that relation, paged `NEXT`, and helper stack traffic remain open.

The Thumb results start at named cutpoints, with resolved literals and memory layout supplied as premises.
The source checker and a STOP disassembly spot check do not establish decoder or CPU correctness.
The byte-mode PUSH1 proof composes the clear, byte store, and copy bodies to write the extracted Rust word.
With non-wrapping addresses and scratch disjoint from the live and appended slots, the modeled shift and add
select the next slot, all old words survive, and the incremented height matches Rust. Frame loads,
instruction-level control flow, and the helper ABI remain open. From the projected truncated PUSH1 status,
`DONE` and `evm_halt` compose to return status 2 and restore the caller registers. The `PRO` proof
establishes the saved slots used by `evm_halt`; intervening code must preserve them. At capacity,
firmware rejects a complete PUSH1; the extracted reference does not enforce that cap.
The projected ADD success path pops two operands into scratch, adds in place, and copies the result
back to the stack. The proof checks the descending byte loads and stores, including exact destination
aliasing with the top operand, and matches the entire live stack to the extracted Rust step. Both short
stacks return status 3 before arithmetic. With a separated frame, the ordered body reloads the scratch
pointer, cap, base, and height, and retains the final height store. The projected tail uses the
post-body memory to reach the tagged continuation or return through the interpreter epilogue.
Those transfer proofs assume readable saved words and resolved literals.
The projected MUL helper now computes the full 64-byte product and writes the low 32 bytes in
big-endian order. The temporary product buffer must be disjoint from the inputs and destination,
but the destination may alias either input. The projected writeback agrees with the complete extracted Rust
MUL word operation. The Rust opcode agrees with the EVM model on success with at least five gas and on
stack underflow even with no gas. With two operands and less than five model gas, only the model rejects
MUL: the reference does not track gas. At the model’s 1024-word stack limit, the model rejects PUSH1
with stack overflow while the firmware’s 128-word `push_word` returns status 4; the reference has no cap.
The resolved Thumb stack body matches the extracted step.
The ordered frame proof checks the scratch reload, capacity and base reads, and push height update
under frame/scratch/product separation. On success the ordered result matches the extracted
step’s live stack and saves the resulting height. Empty-stack underflow writes nothing. Singleton
underflow copies one word, saves zero height, and matches Rust’s empty stack and unchanged PC.
The projected tail takes success to the tagged continuation and returns a nonzero status through
`evm_halt`, using resolved literals and saved words from the body’s final memory. The layout proof
places the product 96 bytes below handler entry SP and the deepest call 152 bytes below it.
The wrapper projection also writes its five saved words, preserves them across the projected
product and destination writes, and returns to the tagged LR with the call-time SP and r4–r7.
The ABI layout abutment shows the wrapper save area ends where `evm_binop`’s begins, so an external
region below the native stack is disjoint from both frames, and product writes cannot disturb the
two words `evm_binop` reads back.
The shared `push_word` contract now covers what both handlers call: a full stack returns status 4
with memory unchanged, and otherwise the helper copies the source word into the slot at
`base + 32*height` and stores the incremented height. The ordered `wordView` form used by the ADD and
MUL proofs is definitionally this helper, so one gate serves both. The contract assumes slot/source
and slot/height disjointness; each handler discharges those from its own frame model. The callee’s
own saves and the `bx lr` transfer are not modeled.
The `evm_binop` wrapper now has both ends: `push {r0, lr}` saves the arithmetic function pointer
and return address at the wrapper SP, and the tail routes a zero status through `evm_succ` to the
tagged continuation or preserves a nonzero status to `evm_halt`. The error branch saves the status
across `pop {r0, r1}` in `r3`, so `evm_halt` receives the original status. Both operands derive from
one frame read at offset 48, so they are exactly 32 bytes apart. The handler projections can now be
placed inside this frame; the pops, arithmetic, and `push_word` calls are composed by contract, and
the `blx`/`bx` register effects and instruction decoding remain open.
The two independent projections of that tail (`ThumbAddExit.tail` and `ThumbBinop.route`) are now
proved to agree on branch selection and `pc`, so neither can be silently wrong about the firmware.
For both ADD and MUL, the ordered body proof is now composed with its exit into one theorem
(`success_to_continuation`): from a running machine and the frame layout, the handler agrees with
the extracted step on the live stack and resumes at the tagged continuation through the body's
final memory. The exit premises are stated over the body's outcome because that memory is what the
tail reads. The underflow side is not composed: `haltFromFrame_short` is already end-to-end.
Instruction-level composition of the full handler remains open.
The extracted SUB loop agrees with the arithmetic digit model and decodes to modular 256-bit
subtraction. The reference and EVM model both use the first popped word as the minuend, so a stack
`[second, top]` produces `top - second`. Successful SUB agrees with the model at gas at least three;
with less gas only the model rejects, and a short stack underflows in both. The extracted forward XOR
loop preserves the unprocessed suffix and produces byte-wise XOR. Its word theorem proves
`decode result = decode a ^^^ decode b`, and the reference/model step agrees on success, underflow,
and the same gas boundary. `CheckedBlock.prepend_sub` and `CheckedBlock.prepend_xor` include both
operations in composed traces. These are extracted-Rust/EVM results; their Thumb helper and handler
composition remain open.
SLOAD is now an explicit host-callback boundary rather than an unproved opcode: the extracted
reference returns `Pending` with the machine unchanged, while `EvmSpec.step` pops the key, charges
its fork/cold-dependent cost, marks the slot warm, and pushes the storage value. The theorem records
that divergence; it does not claim storage equivalence.
NOT is implemented as XOR with the extracted all-`0xff` word. A generalized byte-repeat theorem gives that word
a concrete value, and its decoding is `BitVec.allOnes 256`. The extracted step and model agree on complement,
empty-stack underflow, and successful checked-trace composition. Below three gas only the model rejects NOT.
The firmware's `evm_u256_not` loop and unary handler are not yet covered by this reference/model bridge.
BYTE is proved through the same 32-bit decoder as JUMP: a new theorem equates the model's shift-and-mask
byte selection with the reference's direct array read, so the agreement is unconditional — indices ≥ 32
or oversized yield zero on both sides. Success, short-stack underflow, checked-trace composition, and the
below-three-gas boundary are gated. The firmware's `evm_u256_byte` loop remains a separate Thumb obligation.
EQ and ISZERO scan the big-endian word bytes; the extracted loops decide decoded equality and decoded zero,
and `decode_inj`/`decode_zero_iff` carry those results to `Word.eq`/`Word.iszero`. The reference steps,
the model bridges, both underflow shapes, the out-of-gas boundary, and checked-trace composition are gated.
The firmware's `evm_u256_eqw` and `evm_u256_iszerow` loops remain separate Thumb obligations.
AND and OR reuse a generalized byte-wise forward-loop lemma (`BitwiseReference`); their reference steps, model
bridges, underflow, out-of-gas, and checked-trace composition are gated. The firmware's `evm_u256_and` and
`evm_u256_or` loops remain separate Thumb obligations.
LT and GT compare the big-endian byte lists through one forward scan (`words_lt`); their reference steps,
model bridges, underflow, out-of-gas, and checked-trace composition are gated. The firmware's `evm_u256_lt`
and `evm_u256_gt` loops remain separate Thumb obligations.
SLT and SGT branch on the sign bit of byte 0 (`words_slt`) and otherwise reuse `words_lt`; the sign-bit decode
lemma `msb_decode` and the signed-order lemma `toInt_lt_iff` connect them to `Word.slt`/`Word.sgt`, and the
reference steps, model bridges, underflow, out-of-gas, and checked-trace composition are gated. The firmware's
`evm_u256_slt` and `evm_u256_sgt` helpers remain separate Thumb obligations.
SIGNEXTEND scans the high 31 index bytes, then fills the leading value bytes with the sign replicate;
`SignExtendModel.decode_signextSpec` relates the byte-level result to `Word.signextend`, and the reference
steps, model bridges, underflow, out-of-gas and checked-trace composition are gated. The firmware's
`evm_u256_signextend` helper remains a separate Thumb obligation.
POP discards the top word and advances the bytecode PC; the reference steps and the model bridges for
success, underflow, out-of-gas, and checked-trace composition are gated. The firmware `op_pop` handler
remains a separate Thumb obligation.
PUSH0 (`0x5f`) was missing from the Rust reference (the firmware maps `0x5f` to `op_push` with width
zero and the model supports it from SHANGHAI); the reference now pushes zero, and the success,
pre-SHANGHAI rejection, stack-limit boundary, and checked-trace composition are gated.
PC (`0x58`) was missing from the reference too; it now pushes the low 32 bits of its PC as a big-endian
word (matching the firmware's `evm_push_u32`), and the model agreement holds for PCs below 2^32.
Checked-trace composition is gated.
DUP1..16 and SWAP1..16 are implemented in the reference, matching the firmware's `op_dup`/`op_swap`
index arithmetic and the model's `0x80..0x8f`/`0x90..0x9f` branches. The generic `Vec` index/length
reductions and the extracted `dup` short-stack and success lemmas are proved; the step/unfold lemmas, and the SWAP proofs (reference `swap_underflow`/`swap_success`,
`swap_body`, `reference_swap_underflow`/`reference_swap_exact`) are proved; the model
bridges remain pending.
The extracted RV32 runner fetches and executes programs of XOR, XORI, ORI, and ANDI from PC zero,
including the empty program and the exact 10,000-word limit. It returns the triple slice unchanged.
The final registers reconstruct to the clear execution. Each party can replay its final register file
from its own initial register bytes and the public instruction schedule. The classifier derives that
schedule directly from the program words; no separate schedule-validity premise is needed.
This does not cover transport, memory traffic, secret control flow, or fetch in the Sail model.
On the two-secret register AND path, the extracted helper selects one indexed triple, then calls
the masks and the Beaver gate. Exhaustion returns `ShortTriples` without advancing the cursor.
The extracted AND instruction matches the entire clear register file on both successful paths,
including x0. The public fast paths retain the triple slice. When both normalized operands fail the
public tests, success requires a pointwise valid first triple and returns the remaining suffix.
With an empty slice, private AND returns `ShortTriples` from the extracted step without advancing PC.
For bounded programs mixing those local operations and register AND, the extracted fetch loop now
matches the clear register fold and returns the exact unused triple suffix. One valid triple per
register AND suffices; the proof derives actual consumption from the extracted public tests without
requiring a state-dependent budget from the caller. The public instruction words determine the
schedule and reserve, and the theorem applies to every sufficiently long sequence of ideal samples.
Ideal dealer samples encode as pointwise valid Rust shares. For an isolated Beaver gate, a bijection on
those samples preserves both modeled message directions, the observer’s triple shares, and its actual
extracted output bytes. For two extracted RV32 AND steps that both take the private path, the coupling
preserves the observer’s modeled messages and final register file, including when `rd = x0`. Both runs
return the exact unused triple suffix. For either public fast path, the observer can replay its register
update given the selected operand and its clear word. For a fixed private step, a bijection maps a
fresh ideal sample to the modeled incoming view. That view and the observer’s initial registers
determine its outgoing messages and final registers. These results do not hide the public tests,
justify conditioning on later disclosures, or establish transport privacy.
The ideal MPC simulator replays local computation and gate messages, then simulates opening the selected outputs.
It receives only the observer’s initial shares and the authorized clear outputs, in addition to public inputs.

## 3. Still open

- **EVM:** remaining opcodes and error cases, host callbacks, sentinel and resume semantics, and full firmware simulation.
  ADD transfer proofs start after the helper calls and do not establish the helper ABI.
- **Thumb validation:** full mnemonic coverage and the QEMU, Fox HOL4, and DDI0419 validation matrix remain open.
- **RV32:** the I/M export reuses upstream RV32 platform parameters. XOR preserves the register-file relation.
  Other instructions, fetch, and Sail PC retirement remain open.
- **Ideal MPC:** public branch operands, addresses, and authorized openings still need an explicit leakage policy.
  The Rust reference holds both shares. Fixed scans do not establish ORAM privacy, and the test mixer is not a PRG.
- **OT refill:** deferred as agreed. Neither the dealer model nor the circuit proof implements the refill reduction.
