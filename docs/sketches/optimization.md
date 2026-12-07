# Sketch: threaded dispatch for the Thumb-1 interpreter

Unchanged by the accepted plan in [docs/plans/state-machine-and-mpc.md](../plans/state-machine-and-mpc.md). Threading is still an idea, not a decision. Nothing here has been measured on the RP2040. Where a paper reports a speedup, that number belongs to the machine in the paper. This note does not import it.

The interpreter in `crates/evm-fw/asm/evm.S` is the subject. Registers `r4`–`r7` stay live across handlers: frame, host, code base, and the bytecode program counter. Helpers preserve `r4`–`r7`. There is no gas meter. The caps that matter for this idea are 4KB of code, 6 code-cache slots, and 264KB of RAM, of which the firmware image already keeps a 48KB C stack (`link/rp2040.x`), a 64KB heap (`HEAP_MEM` in `crates/evm-fw/src/main.rs`), the execution pool, and the code arena.

## What the loop already is

`evm_loop` is a token-threaded interpreter with one shared fetch. Token threading, as Anton Ertl describes it and as the Wikipedia article on threaded code summarizes it, stores a small index and maps that index through a table of code addresses on every instruction. Bytecode is the usual form of that index. Bell's 1973 paper is the citation Ertl and Wikipedia give for the direct-threaded technique this sketch wants to move toward; Dewar 1975 is Ertl's citation for the extra indirection of indirect threading. This note uses Ertl's page for those definitions. The CACM articles themselves were not opened.

The body of the loop, after the optional trace hook, is:

```
ldrb r0, [r6, r7]
str  r7, [r4, #84]
adds r7, #1
lsls r1, r0, #2
ldr  r0, =evm_op_table
ldr  r0, [r0, r1]
bx   r0
```

`evm_op_table` is 256 words. Each word is an odd address (`op_add+1` and the rest). The low bit is the Thumb bit. The Cortex-M0+ generic user guide says `BX` and `BLX` take a HardFault when bit 0 of the register is clear, and that `BL` sets bit 0 of `LR` so a later `BX LR` stays in Thumb. Handlers return by branching to `evm_loop+1`, usually through the `DONE` macro, which drops the saved link register and loads that address from a literal pool. `evm_binop` and `evm_unop` do the same return. The opcode byte is decoded again on every instruction: a length check, a byte load, a shift, a table load, and a `BX`, then later another `BX` back into the loop.

That is the same shape as go-ethereum's traced interpreter, which was opened in `core/vm/interpreter.go`: `GetOp`, index a jump table, call `execute`, then `pc++`. That file also has a generated `execUntraced` path, which this note did not read past the comment that it exists. evmone's Baseline interpreter, from the 0.9.0 notes, still walks raw bytecode and dispatches with a computed goto when the compiler allows it. evmone's Advanced interpreter is the closer relative of the idea below. Its README calls the method indirect call threading: analysis builds a table of function pointers, and `advanced_execution.cpp` runs

```
const auto* instr = analysis.instrs.data();
while (instr != nullptr)
    instr = instr->fn(instr, state);
```

Each handler returns the next instruction pointer to one shared call site. Ertl's page calls that shape call threading. It still pays a call and a return. The part worth copying is the one walk that turns bytes into handler pointers. The part that does not transfer is Advanced's precomputed block gas. This interpreter has no gas meter.

## What a translation changes

A bytecode-to-threaded-code translation walks the verified bytes once and emits an execution image. The inner path then follows that image. It does not load the opcode byte, shift it, or index `evm_op_table` again.

The walk is the walk `evm_build_jd` already does. That routine steps a bytecode PC, recognizes `JUMPDEST` (`0x5b`), and when the byte is in `0x5f`..`0x7f` it skips the immediate (`n` bytes, then one more for the opcode). Bytes inside a `PUSH` immediate stay data. A jump into them fails the bitmap in `evm_is_dest` today, and the translator has to keep that true. `CODECOPY` keeps copying the original bytes. Sentinel code (`FE 'SNT'`) is a native id. The translator leaves those bytes alone.

Direct threading, in Bell's sense and in Ertl's writeup, is a sequence of code addresses. A small inner interpreter, which Forth calls `NEXT`, loads the next address and jumps to it. On this core the concrete encoding is:

- The stream is a word-aligned table of the same odd pointers `evm_op_table` already holds.
- The threaded instruction pointer lives in a low register. `r7` is the one the handlers already treat as callee-saved. Thumb-1 `LDR` and `LDM` take a low register as the base, so a high register cannot hold the pointer at the moment of the load.
- `NEXT` pops the next pointer off that stream and branches:

```
ldmia r7!, {r0}    @ r7 not in the list; writeback with the base in the list is unpredictable
bx    r0           @ r0 bit 0 is 1
```

The three-instruction form is the same thing, and it is what Ertl writes in MIPS as load, advance, jump:

```
ldr  r0, [r7]
adds r7, #4
bx   r0
```

`ADD PC, PC, Rm` is in the Cortex-M0+ technical reference manual's instruction table. It adds an unshifted register to the aligned PC of that `ADD`. There is no shifted-register form, and the base is PC. A stream of absolute handler addresses has to work from every handler's return site, so the branch that matches the stream is `BX` of a register. `ADR` only writes a PC-relative address into a low register.

Two placements of `NEXT` are worth sketching. A trampoline is one copy: the handler branches to it, and it does the load and the `BX`. Expanding the same two or three instructions in the success path of `DONE` (the macro already expands a return into every handler that uses it) leaves a single `BX` from one handler to the next. Ertl's threaded-code page recommends the copied form on cores with a branch target buffer, because one shared indirect branch is where those predictors miss. The Cortex-M0+ technical reference manual describes a prefetch of at most 32 bits. Joseph Yiu's note describes the two-stage pipeline. The manual's programmers' model does not describe a branch target buffer. Ertl and Gregg, writing about processors that lack that buffer, treat the useful effect as fewer dispatch branches. This sketch has no measurement of either placement. The trampoline is the smaller experiment. The copied form is the one that matches direct threading's usual `NEXT`. The `DONE` failure path still branches to `evm_halt+1`.

`r7` stops being the bytecode PC. The frame already has a PC slot at offset 84, and the loop already stores there. The bytecode PC has to keep living in that slot, or in a word carried beside the pointer, because several handlers re-read the opcode at `pc-1` or push `pc`:

- `op_push`, `op_dup`, `op_swap`, and `op_log` load the opcode byte from `[r6, r7-1]` to recover the width or the stack slot.
- `op_pc` pushes `r7-1`.
- `op_jump` and `op_jumpi` assign `r7` from a checked destination.

A first cut can leave immediates in the original bytes. The stream then contains one pointer per real instruction, the `PUSH` handler reads `[r6, bytecode_pc]` and advances the frame slot by `n`, and `NEXT` advances `r7` by one word. A later cut can split `PUSH1`..`PUSH32`, `DUP1`..`DUP16`, `SWAP1`..`SWAP16`, and `LOG0`..`LOG4` into their own handlers and carry the immediate in the stream after the pointer, which is the literal-in-the-thread pattern in the Wikipedia article. The split frees the code base from the inner path. It is a larger handler change.

Jumps need a map from a bytecode PC to a stream address. `evm_take_jump` already checks the bitmap and then sets the PC. After that check succeeds, it would load the stream address recorded for that PC. The bitmap test stays. The destination is a stack value, so the translator cannot delete the check. The stream also needs a final word that stops, covering the implicit stop at the end of the bytes. `JUMPDEST` can remain a one-instruction handler that only performs `NEXT`. Dropping those no-ops from the stream is a later idea, and only if the jump map sends a valid destination to the following real instruction.

The trace hook (`EvmHost.trace` at offset 24) receives the bytecode PC and the opcode. A threaded call can stay on `evm_loop` while the hook is installed. That keeps the hook honest without teaching `NEXT` to synthesize an opcode byte.

## Subroutine threading, and why it waits

Subroutine threading, in Ertl's terms, is a stream of native calls. The handler returns, and the next call is the next instruction. It is the technique Mecrisp-Stellaris uses on Cortex-M, including M0: `call,` compiles a call, and the return is a return opcode. Mecrisp compiles into flash, where the caller and the callee are in the same region and the branch can reach. Wikipedia records Ertl's remark that subroutine threading is usually slower than direct threading, and also records later tests where the winner depends on the CPU. Those tests are not this core. The reasons to postpone subroutine threading here are about encodings and addresses.

On Cortex-M0+ the call instruction is `BL`. The technical reference manual lists it as a 32-bit Thumb instruction, together with `DMB`, `DSB`, `ISB`, `MRS`, and `MSR`. The generic user guide gives `BL` a range of −16 MB to +16 MB, a conditional `B` a range of −256 to +254 bytes, and an unconditional `B` a range of −2 KB to +2 KB. The call encoding is the 32-bit `BL`. Each threaded instruction is four bytes, the same width as a direct-threaded pointer.

`BL` also writes `LR`. `DONE` currently pops that saved link into `r1` and throws it away. A subroutine-threaded handler would have to return through it (`POP {PC}`), and a taken `JUMP` would have to abandon it and `BX` to the stub for the destination. The taken jump is a register branch again.

The range fails for a structural reason on this chip. The RP2040 datasheet maps execute-in-place flash at `0x10000000` and SRAM at `0x20000000`. The gap is 256 MB. A `BL` in a stub written into SRAM cannot encode a branch to a handler that stays in flash. The 16 KB XIP-cache-as-SRAM window at `0x15000000` is also outside ±16 MB of the flash window, and the datasheet says using that window requires the cache to be disabled. The arrangement that would make `BL` reach is to copy the handler bodies into the same SRAM as the stubs. That duplicates the interpreter into the RAM this image is already short of, and it executes a copy of the handlers. Direct threading stores data. `BX` of an absolute odd pointer reaches a handler in flash from a table in SRAM.

## Why native emission stays a poor fit

A native emitter would generate Thumb instructions for each opcode. The user has already set that aside. The concrete pressures, if a later agent is tempted, are these.

Four low registers are already assigned, and the arithmetic that sets flags only operates on `r0`–`r7`. `r0`–`r3` are the scratch the handlers and the AAPCS-style calls already burn. `r8`–`r12` can be moved and, in the high-register `ADD`, added, and they are a poor home for a 256-bit temporary. The software routines in `arith.S` exist because this core has no `SDIV` and no `UDIV`. An emitter would call those same routines or rewrite them. The technical reference manual's 32-bit instructions do not include `MOVW` or `MOVT`, so a 32-bit address or constant is a PC-relative literal load. The handlers already emit `.ltorg` because that load has a short forward reach. Generated code would need pools of its own, spliced in every time the reach runs out. Conditional branches reach a few hundred bytes. A `JUMPI` lowered to a native conditional branch has to become a short branch around a long branch as soon as the target is farther than that.

The RP2040 datasheet describes the XIP cache as 16 KB, two-way, one cycle on a hit, and only for flash accesses. SRAM may hold code or data. Handlers that stay in the firmware image stay in flash, which is the region that cache covers. A pointer table in SRAM is ordinary data loads. Generated native code either occupies SRAM, which is the scarce resource, or has to be programmed into flash at runtime. Ertl describes native code as what you get by starting from subroutine threading and then inlining. Piumarta and Riccardi's selective inlining concatenates handler bodies into new machine code. Both of those are native emission. They are out of the idea this sketch recommends trying.

The proof story is the other half. The handlers are the assembly a later proof would cover. A stream of pointers into those handlers leaves the handler bytes alone. An emitter produces new instruction bytes, and the proof would have to cover the emitter's output.

## Ideas that compose with a stream

These are sketches on top of direct threading. They are not ordered, and none of them has a measurement here.

Static superinstructions. Ertl and Gregg's EuroForth 2003 paper distinguishes a static superinstruction (a handler written ahead of time for a pair or a triple, selected when the stream is built) from a dynamic one (handler bytes copied together at translation time). The dynamic kind is the native-emission idea above. The static kind is another assembly handler, still in the image, and the translator emits one pointer where it used to emit two. The `DONE` path runs once for the pair. On a core without a branch target buffer, Ertl and Gregg's own discussion says the effect to expect is the missing dispatch, plus whatever stack traffic the fused handler can avoid. They also say they had not measured that case on the simple cores they had in mind. This note does not invent the missing measurement.

The Solidity fixtures in this tree are the workload to look at. The counts below are static occurrences in those nine runtime blobs. An execution profile is a separate measurement, and this note does not have one. Every blob contains `PUSH1 0xe0` followed by `SHR`. `0xe0` is 224, the selector shift. `PUSH1` or `PUSH2` followed by `JUMPI` is common in the same blobs, and so is `PUSH1 0x40` followed by `MSTORE` (the free-memory pointer). Across the nine blobs the most common `DUP`/`SWAP` adjacencies include `DUP1; PUSH4`, `SWAP2; SWAP1`, `DUP1; SWAP2`, and `DUP1; ISZERO`. An agent who adds a superinstruction should count executed pairs on the QEMU suite before writing the handler. A handful of static handlers is the scale Ertl and Gregg describe for Gforth (they mention a set of 27). A generated family of every pair is a different project.

Top of stack in a register. Ertl's PLDI 1995 paper, cited from his threaded-code page, is about keeping the top of a stack-machine stack in a machine register so a following instruction does not reload it. Doing that here means freeing a low register. `r5` (host) is only needed at `SLOAD`, `SSTORE`, `KECCAK`, calls, queries, and logs, so spilling it around those calls is one candidate. `r6` (code base) becomes a candidate if immediates move into the stream. Parking the top of stack in `r8` still requires a move into a low register before the 256-bit helpers. This is a second idea, after the stream exists, and only if a register actually comes free.

`JUMPDEST` checks. The bitmap is already built by the same walk as the translator, and `evm_is_dest` already tests it. Specializing the check means storing, during that walk, the stream address of each valid destination, so a successful bit test is followed by a load. The test itself remains. Caching the 512-byte bitmap beside the code slot would also stop `evm_exec` from rebuilding it on every call. Today the pool holds four copies, one per depth. A cached bitmap is a small idea and does not depend on threading.

The translated form sits next to the code cache. `CodeArena` is six slots of 4096 bytes (`CODE_SLOTS`, `MAX_CODE`). A stream cached there is reused across calls to the same account, which matches the way code is already cached. One 32-bit pointer per code byte is 16 KB for a contract that fills the cap. Six such images are 96 KB. Real streams are shorter, because `PUSH` immediates are not entries. A jump map indexed by bytecode PC is a second allocation: a pointer per code byte is another 16 KB at the cap, and a 16-bit stream index per code byte is 8 KB at the cap. Sizing both to the cached `len`, and giving up on the stream when a shared budget is exhausted, is the allocation that fits this image. Falling back is the existing loop, which stays correct.

The objects already reserved, from the source constants, are 61696 bytes for `ExecPool` (memory, stack, return buffers, scratch, aux, and jumpdest bitmaps, times depth 4), 24 KB for the code arena, 64 KB for `HEAP_MEM`, and 48 KB for the C stack. That is about 196 KB of the 264 KB before `Machine` and the rest of BSS. A static reservation of 96 KB for six full-size pointer images does not fit in the gap that arithmetic leaves. This note did not read a linker map. Reading one is the check before anyone reserves a budget.

## The proof boundary

Two placements of the translator are worth keeping open. They are different proofs, and this sketch does not choose.

Inside the boundary, the translator is part of what a later proof covers. The obligations follow from the walk above. Instruction boundaries match the `PUSH`-skip rule in `evm_build_jd`. Each emitted word equals the `evm_op_table` entry for that opcode, low bit set. A destination that passes the bitmap lands on the stream word for that bytecode PC. Immediate bytes are never loaded as opcodes. An invalid opcode still reaches `op_invalid`. `PC`, `CODECOPY`, and the trace hook observe bytecode positions and original bytes. The handlers stay the proved routines. `NEXT` is small enough to sit in the same proof as the handlers.

Outside the boundary, `evm_loop` over the original bytes remains the interpreter a proof talks about. The stream is an unverified fast path. A switch turns it off. A disagreement between the two paths is a bug in the fast path. The translator can be written, tested against the QEMU suite, and left unwound from the proof until someone wants the stronger statement. The handlers are still the same routines. What the proof does not cover is the claim that the stream is a faithful image of the bytes.

## Other cores

Another sketch covers the chips. The dispatch difference is short.

Cortex-M33 (Thumb-2, as on RP2350) adds `TBB` and `TBH`, which the Cortex-M33 generic user guide describes as PC-relative branches through a table of byte or halfword offsets. Those help a central opcode switch. A direct-threaded `NEXT` is still a load and a `BX`. `B.W` and `BL` reach ±16 MB. `MOVW`/`MOVT` build constants without a nearby literal pool. The flash window and the SRAM window are still hundreds of megabytes apart on that chip's map, so a `BL` stub in SRAM still cannot reach a handler left in flash. Direct threading carries an absolute address and branches with `BX`, which crosses that gap.

Hazard3 on RP2350 is RV32IMAC with the C extension, from the RP2350 datasheet. `jalr` adds a signed 12-bit immediate to a register and jumps. There is no Thumb bit, so a stream entry is a plain address. `NEXT` is a load, an add to the pointer, and `jalr` with the destination register zero (`jr`). Compressed `jal` reaches ±2 KB and the 32-bit form reaches ±1 MB, which is still short of the flash-to-SRAM gap, so subroutine threading has the same reach problem unless the handlers move next to the stubs. `jalr` takes the target from a register, and the gap does not limit it. Thirty-one integer registers, and the M extension's divide, change the register-pressure story for a native emitter. They do not change the recommendation to try a pointer stream first.

## Milestones an agent could pick up

Each of these stops at a testable point. None of them is a commitment to the later ones.

1. A translator only, in the host language, run on the fixtures and on the QEMU suite's code. It checks its boundaries against `evm_build_jd` and its pointers against `evm_op_table`. It does not change execution. Sentinel code is left alone.

2. A `NEXT` trampoline, or a `DONE` expansion, and a straight-line bytecode whose `PUSH`/`DUP`/`SWAP`/`LOG`/`PC` handlers read the bytecode PC from the frame. Compare results with `evm_loop` on the existing suite. The comparison is the measurement. This document does not set a cycle target.

3. `JUMP` and `JUMPI` through the existing bitmap plus a map built in step 1. The `PC` opcode still pushes the bytecode PC. While the trace hook is set, execution stays on the byte loop.

4. Store the stream beside a code-cache slot, sized to the real instruction count, out of one budget. If the budget is exhausted, that contract runs on `evm_loop`. `CODECOPY` still reads the original bytes.

5. One static superinstruction, chosen after counting pairs that actually execute, written as assembly next to the other handlers.

6. Before any of this is described as part of a verified interpreter, write down which of the two proof placements it is under.

## Sources opened

Consulted 7 December 2026.

- M. Anton Ertl, "Threaded Code", https://www.complang.tuwien.ac.at/forth/threaded-code.html — direct, indirect, token, subroutine, and call threading; the `NEXT` sequence; the shared-`NEXT` remark and its dependence on a branch target buffer. Cites Bell 1973 and Dewar 1975, and gives the abstract of Ertl's PLDI 1995 stack-caching paper.
- "Threaded code", Wikipedia, https://en.wikipedia.org/wiki/Threaded_code — token threading as a bytecode-and-table dispatch; operands carried in the thread; the note that subroutine-versus-direct rankings depend on the CPU.
- M. Anton Ertl and David Gregg, "Implementation Issues for Superinstructions in Gforth", EuroForth 2003, http://www.euroforth.org/ef03/ertl-gregg03.pdf — static versus dynamic superinstructions, and the remark that cores without a branch target buffer do not benefit from replicating `NEXT`.
- Ian Piumarta and Fabio Riccardi, "Optimizing direct threaded code by selective inlining", PLDI 1998, https://www.piumarta.com/papers/pldi98-opt.pdf — concatenating handler bodies into new code. Cited here as the technique this sketch keeps off the first experiment.
- Cortex-M0+ Technical Reference Manual, ARM DDI 0484, instruction-set summary — no `IT`; `BL` is one of the few 32-bit instructions; `ADD PC, PC, Rm`, `BX`, and PC-relative `LDR` are in the zero-wait-state cycle table; prefetch limited to 32 bits. The cycle numbers in that table are for a zero-wait-state system. They are not a measurement of this interpreter, and they do not include XIP waits.
- Cortex-M0+ Devices Generic User Guide, "B, BL, BX, and BLX" — branch ranges, and the HardFault when bit 0 of a `BX`/`BLX` register is clear.
- Joseph Yiu, "Optimizing a processor design for low power control applications" — the Cortex-M0+ two-stage pipeline description used above.
- RP2040 datasheet, https://pip-assets.raspberrypi.com/categories/814-rp2040/documents/RP-008371-DS-2-rp2040-datasheet.pdf — 264 KB SRAM at `0x20000000`, XIP flash at `0x10000000`, 16 KB two-way XIP cache, cache-as-SRAM at `0x15000000` only while the cache is disabled.
- RP2350 datasheet, Hazard3 section — `jal` and `jalr` ranges and encodings.
- Cortex-M33 Devices Generic User Guide, "TBB and TBH".
- evmone README, https://raw.githubusercontent.com/ipsilon/evmone/master/README.md — Advanced interpreter described as indirect call threading. The loop itself is in `lib/evmone/advanced_execution.cpp` on the master branch. The 0.9.0 changelog notes Baseline's computed-goto dispatch.
- go-ethereum `core/vm/interpreter.go` on master — the traced jump-table loop, and the existence of a generated untraced path.
- Mecrisp-Stellaris README (https://codeberg.org/Mecrisp/mecrisp-stellaris) and the folkdoc page "Forth Variants" (https://mecrisp-stellaris-folkdoc.sourceforge.io/forth-variants.html) — subroutine-threaded native Forth on Cortex-M, including M0, compiling calls into memory where the branch can reach.
- This tree: `crates/evm-fw/asm/evm.S` (`evm_loop`, `DONE`, `evm_op_table`, `evm_build_jd`), `crates/evm-rt/src/limits.rs`, `crates/evm-rt/src/abi.rs`, `crates/evm-rt/src/machine.rs` (`CodeArena`, `ExecPool`), `crates/evm-fw/src/main.rs` (`HEAP_MEM`), `link/rp2040.x`, and the runtime fixtures under `fixtures/`.
