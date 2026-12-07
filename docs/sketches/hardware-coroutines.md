# Hardware coroutines

The accepted wait path is the pending-status state machine in [docs/plans/state-machine-and-mpc.md](../plans/state-machine-and-mpc.md), plus the event scheduler in that file. The fiber below is the research that justified rejecting a second stack. It is not the path to implement. Figures were checked on 7 December 2026.

## What the firmware is today

`evm_exec` in `crates/evm-fw/asm/evm.S` is the only assembly entry. It is ordinary Thumb-1, assembled for Cortex-M0+ (`-mcpu=cortex-m0plus -mthumb`). For the whole walk of a frame it keeps `r4` as the `EvmFrame`, `r5` as the `EvmHost`, `r6` as the code pointer, and `r7` as the program counter. The prologue is `push {r4-r7, lr}` plus a 4-byte pad so the stack stays 8-byte aligned at every `bl`. Opcode handlers call back into Rust with `blx` through the function pointers on `EvmHost`: `sload`, `sstore`, `keccak`, `call`, `query`, and `log`. Those pointers are synchronous `extern "C"` functions. They return an `i32`, and the assembly continues.

The Rust side of a nested call is the allowed re-entry. `ffi_call` runs the child by calling `evm_exec` again, down to `MAX_DEPTH` (4). The README states the rule that sits next to that path: the fetch callback and the storage callback must not re-enter the interpreter. Only the internal call path does. A sentinel (`FE 53 4E 54` plus a big-endian native id) is still verified, then dispatched to a Rust `NativeFn` registered on the machine. That function is also synchronous.

The image under test is a QEMU MPS2-AN385 build, linked at address 0 by `crates/evm-fw/memory.x`, with a 48KB C stack. `scripts/qemu.sh` runs that image. `link/rp2040.x` is the real-device map (flash at `0x10000000`, 264KB RAM, the same 48KB stack). Neither image contains the RP2040 second-stage bootloader. The firmware under test is a QEMU image, and there is no wired board in this tree.

The pools are sized in `crates/evm-rt/src/limits.rs`. One `ExecPool` level is the EVM memory (8192), the operand stack (128 words, 4096 bytes), the return buffer (2048), scratch (384), aux (192), and the jumpdest map (512). That is 15424 bytes. Four levels are 61696 bytes. The code arena is six slots of 4096 bytes, 24576 bytes. `crates/evm-fw/src/main.rs` reserves a 64KB `embedded-alloc` heap. Those three reservations plus the 48KB stack are 200960 bytes of the 264KB SRAM, before `Machine`, the firmware `World`, and the rest of `.bss`. The operand stack and the EVM memory live in the pool. They are separate from the C stack. The C stack is what holds `evm_exec`, the nested host frames, keccak, the Merkle check, ChaCha20-Poly1305, and any precompile that runs during a call.

## Embassy as it stands

Embassy is the usual RP2040 async runtime, and it is stackless. On 7 December 2026 the current crates.io releases are `embassy-rp` 0.10.0 and `embassy-executor` 0.10.0, both published on 20 March 2026. The `embassy-rp` changelog dates that release 10 March 2026. The executor allocates each task as a static future, just large enough for the state that lives across `.await`. It does not give a task a stack. `embassy-rp` enables its own executor with `executor-thread` or `executor-interrupt`, including a multicore-aware pender so one core can wake the other. The thread-mode executor runs in thread mode and sleeps with `WFE`, woken by `SEV`. The interrupt executor polls tasks from an interrupt so they can preempt thread mode.

The Embassy book describes the contract that matters here. A task runs until it returns `Poll::Pending`. The executor can then poll something else, or sleep. A blocking call inside a task holds the executor until the call returns. Embassy's own discussion of blocking drivers (issue 2016, October 2023) says the same thing in practical terms: a blocking HAL call inside a task is acceptable when the wait is short, and a driver that must not stall the rest of the system belongs in its own task, possibly on another executor priority, with a channel in front of it. DMA is the case the book treats as the reason to be async. GPIO is the case it treats as fine to do inline.

`embassy-rp` already has the peripheral the storage path would wait on. `Flash::read` in async mode programs the XIP stream and a DMA channel, and the future completes from the DMA interrupt. The async `erase` and `write` implementations on the same driver call `blocking_erase` and `blocking_write`, which run the ROM flash routines from RAM via `in_ram`. A later agent should re-read `embassy-rp/src/flash.rs` before depending on that split, and the split is what the tree showed when this sketch was written. An erase or a program of the on-board flash stalls execute-in-place for as long as the flash is busy. The CPU can fetch the erase routine from SRAM. Every other instruction fetch that still targets the flash window waits until the program or erase finishes.

RP2040 itself, from the datasheet: two Cortex-M0+ cores, 264KB SRAM in six banks at `0x20000000`, no on-chip flash, execute-in-place from an external QSPI device in a window at `0x10000000`. The core configuration in datasheet section 2.4.1.2 includes an MPU with eight regions, a single-cycle multiplier, and SysTick. It has no floating-point unit. The 32-bit Thumb instructions on this core are `BL`, `DMB`, `DSB`, `ISB`, `MRS`, and `MSR`. `MRS` and `MSR` can read and write `MSP`, `PSP`, and `CONTROL`.

## Stackful crates, and the target they miss

The interpreter is `thumbv6m-none-eabi`. A fiber crate is useful here only if it builds for that target and only if it can suspend from inside a host callback. These are the crates that come up. Versions are the ones on crates.io or the upstream tree on the day of this sketch.

`embassy-executor` 0.10.0 is the runtime to sit inside. Its tasks are futures. It is the stackless half of the problem, and it does run on RP2040.

`embrio` (`Nemo157/embrio-rs`) is an early embedded executor from 2019–2020, with an `#[embrio_async]` macro that desugared `async fn` for `no_std` before that desugaring was standard. The Polymer keyboard firmware used it. It is stackless. It is not a fiber library, and it is not a current RP2040 runtime. This sketch found it as a git dependency, and the crates.io page for the name `embrio` did not resolve.

`stacker` (and the `psm` crate it stands on) manipulates a thread stack so a hosted program can grow it in segments. The `psm` platform table lists `thumbv6` and `thumbv7` as unknown for "available", "tested", and "callstack". The row does not name `thumbv6m-none-eabi`. There is no tested Cortex-M0+ port to build on.

`corosensei` 0.3.4 (24 May 2026) is a real stackful coroutine crate, used widely on hosted targets, and its README marks 32-bit ARM ELF, including bare metal, as supported. The build script comments that `thumbv6m-none-eabi` is the Thumb target without Thumb-2, and `src/arch/arm.rs` has a Thumb-1 instruction path. The same file's clobber lists name the VFP registers `d8` through `d15` with no feature gate. This target has no VFP, so that backend does not compile for `thumbv6m-none-eabi` as published. `DefaultStack` also requires `std`. The safe `Stack` trait asks for a guard page. RP2040's MPU has eight regions, so a guard region is possible in hardware, and the crate's default stack is still an operating-system allocation. `corosensei` is a reference for how a stackful coroutine suspends from an arbitrary frame. Published 0.3.4 does not support `thumbv6m-none-eabi`.

`cortexm-threads` 0.1.1 (October 2020) does ship `thumbv6m-none-eabi.s` and describes itself as context switching for Cortex-M0, M0+, M3, M4, and M4F. The author marks it as a learning project to be used at the user's risk. The switch is preemptive: SysTick pend `PendSV`, the handler saves `r4`–`r7` with `stmia`, moves `r8`–`r11` down through those low registers, and returns with the exception code `0xFFFFFFFD` so thread mode resumes on `PSP`. That save sequence is the right shape for this ISA. The scheduler around it is a second scheduler. Running it beside embassy would put two owners on `PendSV`, SysTick, and `CONTROL`.

The `setjmp` crate 0.1.4 binds C `setjmp` and `longjmp` through `libc` and bindgen. Its README says that even careful use is likely undefined behavior in Rust: the language has no `returns_twice` attribute, and a jump skips destructors. `thumbv6m-none-eabi` has no libc `setjmp`. The crate does not support this target.

Nothing in that list is a maintained fiber that documents a tested `thumbv6m-none-eabi` port and that can park from a host callback back into an embassy executor. The fiber in this sketch is a small Thumb-1 switch written for this image, using the `cortexm-threads` save shape as the worked example of the high registers. That is the idea. It is a later piece of code, and this file does not contain it.

## One board slice

The slice is a Raspberry Pi Pico, the board without the radio. The datasheet gives it an RP2040 and 2MB of Winbond W25Q16JV flash. The Pico SDK board header `boards/pico.h` sets `PICO_FLASH_SIZE_BYTES` to `2 * 1024 * 1024` and selects the `W25Q080` second stage (`PICO_BOOT_STAGE2_CHOOSE_W25Q080`), which is the stage2 that SDK ships for this board. A Pico image in this tree has to gain that stage2. `link/rp2040.x` already places flash at `0x10000000` and RAM at `0x20000000` for 264KB.

The same header, and the getting-started guide, fix the pins this slice is allowed to name:

- UART0 TX is GP0, header pin 1. UART0 RX is GP1, header pin 2. The getting-started guide's serial monitor uses 115200 baud.
- I2C0 SDA is GP4 and I2C0 SCL is GP5.
- SPI0 SCK is GP18, TX is GP19, RX is GP16, and CSn is GP17.
- The user LED is GP25. GP23 is the SMPS mode pin, GP24 senses VBUS, and GP29 senses VSYS.

Those four GPIO pins stay with the board. The slice does not use them for the sensor or the bus. A Pico W is a different board: its datasheet wires GP23, GP24, GP25, and GP29 to the CYW43439, and the user LED is a GPIO on that radio. This slice stays on the Pico.

Storage for the slice is the on-board flash past the program image. The linker map is 2048KB. The program, the Merkle root, and the stage2 occupy the front of that window. Account records and fetched code live at a fixed offset after a link-time end symbol, so a rebuild that grows the image fails the link when it collides with the store. A storage read and a code fetch go through `Flash::read`: the offset and the buffer are 4-byte aligned, the future waits on the XIP-stream DMA, and the host callback copies the record out when the future completes. Writes and erases use the driver's RAM-resident routine and hold the CPU, and they stall XIP, for the length of the operation. The await point in this slice is the read. The write stays a synchronous host call whose cost is that stall.

An external SPI NOR on the SDK's SPI0 pins (SCK GP18, TX GP19, RX GP16, CS GP17) is the same slice with the store moved off the XIP device. Embassy's async SPI transfer can then suspend on both the read and the write. Instruction fetch stays on the on-board flash, on a different bus from the store. The first build uses the on-board region. The SPI part is the change to make when a store write has to yield.

Logs from the `log` callback go out UART0 as one line per `LOG` opcode, GP0 and GP1 as above. USB CDC on the board's micro-USB is the same log with no extra wires, and it costs the USB device stack and the 4KB USB DPRAM. UART is the log this slice builds. USB CDC is the later substitution when a cable is the console.

One native contract is enough. A sentinel with a new allowlisted id, still under the Merkle or custom check, registers a `NativeFn`. The function reads one register from an I2C device wired to I2C0 on GP4 and GP5 and returns those bytes as an EVM word. This sketch names no sensor part. The native is the host path that waits on an async I2C transfer. A GPIO read is a single SIO load and can stay a normal function beside it. The I2C read is the one that has to suspend.

`embassy_rp::multicore::spawn_core1` can put a second executor on core 1, with its own stack. This slice keeps the interpreter and the executor on core 0. The second core is a later place to move a blocking flash write, once the fiber exists and the RAM budget is measured.

## The mismatch

An embassy task is a state machine the compiler builds from `.await` points. The executor polls it on the main stack (`MSP`, the `cortex-m-rt` stack). Locals that live across an `.await` are stored in the future, in a static, and the C stack frame of `poll` is gone when the task returns `Pending`.

`evm_exec` is the opposite shape. A storage opcode does `blx` to `sload` and expects that call to return, with `r4`–`r7` intact and the result word in the scratch buffer. Under that `blx` the Rust host may be several frames deep, and a `CALL` opcode adds another `evm_exec` on the same stack, which may `blx` again. The program counter the assembly cares about is in `r7` and in the stacked return addresses. There is no `.await` inside Thumb. A future cannot be suspended from the middle of `blx` by writing `Poll::Pending` in Rust, because the assembly caller is still on the stack waiting for the `i32`.

A storage fetch that must wait for flash DMA therefore has nowhere to put the `.await`. Writing `.await` in the callback splits the callback into a future, returns from `poll` at the await point, and tears down every frame above it, including `evm_exec`. When the DMA interrupt fires, the executor polls the future again and the interpreter is no longer there. The registers and the return address into `op_sload` were in the torn-down stack.

Blocking inside the callback does compile, and it keeps `evm_exec` unchanged. It also holds the executor for the whole wait. The Embassy book states the consequence: the executor regains control only when the task yields. A DMA read of a 33-byte or 61-byte storage record is a short wait. A code fetch of up to 4096 bytes, an I2C sensor read, and a flash erase are long enough that UART, USB, and any other task stall with them. The flash erase is the sharp case, because the async API still runs the blocking RAM routine, and XIP is stalled for every fetch on both cores while it runs.

## The fiber

Rejected. A second region the size of the current interpreter stack does not fit beside the pool, the code arena, and the heap. The text below is why that was checked.

The idea that keeps `evm_exec` as it is: run one transaction on a dedicated stack, and switch that stack with the executor's stack at the moment a host callback would have awaited.

There is one fiber for one `Machine`. `transact` is the entry that starts it. The fiber stack holds `transact`, `exec`, `evm_exec`, every nested `evm_exec` up to depth 4, the host callbacks, and the native function. The EVM operand stack and the EVM memory stay in `ExecPool`. The fiber stack is a C stack, the same role the 48KB stack plays today.

A host callback that needs I/O copies the request into a buffer that lives for the whole park (a field on the fiber, or a slot in the callback frame, which is on the fiber stack and so stays allocated). It then calls a Thumb-1 `fiber_park`. `fiber_park` saves the callee-saved registers and the fiber's stack pointer, switches back to `MSP`, and returns to the embassy task that resumed the fiber. That task returns `Poll::Pending`. The executor runs other tasks. The DMA or I2C future lives in that task, in the ordinary embassy way. Its destination is the buffer the callback prepared. When the future completes, the same task calls `fiber_resume`. Resume switches to the fiber stack, restores the registers, and returns from `fiber_park` into the callback. The callback finishes and returns the `i32` to the `blx` in `evm.S`. From the assembly, the host function returned normally.

Each of those Rust-visible calls returns once. `fiber_resume` returns to the task when the fiber parks or finishes. `fiber_park` returns to the callback when the task resumes the fiber. The assembly switch is what makes those two returns land on different stacks. That is a normal AAPCS return on each side: callee-saved registers preserved, caller-saved registers dead at the call. It is the setjmp shape in the processor, and it is an ordinary call to LLVM, which is why this sketch prefers a purpose-built switch over the `setjmp` crate.

### What has to be saved on ARMv6-M

Thread mode has two stack pointers. Handler mode always uses `MSP`. `cortex-m-rt` and the embassy thread executor run in thread mode with `CONTROL.SPSEL` clear, so their stack is `MSP`. The fiber runs in thread mode with `SPSEL` set, so its stack is `PSP`. A write to `CONTROL` is followed by an `ISB` before the new stack pointer is used. `MRS` and `MSR` are the instructions that touch `MSP`, `PSP`, and `CONTROL` on this core.

While the fiber is running, an interrupt stacks its frame on `PSP` and the handler body runs on `MSP`. The hardware frame is eight words: `r0`, `r1`, `r2`, `r3`, `r12`, `lr`, the return address, and `xPSR`. This core has no FPU, so the frame has no floating-point extension. The handler returns with the usual exception return and the fiber continues. The fiber stack keeps 32 bytes free for that frame, plus the extra word the hardware pushes when it has to force 8-byte alignment. Once the fiber is parked, `SPSEL` is clear and new interrupt frames land on `MSP`. The park itself is a thread-mode switch of `SPSEL`. The resume path is a normal return into the embassy task, which is polling on `MSP`.

The AAPCS callee-saved registers on this target are `r4`–`r11`. `r9` is a normal callee-saved register on `thumbv6m-none-eabi`; this target leaves the platform register free. `lr` has to be saved as well, because the park must return to the callback later, and a cooperative switch has no hardware frame doing that save. `r8`–`r12` and `lr` (`r14`) are real registers on the M0+. Thumb-1 `push` and `stmia` take only `r0`–`r7`. `push` and `pop` can also include `lr` or `pc`, which is how `lr` is saved in one instruction. `r8`–`r11` move through a low register with the high-register form of `mov` (`mov r4, r8`, `mov r8, r4`). Those encodings are 16-bit. The saved return address has to keep bit 0 set so the later `bx` stays in Thumb. A `bl` already sets that bit in `lr`. The interpreter itself does the same thing when it re-enters the loop with `ldr r0, =evm_loop+1`.

The save, sketched as the shape and as a picture of the instructions, looks like the `cortexm-threads` PendSV sequence with `lr` added, because nothing has stacked `lr` for us:

```
@ Called on the fiber, SP is PSP, SP 8-byte aligned on entry.
push {r4-r7, lr}       @ 5 words
mov  r4, r8
mov  r5, r9
mov  r6, r10
mov  r7, r11
push {r4-r7}           @ 4 words
sub  sp, #4            @ pad: 9 words plus 1 keeps the saved SP 8-byte aligned
mov  r0, sp            @ r0 is the fiber pointer to restore
@ store r0 to the fiber record, load the executor's MSP,
@ clear CONTROL.SPSEL, isb, and bx to the lr that fiber_resume saved on MSP
```

The resume reverses it: set `PSP` from the saved pointer, set `SPSEL`, `ISB`, drop the 4-byte pad, pop `r4`–`r7` and move them back to `r8`–`r11`, then pop `{r4-r7, pc}`. The first entry onto a fresh fiber plants a fabricated frame whose `pc` is the fiber's start function, with bit 0 set, and whose stack pointer is the top of the region, 8-byte aligned. `cortexm-threads` is the published Thumb-1 example of the `mov`/`stmia` half. The pad, the saved `lr`, and the `SPSEL` switch are the parts a cooperative park adds.

Interrupts are masked across the dozen instructions that swap `SPSEL`, and nowhere else. A DMA interrupt that fires during the swap would stack a frame onto whichever pointer is current and then run the handler on `MSP`.

### RAM

The fiber stack has to be large enough for the deepest thing the host already does on the 48KB stack: four nested `evm_exec` frames, the Rust around them, keccak, Merkle verification, ChaCha20-Poly1305, and a precompile. The pool already holds the EVM memory and the operand stack. The fiber holds C frames. The honest starting size is the current 48KB, then a watermark on QEMU, then a cut.

The main stack can shrink once `evm_exec` no longer runs on it. What remains on `MSP` is embassy poll frames, interrupt handlers, and the USB or UART stack. That is a few kilobytes if the tasks are actually async, and it is large again if a task keeps a big buffer on the C stack across a call. Embassy issue 4367 is the reminder: locals that live across `.await` sit in the future, in static memory, and the gap between `.bss` and the end of RAM is the main stack.

A second 48KB stack on top of the existing one overruns the chip. The pool, the code arena, the 64KB heap, and one 48KB stack are 200960 bytes. Of the 264KB SRAM, about 68KB remains, and the current image already puts `Machine`, the firmware `World`, and the rest of static RAM there. The affordable shape is a swap. The fiber takes the tens of kilobytes the interpreter uses, and `_stack_size` in the link script drops to the executor's measured need. The register save itself is 40 bytes on the fiber stack per park. The RAM cost that matters is the second region, and it fits when it takes the place of the current interpreter stack.

## The other idea: a pending status and a state machine

This is the chosen wait path. The plan file states the suspend rule, `ST_PENDING`, and the two schedulers that share one pool. The paragraphs below are the original cost argument.

A second idea is to change the host ABI so a callback can return a pending status, and to rewrite the interpreter as an explicit state machine that stops at that status and starts again later from saved fields.

Today the assembly has one entry and a pile of internal `bx` targets (`evm_loop`, `evm_halt`, the binop and unop helpers). Live state across a host `blx` is `r4`–`r7`, the stacked `lr` of the handler, and whatever the helper has pushed. A pending return would have to spill all of that into the `EvmFrame` (the frame already stores `pc` at offset 84 and `status` at offset 80) and into an explicit stack of interpreter frames, one per call depth. The next poll would reload `r4`–`r7` and jump to the opcode that parked. Every `blx` site becomes a suspend point. Nested `CALL` becomes a tree of pending frames the assembly currently gets for free by calling `evm_exec` on the C stack. Helpers that `bl` out and `bx` back to `evm_loop+1` would need a saved resumption tag, because their return address is on the stack that pending is trying to abandon.

That rewrite moves the yield into the assembly. The proof boundary the README describes is the interpreter: one entry, host calls only at the opcodes that need them, no self-modifying code, and that proof has not been written. Under the fiber, that boundary stays a straight-line Thumb function whose host calls return an `i32`. The park is on the far side of the function pointer, in the host, which the proof already treats as external. Under the state machine, the saved program counter, the spilled registers, the depth stack, and every suspend site become part of the object a proof has to relate. The assembly stops being "call the host and continue" and becomes "call the host, and on pending, commit a resumption record that a later entry must accept." The fiber would have left `evm_exec` in its current shape. The state machine spends the proof boundary to avoid a second stack. That cost was accepted. The fiber is not the implementation path.

The state machine has a real attraction on a machine this small: the resumption record is a few dozen bytes per depth, and the 48KB stack can shrink without a fiber region replacing it. The cost is that the Thumb file, which is the part this tree keeps stable for a later proof, becomes the scheduler.

## Re-entrancy

The fiber has three states: idle, running, and parked. `transact` and `fiber_resume` are the only embassy-side entries. They refuse to run when the state is running or parked. A task that wants the machine while it is parked waits on a signal the fiber releases when it goes idle. The DMA interrupt, the UART interrupt, and the I2C interrupt wake futures. They do not call `transact`, and they do not call `fiber_resume`. Resume happens in thread mode, on the task that owns the fiber, on `MSP`. Resuming from handler mode would run the rest of `evm_exec` on `MSP` inside an interrupt, with `SPSEL` pointing somewhere else, and the nested interrupt frame would land on the wrong stack.

The internal call path stays on the fiber. `op_call` does `blx` to `ffi_call`, and `ffi_call` calls `evm_exec` again before it returns. That nested entry happens while the state is running, on `PSP`, and it does not pass through `transact`. A child's `sload` that parks leaves the nested frames on the fiber and returns to the executor once. The resume continues the child, the child returns to the parent `blx`, and the parent continues. One park switches away from the whole C stack and leaves every frame in place.

The callback rule is unchanged, and the fiber makes it easier to break by accident. While the fiber is parked, other tasks run. A log task, a sensor task, or a USB task that calls `transact`, `evm_exec`, or the fetch or storage callback on this `Machine` is the re-entry the README forbids. The fetch and storage callbacks remain forbidden from calling back into the interpreter. The internal call path remains the exception. The parked fiber also owns the pool, the code arena, the slot cache, and the DMA buffer. Another task reading those is a data race even if it never enters `evm_exec`. One `Machine`, one fiber, one owner task.

A native I2C read that parks is the same rule. The native runs on the fiber because `transact` put the whole call there, including `run_native`. If the top-level call is the sentinel, there is no `evm_exec` on the stack yet, and the park still has to happen on the fiber, which is why the fiber starts at `transact` and at `evm_exec`.

## Optional milestones

These are optional, and they are ordered so a later agent can stop after any one of them and still have a running image.

1. On the existing QEMU image, a Thumb-1 park and resume that round-trips a C function. Assert the callee-saved registers, the Thumb bit in the restored `lr`, and 8-byte stack alignment. The CPU flag in QEMU is Cortex-M3 because MPS2-AN385 has no M0+; the instructions under test stay inside the M0+ subset the firmware is already assembled with.

2. Teach the storage callback to park once, and teach the main loop to fill the record from the existing in-image `World` and resume. The opcode suite and the Solidity fixtures still print `ok` over semihosting. This is the fake async flash. It needs no embassy and no DMA. It is the proof that `evm_exec` observes a normal `sload` return.

3. Take a stack watermark of a fixture that nests calls and runs a precompile. Set the fiber region from that watermark. Shrink `_stack_size` only after the watermark is in hand.

4. On a Pico, add the second-stage from `boards/pico.h`, link with `link/rp2040.x`, and boot an embassy thread executor. Point the fake completion at `Flash::read` of a record stored after the image, and send one `LOG` line out UART0 on GP0 at 115200. Confirm a second embassy task (a blinking GP25, which is the on-board LED on this board) still runs while the fiber is parked on the read.

5. Register the one I2C native on GP4 and GP5, and park the fiber on the async I2C transfer. The GPIO read, if it is wanted, stays a direct SIO load in a second native id and does not park.

6. Only after the read path is solid, decide whether store writes stay on the blocking RAM routine or move to an SPI NOR on GP16–GP19 so a write can park too.

The QEMU steps come first because that image is the one this tree already runs. The Pico steps are the same fiber with the completion filled by a real future.

## Sources

Checked 7 December 2026.

- This tree: `README.md`, `crates/evm-fw/asm/evm.S`, `crates/evm-fw/src/main.rs`, `crates/evm-rt/src/abi.rs`, `crates/evm-rt/src/machine.rs`, `crates/evm-rt/src/limits.rs`, `crates/evm-fw/memory.x`, `link/rp2040.x`.
- `embassy-executor` 0.10.0 and `embassy-rp` 0.10.0 on crates.io, published 20 March 2026. Executor docs: <https://docs.embassy.dev/embassy-executor/0.10.0/cortex-m/index.html>. `embassy-rp` changelog 0.10.0 dated 10 March 2026. Multicore executor: <https://docs.embassy.dev/embassy-rp/0.10.0/rp2040/multicore/index.html>.
- Embassy book, on tasks, blocking, and DMA: <https://embassy.dev/book/>.
- Embassy issue 2016, blocking drivers inside async tasks: <https://github.com/embassy-rs/embassy/issues/2016>.
- Embassy issue 4367, task futures and the main stack: <https://github.com/embassy-rs/embassy/issues/4367>.
- `embassy-rp` flash driver (`Flash::read` DMA path, async erase/write calling the blocking RAM routines): <https://github.com/embassy-rs/embassy/blob/main/embassy-rp/src/flash.rs> and <https://docs.embassy.dev/embassy-rp/git/rp2040/flash/struct.Flash.html>.
- RP2040 datasheet (dual Cortex-M0+, 264KB SRAM, QSPI XIP, section 2.4.1.2 configuration including eight MPU regions and the 32-bit instruction list): <https://pip-assets.raspberrypi.com/categories/814-rp2040/documents/RP-008371-DS-1-rp2040-datasheet.pdf>.
- Raspberry Pi Pico datasheet (RP2040, 2MB W25Q16JV): <https://pip-assets.raspberrypi.com/categories/610-raspberry-pi-pico/documents/RP-008307-DS-2-pico-datasheet.pdf>.
- Getting started with Pico (UART0 on header pin 1 GP0 and pin 2 GP1, 115200 baud, GP25 LED): <https://datasheets.raspberrypi.com/pico/getting-started-with-pico.pdf>.
- Pico SDK `boards/pico.h` (default UART, I2C, SPI, LED, flash size, `W25Q080` stage2, SMPS and VBUS pins): <https://github.com/raspberrypi/pico-sdk/blob/master/src/boards/include/boards/pico.h>.
- Pico W datasheet, section 2.1 (GP23, GP24, GP25, GP29 wired to the CYW43439): <https://pip-assets.raspberrypi.com/categories/686-raspberry-pi-pico-w/documents/RP-008312-DS-2-pico-w-datasheet.pdf>.
- `corosensei` 0.3.4 README and `src/arch/arm.rs`, including the `d8`–`d15` clobbers and the Thumb-1 path: <https://github.com/Amanieu/corosensei>.
- `psm` platform table (`thumbv6` / `thumbv7` unknown): <https://github.com/rust-lang/stacker/blob/master/psm/README.mkd>.
- `cortexm-threads` 0.1.1 and `thumbv6m-none-eabi.s`: <https://crates.io/crates/cortexm-threads>, <https://docs.rs/crate/cortexm-threads/latest/source/thumbv6m-none-eabi.s>.
- `setjmp` 0.1.4: <https://crates.io/crates/setjmp>.
- Embrio, as the early stackless embedded executor: <https://github.com/Nemo157/embrio-rs> and the Ferrous Systems note of February 2020, <https://ferrous-systems.com/blog/embedded-async-await/>.
