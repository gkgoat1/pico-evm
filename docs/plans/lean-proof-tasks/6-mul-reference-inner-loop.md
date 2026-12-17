# Scope the extracted MUL inner loop

`MulReference.inner_loop_total` now composes the verified inner-body step over the
reverse iterator. Under `n ≤ 32`, `i < 32`, and an incoming carry ≤ 255, the
extracted inner loop returns successfully and its carry remains byte-bounded.
The inner-loop totality result does not by itself identify the accumulator's
value. The separate carry propagation proof now covers the byte write, the
checked index decrement, the early exit on zero carry, and the top-byte exit.
`carry_loop` adds the incoming carry at its big-endian byte position modulo
`256^64`. The tighter bound for the next carry after a ripple step is 1.

The implementation check uses known results modulo `2^256` rather than comparing
Rust and firmware against each other. The Rust test and emulated Thumb firmware
both cover the maximum word squared, a top-bit product that wraps to zero, and a
middle-byte product that checks the order of the retained bytes. These cases
check arithmetic results, not full opcode behavior such as gas or underflow.
