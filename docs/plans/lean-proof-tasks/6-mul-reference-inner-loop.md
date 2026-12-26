# Scope the extracted MUL inner loop

`MulReference.inner_loop_total` now composes the verified inner-body step over the
reverse iterator. Under `n ≤ 32`, `i < 32`, and an incoming carry ≤ 255, the
extracted inner loop returns successfully and its carry remains byte-bounded.
`inner_loop_value` strengthens totality to an exact value equation: the
accumulator plus the final carry at its big-endian position equals the input
accumulator plus the weighted products of all remaining right-operand bytes
and the incoming carry. The separate carry propagation proof covers the byte write, the
checked index decrement, the early exit on zero carry, and the top-byte exit.
`carry_loop` adds the incoming carry at its big-endian byte position modulo
`256^64`. The tighter bound for the next carry after a ripple step is 1.
`outer_loop_value` composes these results for all rows: with a 64-byte
accumulator it adds the product of the remaining left prefix and the right
word at the correct alignment, modulo `256^64`. `wrapping_mul_slice` verifies
the extracted wrapper’s zero initialization and final `[32..64]` slice copy.
`wrapping_mul_word` proves the result is multiplication modulo `2^256`, and
`ThumbMulMemory.lowMem_reference` relates it to the projected Thumb writeback
under scratch separation. These are word and projected memory results, not a
proof of the firmware’s helper ABI or the full opcode handler.

The implementation check uses known results modulo `2^256` rather than comparing
Rust and firmware against each other. The Rust test and emulated Thumb firmware
both cover the maximum word squared, a top-bit product that wraps to zero, and a
middle-byte product that checks the order of the retained bytes. These cases
check arithmetic results, not full opcode behavior such as gas or underflow.
