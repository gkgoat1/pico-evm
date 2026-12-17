# Scope the extracted MUL inner loop

`MulReference.inner_loop_total` now composes the verified inner-body step over the
reverse iterator. Under `n ≤ 32`, `i < 32`, and an incoming carry ≤ 255, the
extracted inner loop returns successfully and its carry remains byte-bounded.
The theorem is intentionally a totality/composition result; it does not yet
connect the accumulator bytes to the mathematical product value. The separate
`carry_arithmetic` theorem now proves that one carry-propagation addition and
shift succeeds and returns a carry bounded by 255. The carry loop body, outer
loop, accumulator-value invariant, and final slice copy remain open.
