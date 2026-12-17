# Scope the extracted MUL inner loop

`MulReference.inner_loop_total` now composes the verified inner-body step over the
reverse iterator. Under `n ≤ 32`, `i < 32`, and an incoming carry ≤ 255, the
extracted inner loop returns successfully and its carry remains byte-bounded.
The theorem is intentionally a totality/composition result; it does not yet
connect the accumulator bytes to the mathematical product value, and the outer
loop, carry-propagation loop, and final slice copy remain open.
