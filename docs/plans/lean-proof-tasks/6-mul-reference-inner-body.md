# Scope the extracted MUL inner body

`MulReference.inner_body` connects `digit_correct` directly to the Hax-generated
loop body. For a nonempty reverse range ending at `n ≤ 32` and `i < 32`, the
checked additions produce index `i + n`, all three byte reads succeed, and the
body writes the new digit and continues with a carry at most 255. This proves one
iteration, not the complete extracted multiplication.
