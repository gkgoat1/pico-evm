# Scope the extracted MUL inner body

The generated Hax body uses platform-specific `Usize` arithmetic and array-index witnesses. The source-level arithmetic contract is covered by `MulReference.digit_correct`, but the direct extracted bridge needs a dedicated Usize proof before it can enter the gate. Keep this task open; do not claim extracted MUL equivalence yet.
