#!/bin/sh
# Source-level drift check for EvmRef/Verification/ThumbStop.lean.
# Does not validate the assembler, linker, literal pool, or CPU semantics.
set -eu
cd "$(dirname "$0")/.."

actual=$(awk '
    /^op_stop:$/ { count++; in_stop = 1; next }
    in_stop && /^[[:space:]]*\.ltorg[[:space:]]*$/ { in_stop = 0; ends++; next }
    in_stop {
        sub(/@.*/, "")
        gsub(/[[:space:]]/, "")
        if (length($0)) print
    }
    END { if (count != 1 || ends != 1) exit 1 }
' crates/evm-fw/asm/evm.S)
expected='movsr0,#0
ldrr1,=evm_halt+1
bxr1'
if [ "$actual" != "$expected" ]; then
    echo 'Thumb STOP differs from the proved mnemonic sequence.' >&2
    exit 1
fi
