#!/bin/sh
# Source-level drift check for EvmRef/Verification/ThumbStop.lean.
# Does not validate the assembler, linker, literal pool, or CPU semantics.
set -eu
cd "$(dirname "$0")/.."

check_handler() {
    label=$1
    status=$2
    actual=$(awk -v label="$label:" '
    $0 == label { count++; in_stop = 1; next }
    in_stop && /^[[:space:]]*\.ltorg[[:space:]]*$/ { in_stop = 0; ends++; next }
    in_stop {
        sub(/@.*/, "")
        gsub(/[[:space:]]/, "")
        if (length($0)) print
    }
    END { if (count != 1 || ends != 1) exit 1 }
    ' crates/evm-fw/asm/evm.S)
    expected="movsr0,#$status
ldrr1,=evm_halt+1
bxr1"
    if [ "$actual" != "$expected" ]; then
        echo "Thumb $label differs from the proved mnemonic sequence." >&2
        exit 1
    fi
}

check_handler op_stop 0
check_handler op_invalid 2
