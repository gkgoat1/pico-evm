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

check_jumpdest=$(awk '
    /^op_jumpdest:$/ { inside = 1; next }
    inside && /^[[:space:]]*\.ltorg[[:space:]]*$/ { exit }
    inside { sub(/@.*/, ""); gsub(/[[:space:]]/, ""); if (length($0)) print }
' crates/evm-fw/asm/evm.S)
expected_jumpdest='ldrr0,=evm_succ
ldrr0,[r0]
bxr0'
if [ "$check_jumpdest" != "$expected_jumpdest" ]; then
    echo 'Thumb op_jumpdest differs from the proved mnemonic sequence.' >&2
    exit 1
fi

check_block() {
    actual=$(awk -v start="$1" -v end="$2" '
        $0 == start { count++; inside = 1; next }
        inside && ($0 == end || (end == "" && /^[[:space:]]*$/)) {
            inside = 0; ends++; next
        }
        inside { sub(/@.*/, ""); gsub(/[[:space:]]/, ""); if (length($0)) print }
        END { if (count != 1 || ends != 1) exit 1 }
    ' crates/evm-fw/asm/evm.S)
    if [ "$actual" != "$3" ]; then
        echo "Thumb block $1 differs from the proved mnemonic sequence." >&2
        exit 1
    fi
}

check_block 'evm_halt:' '' 'strr0,[r4,#80]
EPI'
check_block '.macro EPI' '.endm' 'addsp,#4
pop{r4-r7,pc}'
