#!/bin/sh
# Source-level drift check for the modeled Thumb assembly slices.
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
    ' "${4:-crates/evm-fw/asm/evm.S}")
    if [ "$actual" != "$3" ]; then
        echo "Thumb block $1 differs from the proved mnemonic sequence." >&2
        exit 1
    fi
}

check_block 'evm_loop:' '    mov r0, r7' 'ldrr0,[r4,#4]
cmpr7,r0
bhsevm_implicit_stop'
check_block 'evm_implicit_stop:' 'evm_halt:' 'movsr0,#0'
check_block 'evm_halt:' '' 'strr0,[r4,#80]
EPI'
check_block '.macro PRO' '.endm' 'push{r4-r7,lr}
subsp,#4'
check_block '.macro EPI' '.endm' 'addsp,#4
pop{r4-r7,pc}'

check_block 'FN evm_u256_add' 'FN evm_u256_sub' 'PRO
movr4,r0
movr5,r1
movr6,r2
movsr7,#31
movsr3,#0
1:
ldrbr0,[r5,r7]
ldrbr1,[r6,r7]
addsr0,r0,r1
addsr0,r0,r3
movsr2,#0xff
movr1,r0
andsr1,r2
strbr1,[r4,r7]
lsrsr3,r0,#8
cmpr7,#0
beq2f
subsr7,#1
b1b
2:
movr0,r3
EPI' crates/evm-fw/asm/arith.S

# Source anchors for the projected ADD and MUL bodies, not ABI proofs.
check_block '.macro BINOP fn' '.endm' 'ldrr0,=\fn
movsr1,#1
orrsr0,r1
ldrr1,=evm_binop+1
bxr1
.ltorg'
check_block 'op_add: BINOP evm_u256_add' 'op_mul: BINOP evm_u256_mul' ''
check_block 'op_mul: BINOP evm_u256_mul' 'op_sub: BINOP evm_u256_sub' ''
check_block 'evm_binop:' 'evm_unop:' 'push{r0,lr}
blpop2
cmpr0,#0
bne1f
ldrr3,[sp]
ldrr0,[r4,#48]
movr1,r0
movr2,r0
addsr2,#32
blxr3
ldrr0,[r4,#48]
blpush_word
cmpr0,#0
bne1f
pop{r0,r1}
ldrr0,=evm_succ
ldrr0,[r0]
bxr0
1:
movr3,r0
pop{r0,r1}
movr0,r3
ldrr1,=evm_halt+1
bxr1
.ltorg'

# Source anchors for the projected byte-mode PUSH1 effects, not ABI proofs.
check_block 'op_push:' 'op_dup_t:' 'push{lr}
subsp,#4
subsr0,r7,#1
ldrbr0,[r6,r0]
subsr0,#0x5f
push{r0}
subsp,#4
ldrr0,[r4,#48]
movsr1,#32
blevm_bzero
addsp,#4
pop{r3}
ldrr0,[r4,#48]
addsr0,#32
subsr0,r0,r3
movr1,r3
1:
cmpr1,#0
beq2f
ldrr2,[r4,#4]
cmpr7,r2
bhs3f
ldrbr2,[r6,r7]
strbr2,[r0]
addsr0,#1
addsr7,#1
subsr1,#1
b1b
2:
ldrr0,[r4,#48]
blpush_word
b4f
3:
movsr0,#2
4:
DONE'

check_block 'FN pop_word' 'FN push_word' 'PRO
movr6,r4
movr5,r0
ldrr0,[r6,#36]
cmpr0,#0
beq1f
subsr0,#1
strr0,[r6,#36]
ldrr1,[r6,#28]
lslsr2,r0,#5
addsr1,r1,r2
movr0,r5
movsr2,#32
blevm_memcpy
movsr0,#0
b2f
1:
movsr0,#3
2:
EPI'

check_block 'FN pop2' '' 'push{lr}
subsp,#4
ldrr0,[r4,#48]
blpop_word
cmpr0,#0
bne1f
ldrr0,[r4,#48]
addsr0,#32
blpop_word
1:
addsp,#4
pop{pc}'

check_block 'FN push_word' 'FN pop1' 'PRO
movr6,r4
movr5,r0
ldrr0,[r6,#36]
ldrr1,[r6,#32]
cmpr0,r1
bhs1f
ldrr1,[r6,#28]
lslsr2,r0,#5
addsr1,r1,r2
movr0,r1
movr1,r5
movsr2,#32
blevm_memcpy
ldrr0,[r6,#36]
addsr0,#1
strr0,[r6,#36]
movsr0,#0
b2f
1:
movsr0,#4
2:
EPI'

check_block '.macro PRO' '.endm' 'push{r4-r7,lr}
subsp,#4' crates/evm-fw/asm/arith.S
check_block '.macro EPI' '.endm' 'addsp,#4
pop{r4-r7,pc}' crates/evm-fw/asm/arith.S

check_block 'FN evm_bzero' 'FN evm_memcpy' 'PRO
movr4,r0
movr5,r1
1:
cmpr5,#0
beq2f
movsr0,#0
strbr0,[r4]
addsr4,#1
subsr5,#1
b1b
2:
EPI' crates/evm-fw/asm/arith.S

check_block 'FN evm_memcpy' 'FN evm_ripple' 'PRO
movr4,r0
movr5,r1
movr6,r2
1:
cmpr6,#0
beq2f
ldrbr0,[r5]
strbr0,[r4]
addsr4,#1
addsr5,#1
subsr6,#1
b1b
2:
EPI' crates/evm-fw/asm/arith.S

check_block 'FN evm_ripple' 'FN evm_u256_iszero' 'PRO
1:
cmpr2,#0
beq2f
cmpr1,#64
bhs2f
ldrbr3,[r0,r1]
addsr3,r3,r2
movsr6,#0xff
movr2,r3
andsr2,r6
strbr2,[r0,r1]
lsrsr2,r3,#8
addsr1,#1
b1b
2:
EPI' crates/evm-fw/asm/arith.S

check_block 'FN evm_u256_mul_full' 'FN evm_u256_mul' 'PRO
subsp,#8
movr4,r0
movr5,r1
movr6,r2
movr0,r4
movsr1,#64
blevm_bzero
movsr7,#0
1:
cmpr7,#32
beq6f
movsr0,#0
strr0,[sp]
2:
ldrr3,[sp]
cmpr3,#32
beq5f
movsr0,#31
subsr0,r0,r7
ldrbr1,[r5,r0]
movsr0,#31
subsr0,r0,r3
ldrbr0,[r6,r0]
mulsr0,r1
addsr1,r7,r3
movr2,r0
movr0,r4
blevm_ripple
ldrr3,[sp]
addsr3,#1
strr3,[sp]
b2b
5:
addsr7,#1
b1b
6:
addsp,#8
EPI' crates/evm-fw/asm/arith.S

check_block 'FN evm_u256_mul' 'FN evm_u256_divmod' 'PRO
subsp,#64
movr4,r0
movr0,sp
blevm_u256_mul_full
movsr5,#0
1:
cmpr5,#32
beq2f
movr1,sp
ldrbr0,[r1,r5]
movsr1,#31
subsr1,r1,r5
strbr0,[r4,r1]
addsr5,#1
b1b
2:
addsp,#64
EPI' crates/evm-fw/asm/arith.S

check_block 'FN evm_u256_iszero' 'FN evm_u256_setbool' 'PRO
movr4,r0
movsr5,#0
movsr0,#1
1:
cmpr5,#32
beq2f
ldrbr1,[r4,r5]
cmpr1,#0
bne3f
addsr5,#1
b1b
3:
movsr0,#0
2:
EPI' crates/evm-fw/asm/arith.S

check_block 'FN evm_fit_u32' 'FN evm_push_u32' 'push{r2,r3,r4,lr}
movr4,r0
movsr2,#0
movsr3,#0
1:
cmpr2,#28
beq2f
ldrbr1,[r4,r2]
orrsr3,r1
addsr2,#1
b1b
2:
ldrbr0,[r4,#28]
lslsr0,r0,#24
ldrbr1,[r4,#29]
lslsr1,r1,#16
orrsr0,r1
ldrbr1,[r4,#30]
lslsr1,r1,#8
orrsr0,r1
ldrbr1,[r4,#31]
orrsr0,r1
movr1,r0
movsr0,#0
cmpr3,#0
beq3f
movsr0,#1
3:
pop{r2,r3,r4,pc}'

check_block 'FN evm_is_dest' 'FN evm_take_jump' 'push{lr}
ldrr1,[r4,#4]
cmpr0,r1
bhs1f
ldrr1,[r4,#40]
lsrsr2,r0,#3
movsr3,#7
andsr3,r0
ldrbr1,[r1,r2]
movsr2,#1
lslsr2,r3
tstr1,r2
beq1f
movsr0,#0
pop{pc}
1:
movsr0,#6
pop{pc}'

check_block 'FN evm_take_jump' 'FN evm_copy_pad' 'push{lr}
subsp,#4
blevm_fit_u32
cmpr0,#0
bne1f
ldrr2,[r4,#48]
addsr2,#224
strr1,[r2]
movr0,r1
blevm_is_dest
cmpr0,#0
bne2f
ldrr2,[r4,#48]
addsr2,#224
ldrr1,[r2]
ldrr0,=evm_jumpmap
ldrr0,[r0]
cmpr0,#0
beq3f
lslsr2,r1,#2
ldrr0,[r0,r2]
cmpr0,#0
beq1f
strr1,[r4,#84]
movr7,r0
movsr0,#0
b2f
3:
movr7,r1
movsr0,#0
b2f
1:
movsr0,#6
2:
addsp,#4
pop{pc}'

check_block 'FN evm_build_jd' 'FN evm_exec' 'push{lr}
subsp,#4
ldrr0,[r4,#40]
ldrr1,[r4,#44]
blevm_bzero
movsr7,#0
1:
ldrr0,[r4,#4]
cmpr7,r0
bhs9f
ldrbr0,[r6,r7]
cmpr0,#0x5b
bne2f
ldrr1,[r4,#40]
lsrsr2,r7,#3
movsr0,#7
andsr0,r7
movsr3,#1
lslsr3,r0
ldrbr0,[r1,r2]
orrsr0,r3
strbr0,[r1,r2]
2:
ldrbr0,[r6,r7]
cmpr0,#0x5f
blo3f
cmpr0,#0x80
bhs3f
subsr0,#0x5f
addsr7,r7,r0
addsr7,#1
b1b
3:
addsr7,#1
b1b
9:
movsr7,#0
addsp,#4
pop{pc}'

check_block 'op_jumpi:' 'op_pc_t:' 'push{lr}
subsp,#4
blpop2
cmpr0,#0
bne1f
ldrr0,[r4,#48]
addsr0,#32
blevm_u256_iszero
cmpr0,#0
beq2f
movsr0,#0
b1f
2:
ldrr0,[r4,#48]
blevm_take_jump
1:
DONE'

check_block '.macro DONE' '.endm' 'cmpr0,#0
bne9f
addsp,#4
pop{r1}
ldrr0,=evm_succ
ldrr0,[r0]
bxr0
9:
addsp,#4
pop{r1}
ldrr1,=evm_halt+1
bxr1
.ltorg'

# The local label 1 is reused elsewhere; scope it to evm_loop.
dispatch=$(awk '
    /^evm_loop:$/ { loop_seen++; in_loop = 1; next }
    in_loop && /^1:$/ { tail_seen++; in_tail = 1; next }
    in_tail && /^[[:space:]]*\.ltorg[[:space:]]*$/ { in_tail = 0; in_loop = 0; end_seen++ }
    in_tail { sub(/@.*/, ""); gsub(/[[:space:]]/, ""); if (length($0)) print }
    END { if (loop_seen != 1 || tail_seen != 1 || end_seen != 1) exit 1 }
' crates/evm-fw/asm/evm.S)
expected_dispatch='strr7,[r4,#84]
addsr7,#1
lslsr1,r0,#2
ldrr0,=evm_op_table
ldrr0,[r0,r1]
bxr0'
if [ "$dispatch" != "$expected_dispatch" ]; then
    echo 'Byte dispatch tail differs from the proved mnemonic sequence.' >&2
    exit 1
fi

check_block 'evm_next:' '    .ltorg' 'ldrr0,=evm_threads
ldrr1,[r0]
addsr1,#1
strr1,[r0]
ldrr0,[r4,#84]
blevm_ensure_pc
ldrr0,[r4,#4]
ldrr1,[r4,#84]
cmpr1,r0
bhsevm_implicit_stop
ldrr0,[r7]
addsr7,#4
addsr1,#1
strr1,[r4,#84]
bxr0'
check_block 'FN evm_ensure_pc' '    .ltorg' 'ldrr1,=evm_paged
ldrr1,[r1]
cmpr1,#0
beq9f
push{lr}
subsp,#12
strr0,[sp,#8]
ldrr0,[r5,#28]
movsr1,#1
ldrr2,[sp,#8]
movsr3,#33
blevm_on_page
ldrr6,[r4]
addsp,#12
pop{pc}
9:
bxlr'

awk '
    /^evm_op_table:$/ { tables++; active = 1; next }
    active && /^[[:space:]]*\.word[[:space:]]+/ {
        sub(/@.*/, ""); gsub(/[[:space:]]/, ""); entry[n++] = $0; next
    }
    active && /^[[:space:]]*($|@)/ { next }
    active { active = 0 }
    END {
        if (tables != 1 || n != 256 || entry[0] != ".wordop_stop+1" ||
            entry[1] != ".wordop_add+1" || entry[2] != ".wordop_mul+1" ||
            entry[87] != ".wordop_jumpi+1" || entry[91] != ".wordop_jumpdest+1" ||
            entry[96] != ".wordop_push+1" ||
            entry[254] != ".wordop_invalid+1") {
            print "The checked opcode table entries changed." > "/dev/stderr"
            exit 1
        }
    }
' crates/evm-fw/asm/evm.S

check_block 'FN evm_u256_sub' 'FN evm_u256_lt' 'PRO
movr4,r0
movr5,r1
movr6,r2
movsr7,#31
movsr3,#0
1:
ldrbr0,[r5,r7]
ldrbr1,[r6,r7]
addsr1,r1,r3
cmpr0,r1
blo3f
subsr0,r0,r1
movsr3,#0
b4f
3:
movsr2,#1
lslsr2,r2,#8
addsr0,r0,r2
subsr0,r0,r1
movsr3,#1
4:
movsr2,#0xff
andsr0,r2
strbr0,[r4,r7]
cmpr7,#0
beq2f
subsr7,#1
b1b
2:
movr0,r3
EPI' crates/evm-fw/asm/arith.S
