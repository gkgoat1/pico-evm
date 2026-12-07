@ 256-bit big-endian arithmetic for the Thumb-1 EVM.
@ Every function preserves r4-r7. Callers must enter with SP 8-byte aligned.
@ No ARM carry flag is used for the multi-byte add and sub: the carry is a byte.

.syntax unified
.cpu cortex-m0plus
.thumb

.macro FN name
.global \name
.type \name, %function
.thumb_func
\name:
.endm

.macro PRO
    push {r4-r7, lr}
    sub sp, #4
.endm

.macro EPI
    add sp, #4
    pop {r4-r7, pc}
.endm

FN evm_bzero
    @ r0 dst, r1 len
    PRO
    mov r4, r0
    mov r5, r1
1:
    cmp r5, #0
    beq 2f
    movs r0, #0
    strb r0, [r4]
    adds r4, #1
    subs r5, #1
    b 1b
2:
    EPI

FN evm_memcpy
    @ r0 dst, r1 src, r2 len. Forward copy. dst == src is safe.
    PRO
    mov r4, r0
    mov r5, r1
    mov r6, r2
1:
    cmp r6, #0
    beq 2f
    ldrb r0, [r5]
    strb r0, [r4]
    adds r4, #1
    adds r5, #1
    subs r6, #1
    b 1b
2:
    EPI

@ Add a register-sized value into a little-endian byte buffer at index.
@ r0 buf, r1 index, r2 value. Walks until the carry dies. Stops at index 64.
FN evm_ripple
    PRO
1:
    cmp r2, #0
    beq 2f
    cmp r1, #64
    bhs 2f
    ldrb r3, [r0, r1]
    adds r3, r3, r2
    movs r6, #0xff
    mov r2, r3
    ands r2, r6
    strb r2, [r0, r1]
    lsrs r2, r3, #8
    adds r1, #1
    b 1b
2:
    EPI

FN evm_u256_iszero
    @ r0 word -> r0 = 1 if zero else 0
    PRO
    mov r4, r0
    movs r5, #0
    movs r0, #1
1:
    cmp r5, #32
    beq 2f
    ldrb r1, [r4, r5]
    cmp r1, #0
    bne 3f
    adds r5, #1
    b 1b
3:
    movs r0, #0
2:
    EPI

FN evm_u256_setbool
    @ r0 dst, r1 0 or 1. Writes a 32-byte word.
    PRO
    mov r4, r0
    mov r5, r1
    mov r0, r4
    movs r1, #32
    bl evm_bzero
    cmp r5, #0
    beq 1f
    movs r0, #1
    strb r0, [r4, #31]
1:
    EPI

FN evm_u256_cmp
    @ r0 a, r1 b -> r0: 0 eq, 1 a>b, 2 a<b
    PRO
    mov r4, r0
    mov r5, r1
    movs r6, #0
1:
    cmp r6, #32
    beq 4f
    ldrb r0, [r4, r6]
    ldrb r1, [r5, r6]
    cmp r0, r1
    bhi 2f
    blo 3f
    adds r6, #1
    b 1b
2:
    movs r0, #1
    b 5f
3:
    movs r0, #2
    b 5f
4:
    movs r0, #0
5:
    EPI

FN evm_u256_add
    @ r0 dst, r1 a, r2 b -> r0 carry. dst may alias a or b.
    PRO
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #31
    movs r3, #0
1:
    ldrb r0, [r5, r7]
    ldrb r1, [r6, r7]
    adds r0, r0, r1
    adds r0, r0, r3
    movs r2, #0xff
    mov r1, r0
    ands r1, r2
    strb r1, [r4, r7]
    lsrs r3, r0, #8
    cmp r7, #0
    beq 2f
    subs r7, #1
    b 1b
2:
    mov r0, r3
    EPI

FN evm_u256_sub
    @ r0 dst, r1 a, r2 b -> r0 borrow. Wrapping. dst may alias.
    PRO
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #31
    movs r3, #0
1:
    ldrb r0, [r5, r7]
    ldrb r1, [r6, r7]
    adds r1, r1, r3
    cmp r0, r1
    blo 3f
    subs r0, r0, r1
    movs r3, #0
    b 4f
3:
    movs r2, #1
    lsls r2, r2, #8
    adds r0, r0, r2
    subs r0, r0, r1
    movs r3, #1
4:
    movs r2, #0xff
    ands r0, r2
    strb r0, [r4, r7]
    cmp r7, #0
    beq 2f
    subs r7, #1
    b 1b
2:
    mov r0, r3
    EPI

FN evm_u256_lt
    PRO
    mov r4, r0
    mov r0, r1
    mov r1, r2
    bl evm_u256_cmp
    movs r1, #0
    cmp r0, #2
    bne 1f
    movs r1, #1
1:
    mov r0, r4
    bl evm_u256_setbool
    EPI

FN evm_u256_gt
    PRO
    mov r4, r0
    mov r0, r1
    mov r1, r2
    bl evm_u256_cmp
    movs r1, #0
    cmp r0, #1
    bne 1f
    movs r1, #1
1:
    mov r0, r4
    bl evm_u256_setbool
    EPI

FN evm_u256_eqw
    PRO
    mov r4, r0
    mov r0, r1
    mov r1, r2
    bl evm_u256_cmp
    movs r1, #0
    cmp r0, #0
    bne 1f
    movs r1, #1
1:
    mov r0, r4
    bl evm_u256_setbool
    EPI

FN evm_u256_iszerow
    PRO
    mov r4, r0
    mov r0, r1
    bl evm_u256_iszero
    mov r1, r0
    mov r0, r4
    bl evm_u256_setbool
    EPI

.macro LOGIC op
    PRO
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0
1:
    cmp r7, #32
    beq 2f
    ldrb r0, [r5, r7]
    ldrb r1, [r6, r7]
    \op r0, r1
    strb r0, [r4, r7]
    adds r7, #1
    b 1b
2:
    EPI
.endm

FN evm_u256_and
    LOGIC ands

FN evm_u256_or
    LOGIC orrs

FN evm_u256_xor
    LOGIC eors

FN evm_u256_not
    PRO
    mov r4, r0
    mov r5, r1
    movs r6, #0
1:
    cmp r6, #32
    beq 2f
    ldrb r0, [r5, r6]
    mvns r0, r0
    movs r1, #0xff
    ands r0, r1
    strb r0, [r4, r6]
    adds r6, #1
    b 1b
2:
    EPI

@ In-place shift left by one bit. r0 word -> r0 carry out (0 or 1).
FN evm_u256_shl1
    PRO
    mov r4, r0
    movs r7, #31
    movs r3, #0
1:
    ldrb r1, [r4, r7]
    lsrs r6, r1, #7
    lsls r0, r1, #1
    orrs r0, r3
    movs r1, #0xff
    ands r0, r1
    strb r0, [r4, r7]
    mov r3, r6
    cmp r7, #0
    beq 2f
    subs r7, #1
    b 1b
2:
    mov r0, r3
    EPI

@ In-place logical/arithmetic shift right by one. r0 word, r1 carry in.
FN evm_u256_shr1
    PRO
    mov r4, r0
    mov r3, r1
    movs r7, #0
1:
    ldrb r1, [r4, r7]
    movs r6, #1
    ands r6, r1
    lsrs r0, r1, #1
    lsls r2, r3, #7
    orrs r0, r2
    strb r0, [r4, r7]
    mov r3, r6
    adds r7, #1
    cmp r7, #32
    bne 1b
    EPI

@ Bit 0 is the least significant bit of a big-endian word.
FN evm_u256_bit
    PRO
    mov r4, r0
    lsrs r2, r1, #3
    movs r3, #7
    ands r1, r3
    movs r3, #31
    subs r2, r3, r2
    ldrb r0, [r4, r2]
    movs r3, #1
    lsls r3, r1
    ands r0, r3
    cmp r0, #0
    beq 1f
    movs r0, #1
1:
    EPI

FN evm_u256_setbit
    PRO
    mov r4, r0
    lsrs r2, r1, #3
    movs r3, #7
    ands r1, r3
    movs r3, #31
    subs r2, r3, r2
    mov r5, r1
    ldrb r0, [r4, r2]
    movs r3, #1
    lsls r3, r5
    orrs r0, r3
    strb r0, [r4, r2]
    EPI

@ Little-endian bit. r0 bytes, r1 index -> r0 0 or 1.
FN evm_le_bit
    PRO
    mov r4, r0
    lsrs r2, r1, #3
    movs r3, #7
    ands r1, r3
    ldrb r0, [r4, r2]
    movs r3, #1
    lsls r3, r1
    ands r0, r3
    cmp r0, #0
    beq 1f
    movs r0, #1
1:
    EPI

@ r0 dst, r1 shift word, r2 value. Shift >= 256 yields 0.
FN evm_u256_shl
    PRO
    mov r4, r0
    mov r5, r2
    mov r6, r1
    movs r7, #0
    movs r3, #0
1:
    cmp r3, #31
    beq 2f
    ldrb r0, [r6, r3]
    orrs r7, r0
    adds r3, #1
    b 1b
2:
    ldrb r6, [r6, #31]
    mov r0, r4
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    cmp r7, #0
    bne 4f
3:
    cmp r6, #0
    beq 5f
    mov r0, r4
    bl evm_u256_shl1
    subs r6, #1
    b 3b
4:
    mov r0, r4
    movs r1, #32
    bl evm_bzero
5:
    EPI

FN evm_u256_shr
    PRO
    mov r4, r0
    mov r5, r2
    mov r6, r1
    movs r7, #0
    movs r3, #0
1:
    cmp r3, #31
    beq 2f
    ldrb r0, [r6, r3]
    orrs r7, r0
    adds r3, #1
    b 1b
2:
    ldrb r6, [r6, #31]
    mov r0, r4
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    cmp r7, #0
    bne 4f
3:
    cmp r6, #0
    beq 5f
    mov r0, r4
    movs r1, #0
    bl evm_u256_shr1
    subs r6, #1
    b 3b
4:
    mov r0, r4
    movs r1, #32
    bl evm_bzero
5:
    EPI

FN evm_u256_sar
    PRO
    mov r4, r0
    mov r5, r2
    mov r6, r1
    movs r7, #0
    movs r3, #0
1:
    cmp r3, #31
    beq 2f
    ldrb r0, [r6, r3]
    orrs r7, r0
    adds r3, #1
    b 1b
2:
    ldrb r6, [r6, #31]
    mov r0, r4
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    cmp r7, #0
    beq 3f
    ldrb r0, [r4]
    lsrs r0, r0, #7
    cmp r0, #0
    beq 4f
    movs r5, #0
6:
    cmp r5, #32
    beq 5f
    movs r0, #0xff
    strb r0, [r4, r5]
    adds r5, #1
    b 6b
3:
    cmp r6, #0
    beq 5f
    ldrb r0, [r4]
    lsrs r1, r0, #7
    mov r0, r4
    bl evm_u256_shr1
    subs r6, #1
    b 3b
4:
    mov r0, r4
    movs r1, #32
    bl evm_bzero
5:
    EPI

FN evm_u256_byte
    @ r0 dst, r1 index word, r2 value. Index 0 is the most significant byte.
    PRO
    mov r4, r0
    mov r6, r2
    mov r5, r1
    movs r7, #0
    movs r3, #0
1:
    cmp r3, #31
    beq 2f
    ldrb r0, [r5, r3]
    orrs r7, r0
    adds r3, #1
    b 1b
2:
    ldrb r5, [r5, #31]
    mov r0, r4
    movs r1, #32
    bl evm_bzero
    cmp r7, #0
    bne 3f
    cmp r5, #32
    bhs 3f
    ldrb r0, [r6, r5]
    strb r0, [r4, #31]
3:
    EPI

FN evm_u256_signextend
    @ r0 dst, r1 size word b, r2 value.
    PRO
    mov r4, r0
    mov r5, r2
    mov r6, r1
    movs r7, #0
    movs r3, #0
1:
    cmp r3, #31
    beq 2f
    ldrb r0, [r6, r3]
    orrs r7, r0
    adds r3, #1
    b 1b
2:
    ldrb r6, [r6, #31]
    mov r0, r4
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    cmp r7, #0
    bne 5f
    cmp r6, #31
    bhs 5f
    movs r0, #31
    subs r0, r0, r6
    mov r6, r0
    ldrb r1, [r4, r6]
    lsrs r1, r1, #7
    movs r7, #0
3:
    cmp r7, r6
    beq 5f
    movs r0, #0
    cmp r1, #0
    beq 4f
    movs r0, #0xff
4:
    strb r0, [r4, r7]
    adds r7, #1
    b 3b
5:
    EPI

FN evm_u256_neg
    @ r0 dst, r1 src. Two's complement. dst may alias src.
    PRO
    mov r4, r0
    mov r5, r1
    movs r6, #0
1:
    cmp r6, #32
    beq 2f
    ldrb r0, [r5, r6]
    mvns r0, r0
    movs r1, #0xff
    ands r0, r1
    strb r0, [r4, r6]
    adds r6, #1
    b 1b
2:
    sub sp, #32
    mov r0, sp
    movs r1, #32
    bl evm_bzero
    movs r0, #1
    mov r1, sp
    strb r0, [r1, #31]
    mov r0, r4
    mov r1, r4
    mov r2, sp
    bl evm_u256_add
    add sp, #32
    EPI

FN evm_u256_mul_full
    @ r0 prod 64 LE bytes, r1 a BE, r2 b BE.
    PRO
    sub sp, #8
    mov r4, r0
    mov r5, r1
    mov r6, r2
    mov r0, r4
    movs r1, #64
    bl evm_bzero
    movs r7, #0
1:
    cmp r7, #32
    beq 6f
    movs r0, #0
    str r0, [sp]
2:
    ldr r3, [sp]
    cmp r3, #32
    beq 5f
    movs r0, #31
    subs r0, r0, r7
    ldrb r1, [r5, r0]
    movs r0, #31
    subs r0, r0, r3
    ldrb r0, [r6, r0]
    muls r0, r1
    adds r1, r7, r3
    mov r2, r0
    mov r0, r4
    bl evm_ripple
    ldr r3, [sp]
    adds r3, #1
    str r3, [sp]
    b 2b
5:
    adds r7, #1
    b 1b
6:
    add sp, #8
    EPI

FN evm_u256_mul
    @ r0 dst BE, r1 a, r2 b. Low 256 bits. dst may alias a and b.
    PRO
    sub sp, #64
    mov r4, r0
    mov r0, sp
    bl evm_u256_mul_full
    movs r5, #0
1:
    cmp r5, #32
    beq 2f
    mov r1, sp
    ldrb r0, [r1, r5]
    movs r1, #31
    subs r1, r1, r5
    strb r0, [r4, r1]
    adds r5, #1
    b 1b
2:
    add sp, #64
    EPI

@ r0 q, r1 a, r2 b, r3 rem. Copies a and b, so outputs may alias inputs.
@ Divisor 0 yields q = 0 and rem = 0.
FN evm_u256_divmod
    PRO
    sub sp, #80
    str r0, [sp, #64]
    str r3, [sp, #68]
    mov r4, r1
    mov r5, r2
    mov r0, sp
    mov r1, r4
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    ldr r0, [sp, #64]
    movs r1, #32
    bl evm_bzero
    ldr r0, [sp, #68]
    movs r1, #32
    bl evm_bzero
    mov r0, sp
    adds r0, #32
    bl evm_u256_iszero
    cmp r0, #0
    bne 9f
    movs r7, #255
1:
    ldr r0, [sp, #68]
    bl evm_u256_shl1
    mov r6, r0
    mov r0, sp
    mov r1, r7
    bl evm_u256_bit
    cmp r0, #0
    beq 2f
    ldr r0, [sp, #68]
    adds r0, #31
    ldrb r1, [r0]
    movs r2, #1
    orrs r1, r2
    strb r1, [r0]
2:
    cmp r6, #0
    bne 3f
    ldr r0, [sp, #68]
    mov r1, sp
    adds r1, #32
    bl evm_u256_cmp
    cmp r0, #2
    beq 4f
3:
    ldr r0, [sp, #68]
    mov r1, r0
    mov r2, sp
    adds r2, #32
    bl evm_u256_sub
    ldr r0, [sp, #64]
    mov r1, r7
    bl evm_u256_setbit
4:
    cmp r7, #0
    beq 9f
    subs r7, #1
    b 1b
9:
    add sp, #80
    EPI

FN evm_u256_div
    PRO
    sub sp, #32
    mov r3, sp
    bl evm_u256_divmod
    add sp, #32
    EPI

FN evm_u256_mod
    PRO
    sub sp, #32
    mov r3, r0
    mov r0, sp
    bl evm_u256_divmod
    add sp, #32
    EPI

FN evm_u256_sdiv
    PRO
    mov r4, r0
    sub sp, #128
    mov r5, r1
    mov r6, r2
    mov r0, sp
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    mov r1, r6
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    bl evm_u256_iszero
    cmp r0, #0
    beq 1f
    mov r0, r4
    movs r1, #32
    bl evm_bzero
    b 9f
1:
    mov r0, sp
    ldrb r0, [r0]
    lsrs r6, r0, #7
    mov r0, sp
    adds r0, #32
    ldrb r0, [r0]
    lsrs r7, r0, #7
    cmp r6, #0
    beq 2f
    mov r0, sp
    mov r1, sp
    bl evm_u256_neg
2:
    cmp r7, #0
    beq 3f
    mov r0, sp
    adds r0, #32
    mov r1, r0
    bl evm_u256_neg
3:
    mov r0, sp
    adds r0, #64
    mov r1, sp
    mov r2, sp
    adds r2, #32
    mov r3, sp
    adds r3, #96
    bl evm_u256_divmod
    cmp r6, r7
    beq 4f
    mov r0, sp
    adds r0, #64
    mov r1, r0
    bl evm_u256_neg
4:
    mov r0, r4
    mov r1, sp
    adds r1, #64
    movs r2, #32
    bl evm_memcpy
9:
    add sp, #128
    EPI

FN evm_u256_smod
    PRO
    mov r4, r0
    sub sp, #128
    mov r5, r1
    mov r6, r2
    mov r0, sp
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    mov r1, r6
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    bl evm_u256_iszero
    cmp r0, #0
    beq 1f
    mov r0, r4
    movs r1, #32
    bl evm_bzero
    b 9f
1:
    mov r0, sp
    ldrb r0, [r0]
    lsrs r6, r0, #7
    mov r0, sp
    adds r0, #32
    ldrb r0, [r0]
    lsrs r7, r0, #7
    cmp r6, #0
    beq 2f
    mov r0, sp
    mov r1, sp
    bl evm_u256_neg
2:
    cmp r7, #0
    beq 3f
    mov r0, sp
    adds r0, #32
    mov r1, r0
    bl evm_u256_neg
3:
    mov r0, sp
    adds r0, #64
    mov r1, sp
    mov r2, sp
    adds r2, #32
    mov r3, sp
    adds r3, #96
    bl evm_u256_divmod
    cmp r6, #0
    beq 4f
    mov r0, sp
    adds r0, #96
    mov r1, r0
    bl evm_u256_neg
4:
    mov r0, r4
    mov r1, sp
    adds r1, #96
    movs r2, #32
    bl evm_memcpy
9:
    add sp, #128
    EPI

FN evm_u256_slt
    PRO
    mov r4, r0
    mov r5, r1
    mov r6, r2
    ldrb r0, [r5]
    lsrs r0, r0, #7
    ldrb r1, [r6]
    lsrs r1, r1, #7
    cmp r0, r1
    beq 1f
    mov r1, r0
    mov r0, r4
    bl evm_u256_setbool
    b 2f
1:
    mov r0, r4
    mov r1, r5
    mov r2, r6
    bl evm_u256_lt
2:
    EPI

FN evm_u256_sgt
    PRO
    mov r3, r1
    mov r1, r2
    mov r2, r3
    bl evm_u256_slt
    EPI

FN evm_mod512
    @ r0 dst BE, r1 prod LE 64, r2 modulus BE. Modulus 0 yields 0.
    PRO
    sub sp, #80
    str r0, [sp, #64]
    str r1, [sp, #68]
    mov r4, r2
    mov r0, sp
    mov r1, r4
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    movs r1, #32
    bl evm_bzero
    mov r0, sp
    bl evm_u256_iszero
    cmp r0, #0
    beq 1f
    ldr r0, [sp, #64]
    movs r1, #32
    bl evm_bzero
    b 9f
1:
    movs r7, #255
    lsls r7, r7, #1
    adds r7, #1
2:
    mov r0, sp
    adds r0, #32
    bl evm_u256_shl1
    mov r6, r0
    ldr r0, [sp, #68]
    mov r1, r7
    bl evm_le_bit
    cmp r0, #0
    beq 3f
    mov r0, sp
    adds r0, #63
    ldrb r1, [r0]
    movs r2, #1
    orrs r1, r2
    strb r1, [r0]
3:
    cmp r6, #0
    bne 4f
    mov r0, sp
    adds r0, #32
    mov r1, sp
    bl evm_u256_cmp
    cmp r0, #2
    beq 5f
4:
    mov r0, sp
    adds r0, #32
    mov r1, r0
    mov r2, sp
    bl evm_u256_sub
5:
    cmp r7, #0
    beq 6f
    subs r7, #1
    b 2b
6:
    ldr r0, [sp, #64]
    mov r1, sp
    adds r1, #32
    movs r2, #32
    bl evm_memcpy
9:
    add sp, #80
    EPI

FN evm_u256_addmod
    @ r0 dst, r1 a, r2 b, r3 modulus
    PRO
    mov r7, r0
    sub sp, #160
    mov r4, r1
    mov r5, r2
    mov r6, r3
    mov r0, r6
    bl evm_u256_iszero
    cmp r0, #0
    beq 1f
    mov r0, r7
    movs r1, #32
    bl evm_bzero
    b 9f
1:
    mov r0, sp
    mov r1, r4
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #64
    mov r1, r6
    movs r2, #32
    bl evm_memcpy
    @ a % m
    mov r0, sp
    adds r0, #96
    mov r1, sp
    mov r2, sp
    adds r2, #64
    mov r3, sp
    adds r3, #128
    bl evm_u256_divmod
    mov r0, sp
    mov r1, sp
    adds r1, #128
    movs r2, #32
    bl evm_memcpy
    @ b % m
    mov r0, sp
    adds r0, #96
    mov r1, sp
    adds r1, #32
    mov r2, sp
    adds r2, #64
    mov r3, sp
    adds r3, #128
    bl evm_u256_divmod
    mov r0, sp
    adds r0, #32
    mov r1, sp
    adds r1, #128
    movs r2, #32
    bl evm_memcpy
    @ sum
    mov r0, sp
    adds r0, #128
    mov r1, sp
    mov r2, sp
    adds r2, #32
    bl evm_u256_add
    mov r6, r0
    mov r0, sp
    adds r0, #128
    mov r1, sp
    adds r1, #64
    bl evm_u256_cmp
    cmp r6, #0
    bne 2f
    cmp r0, #2
    beq 3f
2:
    mov r0, sp
    adds r0, #128
    mov r1, r0
    mov r2, sp
    adds r2, #64
    bl evm_u256_sub
3:
    mov r0, r7
    mov r1, sp
    adds r1, #128
    movs r2, #32
    bl evm_memcpy
9:
    add sp, #160
    EPI

FN evm_u256_mulmod
    PRO
    mov r4, r0
    sub sp, #112
    str r4, [sp, #96]
    mov r4, r1
    mov r5, r2
    mov r6, r3
    mov r0, r6
    bl evm_u256_iszero
    cmp r0, #0
    beq 1f
    ldr r0, [sp, #96]
    movs r1, #32
    bl evm_bzero
    b 9f
1:
    mov r0, sp
    mov r1, r4
    mov r2, r5
    bl evm_u256_mul_full
    @ modulus copy at sp+64
    mov r0, sp
    adds r0, #64
    mov r1, r6
    movs r2, #32
    bl evm_memcpy
    ldr r0, [sp, #96]
    mov r1, sp
    mov r2, sp
    adds r2, #64
    bl evm_mod512
9:
    add sp, #112
    EPI

FN evm_u256_exp
    @ r0 dst, r1 base, r2 exponent. 0^0 = 1.
    PRO
    sub sp, #128
    str r0, [sp, #96]
    mov r4, r1
    mov r5, r2
    mov r0, sp
    mov r1, r4
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #32
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    mov r0, sp
    adds r0, #64
    movs r1, #32
    bl evm_bzero
    mov r0, sp
    adds r0, #64
    movs r1, #1
    strb r1, [r0, #31]
1:
    mov r0, sp
    adds r0, #32
    bl evm_u256_iszero
    cmp r0, #0
    bne 4f
    mov r0, sp
    adds r0, #63
    ldrb r0, [r0]
    movs r1, #1
    ands r0, r1
    cmp r0, #0
    beq 2f
    mov r0, sp
    adds r0, #64
    mov r1, r0
    mov r2, sp
    bl evm_u256_mul
2:
    mov r0, sp
    mov r1, sp
    mov r2, sp
    bl evm_u256_mul
    mov r0, sp
    adds r0, #32
    movs r1, #0
    bl evm_u256_shr1
    b 1b
4:
    ldr r0, [sp, #96]
    mov r1, sp
    adds r1, #64
    movs r2, #32
    bl evm_memcpy
    add sp, #128
    EPI
