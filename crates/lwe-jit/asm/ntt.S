.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 2
.global lwe_ntt
.type lwe_ntt,%function

@ int32_t lwe_ntt(int32_t *a, void *unused, void *unused,
@                  const int32_t *zetas)
@ r0 = polynomial, r3 = pool.  All calls and literals are local to this entry.
lwe_ntt:
    push {r4, r5, r6, r7, lr}
    sub sp, #44
    mov r4, r0
    mov r5, r3
    movs r6, #128                 @ len
    movs r7, #0                   @ k
.Lntt_len:
    cmp r6, #0
    beq .Lntt_done
    movs r0, #0
    str r0, [sp, #0]              @ start
.Lntt_start:
    ldr r0, [sp, #0]
    cmp r0, #255
    bhi .Lntt_next_len            @ start == 256
    adds r7, r7, #1
    lsls r0, r7, #2
    ldr r0, [r5, r0]
    str r0, [sp, #4]              @ zeta
    ldr r0, [sp, #0]
    str r0, [sp, #8]              @ j
    adds r0, r6
    str r0, [sp, #12]             @ end = start + len
.Lntt_butterfly:
    ldr r0, [sp, #8]
    ldr r1, [sp, #12]
    cmp r0, r1
    bcs .Lntt_block_done
    lsls r1, r0, #2
    adds r1, r4
    str r1, [sp, #16]             @ &a[j]
    adds r0, r6
    lsls r0, r0, #2
    adds r0, r4
    str r0, [sp, #20]             @ &a[j + len]
    ldr r1, [r0, #0]              @ a[j + len]
    ldr r0, [sp, #4]              @ zeta
    bl .Lmont_product
    ldr r1, [sp, #16]
    ldr r2, [sp, #20]
    ldr r3, [r1, #0]
    subs r3, r3, r0
    str r3, [r2, #0]              @ a[j + len] = a[j] - t
    ldr r3, [r1, #0]
    adds r3, r3, r0
    str r3, [r1, #0]              @ a[j] += t
    ldr r0, [sp, #8]
    adds r0, r0, #1
    str r0, [sp, #8]
    b .Lntt_butterfly
.Lntt_block_done:
    ldr r0, [sp, #8]
    adds r0, r6
    str r0, [sp, #0]              @ start = j + len
    b .Lntt_start
.Lntt_next_len:
    lsrs r6, r6, #1
    b .Lntt_len
.Lntt_done:
    movs r0, #0
    add sp, #44
    pop {r4, r5, r6, r7, pc}

@ r0:r1 = signed x:y, returned as montgomery_reduce((int64_t)x * y).
@ The local mul64 helper avoids an absolute compiler-rt call on ARMv6-M.
.Lmont_product:
    push {r4, r5, r6, r7, lr}
    sub sp, #28
    mov r4, r0
    mov r5, r1
    asrs r1, r4, #31
    movs r2, r5
    asrs r3, r5, #31
    movs r0, r4
    bl .Lmul64                    @ r0:r1 = x * y
    mov r4, r0                    @ a.low
    mov r5, r1                    @ a.high
    movs r2, r0
    ldr r3, =58728449             @ QINV
    muls r2, r3                   @ t = a.low * QINV (mod 2^32)
    movs r0, r2
    asrs r1, r2, #31
    ldr r2, =8380417              @ Q
    movs r3, #0
    bl .Lmul64                    @ r0:r1 = t * Q
    movs r2, #0
    cmp r4, r0
    bcs .Lmont_no_borrow
    movs r2, #1
.Lmont_no_borrow:
    subs r5, r5, r1
    subs r5, r5, r2               @ high32(a - t*Q - borrow)
    movs r0, r5
    add sp, #28
    pop {r4, r5, r6, r7, pc}

@ Thumb1 64x64 multiply, matching the prototype compiler-rt pattern.
@ Input r0:r1 and r2:r3 are low:high pairs; output is r0:r1.
.Lmul64:
    push {r4, r5, r6, r7, lr}
    sub sp, #28
    str r3, [sp, #12]
    mov r4, r2
    str r1, [sp, #8]
    str r0, [sp, #4]
    lsrs r5, r0, #16
    uxth r2, r2
    str r2, [sp, #0]
    mov r1, r5
    muls r1, r2
    uxth r2, r0
    lsrs r3, r4, #16
    mov r6, r2
    muls r6, r3
    movs r0, #0
    adds r1, r6, r1
    adcs r0, r0
    lsrs r6, r1, #16
    lsls r0, r0, #16
    adds r6, r0, r6
    lsls r0, r1, #16
    muls r5, r3
    ldr r1, [sp, #0]
    muls r2, r1
    adds r0, r2, r0
    adcs r5, r6
    ldr r2, [sp, #8]
    muls r2, r4
    ldr r1, [sp, #12]
    ldr r3, [sp, #4]
    muls r1, r3
    adds r1, r1, r2
    adds r1, r5, r1
    add sp, #28
    pop {r4, r5, r6, r7, pc}

.ltorg
.align 2
.size lwe_ntt, .-lwe_ntt
