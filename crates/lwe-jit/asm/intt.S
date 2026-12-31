.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_intt
.type lwe_intt,%function

@ int32_t lwe_intt(int32_t *a, void *unused, void *unused,
@                  const int32_t *zetas)
@ Inverse NTT followed by multiplication by F_INVNTT.
lwe_intt:
    push {r4, r5, r6, r7, lr}
    sub sp, #44
    mov r4, r0
    mov r5, r3
    movs r6, #1                   @ len
    movs r7, #1
    lsls r7, r7, #8               @ k = 256
.Lintt_len:
    cmp r6, #255
    bhi .Lintt_scale              @ len == 256
    movs r0, #0
    str r0, [sp, #0]              @ start
.Lintt_start:
    ldr r0, [sp, #0]
    cmp r0, #255
    bhi .Lintt_next_len
    subs r7, r7, #1
    lsls r0, r7, #2
    ldr r0, [r5, r0]
    movs r1, #0
    subs r0, r1, r0               @ -ZETAS[k]
    str r0, [sp, #4]
    ldr r0, [sp, #0]
    str r0, [sp, #8]              @ j
    adds r0, r6
    str r0, [sp, #12]             @ end
.Lintt_butterfly:
    ldr r0, [sp, #8]
    ldr r1, [sp, #12]
    cmp r0, r1
    bcs .Lintt_block_done
    lsls r1, r0, #2
    adds r1, r4
    str r1, [sp, #16]             @ &a[j]
    adds r0, r6
    lsls r0, r0, #2
    adds r0, r4
    str r0, [sp, #20]             @ &a[j + len]
    ldr r1, [sp, #16]
    ldr r2, [r1, #0]
    str r2, [sp, #24]             @ t = a[j]
    ldr r3, [r0, #0]              @ a[j + len]
    adds r2, r2, r3
    str r2, [r1, #0]              @ a[j] = t + upper
    ldr r2, [sp, #24]
    subs r2, r2, r3
    str r2, [r0, #0]              @ upper = t - upper
    ldr r0, [sp, #4]
    ldr r1, [sp, #20]
    ldr r1, [r1, #0]
    bl .Lintt_mont_product
    ldr r1, [sp, #20]
    str r0, [r1, #0]
    ldr r0, [sp, #8]
    adds r0, r0, #1
    str r0, [sp, #8]
    b .Lintt_butterfly
.Lintt_block_done:
    ldr r0, [sp, #8]
    adds r0, r6
    str r0, [sp, #0]
    b .Lintt_start
.Lintt_next_len:
    lsls r6, r6, #1
    b .Lintt_len

.Lintt_scale:
    movs r0, #0
    str r0, [sp, #0]
.Lintt_scale_loop:
    ldr r0, [sp, #0]
    cmp r0, #255
    bhi .Lintt_done
    lsls r0, r0, #2
    adds r0, r4
    str r0, [sp, #16]
    ldr r0, [r0, #0]
    ldr r1, =41978                @ F_INVNTT
    bl .Lintt_mont_product
    ldr r1, [sp, #16]
    str r0, [r1, #0]
    ldr r0, [sp, #0]
    adds r0, r0, #1
    str r0, [sp, #0]
    b .Lintt_scale_loop
.Lintt_done:
    movs r0, #0
    add sp, #44
    pop {r4, r5, r6, r7, pc}

.Lintt_mont_product:
    push {r4, r5, r6, r7, lr}
    sub sp, #28
    mov r4, r0
    mov r5, r1
    asrs r1, r4, #31
    movs r2, r5
    asrs r3, r5, #31
    movs r0, r4
    bl .Lintt_mul64
    mov r4, r0
    mov r5, r1
    movs r2, r0
    ldr r3, =58728449
    muls r2, r3
    movs r0, r2
    asrs r1, r2, #31
    ldr r2, =8380417
    movs r3, #0
    bl .Lintt_mul64
    movs r2, #0
    cmp r4, r0
    bcs .Lintt_mont_no_borrow
    movs r2, #1
.Lintt_mont_no_borrow:
    subs r5, r5, r1
    subs r5, r5, r2
    movs r0, r5
    add sp, #28
    pop {r4, r5, r6, r7, pc}

.Lintt_mul64:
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
.size lwe_intt, .-lwe_intt
