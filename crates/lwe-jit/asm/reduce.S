.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_reduce
.type lwe_reduce,%function

@ r0 = out, r1 = input, r3 = mode (0 reduce32, 1 caddq).
lwe_reduce:
    cmp r3, #4
    bhi .Lreduce_error
    cmp r3, #2
    bhs .Lreduce_norm
    cmp r3, #1
    bhi .Lreduce_error
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r0
    mov r5, r1
    movs r7, #0
.Lreduce_loop:
    cmp r7, #255
    bhi .Lreduce_done
    lsls r0, r7, #2
    ldr r0, [r5, r0]
    cmp r3, #0
    bne .Lreduce_caddq
    movs r1, r0
    ldr r2, =4194304
    adds r1, r1, r2
    asrs r1, r1, #23
    ldr r2, =8380417
    muls r1, r2
    subs r0, r0, r1
    b .Lreduce_store
.Lreduce_caddq:
    movs r1, r0
    asrs r1, r1, #31
    ldr r2, =8380417
    ands r1, r2
    adds r0, r0, r1
.Lreduce_store:
    lsls r1, r7, #2
    adds r1, r4
    str r0, [r1, #0]
    adds r7, r7, #1
    b .Lreduce_loop
.Lreduce_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}
.Lreduce_norm:
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r0
    mov r5, r1
    movs r7, #0
.Lreduce_norm_loop:
    cmp r7, #255
    bhi .Lreduce_norm_done
    lsls r0, r7, #2
    ldr r0, [r5, r0]
    movs r1, r0
    asrs r1, r1, #31
    lsls r2, r0, #1
    ands r2, r1
    subs r1, r0, r2
    cmp r3, #2
    beq .Lreduce_norm_z
    cmp r3, #3
    beq .Lreduce_norm_w0
    ldr r2, =95232
    b .Lreduce_norm_compare
.Lreduce_norm_z:
    ldr r2, =130994
    b .Lreduce_norm_compare
.Lreduce_norm_w0:
    ldr r2, =95154
.Lreduce_norm_compare:
    cmp r1, r2
    bhs .Lreduce_norm_fail
    adds r7, r7, #1
    b .Lreduce_norm_loop
.Lreduce_norm_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}
.Lreduce_norm_fail:
    movs r0, #1
    add sp, #12
    pop {r4, r5, r6, r7, pc}

.Lreduce_error:
    movs r0, #1
    bx lr
.ltorg
