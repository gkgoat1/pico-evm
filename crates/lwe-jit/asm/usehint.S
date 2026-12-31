.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_usehint
.type lwe_usehint,%function

@ r0 = out, r1 = input, r2 = hints; gamma2 = 95232.
lwe_usehint:
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r1
    mov r5, r2
    mov r6, r0
    movs r7, #0
.Lusehint_loop:
    cmp r7, #255
    bhi .Lusehint_done
    lsls r0, r7, #2
    ldr r1, [r5, r0]
    str r1, [sp, #0]
    ldr r0, [r4, r0]
    bl .Ldecompose_coeff_uh
    ldr r2, [sp, #0]
    cmp r2, #0
    beq .Lusehint_store
    cmp r1, #0
    bgt .Lusehint_positive
    cmp r0, #0
    bne .Lusehint_decrement
    movs r0, #43
    b .Lusehint_store
.Lusehint_decrement:
    subs r0, r0, #1
    b .Lusehint_store
.Lusehint_positive:
    cmp r0, #43
    beq .Lusehint_wrap_zero
    adds r0, r0, #1
    b .Lusehint_store
.Lusehint_wrap_zero:
    movs r0, #0
.Lusehint_store:
    lsls r1, r7, #2
    adds r1, r6
    str r0, [r1, #0]
    adds r7, r7, #1
    b .Lusehint_loop
.Lusehint_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}

.Ldecompose_coeff_uh:
    push {r4, r5, lr}
    sub sp, #4
    mov r4, r0
    ldr r1, =127
    adds r0, r0, r1
    asrs r0, r0, #7
    ldr r1, =11275
    muls r0, r1
    ldr r1, =8388608
    adds r0, r0, r1
    lsrs r0, r0, #24
    movs r1, r0
    movs r2, #43
    subs r2, r2, r1
    asrs r2, r2, #31
    ands r2, r1
    eors r0, r2
    mov r5, r0
    movs r1, r0
    ldr r2, =190464
    muls r1, r2
    movs r2, r4
    subs r2, r2, r1
    ldr r3, =4190208
    subs r3, r3, r2
    asrs r3, r3, #31
    ldr r1, =8380417
    ands r3, r1
    subs r2, r2, r3
    movs r0, r5
    movs r1, r2
    add sp, #4
    pop {r4, r5, pc}
.ltorg
