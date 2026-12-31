.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_highbits
.type lwe_highbits,%function

@ r0 = out high, r1 = input.
lwe_highbits:
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r0
    mov r5, r1
    movs r7, #0
.Lhighbits_loop:
    cmp r7, #255
    bhi .Lhighbits_done
    lsls r0, r7, #2
    ldr r0, [r5, r0]
    bl .Ldecompose_coeff_hb
    lsls r1, r7, #2
    adds r1, r4
    str r0, [r1, #0]
    adds r7, r7, #1
    b .Lhighbits_loop
.Lhighbits_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}

.Ldecompose_coeff_hb:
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
