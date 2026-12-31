.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_makehint
.type lwe_makehint,%function

@ r0 = out, r1 = a0, r2 = a1; gamma2 = 95232.
lwe_makehint:
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r1
    mov r5, r2
    mov r6, r0
    movs r7, #0
.Lmakehint_loop:
    cmp r7, #255
    bhi .Lmakehint_done
    lsls r0, r7, #2
    ldr r1, [r5, r0]
    ldr r0, [r4, r0]
    ldr r2, =95232
    cmp r0, r2
    bgt .Lmakehint_one
    movs r2, #0
    ldr r3, =95232
    subs r2, r2, r3
    cmp r0, r2
    blt .Lmakehint_one
    bne .Lmakehint_zero
    cmp r1, #0
    beq .Lmakehint_zero
.Lmakehint_one:
    movs r0, #1
    b .Lmakehint_store
.Lmakehint_zero:
    movs r0, #0
.Lmakehint_store:
    lsls r1, r7, #2
    adds r1, r6
    str r0, [r1, #0]
    adds r7, r7, #1
    b .Lmakehint_loop
.Lmakehint_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}
.ltorg
