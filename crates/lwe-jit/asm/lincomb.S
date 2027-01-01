.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_lincomb
.type lwe_lincomb,%function

@ r0 = out, r1 = a, r2 = b, r3 = mode.
@ 0 = add/reduce32, 1 = subtract/reduce32, 2 = raw add, 3 = raw subtract.
lwe_lincomb:
    cmp r3, #3
    bhi .Llincomb_error
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0
.Llincomb_loop:
    cmp r7, #255
    bhi .Llincomb_done
    lsls r0, r7, #2
    ldr r1, [r6, r0]
    ldr r0, [r5, r0]
    cmp r3, #1
    bhi .Llincomb_raw
    cmp r3, #0
    bne .Llincomb_sub
    adds r0, r0, r1
    b .Llincomb_reduce
.Llincomb_sub:
    subs r0, r0, r1
    b .Llincomb_reduce
.Llincomb_raw:
    cmp r3, #2
    beq .Llincomb_add_raw
    subs r0, r0, r1
    b .Llincomb_store
.Llincomb_add_raw:
    adds r0, r0, r1
    b .Llincomb_store
.Llincomb_reduce:
    movs r1, r0
    ldr r2, =4194304
    adds r1, r1, r2
    asrs r1, r1, #23
    ldr r2, =8380417
    muls r1, r2
    subs r0, r0, r1
.Llincomb_store:
    lsls r1, r7, #2
    adds r1, r4
    str r0, [r1, #0]
    adds r7, r7, #1
    b .Llincomb_loop
.Llincomb_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}
.Llincomb_error:
    movs r0, #1
    bx lr
.ltorg
