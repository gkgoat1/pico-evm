.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_power2round
.type lwe_power2round,%function

@ r0 = out high, r1 = input, r2 = out low; d = 13.
lwe_power2round:
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0
.Lpower2round_loop:
    cmp r7, #255
    bhi .Lpower2round_done
    lsls r0, r7, #2
    ldr r0, [r5, r0]
    ldr r1, =4095
    adds r0, r0, r1
    asrs r0, r0, #13              @ a1
    movs r1, r0
    lsls r1, r1, #13
    lsls r2, r7, #2
    ldr r3, [r5, r2]
    subs r1, r3, r1               @ a0
    adds r2, r4
    str r0, [r2, #0]
    lsls r3, r7, #2
    adds r3, r6
    str r1, [r3, #0]
    adds r7, r7, #1
    b .Lpower2round_loop
.Lpower2round_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}
.ltorg
