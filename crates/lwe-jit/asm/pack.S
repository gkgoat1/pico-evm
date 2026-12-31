.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_pack
.type lwe_pack,%function

@ r0 = output bytes, r1 = input coefficients, r3 = packing mode.
@ Mode 1 packs one w1 polynomial: four 6-bit values into three bytes.
lwe_pack:
    cmp r3, #1
    bne .Lpack_error
    push {r4, r5, r6, r7, lr}
    sub sp, #28
    mov r4, r0
    mov r5, r1
    movs r6, #0
.Lpack_loop:
    cmp r6, #63
    bhi .Lpack_done
    lsls r7, r6, #1
    adds r7, r6
    adds r7, r4                  @ out + 3 * group
    lsls r0, r6, #4              @ input + 16 * group
    ldr r1, [r5, r0]
    str r1, [sp, #0]             @ c0
    adds r0, r0, #4
    ldr r1, [r5, r0]
    str r1, [sp, #4]             @ c1
    adds r0, r0, #4
    ldr r1, [r5, r0]
    str r1, [sp, #8]             @ c2
    adds r0, r0, #4
    ldr r1, [r5, r0]
    str r1, [sp, #12]            @ c3

    ldr r0, [sp, #0]
    ldr r1, [sp, #4]
    lsls r1, r1, #6
    orrs r0, r1
    strb r0, [r7, #0]
    ldr r0, [sp, #4]
    lsrs r0, r0, #2
    ldr r1, [sp, #8]
    lsls r1, r1, #4
    orrs r0, r1
    strb r0, [r7, #1]
    ldr r0, [sp, #8]
    lsrs r0, r0, #4
    ldr r1, [sp, #12]
    lsls r1, r1, #2
    orrs r0, r1
    strb r0, [r7, #2]
    adds r6, r6, #1
    b .Lpack_loop
.Lpack_done:
    movs r0, #0
    add sp, #28
    pop {r4, r5, r6, r7, pc}
.Lpack_error:
    movs r0, #1
    bx lr
.ltorg
