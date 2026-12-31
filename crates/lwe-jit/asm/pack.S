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
    beq .Lpack_w1
    cmp r3, #4
    beq .Lpack_signature
    b .Lpack_error
.Lpack_w1:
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
.Lpack_signature:
    push {r4, r5, r6, r7, lr}
    sub sp, #28
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0
.Lsignature_z_loop:
    cmp r7, #255
    bhi .Lsignature_hints_zero
    movs r0, r7
    lsls r0, r0, #4
    adds r0, r5
    ldr r1, [r0, #0]
    ldr r2, =131072
    subs r1, r2, r1
    str r1, [sp, #0]
    ldr r1, [r0, #4]
    ldr r2, =131072
    subs r1, r2, r1
    str r1, [sp, #4]
    ldr r1, [r0, #8]
    ldr r2, =131072
    subs r1, r2, r1
    str r1, [sp, #8]
    ldr r1, [r0, #12]
    ldr r2, =131072
    subs r1, r2, r1
    str r1, [sp, #12]
    movs r0, r7
    lsls r0, r0, #3
    adds r0, r7
    adds r0, r4
    adds r0, #32
    str r0, [sp, #16]
    ldr r3, [sp, #16]
    ldr r0, [sp, #0]
    strb r0, [r3, #0]
    ldr r0, [sp, #0]
    lsrs r0, r0, #8
    strb r0, [r3, #1]
    ldr r0, [sp, #0]
    lsrs r0, r0, #16
    ldr r1, [sp, #4]
    lsls r1, r1, #2
    orrs r0, r1
    strb r0, [r3, #2]
    ldr r0, [sp, #4]
    lsrs r0, r0, #6
    strb r0, [r3, #3]
    ldr r0, [sp, #4]
    lsrs r0, r0, #14
    ldr r1, [sp, #8]
    lsls r1, r1, #4
    orrs r0, r1
    strb r0, [r3, #4]
    ldr r0, [sp, #8]
    lsrs r0, r0, #4
    strb r0, [r3, #5]
    ldr r0, [sp, #8]
    lsrs r0, r0, #12
    ldr r1, [sp, #12]
    lsls r1, r1, #6
    orrs r0, r1
    strb r0, [r3, #6]
    ldr r0, [sp, #12]
    lsrs r0, r0, #2
    strb r0, [r3, #7]
    ldr r0, [sp, #12]
    lsrs r0, r0, #10
    strb r0, [r3, #8]
    adds r7, r7, #1
    b .Lsignature_z_loop

.Lsignature_hints_zero:
    movs r0, r4
    ldr r1, =2336
    adds r0, r1
    movs r1, #0
    movs r2, #84
.Lsignature_zero_loop:
    strb r1, [r0, #0]
    adds r0, r0, #1
    subs r2, r2, #1
    bne .Lsignature_zero_loop
    movs r7, #0
    movs r0, #0
    str r0, [sp, #20]
.Lsignature_row:
    movs r5, #0
.Lsignature_hint_loop:
    cmp r5, #255
    bhi .Lsignature_row_done
    movs r0, r7
    lsls r0, r0, #10
    adds r0, r6
    movs r1, r5
    lsls r1, r1, #2
    adds r0, r1
    ldr r0, [r0, #0]
    cmp r0, #0
    beq .Lsignature_next_hint
    ldr r0, [sp, #20]
    cmp r0, #80
    bhs .Lsignature_error
    movs r0, r4
    ldr r1, =2336
    adds r0, r1
    ldr r1, [sp, #20]
    adds r0, r1
    strb r5, [r0, #0]
    ldr r0, [sp, #20]
    adds r0, r0, #1
    str r0, [sp, #20]
.Lsignature_next_hint:
    adds r5, r5, #1
    b .Lsignature_hint_loop
.Lsignature_row_done:
    movs r0, r7
    adds r0, r0, #80
    movs r1, r4
    ldr r2, =2336
    adds r1, r2
    adds r0, r1
    ldr r1, [sp, #20]
    strb r1, [r0, #0]
    adds r7, r7, #1
    cmp r7, #3
    bls .Lsignature_row
    movs r0, #0
    add sp, #28
    pop {r4, r5, r6, r7, pc}
.Lsignature_error:
    movs r0, #1
    add sp, #28
    pop {r4, r5, r6, r7, pc}

.Lpack_error:
    movs r0, #1
    bx lr
.ltorg
