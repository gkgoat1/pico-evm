@ Montgomery helpers instantiated with a unique label suffix by lwe-jit.
@ r0:r1 = signed x:y, returned as montgomery_reduce((int64_t)x * y).
.Lmont_product:
    push {r4, r5, r6, r7, lr}
    sub sp, #28
    mov r4, r0
    mov r5, r1
    asrs r1, r4, #31
    movs r2, r5
    asrs r3, r5, #31
    movs r0, r4
    bl .Lmul64
    mov r4, r0
    mov r5, r1
    movs r2, r0
    ldr r3, =58728449
    muls r2, r3
    movs r0, r2
    asrs r1, r2, #31
    ldr r2, =8380417
    movs r3, #0
    bl .Lmul64
    movs r2, #0
    cmp r4, r0
    bcs .Lmont_no_borrow
    movs r2, #1
.Lmont_no_borrow:
    subs r5, r5, r1
    subs r5, r5, r2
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
