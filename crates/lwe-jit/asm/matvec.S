.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_matvec
.type lwe_matvec,%function

@ ML-DSA-44 out[4] = A[4][4] * v[4], row-major polynomials.
@ r0 = out, r1 = A, r2 = v, r3 = unused pool.
lwe_matvec:
    push {r4, r5, r6, r7, lr}
    sub sp, #44
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0                   @ row
.Lmatvec_row:
    cmp r7, #3
    bhi .Lmatvec_done
    movs r0, #0
    str r0, [sp, #4]              @ column
.Lmatvec_column:
    ldr r0, [sp, #4]
    cmp r0, #3
    bhi .Lmatvec_row_done
    movs r0, #0
    str r0, [sp, #8]              @ coefficient
.Lmatvec_coefficient:
    ldr r0, [sp, #8]
    cmp r0, #255
    bhi .Lmatvec_column_done

    @ Preserve &out[row * 256 + coefficient] across the helper call.
    lsls r0, r7, #8
    ldr r2, [sp, #8]
    adds r0, r0, r2
    lsls r0, r0, #2
    adds r0, r4
    str r0, [sp, #12]
    @ A[(row * 4 + column) * 256 + coefficient]
    lsls r0, r7, #2
    ldr r1, [sp, #4]
    adds r0, r0, r1
    lsls r0, r0, #8
    ldr r1, [sp, #8]
    adds r0, r0, r1
    lsls r0, r0, #2
    adds r0, r5
    ldr r0, [r0, #0]

    @ v[column * 256 + coefficient]
    ldr r1, [sp, #4]
    lsls r1, r1, #8
    ldr r2, [sp, #8]
    adds r1, r1, r2
    lsls r1, r1, #2
    adds r1, r6
    ldr r1, [r1, #0]
    bl .Lmont_product_mv

    ldr r1, [sp, #12]
    ldr r2, [sp, #4]
    cmp r2, #0
    bne .Lmatvec_accumulate
    str r0, [r1, #0]
    b .Lmatvec_next
.Lmatvec_accumulate:
    ldr r3, [r1, #0]
    adds r3, r3, r0
    str r3, [r1, #0]
.Lmatvec_next:
    ldr r0, [sp, #8]
    adds r0, r0, #1
    str r0, [sp, #8]
    b .Lmatvec_coefficient
.Lmatvec_column_done:
    ldr r0, [sp, #4]
    adds r0, r0, #1
    str r0, [sp, #4]
    b .Lmatvec_column
.Lmatvec_row_done:
    adds r7, r7, #1
    b .Lmatvec_row
.Lmatvec_done:
    movs r0, #0
    add sp, #44
    pop {r4, r5, r6, r7, pc}
