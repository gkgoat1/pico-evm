.syntax unified
.cpu cortex-m0plus
.thumb
.section .text,"ax",%progbits
.align 9
.global lwe_pointwise_acc
.type lwe_pointwise_acc,%function

@ out[i] += montgomery_reduce(a[i] * b[i])
@ r0 = out, r1 = a, r2 = b, r3 = unused pool.
lwe_pointwise_acc:
    push {r4, r5, r6, r7, lr}
    sub sp, #12
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0
.Lpointwise_acc_loop:
    cmp r7, #255
    bhi .Lpointwise_acc_done
    lsls r0, r7, #2
    ldr r1, [r5, r0]
    ldr r2, [r6, r0]
    movs r0, r1
    movs r1, r2
    bl .Lmont_product_pa
    lsls r1, r7, #2
    adds r1, r4
    ldr r2, [r1, #0]
    adds r2, r2, r0
    str r2, [r1, #0]
    adds r7, r7, #1
    b .Lpointwise_acc_loop
.Lpointwise_acc_done:
    movs r0, #0
    add sp, #12
    pop {r4, r5, r6, r7, pc}
