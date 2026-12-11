/* Aligned copy job and source/state arguments. */
.macro COPY_BODY
    ldr     x3, [x0, #40]
    ldr     x4, [x0, #32]
    ldr     x7, [x0, #16]
    cmp     x7, x4
    b.lo    8f
    sub     x7, x7, x4
    cmp     x7, x3
    b.lo    8f
    ldr     x5, [x0, #24]
    ldr     x7, [x0, #8]
    ldr     x6, [x0]
    cbz     x6, 3f
    cmp     x6, #1
    b.ne    9f
    cbnz    x7, 9f
    cmp     x4, x5
    b.ls    2f
    sub     x8, x4, x5
    cmp     x8, x3
    b.lo    9f
2:  mov     x1, x2
    ldr     x7, [x0, #16]
3:  cmp     x7, x5
    b.lo    8f
    sub     x7, x7, x5
    cmp     x7, x3
    b.lo    8f
    add     x1, x1, x5
    add     x2, x2, x4
4:  cmp     x3, #8
    b.lo    5f
    ldr     x4, [x1], #8
    str     x4, [x2], #8
    sub     x3, x3, #8
    b       4b
5:  cbz     x3, 7f
    ldrb    w4, [x1], #1
    strb    w4, [x2], #1
    sub     x3, x3, #1
    b       5b
7:  mov     x0, #0
    ret
8:  mov     x0, #1
    ret
9:  mov     x0, #LIBP2P_INVALID_CONFIG
    ret
.endm

/* Stage only bytes inside the caller-established raw slice extents. */
.macro COPY_PACKED work
    str     x4, [sp, #(\work + 96)]
    str     x5, [sp, #(\work + 96 + 8)]
    str     x6, [sp, #(\work + 112)]
    str     x7, [sp, #(\work + 112 + 8)]
    str     x8, [sp, #(\work + 128)]
    str     x9, [sp, #(\work + 128 + 8)]
    str     x10, [sp, #(\work + 144)]
    str     x1, [sp, #(\work + 64)]
    str     x0, [sp, #(\work + 64 + 8)]
    str     x2, [sp, #(\work + 80)]
    str     xzr, [sp, #(\work + 0)]
    stp     xzr, xzr, [sp, #(\work + 24)]
9070: ldr     x3, [sp, #(\work + 80)]
    cbz     x3, 9076f
    mov     x4, #8
    cmp     x3, x4
    csel    x4, x3, x4, lo
    str     x4, [sp, #(\work + 8)]
    str     x4, [sp, #(\work + 8 + 8)]
    str     x4, [sp, #(\work + 40)]
    ldr     x1, [sp, #(\work + 64)]
    add     x5, sp, #(\work + 48)
    mov     x3, #0
9071: ldrb    w6, [x1, x3]
    strb    w6, [x5, x3]
    add     x3, x3, #1
    cmp     x3, x4
    b.lo    9071b
    add     x0, sp, #(\work + 0)
    add     x1, sp, #(\work + 48)
    add     x2, sp, #(\work + 56)
    bl      libp2p_copy
    ldr     x4, [sp, #(\work + 40)]
    ldr     x1, [sp, #(\work + 72)]
    add     x5, sp, #(\work + 56)
    mov     x3, #0
9074: ldrb    w6, [x5, x3]
    strb    w6, [x1, x3]
    add     x3, x3, #1
    cmp     x3, x4
    b.lo    9074b
    ldr     x5, [sp, #(\work + 64)]
    ldr     x6, [sp, #(\work + 64 + 8)]
    add     x5, x5, x4
    add     x6, x6, x4
    str     x5, [sp, #(\work + 64)]
    str     x6, [sp, #(\work + 64 + 8)]
    ldr     x5, [sp, #(\work + 80)]
    sub     x5, x5, x4
    str     x5, [sp, #(\work + 80)]
    b       9070b
9076: ldr     x1, [sp, #(\work + 64)]
    ldr     x0, [sp, #(\work + 72)]
    mov     x2, #0
    ldr     x4, [sp, #(\work + 96)]
    ldr     x5, [sp, #(\work + 96 + 8)]
    ldr     x6, [sp, #(\work + 112)]
    ldr     x7, [sp, #(\work + 112 + 8)]
    ldr     x8, [sp, #(\work + 128)]
    ldr     x9, [sp, #(\work + 128 + 8)]
    ldr     x10, [sp, #(\work + 144)]
.endm

/* Known disjoint buffers with caller-established accessible extents. */
.macro COPY_DIRECT work, dst, src, dst_size, src_size
    str     x4, [sp, #(\work + 96)]
    str     x5, [sp, #(\work + 96 + 8)]
    str     x6, [sp, #(\work + 112)]
    str     x7, [sp, #(\work + 112 + 8)]
    str     x8, [sp, #(\work + 128)]
    str     x1, [sp, #(\work + 64)]
    str     x0, [sp, #(\work + 64 + 8)]
    str     x2, [sp, #(\work + 88)]
    str     xzr, [sp, #(\work + 0)]
    mov     x3, #\src_size
    mov     x4, #\dst_size
    str     x3, [sp, #(\work + 8)]
    str     x4, [sp, #(\work + 8 + 8)]
    sub     x1, x1, \src
    sub     x0, x0, \dst
    str     x1, [sp, #(\work + 24)]
    str     x0, [sp, #(\work + 24 + 8)]
    str     x2, [sp, #(\work + 40)]
    add     x0, sp, #(\work + 0)
    mov     x1, \src
    mov     x2, \dst
    bl      libp2p_copy
    ldr     x1, [sp, #(\work + 64)]
    ldr     x0, [sp, #(\work + 64 + 8)]
    ldr     x3, [sp, #(\work + 88)]
    add     x1, x1, x3
    add     x0, x0, x3
    mov     x2, #0
    ldr     x4, [sp, #(\work + 96)]
    ldr     x5, [sp, #(\work + 96 + 8)]
    ldr     x6, [sp, #(\work + 112)]
    ldr     x7, [sp, #(\work + 112 + 8)]
    ldr     x8, [sp, #(\work + 128)]
.endm

/* Both raw positions are in the same aligned state buffer. */
.macro COPY_WITHIN work, size
    str     x4, [sp, #(\work + 96)]
    str     x5, [sp, #(\work + 96 + 8)]
    str     x6, [sp, #(\work + 112)]
    str     x7, [sp, #(\work + 112 + 8)]
    str     x8, [sp, #(\work + 128)]
    str     x1, [sp, #(\work + 64)]
    str     x0, [sp, #(\work + 64 + 8)]
    str     x2, [sp, #(\work + 88)]
    mov     x3, #1
    stp     x3, xzr, [sp, #(\work + 0)]
    MOV64   x3, \size
    str     x3, [sp, #(\work + 16)]
    sub     x1, x1, x0
    stp     x1, xzr, [sp, #(\work + 24)]
    str     x2, [sp, #(\work + 40)]
    mov     x2, x0
    add     x0, sp, #(\work + 0)
    add     x1, sp, #(\work + 48)
    bl      libp2p_copy
    ldr     x1, [sp, #(\work + 64)]
    ldr     x0, [sp, #(\work + 64 + 8)]
    ldr     x3, [sp, #(\work + 88)]
    add     x1, x1, x3
    add     x0, x0, x3
    mov     x2, #0
    ldr     x4, [sp, #(\work + 96)]
    ldr     x5, [sp, #(\work + 96 + 8)]
    ldr     x6, [sp, #(\work + 112)]
    ldr     x7, [sp, #(\work + 112 + 8)]
    ldr     x8, [sp, #(\work + 128)]
.endm
