/* Aligned copy job and source/state arguments. */
.macro COPY_BODY
    ld      t0, 40(a0)
    ld      t1, 32(a0)
    ld      t4, 16(a0)
    bltu    t4, t1, 8f
    sub     t4, t4, t1
    bltu    t4, t0, 8f
    ld      t2, 24(a0)
    ld      t4, 8(a0)
    ld      t3, 0(a0)
    beqz    t3, 3f
    li      t5, 1
    bne     t3, t5, 9f
    bnez    t4, 9f
    bgeu    t2, t1, 2f
    sub     t5, t1, t2
    bltu    t5, t0, 9f
2:  mv      a1, a2
    ld      t4, 16(a0)
3:  bltu    t4, t2, 8f
    sub     t4, t4, t2
    bltu    t4, t0, 8f
    add     a1, a1, t2
    add     a2, a2, t1
    or      t4, a1, a2
    andi    t4, t4, 7
    bnez    t4, 5f
    li      t4, 8
4:  bltu    t0, t4, 5f
    ld      t5, 0(a1)
    sd      t5, 0(a2)
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    t0, t0, -8
    j       4b
5:  beqz    t0, 7f
    lbu     t5, 0(a1)
    sb      t5, 0(a2)
    addi    a1, a1, 1
    addi    a2, a2, 1
    addi    t0, t0, -1
    j       5b
7:  li      a0, 0
    ret
8:  li      a0, 1
    ret
9:  li      a0, LIBP2P_INVALID_CONFIG
    ret
.endm

/* Stage only bytes inside the caller-established raw slice extents. */
.macro COPY_PACKED work
    sd      t3, (\work + 96)(sp)
    sd      t4, (\work + 104)(sp)
    sd      t5, (\work + 112)(sp)
    sd      t6, (\work + 120)(sp)
    sd      a1, (\work + 64)(sp)
    sd      a0, (\work + 72)(sp)
    sd      a2, (\work + 80)(sp)
    sd      zero, (\work + 0)(sp)
    sd      zero, (\work + 24)(sp)
    sd      zero, (\work + 32)(sp)
9070: ld      t0, (\work + 80)(sp)
    beqz    t0, 9076f
    li      t1, 8
    bgeu    t0, t1, 9071f
    mv      t1, t0
9071: sd      t1, (\work + 8)(sp)
    sd      t1, (\work + 16)(sp)
    sd      t1, (\work + 40)(sp)
    ld      a1, (\work + 64)(sp)
    addi    a0, sp, (\work + 48)
    add     t2, a0, t1
9072: lbu     t0, 0(a1)
    sb      t0, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    bne     a0, t2, 9072b
    addi    a0, sp, (\work + 0)
    addi    a1, sp, (\work + 48)
    addi    a2, sp, (\work + 56)
    call    libp2p_copy
    ld      t1, (\work + 40)(sp)
    ld      a0, (\work + 72)(sp)
    addi    a1, sp, (\work + 56)
    add     t2, a1, t1
9074: lbu     t0, 0(a1)
    sb      t0, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    bne     a1, t2, 9074b
    sd      a0, (\work + 72)(sp)
    ld      t0, (\work + 64)(sp)
    add     t0, t0, t1
    sd      t0, (\work + 64)(sp)
    ld      t0, (\work + 80)(sp)
    sub     t0, t0, t1
    sd      t0, (\work + 80)(sp)
    j       9070b
9076: ld      a1, (\work + 64)(sp)
    ld      a0, (\work + 72)(sp)
    li      a2, 0
    ld      t3, (\work + 96)(sp)
    ld      t4, (\work + 104)(sp)
    ld      t5, (\work + 112)(sp)
    ld      t6, (\work + 120)(sp)
.endm

/* Known disjoint buffers with caller-established accessible extents. */
.macro COPY_DIRECT work, dst, src, dst_size, src_size
    sd      t3, (\work + 96)(sp)
    sd      t4, (\work + 104)(sp)
    sd      t5, (\work + 112)(sp)
    sd      a1, (\work + 64)(sp)
    sd      a0, (\work + 72)(sp)
    sd      a2, (\work + 88)(sp)
    sd      zero, (\work + 0)(sp)
    li      t0, \src_size
    sd      t0, (\work + 8)(sp)
    li      t0, \dst_size
    sd      t0, (\work + 16)(sp)
    sub     a1, a1, \src
    sub     a0, a0, \dst
    sd      a1, (\work + 24)(sp)
    sd      a0, (\work + 32)(sp)
    sd      a2, (\work + 40)(sp)
    addi    a0, sp, (\work + 0)
    mv      a1, \src
    mv      a2, \dst
    call    libp2p_copy
    ld      a1, (\work + 64)(sp)
    ld      a0, (\work + 72)(sp)
    ld      t0, (\work + 88)(sp)
    add     a1, a1, t0
    add     a0, a0, t0
    li      a2, 0
    ld      t3, (\work + 96)(sp)
    ld      t4, (\work + 104)(sp)
    ld      t5, (\work + 112)(sp)
.endm

/* Both raw positions are in the same aligned state buffer. */
.macro COPY_WITHIN work, size
    sd      t3, (\work + 96)(sp)
    sd      t4, (\work + 104)(sp)
    sd      t5, (\work + 112)(sp)
    sd      a1, (\work + 64)(sp)
    sd      a0, (\work + 72)(sp)
    sd      a2, (\work + 88)(sp)
    li      t0, 1
    sd      t0, (\work + 0)(sp)
    sd      zero, (\work + 8)(sp)
    li      t0, \size
    sd      t0, (\work + 16)(sp)
    sub     a1, a1, a0
    sd      a1, (\work + 24)(sp)
    sd      zero, (\work + 32)(sp)
    sd      a2, (\work + 40)(sp)
    mv      a2, a0
    addi    a0, sp, (\work + 0)
    addi    a1, sp, (\work + 48)
    call    libp2p_copy
    ld      a1, (\work + 64)(sp)
    ld      a0, (\work + 72)(sp)
    ld      t0, (\work + 88)(sp)
    add     a1, a1, t0
    add     a0, a0, t0
    li      a2, 0
    ld      t3, (\work + 96)(sp)
    ld      t4, (\work + 104)(sp)
    ld      t5, (\work + 112)(sp)
.endm
