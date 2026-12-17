/* IDONTWANT(input, transfer, ring). The transfer carries the input span,
 * slot and message limits, remaining IDs, heartbeat, head and message count.
 * Each bytes field numbered one consumes an ID, including invalid lengths. */
LOCAL_FUNCTION libp2p_ctl_idontwant
    UNWIND_END_PROLOGUE
.option push
.option norvc
    ld      a6, 16(a1)
    beq     a6, zero, 49f
    ld      a6, 56(a1)
    ld      a7, 24(a1)
    bgeu    a6, a7, 49f
    addi    a6, a6, 1
    sd      a6, 56(a1)
    ld      a6, 32(a1)
    beq     a6, zero, 49f
.include "pb-field.inc"
38: li      t0, 1
    bne     t3, t0, 49f
    li      t0, 10
    bne     t4, t0, 47f
    ld      a6, 32(a1)
    addi    a6, a6, -1
    sd      a6, 32(a1)
    addi    a6, a5, -1
    li      t0, 32
    bgeu    a6, t0, 46f
    ld      a6, 48(a1)
    li      t0, 48
    mul     t3, a6, t0
    add     t3, t3, a2
    addi    a6, a6, 1
    ld      t0, 16(a1)
    bne     a6, t0, 43f
    li      a6, 0
43: sd      a6, 48(a1)
    ld      a6, 40(a1)
    sd      a6, 0(t3)
    sd      a5, 8(t3)
    addi    t3, t3, 16
44: add     t0, a0, a4
    lbu     a6, 0(t0)
    sb      a6, 0(t3)
    addi    a4, a4, 1
    addi    t3, t3, 1
    addi    a5, a5, -1
    bne     a5, zero, 44b
46: ld      a6, 32(a1)
    beq     a6, zero, 49f
47: ld      t3, 8(a1)
    li      t4, 0
    j       11b
49: li      a0, 0
    ret
.option pop
END_FUNCTION libp2p_ctl_idontwant
