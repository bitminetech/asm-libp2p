/* Input: aligned prefix and extents { staged, original }. Output: value and count.
 * Zero count reports an incomplete prefix, and all-ones reports malformed.
 * A nonterminal tenth byte can be classified from the extent alone.
 */
LOCAL_FUNCTION libp2p_varint_get
    UNWIND_END_PROLOGUE
    ld      a7, 8(a1)
    ld      a1, 0(a1)
    li      a3, 0                           # count
    li      a4, 0                           # shift
    li      a5, 0                           # value
    li      a6, 10
1:  bgeu    a3, a1, 8f
    add     t0, a0, a3
    lbu     t0, 0(t0)
    addi    a3, a3, 1
    beq     a3, a6, 6f
    andi    t1, t0, 127
    sll     t1, t1, a4
    add     a5, a5, t1
    addi    a4, a4, 7
    andi    t0, t0, 128
    bnez    t0, 1b
    j       9f
6:  beqz    t0, 9f                         # only zero can terminate byte 10
    andi    t0, t0, 254
    li      t1, 128
    bne     t0, t1, 7f
    beq     a7, a6, 8f                     # byte 11 need not be read
7:  li      a5, 0
    li      a3, -1
    j       9f
8:  li      a5, 0
    li      a3, 0
9:  sd      a5, 0(a2)
    sd      a3, 8(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_varint_get

/*
 * libp2p_pb_next(p, end) -> a0: 1 for a field, 0 at the end, NONE when the bytes
 * are not well formed; a1 the field number, a2 the wire type, a3 the value
 * (varint, 32- or 64-bit) or the start of the bytes (type 2), a4 the length
 * of the bytes, a5 the position after the field.
 */
LOCAL_FUNCTION libp2p_pb_next
    ENTER   48
    mv      s1, a0
    mv      s2, a1
    bgeu    s1, s2, 80f
    VARINT_GET
    beqz    a1, 90f
    li      t0, NONE
    beq     a1, t0, 90f
    add     s1, s1, a1
    srli    s3, a0, 3
    andi    s4, a0, 7
    beqz    s3, 90f
    bnez    s4, 1f
    mv      a0, s1                          # varint
    mv      a1, s2
    VARINT_GET
    beqz    a1, 90f
    li      t0, NONE
    beq     a1, t0, 90f
    mv      a3, a0
    li      a4, 0
    add     a5, s1, a1
    j       70f
1:  li      t0, 1
    bne     s4, t0, 2f
    sub     t0, s2, s1                      # 64-bit
    li      t1, 8
    bltu    t0, t1, 90f
    LE64    a3, s1, 8, t2, t1
    li      a4, 0
    addi    a5, s1, 8
    j       70f
2:  li      t0, 5
    bne     s4, t0, 3f
    sub     t0, s2, s1                      # 32-bit
    li      t1, 4
    bltu    t0, t1, 90f
    LE64    a3, s1, 4, t2, t1
    li      a4, 0
    addi    a5, s1, 4
    j       70f
3:  li      t0, 2
    bne     s4, t0, 90f
    mv      a0, s1                          # length-delimited
    mv      a1, s2
    VARINT_GET
    beqz    a1, 90f
    li      t0, NONE
    beq     a1, t0, 90f
    add     a3, s1, a1
    sub     t0, s2, a3
    bltu    t0, a0, 90f
    mv      a4, a0
    add     a5, a3, a0
70: li      a0, 1
    mv      a1, s3
    mv      a2, s4
    j       99f
80: li      a0, 0
    mv      a5, s1
    j       99f
90: li      a0, NONE
99: LEAVE   48
END_FUNCTION libp2p_pb_next
