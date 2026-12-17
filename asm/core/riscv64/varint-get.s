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

/* One field, with relative offsets into the input. A zero saved key
 * selects the first varint. Fixed values are read one byte at a time. */
LOCAL_FUNCTION libp2p_pb_next
    UNWIND_END_PROLOGUE
.option push
.option norvc
.include "pb-field.inc"
38: mv      a6, t4
    andi    a6, a6, 7
    srli    t4, t4, 3
    sd      t3, 0(a1)
    sd      t4, 8(a1)
    sd      a6, 16(a1)
    sd      a4, 24(a1)
    sd      a5, 32(a1)
    sd      a3, 40(a1)
    li      a0, 0
    ret
.option pop
END_FUNCTION libp2p_pb_next

/* Keep the protocol literals at their reviewed offsets. */
.space 86
