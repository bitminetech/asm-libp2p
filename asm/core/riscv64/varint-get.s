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
10: ld      a6, 0(a1)
    add     a0, a0, a6
    ld      t3, 8(a1)
    li      a3, 0
    li      t4, 0
    beq     t3, zero, 36f
11: li      a4, 0
    li      a5, 0
12: bgeu    a3, t3, 35f
13: add     t0, a0, a3
    lbu     a6, 0(t0)
    addi    a3, a3, 1
    li      t0, 63
    beq     a4, t0, 16f
14: mv      a7, a6
    andi    a7, a7, 127
    sll     a7, a7, a4
    add     a5, a5, a7
    li      t0, 128
    bltu    a6, t0, 17f
15: addi    a4, a4, 7
    j       12b
16: bne     a6, zero, 35f
17: bne     t4, zero, 30f
18: li      t0, 8
    bltu    a5, t0, 35f
19: mv      t4, a5
    mv      a6, a5
    andi    a6, a6, 7
    beq     a6, zero, 11b
20: li      t0, 2
    beq     a6, t0, 11b
21: li      t0, 1
    beq     a6, t0, 25f
22: li      t0, 5
    bne     a6, t0, 35f
23: sub     t3, t3, a3
    li      t0, 4
    bltu    t3, t0, 35f
24: li      t3, 32
    j       27f
25: sub     t3, t3, a3
    li      t0, 8
    bltu    t3, t0, 35f
26: li      t3, 64
27: li      a5, 0
    li      a4, 0
28: add     t0, a0, a3
    lbu     a6, 0(t0)
    sll     a6, a6, a4
    add     a5, a5, a6
    addi    a3, a3, 1
    addi    a4, a4, 8
    bne     a4, t3, 28b
29: j       33f
30: mv      a6, t4
    andi    a6, a6, 7
    beq     a6, zero, 33f
31: sub     t3, t3, a3
    bltu    t3, a5, 35f
32: mv      a4, a3
    add     a3, a3, a5
    j       34f
33: mv      a4, a5
    li      a5, 0
34: li      t3, 1
    j       38f
35: li      t3, -1
    j       37f
36: li      t3, 0
37: li      t4, 0
    li      a4, 0
    li      a5, 0
    li      a3, 0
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
