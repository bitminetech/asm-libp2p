/* Input: aligned prefix and extents { staged, original }. Output: value and count.
 * Zero count reports an incomplete prefix, and all-ones reports malformed.
 * A nonterminal tenth byte can be classified from the extent alone.
 */
LOCAL_FUNCTION libp2p_varint_get
    UNWIND_END_PROLOGUE
    ldr     x8, [x1, #8]
    ldr     x1, [x1]
    mov     x3, #0                          /* count */
    mov     x4, #0                          /* shift */
    mov     x5, #0                          /* value */
1:  cmp     x3, x1
    b.hs    8f
    ldrb    w6, [x0, x3]
    add     x3, x3, #1
    cmp     x3, #10
    b.eq    6f
    and     x7, x6, #127
    lsl     x7, x7, x4
    add     x5, x5, x7
    add     x4, x4, #7
    tbnz    w6, #7, 1b
    b       9f
6:  cbz     w6, 9f                         /* only zero can terminate byte 10 */
    and     w6, w6, #254
    cmp     w6, #128
    b.ne    7f
    cmp     x8, #10                        /* byte 11 need not be read */
    b.eq    8f
7:  mov     x5, #0
    mov     x3, #-1
    b       9f
8:  mov     x5, #0
    mov     x3, #0
9:  stp     x5, x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_varint_get

/* One field, with relative offsets into the input. A zero saved key
 * selects the first varint. Fixed values are read one byte at a time. */
LOCAL_FUNCTION libp2p_pb_next
    UNWIND_END_PROLOGUE
10: ldr     x6, [x1, #0]
    add     x0, x0, x6
    ldr     x8, [x1, #8]
    mov     x3, #0
    mov     x9, #0
    cmp     x8, #0
    b.eq    36f
11: mov     x4, #0
    mov     x5, #0
12: cmp     x3, x8
    b.hs    35f
13: ldrb    w6, [x0, x3]
    add     x3, x3, #1
    cmp     x4, #63
    b.eq    16f
14: add     x7, x6, #0
    and     x7, x7, #127
    lsl     x7, x7, x4
    add     x5, x5, x7
    cmp     x6, #128
    b.lo    17f
15: add     x4, x4, #7
    b       12b
16: cmp     x6, #0
    b.ne    35f
17: cmp     x9, #0
    b.ne    30f
18: cmp     x5, #8
    b.lo    35f
19: add     x9, x5, #0
    add     x6, x5, #0
    and     x6, x6, #7
    cmp     x6, #0
    b.eq    11b
20: cmp     x6, #2
    b.eq    11b
21: cmp     x6, #1
    b.eq    25f
22: cmp     x6, #5
    b.ne    35f
23: sub     x8, x8, x3
    cmp     x8, #4
    b.lo    35f
24: mov     x8, #32
    b       27f
25: sub     x8, x8, x3
    cmp     x8, #8
    b.lo    35f
26: mov     x8, #64
27: mov     x5, #0
    mov     x4, #0
28: ldrb    w6, [x0, x3]
    lsl     x6, x6, x4
    add     x5, x5, x6
    add     x3, x3, #1
    add     x4, x4, #8
    cmp     x4, x8
    b.ne    28b
29: b       33f
30: add     x6, x9, #0
    and     x6, x6, #7
    cmp     x6, #0
    b.eq    33f
31: sub     x8, x8, x3
    cmp     x8, x5
    b.lo    35f
32: add     x4, x3, #0
    add     x3, x3, x5
    b       34f
33: add     x4, x5, #0
    mov     x5, #0
34: mov     x8, #1
    b       38f
35: mov     x8, #-1
    b       37f
36: mov     x8, #0
37: mov     x9, #0
    mov     x4, #0
    mov     x5, #0
    mov     x3, #0
38: add     x6, x9, #0
    and     x6, x6, #7
    lsr     x9, x9, #3
    str     x8, [x1, #0]
    str     x9, [x1, #8]
    str     x6, [x1, #16]
    str     x4, [x1, #24]
    str     x5, [x1, #32]
    str     x3, [x1, #40]
    mov     x0, #0
    ret
END_FUNCTION libp2p_pb_next

/* Keep the protocol literals at their reviewed offsets. */
.space 152
