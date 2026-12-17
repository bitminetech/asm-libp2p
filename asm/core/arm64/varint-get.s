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
.include "pb-field.inc"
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
