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

/*
 * libp2p_pb_next(p, end) -> x0: 1 for a field, 0 at the end, NONE when the bytes
 * are not well formed; x1 the field number, x2 the wire type, x3 the value
 * (varint, 32- or 64-bit) or the start of the bytes (type 2), x4 the length
 * of the bytes, x5 the position after the field.
 */
LOCAL_FUNCTION libp2p_pb_next
    ENTER   48
    mov     x19, x0
    mov     x20, x1
    cmp     x19, x20
    b.hs    80f
    VARINT_GET
    cbz     x1, 90f
    cmn     x1, #1
    b.eq    90f
    add     x19, x19, x1
    lsr     x21, x0, #3
    and     x22, x0, #7
    cbz     x21, 90f
    cmp     x22, #0
    b.ne    1f
    mov     x0, x19                         /* varint */
    mov     x1, x20
    VARINT_GET
    cbz     x1, 90f
    cmn     x1, #1
    b.eq    90f
    mov     x3, x0
    mov     x4, #0
    add     x5, x19, x1
    b       70f
1:  cmp     x22, #1
    b.ne    2f
    sub     x9, x20, x19                    /* 64-bit */
    cmp     x9, #8
    b.lo    90f
    ldr     x3, [x19]
    mov     x4, #0
    add     x5, x19, #8
    b       70f
2:  cmp     x22, #5
    b.ne    3f
    sub     x9, x20, x19                    /* 32-bit */
    cmp     x9, #4
    b.lo    90f
    ldr     w3, [x19]
    mov     x4, #0
    add     x5, x19, #4
    b       70f
3:  cmp     x22, #2
    b.ne    90f
    mov     x0, x19                         /* length-delimited */
    mov     x1, x20
    VARINT_GET
    cbz     x1, 90f
    cmn     x1, #1
    b.eq    90f
    add     x3, x19, x1
    sub     x9, x20, x3
    cmp     x0, x9
    b.hi    90f
    mov     x4, x0
    add     x5, x3, x0
70: mov     x0, #1
    mov     x1, x21
    mov     x2, x22
    b       99f
80: mov     x0, #0
    mov     x5, x19
    b       99f
90: mov     x0, #NONE
99: LEAVE   48
END_FUNCTION libp2p_pb_next
