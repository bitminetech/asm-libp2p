/* IDONTWANT(input, transfer, ring). The transfer carries the input span,
 * slot and message limits, remaining IDs, heartbeat, head and message count.
 * Each bytes field numbered one consumes an ID, including invalid lengths. */
LOCAL_FUNCTION libp2p_ctl_idontwant
    UNWIND_END_PROLOGUE
    ldr     x6, [x1, #16]
    cmp     x6, #0
    b.eq    49f
    ldr     x6, [x1, #56]
    ldr     x7, [x1, #24]
    cmp     x6, x7
    b.hs    49f
    add     x6, x6, #1
    str     x6, [x1, #56]
    ldr     x6, [x1, #32]
    cmp     x6, #0
    b.eq    49f
.include "pb-field.inc"
38: cmp     x8, #1
    b.ne    49f
    cmp     x9, #10
    b.ne    47f
    ldr     x6, [x1, #32]
    sub     x6, x6, #1
    str     x6, [x1, #32]
    sub     x6, x5, #1
    cmp     x6, #32
    b.hs    46f
    ldr     x6, [x1, #48]
    mov     x7, #48
    madd    x8, x6, x7, x2
    add     x6, x6, #1
    ldr     x7, [x1, #16]
    cmp     x6, x7
    b.ne    43f
    mov     x6, #0
43: str     x6, [x1, #48]
    ldr     x6, [x1, #40]
    str     x6, [x8]
    str     x5, [x8, #8]
    add     x8, x8, #16
44: ldrb    w6, [x0, x4]
    strb    w6, [x8]
    add     x4, x4, #1
    add     x8, x8, #1
    sub     x5, x5, #1
    cmp     x5, #0
    b.ne    44b
46: ldr     x6, [x1, #32]
    cmp     x6, #0
    b.eq    49f
47: ldr     x8, [x1, #8]
    mov     x9, #0
    b       11b
49: mov     x0, #0
    ret
END_FUNCTION libp2p_ctl_idontwant
