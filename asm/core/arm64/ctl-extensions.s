/* ControlExtensions. The transfer holds offset, count, flags,
 * penalty increment (one) and the binary64 behaviour counter.
 * Track the last scalar with key 80 through the scan. */
LOCAL_FUNCTION libp2p_ctl_extensions
    UNWIND_END_PROLOGUE

    ldr     x2, [x1, #16]
    and     x2, x2, #(PF_EXT_SEEN | PF_EXT_GOT)
    cmp     x2, #0
    b.ne    45f
    mov     x2, #0
.include "pb-field.inc"
38: cmp     x8, #1
    b.ne    41f
    cmp     x9, #80
    b.ne    40f
    add     x2, x4, #0
40: ldr     x8, [x1, #8]
    mov     x9, #0
    b       11b
41: ldr     x6, [x1, #16]
    cmp     x2, #0
    b.eq    42f
    orr     x6, x6, #PF_PARTIAL
42: orr     x6, x6, #PF_EXT_GOT
    str     x6, [x1, #16]
    mov     x0, #0
    ret
45: add     x0, x1, #32
    add     x1, x1, #24
    ADD_TO_COUNTER
END_FUNCTION libp2p_ctl_extensions
