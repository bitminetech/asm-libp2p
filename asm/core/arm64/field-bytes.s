/* The transfer initially contains offset, available count and wanted
 * field. On success the first two words become start and byte count. */
LOCAL_FUNCTION libp2p_field_bytes
    UNWIND_END_PROLOGUE
.include "pb-field.inc"
38: cmp     x8, #1
    b.ne    42f
39: add     x6, x9, #0
    and     x6, x6, #7
    cmp     x6, #2
    b.ne    41f
40: lsr     x9, x9, #3
    ldr     x7, [x1, #16]
    cmp     x9, x7
    b.eq    43f
41: ldr     x8, [x1, #8]
    mov     x9, #0
    b       11b
42: mov     x4, #0
    mov     x5, #0
43: str     x4, [x1, #0]
    str     x5, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION libp2p_field_bytes
