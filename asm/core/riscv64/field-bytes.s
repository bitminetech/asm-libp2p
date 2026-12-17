/* The transfer initially contains offset, available count and wanted
 * field. On success the first two words become start and byte count. */
LOCAL_FUNCTION libp2p_field_bytes
    UNWIND_END_PROLOGUE
.option push
.option norvc
.include "pb-field.inc"
38: li      t0, 1
    bne     t3, t0, 42f
39: mv      a6, t4
    andi    a6, a6, 7
    li      t0, 2
    bne     a6, t0, 41f
40: srli    t4, t4, 3
    ld      a7, 16(a1)
    beq     t4, a7, 43f
41: ld      t3, 8(a1)
    li      t4, 0
    j       11b
42: li      a4, 0
    li      a5, 0
43: sd      a4, 0(a1)
    sd      a5, 8(a1)
    li      a0, 0
    ret
.option pop
END_FUNCTION libp2p_field_bytes
