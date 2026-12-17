/* ControlExtensions. The transfer holds offset, count, flags,
 * penalty increment (one) and the binary64 behaviour counter.
 * Track the last scalar with key 80 through the scan. */
LOCAL_FUNCTION libp2p_ctl_extensions
    UNWIND_END_PROLOGUE

.option push
.option norvc
    ld      a2, 16(a1)
    andi    a2, a2, (PF_EXT_SEEN | PF_EXT_GOT)
    bne     a2, zero, 45f
    li      a2, 0
.include "pb-field.inc"
38: li      t0, 1
    bne     t3, t0, 41f
    li      t0, 80
    bne     t4, t0, 40f
    mv      a2, a4
40: ld      t3, 8(a1)
    li      t4, 0
    j       11b
41: ld      a6, 16(a1)
    beq     a2, zero, 42f
    ori     a6, a6, PF_PARTIAL
42: ori     a6, a6, PF_EXT_GOT
    sd      a6, 16(a1)
    li      a0, 0
    ret
45: addi    a0, a1, 32
    addi    a1, a1, 24
.option pop
    ADD_TO_COUNTER
END_FUNCTION libp2p_ctl_extensions
