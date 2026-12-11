/*
 * The caller supplies an aligned destination span in x0 and a proven
 * writable extent in x1. The job's three words share no state bytes.
 */
.macro ZERO_FULL slot
    str     x1, [sp, #\slot]
    str     xzr, [sp, #(\slot + 8)]
    str     x1, [sp, #(\slot + 16)]
    mov     x1, x0
    add     x0, sp, #\slot
    bl      libp2p_zero
.endm

.macro ZERO_RANGE slot, base, extent
    sub     x0, x0, \base
    str     x0, [sp, #(\slot + 8)]
    str     x1, [sp, #(\slot + 16)]
    str     \extent, [sp, #\slot]
    mov     x1, \base
    add     x0, sp, #\slot
    bl      libp2p_zero
.endm
