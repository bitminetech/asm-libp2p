/*
 * The caller supplies an aligned destination span in a0 and a proven
 * writable extent in a1. The job's three words share no state bytes.
 */
.macro ZERO_FULL slot
    sd      a1, \slot(sp)
    sd      zero, (\slot + 8)(sp)
    sd      a1, (\slot + 16)(sp)
    mv      a1, a0
    addi    a0, sp, \slot
    call    libp2p_zero
.endm

.macro ZERO_RANGE slot, base, extent
    sub     a0, a0, \base
    sd      a0, (\slot + 8)(sp)
    sd      a1, (\slot + 16)(sp)
    sd      \extent, \slot(sp)
    mv      a1, \base
    addi    a0, sp, \slot
    call    libp2p_zero
.endm
