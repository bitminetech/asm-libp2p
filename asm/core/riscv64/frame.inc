/*
 * Frame and helper macros of the RISC-V core (RISC-V ELF psABI, LP64D).
 * The functions and their steps follow the ARM64 core one for one, with its
 * registers x0-x7 as a0-a7, x9-x15 as t0-t6, x19-x26 as s1-s8, d0-d7 as
 * fa0-fa7 and d16-d17 as ft0-ft1. Inside libp2p_step, s9 holds the state
 * and s10 the scratch; no function changes them.
 */

.set FL, 112                        /* ra, s0-s11 */

/*
 * Frame of a non-leaf function: ra and s0-s11 at sp, extra bytes of locals
 * at sp + FL (ARM64 [sp, k] for k below extra), then locals at
 * sp + FL + extra (ARM64 [sp, extra + 96 + k]). Both are multiples of 16.
 */
.macro ENTER locals, extra=0
    addi    sp, sp, -(FL + \extra + \locals)
    UNWIND_ALLOC (FL + \extra + \locals)
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s0, 8(sp)
    UNWIND_SAVE s0, 8
    sd      s1, 16(sp)
    UNWIND_SAVE s1, 16
    sd      s2, 24(sp)
    UNWIND_SAVE s2, 24
    sd      s3, 32(sp)
    UNWIND_SAVE s3, 32
    sd      s4, 40(sp)
    UNWIND_SAVE s4, 40
    sd      s5, 48(sp)
    UNWIND_SAVE s5, 48
    sd      s6, 56(sp)
    UNWIND_SAVE s6, 56
    sd      s7, 64(sp)
    UNWIND_SAVE s7, 64
    sd      s8, 72(sp)
    UNWIND_SAVE s8, 72
    sd      s9, 80(sp)
    UNWIND_SAVE s9, 80
    sd      s10, 88(sp)
    UNWIND_SAVE s10, 88
    sd      s11, 96(sp)
    UNWIND_SAVE s11, 96
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s0, 8(sp)
    UNWIND_RESTORE s0
    ld      s1, 16(sp)
    UNWIND_RESTORE s1
    ld      s2, 24(sp)
    UNWIND_RESTORE s2
    ld      s3, 32(sp)
    UNWIND_RESTORE s3
    ld      s4, 40(sp)
    UNWIND_RESTORE s4
    ld      s5, 48(sp)
    UNWIND_RESTORE s5
    ld      s6, 56(sp)
    UNWIND_RESTORE s6
    ld      s7, 64(sp)
    UNWIND_RESTORE s7
    ld      s8, 72(sp)
    UNWIND_RESTORE s8
    ld      s9, 80(sp)
    UNWIND_RESTORE s9
    ld      s10, 88(sp)
    UNWIND_RESTORE s10
    ld      s11, 96(sp)
    UNWIND_RESTORE s11
    addi    sp, sp, (FL + \extra + \locals)
    UNWIND_FREE (FL + \extra + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = state + the u64 at state + field: a table base. */
.macro TABLE reg, field
    ld      \reg, \field(s9)
    add     \reg, s9, \reg
.endm

/* reg = the config field of the state. */
.macro CFG reg, field
    ld      \reg, (ST_CONFIG + \field)(s9)
.endm

/* reg = scratch + off. */
.macro SCR reg, off
    li      \reg, \off
    add     \reg, s10, \reg
.endm

/* reg = the u64 at scratch + off, for any off. */
.macro LDSC reg, off
    li      \reg, \off
    add     \reg, s10, \reg
    ld      \reg, 0(\reg)
.endm

/* Frame of a function that keeps only ra. */
.macro FRAME
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
.endm

.macro UNFRAME
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
.endm

/* Aligned fixed-size arguments in the caller's frame; copy the wire bytes. */
.macro VARINT_PUT off
    sd      a1, \off(sp)
    sd      a0, (\off + 32)(sp)
    sd      a4, (\off + 40)(sp)
    addi    a0, sp, \off
    addi    a1, sp, (\off + 8)
    call    libp2p_varint_put
    ld      a1, (\off + 8)(sp)
    addi    a2, sp, (\off + 16)
    ld      a0, (\off + 32)(sp)
99:
    lbu     a3, 0(a2)
    sb      a3, 0(a0)
    addi    a2, a2, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    bnez    a1, 99b
    ld      a4, (\off + 40)(sp)
.endm

/* Stage the size and kind in a private request. Step sets the action list
 * offset to BL_FIXED. Recover the new record from the committed byte count. */
.macro APPEND_ACTION slot
    sd      a1, \slot(sp)
    sd      a0, (\slot + 8)(sp)
    ld      a0, SC_ACTIONS(s10)
    addi    a1, sp, \slot
    call    libp2p_action
    bnez    a0, 991f
    ld      a0, SC_ACTIONS(s10)
    ld      t0, LIBP2P_BL_COUNT(a0)
    ld      t1, \slot(sp)
    sub     t0, t0, t1
    addi    a0, a0, LIBP2P_BL_FIXED
    add     a0, a0, t0
    j       992f
991: li     a0, 0
992:
.endm

/* Use the step's explicit ActionList and reserve field, with a private result. */
.macro ACTION_ROOM result
    ld      a0, SC_ACTIONS(s10)
    addi    a1, s10, SC_RESERVE
    addi    a2, sp, \result
    call    libp2p_room
    ld      a0, \result(sp)
.endm

/* Snapshot the portable phase word, then read the Boolean result. */
.macro CONN_LIVE conn, slot
    lwu     t0, C_PHASE(\conn)
    sd      t0, \slot(sp)
    addi    a0, sp, \slot
    addi    a1, sp, (\slot + 8)
    call    libp2p_conn_live
    ld      a0, (\slot + 8)(sp)
.endm

/* Check the borrowed peer record and reload the Boolean from a caller-owned word. */
.macro GS_READY slot
    addi    a1, sp, \slot
    call    libp2p_gs_ready
    ld      a0, \slot(sp)
.endm

/* Stage only a borrowed right slice of matching length. Other spans use their
 * actual aligned base and the caller-established accessible extent. */
.macro COMPARE_BYTES work, left_extent, right_extent, stage_right, left_offset
    .if \stage_right
    bne     a1, a3, 9062f
    li      t0, \right_extent
    bltu    t0, a3, 9062f
    addi    t0, sp, (\work + 64)
    mv      t1, t0
    mv      t2, a2
    mv      t3, a3
9060:
    beqz    t3, 9061f
    lbu     t4, 0(t2)
    sb      t4, 0(t1)
    addi    t2, t2, 1
    addi    t1, t1, 1
    addi    t3, t3, -1
    j       9060b
9061:
    li      t4, 0
    mv      a2, t0
    mv      t0, a3
    .else
    li      t0, \right_extent
    .endif
    sd      t0, (\work + 16)(sp)
    li      t0, \left_extent
    sd      t0, \work(sp)
    .if !\left_offset
    sd      zero, (\work + 8)(sp)
    .endif
    sd      zero, (\work + 24)(sp)
    sd      a1, (\work + 32)(sp)
    sd      a3, (\work + 40)(sp)
    sd      zero, (\work + 48)(sp)
    mv      a1, a0
    addi    a0, sp, \work
    addi    a3, sp, (\work + 48)
    call    libp2p_compare
    ld      a0, (\work + 48)(sp)
    .if \stage_right
    ld      t0, (\work + 40)(sp)
    addi    t1, sp, (\work + 64)
9064:
    beqz    t0, 9063f
    sb      zero, 0(t1)
    addi    t1, t1, 1
    addi    t0, t0, -1
    j       9064b
9062:
    li      a0, 0
9063:
    .endif
.endm

/* Convert the selected connection and failure reason to a private
 * two-word request in the caller's local storage. The preceding lookup or
 * framing operation has finished using these words before this call. */
.macro CALL_CONN_CLOSE slot
    sub     a3, a0, s9
    sd      a1, \slot(sp)
    sd      a3, (\slot + 8)(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_conn_close
.endm
