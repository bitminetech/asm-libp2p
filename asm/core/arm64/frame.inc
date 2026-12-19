/*
 * Frame and helper macros of the ARM64 core (AAPCS64). x18 is never used.
 * Every function that calls keeps an x29 frame record.
 *
 * Inside libp2p_step, x27 holds the state and x28 the scratch; no function
 * changes them.
 */

/*
 * Frame of a non-leaf function: x29, x30, x19-x28 at sp + extra, then
 * locals at sp + extra + 96. extra bytes of locals sit below at sp.
 */
.macro ENTER locals, extra=0
    stp     x29, x30, [sp, #-(96 + \locals)]!
    UNWIND_SAVE_FPLR_X (96 + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, (96 + \locals)
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, (96 + \locals)
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, (96 + \locals)
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 + \locals)
    .if \extra
    sub     sp, sp, #\extra
    UNWIND_ALLOC \extra
    .endif
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0
    UNWIND_BEGIN_EPILOGUE
    .if \extra
    add     sp, sp, #\extra
    UNWIND_FREE \extra
    .endif
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #(96 + \locals)
    UNWIND_RESTORE_FPLR_X (96 + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = the 64-bit constant v. */
.macro MOV64 reg, v
    movz    \reg, #((\v) & 0xFFFF)
    movk    \reg, #(((\v) >> 16) & 0xFFFF), lsl #16
    movk    \reg, #(((\v) >> 32) & 0xFFFF), lsl #32
    movk    \reg, #(((\v) >> 48) & 0xFFFF), lsl #48
.endm

/* reg = state + the u64 at state + field: a table base. */
.macro TABLE reg, field
    ldr     \reg, [x27, #\field]
    add     \reg, x27, \reg
.endm

/* reg = the config field of the state. */
.macro CFG reg, field
    ldr     \reg, [x27, #(ST_CONFIG + \field)]
.endm

/* reg = scratch + off. */
.macro SCR reg, off
    MOV64   \reg, \off
    add     \reg, x28, \reg
.endm

/* A ByteList header at base + off: size, offset 24, count. Uses x17; count is not x17. */
.macro BYTELIST base, off, size, count
    str     \count, [\base, #(\off) + 16]
    MOV64   x17, \size
    str     x17, [\base, #\off]
    mov     x17, #LIBP2P_BL_FIXED
    str     x17, [\base, #(\off) + 8]
.endm

/* Aligned fixed-size arguments in the caller's frame; copy the wire bytes. */
.macro VARINT_PUT off
    str     x1, [sp, #\off]
    str     x0, [sp, #(\off + 32)]
    str     x3, [sp, #(\off + 40)]
    add     x0, sp, #\off
    add     x1, sp, #(\off + 8)
    bl      libp2p_varint_put
    ldr     x1, [sp, #(\off + 8)]
    add     x3, sp, #(\off + 16)
    ldr     x0, [sp, #(\off + 32)]
99:
    ldrb    w2, [x3], #1
    strb    w2, [x0], #1
    subs    x1, x1, #1
    b.ne    99b
    ldr     x3, [sp, #(\off + 40)]
.endm

/* Stage the size and kind in a private request. Step sets the action list
 * offset to BL_FIXED. Recover the new record from the committed byte count. */
.macro APPEND_ACTION slot
    stp     x1, x0, [sp, #\slot]
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, sp, #\slot
    bl      libp2p_action
    cbnz    x0, 991f
    ldr     x0, [x28, #SC_ACTIONS]
    ldr     x9, [x0, #LIBP2P_BL_COUNT]
    ldr     x10, [sp, #\slot]
    sub     x9, x9, x10
    add     x0, x0, #LIBP2P_BL_FIXED
    add     x0, x0, x9
    b       992f
991: mov    x0, #0
992:
.endm

/* Use the step's explicit ActionList and reserve field, with a private result. */
.macro ACTION_ROOM result
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, x28, #SC_RESERVE
    add     x2, sp, #\result
    bl      libp2p_room
    ldr     x0, [sp, #\result]
.endm

/* Snapshot the portable phase word, then read the Boolean result. */
.macro CONN_LIVE conn, slot
    ldr     w9, [\conn, #C_PHASE]
    str     x9, [sp, #\slot]
    add     x0, sp, #\slot
    add     x1, sp, #(\slot + 8)
    bl      libp2p_conn_live
    ldr     x0, [sp, #(\slot + 8)]
.endm

/* Check the borrowed peer record and reload the Boolean from a caller-owned word. */
.macro GS_READY slot
    add     x1, sp, #\slot
    bl      libp2p_gs_ready
    ldr     x0, [sp, #\slot]
.endm

/* Compare two established spans. Stage a borrowed right slice only when both
 * lengths match, so unequal lengths and empty inputs require no payload loads. */
.macro COMPARE_BYTES work, left_extent, right_extent, stage_right, left_offset
    .if \stage_right
    cmp     x1, x3
    b.ne    9062f
    cmp     x3, #\right_extent
    b.hi    9062f
    add     x4, sp, #(\work + 64)
    mov     x5, #0
9060:
    cmp     x5, x3
    b.hs    9061f
    ldrb    w6, [x2, x5]
    strb    w6, [x4, x5]
    add     x5, x5, #1
    b       9060b
9061:
    mov     x2, x4
    mov     x5, x3
    .else
    mov     x5, #\right_extent
    .endif
    mov     x4, #\left_extent
    str     x4, [sp, #\work]
    .if !\left_offset
    str     xzr, [sp, #(\work + 8)]
    .endif
    stp     x5, xzr, [sp, #(\work + 16)]
    stp     x1, x3, [sp, #(\work + 32)]
    str     xzr, [sp, #(\work + 48)]
    mov     x1, x0
    add     x0, sp, #\work
    add     x3, sp, #(\work + 48)
    bl      libp2p_compare
    ldr     x0, [sp, #(\work + 48)]
    .if \stage_right
    ldr     x4, [sp, #(\work + 40)]
    add     x5, sp, #(\work + 64)
9064:
    cbz     x4, 9063f
    strb    wzr, [x5], #1
    sub     x4, x4, #1
    b       9064b
9062:
    mov     x0, #0
9063:
    .endif
.endm

/* Convert the selected connection and failure reason to a private
 * two-word request in the caller's local storage. The preceding lookup or
 * framing operation has finished using these words before this call. */
.macro CALL_CONN_CLOSE slot
    sub     x3, x0, x27
    stp     x1, x3, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_conn_close
.endm
