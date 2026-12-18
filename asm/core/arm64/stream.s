/*
 * Streams of the ARM64 core: stream slots and queues, multistream-select on
 * each stream, and the stream events of the application. Included by
 * libp2p.s.
 */

/* ---------------------------------------------------------------- Stream slots */

/* Invert the stream table geometry using the stream stride's modular reciprocal. */
LOCAL_FUNCTION libp2p_stream_index
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x0, [x0, #ST_STREAM_OFF]
    sub     x0, x1, x0
    movz    x3, #(HANDLE_STREAM_SCALE & 0xffff)
    movk    x3, #((HANDLE_STREAM_SCALE >> 16) & 0xffff), lsl #16
    movk    x3, #(HANDLE_STREAM_SCALE >> 32), lsl #32
    mul     x0, x0, x3
    ubfx    x0, x0, #5, #32
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_stream_index

/* Translate the existing caller's native address at the portable boundary. */
.macro STREAM_INDEX slot
    sub     x0, x0, x27
    str     x0, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_stream_index
    ldr     x0, [sp, #(\slot + 8)]
.endm

/* Resolve a well-formed stream index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_stream_at
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x0, [x0, #ST_STREAM_OFF]
    mov     x3, #S_SIZE
    madd    x0, x1, x3, x0
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_stream_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro STREAM_AT slot
    str     x0, [sp, #\slot]
    str     x3, [sp, #(\slot + 16)]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_stream_at
    ldr     x0, [sp, #(\slot + 8)]
    ldr     x3, [sp, #(\slot + 16)]
    add     x0, x27, x0
.endm

/* Resolve an initialized stream's owning connection to a State-relative offset. */
LOCAL_FUNCTION libp2p_stream_conn
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    add     x1, x0, x1
    ldr     x1, [x1, #S_CONN]
    ldr     x0, [x0, #ST_CONN_OFF]
    mov     x3, #C_SIZE
    madd    x0, x1, x3, x0
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_stream_conn

/* Marshal relative positions in the caller's aligned frame. */
.macro STREAM_CONNECTION slot
    sub     x0, x0, x27
    str     x0, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_stream_conn
    ldr     x0, [sp, #(\slot + 8)]
    add     x0, x27, x0
.endm

/* Pack the handle for an existing State-relative stream record. */
LOCAL_FUNCTION libp2p_stream_handle
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    str     x3, [sp, #16]
    ldr     x3, [x0, #ST_STREAM_OFF]
    str     x3, [sp, #24]
    movz    x3, #(HANDLE_STREAM_SCALE & 0xffff)
    movk    x3, #((HANDLE_STREAM_SCALE >> 16) & 0xffff), lsl #16
    movk    x3, #(HANDLE_STREAM_SCALE >> 32), lsl #32
    str     x3, [sp, #32]
    add     x1, sp, #16
    bl      libp2p_handle
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_handle

/* The caller reserves its aligned relative-offset input in its frame. */
.macro STREAM_HANDLE slot, output, field, off
    sub     x3, \slot, x27
    str     x3, [sp, #\off]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 8)
    bl      libp2p_stream_handle
    ldr     x3, [sp, #(\off + 8)]
    str     x3, [\output, #\field]
.endm

/* Build an abort request from the stream's offset, handle and reason. */
.macro ABORT_STREAM slot, reason
    sub     x3, \slot, x27
    str     x3, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    bl      libp2p_stream_handle
    mov     x3, #\reason
    str     x3, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_stream_abort
.endm

/*
 * libp2p_stream_new(state, request, out) takes a connection offset, mux ID
 * and local bit. The output is a state-relative stream offset, or zero.
 * For a full connection (256 streams), expose an empty table to AllocSlot.
 */
.macro STREAM_NEW
    sub     x0, x0, x27
    stp     x0, x1, [sp, #96]
    str     x2, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #120
    bl      libp2p_stream_new
    ldr     x0, [sp, #120]
    cbz     x0, 9043f
    add     x0, x27, x0
9043:
.endm

LOCAL_FUNCTION libp2p_stream_new
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ldr     x5, [x1]
    add     x5, x0, x5
    ldr     x5, [x5, #C_STREAMS]
    lsr     x5, x5, #8
    sub     x5, x5, #1
    mov     x1, x0
    ldr     x3, [x1, #ST_STREAM_OFF]
    ldr     x4, [x1, #ST_STREAM_COUNT]
    and     x4, x4, x5
    stp     x3, x4, [sp, #40]
    mov     x3, #S_SIZE
    str     x3, [sp, #56]
    add     x0, sp, #40
    bl      libp2p_alloc_slot
    ldr     x2, [sp, #32]
    ldr     x3, [x2]
    cbz     x3, 9f
    ldp     x0, x1, [sp, #16]
    add     x6, x0, x3
    ldr     x4, [x1]
    add     x7, x0, x4
    ldr     x5, [x0, #ST_CONN_OFF]
    sub     x4, x4, x5
    movz    x5, #(HANDLE_CONN_SCALE & 0xffff)
    movk    x5, #((HANDLE_CONN_SCALE >> 16) & 0xffff), lsl #16
    movk    x5, #(HANDLE_CONN_SCALE >> 32), lsl #32
    mul     x4, x4, x5
    ubfx    x4, x4, #5, #32
    str     x4, [x6, #S_CONN]
    ldr     x4, [x1, #8]
    str     x4, [x6, #S_ID]
    ldr     x4, [x1, #16]
    str     x4, [x6, #S_FLAGS]
    ldr     x4, [x7, #C_PEER]
    str     x4, [x6, #S_PEER]
    mov     x4, #LIBP2P_YAMUX_WINDOW
    str     x4, [x6, #S_SEND_WIN]
    str     x4, [x6, #S_RECV_WIN]
    mov     x4, #NONE
    str     x4, [x6, #S_Q_HEAD]
    str     x4, [x6, #S_Q_TAIL]
    str     x4, [x6, #S_PREV]
    ldr     x4, [x7, #C_STREAM_HEAD]
    str     x4, [x6, #S_NEXT]
    ldr     x5, [sp, #40]
    sub     x3, x3, x5
    movz    x6, #(HANDLE_STREAM_SCALE & 0xffff)
    movk    x6, #((HANDLE_STREAM_SCALE >> 16) & 0xffff), lsl #16
    movk    x6, #(HANDLE_STREAM_SCALE >> 32), lsl #32
    mul     x3, x3, x6
    ubfx    x3, x3, #5, #32
    str     x3, [x7, #C_STREAM_HEAD]
    ldr     x6, [x7, #C_STREAMS]
    add     x6, x6, #1
    str     x6, [x7, #C_STREAMS]
    add     x6, x4, #1
    cbz     x6, 9f
    mov     x6, #S_SIZE
    madd    x4, x4, x6, x5
    add     x4, x0, x4
    str     x3, [x4, #S_PREV]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_new
.p2align 4
.space 64

/* Supply state-relative links and snapshots before freeing owned blocks.
 * A zero successor link or peer row suppresses that update. */
.macro PACK_STREAM off
    add     x1, sp, #\off
    sub     x9, x0, x27
    str     x9, [x1]
    ldr     x10, [x0, #S_RPC_BUF]
    ldr     x11, [x0, #S_PROPOSALS]
    stp     x10, x11, [x1, #8]
    ldr     x12, [x27, #ST_STREAM_OFF]
    sub     x9, x9, x12
    movz    x10, #(HANDLE_STREAM_SCALE & 0xffff)
    movk    x10, #((HANDLE_STREAM_SCALE >> 16) & 0xffff), lsl #16
    movk    x10, #(HANDLE_STREAM_SCALE >> 32), lsl #32
    mul     x9, x9, x10
    ubfx    x9, x9, #5, #32
    str     x9, [x1, #24]
    ldr     x9, [x0, #S_CONN]
    ldr     x10, [x27, #ST_CONN_OFF]
    mov     x11, #C_SIZE
    madd    x9, x9, x11, x10
    str     x9, [x1, #32]
    add     x10, x27, x9
    ldr     x11, [x10, #C_STREAMS]
    ldr     x13, [x10, #C_CURSOR]
    stp     x11, x13, [x1, #112]
    ldr     x11, [x10, #C_MX_STREAM]
    str     x11, [x1, #128]
    ldr     x10, [x0, #S_NEXT]
    ldr     x11, [x0, #S_PREV]
    stp     x10, x11, [x1, #96]
    mov     x13, #S_SIZE
    add     x9, x9, #C_STREAM_HEAD
    madd    x14, x11, x13, x12
    add     x14, x14, #S_NEXT
    cmn     x11, #1
    csel    x14, x9, x14, eq
    madd    x15, x10, x13, x12
    add     x15, x15, #S_PREV
    cmn     x10, #1
    csel    x15, xzr, x15, eq
    stp     x14, x15, [x1, #40]
    ldr     x9, [x0, #S_FLAGS]
    ldr     x10, [x0, #S_Q_TAIL]
    stp     x9, x10, [x1, #64]
    ldr     x9, [x0, #S_Q_BYTES]
    ldr     w10, [x0, #S_GEN]
    stp     x9, x10, [x1, #80]
    str     xzr, [x1, #56]
    ldr     x9, [x0, #S_KIND]
    sub     x9, x9, #SK_GOSSIP_IN
    cmp     x9, #(SK_GOSSIP_OUT - SK_GOSSIP_IN)
    b.hi    84f
    ldr     x9, [x0, #S_PEER]
    cmn     x9, #1
    b.eq    84f
    mov     x10, #P_SIZE
    ldr     x11, [x27, #ST_PEER_OFF]
    madd    x9, x9, x10, x11
    str     x9, [x1, #56]
    add     x9, x27, x9
    ldr     x10, [x9, #P_GS_OUT]
    ldr     x11, [x9, #P_GS_IN]
    stp     x10, x11, [x1, #136]
    ldr     x9, [x9, #P_FLAGS]
    str     x9, [x1, #152]
84: mov     x0, x27
.endm

.macro RELEASE_STREAM off
    PACK_STREAM \off
    bl      libp2p_stream_free
.endm

.macro PACK_KILL
    PACK_STREAM 96
    ldr     x9, [x1, #88]
    ldr     x10, [x1, #24]
    orr     x9, x10, x9, lsl #32
    mov     x10, #LIBP2P_REASON_CLOSED
    stp     x9, x10, [x1, #160]
.endm

.macro KILL_STREAM
    PACK_KILL
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_stream_kill
.endm

/* libp2p_stream_free(state, request) -> status. Release the queue and the
 * two optional allocations. Restore inactive slot data before unlinking. */
.macro EMIT_STREAM_FREE
LOCAL_FUNCTION libp2p_stream_free
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    bl      libp2p_stream_reset
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    add     x1, x1, #8
    bl      libp2p_heap_free
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    add     x1, x1, #16
    bl      libp2p_heap_free
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x2, [x1]
    add     x2, x0, x2
    ldr     x3, [x1, #64]
    str     x3, [x2, #S_FLAGS]
    ldr     x3, [x1, #72]
    str     x3, [x2, #S_Q_TAIL]
    ldr     x3, [x1, #80]
    str     x3, [x2, #S_Q_BYTES]
    ldr     x3, [x1, #88]
    str     x3, [x2]
    ldr     x2, [x1, #40]
    add     x2, x0, x2
    ldr     x3, [x1, #96]
    str     x3, [x2]
    ldr     x2, [x1, #48]
    cbz     x2, 1f
    add     x2, x0, x2
    ldr     x3, [x1, #104]
    str     x3, [x2]
1:  ldr     x2, [x1, #32]
    add     x2, x0, x2
    ldr     x3, [x1, #112]
    sub     x3, x3, #1
    str     x3, [x2, #C_STREAMS]
    ldr     x4, [x1, #24]
    mov     x5, #NONE
    ldr     x3, [x1, #120]
    cmp     x3, x4
    csel    x3, x5, x3, eq
    str     x3, [x2, #C_CURSOR]
    ldr     x3, [x1, #128]
    cmp     x3, x4
    csel    x3, x5, x3, eq
    str     x3, [x2, #C_MX_STREAM]
    ldr     x2, [x1, #56]
    cbz     x2, 2f
    add     x2, x0, x2
    ldr     x3, [x1, #136]
    cmp     x3, x4
    csel    x3, x5, x3, eq
    str     x3, [x2, #P_GS_OUT]
    ldr     x3, [x1, #152]
    mov     x6, #~(PF_GOSSIP | PF_HELLO | PF_IDONTWANT)
    and     x6, x3, x6
    csel    x3, x6, x3, eq
    str     x3, [x2, #P_FLAGS]
    ldr     x3, [x1, #144]
    cmp     x3, x4
    csel    x3, x5, x3, eq
    str     x3, [x2, #P_GS_IN]
2:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_free
.endm

/* libp2p_stream_kill(state, request, actions) -> status.
 * Append a reset unless both directions finished, or a failed open for
 * a local application negotiation. Release the stream on every path. */
.macro EMIT_STREAM_KILL
LOCAL_FUNCTION libp2p_stream_kill
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    add     x3, x0, x3
    ldr     x4, [x3, #S_FLAGS]
    ldr     x5, [x3, #S_KIND]
    ldr     x6, [x2, #LIBP2P_BL_SIZE]
    ldr     x7, [x2, #LIBP2P_BL_OFFSET]
    ldr     x8, [x2, #LIBP2P_BL_COUNT]
    add     x7, x7, x8
    sub     x6, x6, x7
    add     x7, x2, x7
    cmp     x5, #SK_APP
    b.ne    1f
    tbz     x4, #7, 9f
    mov     x10, #(SF_FIN_SENT | SF_REMOTE_FIN)
    and     x11, x4, x10
    cmp     x11, #(SF_FIN_SENT | SF_REMOTE_FIN)
    b.eq    9f
    cmp     x6, #LIBP2P_ACT_STREAM_SIZE
    b.lo    9f
    ldr     x9, [x1, #160]
    mov     x10, #LIBP2P_ACT_STREAM_SIZE
    mov     x11, #LIBP2P_ACTION_STREAM_RESET
    b       2f
1:  cbnz    x5, 9f
    tbz     x4, #0, 9f
    ldr     x5, [x3, #S_TARGET]
    cmp     x5, #SK_APP
    b.ne    9f
    cmp     x6, #LIBP2P_ACT_FAILED_SIZE
    b.lo    9f
    ldr     x9, [x3, #S_TAG]
    ldr     x12, [x1, #168]
    str     x12, [x7, #LIBP2P_ACT_REASON]
    mov     x10, #LIBP2P_ACT_FAILED_SIZE
    mov     x11, #LIBP2P_ACTION_STREAM_FAILED
2:  add     x8, x8, x10
    str     x8, [x2, #LIBP2P_BL_COUNT]
    str     x10, [x7, #LIBP2P_ACT_SIZE]
    str     x11, [x7, #LIBP2P_ACT_KIND]
    str     x9, [x7, #LIBP2P_ACT_STREAM]
9:  bl      libp2p_stream_free
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_kill
.endm
.p2align 4
.space 768

/* libp2p_stream_failed(actions, request) -> status: STREAM_FAILED with the tag of an outbound application stream. */
LOCAL_FUNCTION libp2p_stream_failed
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    mov     x5, #LIBP2P_ACT_FAILED_SIZE
    ldr     x6, [x1]
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    ldr     x2, [x1, #8]
    ldr     x1, [x1, #16]
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #LIBP2P_ACT_SIZE]
    str     x6, [x3, #LIBP2P_ACT_KIND]
    str     x2, [x3, #LIBP2P_ACT_TAG]
    str     x1, [x3, #LIBP2P_ACT_REASON]
    mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_stream_failed

/* libp2p_stream_queue(state, request, source) appends one chunk.
 * Request words are the initially zero result, byte count and stream offset. */
.macro EMIT_STREAM_QUEUE
LOCAL_FUNCTION libp2p_stream_queue
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1, #8]
    cbz     x3, 7f
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    bl      libp2p_gs_alloc
    ldp     x0, x1, [sp, #16]
    ldr     x2, [sp, #32]
    ldr     x3, [x1]
    cbz     x3, 8f
    ldr     x4, [x1, #16]
    add     x4, x0, x4
    ldr     x5, [x1, #8]
    ldr     x6, [x4, #S_Q_TAIL]
    ldr     x7, [x4, #S_Q_BYTES]
    cmn     x6, #1
    b.ne    1f
    str     x3, [x4, #S_Q_HEAD]
    b       2f
1:  add     x6, x0, x6
    str     x3, [x6]
2:  str     x3, [x4, #S_Q_TAIL]
    add     x7, x7, x5
    str     x7, [x4, #S_Q_BYTES]
    add     x3, x0, x3
    add     x3, x3, #(CH_DATA - HB_HEADER)
3:  ldrb    w4, [x2]
    strb    w4, [x3]
    add     x2, x2, #1
    add     x3, x3, #1
    sub     x5, x5, #1
    cbnz    x5, 3b
7:  mov     x0, #0
    b       9f
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_queue
.endm
.p2align 4
.macro STREAM_MS_OUT slot
    sub     x9, x0, x27
    stp     x9, x2, [sp, #\slot]
    mov     x2, x1
    mov     x0, x27
    add     x1, sp, #\slot
    bl      libp2p_stream_ms_out
.endm

/* libp2p_stream_propose(state, request) queues the current outbound proposal. */
LOCAL_FUNCTION libp2p_stream_propose
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    stp     x0, x3, [sp, #16]
    add     x4, x0, x3
    ldr     x5, [x4, #S_PROPOSALS]
    cbnz    x5, 1f
    add     x1, x4, #S_PROP_INDEX
    add     x0, x0, #ST_CONFIG
    add     x2, sp, #40
    bl      libp2p_gs_proposal
    ldr     x0, [sp, #16]
    mov     x3, #15
    str     x3, [sp, #32]
    add     x1, sp, #24
    add     x2, sp, #40
    bl      libp2p_stream_ms_out
    b       9f
1:  ldr     x6, [x4, #S_PROP_INDEX]
    mov     x7, #LIBP2P_PROTO_SIZE
    madd    x5, x6, x7, x5
    str     x5, [sp, #32]
    add     x1, sp, #24
    bl      libp2p_stream_ms_proto
9:
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_propose

.space 336

/* libp2p_stream_ms_out(state, request, source) queues the framed message.
 * The private request contains a stream offset and a byte count. */
LOCAL_FUNCTION libp2p_stream_ms_out
    stp     x29, x30, [sp, #-192]!
    UNWIND_SAVE_FPLR_X 192
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    stp     x0, x3, [sp, #16]
    ldr     x3, [x1, #8]
    stp     x3, xzr, [sp, #32]
    mov     x1, x2
    add     x0, sp, #32
    add     x2, sp, #48
    bl      libp2p_ms_put
    ldp     x0, x3, [sp, #16]
    ldr     x4, [sp, #48]
    stp     xzr, x4, [sp, #32]
    str     x3, [sp, #48]
    add     x1, sp, #32
    add     x2, sp, #56
    bl      libp2p_stream_queue
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #192
    UNWIND_RESTORE_FPLR_X 192
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_ms_out
.p2align 4

/* libp2p_stream_ms_proto(state, request) queues a protocol ID and LF.
 * Request contains the stream and protocol entry offsets into state. */
LOCAL_FUNCTION libp2p_stream_ms_proto
    stp     x29, x30, [sp, #-192]!
    UNWIND_SAVE_FPLR_X 192
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    stp     x0, x3, [sp, #16]
    ldr     x1, [x1, #8]
    add     x1, x0, x1
    ldr     x3, [x1, #LIBP2P_PROTO_LEN]
    stp     x3, xzr, [sp, #32]
    add     x1, x1, #LIBP2P_PROTO_BYTES
    add     x0, sp, #32
    add     x2, sp, #48
    bl      libp2p_ms_put_proto
    ldp     x0, x3, [sp, #16]
    ldr     x4, [sp, #48]
    stp     xzr, x4, [sp, #32]
    str     x3, [sp, #48]
    add     x1, sp, #32
    add     x2, sp, #56
    bl      libp2p_stream_queue
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #192
    UNWIND_RESTORE_FPLR_X 192
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_ms_proto
.p2align 4

/*
 * libp2p_stream_open(state, request, out) reserves the next outbound ID,
 * allocates a local stream and queues the multistream header and proposal.
 * Request words are connection offset, target, tag, proposal block and count.
 * The result is a state-relative stream offset, zero on resource exhaustion.
 * This operation consumes the proposal block even on exhaustion.
 */
.macro EMIT_STREAM_OPEN
LOCAL_FUNCTION libp2p_stream_open
    stp     x29, x30, [sp, #-208]!
    UNWIND_SAVE_FPLR_X 208
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    ldr     x3, [x1, #0]
    str     x3, [sp, #48]
    add     x3, x3, x0
    ldr     x4, [x3, #C_FLAGS]
    mov     x5, #0
    tst     x4, #CF_QUIC
    b.ne    2f
    ldr     x5, [x3, #C_MX_NEXT_ID]
    mov     x6, #1
    tst     x4, #CF_YAMUX
    b.eq    1f
    mov     x6, #2
1:
    add     x6, x6, x5
    str     x6, [x3, #C_MX_NEXT_ID]
2:
    str     x5, [sp, #56]
    mov     x4, #1
    str     x4, [sp, #64]
    add     x1, sp, #48
    add     x2, sp, #72
    bl      libp2p_stream_new
    ldr     x3, [sp, #72]
    cbz     x3, 8f
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #24]
    str     x3, [sp, #48]
    add     x3, x3, x0
    mov     x5, #3
    str     x5, [x3, #S_FLAGS]
    ldr     x5, [x4, #8]
    str     x5, [x3, #S_TARGET]
    ldr     x5, [x4, #16]
    str     x5, [x3, #S_TAG]
    ldr     x5, [x4, #24]
    str     x5, [x3, #S_PROPOSALS]
    ldr     x5, [x4, #32]
    str     x5, [x3, #S_PROP_COUNT]
    mov     x5, #MS_HEADER_LEN
    str     x5, [sp, #56]
    add     x1, sp, #48
    adr     x2, 430b
    bl      libp2p_stream_ms_out
    cbnz    x0, 7f
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    bl      libp2p_stream_propose
    cbnz    x0, 7f
    ldr     x3, [sp, #48]
    b       9f
7:
    /* A negotiating stream is still the head and has no RPC or gossip link. */
    ldr     x0, [sp, #16]
    ldr     x3, [sp, #48]
    add     x3, x3, x0
    ldr     x4, [sp, #24]
    ldr     x4, [x4, #0]
    str     x4, [sp, #80]
    mov     x5, #0
    str     x5, [sp, #56]
    str     x5, [sp, #104]
    ldr     x5, [x3, #S_PROPOSALS]
    str     x5, [sp, #64]
    add     x5, x4, #C_STREAM_HEAD
    str     x5, [sp, #88]
    add     x4, x4, x0
    ldr     x5, [x4, #C_STREAM_HEAD]
    str     x5, [sp, #72]
    ldr     x5, [x4, #C_STREAMS]
    str     x5, [sp, #160]
    ldr     x5, [x4, #C_CURSOR]
    str     x5, [sp, #168]
    ldr     x5, [x4, #C_MX_STREAM]
    str     x5, [sp, #176]
    ldr     x5, [x3, #S_FLAGS]
    str     x5, [sp, #112]
    ldr     x5, [x3, #S_Q_TAIL]
    str     x5, [sp, #120]
    ldr     x5, [x3, #S_Q_BYTES]
    str     x5, [sp, #128]
    ldr     x5, [x3, #S_GEN]
    lsl     x5, x5, #32
    lsr     x5, x5, #32
    str     x5, [sp, #136]
    ldr     x5, [x3, #S_NEXT]
    str     x5, [sp, #144]
    mov     x6, #-1
    str     x6, [sp, #152]
    mov     x7, #0
    cmp     x5, x6
    b.eq    71f
    ldr     x7, [x0, #ST_STREAM_OFF]
    mov     x6, #S_SIZE
    mul     x5, x5, x6
    add     x7, x7, x5
    add     x7, x7, #S_PREV
71:
    str     x7, [sp, #96]
    add     x1, sp, #48
    bl      libp2p_stream_free
    b       81f
8:
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    add     x1, x1, #24
    bl      libp2p_heap_free
81:
    mov     x3, #0
9:
    ldr     x2, [sp, #32]
    str     x3, [x2, #0]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #208
    UNWIND_RESTORE_FPLR_X 208
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_open
.endm
.p2align 4
.space 304

/*
 * libp2p_gs_proposal(config, index, output) -> status.
 * The validated flags count newer proposals. Saturated subtraction chooses
 * the literal index, and the output contains 15 message bytes plus zero padding.
 */
LOCAL_FUNCTION libp2p_gs_proposal
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #LIBP2P_CFG_GOSSIPSUB_V12]
    ldr     x10, [x0, #LIBP2P_CFG_GOSSIPSUB_V13]
    ldr     x11, [x1]
    add     x9, x9, x10
    subs    x9, x9, x11
    csel    x9, x9, xzr, hs
    adr     x10, .Lgs_proposal_literals
    add     x10, x10, x9, lsl #4
    ldr     x11, [x10]
    ldr     x12, [x10, #8]
    str     x11, [x2]
    str     x12, [x2, #8]
    mov     x0, #0
    ret
END_FUNCTION libp2p_gs_proposal

    .p2align 3
.Lgs_proposal_literals:
    .ascii  "/meshsub/1.1.0\n\0"
    .ascii  "/meshsub/1.2.0\n\0"
    .ascii  "/meshsub/1.3.0\n\0"


/* libp2p_stream_is_proposal(expected, message, result) -> status.
 * Compare the current ID with the complete message, excluding its framing. */
LOCAL_FUNCTION libp2p_stream_is_proposal
    UNWIND_END_PROLOGUE
    add     x3, x0, #0
    ldr     x5, [x1]
    ldr     x6, [x1, #8]
    sub     x5, x5, x6
    sub     x5, x5, #1
    add     x6, x1, x6
    add     x6, x6, #16
    mov     x7, #1
    ldr     x8, [x3, #LIBP2P_PROTO_LEN]
    cmp     x8, x5
    b.ne    8f
    mov     x9, #0
2:  cmp     x9, x5
    b.eq    9f
    add     x10, x6, x9
    add     x11, x3, x9
    ldrb    w10, [x10]
    ldrb    w11, [x11, #LIBP2P_PROTO_BYTES]
    cmp     x10, x11
    b.ne    8f
    add     x9, x9, #1
    b       2b
8:  mov     x7, #0
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_stream_is_proposal

/* libp2p_stream_find_proto(state, message, result) -> status.
 * Search configured IDs in order. Skip the length prefix and final newline. */
LOCAL_FUNCTION libp2p_stream_find_proto
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_PROTO_OFF]
    add     x3, x0, x3
    ldr     x4, [x0, #ST_PROTO_COUNT]
    ldr     x5, [x1]
    ldr     x6, [x1, #8]
    sub     x5, x5, x6
    sub     x5, x5, #1
    add     x6, x1, x6
    add     x6, x6, #16
    mov     x7, #0
1:  cmp     x7, x4
    b.eq    8f
    ldr     x8, [x3, #LIBP2P_PROTO_LEN]
    cmp     x8, x5
    b.ne    3f
    mov     x9, #0
2:  cmp     x9, x5
    b.eq    9f
    add     x10, x6, x9
    add     x11, x3, x9
    ldrb    w10, [x10]
    ldrb    w11, [x11, #LIBP2P_PROTO_BYTES]
    cmp     x10, x11
    b.ne    3f
    add     x9, x9, #1
    b       2b
3:  add     x3, x3, #LIBP2P_PROTO_SIZE
    add     x7, x7, #1
    b       1b
8:  mov     x7, #NONE
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_stream_find_proto
.p2align 4
.space 128

/* Retain downstream placement for the reviewed stream call sites. */
.p2align 4
.space 48

/* ---------------------------------------------------------------- Stream input */

/*
 * libp2p_stream_data(stream, p, n): bytes of the stream from the muxer:
 * multistream messages while it negotiates, then the bytes of its kind:
 * STREAM_DATA for the application, RPCs for gossipsub.
 */
.macro EMIT_STREAM_DATA
LOCAL_FUNCTION libp2p_stream_data
    ENTER   160
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
1:  cbz     x21, 9f
    ldr     w9, [x19, #S_USED]
    cbz     w9, 9f
    ldr     x9, [x19, #S_FLAGS]
    mov     x10, #(SF_RST | SF_DEAD)
    tst     x9, x10
    b.ne    9f
    ldr     x9, [x19, #S_KIND]
    cmp     x9, #SK_NEGOTIATING
    b.ne    2f
    add     x0, x19, #S_MS_STATE
    add     x2, sp, #96
    mov     x9, #S_MS_CAP
    and     x10, x20, #7
    stp     x9, x10, [x2]
    str     x21, [x2, #16]
    and     x1, x20, #-8
    bl      libp2p_ms_take
    ldp     x0, x1, [sp, #120]
    add     x20, x20, x0
    sub     x21, x21, x0
    cmp     x1, #2
    b.eq    8f
    cbz     x1, 9f
    mov     x0, x19
    bl      libp2p_stream_ms
    b       1b
2:  cmp     x9, #SK_APP
    b.ne    3f
    add     x1, x21, #(LIBP2P_ACT_SD_DATA + 7)
    and     x1, x1, #~7
    mov     x0, #LIBP2P_ACTION_STREAM_DATA
    APPEND_ACTION 96
    cbz     x0, 9f
    mov     x22, x0
    STREAM_HANDLE x19, x22, LIBP2P_ACT_STREAM, 96
    str     x21, [x22, #LIBP2P_ACT_SD_COUNT]
    add     x0, x22, #LIBP2P_ACT_SD_DATA
    mov     x1, x20
    mov     x2, x21
    COPY_PACKED 96
    b       9f
3:  cmp     x9, #SK_GOSSIP_IN
    b.ne    9f
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    bl      libp2p_gossip_rx
    b       9f
8:  ABORT_STREAM x19, LIBP2P_REASON_PROTOCOL
9:  LEAVE   160
END_FUNCTION libp2p_stream_data
.endm
.p2align 4
/* libp2p_on_stream_reset(state, event) -> status.
 * Ignore stale and hidden streams. Hand off the offset of a reported
 * application stream through a stack word. */
LOCAL_FUNCTION libp2p_on_stream_reset
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x4, [x1, #LIBP2P_EV_STREAM]
    mov     w5, w4
    ldr     x6, [x0, #ST_STREAM_COUNT]
    cmp     x5, x6
    b.hs    9f
    mov     x6, #S_SIZE
    ldr     x8, [x0, #ST_STREAM_OFF]
    madd    x5, x5, x6, x8
    add     x3, x0, x5
    ldr     x6, [x3]
    lsr     x4, x4, #32
    cmp     w6, w4
    b.ne    9f
    lsr     x6, x6, #32
    cbz     x6, 9f
    ldr     x7, [x3, #S_KIND]
    cmp     x7, #SK_APP
    b.ne    9f
    ldr     x7, [x3, #S_FLAGS]
    tbz     x7, #7, 9f
    str     x5, [sp, #16]
    add     x1, sp, #16
    bl      libp2p_stream_reset
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_stream_reset
.p2align 4
.space 176

/* libp2p_stream_abort(state, request, actions) -> status.
 * Emit a reset or a failed open if the corresponding action fits.
 * The first request word is also the input to stream_reset. */
LOCAL_FUNCTION libp2p_stream_abort
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    add     x3, x0, x3
    ldr     x4, [x3, #S_FLAGS]
    ldr     x5, [x3, #S_KIND]
    ldr     x6, [x2, #LIBP2P_BL_SIZE]
    ldr     x7, [x2, #LIBP2P_BL_OFFSET]
    ldr     x8, [x2, #LIBP2P_BL_COUNT]
    add     x7, x7, x8
    sub     x6, x6, x7
    add     x7, x2, x7
    cmp     x5, #SK_APP
    b.ne    1f
    tbz     x4, #7, 9f
    cmp     x6, #LIBP2P_ACT_STREAM_SIZE
    b.lo    9f
    ldr     x9, [x1, #8]
    mov     x10, #LIBP2P_ACT_STREAM_SIZE
    mov     x11, #LIBP2P_ACTION_STREAM_RESET
    b       2f
1:  cbnz    x5, 9f
    tbz     x4, #0, 9f
    ldr     x5, [x3, #S_TARGET]
    cmp     x5, #SK_APP
    b.ne    9f
    cmp     x6, #LIBP2P_ACT_FAILED_SIZE
    b.lo    9f
    ldr     x9, [x3, #S_TAG]
    ldr     x12, [x1, #16]
    str     x12, [x7, #LIBP2P_ACT_REASON]
    mov     x10, #LIBP2P_ACT_FAILED_SIZE
    mov     x11, #LIBP2P_ACTION_STREAM_FAILED
2:  add     x8, x8, x10
    str     x8, [x2, #LIBP2P_BL_COUNT]
    str     x10, [x7, #LIBP2P_ACT_SIZE]
    str     x11, [x7, #LIBP2P_ACT_KIND]
    str     x9, [x7, #LIBP2P_ACT_STREAM]
9:  bl      libp2p_stream_reset
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_abort

/* libp2p_stream_reset(state, request) -> status. The request holds the
 * state-relative stream offset. Detach chunks before releasing them. */
LOCAL_FUNCTION libp2p_stream_reset
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x12, [x1]
    add     x12, x0, x12
    str     x12, [sp, #32]
1:  ldr     x9, [x12, #S_Q_HEAD]
    cmn     x9, #1
    b.eq    2f
    add     x10, x0, x9
    ldr     x11, [x10, #(CH_NEXT - HB_HEADER)]
    str     x11, [x12, #S_Q_HEAD]
    str     x9, [sp, #24]
    add     x1, sp, #24
    bl      libp2p_heap_free
    ldr     x0, [sp, #16]
    ldr     x12, [sp, #32]
    b       1b
2:  str     x9, [x12, #S_Q_TAIL]
    str     xzr, [x12, #S_Q_BYTES]
    ldr     x9, [x12, #S_FLAGS]
    mov     x10, #SF_RST
    orr     x9, x9, x10
    mov     x10, #~SF_REPORTED
    and     x9, x9, x10
    str     x9, [x12, #S_FLAGS]
    mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_reset

/*
 * libp2p_stream_ms(stream): one multistream message of a stream. The header
 * comes first (a remote stream answers it with ours). Our stream then reads
 * the answer to its proposal: the same protocol selects it, na moves to the
 * next proposal or fails. A remote stream answers proposals: gossipsub or
 * an application protocol is selected, anything else gets na.
 */
LOCAL_FUNCTION libp2p_stream_ms
    ENTER   192
    mov     x19, x0
    ldr     x20, [x19, #S_FLAGS]
    tst     x20, #SF_GOT_HEADER
    b.ne    2f
    add     x0, x19, #S_MS_STATE
    adr     x1, 430b
    mov     x9, #MS_HEADER_LEN
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 80f
    orr     x20, x20, #SF_GOT_HEADER
    str     x20, [x19, #S_FLAGS]
    tst     x20, #SF_LOCAL
    b.ne    70f
    mov     x0, x19
    adr     x1, 430b
    mov     x2, #MS_HEADER_LEN
    STREAM_MS_OUT 96
    b       70f
2:  tst     x20, #SF_LOCAL
    b.eq    40f
    /* Select the current ID. The compact record omits the framing newline from its length. */
    ldr     x9, [x19, #S_PROPOSALS]
    cbnz    x9, 21f
    add     x0, x27, #ST_CONFIG
    add     x1, x19, #S_PROP_INDEX
    add     x2, sp, #104
    bl      libp2p_gs_proposal
    mov     x9, #14
    str     x9, [sp, #96]
    add     x0, sp, #96
    b       22f
21: ldr     x10, [x19, #S_PROP_INDEX]
    mov     x11, #LIBP2P_PROTO_SIZE
    madd    x9, x10, x11, x9
    add     x0, x27, x9
22: add     x1, x19, #S_MS_LEN
    add     x2, sp, #120
    bl      libp2p_stream_is_proposal
    ldr     x0, [sp, #120]
    cbz     x0, 30f
    str     xzr, [x19, #S_MS_LEN]
    ldr     x9, [x19, #S_TARGET]
    str     x9, [x19, #S_KIND]
    ldr     x10, [x19, #S_PROP_INDEX]
    str     x10, [x19, #S_PROTO]
    cmp     x9, #SK_APP
    b.ne    20f
    orr     x20, x20, #SF_REPORTED
    str     x20, [x19, #S_FLAGS]
    mov     x0, #LIBP2P_ACTION_STREAM_OPENED
    mov     x1, #LIBP2P_ACT_SO_SIZE
    APPEND_ACTION 96
    cbz     x0, 99f
    mov     x21, x0
    STREAM_HANDLE x19, x21, LIBP2P_ACT_STREAM, 128
    ldr     x9, [x19, #S_TAG]
    str     x9, [x21, #LIBP2P_ACT_SO_TAG]
    ldr     x9, [x19, #S_PROTO]
    str     x9, [x21, #LIBP2P_ACT_SO_INDEX]
    b       99f
20: ldr     x9, [x27, #ST_TOPIC_OFF]
    ldr     x10, [x27, #ST_TOPIC_COUNT]
    stp     x9, x10, [sp, #96]
    ldr     x9, [x19, #S_PEER]
    ldr     x10, [x27, #ST_PEER_OFF]
    mov     x11, #P_SIZE
    madd    x9, x9, x11, x10
    ldr     x10, [x19, #S_PROTO]
    CFG     x11, LIBP2P_CFG_GOSSIPSUB_V12
    CFG     x12, LIBP2P_CFG_GOSSIPSUB_V13
    add     x11, x11, x12
    cmp     x10, x11
    mov     x11, #(PF_GOSSIP | PF_HELLO)
    mov     x13, #(PF_GOSSIP | PF_HELLO | PF_IDONTWANT)
    csel    x11, x13, x11, lo
    stp     x9, x11, [sp, #112]
    cmp     x10, #0
    csel    x12, x12, xzr, eq
    str     x12, [sp, #128]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gossip_out_ready
    b       99f
30: add     x0, x19, #S_MS_STATE            /* na: the next proposal */
    adr     x1, 431b
    mov     x9, #3
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 80f
    ldr     x9, [x19, #S_PROP_INDEX]
    add     x9, x9, #1
    ldr     x10, [x19, #S_PROP_COUNT]
    cmp     x9, x10
    b.hs    80f
    str     x9, [x19, #S_PROP_INDEX]
    sub     x9, x19, x27
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_stream_propose
    b       70f
40: add     x0, x19, #S_MS_STATE            /* a remote stream: a proposal */
    adr     x1, 435b
    mov     x9, #15
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    adr     x21, 435b
    cbnz    x0, 41f
    CFG     x9, LIBP2P_CFG_GOSSIPSUB_V12
    cbz     x9, 50f
    add     x0, x19, #S_MS_STATE
    adr     x1, .Lgs_proposal_literals+16
    mov     x9, #15
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    adr     x21, .Lgs_proposal_literals+16
    cbnz    x0, 41f
    CFG     x9, LIBP2P_CFG_GOSSIPSUB_V13
    cbz     x9, 50f
    add     x0, x19, #S_MS_STATE
    adr     x1, .Lgs_proposal_literals+32
    mov     x9, #15
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    adr     x21, .Lgs_proposal_literals+32
    cbz     x0, 50f
41: mov     x0, x19                         /* gossipsub: echo the version */
    mov     x1, x21
    mov     x2, #15
    STREAM_MS_OUT 96
    str     xzr, [x19, #S_MS_LEN]
    mov     x9, #SK_GOSSIP_IN
    str     x9, [x19, #S_KIND]
    sub     x9, x19, x27
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gossip_in_ready
    b       99f
50: add     x0, x19, #S_MS_STATE            /* identify */
    adr     x1, 436b
    mov     x9, #15
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 51f
    mov     x0, x19
    adr     x1, 436b
    mov     x2, #15
    STREAM_MS_OUT 96
    str     xzr, [x19, #S_MS_LEN]
    mov     x9, #SK_IDENTIFY
    str     x9, [x19, #S_KIND]
    mov     x0, x19
    bl      libp2p_identify
    b       99f
51: mov     x0, x27
    add     x1, x19, #S_MS_LEN
    add     x2, sp, #96
    bl      libp2p_stream_find_proto
    ldr     x21, [sp, #96]
    cmn     x21, #1
    b.eq    60f
    ldp     x10, x9, [x19, #S_MS_LEN]      /* echo the message */
    sub     x2, x10, x9
    add     x9, x9, #S_MS_BUF
    add     x1, x19, x9
    /* Borrow the echo through a separate, aligned private buffer. */
    add     x12, sp, #144
    mov     x11, #0
61: cmp     x11, x2
    b.eq    62f
    ldrb    w10, [x1, x11]
    strb    w10, [x12, x11]
    add     x11, x11, #1
    b       61b
62: mov     x1, x12
    mov     x0, x19
    STREAM_MS_OUT 96
    str     xzr, [x19, #S_MS_LEN]
    mov     x9, #SK_APP
    str     x9, [x19, #S_KIND]
    str     x21, [x19, #S_PROTO]
    orr     x20, x20, #SF_REPORTED
    str     x20, [x19, #S_FLAGS]
    mov     x0, #LIBP2P_ACTION_STREAM_INBOUND
    mov     x1, #LIBP2P_ACT_SI_SIZE
    APPEND_ACTION 96
    cbz     x0, 99f
    mov     x22, x0
    STREAM_HANDLE x19, x22, LIBP2P_ACT_STREAM, 128
    ldr     x0, [x19, #S_PEER]
    TABLE   x9, ST_PEER_OFF
    mov     x10, #P_SIZE
    madd    x2, x0, x10, x9
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, x2, 96
    str     x0, [x22, #LIBP2P_ACT_SI_PEER]
    str     x21, [x22, #LIBP2P_ACT_SI_PROTOCOL]
    b       99f
60: mov     x0, x19                         /* na */
    adr     x1, 431b
    mov     x2, #3
    STREAM_MS_OUT 96
70: str     xzr, [x19, #S_MS_LEN]
    b       99f
80: str     xzr, [x19, #S_MS_LEN]
    ABORT_STREAM x19, LIBP2P_REASON_PROTOCOL
99: LEAVE   192
END_FUNCTION libp2p_stream_ms
.p2align 4
.space 16

/* libp2p_stream_remote_fin(stream, actions, handle) -> status.
 * Reserve the EOF record before changing either buffer. Duplicate FINs
 * leave both buffers untouched. */
LOCAL_FUNCTION libp2p_stream_remote_fin
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #S_FLAGS]
    tbnz    x3, #6, 9f
    orr     x3, x3, #SF_REMOTE_FIN
    tbz     x3, #4, 1f
    orr     x3, x3, #SF_DEAD
1:  ldr     x4, [x0, #S_KIND]
    cmp     x4, #SK_APP
    b.eq    2f
    cmp     x4, #SK_GOSSIP_IN
    b.hi    8f
    orr     x3, x3, #SF_FIN
    b       8f
2:  tbz     x3, #7, 8f
    ldr     x5, [x1, #LIBP2P_BL_SIZE]
    ldr     x6, [x1, #LIBP2P_BL_OFFSET]
    ldr     x7, [x1, #LIBP2P_BL_COUNT]
    add     x6, x6, x7
    sub     x5, x5, x6
    cmp     x5, #LIBP2P_ACT_STREAM_SIZE
    b.lo    7f
    add     x6, x1, x6
    add     x7, x7, #LIBP2P_ACT_STREAM_SIZE
    ldr     x8, [x2]
    mov     x9, #LIBP2P_ACT_STREAM_SIZE
    mov     x10, #LIBP2P_ACTION_STREAM_EOF
    str     x7, [x1, #LIBP2P_BL_COUNT]
    str     x9, [x6, #LIBP2P_ACT_SIZE]
    str     x10, [x6, #LIBP2P_ACT_KIND]
    str     x8, [x6, #LIBP2P_ACT_STREAM]
8:  str     x3, [x0, #S_FLAGS]
9:  mov     x0, #LIBP2P_OK
    ret
7:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_stream_remote_fin
.p2align 4
.space 16

/* ---------------------------------------------------------------- Application stream events */

/*
 * libp2p_on_open_stream(state, event, actions) -> status: an outbound application stream to a connected
 * peer, proposing the protocols in order; STREAM_FAILED when the peer is
 * not connected or no slot or heap block is free.
 */
.macro EMIT_ON_OPEN_STREAM
LOCAL_FUNCTION libp2p_on_open_stream
    stp     x29, x30, [sp, #-128]!
    UNWIND_SAVE_FPLR_X 128
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    mov     x3, #LIBP2P_REASON_NO_PEER
    str     x3, [sp, #40]
    add     x1, x1, #LIBP2P_EV_PEER
    add     x2, sp, #72
    bl      libp2p_peer
    ldr     x4, [sp, #72]
    cbz     x4, 8f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x5, [x4, #P_CONN]
    mov     x6, #C_SIZE
    mul     x5, x5, x6
    ldr     x4, [x0, #ST_CONN_OFF]
    add     x4, x4, x5
    str     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x5, [x4, #0]
    lsr     x5, x5, #32
    cmp     x5, #PH_OPEN
    b.ne    8f
    mov     x3, #LIBP2P_REASON_LIMIT
    str     x3, [sp, #40]
    ldr     x1, [sp, #24]
    ldr     x5, [x1, #LIBP2P_EV_OPEN_COUNT]
    str     x5, [sp, #64]
    mov     x6, #LIBP2P_PROTO_SIZE
    mul     x5, x5, x6
    str     x5, [sp, #80]
    add     x1, sp, #80
    add     x2, sp, #56
    bl      libp2p_heap_alloc
    ldr     x2, [sp, #56]
    cbz     x2, 8f
    ldr     x0, [sp, #16]
    add     x2, x2, x0
    ldr     x1, [sp, #24]
    add     x1, x1, #LIBP2P_EV_OPEN_PROTOCOLS
    ldr     x5, [sp, #80]
    str     x5, [sp, #88]
    str     x5, [sp, #112]
    mov     x3, #0
    str     x3, [sp, #72]
    str     x3, [sp, #96]
    str     x3, [sp, #104]
    add     x0, sp, #72
    bl      libp2p_copy
    ldr     x4, [sp, #48]
    str     x4, [sp, #72]
    mov     x3, #SK_APP
    str     x3, [sp, #80]
    ldr     x1, [sp, #24]
    ldr     x3, [x1, #LIBP2P_EV_OPEN_TAG]
    str     x3, [sp, #88]
    ldr     x4, [sp, #56]
    str     x4, [sp, #96]
    ldr     x4, [sp, #64]
    str     x4, [sp, #104]
    ldr     x0, [sp, #16]
    add     x1, sp, #72
    add     x2, sp, #112
    bl      libp2p_stream_open
    ldr     x3, [sp, #112]
    cbnz    x3, 9f
8:
    mov     x3, #LIBP2P_ACT_FAILED_SIZE
    str     x3, [sp, #72]
    mov     x3, #LIBP2P_ACTION_STREAM_FAILED
    str     x3, [sp, #80]
    ldr     x0, [sp, #32]
    add     x1, sp, #72
    bl      libp2p_action
    cbnz    x0, 9f
    ldr     x4, [sp, #32]
    ldr     x5, [x4, #LIBP2P_BL_OFFSET]
    ldr     x6, [x4, #LIBP2P_BL_COUNT]
    add     x4, x4, x5
    add     x4, x4, x6
    sub     x4, x4, #LIBP2P_ACT_FAILED_SIZE
    ldr     x1, [sp, #24]
    ldr     x3, [x1, #LIBP2P_EV_OPEN_TAG]
    str     x3, [x4, #LIBP2P_ACT_TAG]
    ldr     x3, [sp, #40]
    str     x3, [x4, #LIBP2P_ACT_REASON]
9:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #128
    UNWIND_RESTORE_FPLR_X 128
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_open_stream
.endm
.p2align 4
.space 352

/* libp2p_app_stream(state, handleIn, offsetOut) -> status 0. */
LOCAL_FUNCTION libp2p_app_stream
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x2, [sp, #16]
    add     x2, sp, #32
    bl      libp2p_stream
    ldp     x3, x4, [sp, #16]
    ldr     x5, [sp, #32]
    cbz     x5, 9f
    add     x3, x3, x5
    ldr     x6, [x3, #S_KIND]
    cmp     x6, #SK_APP
    b.ne    8f
    ldr     x6, [x3, #S_FLAGS]
    tbnz    x6, #7, 9f
8:  mov     x5, #0
9:  str     x5, [x4]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_app_stream

/* libp2p_on_stream_write(state, event, actions) -> status.
 * The lookup result doubles as the slot in the queue and abort requests.
 * Only a live, reported application stream can reach either call. */
LOCAL_FUNCTION libp2p_on_stream_write
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    add     x1, x1, #LIBP2P_EV_STREAM
    add     x2, sp, #56
    bl      libp2p_app_stream
    ldr     x3, [sp, #56]
    cbz     x3, 9f
    ldp     x0, x1, [sp, #16]
    add     x3, x0, x3
    ldr     x4, [x3, #S_FLAGS]
    mov     x5, #(SF_FIN | SF_RST)
    tst     x4, x5
    b.ne    9f
    ldr     x4, [x1, #LIBP2P_EV_STREAM]
    str     x4, [sp, #64]
    ldr     x4, [x1, #LIBP2P_EV_STREAM_COUNT]
    ldr     x5, [x3, #S_Q_BYTES]
    add     x5, x5, x4
    ldr     x6, [x0, #(ST_CONFIG + LIBP2P_CFG_STREAM_QUEUE)]
    cmp     x5, x6
    b.hi    8f
    stp     xzr, x4, [sp, #40]
    add     x2, x1, #LIBP2P_EV_STREAM_DATA
    add     x1, sp, #40
    bl      libp2p_stream_queue
    cbz     x0, 9f
8:  mov     x3, #LIBP2P_REASON_LIMIT
    str     x3, [sp, #72]
    ldr     x0, [sp, #16]
    add     x1, sp, #56
    ldr     x2, [sp, #32]
    bl      libp2p_stream_abort
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_stream_write
.p2align 4
.space 64

/* libp2p_on_stream_close(state, event) sets FIN on a live, reported
 * application stream. Ignore stale handles and unreported streams. */
LOCAL_FUNCTION libp2p_on_stream_close
    UNWIND_END_PROLOGUE
    ldr     x4, [x1, #LIBP2P_EV_STREAM]
    mov     w5, w4
    ldr     x6, [x0, #ST_STREAM_COUNT]
    cmp     x5, x6
    b.hs    9f
    mov     x6, #S_SIZE
    ldr     x8, [x0, #ST_STREAM_OFF]
    madd    x5, x5, x6, x8
    add     x3, x0, x5
    ldr     x6, [x3]
    lsr     x4, x4, #32
    cmp     w6, w4
    b.ne    9f
    lsr     x6, x6, #32
    cbz     x6, 9f
    ldr     x7, [x3, #S_KIND]
    cmp     x7, #SK_APP
    b.ne    9f
    ldr     x7, [x3, #S_FLAGS]
    tbz     x7, #7, 9f
    orr     x7, x7, #SF_FIN
    str     x7, [x3, #S_FLAGS]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_on_stream_close

.p2align 4
.space 16

/* ---------------------------------------------------------------- identify (/ipfs/id/1.0.0) */

/* libp2p_stream_append(state, input): append a prepared state-relative chunk. */
LOCAL_FUNCTION libp2p_stream_append
    UNWIND_END_PROLOGUE
    ldr     x2, [x1]
    ldr     x1, [x1, #8]
    add     x2, x0, x2
    add     x5, x0, x1
    ldr     x3, [x2, #S_Q_TAIL]
    ldr     x6, [x2, #S_Q_BYTES]
    ldr     x4, [x5, #(CH_LEN - HB_HEADER)]
    cmn     x3, #1
    b.ne    1f
    str     x1, [x2, #S_Q_HEAD]
    b       2f
1:  add     x3, x0, x3
    str     x1, [x3]
2:  str     x1, [x2, #S_Q_TAIL]
    add     x6, x6, x4
    str     x6, [x2, #S_Q_BYTES]
    mov     x0, #0
    ret
END_FUNCTION libp2p_stream_append

/*
 * libp2p_observed(addr*, quic*, encoded*) -> status 0.
 * The output holds the u64 length and 24 bytes of storage. The first length
 * bytes encode the IP and port, followed by /quic-v1 on QUIC.
 */
LOCAL_FUNCTION libp2p_observed
    UNWIND_END_PROLOGUE
    ldr     x6, [x1]
    ldr     x3, [x0, #LIBP2P_ADDR_FAMILY]
    ldr     x7, [x0, #LIBP2P_ADDR_PORT]
    ldp     x8, x9, [x0, #LIBP2P_ADDR_IP]
    mov     x0, x2
    stp     xzr, xzr, [x0, #8]
    str     xzr, [x0, #24]
    add     x2, x0, #8
    cmp     x3, #6
    b.eq    1f
    mov     w4, #4
    strb    w4, [x2], #1
    str     w8, [x2], #4
    b       2f
1:  mov     w4, #41
    strb    w4, [x2], #1
    stp     x8, x9, [x2], #16
2:  cbnz    x6, 3f
    mov     w4, #6
    strb    w4, [x2], #1
    b       4f
3:  mov     w4, #0x91                       /* 273 as a varint */
    strb    w4, [x2], #1
    mov     w4, #0x02
    strb    w4, [x2], #1
4:  lsr     x5, x7, #8
    strb    w5, [x2], #1
    strb    w7, [x2], #1
    cbz     x6, 5f
    mov     w4, #0xcd                       /* 461 (/quic-v1) as a varint */
    strb    w4, [x2], #1
    mov     w4, #0x03
    strb    w4, [x2], #1
5:  sub     x2, x2, x0
    sub     x2, x2, #8
    str     x2, [x0]
    mov     x0, #0
    ret
END_FUNCTION libp2p_observed

/*
 * libp2p_identify(stream): the Identify message on a stream the peer opened
 * with /ipfs/id/1.0.0, varint-length prefixed, then FIN: publicKey (1),
 * observedAddr (4), protocols (3): identify, gossipsub (/meshsub/1.3.0 and
 * /meshsub/1.2.0 too when they are on) and the application protocols, then
 * protocolVersion (5) and agentVersion (6) when the config has them.
 * x19 stream, x20 size, x21 key length, x22 observed length, x23 position,
 * x24 chunk, x25 protocol, x26 protocols left. Key at sp, observed at sp + 48.
 */
.macro EMIT_IDENTIFY
LOCAL_FUNCTION libp2p_identify
    ENTER   128, 80
    mov     x19, x0
    ldr     x9, [x27, #ST_PUBLIC_LEN]
    stp     x9, xzr, [sp, #48]
    add     x0, sp, #48
    add     x1, x27, #ST_PUBLIC_KEY
    mov     x2, sp
    bl      libp2p_key_proto
    ldr     x21, [sp]
    mov     x0, x19
    STREAM_CONNECTION 272
    ldr     x3, [x0, #C_FLAGS]
    and     x3, x3, #CF_QUIC
    str     x3, [sp, #192]
    add     x0, x0, #C_ADDR
    add     x1, sp, #192
    add     x2, sp, #48
    bl      libp2p_observed
    ldr     x22, [sp, #48]
    mov     x0, #1                          /* the size */
    mov     x1, x21
    PB_SIZE_CALL 240, 256, 0, 9f
    mov     x20, x0
    mov     x0, #4
    mov     x1, x22
    PB_SIZE_CALL 240, 256, 0, 9f
    add     x20, x20, x0
    mov     x0, #3
    mov     x1, #14
    PB_SIZE_CALL 240, 256, 0, 9f
    add     x20, x20, x0, lsl #1            /* identify and gossipsub: 14 bytes each */
    CFG     x9, LIBP2P_CFG_GOSSIPSUB_V12    /* and /meshsub/1.2.0 */
    CFG     x10, LIBP2P_CFG_GOSSIPSUB_V13   /* and /meshsub/1.3.0 */
    add     x9, x9, x10
    madd    x20, x0, x9, x20
    TABLE   x25, ST_PROTO_OFF
    ldr     x26, [x27, #ST_PROTO_COUNT]
1:  cbz     x26, 2f
    mov     x0, #3
    ldr     x1, [x25, #LIBP2P_PROTO_LEN]
    PB_SIZE_CALL 240, 256, 0, 9f
    add     x20, x20, x0
    add     x25, x25, #LIBP2P_PROTO_SIZE
    sub     x26, x26, #1
    b       1b
2:  CFG     x1, LIBP2P_CFG_PV_LEN
    cbz     x1, 3f
    mov     x0, #5
    PB_SIZE_CALL 240, 256, 0, 9f
    add     x20, x20, x0
3:  CFG     x1, LIBP2P_CFG_AGENT_LEN
    cbz     x1, 4f
    mov     x0, #6
    PB_SIZE_CALL 240, 256, 0, 9f
    add     x20, x20, x0
4:  mov     x0, x20
    str     x0, [sp, #176]
    add     x0, sp, #176
    add     x1, sp, #184
    bl      libp2p_varint_len
    ldr     x0, [sp, #184]
    add     x0, x0, x20
    str     x0, [sp, #184]
    mov     x0, x27
    add     x1, sp, #176
    bl      libp2p_gs_alloc
    ldr     x1, [sp, #176]
    cbz     x1, 9f
    add     x0, x27, x1
    add     x0, x0, #(CH_DATA - HB_HEADER)
    mov     x24, x1
    mov     x1, x20
    VARINT_PUT 192
    mov     x1, #1
    add     x2, sp, #8
    mov     x3, x21
    PB_BYTES_CALL 176
    mov     x1, #4
    add     x2, sp, #56
    mov     x3, x22
    PB_BYTES_CALL 176
    mov     x1, #3
    adr     x2, 436b
    mov     x3, #14
    PB_BYTES_CALL 176
    CFG     x9, LIBP2P_CFG_GOSSIPSUB_V13
    cbz     x9, 40f
    mov     x1, #3
    adr     x2, .Llibp2p_ms_meshsub_v13
    mov     x3, #14
    PB_BYTES_CALL 176
40: CFG     x9, LIBP2P_CFG_GOSSIPSUB_V12
    cbz     x9, 41f
    mov     x1, #3
    adr     x2, 437b
    mov     x3, #14
    PB_BYTES_CALL 176
41: mov     x1, #3
    adr     x2, 435b
    mov     x3, #14
    PB_BYTES_CALL 176
    TABLE   x25, ST_PROTO_OFF
    ldr     x26, [x27, #ST_PROTO_COUNT]
5:  cbz     x26, 6f
    mov     x1, #3
    add     x2, x25, #LIBP2P_PROTO_BYTES
    ldr     x3, [x25, #LIBP2P_PROTO_LEN]
    PB_BYTES_CALL 176
    add     x25, x25, #LIBP2P_PROTO_SIZE
    sub     x26, x26, #1
    b       5b
6:  CFG     x3, LIBP2P_CFG_PV_LEN
    cbz     x3, 7f
    mov     x1, #5
    add     x2, x27, #(ST_CONFIG + LIBP2P_CFG_PV)
    PB_BYTES_CALL 176
7:  CFG     x3, LIBP2P_CFG_AGENT_LEN
    cbz     x3, 8f
    mov     x1, #6
    add     x2, x27, #(ST_CONFIG + LIBP2P_CFG_AGENT)
    PB_BYTES_CALL 176
8:  sub     x9, x19, x27
    stp     x9, x24, [sp]
    mov     x0, x27
    mov     x1, sp
    bl      libp2p_stream_append
9:  ldr     x9, [x19, #S_FLAGS]             /* then FIN */
    orr     x9, x9, #SF_FIN
    str     x9, [x19, #S_FLAGS]
    LEAVE   128, 80
END_FUNCTION libp2p_identify
.endm
.p2align 4
.space 784
