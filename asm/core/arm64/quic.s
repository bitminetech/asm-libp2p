/*
 * QUIC of the ARM64 core: the glue between libp2p and asm-quic. asm-quic does
 * QUIC v1 and TLS 1.3 with the libp2p certificate, and gives connections and
 * streams; multistream-select, identify and gossipsub run on those streams
 * as they run on yamux. Included by libp2p.s.
 *
 * The state holds the asm-quic state, a list of events for it and the list
 * of actions its last quic_step gave. Each step hands the actions on while
 * the action room lasts, writes events from the connections and streams,
 * and runs quic_step again until nothing is left to do or due.
 */

.include "qack.inc"

/* ---------------------------------------------------------------- Setup */

/* libp2p_quic_config(config, dst) -> status.
 * Assign every word, including the seed and key-update defaults.
 * One extra write fits while asm-quic still holds a full window. */
LOCAL_FUNCTION libp2p_quic_config
    UNWIND_END_PROLOGUE
    mov     x3, #QUIC_CFG_SIZE
    str     x3, [x1, #QUIC_CFG_SIZE_FIELD]
    mov     x3, #QUIC_VERSION
    str     x3, [x1, #QUIC_CFG_VERSION]
    ldr     x3, [x0, #LIBP2P_CFG_KEY_TYPE]
    str     x3, [x1, #QUIC_CFG_KEY_TYPE]
    ldr     x3, [x0, #(LIBP2P_CFG_PRIVATE_KEY + 0)]
    str     x3, [x1, #(QUIC_CFG_KEY + 0)]
    ldr     x3, [x0, #(LIBP2P_CFG_PRIVATE_KEY + 8)]
    str     x3, [x1, #(QUIC_CFG_KEY + 8)]
    ldr     x3, [x0, #(LIBP2P_CFG_PRIVATE_KEY + 16)]
    str     x3, [x1, #(QUIC_CFG_KEY + 16)]
    ldr     x3, [x0, #(LIBP2P_CFG_PRIVATE_KEY + 24)]
    str     x3, [x1, #(QUIC_CFG_KEY + 24)]
    ldr     x3, [x0, #LIBP2P_CFG_MAX_CONNECTIONS]
    str     x3, [x1, #QUIC_CFG_CONNS]
    ldr     x3, [x0, #LIBP2P_CFG_MAX_STREAMS]
    str     x3, [x1, #QUIC_CFG_STREAMS]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_HEAP]
    str     x3, [x1, #QUIC_CFG_HEAP]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_IDLE_MS]
    str     x3, [x1, #QUIC_CFG_IDLE]
    ldr     x3, [x0, #LIBP2P_CFG_HANDSHAKE_MS]
    str     x3, [x1, #QUIC_CFG_HANDSHAKE]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_KEEP_ALIVE_MS]
    str     x3, [x1, #QUIC_CFG_KEEP_ALIVE]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_MAX_DATA]
    str     x3, [x1, #QUIC_CFG_MAX_DATA]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_STREAM_DATA]
    str     x3, [x1, #QUIC_CFG_STREAM_DATA]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_MAX_STREAMS]
    str     x3, [x1, #QUIC_CFG_MAX_STREAMS]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_WINDOW]
    add     x3, x3, #4, lsl #12
    str     x3, [x1, #QUIC_CFG_STREAM_QUEUE]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC]
    lsr     x3, x3, #1
    and     x3, x3, #1
    str     x3, [x1, #QUIC_CFG_FLAGS]
    ldr     x3, [x0, #LIBP2P_CFG_QUIC_SENT]
    str     x3, [x1, #QUIC_CFG_SENT]
    str     xzr, [x1, #(QUIC_CFG_SEED + 0)]
    str     xzr, [x1, #(QUIC_CFG_SEED + 8)]
    str     xzr, [x1, #(QUIC_CFG_SEED + 16)]
    str     xzr, [x1, #(QUIC_CFG_SEED + 24)]
    str     xzr, [x1, #QUIC_CFG_KEY_UPDATE]
    mov     x0, #LIBP2P_OK
    ret
END_FUNCTION libp2p_quic_config
.p2align 4
.space 176

/* libp2p_peer_id_proto(key, id) -> status.
 * The public key is a 152-byte ByteList with payload at 24. The result
 * holds six leading zero bytes, a two-byte multihash prefix and a
 * 48-byte field. Only the declared body bytes are part of the peer ID. */
LOCAL_FUNCTION libp2p_peer_id_proto
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #LIBP2P_BL_COUNT]
    cmp     x9, #42
    b.hi    1f
    lsl     x9, x9, #56
    str     x9, [x1]
    ldp     x9, x10, [x0, #24]
    stp     x9, x10, [x1, #8]
    ldp     x9, x10, [x0, #40]
    stp     x9, x10, [x1, #24]
    ldp     x9, x10, [x0, #56]
    stp     x9, x10, [x1, #40]
    mov     x0, #0
    b       2f
1:  mov     x9, #0x2012000000000000
    str     x9, [x1]
    add     x1, x1, #8
    CALL_GLOBAL crypto_sha256
2:
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer_id_proto
.p2align 4
.space 576

/* ---------------------------------------------------------------- Events for asm-quic */

/* libp2p_qroom(events, room): write the remaining ByteList capacity. */
LOCAL_FUNCTION libp2p_qroom
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #LIBP2P_BL_SIZE]
    ldr     x10, [x0, #LIBP2P_BL_OFFSET]
    ldr     x11, [x0, #LIBP2P_BL_COUNT]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    subs    x9, x9, x11
    csel    x9, xzr, x9, lo
    str     x9, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_qroom

/* libp2p_qevent(events, request, offset): reserve an aligned event or return 1.
 * request contains kind and size. A successful offset is relative to events.
 */
LOCAL_FUNCTION libp2p_qevent
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    ldr     x10, [x1, #8]
    ldr     x11, [x0, #LIBP2P_BL_SIZE]
    ldr     x12, [x0, #LIBP2P_BL_COUNT]
    sub     x11, x11, #LIBP2P_BL_FIXED
    sub     x11, x11, x12
    cmp     x11, x10
    b.lo    8f
    add     x13, x12, #LIBP2P_BL_FIXED
    add     x14, x0, x13
    add     x12, x12, x10
    str     x12, [x0, #LIBP2P_BL_COUNT]
    add     x15, x14, x10
    stur    xzr, [x15, #-8]
    str     x10, [x14, #QUIC_EV_SIZE]
    str     x9, [x14, #QUIC_EV_KIND]
    str     x13, [x2]
    mov     x0, #0
    ret
8:  mov     x0, #1
    ret
END_FUNCTION libp2p_qevent

/* Reserve through the explicit interface and reconstruct a caller-local pointer. */
.macro QEVENT slot
    stp     x0, x1, [sp, #\slot]
    TABLE   x0, ST_QEV_OFF
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 16)
    bl      libp2p_qevent
    cbnz    x0, 6191f
    TABLE   x0, ST_QEV_OFF
    ldr     x9, [sp, #(\slot + 16)]
    add     x0, x0, x9
    b       6192f
6191:
    mov     x0, #0
6192:
.endm

/* Append an asm-quic CLOSE with code zero to the supplied ByteList.
 * The connection handle is an aligned u64 input. Status 1 means no room.
 */
LOCAL_FUNCTION libp2p_qclose
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    stp     x0, x3, [sp, #40]
    mov     x3, #QUIC_EVENT_CLOSE
    mov     x4, #QUIC_EV_CLOSE_SIZE
    stp     x3, x4, [sp, #16]
    add     x1, sp, #16
    add     x2, sp, #32
    bl      libp2p_qevent
    cbnz    x0, 9f
    ldr     x2, [sp, #32]
    ldp     x3, x4, [sp, #40]
    add     x3, x3, x2
    str     x4, [x3, #QUIC_EV_CONN]
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qclose

/* libp2p_qreset(events, streamIn) -> status.
 * Append an asm-quic STREAM_RESET with application code zero, or return 1.
 * QEvent initializes the final word (QUIC_EV_CODE) of this 32-byte record.
 */
LOCAL_FUNCTION libp2p_qreset
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    stp     x0, x3, [sp, #40]
    mov     x3, #QUIC_EVENT_STREAM_RESET
    mov     x4, #QUIC_EV_RESET_SIZE
    stp     x3, x4, [sp, #16]
    add     x1, sp, #16
    add     x2, sp, #32
    bl      libp2p_qevent
    cbnz    x0, 9f
    ldr     x2, [sp, #32]
    ldp     x3, x4, [sp, #40]
    add     x3, x3, x2
    str     x4, [x3, #QUIC_EV_STREAM]
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qreset

/*
 * libp2p_qev_drop(events, accepted): remove the accepted prefix and move
 * the remaining encoded events to the front of the existing byte part.
 */
LOCAL_FUNCTION libp2p_qev_drop
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    add     x5, x0, #LIBP2P_BL_FIXED
    mov     x3, #0
1:  cbz     x1, 2f
    cmp     x3, x4
    b.hs    2f
    ldr     x6, [x5, x3]
    add     x3, x3, x6
    sub     x1, x1, #1
    b       1b
2:  sub     x4, x4, x3
    str     x4, [x0, #LIBP2P_BL_COUNT]
    add     x3, x3, #LIBP2P_BL_FIXED
    mov     x2, x0
    mov     x6, #1
    stp     x6, xzr, [sp, #16]
    MOV64   x6, (LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS)
    stp     x6, x3, [sp, #32]
    mov     x6, #LIBP2P_BL_FIXED
    stp     x6, x4, [sp, #48]
    add     x0, sp, #16
    add     x1, sp, #64
    bl      libp2p_copy
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qev_drop

/*
 * libp2p_on_datagram(events, event) -> status: a UDP datagram: it joins the event list for
 * asm-quic as a DATAGRAM event of the same fields.
 */
LOCAL_FUNCTION libp2p_on_datagram
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    ldr     x5, [x1]
    mov     x6, #QUIC_EVENT_DATAGRAM
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #QUIC_EV_SIZE]
    str     x6, [x3, #QUIC_EV_KIND]
    mov     x2, #16
1:  cmp     x2, x5
    b.eq    2f
    ldr     x6, [x1, x2]
    str     x6, [x3, x2]
    add     x2, x2, #8
    b       1b
2:  mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_on_datagram

/* ---------------------------------------------------------------- Handles of asm-quic */

/* libp2p_qconn_of(state, handle, result): store the live QUIC slot offset or zero. */
LOCAL_FUNCTION libp2p_qconn_of
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    mov     w3, w1
    ldr     x4, [x0, #ST_CONN_COUNT]
    cmp     x3, x4
    b.hs    8f
    ldr     x5, [x0, #ST_QCMAP_OFF]
    add     x5, x0, x5
    ldr     w6, [x5, x3, lsl #2]
    cmp     x6, x4
    b.hs    8f
    ldr     x7, [x0, #ST_CONN_OFF]
    mov     x8, #C_SIZE
    madd    x7, x6, x8, x7
    add     x8, x0, x7
    ldr     w9, [x8, #C_PHASE]
    cbz     w9, 8f
    ldr     x9, [x8, #C_FLAGS]
    tst     x9, #CF_QUIC
    b.eq    8f
    ldr     x9, [x8, #C_QUIC]
    cmp     x9, x1
    b.eq    9f
8:  mov     x7, #0
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_qconn_of

/*
 * libp2p_qconn_bind(state, binding) -> 0. The input holds the full handle
 * and the state-relative offset of a connection slot.
 * For an initialized slot, delta = index * 1680. After shifting by four,
 * multiplication by the inverse of 105 modulo 2^32 yields the u32 index.
 */
LOCAL_FUNCTION libp2p_qconn_bind
    UNWIND_END_PROLOGUE
    ldr     x2, [x1]
    ldr     x3, [x1, #8]
    add     x4, x0, x3
    str     x2, [x4, #C_QUIC]
    mov     w2, w2
    ldr     x4, [x0, #ST_CONN_COUNT]
    cmp     x2, x4
    b.hs    9f
    ldr     x4, [x0, #ST_CONN_OFF]
    sub     x3, x3, x4
    lsr     x3, x3, #4
    movz    w4, #0x8fd9
    movk    w4, #0xd8fd, lsl #16
    mul     w3, w3, w4
    ldr     x4, [x0, #ST_QCMAP_OFF]
    add     x4, x0, x4
    str     w3, [x4, x2, lsl #2]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_qconn_bind

/* libp2p_qstream_of(state, handle, offset): write the live stream offset or zero. */
LOCAL_FUNCTION libp2p_qstream_of
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    mov     w3, w1
    ldr     x4, [x0, #ST_STREAM_COUNT]
    cmp     x3, x4
    b.hs    8f
    ldr     x5, [x0, #ST_QMAP_OFF]
    add     x5, x0, x5
    ldr     w3, [x5, x3, lsl #2]
    cmp     x3, x4
    b.hs    8f
    ldr     x4, [x0, #ST_STREAM_OFF]
    mov     x5, #S_SIZE
    madd    x3, x3, x5, x4
    add     x4, x0, x3
    ldr     w5, [x4, #S_USED]
    cbz     w5, 8f
    ldr     x5, [x4, #S_ID]
    cmp     x5, x1
    b.eq    9f
8:  mov     x3, #0
9:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_qstream_of

/* libp2p_qstream_bind(state, input): store the full handle and, if in range, the stream index.
 * Stream strides are 16 * 23 bytes. After shifting out the factor of 16,
 * multiply by the inverse of 23 modulo 2^32 to get the 32-bit index. */
LOCAL_FUNCTION libp2p_qstream_bind
    UNWIND_END_PROLOGUE
    ldr     x2, [x1]
    ldr     x3, [x1, #8]
    add     x4, x0, x3
    str     x2, [x4, #S_ID]
    mov     w2, w2
    ldr     x4, [x0, #ST_STREAM_COUNT]
    cmp     x2, x4
    b.hs    9f
    ldr     x4, [x0, #ST_STREAM_OFF]
    sub     x3, x3, x4
    lsr     x3, x3, #4
    movz    w4, #0x37a7
    movk    w4, #0xe9bd, lsl #16
    mul     w3, w3, w4
    ldr     x4, [x0, #ST_QMAP_OFF]
    add     x4, x0, x4
    str     w3, [x4, x2, lsl #2]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_qstream_bind

/* libp2p_qreason(input, output): maps the pointed-to QUIC error word. */
LOCAL_FUNCTION libp2p_qreason
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    mov     x3, #LIBP2P_REASON_HANDSHAKE
    mov     x4, #LIBP2P_REASON_PEER_ID
    cmp     x2, #QUIC_ERR_PEER_ID
    csel    x3, x4, x3, eq
    mov     x4, #LIBP2P_REASON_LIMIT
    cmp     x2, #QUIC_ERR_LIMIT
    csel    x3, x4, x3, eq
    mov     x4, #LIBP2P_REASON_CONNECT
    cmp     x2, #QUIC_ERR_HANDSHAKE_TIMEOUT
    csel    x3, x4, x3, eq
    str     x3, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_qreason

/* ---------------------------------------------------------------- Actions of asm-quic */

/*
 * libp2p_quic_need(action, room_out) -> status 0. Writes the room an action
 * may need: its size for SEND, 64 + 16 for each byte of STREAM_DATA, 16384
 * for CONNECTED, DIAL_FAILED and CLOSED, 0 for WAKEUP, else 1024. A leaf.
 */
LOCAL_FUNCTION libp2p_quic_need
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #QUIC_ACT_KIND]
    cmp     x9, #QUIC_ACTION_SEND
    b.ne    1f
    ldr     x0, [x0, #QUIC_ACT_SIZE]
    b       5f
1:  cmp     x9, #QUIC_ACTION_STREAM_DATA
    b.ne    2f
    ldr     x2, [x0, #QUIC_ACT_S_COUNT]
    lsl     x2, x2, #4
    add     x0, x2, #64
    b       5f
2:  cmp     x9, #QUIC_ACTION_WAKEUP
    b.ne    3f
    mov     x0, #0
    b       5f
3:  cmp     x9, #QUIC_ACTION_CONNECTED
    b.eq    4f
    cmp     x9, #QUIC_ACTION_DIAL_FAILED
    b.eq    4f
    cmp     x9, #QUIC_ACTION_CLOSED
    b.eq    4f
    mov     x0, #1024
    b       5f
4:  mov     x0, #16384
5:  str     x0, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_quic_need

/*
 * libp2p_quic_actions() -> 1 when every action of the last quic_step is
 * handled, 0 when the action room ran out first (the next step is then due
 * now, and starts with the rest).
 * x19 the action list, x20 bytes handled, x21 action, x22 room it needs.
 */
LOCAL_FUNCTION libp2p_quic_actions
    ENTER   16
    ldr     x19, [x27, #ST_QACT_OFF]
    add     x19, x27, x19
    ldr     x20, [x27, #ST_QACT_DONE]
1:  ldr     x9, [x19, #LIBP2P_BL_COUNT]
    cmp     x20, x9
    b.hs    7f
    ldr     x9, [x19, #LIBP2P_BL_OFFSET]
    add     x21, x19, x9
    add     x21, x21, x20
    mov     x0, x21
    add     x1, sp, #96
    bl      libp2p_quic_need
    ldr     x22, [sp, #96]
    ACTION_ROOM 96
    cmp     x0, x22
    b.lo    8f
    mov     x0, x21
    bl      libp2p_quic_action
    ldr     x9, [x21, #QUIC_ACT_SIZE]
    add     x20, x20, x9
    str     x20, [x27, #ST_QACT_DONE]
    b       1b
7:  str     xzr, [x19, #LIBP2P_BL_COUNT]
    str     xzr, [x27, #ST_QACT_DONE]
    mov     x0, #1
    b       9f
8:  WAKE_AT_FIELD x28, SC_NOW
    mov     x0, #0
9:  LEAVE   16
END_FUNCTION libp2p_quic_actions

/* libp2p_quic_action(action): one action of asm-quic: a direct call for each kind. */
.macro EMIT_QUIC_ACTION
LOCAL_FUNCTION libp2p_quic_action
    ENTER   224
    ldr     x9, [x0, #QUIC_ACT_KIND]
    cmp     x9, #QUIC_ACTION_SEND
    b.ne    1f
    mov     x1, x0
    ldr     x0, [x28, #SC_ACTIONS]
    bl      libp2p_q_send
    b       9f
1:  cmp     x9, #QUIC_ACTION_WAKEUP
    b.ne    2f
    ldr     x9, [x0, #QUIC_ACT_TIME]
    str     x9, [x27, #ST_QUIC_WAKE]
    b       9f
2:  cmp     x9, #QUIC_ACTION_CONNECTED
    b.ne    3f
    bl      libp2p_q_connected
    b       9f
3:  cmp     x9, #QUIC_ACTION_DIAL_FAILED
    b.ne    4f
    /* Copy the tag and reason out of the state-owned QUIC action. */
    ldr     x9, [x0, #QUIC_ACT_TAG]
    str     x9, [sp, #96]
    ldr     x9, [x0, #QUIC_ACT_REASON]
    str     x9, [sp, #104]
    mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_q_dial_failed
    b       9f
4:  cmp     x9, #QUIC_ACTION_CLOSED
    b.ne    5f
    /* Copy the handle out of the state-owned QUIC action. */
    ldr     x9, [x0, #QUIC_ACT_CONN]
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_q_closed
    b       9f
5:  cmp     x9, #QUIC_ACTION_STREAM_OPENED
    b.ne    6f
    /* The incoming record lies inside state. Borrow a private copy. */
    ldp     x9, x10, [x0]
    stp     x9, x10, [sp, #96]
    ldp     x9, x10, [x0, #16]
    stp     x9, x10, [sp, #112]
    ldr     x9, [x0, #32]
    str     x9, [sp, #128]
    add     x0, sp, #96
    mov     x1, x27
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_q_opened
    b       9f
6:  cmp     x9, #QUIC_ACTION_STREAM_DATA
    b.ne    7f
    bl      libp2p_q_data
    b       9f
7:  cmp     x9, #QUIC_ACTION_STREAM_FIN
    b.ne    8f
    /* The incoming record lies inside state. Borrow a private copy. */
    ldp     x9, x10, [x0]
    stp     x9, x10, [sp, #96]
    ldr     x9, [x0, #16]
    str     x9, [sp, #112]
    add     x2, sp, #96
    mov     x0, x27
    ldr     x1, [x28, #SC_ACTIONS]
    bl      libp2p_q_fin
    b       9f
8:  cmp     x9, #QUIC_ACTION_STREAM_RESET
    b.ne    10f
    add     x1, sp, #96
    ldr     x9, [x0, #QUIC_ACT_STREAM]
    mov     w10, w9
    stp     x9, x10, [x1, #176]
    ldr     x11, [x27, #ST_STREAM_COUNT]
    cmp     x10, x11
    b.hs    85f
    ldr     x12, [x27, #ST_QMAP_OFF]
    add     x12, x27, x12
    ldr     w10, [x12, x10, lsl #2]
    str     x10, [x1, #192]
    cmp     x10, x11
    b.hs    85f
    ldr     x12, [x27, #ST_STREAM_OFF]
    mov     x13, #S_SIZE
    madd    x0, x10, x13, x12
    add     x0, x27, x0
    ldr     w9, [x0, #S_USED]
    str     x9, [x1, #200]
    cbz     x9, 85f
    ldr     x9, [x0, #S_ID]
    str     x9, [x1, #208]
    PACK_KILL
85: mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_q_reset
    b       9f
10: cmp     x9, #QUIC_ACTION_STREAM_ACKED
    b.ne    9f
    ldr     x9, [x0, #QUIC_ACT_STREAM]
    ldr     x10, [x0, #QUIC_ACT_S_COUNT]
    stp     x9, x10, [sp, #96]
    add     x0, sp, #96
    mov     x1, x27
    bl      libp2p_q_acked
9:  LEAVE   224
END_FUNCTION libp2p_quic_action
.endm
.p2align 4
.space 192

/* libp2p_q_send(actions, action) -> status: an asm-quic SEND becomes a SEND_DATAGRAM action of the same fields. */
LOCAL_FUNCTION libp2p_q_send
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    ldr     x5, [x1]
    mov     x6, #LIBP2P_ACTION_SEND_DATAGRAM
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #LIBP2P_ACT_SIZE]
    str     x6, [x3, #LIBP2P_ACT_KIND]
    mov     x2, #16
1:  cmp     x2, x5
    b.eq    2f
    ldr     x6, [x1, x2]
    str     x6, [x3, x2]
    add     x2, x2, #8
    b       1b
2:  mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_q_send

/*
 * libp2p_q_connected(action): a QUIC connection is up: our dial (the tag is
 * the connection handle) or a peer's (tag 0, a new slot). The peer ID comes
 * from the host key; then the connection is open and bound to its peer. A
 * connection nobody waits for, or with no slot, is closed.
 * x19 action, x20 conn.
 */
LOCAL_FUNCTION libp2p_q_connected
    ENTER   208
    mov     x19, x0
    ldr     x0, [x19, #QUIC_ACT_TAG]
    cbz     x0, 1f
    CONN_LOOKUP 96
    mov     x20, x0
    cbz     x20, 8f
    ldr     x9, [x20, #C_FLAGS]
    tst     x9, #CF_QUIC
    b.eq    8f
    ldr     w9, [x20, #C_PHASE]
    cmp     w9, #PH_DIALING
    b.ne    8f
    b       2f
1:  mov     x0, #CF_QUIC                          /* a peer's: QUIC, inbound */
    CONN_NEW
    mov     x20, x0
    cbz     x20, 8f
    add     x0, x20, #C_ADDR
    add     x1, x19, #QUIC_ACT_C_ADDR
    mov     x2, #LIBP2P_ADDR_SIZE
    COPY_PACKED 96
    ldr     x9, [x19, #QUIC_ACT_C_SOCKET]
    str     x9, [x20, #C_QSOCK]
2:  ldr     x9, [x19, #QUIC_ACT_CONN]
    sub     x10, x20, x27
    stp     x9, x10, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_qconn_bind
    add     x0, sp, #96
    mov     x9, #152
    mov     x10, #24
    stp     x9, x10, [x0]
    ldr     x2, [x19, #QUIC_ACT_KEY_LEN]
    str     x2, [x0, #16]
    stp     xzr, xzr, [x0, #24]
    stp     xzr, xzr, [x0, #40]
    stp     xzr, xzr, [x0, #56]
    add     x1, x19, #QUIC_ACT_KEY
    add     x3, x0, #24
    cbz     x2, 4f
3:  ldrb    w9, [x1], #1
    strb    w9, [x3], #1
    subs    x2, x2, #1
    b.ne    3b
4:  add     x1, sp, #248
    bl      libp2p_peer_id_proto
    ldrb    w2, [sp, #255]
    add     x2, x2, #2
    str     x2, [x20, #C_RID_LEN]
    add     x0, x20, #C_RID
    add     x1, sp, #254
5:  ldrb    w9, [x1], #1
    strb    w9, [x0], #1
    subs    x2, x2, #1
    b.ne    5b
    mov     x0, x20
    bl      libp2p_conn_opened
    b       9f
8:  ldr     x0, [x19, #QUIC_ACT_CONN]
    str     x0, [sp, #96]
    TABLE   x0, ST_QEV_OFF
    add     x1, sp, #96
    bl      libp2p_qclose
9:  LEAVE   208
END_FUNCTION libp2p_q_connected

/* libp2p_q_dial_failed(state, request, actions, now) -> status.
 * The input holds the connection tag and raw QUIC failure reason.
 * Only a dialing QUIC slot needs teardown and release. */
LOCAL_FUNCTION libp2p_q_dial_failed
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    str     x1, [sp, #56]
    add     x2, sp, #48
    bl      libp2p_conn
    ldr     x4, [sp, #48]
    cmp     x4, #0
    b.eq    830f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x6, [x4, #8]
    and     x6, x6, #1024
    cmp     x6, #0
    b.eq    830f
    ldr     x5, [x4, #0]
    lsr     x5, x5, #32
    cmp     x5, #1
    b.ne    830f
    ldr     x0, [sp, #56]
    add     x0, x0, #8
    add     x1, sp, #40
    bl      libp2p_qreason
    ldr     x0, [sp, #16]
    add     x1, sp, #40
    ldr     x2, [sp, #24]
    ldr     x3, [sp, #32]
    bl      libp2p_conn_teardown
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    bl      libp2p_conn_free

/* Return success, including a stale handle. */
830:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_dial_failed
.p2align 4
.space 48

.macro EMIT_Q_CLOSED
/* libp2p_q_closed(state, handle, actions, now) -> status.
 * The caller copies the handle from the QUIC action into an input word.
 * A stale handle is harmless. A closing slot needs only its final release. */
LOCAL_FUNCTION libp2p_q_closed
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    add     x2, sp, #48
    bl      libp2p_qconn_of
    ldr     x4, [sp, #48]
    cmp     x4, #0
    b.eq    831f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x5, [x4, #0]
    lsr     x5, x5, #32
    cmp     x5, #7
    b.eq    830f
    mov     x4, #7
    str     x4, [sp, #40]
    add     x1, sp, #40
    ldr     x2, [sp, #24]
    ldr     x3, [sp, #32]
    bl      libp2p_conn_teardown

/* Invalidate the slot even if an earlier close already drained it. */
830:
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    bl      libp2p_conn_free

/* Return success, including a stale handle. */
831:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_closed
.endm
.p2align 4

/*
 * libp2p_q_opened(action, state, actions) -> status.
 * A local request carries the live stream handle as its tag. The successful
 * lookup already checked that handle, so the abort request reuses it.
 * The binding pair and the abort request share the stream offset at byte
 * eight of the pair. Peer opens obtain the same offset from stream_new.
 */
LOCAL_FUNCTION libp2p_q_opened
    stp     x29, x30, [sp, #-128]!
    UNWIND_SAVE_FPLR_X 128
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    mov     x3, x0
    mov     x0, x1
    mov     x1, x3
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    ldr     x4, [x1, #QUIC_ACT_STREAM]
    str     x4, [sp, #40]
    ldr     x3, [x1, #QUIC_ACT_S_TAG]
    cbz     x3, 1f
    str     x3, [sp, #56]
    add     x1, sp, #56
    add     x2, sp, #48
    bl      libp2p_stream
    ldr     x4, [sp, #48]
    cbz     x4, 7f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x3, [x4, #S_ID]
    cbnz    x3, 7f
    ldr     x5, [x4, #S_CONN]
    mov     x6, #C_SIZE
    mul     x5, x5, x6
    ldr     x4, [x0, #ST_CONN_OFF]
    add     x4, x4, x5
    add     x4, x4, x0
    ldr     x5, [x4, #C_FLAGS]
    and     x5, x5, #CF_QUIC
    cbz     x5, 7f
    ldr     x5, [x4, #C_QUIC]
    ldr     x1, [sp, #24]
    ldr     x6, [x1, #QUIC_ACT_S_CONN]
    cmp     x5, x6
    b.ne    7f
    ldr     x4, [sp, #40]
    cbnz    x4, 8f
    mov     x3, #LIBP2P_REASON_LIMIT
    str     x3, [sp, #64]
    add     x1, sp, #48
    ldr     x2, [sp, #32]
    bl      libp2p_stream_abort
    b       9f
1:
    add     x1, x1, #QUIC_ACT_S_CONN
    add     x2, sp, #72
    bl      libp2p_qconn_of
    ldr     x4, [sp, #72]
    cbz     x4, 7f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x5, [x4, #0]
    lsr     x5, x5, #32
    cmp     x5, #PH_OPEN
    b.ne    7f
    ldr     x4, [sp, #40]
    cbz     x4, 9f
    str     x4, [sp, #80]
    mov     x3, #0
    str     x3, [sp, #88]
    add     x1, sp, #72
    add     x2, sp, #48
    bl      libp2p_stream_new
    ldr     x4, [sp, #48]
    cbz     x4, 7f
    b       8f
7:
    ldr     x4, [sp, #40]
    cbz     x4, 9f
    ldr     x0, [sp, #16]
    ldr     x4, [x0, #ST_QEV_OFF]
    add     x0, x0, x4
    add     x1, sp, #40
    bl      libp2p_qreset
    b       9f
8:
    ldr     x0, [sp, #16]
    add     x1, sp, #40
    bl      libp2p_qstream_bind
9:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #128
    UNWIND_RESTORE_FPLR_X 128
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_opened
.p2align 4
.space 96

/* libp2p_q_data(action): bytes of an asm-quic stream go to its stream. */
LOCAL_FUNCTION libp2p_q_data
    ENTER   16
    mov     x19, x0
    ldr     x0, [x19, #QUIC_ACT_STREAM]
    str     x0, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    bl      libp2p_qstream_of
    ldr     x0, [sp, #104]
    cbz     x0, 9f
    add     x0, x27, x0
    add     x1, x19, #QUIC_ACT_S_DATA
    ldr     x2, [x19, #QUIC_ACT_S_COUNT]
    bl      libp2p_stream_data
9:  LEAVE   16
END_FUNCTION libp2p_q_data

/* libp2p_q_fin(state, actions, action) -> status.
 * Match the complete QUIC stream id before using the mapped slot.
 * Keep the local generation and slot index together for the EOF record. */
.macro EMIT_Q_FIN
LOCAL_FUNCTION libp2p_q_fin
    UNWIND_END_PROLOGUE
    ldr     x2, [x2, #QUIC_ACT_STREAM]
    mov     w3, w2
    ldr     x4, [x0, #ST_STREAM_COUNT]
    cmp     x3, x4
    b.hs    5f
    ldr     x5, [x0, #ST_QMAP_OFF]
    add     x5, x0, x5
    ldr     w3, [x5, x3, lsl #2]
    cmp     x3, x4
    b.hs    5f
    ldr     x4, [x0, #ST_STREAM_OFF]
    mov     x5, #S_SIZE
    madd    x4, x3, x5, x4
    add     x0, x0, x4
    ldr     x4, [x0]
    lsr     x5, x4, #32
    cbz     x5, 5f
    ldr     x5, [x0, #S_ID]
    cmp     x5, x2
    b.eq    6f
5:  mov     x0, #0
    ret
6:  lsl     x4, x4, #32
    orr     x2, x4, x3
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
    mov     x8, x2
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
END_FUNCTION libp2p_q_fin
.endm
.p2align 4
.space 64

/* libp2p_q_reset(state, request, actions) -> status.
 * Reject stale mappings before enqueueing a reset and releasing the slot. */
.macro EMIT_Q_RESET
LOCAL_FUNCTION libp2p_q_reset
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_STREAM_COUNT]
    ldr     x4, [x1, #184]
    cmp     x4, x3
    b.hs    9f
    ldr     x4, [x1, #192]
    cmp     x4, x3
    b.hs    9f
    ldr     x4, [x1, #200]
    cbz     x4, 9f
    ldr     x4, [x1, #208]
    ldr     x5, [x1, #176]
    cmp     x4, x5
    b.ne    9f
    ldr     x6, [x0, #ST_QEV_OFF]
    add     x6, x0, x6
    ldr     x7, [x6]
    ldr     x8, [x6, #LIBP2P_BL_COUNT]
    sub     x7, x7, x8
    cmp     x7, #(LIBP2P_BL_FIXED + QUIC_EV_RESET_SIZE)
    b.lo    8f
    add     x9, x6, x8
    add     x9, x9, #LIBP2P_BL_FIXED
    add     x8, x8, #QUIC_EV_RESET_SIZE
    str     x8, [x6, #LIBP2P_BL_COUNT]
    mov     x10, #QUIC_EV_RESET_SIZE
    str     x10, [x9, #QUIC_EV_SIZE]
    mov     x10, #QUIC_EVENT_STREAM_RESET
    str     x10, [x9, #QUIC_EV_KIND]
    str     x5, [x9, #QUIC_EV_STREAM]
    str     xzr, [x9, #24]
8:  bl      libp2p_stream_kill
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_reset
.endm
.p2align 4
.space 128

/* libp2p_q_acked(ack, state): apply acknowledged bytes to the selected stream. */
LOCAL_FUNCTION libp2p_q_acked
    ENTER   16
    mov     x19, x0
    mov     x20, x1
    ldr     x0, [x19, #QACK_HANDLE]
    str     x0, [sp, #96]
    mov     x0, x20
    add     x1, sp, #96
    add     x2, sp, #104
    bl      libp2p_qstream_of
    ldr     x0, [sp, #104]
    cbz     x0, 9f
    add     x0, x20, x0
    ldr     x9, [x0, #S_QFLIGHT]
    ldr     x10, [x19, #QACK_COUNT]
    cmp     x10, x9
    csel    x10, x10, x9, lo
    sub     x9, x9, x10
    str     x9, [x0, #S_QFLIGHT]
9:  mov     x0, #0
    LEAVE   16
END_FUNCTION libp2p_q_acked

/* ---------------------------------------------------------------- From libp2p to asm-quic */

/*
 * libp2p_quic_emit(state, request, fullOut) -> status.
 * The request holds the connection handle and the stream offset. Store
 * one for a full list or zero otherwise, including after partial progress.
 * Emit events for one QUIC stream. STREAM_RESET for RST (the
 * stream is then dead); OPEN_STREAM for SYN; once asm-quic gave its handle,
 * STREAM_WRITE of queued bytes while the bytes in flight stay within
 * quic_window, then STREAM_CLOSE after the queue. A stream closed both ways
 * is dead.
 * x19 connection handle, x20 stream, x21 event, x22 fullOut, x23 flags, x24 ID, x25 bytes.
 */
.macro EMIT_QUIC_STREAM
LOCAL_FUNCTION libp2p_quic_emit
    ENTER   32
    mov     x27, x0
    mov     x22, x2
    ldp     x19, x20, [x1]
    add     x20, x27, x20
    ldr     x23, [x20, #S_FLAGS]
    ldr     x24, [x20, #S_ID]
    tst     x23, #SF_RST
    b.eq    1f
    cbz     x24, 11f                        /* asm-quic never had it */
    str     x24, [sp, #96]
    TABLE   x0, ST_QEV_OFF
    add     x1, sp, #96
    bl      libp2p_qreset
    cbnz    x0, 80f
11: orr     x23, x23, #SF_DEAD
    b       90f
1:  tst     x23, #SF_SYN
    b.eq    2f
    mov     x0, #QUIC_EVENT_OPEN_STREAM
    mov     x1, #QUIC_EV_OPEN_SIZE
    QEVENT  96
    cbz     x0, 80f
    mov     x21, x0
    str     x19, [x21, #QUIC_EV_CONN]
    STREAM_HANDLE x20, x21, QUIC_EV_OPEN_TAG, 96
    and     x23, x23, #~SF_SYN
2:  cbz     x24, 90f                        /* waiting for STREAM_OPENED */
3:  ldr     x9, [x20, #S_Q_HEAD]            /* data, within the window */
    cmn     x9, #1
    b.eq    4f
    CFG     x10, LIBP2P_CFG_QUIC_WINDOW
    ldr     x11, [x20, #S_QFLIGHT]
    subs    x25, x10, x11
    b.ls    90f
    sub     x9, x9, #HB_HEADER
    add     x9, x27, x9
    ldr     x10, [x9, #CH_LEN]
    ldr     x11, [x9, #CH_DONE]
    sub     x10, x10, x11
    cmp     x25, x10
    csel    x25, x25, x10, lo
    mov     x10, #LIBP2P_QUIC_WRITE
    cmp     x25, x10
    csel    x25, x25, x10, lo
    TABLE   x0, ST_QEV_OFF
    add     x1, sp, #96
    bl      libp2p_qroom
    ldr     x0, [sp, #96]
    cmp     x0, #(QUIC_EV_WRITE_DATA + 8)
    b.ls    80f
    sub     x0, x0, #(QUIC_EV_WRITE_DATA + 8)
    cmp     x25, x0
    csel    x25, x25, x0, lo
    add     x1, x25, #(QUIC_EV_WRITE_DATA + 7)
    and     x1, x1, #~7
    mov     x0, #QUIC_EVENT_STREAM_WRITE
    QEVENT  96
    cbz     x0, 80f
    mov     x21, x0
    str     x24, [x21, #QUIC_EV_STREAM]
    str     x25, [x21, #QUIC_EV_WRITE_COUNT]
    mov     x0, x20
    add     x1, x21, #QUIC_EV_WRITE_DATA
    mov     x2, x25
    TAKE_CHUNK 96
    ldr     x9, [x20, #S_QFLIGHT]
    add     x9, x9, x25
    str     x9, [x20, #S_QFLIGHT]
    b       3b
4:  tst     x23, #SF_FIN                    /* FIN after the queue */
    b.eq    5f
    tst     x23, #SF_FIN_SENT
    b.ne    5f
    mov     x0, #QUIC_EVENT_STREAM_CLOSE
    mov     x1, #QUIC_EV_STREAM_SIZE
    QEVENT  96
    cbz     x0, 80f
    str     x24, [x0, #QUIC_EV_STREAM]
    orr     x23, x23, #SF_FIN_SENT
5:  mov     x10, #(SF_FIN_SENT | SF_REMOTE_FIN)
    and     x9, x23, x10
    cmp     x9, x10
    b.ne    90f
    orr     x23, x23, #SF_DEAD
90: mov     x9, #0
    b       99f
80: mov     x9, #1
99: str     x23, [x20, #S_FLAGS]
    str     x9, [x22]
    mov     x0, #0
    LEAVE   32
END_FUNCTION libp2p_quic_emit
.endm
.p2align 4
.space 624

/*
 * libp2p_quic_gather() -> 0, or 1 when the event list is full: the events
 * of each QUIC connection for asm-quic: DIAL for a new dial, CLOSE for a
 * connection that ends, then the events of each stream of an open one;
 * dead streams are freed.
 * x19 conn, x20 connections left, x21 stream index, x22 stream, x23 result.
 */
.macro EMIT_QUIC_GATHER
LOCAL_FUNCTION libp2p_quic_gather
    ENTER   192
    TABLE   x19, ST_CONN_OFF
    ldr     x20, [x27, #ST_CONN_COUNT]
1:  cbz     x20, 8f
    ldr     w9, [x19, #C_PHASE]
    cbz     w9, 5f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_QUIC
    b.eq    5f
    tst     x9, #CF_QDIAL
    b.eq    2f
    mov     x0, #QUIC_EVENT_DIAL
    mov     x1, #QUIC_EV_DIAL_SIZE
    QEVENT  96
    cbz     x0, 7f
    mov     x21, x0
    CONN_HANDLE x19, x21, QUIC_EV_TAG, 128
    ldr     x9, [x19, #C_QSOCK]
    str     x9, [x21, #QUIC_EV_DIAL_SOCKET]
    add     x0, x21, #QUIC_EV_DIAL_ADDR
    add     x1, x19, #C_ADDR
    mov     x2, #LIBP2P_ADDR_SIZE
    COPY_PACKED (96 + 32)
    add     x0, x21, #QUIC_EV_PEER
    mov     x1, #QUIC_PEER_MAX
    mov     x9, #QUIC_EV_DIAL_SIZE
    ZERO_RANGE (96 + 32), x21, x9
    ldr     x2, [x19, #C_EXP_ID_LEN]
    str     x2, [x21, #QUIC_EV_PEER_LEN]
    add     x0, x21, #QUIC_EV_PEER
    add     x1, x19, #C_EXP_ID
    COPY_PACKED (96 + 32)
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #~CF_QDIAL
    str     x9, [x19, #C_FLAGS]
2:  ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_NEED_CLOSE
    b.eq    3f
    ldr     x0, [x19, #C_QUIC]
    cbz     x0, 3f
    str     x0, [sp, #96]
    TABLE   x0, ST_QEV_OFF
    add     x1, sp, #96
    bl      libp2p_qclose
    cbnz    x0, 7f
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #~CF_NEED_CLOSE
    str     x9, [x19, #C_FLAGS]
3:  ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_OPEN
    b.ne    5f
    ldr     x21, [x19, #C_STREAM_HEAD]
4:  cmn     x21, #1
    b.eq    5f
    mov     x0, x21
    STREAM_AT 96
    mov     x22, x0
    ldr     x21, [x22, #S_NEXT]
    /* STREAM_AT left the state-relative stream offset in the second word. */
    ldr     x9, [x19, #C_QUIC]
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #112
    bl      libp2p_quic_emit
    ldr     x23, [sp, #112]
    ldr     x9, [x22, #S_FLAGS]
    tst     x9, #SF_DEAD
    b.eq    41f
    mov     x0, x22
    RELEASE_STREAM 96
41: cbnz    x23, 7f
    b       4b
5:  add     x19, x19, #C_SIZE
    sub     x20, x20, #1
    b       1b
7:  mov     x0, #1
    b       9f
8:  mov     x0, #0
9:  LEAVE   192
END_FUNCTION libp2p_quic_gather
.endm
.p2align 4
EMIT_QUIC_ACTION
.purgem EMIT_QUIC_ACTION
.p2align 4
.space 224

/*
 * libp2p_quic_pump(): runs asm-quic for the step. Each round hands on the
 * actions of the last quic_step, writes the events of the connections and
 * streams, and runs quic_step when it has events or a deadline is due; at
 * most 16 rounds. Then the next step is due at the deadline of asm-quic,
 * rounded up to a millisecond, or now while events or actions wait.
 * x19 rounds left, x20 the event list.
 */
LOCAL_FUNCTION libp2p_quic_pump
    ENTER   16
    ldr     x20, [x27, #ST_QEV_OFF]
    add     x20, x27, x20
    mov     x19, #16
1:  bl      libp2p_quic_actions
    cbz     x0, 9f                          /* the action room ran out: the rest waits */
    bl      libp2p_quic_gather
    ldr     x9, [x20, #LIBP2P_BL_COUNT]
    cbnz    x9, 2f
    SCR     x9, (SC_QTICK + QUIC_TICK_NOW)
    ldr     x9, [x9]
    ldr     x10, [x27, #ST_QUIC_WAKE]
    cmp     x9, x10
    b.lo    7f                              /* nothing to do or due */
2:  cbz     x19, 6f
    sub     x19, x19, #1
    ldr     x0, [x27, #ST_QUIC_OFF]
    add     x0, x27, x0
    SCR     x1, SC_QTICK
    mov     x2, x20
    SCR     x3, SC_QSCRATCH
    MOV64   x9, QUIC_SCRATCH_SIZE
    str     x9, [x3]
    ldr     x4, [x27, #ST_QACT_OFF]
    add     x4, x27, x4
    MOV64   x9, (LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS)
    str     x9, [x4, #LIBP2P_BL_SIZE]
    SCR     x5, SC_QRESULT
    str     xzr, [x5]
    CALL_GLOBAL quic_step
    str     xzr, [x27, #ST_QACT_DONE]
    mov     x0, x20
    SCR     x1, SC_QRESULT
    bl      libp2p_qev_drop
    b       1b
6:  WAKE_AT_FIELD x28, SC_NOW              /* rounds used up */
7:  ldr     x9, [x20, #LIBP2P_BL_COUNT]
    cbz     x9, 71f
    WAKE_AT_FIELD x28, SC_NOW
    b       9f
71: ldr     x9, [x27, #ST_QUIC_WAKE]
    add     x9, x9, #999
    mov     x10, #1000
    udiv    x0, x9, x10
    WAKE_AT 96
9:  LEAVE   16
END_FUNCTION libp2p_quic_pump
