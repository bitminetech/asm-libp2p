/*
 * QUIC of the RISC-V core: the glue between libp2p and asm-quic. asm-quic does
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
    li      a3, QUIC_CFG_SIZE
    sd      a3, QUIC_CFG_SIZE_FIELD(a1)
    li      a3, QUIC_VERSION
    sd      a3, QUIC_CFG_VERSION(a1)
    ld      a3, LIBP2P_CFG_KEY_TYPE(a0)
    sd      a3, QUIC_CFG_KEY_TYPE(a1)
    ld      a3, (LIBP2P_CFG_PRIVATE_KEY + 0)(a0)
    sd      a3, (QUIC_CFG_KEY + 0)(a1)
    ld      a3, (LIBP2P_CFG_PRIVATE_KEY + 8)(a0)
    sd      a3, (QUIC_CFG_KEY + 8)(a1)
    ld      a3, (LIBP2P_CFG_PRIVATE_KEY + 16)(a0)
    sd      a3, (QUIC_CFG_KEY + 16)(a1)
    ld      a3, (LIBP2P_CFG_PRIVATE_KEY + 24)(a0)
    sd      a3, (QUIC_CFG_KEY + 24)(a1)
    ld      a3, LIBP2P_CFG_MAX_CONNECTIONS(a0)
    sd      a3, QUIC_CFG_CONNS(a1)
    ld      a3, LIBP2P_CFG_MAX_STREAMS(a0)
    sd      a3, QUIC_CFG_STREAMS(a1)
    ld      a3, LIBP2P_CFG_QUIC_HEAP(a0)
    sd      a3, QUIC_CFG_HEAP(a1)
    ld      a3, LIBP2P_CFG_QUIC_IDLE_MS(a0)
    sd      a3, QUIC_CFG_IDLE(a1)
    ld      a3, LIBP2P_CFG_HANDSHAKE_MS(a0)
    sd      a3, QUIC_CFG_HANDSHAKE(a1)
    ld      a3, LIBP2P_CFG_QUIC_KEEP_ALIVE_MS(a0)
    sd      a3, QUIC_CFG_KEEP_ALIVE(a1)
    ld      a3, LIBP2P_CFG_QUIC_MAX_DATA(a0)
    sd      a3, QUIC_CFG_MAX_DATA(a1)
    ld      a3, LIBP2P_CFG_QUIC_STREAM_DATA(a0)
    sd      a3, QUIC_CFG_STREAM_DATA(a1)
    ld      a3, LIBP2P_CFG_QUIC_MAX_STREAMS(a0)
    sd      a3, QUIC_CFG_MAX_STREAMS(a1)
    ld      a3, LIBP2P_CFG_QUIC_WINDOW(a0)
    li      a4, 1
    slli    a4, a4, 14
    add     a3, a3, a4
    sd      a3, QUIC_CFG_STREAM_QUEUE(a1)
    ld      a3, LIBP2P_CFG_QUIC(a0)
    srli    a3, a3, 1
    andi    a3, a3, 1
    sd      a3, QUIC_CFG_FLAGS(a1)
    ld      a3, LIBP2P_CFG_QUIC_SENT(a0)
    sd      a3, QUIC_CFG_SENT(a1)
    sd      zero, (QUIC_CFG_SEED + 0)(a1)
    sd      zero, (QUIC_CFG_SEED + 8)(a1)
    sd      zero, (QUIC_CFG_SEED + 16)(a1)
    sd      zero, (QUIC_CFG_SEED + 24)(a1)
    sd      zero, QUIC_CFG_KEY_UPDATE(a1)
    li      a0, LIBP2P_OK
    ret
END_FUNCTION libp2p_quic_config
.p2align 4
.space 160

/* libp2p_peer_id_proto(key, id) -> status.
 * The public key is a 152-byte ByteList with payload at 24. The result
 * holds six leading zero bytes, a two-byte multihash prefix and a
 * 48-byte field. Only the declared body bytes are part of the peer ID. */
LOCAL_FUNCTION libp2p_peer_id_proto
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, LIBP2P_BL_COUNT(a0)
    li      t1, 42
    bltu    t1, t0, 1f
    slli    t0, t0, 56
    sd      t0, 0(a1)
    ld      t0, 24(a0)
    sd      t0, 8(a1)
    ld      t0, 32(a0)
    sd      t0, 16(a1)
    ld      t0, 40(a0)
    sd      t0, 24(a1)
    ld      t0, 48(a0)
    sd      t0, 32(a1)
    ld      t0, 56(a0)
    sd      t0, 40(a1)
    ld      t0, 64(a0)
    sd      t0, 48(a1)
    li      a0, 0
    j       2f
1:  li      t0, 32
    slli    t0, t0, 8
    addi    t0, t0, 18
    slli    t0, t0, 48
    sd      t0, 0(a1)
    addi    a1, a1, 8
    .option pop
    CALL_GLOBAL crypto_sha256
2:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    .option push
    .option norvc
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_peer_id_proto
.p2align 4
.space 288

/* ---------------------------------------------------------------- Events for asm-quic */

/* libp2p_qroom(events, room): write the remaining ByteList capacity. */
LOCAL_FUNCTION libp2p_qroom
    UNWIND_END_PROLOGUE
    ld      t0, LIBP2P_BL_SIZE(a0)
    ld      t1, LIBP2P_BL_OFFSET(a0)
    ld      t2, LIBP2P_BL_COUNT(a0)
    sltu    t3, t0, t1
    sub     t0, t0, t1
    sltu    t1, t0, t2
    or      t3, t3, t1
    addi    t3, t3, -1
    sub     t0, t0, t2
    and     t0, t0, t3
    sd      t0, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_qroom

/* libp2p_qevent(events, request, offset): reserve an aligned event or return 1.
 * request contains kind and size. A successful offset is relative to events.
 */
LOCAL_FUNCTION libp2p_qevent
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    ld      a5, LIBP2P_BL_SIZE(a0)
    ld      a6, LIBP2P_BL_COUNT(a0)
    addi    a5, a5, -LIBP2P_BL_FIXED
    sub     a5, a5, a6
    bltu    a5, a4, 8f
    addi    a7, a6, LIBP2P_BL_FIXED
    add     t0, a0, a7
    add     a6, a6, a4
    sd      a6, LIBP2P_BL_COUNT(a0)
    add     t1, t0, a4
    sd      zero, -8(t1)
    sd      a4, QUIC_EV_SIZE(t0)
    sd      a3, QUIC_EV_KIND(t0)
    sd      a7, 0(a2)
    li      a0, 0
    ret
8:  li      a0, 1
    ret
END_FUNCTION libp2p_qevent

/* Reserve through the explicit interface and reconstruct a caller-local pointer. */
.macro QEVENT slot
    sd      a0, \slot(sp)
    sd      a1, (\slot + 8)(sp)
    TABLE   a0, ST_QEV_OFF
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 16)
    call    libp2p_qevent
    bnez    a0, 6191f
    TABLE   a0, ST_QEV_OFF
    ld      t0, (\slot + 16)(sp)
    add     a0, a0, t0
    j       6192f
6191:
    li      a0, 0
6192:
.endm

/* Append an asm-quic CLOSE with code zero to the supplied ByteList.
 * The connection handle is an aligned u64 input. Status 1 means no room.
 */
LOCAL_FUNCTION libp2p_qclose
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      a0, 32(sp)
    sd      t0, 40(sp)
    li      t0, QUIC_EVENT_CLOSE
    li      t1, QUIC_EV_CLOSE_SIZE
    sd      t0, 8(sp)
    sd      t1, 16(sp)
    addi    a1, sp, 8
    addi    a2, sp, 24
    call    libp2p_qevent
    bnez    a0, 9f
    ld      t0, 24(sp)
    ld      t1, 32(sp)
    ld      t2, 40(sp)
    add     t1, t1, t0
    sd      t2, QUIC_EV_CONN(t1)
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qclose

/* libp2p_qreset(events, streamIn) -> status.
 * Append an asm-quic STREAM_RESET with application code zero, or return 1.
 * QEvent initializes the final word (QUIC_EV_CODE) of this 32-byte record.
 */
LOCAL_FUNCTION libp2p_qreset
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 40(sp)
    UNWIND_SAVE ra, 40
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      a0, 24(sp)
    sd      t0, 32(sp)
    li      t0, QUIC_EVENT_STREAM_RESET
    sd      t0, 0(sp)
    li      t0, QUIC_EV_RESET_SIZE
    sd      t0, 8(sp)
    mv      a1, sp
    addi    a2, sp, 16
    call    libp2p_qevent
    bnez    a0, 9f
    ld      t0, 24(sp)
    ld      t1, 16(sp)
    add     t0, t0, t1
    ld      t1, 32(sp)
    sd      t1, QUIC_EV_STREAM(t0)
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 40(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qreset

/*
 * libp2p_qev_drop(events, accepted): remove the accepted prefix and move
 * the remaining encoded events to the front of the existing byte part.
 */
LOCAL_FUNCTION libp2p_qev_drop
    addi    sp, sp, -80
    sd      ra, 72(sp)
    ld      a1, 0(a1)
    ld      a4, LIBP2P_BL_COUNT(a0)
    addi    a5, a0, LIBP2P_BL_FIXED
    li      a3, 0
1:  beqz    a1, 2f
    bgeu    a3, a4, 2f
    add     t0, a5, a3
    ld      t0, 0(t0)
    add     a3, a3, t0
    addi    a1, a1, -1
    j       1b
2:  sub     a4, a4, a3
    sd      a4, LIBP2P_BL_COUNT(a0)
    addi    a3, a3, LIBP2P_BL_FIXED
    mv      a2, a0
    li      t0, 1
    sd      t0, 0(sp)
    sd      zero, 8(sp)
    li      t0, (LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS)
    sd      t0, 16(sp)
    sd      a3, 24(sp)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, 32(sp)
    sd      a4, 40(sp)
    mv      a0, sp
    addi    a1, sp, 48
    call    libp2p_copy
    ld      ra, 72(sp)
    addi    sp, sp, 80
    ret
END_FUNCTION libp2p_qev_drop

/*
 * libp2p_on_datagram(events, event) -> status: a UDP datagram: it joins the event list for
 * asm-quic as a DATAGRAM event of the same fields.
 */
LOCAL_FUNCTION libp2p_on_datagram
    UNWIND_END_PROLOGUE
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    ld      a5, 0(a1)
    li      a6, QUIC_EVENT_DATAGRAM
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, QUIC_EV_SIZE(a3)
    sd      a6, QUIC_EV_KIND(a3)
    li      a2, 16
1:  beq     a2, a5, 2f
    add     a7, a1, a2
    ld      a7, 0(a7)
    add     a6, a3, a2
    sd      a7, 0(a6)
    addi    a2, a2, 8
    j       1b
2:  li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_on_datagram

/* ---------------------------------------------------------------- Handles of asm-quic */

/* libp2p_qconn_of(state, handle, result): store the live QUIC slot offset or zero. */
LOCAL_FUNCTION libp2p_qconn_of
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    slli    a3, a1, 32
    srli    a3, a3, 32
    ld      a4, ST_CONN_COUNT(a0)
    bgeu    a3, a4, 8f
    ld      a5, ST_QCMAP_OFF(a0)
    add     a5, a0, a5
    slli    a3, a3, 2
    add     a5, a5, a3
    lwu     a5, 0(a5)
    bgeu    a5, a4, 8f
    ld      a6, ST_CONN_OFF(a0)
    li      a7, C_SIZE
    mul     a5, a5, a7
    add     a6, a6, a5
    add     a7, a0, a6
    lwu     t0, C_PHASE(a7)
    beqz    t0, 8f
    ld      t0, C_FLAGS(a7)
    andi    t0, t0, CF_QUIC
    beqz    t0, 8f
    ld      t0, C_QUIC(a7)
    beq     t0, a1, 9f
8:  li      a6, 0
9:  sd      a6, 0(a2)
    li      a0, 0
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
    ld      a2, 0(a1)
    ld      a3, 8(a1)
    add     a4, a0, a3
    sd      a2, C_QUIC(a4)
    slli    a2, a2, 32
    srli    a2, a2, 32
    ld      a4, ST_CONN_COUNT(a0)
    bgeu    a2, a4, 9f
    ld      a4, ST_CONN_OFF(a0)
    sub     a3, a3, a4
    srli    a3, a3, 4
    li      a4, -654471207
    mul     a3, a3, a4
    ld      a4, ST_QCMAP_OFF(a0)
    add     a4, a4, a0
    slli    a2, a2, 2
    add     a4, a4, a2
    sw      a3, 0(a4)
9:  li      a0, 0
    ret
END_FUNCTION libp2p_qconn_bind

/* libp2p_qstream_of(state, handle, offset): write the live stream offset or zero. */
LOCAL_FUNCTION libp2p_qstream_of
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    slli    a3, a1, 32
    srli    a3, a3, 32
    ld      a4, ST_STREAM_COUNT(a0)
    bgeu    a3, a4, 8f
    ld      a5, ST_QMAP_OFF(a0)
    add     a5, a5, a0
    slli    a3, a3, 2
    add     a5, a5, a3
    lwu     a3, 0(a5)
    bgeu    a3, a4, 8f
    ld      a4, ST_STREAM_OFF(a0)
    li      a5, S_SIZE
    mul     a3, a3, a5
    add     a3, a3, a4
    add     a4, a0, a3
    lwu     a5, S_USED(a4)
    beqz    a5, 8f
    ld      a5, S_ID(a4)
    beq     a5, a1, 9f
8:  li      a3, 0
9:  sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_qstream_of

/* libp2p_qstream_bind(state, input): store the full handle and, if in range, the stream index.
 * Stream strides are 16 * 23 bytes. After shifting out the factor of 16,
 * multiply by the inverse of 23 modulo 2^32 to get the 32-bit index. */
LOCAL_FUNCTION libp2p_qstream_bind
    UNWIND_END_PROLOGUE
    ld      a2, 0(a1)
    ld      a3, 8(a1)
    add     a4, a0, a3
    sd      a2, S_ID(a4)
    slli    a2, a2, 32
    srli    a2, a2, 32
    ld      a4, ST_STREAM_COUNT(a0)
    bgeu    a2, a4, 9f
    ld      a4, ST_STREAM_OFF(a0)
    sub     a3, a3, a4
    srli    a3, a3, 4
    li      a4, -373475417
    mul     a3, a3, a4
    ld      a4, ST_QMAP_OFF(a0)
    add     a4, a4, a0
    slli    a2, a2, 2
    add     a4, a4, a2
    sw      a3, 0(a4)
9:  li      a0, 0
    ret
END_FUNCTION libp2p_qstream_bind

/* libp2p_qreason(input, output): maps the pointed-to QUIC error word. */
LOCAL_FUNCTION libp2p_qreason
    UNWIND_END_PROLOGUE
    /* The matched corrections to HANDSHAKE are +1, +2 and -1. */
    ld      a2, 0(a0)
    xori    a3, a2, QUIC_ERR_PEER_ID
    seqz    a3, a3
    xori    a4, a2, QUIC_ERR_LIMIT
    seqz    a4, a4
    slli    a4, a4, 1
    add     a3, a3, a4
    xori    a4, a2, QUIC_ERR_HANDSHAKE_TIMEOUT
    seqz    a4, a4
    sub     a3, a3, a4
    addi    a3, a3, LIBP2P_REASON_HANDSHAKE
    sd      a3, 0(a1)
    li      a0, 0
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
    ld      t0, QUIC_ACT_KIND(a0)
    li      a2, QUIC_ACTION_SEND
    bne     t0, a2, 1f
    ld      a0, QUIC_ACT_SIZE(a0)
    j       5f
1:  li      a2, QUIC_ACTION_STREAM_DATA
    bne     t0, a2, 2f
    ld      a2, QUIC_ACT_S_COUNT(a0)
    slli    a2, a2, 4
    addi    a0, a2, 64
    j       5f
2:  li      a2, QUIC_ACTION_WAKEUP
    bne     t0, a2, 3f
    li      a0, 0
    j       5f
3:  li      a2, QUIC_ACTION_CONNECTED
    beq     t0, a2, 4f
    li      a2, QUIC_ACTION_DIAL_FAILED
    beq     t0, a2, 4f
    li      a2, QUIC_ACTION_CLOSED
    beq     t0, a2, 4f
    li      a0, 1024
    j       5f
4:  li      a0, 16384
5:  sd      a0, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_quic_need

/*
 * libp2p_quic_actions() -> 1 when every action of the last quic_step is
 * handled, 0 when the action room ran out first (the next step is then due
 * now, and starts with the rest).
 * s1 the action list, s2 bytes handled, s3 action, s4 room it needs.
 */
LOCAL_FUNCTION libp2p_quic_actions
    ENTER   16
    ld      s1, ST_QACT_OFF(s9)
    add     s1, s9, s1
    ld      s2, ST_QACT_DONE(s9)
1:  ld      t0, LIBP2P_BL_COUNT(s1)
    bgeu    s2, t0, 7f
    ld      t0, LIBP2P_BL_OFFSET(s1)
    add     s3, s1, t0
    add     s3, s3, s2
    mv      a0, s3
    addi    a1, sp, 112
    call    libp2p_quic_need
    ld      s4, 112(sp)
    ACTION_ROOM 112
    bltu    a0, s4, 8f
    mv      a0, s3
    call    libp2p_quic_action
    ld      t0, QUIC_ACT_SIZE(s3)
    add     s2, s2, t0
    sd      s2, ST_QACT_DONE(s9)
    j       1b
7:  sd      zero, LIBP2P_BL_COUNT(s1)
    sd      zero, ST_QACT_DONE(s9)
    li      a0, 1
    j       9f
8:  WAKE_AT_FIELD s10, SC_NOW
    li      a0, 0
9:  LEAVE   16
END_FUNCTION libp2p_quic_actions

/* libp2p_quic_action(action): one action of asm-quic: a direct call for each kind. */
.macro EMIT_QUIC_ACTION
LOCAL_FUNCTION libp2p_quic_action
    ENTER   224
    ld      t0, QUIC_ACT_KIND(a0)
    li      t1, QUIC_ACTION_SEND
    bne     t0, t1, 1f
    mv      a1, a0
    ld      a0, SC_ACTIONS(s10)
    call    libp2p_q_send
    j       9f
1:  li      t1, QUIC_ACTION_WAKEUP
    bne     t0, t1, 2f
    ld      t2, QUIC_ACT_TIME(a0)
    sd      t2, ST_QUIC_WAKE(s9)
    j       9f
2:  li      t1, QUIC_ACTION_CONNECTED
    bne     t0, t1, 3f
    call    libp2p_q_connected
    j       9f
3:  li      t1, QUIC_ACTION_DIAL_FAILED
    bne     t0, t1, 4f
    /* Copy the tag and reason out of the state-owned QUIC action. */
    ld      a3, QUIC_ACT_TAG(a0)
    sd      a3, FL(sp)
    ld      a3, QUIC_ACT_REASON(a0)
    sd      a3, (FL+8)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_q_dial_failed
    j       9f
4:  li      t1, QUIC_ACTION_CLOSED
    bne     t0, t1, 5f
    /* Copy the handle out of the state-owned QUIC action. */
    ld      a3, QUIC_ACT_CONN(a0)
    sd      a3, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_q_closed
    j       9f
5:  li      t1, QUIC_ACTION_STREAM_OPENED
    bne     t0, t1, 6f
    /* The incoming record lies inside state. Borrow a private copy. */
    ld      a3, 0(a0)
    sd      a3, (FL + 0)(sp)
    ld      a3, 8(a0)
    sd      a3, (FL + 8)(sp)
    ld      a3, 16(a0)
    sd      a3, (FL + 16)(sp)
    ld      a3, 24(a0)
    sd      a3, (FL + 24)(sp)
    ld      a3, 32(a0)
    sd      a3, (FL + 32)(sp)
    addi    a0, sp, FL
    mv      a1, s9
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_q_opened
    j       9f
6:  li      t1, QUIC_ACTION_STREAM_DATA
    bne     t0, t1, 7f
    call    libp2p_q_data
    j       9f
7:  li      t1, QUIC_ACTION_STREAM_FIN
    bne     t0, t1, 8f
    /* The incoming record lies inside state. Borrow a private copy. */
    ld      a3, 0(a0)
    sd      a3, (FL + 0)(sp)
    ld      a3, 8(a0)
    sd      a3, (FL + 8)(sp)
    ld      a3, 16(a0)
    sd      a3, (FL + 16)(sp)
    addi    a2, sp, FL
    mv      a0, s9
    ld      a1, SC_ACTIONS(s10)
    call    libp2p_q_fin
    j       9f
8:  li      t1, QUIC_ACTION_STREAM_RESET
    bne     t0, t1, 10f
    addi    a1, sp, FL
    ld      a2, QUIC_ACT_STREAM(a0)
    sd      a2, 176(a1)
    slli    t0, a2, 32
    srli    t0, t0, 32
    sd      t0, 184(a1)
    ld      t1, ST_STREAM_COUNT(s9)
    bgeu    t0, t1, 85f
    ld      t2, ST_QMAP_OFF(s9)
    add     t2, t2, s9
    slli    t0, t0, 2
    add     t2, t2, t0
    lwu     t0, 0(t2)
    sd      t0, 192(a1)
    bgeu    t0, t1, 85f
    ld      t2, ST_STREAM_OFF(s9)
    li      t3, S_SIZE
    mul     t0, t0, t3
    add     a0, t2, t0
    add     a0, a0, s9
    lwu     t0, S_USED(a0)
    sd      t0, 200(a1)
    beqz    t0, 85f
    ld      t0, S_ID(a0)
    sd      t0, 208(a1)
    PACK_KILL
85: mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_q_reset
    j       9f
10: li      t1, QUIC_ACTION_STREAM_ACKED
    bne     t0, t1, 9f
    ld      t0, QUIC_ACT_STREAM(a0)
    ld      t1, QUIC_ACT_S_COUNT(a0)
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    addi    a0, sp, FL
    mv      a1, s9
    call    libp2p_q_acked
9:  LEAVE   224
END_FUNCTION libp2p_quic_action
.endm
.p2align 4
.space 128

/* libp2p_q_send(actions, action) -> status: an asm-quic SEND becomes a SEND_DATAGRAM action of the same fields. */
LOCAL_FUNCTION libp2p_q_send
    UNWIND_END_PROLOGUE
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    ld      a5, 0(a1)
    li      a6, LIBP2P_ACTION_SEND_DATAGRAM
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, LIBP2P_ACT_SIZE(a3)
    sd      a6, LIBP2P_ACT_KIND(a3)
    li      a2, 16
1:  beq     a2, a5, 2f
    add     a7, a1, a2
    ld      a7, 0(a7)
    add     a6, a3, a2
    sd      a7, 0(a6)
    addi    a2, a2, 8
    j       1b
2:  li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_q_send

/*
 * libp2p_q_connected(action): a QUIC connection is up: our dial (the tag is
 * the connection handle) or a peer's (tag 0, a new slot). The peer ID comes
 * from the host key; then the connection is open and bound to its peer. A
 * connection nobody waits for, or with no slot, is closed.
 * s1 action, s2 conn.
 */
LOCAL_FUNCTION libp2p_q_connected
    ENTER   208
    mv      s1, a0
    ld      a0, QUIC_ACT_TAG(s1)
    beqz    a0, 1f
    CONN_LOOKUP 112
    mv      s2, a0
    beqz    s2, 8f
    ld      t0, C_FLAGS(s2)
    andi    t0, t0, CF_QUIC
    beqz    t0, 8f
    lwu     t0, C_PHASE(s2)
    li      t1, PH_DIALING
    bne     t0, t1, 8f
    j       2f
1:  li      a0, CF_QUIC                           # a peer's: QUIC, inbound
    CONN_NEW
    mv      s2, a0
    beqz    s2, 8f
    addi    a0, s2, C_ADDR
    addi    a1, s1, QUIC_ACT_C_ADDR
    li      a2, LIBP2P_ADDR_SIZE
    COPY_PACKED FL
    ld      t0, QUIC_ACT_C_SOCKET(s1)
    sd      t0, C_QSOCK(s2)
2:  ld      t0, QUIC_ACT_CONN(s1)
    sub     t1, s2, s9
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_qconn_bind
    addi    a0, sp, FL
    li      t0, 152
    sd      t0, 0(a0)
    li      t0, 24
    sd      t0, 8(a0)
    ld      a2, QUIC_ACT_KEY_LEN(s1)
    sd      a2, 16(a0)
    sd      zero, 24(a0)
    sd      zero, 32(a0)
    sd      zero, 40(a0)
    sd      zero, 48(a0)
    sd      zero, 56(a0)
    sd      zero, 64(a0)
    addi    a1, s1, QUIC_ACT_KEY
    addi    a3, a0, 24
    beqz    a2, 4f
3:  lbu     t0, 0(a1)
    sb      t0, 0(a3)
    addi    a1, a1, 1
    addi    a3, a3, 1
    addi    a2, a2, -1
    bnez    a2, 3b
4:  addi    a1, sp, (FL + 152)
    call    libp2p_peer_id_proto
    lbu     a2, (FL + 159)(sp)
    addi    a2, a2, 2
    sd      a2, C_RID_LEN(s2)
    addi    a0, s2, C_RID
    addi    a1, sp, (FL + 158)
5:  lbu     t0, 0(a1)
    sb      t0, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 5b
    mv      a0, s2
    call    libp2p_conn_opened
    j       9f
8:  ld      a0, QUIC_ACT_CONN(s1)
    sd      a0, FL(sp)
    TABLE   a0, ST_QEV_OFF
    addi    a1, sp, FL
    call    libp2p_qclose
9:  LEAVE   208
END_FUNCTION libp2p_q_connected

/* libp2p_q_dial_failed(state, request, actions, now) -> status.
 * The input holds the connection tag and raw QUIC failure reason.
 * Only a dialing QUIC slot needs teardown and release. */
LOCAL_FUNCTION libp2p_q_dial_failed
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
    sd      a1, 56(sp)
    addi    a2, sp, 48
    call    libp2p_conn
    ld      a4, 48(sp)
    beq     a4, zero, 830f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a6, 8(a4)
    andi    a6, a6, 1024
    beq     a6, zero, 830f
    ld      a5, 0(a4)
    srli    a5, a5, 32
    li      t0, 1
    bne     a5, t0, 830f
    ld      a0, 56(sp)
    addi    a0, a0, 8
    addi    a1, sp, 40
    call    libp2p_qreason
    ld      a0, 16(sp)
    addi    a1, sp, 40
    ld      a2, 24(sp)
    ld      a3, 32(sp)
    call    libp2p_conn_teardown
    ld      a0, 16(sp)
    addi    a1, sp, 48
    call    libp2p_conn_free

/* Return success, including a stale handle. */
830:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_q_dial_failed

.macro EMIT_Q_CLOSED
/* libp2p_q_closed(state, handle, actions, now) -> status.
 * The caller copies the handle from the QUIC action into an input word.
 * A stale handle is harmless. A closing slot needs only its final release. */
LOCAL_FUNCTION libp2p_q_closed
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
    addi    a2, sp, 48
    call    libp2p_qconn_of
    ld      a4, 48(sp)
    beq     a4, zero, 831f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a5, 0(a4)
    srli    a5, a5, 32
    li      t0, 7
    beq     a5, t0, 830f
    li      a4, 7
    sd      a4, 40(sp)
    addi    a1, sp, 40
    ld      a2, 24(sp)
    ld      a3, 32(sp)
    call    libp2p_conn_teardown

/* Invalidate the slot even if an earlier close already drained it. */
830:
    ld      a0, 16(sp)
    addi    a1, sp, 48
    call    libp2p_conn_free

/* Return success, including a stale handle. */
831:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_q_closed
.endm
.p2align 4
.space 32

/*
 * libp2p_q_opened(action, state, actions) -> status.
 * A local request carries the live stream handle as its tag. The successful
 * lookup already checked that handle, so the abort request reuses it.
 * The binding pair and the abort request share the stream offset at byte
 * eight of the pair. Peer opens obtain the same offset from stream_new.
 */
LOCAL_FUNCTION libp2p_q_opened
    .option push
    .option norvc
    addi    sp, sp, -128
    UNWIND_ALLOC 128
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    mv      a3, a0
    mv      a0, a1
    mv      a1, a3
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    ld      a4, QUIC_ACT_STREAM(a1)
    sd      a4, 40(sp)
    ld      a3, QUIC_ACT_S_TAG(a1)
    beqz    a3, 1f
    sd      a3, 56(sp)
    addi    a1, sp, 56
    addi    a2, sp, 48
    call    libp2p_stream
    ld      a4, 48(sp)
    beqz    a4, 7f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a3, S_ID(a4)
    bnez    a3, 7f
    ld      a5, S_CONN(a4)
    li      a6, C_SIZE
    mul     a5, a5, a6
    ld      a4, ST_CONN_OFF(a0)
    add     a4, a4, a5
    add     a4, a4, a0
    ld      a5, C_FLAGS(a4)
    andi    a5, a5, CF_QUIC
    beqz    a5, 7f
    ld      a5, C_QUIC(a4)
    ld      a1, 24(sp)
    ld      a6, QUIC_ACT_S_CONN(a1)
    bne     a5, a6, 7f
    ld      a4, 40(sp)
    bnez    a4, 8f
    li      a3, LIBP2P_REASON_LIMIT
    sd      a3, 64(sp)
    addi    a1, sp, 48
    ld      a2, 32(sp)
    call    libp2p_stream_abort
    j       9f
1:
    addi    a1, a1, QUIC_ACT_S_CONN
    addi    a2, sp, 72
    call    libp2p_qconn_of
    ld      a4, 72(sp)
    beqz    a4, 7f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a5, 0(a4)
    srli    a5, a5, 32
    li      a6, PH_OPEN
    bne     a5, a6, 7f
    ld      a4, 40(sp)
    beqz    a4, 9f
    sd      a4, 80(sp)
    li      a3, 0
    sd      a3, 88(sp)
    addi    a1, sp, 72
    addi    a2, sp, 48
    call    libp2p_stream_new
    ld      a4, 48(sp)
    beqz    a4, 7f
    j       8f
7:
    ld      a4, 40(sp)
    beqz    a4, 9f
    ld      a0, 16(sp)
    ld      a4, ST_QEV_OFF(a0)
    add     a0, a0, a4
    addi    a1, sp, 40
    call    libp2p_qreset
    j       9f
8:
    ld      a0, 16(sp)
    addi    a1, sp, 40
    call    libp2p_qstream_bind
9:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 128
    UNWIND_FREE 128
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_q_opened

/* libp2p_q_data(action): bytes of an asm-quic stream go to its stream. */
LOCAL_FUNCTION libp2p_q_data
    ENTER   16
    mv      s1, a0
    ld      a0, QUIC_ACT_STREAM(s1)
    sd      a0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_qstream_of
    ld      a0, (FL + 8)(sp)
    beqz    a0, 9f
    add     a0, s9, a0
    addi    a1, s1, QUIC_ACT_S_DATA
    ld      a2, QUIC_ACT_S_COUNT(s1)
    call    libp2p_stream_data
9:  LEAVE   16
END_FUNCTION libp2p_q_data

/* libp2p_q_fin(state, actions, action) -> status.
 * Match the complete QUIC stream id before using the mapped slot.
 * Keep the local generation and slot index together for the EOF record. */
.macro EMIT_Q_FIN
LOCAL_FUNCTION libp2p_q_fin
    .option push
    .option norvc
    UNWIND_END_PROLOGUE
    ld      a2, QUIC_ACT_STREAM(a2)
    slli    a3, a2, 32
    srli    a3, a3, 32
    ld      a4, ST_STREAM_COUNT(a0)
    bgeu    a3, a4, 5f
    ld      a5, ST_QMAP_OFF(a0)
    add     a5, a0, a5
    slli    a3, a3, 2
    add     a5, a5, a3
    lwu     a3, 0(a5)
    bgeu    a3, a4, 5f
    ld      a4, ST_STREAM_OFF(a0)
    li      a5, S_SIZE
    mul     a5, a3, a5
    add     a5, a5, a4
    add     a0, a0, a5
    ld      a4, 0(a0)
    srli    a5, a4, 32
    beqz    a5, 5f
    ld      a5, S_ID(a0)
    beq     a5, a2, 6f
5:  li      a0, 0
    ret
6:  slli    a4, a4, 32
    or      t0, a4, a3
    .option pop
    ld      a3, S_FLAGS(a0)
    andi    a4, a3, SF_REMOTE_FIN
    bnez    a4, 9f
    ori     a3, a3, SF_REMOTE_FIN
    andi    a4, a3, SF_FIN_SENT
    beqz    a4, 1f
    ori     a3, a3, SF_DEAD
1:  ld      a4, S_KIND(a0)
    li      a5, SK_APP
    beq     a4, a5, 2f
    li      a5, 2
    bgeu    a4, a5, 8f
    ori     a3, a3, SF_FIN
    j       8f
2:  andi    a4, a3, SF_REPORTED
    beqz    a4, 8f
    ld      a4, LIBP2P_BL_SIZE(a1)
    ld      a5, LIBP2P_BL_OFFSET(a1)
    ld      a6, LIBP2P_BL_COUNT(a1)
    add     a5, a5, a6
    sub     a4, a4, a5
    li      a7, LIBP2P_ACT_STREAM_SIZE
    bltu    a4, a7, 7f
    add     a5, a5, a1
    addi    a6, a6, LIBP2P_ACT_STREAM_SIZE
    mv      a2, t0
    li      a4, LIBP2P_ACTION_STREAM_EOF
    sd      a6, LIBP2P_BL_COUNT(a1)
    sd      a7, LIBP2P_ACT_SIZE(a5)
    sd      a4, LIBP2P_ACT_KIND(a5)
    sd      a2, LIBP2P_ACT_STREAM(a5)
8:  sd      a3, S_FLAGS(a0)
9:  li      a0, LIBP2P_OK
    ret
7:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_q_fin
.endm
.p2align 4
.space 64

/* libp2p_q_reset(state, request, actions) -> status.
 * Reject stale mappings before enqueueing a reset and releasing the slot. */
.macro EMIT_Q_RESET
LOCAL_FUNCTION libp2p_q_reset
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a3, ST_STREAM_COUNT(a0)
    ld      a4, 184(a1)
    bgeu    a4, a3, 9f
    ld      a4, 192(a1)
    bgeu    a4, a3, 9f
    ld      a4, 200(a1)
    beqz    a4, 9f
    ld      a4, 208(a1)
    ld      a5, 176(a1)
    bne     a4, a5, 9f
    ld      a6, ST_QEV_OFF(a0)
    add     a6, a0, a6
    ld      a7, 0(a6)
    ld      t0, LIBP2P_BL_COUNT(a6)
    sub     a7, a7, t0
    li      t1, (LIBP2P_BL_FIXED + QUIC_EV_RESET_SIZE)
    bltu    a7, t1, 8f
    add     t2, a6, t0
    addi    t2, t2, LIBP2P_BL_FIXED
    addi    t0, t0, QUIC_EV_RESET_SIZE
    sd      t0, LIBP2P_BL_COUNT(a6)
    li      t3, QUIC_EV_RESET_SIZE
    sd      t3, QUIC_EV_SIZE(t2)
    li      t3, QUIC_EVENT_STREAM_RESET
    sd      t3, QUIC_EV_KIND(t2)
    sd      a5, QUIC_EV_STREAM(t2)
    sd      zero, 24(t2)
8:  call    libp2p_stream_kill
9:  li      a0, LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_q_reset
.endm
.p2align 4
.space 112

/* libp2p_q_acked(ack, state): apply acknowledged bytes to the selected stream. */
LOCAL_FUNCTION libp2p_q_acked
    ENTER   16
    mv      s1, a0
    mv      s2, a1
    ld      a0, QACK_HANDLE(s1)
    sd      a0, FL(sp)
    mv      a0, s2
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_qstream_of
    ld      a0, (FL + 8)(sp)
    beqz    a0, 9f
    add     a0, s2, a0
    ld      t0, S_QFLIGHT(a0)
    ld      t1, QACK_COUNT(s1)
    sltu    t2, t0, t1
    sub     t0, t0, t1
    addi    t2, t2, -1
    and     t0, t0, t2
    sd      t0, S_QFLIGHT(a0)
9:  li      a0, 0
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
 * s1 connection handle, s2 stream, s3 event, s4 fullOut, s5 flags, s6 ID, s7 bytes.
 */
.macro EMIT_QUIC_STREAM
LOCAL_FUNCTION libp2p_quic_emit
    ENTER   32
    mv      s9, a0
    mv      s4, a2
    ld      s1, 0(a1)
    ld      s2, 8(a1)
    add     s2, s9, s2
    ld      s5, S_FLAGS(s2)
    ld      s6, S_ID(s2)
    andi    t0, s5, SF_RST
    beqz    t0, 1f
    beqz    s6, 11f                         # asm-quic never had it
    sd      s6, FL(sp)
    TABLE   a0, ST_QEV_OFF
    addi    a1, sp, FL
    call    libp2p_qreset
    bnez    a0, 80f
11: ori     s5, s5, SF_DEAD
    j       90f
1:  andi    t0, s5, SF_SYN
    beqz    t0, 2f
    li      a0, QUIC_EVENT_OPEN_STREAM
    li      a1, QUIC_EV_OPEN_SIZE
    QEVENT  FL
    beqz    a0, 80f
    mv      s3, a0
    sd      s1, QUIC_EV_CONN(s3)
    STREAM_HANDLE s2, s3, QUIC_EV_OPEN_TAG, 112
    andi    s5, s5, ~SF_SYN
2:  beqz    s6, 90f                         # waiting for STREAM_OPENED
3:  ld      t0, S_Q_HEAD(s2)                # data, within the window
    li      t1, NONE
    beq     t0, t1, 4f
    CFG     t1, LIBP2P_CFG_QUIC_WINDOW
    ld      t2, S_QFLIGHT(s2)
    bgeu    t2, t1, 90f
    sub     s7, t1, t2
    addi    t0, t0, -HB_HEADER
    add     t0, s9, t0
    ld      t1, CH_LEN(t0)
    ld      t2, CH_DONE(t0)
    sub     t1, t1, t2
    bgeu    t1, s7, 31f
    mv      s7, t1
31: li      t1, LIBP2P_QUIC_WRITE
    bgeu    t1, s7, 32f
    mv      s7, t1
32: TABLE   a0, ST_QEV_OFF
    addi    a1, sp, FL
    call    libp2p_qroom
    ld      a0, FL(sp)
    li      t0, (QUIC_EV_WRITE_DATA + 8)
    bgeu    t0, a0, 80f
    sub     a0, a0, t0
    bgeu    a0, s7, 33f
    mv      s7, a0
33: addi    a1, s7, (QUIC_EV_WRITE_DATA + 7)
    andi    a1, a1, -8
    li      a0, QUIC_EVENT_STREAM_WRITE
    QEVENT  FL
    beqz    a0, 80f
    mv      s3, a0
    sd      s6, QUIC_EV_STREAM(s3)
    sd      s7, QUIC_EV_WRITE_COUNT(s3)
    mv      a0, s2
    addi    a1, s3, QUIC_EV_WRITE_DATA
    mv      a2, s7
    TAKE_CHUNK 112
    ld      t0, S_QFLIGHT(s2)
    add     t0, t0, s7
    sd      t0, S_QFLIGHT(s2)
    j       3b
4:  andi    t0, s5, SF_FIN                  # FIN after the queue
    beqz    t0, 5f
    andi    t0, s5, SF_FIN_SENT
    bnez    t0, 5f
    li      a0, QUIC_EVENT_STREAM_CLOSE
    li      a1, QUIC_EV_STREAM_SIZE
    QEVENT  FL
    beqz    a0, 80f
    sd      s6, QUIC_EV_STREAM(a0)
    ori     s5, s5, SF_FIN_SENT
5:  andi    t0, s5, (SF_FIN_SENT | SF_REMOTE_FIN)
    li      t1, (SF_FIN_SENT | SF_REMOTE_FIN)
    bne     t0, t1, 90f
    ori     s5, s5, SF_DEAD
90: li      t0, 0
    j       99f
80: li      t0, 1
99: sd      s5, S_FLAGS(s2)
    sd      t0, 0(s4)
    li      a0, 0
    LEAVE   32
END_FUNCTION libp2p_quic_emit
.endm
.p2align 4
.space 480

/*
 * libp2p_quic_gather() -> 0, or 1 when the event list is full: the events
 * of each QUIC connection for asm-quic: DIAL for a new dial, CLOSE for a
 * connection that ends, then the events of each stream of an open one;
 * dead streams are freed.
 * s1 conn, s2 connections left, s3 stream index, s4 stream, s5 result, s6 event.
 */
.macro EMIT_QUIC_GATHER
LOCAL_FUNCTION libp2p_quic_gather
    ENTER   192
    TABLE   s1, ST_CONN_OFF
    ld      s2, ST_CONN_COUNT(s9)
1:  beqz    s2, 8f
    lwu     t0, C_PHASE(s1)
    beqz    t0, 5f
    ld      t0, C_FLAGS(s1)
    andi    t1, t0, CF_QUIC
    beqz    t1, 5f
    li      t1, CF_QDIAL
    and     t1, t0, t1
    beqz    t1, 2f
    li      a0, QUIC_EVENT_DIAL
    li      a1, QUIC_EV_DIAL_SIZE
    QEVENT  FL
    beqz    a0, 7f
    mv      s6, a0
    CONN_HANDLE s1, s6, QUIC_EV_TAG, 144
    ld      t0, C_QSOCK(s1)
    sd      t0, QUIC_EV_DIAL_SOCKET(s6)
    addi    a0, s6, QUIC_EV_DIAL_ADDR
    addi    a1, s1, C_ADDR
    li      a2, LIBP2P_ADDR_SIZE
    COPY_PACKED (FL + 32)
    addi    a0, s6, QUIC_EV_PEER
    li      a1, QUIC_PEER_MAX
    li      t0, QUIC_EV_DIAL_SIZE
    ZERO_RANGE (FL + 32), s6, t0
    ld      a2, C_EXP_ID_LEN(s1)
    sd      a2, QUIC_EV_PEER_LEN(s6)
    addi    a0, s6, QUIC_EV_PEER
    addi    a1, s1, C_EXP_ID
    COPY_PACKED (FL + 32)
    ld      t0, C_FLAGS(s1)
    li      t1, ~CF_QDIAL
    and     t0, t0, t1
    sd      t0, C_FLAGS(s1)
2:  ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_NEED_CLOSE
    beqz    t0, 3f
    ld      a0, C_QUIC(s1)
    beqz    a0, 3f
    sd      a0, FL(sp)
    TABLE   a0, ST_QEV_OFF
    addi    a1, sp, FL
    call    libp2p_qclose
    bnez    a0, 7f
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~CF_NEED_CLOSE
    sd      t0, C_FLAGS(s1)
3:  lwu     t0, C_PHASE(s1)
    li      t1, PH_OPEN
    bne     t0, t1, 5f
    ld      s3, C_STREAM_HEAD(s1)
4:  li      t0, NONE
    beq     s3, t0, 5f
    mv      a0, s3
    STREAM_AT FL
    mv      s4, a0
    ld      s3, S_NEXT(s4)
    /* STREAM_AT left the state-relative stream offset in the second word. */
    ld      t0, C_QUIC(s1)
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 16)
    call    libp2p_quic_emit
    ld      s5, (FL + 16)(sp)
    ld      t0, S_FLAGS(s4)
    andi    t0, t0, SF_DEAD
    beqz    t0, 41f
    mv      a0, s4
    RELEASE_STREAM 112
41: bnez    s5, 7f
    j       4b
5:  li      t0, C_SIZE
    add     s1, s1, t0
    addi    s2, s2, -1
    j       1b
7:  li      a0, 1
    j       9f
8:  li      a0, 0
9:  LEAVE   192
END_FUNCTION libp2p_quic_gather
.endm
.p2align 4
EMIT_QUIC_ACTION
.purgem EMIT_QUIC_ACTION
.p2align 4

/*
 * libp2p_quic_pump(): runs asm-quic for the step. Each round hands on the
 * actions of the last quic_step, writes the events of the connections and
 * streams, and runs quic_step when it has events or a deadline is due; at
 * most 16 rounds. Then the next step is due at the deadline of asm-quic,
 * rounded up to a millisecond, or now while events or actions wait.
 * s1 rounds left, s2 the event list.
 */
LOCAL_FUNCTION libp2p_quic_pump
    ENTER   16
    ld      s2, ST_QEV_OFF(s9)
    add     s2, s9, s2
    li      s1, 16
1:  call    libp2p_quic_actions
    beqz    a0, 9f                          # the action room ran out: the rest waits
    call    libp2p_quic_gather
    ld      t0, LIBP2P_BL_COUNT(s2)
    bnez    t0, 2f
    LDSC    t0, (SC_QTICK + QUIC_TICK_NOW)
    ld      t1, ST_QUIC_WAKE(s9)
    bltu    t0, t1, 7f                      # nothing to do or due
2:  beqz    s1, 6f
    addi    s1, s1, -1
    ld      a0, ST_QUIC_OFF(s9)
    add     a0, s9, a0
    SCR     a1, SC_QTICK
    mv      a2, s2
    SCR     a3, SC_QSCRATCH
    li      t0, QUIC_SCRATCH_SIZE
    sd      t0, 0(a3)
    ld      a4, ST_QACT_OFF(s9)
    add     a4, s9, a4
    li      t0, (LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS)
    sd      t0, LIBP2P_BL_SIZE(a4)
    SCR     a5, SC_QRESULT
    sd      zero, 0(a5)
    CALL_GLOBAL quic_step
    sd      zero, ST_QACT_DONE(s9)
    mv      a0, s2
    SCR     a1, SC_QRESULT
    call    libp2p_qev_drop
    j       1b
6:  WAKE_AT_FIELD s10, SC_NOW                 # rounds used up
7:  ld      t0, LIBP2P_BL_COUNT(s2)
    beqz    t0, 71f
    WAKE_AT_FIELD s10, SC_NOW
    j       9f
71: ld      t0, ST_QUIC_WAKE(s9)
    addi    t0, t0, 999
    li      t1, 1000
    divu    a0, t0, t1
    WAKE_AT 112
9:  LEAVE   16
END_FUNCTION libp2p_quic_pump
