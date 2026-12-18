/*
 * Streams of the RISC-V core: stream slots and queues, multistream-select
 * on each stream, and the stream events of the application. Included by
 * libp2p.s.
 */

/* ---------------------------------------------------------------- Stream slots */

/* Invert the stream table geometry using the stream stride's modular reciprocal. */
LOCAL_FUNCTION libp2p_stream_index
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a0, ST_STREAM_OFF(a0)
    sub     a0, a1, a0
    li      a3, HANDLE_STREAM_SCALE
    mul     a0, a0, a3
    slli    a0, a0, 27
    srli    a0, a0, 32
    sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_stream_index

/* Translate the existing caller's native address at the portable boundary. */
.macro STREAM_INDEX slot
    sub     a0, a0, s9
    sd      a0, \slot(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_stream_index
    ld      a0, (\slot + 8)(sp)
.endm

/* Resolve a well-formed stream index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_stream_at
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a0, ST_STREAM_OFF(a0)
    li      a3, S_SIZE
    mul     a1, a1, a3
    add     a0, a0, a1
    sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_stream_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro STREAM_AT slot
    sd      a0, \slot(sp)
    sd      a3, (\slot + 16)(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_stream_at
    ld      a0, (\slot + 8)(sp)
    ld      a3, (\slot + 16)(sp)
    add     a0, s9, a0
.endm

/* Resolve an initialized stream's owning connection to a State-relative offset. */
LOCAL_FUNCTION libp2p_stream_conn
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    add     a1, a1, a0
    ld      a1, S_CONN(a1)
    ld      a0, ST_CONN_OFF(a0)
    li      a3, C_SIZE
    mul     a1, a1, a3
    add     a1, a1, a0
    sd      a1, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_stream_conn

/* Marshal relative positions in the caller's aligned frame. */
.macro STREAM_CONNECTION slot
    sub     a0, a0, s9
    sd      a0, \slot(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_stream_conn
    ld      a0, (\slot + 8)(sp)
    add     a0, s9, a0
.endm

/* Pack the handle for an existing State-relative stream record. */
LOCAL_FUNCTION libp2p_stream_handle
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      t0, 0(sp)
    ld      t0, ST_STREAM_OFF(a0)
    sd      t0, 8(sp)
    # Materialize the positive scale in four instructions.
    lui     t0, (HANDLE_STREAM_SCALE + 0x800) >> 24
    addi    t0, t0, ((HANDLE_STREAM_SCALE + 0x800) >> 12) & 0xfff
    slli    t0, t0, 12
    addi    t0, t0, (HANDLE_STREAM_SCALE & 0xfff) - 0x1000
    sd      t0, 16(sp)
    mv      a1, sp
    call    libp2p_handle
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_handle

/* The caller reserves its aligned relative-offset input in its frame. */
.macro STREAM_HANDLE slot, output, field, off
    sub     t0, \slot, s9
    sd      t0, \off(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 8)
    call    libp2p_stream_handle
    ld      t0, (\off + 8)(sp)
    sd      t0, \field(\output)
.endm

/* Build an abort request from the stream's offset, handle and reason. */
.macro ABORT_STREAM slot, reason
    sub     t0, \slot, s9
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_stream_handle
    li      t0, \reason
    sd      t0, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_stream_abort
.endm

/*
 * libp2p_stream_new(state, request, out) takes a connection offset, mux ID
 * and local bit. The output is a state-relative stream offset, or zero.
 * For a full connection (256 streams), expose an empty table to AllocSlot.
 */
.macro STREAM_NEW
    sub     a0, a0, s9
    sd      a0, 112(sp)
    sd      a1, 120(sp)
    sd      a2, 128(sp)
    mv      a0, s9
    addi    a1, sp, 112
    addi    a2, sp, 136
    call    libp2p_stream_new
    ld      a0, 136(sp)
    beqz    a0, 9043f
    add     a0, s9, a0
9043:
.endm

.p2align 4
.space 272

/* Supply state-relative links and snapshots before freeing owned blocks.
 * A zero successor link or peer row suppresses that update. */
.macro PACK_STREAM off
    addi    a1, sp, \off
    sub     t0, a0, s9
    sd      t0, 0(a1)
    ld      t1, S_RPC_BUF(a0)
    sd      t1, 8(a1)
    ld      t1, S_PROPOSALS(a0)
    sd      t1, 16(a1)
    ld      t2, ST_STREAM_OFF(s9)
    sub     t0, t0, t2
    li      t1, HANDLE_STREAM_SCALE
    mul     t0, t0, t1
    slli    t0, t0, 27
    srli    t0, t0, 32
    sd      t0, 24(a1)
    ld      t0, S_CONN(a0)
    li      t1, C_SIZE
    mul     t0, t0, t1
    ld      t1, ST_CONN_OFF(s9)
    add     t0, t0, t1
    sd      t0, 32(a1)
    add     t1, s9, t0
    ld      a2, C_STREAMS(t1)
    sd      a2, 112(a1)
    ld      a2, C_CURSOR(t1)
    sd      a2, 120(a1)
    ld      a2, C_MX_STREAM(t1)
    sd      a2, 128(a1)
    addi    t0, t0, C_STREAM_HEAD
    li      a2, NONE
    li      a3, S_SIZE
    ld      t1, S_PREV(a0)
    sd      t1, 104(a1)
    beq     t1, a2, 82f
    mul     t0, t1, a3
    add     t0, t0, t2
    addi    t0, t0, S_NEXT
82: sd      t0, 40(a1)
    li      t0, 0
    ld      t1, S_NEXT(a0)
    sd      t1, 96(a1)
    beq     t1, a2, 83f
    mul     t0, t1, a3
    add     t0, t0, t2
    addi    t0, t0, S_PREV
83: sd      t0, 48(a1)
    sd      zero, 56(a1)
    ld      t0, S_FLAGS(a0)
    sd      t0, 64(a1)
    ld      t0, S_Q_TAIL(a0)
    sd      t0, 72(a1)
    ld      t0, S_Q_BYTES(a0)
    sd      t0, 80(a1)
    lwu     t0, S_GEN(a0)
    sd      t0, 88(a1)
    ld      t0, S_KIND(a0)
    addi    t0, t0, -SK_GOSSIP_IN
    li      t1, SK_GOSSIP_OUT - SK_GOSSIP_IN
    bltu    t1, t0, 84f
    ld      t0, S_PEER(a0)
    beq     t0, a2, 84f
    li      t1, P_SIZE
    mul     t0, t0, t1
    ld      t1, ST_PEER_OFF(s9)
    add     t0, t0, t1
    sd      t0, 56(a1)
    add     t0, s9, t0
    ld      t1, P_GS_OUT(t0)
    sd      t1, 136(a1)
    ld      t1, P_GS_IN(t0)
    sd      t1, 144(a1)
    ld      t1, P_FLAGS(t0)
    sd      t1, 152(a1)
84: mv      a0, s9
.endm

.macro RELEASE_STREAM off
    PACK_STREAM \off
    call    libp2p_stream_free
.endm

.macro PACK_KILL
    PACK_STREAM 112
    ld      t0, 88(a1)
    ld      t1, 24(a1)
    slli    t0, t0, 32
    or      t0, t0, t1
    sd      t0, 160(a1)
    li      t0, LIBP2P_REASON_CLOSED
    sd      t0, 168(a1)
.endm

.macro KILL_STREAM
    PACK_KILL
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_stream_kill
.endm

/* libp2p_stream_free(state, request) -> status. Release the queue and the
 * two optional allocations. Restore inactive slot data before unlinking. */
.macro EMIT_STREAM_FREE
LOCAL_FUNCTION libp2p_stream_free
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    call    libp2p_stream_reset
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    addi    a1, a1, 8
    call    libp2p_heap_free
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    addi    a1, a1, 16
    call    libp2p_heap_free
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a2, 0(a1)
    add     a2, a0, a2
    ld      a3, 64(a1)
    sd      a3, S_FLAGS(a2)
    ld      a3, 72(a1)
    sd      a3, S_Q_TAIL(a2)
    ld      a3, 80(a1)
    sd      a3, S_Q_BYTES(a2)
    ld      a3, 88(a1)
    sd      a3, 0(a2)
    ld      a2, 40(a1)
    add     a2, a0, a2
    ld      a3, 96(a1)
    sd      a3, 0(a2)
    ld      a2, 48(a1)
    beqz    a2, 1f
    add     a2, a0, a2
    ld      a3, 104(a1)
    sd      a3, 0(a2)
1:  ld      a2, 32(a1)
    add     a2, a0, a2
    ld      a3, 112(a1)
    addi    a3, a3, -1
    sd      a3, C_STREAMS(a2)
    ld      a4, 24(a1)
    ld      a3, 120(a1)
    xor     a5, a3, a4
    seqz    a5, a5
    neg     a5, a5
    or      a3, a3, a5
    sd      a3, C_CURSOR(a2)
    ld      a3, 128(a1)
    xor     a5, a3, a4
    seqz    a5, a5
    neg     a5, a5
    or      a3, a3, a5
    sd      a3, C_MX_STREAM(a2)
    ld      a2, 56(a1)
    beqz    a2, 2f
    add     a2, a0, a2
    ld      a3, 136(a1)
    xor     a5, a3, a4
    seqz    a5, a5
    neg     a5, a5
    or      a3, a3, a5
    sd      a3, P_GS_OUT(a2)
    ld      a3, 152(a1)
    andi    a5, a5, (PF_GOSSIP | PF_HELLO | PF_IDONTWANT)
    not     a5, a5
    and     a3, a3, a5
    sd      a3, P_FLAGS(a2)
    ld      a3, 144(a1)
    xor     a5, a3, a4
    seqz    a5, a5
    neg     a5, a5
    or      a3, a3, a5
    sd      a3, P_GS_IN(a2)
2:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_free
.endm

/* libp2p_stream_kill(state, request, actions) -> status.
 * Append a reset unless both directions finished, or a failed open for
 * a local application negotiation. Release the stream on every path. */
.macro EMIT_STREAM_KILL
LOCAL_FUNCTION libp2p_stream_kill
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    add     a3, a0, a3
    ld      a4, S_FLAGS(a3)
    ld      a5, S_KIND(a3)
    ld      a6, LIBP2P_BL_SIZE(a2)
    ld      a7, LIBP2P_BL_OFFSET(a2)
    ld      t0, LIBP2P_BL_COUNT(a2)
    add     a7, a7, t0
    sub     a6, a6, a7
    add     a7, a2, a7
    li      t1, SK_APP
    bne     a5, t1, 1f
    andi    t2, a4, SF_REPORTED
    beqz    t2, 9f
    andi    t2, a4, (SF_FIN_SENT | SF_REMOTE_FIN)
    li      t3, (SF_FIN_SENT | SF_REMOTE_FIN)
    beq     t2, t3, 9f
    li      t1, LIBP2P_ACT_STREAM_SIZE
    bltu    a6, t1, 9f
    ld      t2, 160(a1)
    li      t3, LIBP2P_ACTION_STREAM_RESET
    j       2f
1:  bnez    a5, 9f
    andi    t2, a4, SF_LOCAL
    beqz    t2, 9f
    ld      a5, S_TARGET(a3)
    bne     a5, t1, 9f
    li      t1, LIBP2P_ACT_FAILED_SIZE
    bltu    a6, t1, 9f
    ld      t2, S_TAG(a3)
    ld      t3, 168(a1)
    sd      t3, LIBP2P_ACT_REASON(a7)
    li      t3, LIBP2P_ACTION_STREAM_FAILED
2:  add     t0, t0, t1
    sd      t0, LIBP2P_BL_COUNT(a2)
    sd      t1, LIBP2P_ACT_SIZE(a7)
    sd      t3, LIBP2P_ACT_KIND(a7)
    sd      t2, LIBP2P_ACT_STREAM(a7)
9:  call    libp2p_stream_free
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_kill
.endm
.p2align 4
.space 592

/* libp2p_stream_failed(actions, request) -> status: STREAM_FAILED with the tag of an outbound application stream. */
LOCAL_FUNCTION libp2p_stream_failed
    UNWIND_END_PROLOGUE
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    li      a5, LIBP2P_ACT_FAILED_SIZE
    ld      a6, 0(a1)
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    ld      a2, 8(a1)
    ld      a1, 16(a1)
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, LIBP2P_ACT_SIZE(a3)
    sd      a6, LIBP2P_ACT_KIND(a3)
    sd      a2, LIBP2P_ACT_TAG(a3)
    sd      a1, LIBP2P_ACT_REASON(a3)
    li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_stream_failed

/* libp2p_stream_queue(state, request, source) appends one chunk.
 * Request words are the initially zero result, byte count and stream offset. */
.macro EMIT_STREAM_QUEUE
LOCAL_FUNCTION libp2p_stream_queue
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    ld      t0, 8(a1)
    beqz    t0, 7f
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    call    libp2p_gs_alloc
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      a3, 0(a1)
    beqz    a3, 8f
    ld      a4, 16(a1)
    add     a4, a0, a4
    ld      a5, 8(a1)
    ld      a6, S_Q_TAIL(a4)
    ld      a7, S_Q_BYTES(a4)
    li      t0, NONE
    bne     a6, t0, 1f
    sd      a3, S_Q_HEAD(a4)
    j       2f
1:  add     a6, a0, a6
    sd      a3, 0(a6)
2:  sd      a3, S_Q_TAIL(a4)
    add     a7, a7, a5
    sd      a7, S_Q_BYTES(a4)
    add     a3, a0, a3
    addi    a3, a3, (CH_DATA - HB_HEADER)
3:  lbu     a4, 0(a2)
    sb      a4, 0(a3)
    addi    a2, a2, 1
    addi    a3, a3, 1
    addi    a5, a5, -1
    bnez    a5, 3b
7:  li      a0, 0
    j       9f
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_queue
.endm
.p2align 4
.macro STREAM_MS_OUT slot
    sub     t0, a0, s9
    sd      t0, \slot(sp)
    sd      a2, (\slot+8)(sp)
    mv      a2, a1
    mv      a0, s9
    addi    a1, sp, \slot
    call    libp2p_stream_ms_out
.endm

/* libp2p_stream_propose(state, request) queues the current outbound proposal. */
LOCAL_FUNCTION libp2p_stream_propose
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      a0, 16(sp)
    sd      t0, 24(sp)
    add     t1, a0, t0
    ld      t2, S_PROPOSALS(t1)
    bnez    t2, 1f
    addi    a1, t1, S_PROP_INDEX
    addi    a0, a0, ST_CONFIG
    addi    a2, sp, 40
    call    libp2p_gs_proposal
    ld      a0, 16(sp)
    li      t0, 15
    sd      t0, 32(sp)
    addi    a1, sp, 24
    addi    a2, sp, 40
    call    libp2p_stream_ms_out
    j       9f
1:  ld      t3, S_PROP_INDEX(t1)
    li      t4, LIBP2P_PROTO_SIZE
    mul     t3, t3, t4
    add     t2, t2, t3
    sd      t2, 32(sp)
    addi    a1, sp, 24
    call    libp2p_stream_ms_proto
9:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_propose

.space 144

/* libp2p_stream_ms_out(state, request, source) queues the framed message.
 * The private request contains a stream offset and a byte count. */
LOCAL_FUNCTION libp2p_stream_ms_out
    .option push
    .option norvc
    addi    sp, sp, -192
    UNWIND_ALLOC 192
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      a0, 16(sp)
    sd      t0, 24(sp)
    ld      t0, 8(a1)
    sd      t0, 32(sp)
    sd      zero, 40(sp)
    mv      a1, a2
    addi    a0, sp, 32
    addi    a2, sp, 48
    call    libp2p_ms_put
    ld      a0, 16(sp)
    ld      t0, 24(sp)
    ld      t1, 48(sp)
    sd      zero, 32(sp)
    sd      t1, 40(sp)
    sd      t0, 48(sp)
    addi    a1, sp, 32
    addi    a2, sp, 56
    call    libp2p_stream_queue
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 192
    UNWIND_FREE 192
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_ms_out
.p2align 4

/* libp2p_stream_ms_proto(state, request) queues a protocol ID and LF.
 * Request contains the stream and protocol entry offsets into state. */
LOCAL_FUNCTION libp2p_stream_ms_proto
    .option push
    .option norvc
    addi    sp, sp, -192
    UNWIND_ALLOC 192
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      a0, 16(sp)
    sd      t0, 24(sp)
    ld      a1, 8(a1)
    add     a1, a0, a1
    ld      t0, LIBP2P_PROTO_LEN(a1)
    sd      t0, 32(sp)
    sd      zero, 40(sp)
    addi    a1, a1, LIBP2P_PROTO_BYTES
    addi    a0, sp, 32
    addi    a2, sp, 48
    call    libp2p_ms_put_proto
    ld      a0, 16(sp)
    ld      t0, 24(sp)
    ld      t1, 48(sp)
    sd      zero, 32(sp)
    sd      t1, 40(sp)
    sd      t0, 48(sp)
    addi    a1, sp, 32
    addi    a2, sp, 56
    call    libp2p_stream_queue
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 192
    UNWIND_FREE 192
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_ms_proto

.p2align 4
.space 224

/*
 * libp2p_gs_proposal(config, index, output) -> status.
 * The validated flags count newer proposals. Saturated subtraction chooses
 * the literal index, and the output contains 15 message bytes plus zero padding.
 */
LOCAL_FUNCTION libp2p_gs_proposal
    UNWIND_END_PROLOGUE
    ld      t0, LIBP2P_CFG_GOSSIPSUB_V12(a0)
    ld      t1, LIBP2P_CFG_GOSSIPSUB_V13(a0)
    ld      t2, 0(a1)
    add     t0, t0, t1
    sltu    t1, t0, t2
    addi    t1, t1, -1
    sub     t0, t0, t2
    and     t0, t0, t1
    slli    t0, t0, 4
    lla     t1, .Lgs_proposal_literals
    add     t1, t1, t0
    ld      t2, 0(t1)
    ld      t3, 8(t1)
    sd      t2, 0(a2)
    sd      t3, 8(a2)
    li      a0, 0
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
    mv      a3, a0
    ld      a5, 0(a1)
    ld      a6, 8(a1)
    sub     a5, a5, a6
    addi    a5, a5, -1
    add     a6, a1, a6
    addi    a6, a6, 16
    li      a7, 1
    ld      t0, LIBP2P_PROTO_LEN(a3)
    bne     t0, a5, 8f
    li      t1, 0
2:  beq     t1, a5, 9f
    add     t2, a6, t1
    add     t3, a3, t1
    lbu     t2, 0(t2)
    lbu     t3, LIBP2P_PROTO_BYTES(t3)
    bne     t2, t3, 8f
    addi    t1, t1, 1
    j       2b
8:  li      a7, 0
9:  sd      a7, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_stream_is_proposal

/* libp2p_stream_find_proto(state, message, result) -> status.
 * Search configured IDs in order. Skip the length prefix and final newline. */
LOCAL_FUNCTION libp2p_stream_find_proto
    UNWIND_END_PROLOGUE
    ld      a3, ST_PROTO_OFF(a0)
    add     a3, a0, a3
    ld      a4, ST_PROTO_COUNT(a0)
    ld      a5, 0(a1)
    ld      a6, 8(a1)
    sub     a5, a5, a6
    addi    a5, a5, -1
    add     a6, a1, a6
    addi    a6, a6, 16
    li      a7, 0
1:  beq     a7, a4, 8f
    ld      t0, LIBP2P_PROTO_LEN(a3)
    bne     t0, a5, 3f
    li      t1, 0
2:  beq     t1, a5, 9f
    add     t2, a6, t1
    add     t3, a3, t1
    lbu     t2, 0(t2)
    lbu     t3, LIBP2P_PROTO_BYTES(t3)
    bne     t2, t3, 3f
    addi    t1, t1, 1
    j       2b
3:  addi    a3, a3, LIBP2P_PROTO_SIZE
    addi    a7, a7, 1
    j       1b
8:  li      a7, NONE
9:  sd      a7, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_stream_find_proto
.p2align 4
.space 112

/* Retain downstream placement for the reviewed stream call sites. */
.p2align 4
.space 80

/* ---------------------------------------------------------------- Stream input */

/*
 * libp2p_stream_data(stream, p, n): bytes of the stream from the muxer:
 * multistream messages while it negotiates, then the bytes of its kind:
 * STREAM_DATA for the application, RPCs for gossipsub.
 */
.macro EMIT_STREAM_DATA
LOCAL_FUNCTION libp2p_stream_data
    ENTER   160
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
1:  beqz    s3, 9f
    lwu     t0, S_USED(s1)
    beqz    t0, 9f
    ld      t0, S_FLAGS(s1)
    andi    t0, t0, (SF_RST | SF_DEAD)
    bnez    t0, 9f
    ld      t0, S_KIND(s1)
    li      t1, SK_NEGOTIATING
    bne     t0, t1, 2f
    addi    a0, s1, S_MS_STATE
    addi    a2, sp, 112
    li      t0, S_MS_CAP
    sd      t0, 0(a2)
    andi    t0, s2, 7
    sd      t0, 8(a2)
    sd      s3, 16(a2)
    andi    a1, s2, -8
    call    libp2p_ms_take
    ld      a0, 136(sp)
    ld      a1, 144(sp)
    add     s2, s2, a0
    sub     s3, s3, a0
    li      t0, 2
    beq     a1, t0, 8f
    beqz    a1, 9f
    mv      a0, s1
    call    libp2p_stream_ms
    j       1b
2:  li      t1, SK_APP
    bne     t0, t1, 3f
    addi    a1, s3, (LIBP2P_ACT_SD_DATA + 7)
    andi    a1, a1, -8
    li      a0, LIBP2P_ACTION_STREAM_DATA
    APPEND_ACTION 112
    beqz    a0, 9f
    mv      s4, a0
    STREAM_HANDLE s1, s4, LIBP2P_ACT_STREAM, 112
    sd      s3, LIBP2P_ACT_SD_COUNT(s4)
    addi    a0, s4, LIBP2P_ACT_SD_DATA
    mv      a1, s2
    mv      a2, s3
    COPY_PACKED FL
    j       9f
3:  li      t1, SK_GOSSIP_IN
    bne     t0, t1, 9f
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    call    libp2p_gossip_rx
    j       9f
8:  ABORT_STREAM s1, LIBP2P_REASON_PROTOCOL
9:  LEAVE   160
END_FUNCTION libp2p_stream_data
.endm
.p2align 4
/* libp2p_on_stream_reset(state, event) -> status.
 * Ignore stale and hidden streams. Hand off the offset of a reported
 * application stream through a stack word. */
LOCAL_FUNCTION libp2p_on_stream_reset
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a4, LIBP2P_EV_STREAM(a1)
    slli    a5, a4, 32
    srli    a5, a5, 32
    ld      a6, ST_STREAM_COUNT(a0)
    bgeu    a5, a6, 9f
    li      a6, S_SIZE
    mul     a5, a5, a6
    ld      a6, ST_STREAM_OFF(a0)
    add     a5, a5, a6
    add     t2, a0, a5
    ld      t3, 0(t2)
    slli    t0, t3, 32
    srli    t0, t0, 32
    srli    a4, a4, 32
    bne     t0, a4, 9f
    srli    t3, t3, 32
    beqz    t3, 9f
    ld      t3, S_KIND(t2)
    li      t4, SK_APP
    bne     t3, t4, 9f
    ld      t3, S_FLAGS(t2)
    andi    t4, t3, SF_REPORTED
    beqz    t4, 9f
    sd      a5, 8(sp)
    addi    a1, sp, 8
    call    libp2p_stream_reset
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_stream_reset
.p2align 4
.space 64

/* libp2p_stream_abort(state, request, actions) -> status.
 * Emit a reset or a failed open if the corresponding action fits.
 * The first request word is also the input to stream_reset. */
LOCAL_FUNCTION libp2p_stream_abort
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    add     a3, a0, a3
    ld      a4, S_FLAGS(a3)
    ld      a5, S_KIND(a3)
    ld      a6, LIBP2P_BL_SIZE(a2)
    ld      a7, LIBP2P_BL_OFFSET(a2)
    ld      t0, LIBP2P_BL_COUNT(a2)
    add     a7, a7, t0
    sub     a6, a6, a7
    add     a7, a2, a7
    li      t1, SK_APP
    bne     a5, t1, 1f
    andi    t2, a4, SF_REPORTED
    beqz    t2, 9f
    li      t1, LIBP2P_ACT_STREAM_SIZE
    bltu    a6, t1, 9f
    ld      t2, 8(a1)
    li      t3, LIBP2P_ACTION_STREAM_RESET
    j       2f
1:  bnez    a5, 9f
    andi    t2, a4, SF_LOCAL
    beqz    t2, 9f
    ld      a5, S_TARGET(a3)
    bne     a5, t1, 9f
    li      t1, LIBP2P_ACT_FAILED_SIZE
    bltu    a6, t1, 9f
    ld      t2, S_TAG(a3)
    ld      t3, 16(a1)
    sd      t3, LIBP2P_ACT_REASON(a7)
    li      t3, LIBP2P_ACTION_STREAM_FAILED
2:  add     t0, t0, t1
    sd      t0, LIBP2P_BL_COUNT(a2)
    sd      t1, LIBP2P_ACT_SIZE(a7)
    sd      t3, LIBP2P_ACT_KIND(a7)
    sd      t2, LIBP2P_ACT_STREAM(a7)
9:  call    libp2p_stream_reset
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_abort

/* libp2p_stream_reset(state, request) -> status. The request holds the
 * state-relative stream offset. Detach chunks before releasing them. */
LOCAL_FUNCTION libp2p_stream_reset
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    ld      a2, 0(a1)
    add     a2, a0, a2
    sd      a2, 24(sp)
1:  ld      t0, S_Q_HEAD(a2)
    li      t1, NONE
    beq     t0, t1, 2f
    add     t1, a0, t0
    ld      t2, (CH_NEXT - HB_HEADER)(t1)
    sd      t2, S_Q_HEAD(a2)
    sd      t0, 16(sp)
    addi    a1, sp, 16
    call    libp2p_heap_free
    ld      a0, 8(sp)
    ld      a2, 24(sp)
    j       1b
2:  sd      t0, S_Q_TAIL(a2)
    sd      zero, S_Q_BYTES(a2)
    ld      t0, S_FLAGS(a2)
    ori     t0, t0, SF_RST
    andi    t0, t0, ~SF_REPORTED
    sd      t0, S_FLAGS(a2)
    li      a0, LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_reset

/*
 * libp2p_stream_ms(stream): one multistream message of a stream. The header
 * comes first (a remote stream answers it with ours). Our stream then reads
 * the answer to its proposal: the same protocol selects it, na moves to the
 * next proposal or fails. A remote stream answers proposals: gossipsub or
 * an application protocol is selected, anything else gets na.
 * s1 stream, s2 flags.
 */
LOCAL_FUNCTION libp2p_stream_ms
    ENTER   192
    mv      s1, a0
    ld      s2, S_FLAGS(s1)
    andi    t0, s2, SF_GOT_HEADER
    bnez    t0, 2f
    addi    a0, s1, S_MS_STATE
    lla     a1, 430b
    li      t0, MS_HEADER_LEN
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 80f
    ori     s2, s2, SF_GOT_HEADER
    sd      s2, S_FLAGS(s1)
    andi    t0, s2, SF_LOCAL
    bnez    t0, 70f
    mv      a0, s1
    lla     a1, 430b
    li      a2, MS_HEADER_LEN
    STREAM_MS_OUT 112
    j       70f
2:  andi    t0, s2, SF_LOCAL
    beqz    t0, 40f
    /* Select the current ID. The compact record omits the framing newline from its length. */
    ld      t0, S_PROPOSALS(s1)
    bnez    t0, 21f
    addi    a0, s9, ST_CONFIG
    addi    a1, s1, S_PROP_INDEX
    addi    a2, sp, 120
    call    libp2p_gs_proposal
    li      t0, 14
    sd      t0, FL(sp)
    addi    a0, sp, FL
    j       22f
21: ld      t1, S_PROP_INDEX(s1)
    li      t2, LIBP2P_PROTO_SIZE
    mul     t1, t1, t2
    add     t0, t0, t1
    add     a0, s9, t0
22: addi    a1, s1, S_MS_LEN
    addi    a2, sp, 136
    call    libp2p_stream_is_proposal
    ld      a0, 136(sp)
    beqz    a0, 30f
    sd      zero, S_MS_LEN(s1)
    ld      t0, S_TARGET(s1)
    sd      t0, S_KIND(s1)
    ld      t1, S_PROP_INDEX(s1)
    sd      t1, S_PROTO(s1)
    li      t2, SK_APP
    bne     t0, t2, 20f
    ori     s2, s2, SF_REPORTED
    sd      s2, S_FLAGS(s1)
    li      a0, LIBP2P_ACTION_STREAM_OPENED
    li      a1, LIBP2P_ACT_SO_SIZE
    APPEND_ACTION 112
    beqz    a0, 99f
    mv      s3, a0
    STREAM_HANDLE s1, s3, LIBP2P_ACT_STREAM, 144
    ld      t0, S_TAG(s1)
    sd      t0, LIBP2P_ACT_SO_TAG(s3)
    ld      t0, S_PROTO(s1)
    sd      t0, LIBP2P_ACT_SO_INDEX(s3)
    j       99f
20: ld      t0, ST_TOPIC_OFF(s9)
    sd      t0, 112(sp)
    ld      t0, ST_TOPIC_COUNT(s9)
    sd      t0, 120(sp)
    ld      t0, S_PEER(s1)
    li      t1, P_SIZE
    mul     t0, t0, t1
    ld      t1, ST_PEER_OFF(s9)
    add     t0, t0, t1
    sd      t0, 128(sp)
    ld      t0, S_PROTO(s1)
    CFG     t1, LIBP2P_CFG_GOSSIPSUB_V12
    CFG     t2, LIBP2P_CFG_GOSSIPSUB_V13
    add     t1, t1, t2
    sltu    t1, t0, t1
    slli    t1, t1, 3
    ori     t1, t1, (PF_GOSSIP | PF_HELLO)
    sd      t1, 136(sp)
    seqz    t0, t0
    and     t0, t0, t2
    sd      t0, 144(sp)
    mv      a0, s9
    addi    a1, sp, 112
    call    libp2p_gossip_out_ready
    j       99f
30: addi    a0, s1, S_MS_STATE              # na: the next proposal
    lla     a1, 431b
    li      t0, 3
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 80f
    ld      t0, S_PROP_INDEX(s1)
    addi    t0, t0, 1
    ld      t1, S_PROP_COUNT(s1)
    bgeu    t0, t1, 31f
    sd      t0, S_PROP_INDEX(s1)
    sub     t0, s1, s9
    sd      t0, 112(sp)
    mv      a0, s9
    addi    a1, sp, 112
    call    libp2p_stream_propose
    j       70f
31: sd      zero, S_MS_LEN(s1)
    ABORT_STREAM s1, LIBP2P_REASON_PROTOCOL
    j       99f
40: addi    a0, s1, S_MS_STATE              # a remote stream: a proposal
    lla     a1, 435b
    li      t0, 15
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    lla     s3, 435b
    bnez    a0, 41f
    CFG     t0, LIBP2P_CFG_GOSSIPSUB_V12
    beqz    t0, 50f
    addi    a0, s1, S_MS_STATE
    lla     a1, .Lgs_proposal_literals+16
    li      t0, 15
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    lla     s3, .Lgs_proposal_literals+16
    bnez    a0, 41f
    CFG     t0, LIBP2P_CFG_GOSSIPSUB_V13
    beqz    t0, 50f
    addi    a0, s1, S_MS_STATE
    lla     a1, .Lgs_proposal_literals+32
    li      t0, 15
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    lla     s3, .Lgs_proposal_literals+32
    beqz    a0, 50f
41: mv      a0, s1                          # gossipsub: echo the version
    mv      a1, s3
    li      a2, 15
    STREAM_MS_OUT 112
    sd      zero, S_MS_LEN(s1)
    li      t0, SK_GOSSIP_IN
    sd      t0, S_KIND(s1)
    sub     t0, s1, s9
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_gossip_in_ready
    j       99f
50: addi    a0, s1, S_MS_STATE              # identify
    lla     a1, 436b
    li      t0, 15
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 51f
    mv      a0, s1
    lla     a1, 436b
    li      a2, 15
    STREAM_MS_OUT 112
    sd      zero, S_MS_LEN(s1)
    li      t0, SK_IDENTIFY
    sd      t0, S_KIND(s1)
    mv      a0, s1
    call    libp2p_identify
    j       99f
51: mv      a0, s9
    addi    a1, s1, S_MS_LEN
    addi    a2, sp, 112
    call    libp2p_stream_find_proto
    ld      s3, 112(sp)
    li      t0, NONE
    beq     s3, t0, 60f
    ld      a1, S_MS_NEED(s1)               # echo the message
    ld      a3, S_MS_LEN(s1)
    sub     a2, a3, a1
    addi    a1, a1, S_MS_BUF
    add     a1, a1, s1
    /* Borrow the echo through a separate, aligned private buffer. */
    addi    t3, sp, 160
    li      t0, 0
61: beq     t0, a2, 62f
    add     t1, a1, t0
    lbu     t2, 0(t1)
    add     t1, t3, t0
    sb      t2, 0(t1)
    addi    t0, t0, 1
    j       61b
62: mv      a1, t3
    mv      a0, s1
    STREAM_MS_OUT 112
    sd      zero, S_MS_LEN(s1)
    li      t0, SK_APP
    sd      t0, S_KIND(s1)
    sd      s3, S_PROTO(s1)
    ori     s2, s2, SF_REPORTED
    sd      s2, S_FLAGS(s1)
    li      a0, LIBP2P_ACTION_STREAM_INBOUND
    li      a1, LIBP2P_ACT_SI_SIZE
    APPEND_ACTION 112
    beqz    a0, 99f
    mv      s4, a0
    STREAM_HANDLE s1, s4, LIBP2P_ACT_STREAM, 144
    ld      t0, S_PEER(s1)
    TABLE   t1, ST_PEER_OFF
    li      t2, P_SIZE
    mul     t0, t0, t2
    add     a2, t1, t0
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, a2, 112
    sd      a0, LIBP2P_ACT_SI_PEER(s4)
    sd      s3, LIBP2P_ACT_SI_PROTOCOL(s4)
    j       99f
60: mv      a0, s1                          # na
    lla     a1, 431b
    li      a2, 3
    STREAM_MS_OUT 112
70: sd      zero, S_MS_LEN(s1)
    j       99f
80: sd      zero, S_MS_LEN(s1)
    ABORT_STREAM s1, LIBP2P_REASON_PROTOCOL
99: LEAVE   192
END_FUNCTION libp2p_stream_ms

/* libp2p_stream_remote_fin(stream, actions, handle) -> status.
 * Reserve the EOF record before changing either buffer. Duplicate FINs
 * leave both buffers untouched. */
LOCAL_FUNCTION libp2p_stream_remote_fin
    UNWIND_END_PROLOGUE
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
    ld      a2, 0(a2)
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
END_FUNCTION libp2p_stream_remote_fin
.p2align 4
.space 48

/* ---------------------------------------------------------------- Application stream events */

/*
 * libp2p_on_open_stream(state, event, actions) -> status: an outbound application stream to a connected
 * peer, proposing the protocols in order; STREAM_FAILED when the peer is
 * not connected or no slot or heap block is free.
 */
.macro EMIT_ON_OPEN_STREAM
LOCAL_FUNCTION libp2p_on_open_stream
    .option push
    .option norvc
    addi    sp, sp, -128
    UNWIND_ALLOC 128
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    li      a3, LIBP2P_REASON_NO_PEER
    sd      a3, 40(sp)
    addi    a1, a1, LIBP2P_EV_PEER
    addi    a2, sp, 72
    call    libp2p_peer
    ld      a4, 72(sp)
    beqz    a4, 8f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a5, P_CONN(a4)
    li      a6, C_SIZE
    mul     a5, a5, a6
    ld      a4, ST_CONN_OFF(a0)
    add     a4, a4, a5
    sd      a4, 48(sp)
    add     a4, a4, a0
    ld      a5, 0(a4)
    srli    a5, a5, 32
    li      a6, PH_OPEN
    bne     a5, a6, 8f
    li      a3, LIBP2P_REASON_LIMIT
    sd      a3, 40(sp)
    ld      a1, 24(sp)
    ld      a5, LIBP2P_EV_OPEN_COUNT(a1)
    sd      a5, 64(sp)
    li      a6, LIBP2P_PROTO_SIZE
    mul     a5, a5, a6
    sd      a5, 80(sp)
    addi    a1, sp, 80
    addi    a2, sp, 56
    call    libp2p_heap_alloc
    ld      a2, 56(sp)
    beqz    a2, 8f
    ld      a0, 16(sp)
    add     a2, a2, a0
    ld      a1, 24(sp)
    addi    a1, a1, LIBP2P_EV_OPEN_PROTOCOLS
    ld      a5, 80(sp)
    sd      a5, 88(sp)
    sd      a5, 112(sp)
    li      a3, 0
    sd      a3, 72(sp)
    sd      a3, 96(sp)
    sd      a3, 104(sp)
    addi    a0, sp, 72
    call    libp2p_copy
    ld      a4, 48(sp)
    sd      a4, 72(sp)
    li      a3, SK_APP
    sd      a3, 80(sp)
    ld      a1, 24(sp)
    ld      a3, LIBP2P_EV_OPEN_TAG(a1)
    sd      a3, 88(sp)
    ld      a4, 56(sp)
    sd      a4, 96(sp)
    ld      a4, 64(sp)
    sd      a4, 104(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 72
    addi    a2, sp, 112
    call    libp2p_stream_open
    ld      a3, 112(sp)
    bnez    a3, 9f
8:
    li      a3, LIBP2P_ACT_FAILED_SIZE
    sd      a3, 72(sp)
    li      a3, LIBP2P_ACTION_STREAM_FAILED
    sd      a3, 80(sp)
    ld      a0, 32(sp)
    addi    a1, sp, 72
    call    libp2p_action
    bnez    a0, 9f
    ld      a4, 32(sp)
    ld      a5, LIBP2P_BL_OFFSET(a4)
    ld      a6, LIBP2P_BL_COUNT(a4)
    add     a4, a4, a5
    add     a4, a4, a6
    addi    a4, a4, -LIBP2P_ACT_FAILED_SIZE
    ld      a1, 24(sp)
    ld      a3, LIBP2P_EV_OPEN_TAG(a1)
    sd      a3, LIBP2P_ACT_TAG(a4)
    ld      a3, 40(sp)
    sd      a3, LIBP2P_ACT_REASON(a4)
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
END_FUNCTION libp2p_on_open_stream
.endm
.p2align 4
.space 208

/* libp2p_app_stream(state, handleIn, offsetOut) -> status 0. */
LOCAL_FUNCTION libp2p_app_stream
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a2, 8(sp)
    addi    a2, sp, 16
    call    libp2p_stream
    ld      t0, 0(sp)
    ld      t1, 8(sp)
    ld      t2, 16(sp)
    beqz    t2, 9f
    add     t0, t0, t2
    ld      t3, S_KIND(t0)
    li      t4, SK_APP
    bne     t3, t4, 8f
    ld      t3, S_FLAGS(t0)
    andi    t3, t3, SF_REPORTED
    bnez    t3, 9f
8:  li      t2, 0
9:  sd      t2, 0(t1)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_app_stream

/* libp2p_on_stream_write(state, event, actions) -> status.
 * The lookup result doubles as the slot in the queue and abort requests.
 * Only a live, reported application stream can reach either call. */
LOCAL_FUNCTION libp2p_on_stream_write
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    addi    a1, a1, LIBP2P_EV_STREAM
    addi    a2, sp, 56
    call    libp2p_app_stream
    ld      a3, 56(sp)
    beqz    a3, 9f
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    add     a3, a0, a3
    ld      a4, S_FLAGS(a3)
    andi    a4, a4, (SF_FIN | SF_RST)
    bnez    a4, 9f
    ld      a4, LIBP2P_EV_STREAM(a1)
    sd      a4, 64(sp)
    ld      a4, LIBP2P_EV_STREAM_COUNT(a1)
    ld      a5, S_Q_BYTES(a3)
    add     a5, a5, a4
    ld      a6, (ST_CONFIG + LIBP2P_CFG_STREAM_QUEUE)(a0)
    bltu    a6, a5, 8f
    sd      zero, 40(sp)
    sd      a4, 48(sp)
    addi    a2, a1, LIBP2P_EV_STREAM_DATA
    addi    a1, sp, 40
    call    libp2p_stream_queue
    beqz    a0, 9f
8:  li      a3, LIBP2P_REASON_LIMIT
    sd      a3, 72(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 56
    ld      a2, 32(sp)
    call    libp2p_stream_abort
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_on_stream_write
.p2align 4
.space 16

/* libp2p_on_stream_close(state, event) sets FIN on a live, reported
 * application stream. Ignore stale handles and unreported streams. */
LOCAL_FUNCTION libp2p_on_stream_close
    UNWIND_END_PROLOGUE
    ld      a4, LIBP2P_EV_STREAM(a1)
    slli    a5, a4, 32
    srli    a5, a5, 32
    ld      a6, ST_STREAM_COUNT(a0)
    bgeu    a5, a6, 9f
    li      a6, S_SIZE
    mul     a5, a5, a6
    ld      a6, ST_STREAM_OFF(a0)
    add     a5, a5, a6
    add     t2, a0, a5
    ld      t3, 0(t2)
    slli    t0, t3, 32
    srli    t0, t0, 32
    srli    a4, a4, 32
    bne     t0, a4, 9f
    srli    t3, t3, 32
    beqz    t3, 9f
    ld      t3, S_KIND(t2)
    li      t4, SK_APP
    bne     t3, t4, 9f
    ld      t3, S_FLAGS(t2)
    andi    t4, t3, SF_REPORTED
    beqz    t4, 9f
    ori     t3, t3, SF_FIN
    sd      t3, S_FLAGS(t2)
9:  li      a0, 0
    ret
END_FUNCTION libp2p_on_stream_close

.p2align 4
.space 16

/* ---------------------------------------------------------------- identify (/ipfs/id/1.0.0) */

/* libp2p_stream_append(state, input): append a prepared state-relative chunk. */
LOCAL_FUNCTION libp2p_stream_append
    UNWIND_END_PROLOGUE
    ld      a2, 0(a1)
    ld      a1, 8(a1)
    add     a2, a0, a2
    add     a5, a0, a1
    ld      a3, S_Q_TAIL(a2)
    ld      a6, S_Q_BYTES(a2)
    ld      a5, (CH_LEN - HB_HEADER)(a5)
    li      a4, NONE
    bne     a3, a4, 1f
    sd      a1, S_Q_HEAD(a2)
    j       2f
1:  add     a3, a0, a3
    sd      a1, 0(a3)
2:  sd      a1, S_Q_TAIL(a2)
    add     a6, a6, a5
    sd      a6, S_Q_BYTES(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_stream_append

/*
 * libp2p_observed(addr*, quic*, encoded*) -> status 0.
 * The output holds the u64 length and 24 bytes of storage. The first length
 * bytes encode the IP and port, followed by /quic-v1 on QUIC.
 */
LOCAL_FUNCTION libp2p_observed
    UNWIND_END_PROLOGUE
    ld      a7, 0(a1)
    mv      a1, a0
    mv      a0, a2
    sd      zero, 8(a0)
    sd      zero, 16(a0)
    sd      zero, 24(a0)
    addi    a2, a0, 8
    ld      a3, LIBP2P_ADDR_FAMILY(a1)
    li      a4, 4                           # /ip4: 4 bytes
    li      a5, 4
    li      a6, 6
    bne     a3, a6, 1f
    li      a4, 41                          # /ip6: 16 bytes
    li      a5, 16
1:  sb      a4, 0(a2)
    addi    a2, a2, 1
    addi    a3, a1, LIBP2P_ADDR_IP
2:  lbu     a4, 0(a3)
    sb      a4, 0(a2)
    addi    a3, a3, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    bnez    a5, 2b
    bnez    a7, 3f
    li      a4, 6
    sb      a4, 0(a2)
    addi    a2, a2, 1
    j       4f
3:  li      a4, 0x91                        # 273 as a varint
    sb      a4, 0(a2)
    li      a4, 0x02
    sb      a4, 1(a2)
    addi    a2, a2, 2
4:  ld      a4, LIBP2P_ADDR_PORT(a1)
    srli    a5, a4, 8
    sb      a5, 0(a2)
    sb      a4, 1(a2)
    addi    a2, a2, 2
    beqz    a7, 5f
    li      a4, 0xcd                        # 461 (/quic-v1) as a varint
    sb      a4, 0(a2)
    li      a4, 0x03
    sb      a4, 1(a2)
    addi    a2, a2, 2
5:  sub     a2, a2, a0
    addi    a2, a2, -8
    sd      a2, 0(a0)
    li      a0, 0
    ret
END_FUNCTION libp2p_observed

/*
 * libp2p_identify(stream): the Identify message on a stream the peer opened
 * with /ipfs/id/1.0.0, varint-length prefixed, then FIN: publicKey (1),
 * observedAddr (4), protocols (3): identify, gossipsub (/meshsub/1.3.0 and
 * /meshsub/1.2.0 too when they are on) and the application protocols, then
 * protocolVersion (5) and agentVersion (6) when the config has them.
 * s1 stream, s2 size, s3 key length, s4 observed length, s6 chunk,
 * s7 protocol, s8 protocols left. Key at sp + FL, observed at sp + FL + 48.
 */
.macro EMIT_IDENTIFY
LOCAL_FUNCTION libp2p_identify
    ENTER   128, 80
    mv      s1, a0
    ld      t0, ST_PUBLIC_LEN(s9)
    sd      t0, (FL + 48)(sp)
    sd      zero, (FL + 56)(sp)
    addi    a0, sp, (FL + 48)
    addi    a1, s9, ST_PUBLIC_KEY
    addi    a2, sp, FL
    call    libp2p_key_proto
    ld      s3, FL(sp)
    mv      a0, s1
    STREAM_CONNECTION 288
    ld      a3, C_FLAGS(a0)
    andi    a3, a3, CF_QUIC
    sd      a3, 192(sp)
    addi    a0, a0, C_ADDR
    addi    a1, sp, 192
    addi    a2, sp, (FL + 48)
    call    libp2p_observed
    ld      s4, (FL + 48)(sp)
    li      a0, 1                           # the size
    mv      a1, s3
    PB_SIZE_CALL 256, 272, 0, 9f
    mv      s2, a0
    li      a0, 4
    mv      a1, s4
    PB_SIZE_CALL 256, 272, 0, 9f
    add     s2, s2, a0
    li      a0, 3
    li      a1, 14
    PB_SIZE_CALL 256, 272, 0, 9f
    CFG     t0, LIBP2P_CFG_GOSSIPSUB_V12    # and /meshsub/1.2.0
    CFG     t1, LIBP2P_CFG_GOSSIPSUB_V13    # and /meshsub/1.3.0
    add     t0, t0, t1
    mul     t0, a0, t0
    add     s2, s2, t0
    slli    a0, a0, 1                       # identify and gossipsub: 14 bytes each
    add     s2, s2, a0
    TABLE   s7, ST_PROTO_OFF
    ld      s8, ST_PROTO_COUNT(s9)
1:  beqz    s8, 2f
    li      a0, 3
    ld      a1, LIBP2P_PROTO_LEN(s7)
    PB_SIZE_CALL 256, 272, 0, 9f
    add     s2, s2, a0
    addi    s7, s7, LIBP2P_PROTO_SIZE
    addi    s8, s8, -1
    j       1b
2:  CFG     a1, LIBP2P_CFG_PV_LEN
    beqz    a1, 3f
    li      a0, 5
    PB_SIZE_CALL 256, 272, 0, 9f
    add     s2, s2, a0
3:  CFG     a1, LIBP2P_CFG_AGENT_LEN
    beqz    a1, 4f
    li      a0, 6
    PB_SIZE_CALL 256, 272, 0, 9f
    add     s2, s2, a0
4:  mv      a0, s2
    sd      a0, 192(sp)
    addi    a0, sp, 192
    addi    a1, sp, 200
    call    libp2p_varint_len
    ld      a0, 200(sp)
    add     a0, a0, s2
    sd      a0, 200(sp)
    mv      a0, s9
    addi    a1, sp, 192
    call    libp2p_gs_alloc
    ld      a1, 192(sp)
    beqz    a1, 9f
    add     a0, s9, a1
    addi    a0, a0, (CH_DATA - HB_HEADER)
    mv      s6, a1
    mv      a1, s2
    VARINT_PUT 208
    li      a1, 1
    addi    a2, sp, (FL + 8)
    mv      a3, s3
    PB_BYTES_CALL 192
    li      a1, 4
    addi    a2, sp, (FL + 56)
    mv      a3, s4
    PB_BYTES_CALL 192
    li      a1, 3
    lla     a2, 436b
    li      a3, 14
    PB_BYTES_CALL 192
    CFG     t0, LIBP2P_CFG_GOSSIPSUB_V13
    beqz    t0, 40f
    li      a1, 3
    lla     a2, .Llibp2p_ms_meshsub_v13
    li      a3, 14
    PB_BYTES_CALL 192
40: CFG     t0, LIBP2P_CFG_GOSSIPSUB_V12
    beqz    t0, 41f
    li      a1, 3
    lla     a2, 437b
    li      a3, 14
    PB_BYTES_CALL 192
41: li      a1, 3
    lla     a2, 435b
    li      a3, 14
    PB_BYTES_CALL 192
    TABLE   s7, ST_PROTO_OFF
    ld      s8, ST_PROTO_COUNT(s9)
5:  beqz    s8, 6f
    li      a1, 3
    addi    a2, s7, LIBP2P_PROTO_BYTES
    ld      a3, LIBP2P_PROTO_LEN(s7)
    PB_BYTES_CALL 192
    addi    s7, s7, LIBP2P_PROTO_SIZE
    addi    s8, s8, -1
    j       5b
6:  CFG     a3, LIBP2P_CFG_PV_LEN
    beqz    a3, 7f
    li      a1, 5
    addi    a2, s9, (ST_CONFIG + LIBP2P_CFG_PV)
    PB_BYTES_CALL 192
7:  CFG     a3, LIBP2P_CFG_AGENT_LEN
    beqz    a3, 8f
    li      a1, 6
    addi    a2, s9, (ST_CONFIG + LIBP2P_CFG_AGENT)
    PB_BYTES_CALL 192
8:  sub     t0, s1, s9
    sd      t0, FL(sp)
    sd      s6, (FL + 8)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_stream_append
9:  ld      t0, S_FLAGS(s1)                 # then FIN
    ori     t0, t0, SF_FIN
    sd      t0, S_FLAGS(s1)
    LEAVE   128, 80
END_FUNCTION libp2p_identify
.endm
.p2align 4
LOCAL_FUNCTION libp2p_stream_new
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    ld      a5, 0(a1)
    add     a5, a0, a5
    ld      a5, C_STREAMS(a5)
    srli    a5, a5, 8
    addi    a5, a5, -1
    mv      a1, a0
    ld      a3, ST_STREAM_OFF(a1)
    sd      a3, 40(sp)
    ld      a3, ST_STREAM_COUNT(a1)
    and     a3, a3, a5
    sd      a3, 48(sp)
    li      a3, S_SIZE
    sd      a3, 56(sp)
    addi    a0, sp, 40
    call    libp2p_alloc_slot
    ld      a2, 32(sp)
    ld      a3, 0(a2)
    beqz    a3, 9f
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    add     a6, a0, a3
    ld      a4, 0(a1)
    add     a7, a0, a4
    ld      a5, ST_CONN_OFF(a0)
    sub     a4, a4, a5
    li      a5, HANDLE_CONN_SCALE
    mul     a4, a4, a5
    slli    a4, a4, 27
    srli    a4, a4, 32
    sd      a4, S_CONN(a6)
    ld      a4, 8(a1)
    sd      a4, S_ID(a6)
    ld      a4, 16(a1)
    sd      a4, S_FLAGS(a6)
    ld      a4, C_PEER(a7)
    sd      a4, S_PEER(a6)
    li      a4, LIBP2P_YAMUX_WINDOW
    sd      a4, S_SEND_WIN(a6)
    sd      a4, S_RECV_WIN(a6)
    li      a4, NONE
    sd      a4, S_Q_HEAD(a6)
    sd      a4, S_Q_TAIL(a6)
    sd      a4, S_PREV(a6)
    ld      a4, C_STREAM_HEAD(a7)
    sd      a4, S_NEXT(a6)
    ld      a5, 40(sp)
    sub     a3, a3, a5
    li      a6, HANDLE_STREAM_SCALE
    mul     a3, a3, a6
    slli    a3, a3, 27
    srli    a3, a3, 32
    sd      a3, C_STREAM_HEAD(a7)
    ld      a6, C_STREAMS(a7)
    addi    a6, a6, 1
    sd      a6, C_STREAMS(a7)
    addi    a6, a4, 1
    beqz    a6, 9f
    li      a6, S_SIZE
    mul     a4, a4, a6
    add     a4, a5, a4
    add     a4, a0, a4
    sd      a3, S_PREV(a4)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_new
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
    .option push
    .option norvc
    addi    sp, sp, -208
    UNWIND_ALLOC 208
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    ld      a3, 0(a1)
    sd      a3, 48(sp)
    add     a3, a3, a0
    ld      a4, C_FLAGS(a3)
    li      a5, 0
    andi    a6, a4, CF_QUIC
    bnez    a6, 2f
    ld      a5, C_MX_NEXT_ID(a3)
    li      a6, 1
    andi    a7, a4, CF_YAMUX
    beqz    a7, 1f
    li      a6, 2
1:
    add     a6, a6, a5
    sd      a6, C_MX_NEXT_ID(a3)
2:
    sd      a5, 56(sp)
    li      a4, 1
    sd      a4, 64(sp)
    addi    a1, sp, 48
    addi    a2, sp, 72
    call    libp2p_stream_new
    ld      a3, 72(sp)
    beqz    a3, 8f
    ld      a0, 16(sp)
    ld      a4, 24(sp)
    sd      a3, 48(sp)
    add     a3, a3, a0
    li      a5, 3
    sd      a5, S_FLAGS(a3)
    ld      a5, 8(a4)
    sd      a5, S_TARGET(a3)
    ld      a5, 16(a4)
    sd      a5, S_TAG(a3)
    ld      a5, 24(a4)
    sd      a5, S_PROPOSALS(a3)
    ld      a5, 32(a4)
    sd      a5, S_PROP_COUNT(a3)
    li      a5, MS_HEADER_LEN
    sd      a5, 56(sp)
    addi    a1, sp, 48
    lla     a2, 430b
    call    libp2p_stream_ms_out
    bnez    a0, 7f
    ld      a0, 16(sp)
    addi    a1, sp, 48
    call    libp2p_stream_propose
    bnez    a0, 7f
    ld      a3, 48(sp)
    j       9f
7:
    /* A negotiating stream is still the head and has no RPC or gossip link. */
    ld      a0, 16(sp)
    ld      a3, 48(sp)
    add     a3, a3, a0
    ld      a4, 24(sp)
    ld      a4, 0(a4)
    sd      a4, 80(sp)
    li      a5, 0
    sd      a5, 56(sp)
    sd      a5, 104(sp)
    ld      a5, S_PROPOSALS(a3)
    sd      a5, 64(sp)
    addi    a5, a4, C_STREAM_HEAD
    sd      a5, 88(sp)
    add     a4, a4, a0
    ld      a5, C_STREAM_HEAD(a4)
    sd      a5, 72(sp)
    ld      a5, C_STREAMS(a4)
    sd      a5, 160(sp)
    ld      a5, C_CURSOR(a4)
    sd      a5, 168(sp)
    ld      a5, C_MX_STREAM(a4)
    sd      a5, 176(sp)
    ld      a5, S_FLAGS(a3)
    sd      a5, 112(sp)
    ld      a5, S_Q_TAIL(a3)
    sd      a5, 120(sp)
    ld      a5, S_Q_BYTES(a3)
    sd      a5, 128(sp)
    ld      a5, S_GEN(a3)
    slli    a5, a5, 32
    srli    a5, a5, 32
    sd      a5, 136(sp)
    ld      a5, S_NEXT(a3)
    sd      a5, 144(sp)
    li      a6, -1
    sd      a6, 152(sp)
    li      a7, 0
    beq     a5, a6, 71f
    ld      a7, ST_STREAM_OFF(a0)
    li      a6, S_SIZE
    mul     a5, a5, a6
    add     a7, a7, a5
    addi    a7, a7, S_PREV
71:
    sd      a7, 96(sp)
    addi    a1, sp, 48
    call    libp2p_stream_free
    j       81f
8:
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    addi    a1, a1, 24
    call    libp2p_heap_free
81:
    li      a3, 0
9:
    ld      a2, 32(sp)
    sd      a3, 0(a2)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 208
    UNWIND_FREE 208
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_stream_open
.endm
.p2align 4
.space 240
.p2align 4
.space 48
