/*
 * Connections of the RISC-V core: the shell events of a TCP connection,
 * multistream-select 1.0, the upgrade (multistream for /noise, Noise,
 * multistream for the muxer), QUIC dials, and the binding of a connection
 * to a peer. Included by libp2p.s.
 */

/* Set up the portable search arguments; leave the relative result in the caller's result register. */
.macro PEER_OTHER peer, excluded, slot
    sub     t3, \excluded, s9
    sd      \peer, \slot(sp)
    sd      t3, (\slot + 8)(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 16)
    call    libp2p_peer_other
    ld      a0, (\slot + 16)(sp)
.endm

/* ---------------------------------------------------------------- multistream-select 1.0 */

    .p2align 3
    .space 8
430:
    .ascii  "/multistream/1.0.0\n"
.set MS_HEADER_LEN, 19
    .p2align 3
431:
    .ascii  "na\n"
    .p2align 3
432:
    .ascii  "/noise\n"
    .p2align 3
433:
    .ascii  "/yamux/1.0.0\n"
    .p2align 3
434:
    .ascii  "/mplex/6.7.0\n"
    .p2align 3
435:
    .ascii  "/meshsub/1.1.0\n"
    .p2align 3
436:
    .ascii  "/ipfs/id/1.0.0\n"
    .p2align 3
437:
    .ascii  "/meshsub/1.2.0\n"

/* libp2p_ms_put(slice, source, encoded) -> status. Slice holds length and start.
 * The fixed output holds a u64 wire length and 136 private byte slots. */
LOCAL_FUNCTION libp2p_ms_put
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    add     a1, a1, a4
    addi    a4, a3, 0
    sb      a4, 8(a2)
    addi    a5, a2, 9
    li      a6, 128
    bltu    a4, a6, 1f
    li      a6, 1
    sb      a6, 0(a5)
    addi    a5, a5, 1
    addi    a4, a4, 1
1:  addi    a4, a4, 1
    sd      a4, 0(a2)
    li      a2, 0
2:  beq     a2, a3, 3f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       2b
3:  li      a0, 0
    ret
END_FUNCTION libp2p_ms_put

/* Preserve the checked downstream offsets to the shared wire helpers. */
.p2align 4
.space 160

/* libp2p_ms_put_proto(slice, source, encoded) -> status. Slice excludes the final LF.
 * The fixed output holds a u64 wire length and 136 private byte slots. */
LOCAL_FUNCTION libp2p_ms_put_proto
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    add     a1, a1, a4
    addi    a4, a3, 1
    sb      a4, 8(a2)
    addi    a5, a2, 9
    li      a6, 128
    bltu    a4, a6, 1f
    li      a6, 1
    sb      a6, 0(a5)
    addi    a5, a5, 1
    addi    a4, a4, 1
1:  addi    a4, a4, 1
    sd      a4, 0(a2)
    li      a2, 0
2:  beq     a2, a3, 3f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       2b
3:  add     a6, a5, a2
    li      a7, 10
    sb      a7, 0(a6)
    li      a0, 0
    ret
END_FUNCTION libp2p_ms_put_proto

/* Retain the downstream checked call displacements. */
.p2align 4
/* Aligned, read-only (length, start) pairs for negotiation literals. */
440: .quad MS_HEADER_LEN, 0
441: .quad 7, 0
442: .quad 13, 0
443: .quad 3, 0
/* Preframed multistream header and muxer proposals, 40-byte stride. */
444:
    .byte 19
    .ascii "/multistream/1.0.0\n"
    .byte 13
    .ascii "/yamux/1.0.0\n"
    .space 6
    .byte 19
    .ascii "/multistream/1.0.0\n"
    .byte 13
    .ascii "/mplex/6.7.0\n"
    .space 6
/* CONNECTED starts with two complete multistream frames. */
445:
    .byte 19
    .ascii "/multistream/1.0.0\n"
    .byte 7
    .ascii "/noise\n"
    .space 4


.set MS_STATE, 0
.set MS_LEN, 8
.set MS_NEED, 16
.set MS_BUF, 24

.macro EMIT_MS_TAKE
/* libp2p_ms_take(ms, source, transfer) -> status.
 * Transfer holds capacity, source offset, available bytes, bytes taken
 * and outcome. Scan only the accumulated prefix, stopping at the first
 * complete multistream message or malformed length. */
.option push
.option norvc
LOCAL_FUNCTION libp2p_ms_take
    UNWIND_END_PROLOGUE
    ld      a3, 8(a2)
    add     a1, a1, a3
    ld      a5, 16(a2)
    ld      a6, 0(a2)
    ld      a4, MS_LEN(a0)
    addi    a7, a0, MS_BUF
    li      a3, 0
    li      t4, 10
1:  bgeu    a3, a5, 7f
    bgeu    a4, a6, 8f
    add     t3, a1, a3
    lbu     t3, 0(t3)
    add     t5, a7, a4
    sb      t3, 0(t5)
    addi    a3, a3, 1
    addi    a4, a4, 1
    sd      a4, MS_LEN(a0)
    li      t0, 0
    li      t1, 0
    li      t2, 0
2:  bgeu    t0, a4, 1b
    add     t3, a7, t0
    lbu     t3, 0(t3)
    addi    t0, t0, 1
    beq     t0, t4, 3f
    andi    t5, t3, 127
    sll     t5, t5, t1
    add     t2, t2, t5
    addi    t1, t1, 7
    andi    t3, t3, 128
    bnez    t3, 2b
    j       4f
3:  beqz    t3, 4f
    andi    t3, t3, 254
    li      t5, 128
    bne     t3, t5, 8f
    beq     a4, t4, 1b
    j       8f
4:  beqz    t2, 8f
    sub     t3, a6, t0
    bltu    t3, t2, 8f
    add     t3, t2, t0
    bltu    a4, t3, 1b
    sd      t0, MS_NEED(a0)
    add     t3, a0, a4
    lbu     t3, 23(t3)
    bne     t3, t4, 8f
    li      t6, 1
    j       9f
7:  li      t6, 0
    j       9f
8:  li      t6, 2
9:  sd      a3, 24(a2)
    sd      t6, 32(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_ms_take
.option pop
.endm

/*
 * libp2p_conn_plain(conn, p, n): plaintext of a transport message: multistream
 * messages for the muxer first, then muxer frames.
 */
LOCAL_FUNCTION libp2p_conn_plain
    ENTER   48
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
1:  beqz    s3, 9f
    lwu     t0, C_PHASE(s1)
    li      t1, PH_MUXER
    bne     t0, t1, 2f
    addi    a0, s1, C_MS_STATE
    addi    a2, sp, 112
    li      t0, C_MS_CAP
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
    call    libp2p_conn_ms
    j       1b
2:  li      t1, PH_OPEN
    bne     t0, t1, 9f
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    call    libp2p_mux_feed
    add     s2, s2, a0
    sub     s3, s3, a0
    j       1b
8:  mv      a0, s1
    li      a1, LIBP2P_REASON_HANDSHAKE
    CALL_CONN_CLOSE 112
9:  LEAVE   48
END_FUNCTION libp2p_conn_plain
.p2align 4
.space 48


/* libp2p_ms_is(ms, bytes, length, result) -> status. */
LOCAL_FUNCTION libp2p_ms_is
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 48(sp)
    UNWIND_SAVE ra, 48
    UNWIND_END_PROLOGUE
    ld      t0, 0(a2)
    sd      zero, 0(a3)
    li      t1, 128
    bltu    t1, t0, 1f
    ld      t1, MS_NEED(a0)
    ld      t2, MS_LEN(a0)
    sub     t2, t2, t1
    li      t3, 136
    sd      t3, 0(sp)
    sd      t1, 8(sp)
    sd      t0, 16(sp)
    sd      zero, 24(sp)
    sd      t2, 32(sp)
    sd      t0, 40(sp)
    mv      a2, a1
    addi    a1, a0, MS_BUF
    mv      a0, sp
    call    libp2p_compare
1:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 48(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_ms_is

/* ---------------------------------------------------------------- Connection slots */

/*
 * libp2p_conn_new(state, request, out) writes a state-relative offset, or
 * zero if the slot table or receive heap is full. The request contains
 * CF_OUTBOUND and CF_QUIC flags followed by the current time. AllocSlot
 * installs PH_DIALING in the upper header word and clears the payload.
 */
.macro CONN_NEW
    sd      a0, 112(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, 120(sp)
    mv      a0, s9
    addi    a1, sp, 112
    addi    a2, sp, 128
    call    libp2p_conn_new
    ld      a0, 128(sp)
    beqz    a0, 9042f
    add     a0, s9, a0
9042:
.endm

.macro EMIT_CONN_NEW
LOCAL_FUNCTION libp2p_conn_new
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
    mv      a1, a0
    ld      a3, ST_CONN_OFF(a1)
    sd      a3, 40(sp)
    ld      a3, ST_CONN_COUNT(a1)
    sd      a3, 48(sp)
    li      a3, C_SIZE
    sd      a3, 56(sp)
    addi    a0, sp, 40
    call    libp2p_alloc_slot
    ld      a2, 32(sp)
    ld      a3, 0(a2)
    beqz    a3, 9f
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a4, 0(a1)
    andi    a4, a4, CF_QUIC
    bnez    a4, 1f
    li      a4, LIBP2P_RX_SIZE
    sd      a4, 64(sp)
    addi    a1, sp, 64
    addi    a2, sp, 72
    call    libp2p_heap_alloc
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a2, 32(sp)
    ld      a3, 0(a2)
    ld      a4, 72(sp)
    bnez    a4, 2f
    add     a3, a0, a3
    ld      a4, 0(a3)
    slli    a4, a4, 32
    srli    a4, a4, 32
    sd      a4, 0(a3)
    sd      zero, 0(a2)
    j       9f
2:  add     a5, a0, a3
    sd      a4, C_RX(a5)
1:  add     a3, a0, a3
    ld      a4, 0(a1)
    sd      a4, C_FLAGS(a3)
    li      a4, NONE
    sd      a4, C_PEER(a3)
    sd      a4, C_STREAM_HEAD(a3)
    sd      a4, C_MX_STREAM(a3)
    sd      a4, C_CURSOR(a3)
    ld      a4, 8(a1)
    ld      a5, (ST_CONFIG + LIBP2P_CFG_HANDSHAKE_MS)(a0)
    add     a4, a4, a5
    sd      a4, C_DEADLINE(a3)
    ld      a4, ST_CONN_LIVE(a0)
    addi    a4, a4, 1
    sd      a4, ST_CONN_LIVE(a0)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_conn_new
.endm
.p2align 4

/*
 * libp2p_conn_opened(conn): the muxer is chosen: phase PH_OPEN, the first
 * stream ID of this side (yamux: odd for the dialer, even for the
 * listener), then the peer.
 */
LOCAL_FUNCTION libp2p_conn_opened
    ENTER   0
    mv      s1, a0
    li      t0, PH_OPEN
    sw      t0, C_PHASE(s1)
    ld      t0, C_FLAGS(s1)
    li      t1, 0
    andi    t2, t0, CF_YAMUX
    beqz    t2, 1f
    li      t1, 1
    andi    t2, t0, CF_OUTBOUND
    bnez    t2, 1f
    li      t1, 2
1:  sd      t1, C_MX_NEXT_ID(s1)
    sd      zero, C_MX_HLEN(s1)
    sd      zero, C_MX_REMAIN(s1)
    mv      a0, s1
    call    libp2p_peer_bind
    LEAVE   0
END_FUNCTION libp2p_conn_opened
.p2align 4
.space 96

/* Pack the handle for an existing State-relative connection record. */
LOCAL_FUNCTION libp2p_conn_handle
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    sd      t0, 0(sp)
    ld      t0, ST_CONN_OFF(a0)
    sd      t0, 8(sp)
    li      t0, HANDLE_CONN_SCALE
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
END_FUNCTION libp2p_conn_handle

/* The caller reserves its aligned relative-offset input in its frame. */
.macro CONN_HANDLE slot, output, field, off
    sub     t0, \slot, s9
    sd      t0, \off(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 8)
    call    libp2p_conn_handle
    ld      t0, (\off + 8)(sp)
    sd      t0, \field(\output)
.endm

/* libp2p_conn_free(state, request) -> status. Clear a live slot by state offset,
 * update the live count and release the old receive allocation. */
LOCAL_FUNCTION libp2p_conn_free
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    add     t0, a0, t0
    ld      t1, C_RX(t0)
    sd      zero, C_RX(t0)
    sw      zero, C_PHASE(t0)
    ld      t2, ST_CONN_LIVE(a0)
    addi    t2, t2, -1
    sd      t2, ST_CONN_LIVE(a0)
    sd      t1, 8(sp)
    addi    a1, sp, 8
    call    libp2p_heap_free
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_conn_free
.p2align 4
.space 32

/* libp2p_conn_out(conn, source, slice) -> status.
 * Stage the complete frame on the stack. Reserve before changing any payload
 * bytes and return the reservation status on insufficient space. */
LOCAL_FUNCTION libp2p_conn_out
    .option push
    .option norvc
    addi    sp, sp, -176
    UNWIND_ALLOC 176
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    mv      a0, a2
    addi    a2, sp, 32
    call    libp2p_ms_put
    ld      a0, 16(sp)
    addi    a1, sp, 32
    addi    a2, sp, 24
    call    libp2p_noise_out
    bnez    a0, 9f
    ld      a4, 16(sp)
    ld      a5, 24(sp)
    addi    a4, a4, C_OUT
    add     a5, a4, a5
    addi    a1, sp, 40
    ld      a3, 32(sp)
    li      a2, 0
1:  beq     a2, a3, 9f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       1b
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 176
    UNWIND_FREE 176
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_conn_out

/* Keep existing checked downstream call displacements. */
.p2align 4
.space 16

.macro EMIT_CONN_TEARDOWN
/* libp2p_conn_teardown(state, request, actions, now) -> status.
 * The two request words are the reason and the connection offset.
 * Frame slots 16..63 retain inputs across calls. The remaining 176
 * bytes hold one StreamKill request or a shorter nested request. */
LOCAL_FUNCTION libp2p_conn_teardown
    .option push
    .option norvc
    addi    sp, sp, -240
    UNWIND_ALLOC 240
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    ld      a3, 0(a3)
    sd      a3, 32(sp)
    ld      a4, 0(a1)
    sd      a4, 40(sp)
    ld      a4, 8(a1)
    sd      a4, 48(sp)

/* Unlink the head stream, preserving its generation and pending notifications. */
830:
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a3, 1520(a4)
    li      t0, -1
    beq     a3, t0, 833f
    sd      a3, 88(sp)
    ld      a5, 1312(a0)
    li      a6, 368
    mul     a3, a3, a6
    add     a3, a3, a5
    sd      a3, 64(sp)
    add     a3, a3, a0
    ld      a6, 312(a3)
    sd      a6, 72(sp)
    ld      a6, 288(a3)
    sd      a6, 80(sp)
    ld      a6, 48(sp)
    sd      a6, 96(sp)
    addi    a6, a6, 1520
    sd      a6, 104(sp)
    ld      a6, 1528(a4)
    sd      a6, 176(sp)
    ld      a6, 1544(a4)
    sd      a6, 184(sp)
    ld      a6, 1464(a4)
    sd      a6, 192(sp)
    ld      a6, 24(a3)
    sd      a6, 128(sp)
    ld      a6, 96(a3)
    sd      a6, 136(sp)
    ld      a6, 104(a3)
    sd      a6, 144(sp)
    ld      a6, 0(a3)
    slli    a6, a6, 32
    ld      a7, 88(sp)
    or      a7, a7, a6
    sd      a7, 224(sp)
    srli    a6, a6, 32
    sd      a6, 152(sp)
    li      a6, 7
    sd      a6, 232(sp)
    li      a6, -1
    sd      a6, 168(sp)
    ld      a7, 112(a3)
    sd      a7, 160(sp)
    li      a6, 0
    sd      a6, 112(sp)
    li      t0, -1
    beq     a7, t0, 831f
    li      a6, 368
    mul     a7, a7, a6
    add     a7, a7, a5
    addi    a7, a7, 120
    sd      a7, 112(sp)

/* Save the owning peer row for GossipSub streams only. */
831:
    li      a6, 0
    sd      a6, 120(sp)
    ld      a6, 32(a3)
    addi    a6, a6, -1
    li      t0, 2
    bgeu    a6, t0, 832f
    ld      a6, 56(a3)
    li      t0, -1
    beq     a6, t0, 832f
    li      a7, 184
    mul     a6, a6, a7
    ld      a7, 1328(a0)
    add     a6, a6, a7
    sd      a6, 120(sp)
    add     a6, a6, a0
    ld      a7, 80(a6)
    sd      a7, 200(sp)
    ld      a7, 88(a6)
    sd      a7, 208(sp)
    ld      a7, 72(a6)
    sd      a7, 216(sp)

/* Report the stream closure and release its storage. */
832:
    addi    a1, sp, 64
    ld      a2, 24(sp)
    call    libp2p_stream_kill
    j       830b

/* Detach the peer and check whether this was its primary connection. */
833:
    ld      a3, 16(a4)
    li      t0, -1
    beq     a3, t0, 836f
    li      a5, -1
    sd      a5, 16(a4)
    sd      a3, 64(sp)
    ld      a6, 48(sp)
    sd      a6, 72(sp)
    li      a5, 184
    mul     a3, a3, a5
    ld      a5, 1328(a0)
    add     a3, a3, a5
    add     a3, a3, a0
    sd      a3, 56(sp)
    ld      a5, 8(a3)
    li      a7, 1680
    mul     a5, a5, a7
    ld      a7, 1296(a0)
    add     a5, a5, a7
    bne     a5, a6, 838f
    addi    a1, sp, 64
    addi    a2, sp, 80
    call    libp2p_peer_other
    ld      a3, 80(sp)
    beq     a3, zero, 835f

/* Move the peer to the surviving connection and reopen its outbound stream. */
834:
    ld      a0, 16(sp)
    ld      a4, 56(sp)
    ld      a5, 1296(a0)
    mv      a6, a3
    sub     a6, a6, a5
    li      a5, HANDLE_CONN_SCALE
    mul     a6, a6, a5
    slli    a6, a6, 27
    srli    a6, a6, 32
    sd      a6, 8(a4)
    add     a3, a3, a0
    ld      a5, 8(a3)
    andi    a5, a5, 1
    ld      a6, 72(a4)
    andi    a6, a6, -2
    or      a6, a6, a5
    sd      a6, 72(a4)
    ld      a5, 48(a3)
    sd      a5, 96(a4)
    ld      a5, 56(a3)
    sd      a5, 104(a4)
    ld      a5, 32(a3)
    sd      a5, 112(a4)
    addi    a1, sp, 64
    call    libp2p_gossip_peer_up
    j       838f

/* No connection remains. Supply the topic row and node time for departure. */
835:
    ld      a0, 16(sp)
    ld      a3, 32(sp)
    sd      a3, 72(sp)
    ld      a3, 1352(a0)
    sd      a3, 80(sp)
    ld      a4, 64(sp)
    mul     a3, a3, a4
    slli    a3, a3, 6
    ld      a4, 1360(a0)
    add     a3, a3, a4
    sd      a3, 88(sp)
    ld      a4, 1344(a0)
    sd      a4, 96(sp)
    ld      a4, 56(sp)
    sub     a4, a4, a0
    sd      a4, 104(sp)
    addi    a1, sp, 64
    ld      a2, 24(sp)
    call    libp2p_peer_down
    j       838f

/* An unreported outbound dial needs a failure notification. */
836:
    ld      a3, 8(a4)
    mv      a5, a3
    andi    a5, a5, 1
    beq     a5, zero, 838f
    mv      a5, a3
    andi    a5, a5, 256
    bne     a5, zero, 838f
    ori     a3, a3, 256
    sd      a3, 8(a4)
    li      a5, 32
    sd      a5, 64(sp)
    li      a5, 9
    sd      a5, 72(sp)
    ld      a0, 24(sp)
    addi    a1, sp, 64
    call    libp2p_action
    bne     a0, zero, 838f

/* Fill the record only when the reservation succeeded. */
837:
    ld      a3, 24(sp)
    ld      a5, 8(a3)
    ld      a6, 16(a3)
    add     a3, a3, a5
    add     a3, a3, a6
    addi    a3, a3, -32
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a5, 24(a4)
    sd      a5, 16(a3)
    ld      a5, 40(sp)
    sd      a5, 24(a3)

/* Release the receive allocation and discard the output queue. */
838:
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a5, 128(a4)
    sd      a5, 64(sp)
    addi    a1, sp, 64
    call    libp2p_heap_free
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    li      a5, 0
    sd      a5, 128(a4)
    sd      a5, 136(a4)
    sd      a5, 152(a4)
    sd      a5, 1624(a4)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 240
    UNWIND_FREE 240
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_conn_teardown
.endm
.p2align 4

/* libp2p_on_disconnect(state, handle, actions, now) -> status.
 * Drain secondary connections before closing the primary. */
LOCAL_FUNCTION libp2p_on_disconnect
    .option push
    .option norvc
    addi    sp, sp, -96
    UNWIND_ALLOC 96
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
    sd      a1, 56(sp)
    addi    a2, sp, 48
    call    libp2p_peer
    ld      a4, 48(sp)
    beq     a4, zero, 832f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a4, 8(a4)
    li      a5, 1680
    mul     a4, a4, a5
    ld      a5, 1296(a0)
    add     a4, a4, a5
    sd      a4, 72(sp)
    ld      a1, 56(sp)
    ld      a5, 0(a1)
    slli    a5, a5, 32
    srli    a5, a5, 32
    sd      a5, 64(sp)
    li      a5, 7
    sd      a5, 40(sp)

/* Search for another active connection, excluding the primary. */
830:
    ld      a0, 16(sp)
    addi    a1, sp, 64
    addi    a2, sp, 80
    call    libp2p_peer_other
    ld      a4, 80(sp)
    bne     a4, zero, 831f
    ld      a4, 72(sp)

/* Close the secondary if present, else close the primary last. */
831:
    sd      a4, 48(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 40
    ld      a2, 24(sp)
    ld      a3, 32(sp)
    call    libp2p_conn_close
    ld      a4, 80(sp)
    bne     a4, zero, 830b

/* A stale handle is a successful no-op. */
832:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 96
    UNWIND_FREE 96
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_on_disconnect
.p2align 4
.space 176

/* libp2p_conn_close(state, request, actions, now) -> status.
 * The request holds the reason and connection offset. A live connection
 * enters CLOSING and retains the close obligation if the action cannot fit. */
LOCAL_FUNCTION libp2p_conn_close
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
    ld      a4, 8(a1)
    add     a4, a4, a0
    ld      a5, 0(a4)
    srli    a5, a5, 32
    addi    a5, a5, -1
    li      t0, 6
    bgeu    a5, t0, 830f
    call    libp2p_conn_teardown
    ld      a0, 16(sp)
    ld      a1, 56(sp)
    addi    a1, a1, 8
    ld      a4, 0(a1)
    add     a4, a4, a0
    ld      a5, 0(a4)
    slli    a5, a5, 32
    srli    a5, a5, 32
    li      a6, 7
    slli    a6, a6, 32
    add     a5, a5, a6
    sd      a5, 0(a4)
    addi    a2, sp, 48
    call    libp2p_conn_handle
    ld      a0, 16(sp)
    ld      a1, 56(sp)
    ld      a4, 8(a1)
    add     a0, a0, a4
    ld      a1, 24(sp)
    addi    a2, sp, 48
    call    libp2p_conn_send_close

/* Return success, including a released or already closing slot. */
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
END_FUNCTION libp2p_conn_close
.p2align 4

/* libp2p_conn_send_close(conn, actions, handle) -> status.
 * Queue a TCP CLOSE if it fits. Otherwise retain the obligation in the
 * connection, as for a QUIC close handed to the gather pass. */
LOCAL_FUNCTION libp2p_conn_send_close
    UNWIND_END_PROLOGUE
    ld      a3, C_FLAGS(a0)
    andi    a4, a3, CF_QUIC
    bnez    a4, 7f
    ld      a4, LIBP2P_BL_SIZE(a1)
    ld      a5, LIBP2P_BL_OFFSET(a1)
    ld      a6, LIBP2P_BL_COUNT(a1)
    add     a5, a5, a6
    sub     a4, a4, a5
    li      a7, LIBP2P_ACT_CLOSE_SIZE
    bltu    a4, a7, 7f
    add     a5, a5, a1
    addi    a6, a6, LIBP2P_ACT_CLOSE_SIZE
    ld      a2, 0(a2)
    li      a4, LIBP2P_ACTION_CLOSE
    sd      a6, LIBP2P_BL_COUNT(a1)
    sd      a7, LIBP2P_ACT_SIZE(a5)
    sd      a4, LIBP2P_ACT_KIND(a5)
    sd      a2, LIBP2P_ACT_CONN(a5)
    andi    a3, a3, -513
    j       8f
7:  ori     a3, a3, CF_NEED_CLOSE
8:  sd      a3, C_FLAGS(a0)
    li      a0, LIBP2P_OK
    ret
END_FUNCTION libp2p_conn_send_close

/* ---------------------------------------------------------------- Shell events */

/* libp2p_on_accepted(state, event, actions, clock) -> status.
 * ConnNew sets DIALING in the high word. Advance it to SECURITY, preserving
 * the low generation word. Publish each fixed record only once complete.
 * Release an allocated connection if its ADOPT record does not fit. */
.macro EMIT_ON_ACCEPTED
LOCAL_FUNCTION libp2p_on_accepted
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
    ld      a4, 0(a3)
    sd      zero, 40(sp)
    sd      a4, 48(sp)
    addi    a1, sp, 40
    addi    a2, sp, 56
    call    libp2p_conn_new
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a2, 32(sp)
    ld      a3, 56(sp)
    ld      a4, LIBP2P_BL_COUNT(a2)
    addi    a5, a4, LIBP2P_BL_FIXED
    ld      a6, LIBP2P_BL_SIZE(a2)
    sub     a6, a6, a5
    add     a5, a2, a5
    ld      a7, LIBP2P_EV_TOKEN(a1)
    bnez    a3, 1f
    li      t0, LIBP2P_ACT_REFUSE_SIZE
    bltu    a6, t0, 9f
    li      t1, LIBP2P_ACTION_REFUSE
    sd      t0, 0(a5)
    sd      t1, 8(a5)
    sd      a7, LIBP2P_ACT_TOKEN(a5)
    addi    a4, a4, LIBP2P_ACT_REFUSE_SIZE
    sd      a4, LIBP2P_BL_COUNT(a2)
    j       9f
1:  add     t0, a0, a3
    ld      t1, LIBP2P_EV_ACCEPTED_ADDR(a1)
    sd      t1, C_ADDR(t0)
    ld      t1, (LIBP2P_EV_ACCEPTED_ADDR + 8)(a1)
    sd      t1, (C_ADDR + 8)(t0)
    ld      t1, (LIBP2P_EV_ACCEPTED_ADDR + 16)(a1)
    sd      t1, (C_ADDR + 16)(t0)
    ld      t1, (LIBP2P_EV_ACCEPTED_ADDR + 24)(a1)
    sd      t1, (C_ADDR + 24)(t0)
    ld      t1, 0(t0)
    li      t2, 2
    slli    t2, t2, 32
    add     t2, t1, t2
    sd      t2, 0(t0)
    li      t0, LIBP2P_ACT_ADOPT_SIZE
    bltu    a6, t0, 8f
    ld      t2, ST_CONN_OFF(a0)
    sub     a3, a3, t2
    li      t2, HANDLE_CONN_SCALE
    mul     a3, a3, t2
    slli    a3, a3, 27
    srli    a3, a3, 32
    slli    t1, t1, 32
    or      a3, a3, t1
    li      t1, LIBP2P_ACTION_ADOPT
    sd      t0, 0(a5)
    sd      t1, 8(a5)
    sd      a7, LIBP2P_ACT_TOKEN(a5)
    sd      a3, LIBP2P_ACT_ADOPT_CONN(a5)
    addi    a4, a4, LIBP2P_ACT_ADOPT_SIZE
    sd      a4, LIBP2P_BL_COUNT(a2)
    j       9f
8:  addi    a1, sp, 56
    call    libp2p_conn_free
9:  li      a0, LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_on_accepted
.endm
.p2align 4
.space 48

/*
 * libp2p_on_dial(state, event, actions, clock): the application asks for a connection: a DIAL
 * action for TCP, the asm-quic DIAL (written by the next round of asm-quic)
 * for QUIC, or DIAL_FAILED when no slot is free.
 */
LOCAL_FUNCTION libp2p_on_dial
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
    ld      a4, 0(a3)
    ld      a5, LIBP2P_EV_DIAL_TRANSPORT(a1)
    slli    a5, a5, 10
    addi    a5, a5, 1
    sd      a5, 40(sp)
    sd      a4, 48(sp)
    addi    a1, sp, 40
    addi    a2, sp, 56
    call    libp2p_conn_new
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a2, 32(sp)
    ld      a3, 56(sp)
    ld      a4, LIBP2P_BL_COUNT(a2)
    addi    a5, a4, LIBP2P_BL_FIXED
    ld      a6, LIBP2P_BL_SIZE(a2)
    sub     a6, a6, a5
    add     a5, a2, a5
    ld      a7, LIBP2P_EV_TAG(a1)
    bnez    a3, 1f
    li      t0, LIBP2P_ACT_FAILED_SIZE
    bltu    a6, t0, 9f
    li      t1, LIBP2P_ACTION_DIAL_FAILED
    sd      t0, 0(a5)
    sd      t1, 8(a5)
    sd      a7, LIBP2P_ACT_TAG(a5)
    li      t2, LIBP2P_REASON_LIMIT
    sd      t2, LIBP2P_ACT_REASON(a5)
    addi    a4, a4, LIBP2P_ACT_FAILED_SIZE
    sd      a4, LIBP2P_BL_COUNT(a2)
    j       9f
1:  add     t0, a0, a3
    sd      a7, C_TAG(t0)
    ld      t1, LIBP2P_EV_DIAL_ADDR(a1)
    sd      t1, C_ADDR(t0)
    ld      t1, (LIBP2P_EV_DIAL_ADDR + 8)(a1)
    sd      t1, (C_ADDR + 8)(t0)
    ld      t1, (LIBP2P_EV_DIAL_ADDR + 16)(a1)
    sd      t1, (C_ADDR + 16)(t0)
    ld      t1, (LIBP2P_EV_DIAL_ADDR + 24)(a1)
    sd      t1, (C_ADDR + 24)(t0)
    ld      a7, LIBP2P_EV_DIAL_ID_LEN(a1)
    sd      a7, C_EXP_ID_LEN(t0)
3:  beqz    a7, 4f
    addi    a7, a7, -1
    add     t2, a1, a7
    lbu     t1, LIBP2P_EV_DIAL_ID(t2)
    add     t2, t0, a7
    sb      t1, C_EXP_ID(t2)
    j       3b
4:  ld      t1, LIBP2P_EV_DIAL_TRANSPORT(a1)
    beqz    t1, 2f
    li      t2, (1 + CF_QUIC + CF_QDIAL)
    sd      t2, C_FLAGS(t0)
    ld      t2, LIBP2P_EV_DIAL_SOCKET(a1)
    sd      t2, C_QSOCK(t0)
    j       9f
2:  ld      t1, 0(t0)
    li      t0, LIBP2P_ACT_DIAL_SIZE
    bltu    a6, t0, 8f
    ld      t2, ST_CONN_OFF(a0)
    sub     a3, a3, t2
    li      t2, HANDLE_CONN_SCALE
    mul     a3, a3, t2
    slli    a3, a3, 27
    srli    a3, a3, 32
    slli    t1, t1, 32
    or      a3, a3, t1
    li      t1, LIBP2P_ACTION_DIAL
    sd      t0, 0(a5)
    sd      t1, 8(a5)
    sd      a3, LIBP2P_ACT_CONN(a5)
    ld      t1, LIBP2P_EV_DIAL_ADDR(a1)
    sd      t1, LIBP2P_ACT_DIAL_ADDR(a5)
    ld      t1, (LIBP2P_EV_DIAL_ADDR + 8)(a1)
    sd      t1, (LIBP2P_ACT_DIAL_ADDR + 8)(a5)
    ld      t1, (LIBP2P_EV_DIAL_ADDR + 16)(a1)
    sd      t1, (LIBP2P_ACT_DIAL_ADDR + 16)(a5)
    ld      t1, (LIBP2P_EV_DIAL_ADDR + 24)(a1)
    sd      t1, (LIBP2P_ACT_DIAL_ADDR + 24)(a5)
    addi    a4, a4, LIBP2P_ACT_DIAL_SIZE
    sd      a4, LIBP2P_BL_COUNT(a2)
    j       9f
8:  addi    a1, sp, 56
    call    libp2p_conn_free
9:  li      a0, LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_on_dial
.p2align 4
.space 144

/* libp2p_on_connected(state, proposal, event) -> status.
 * The packed header must match both generation and DIALING phase. */
LOCAL_FUNCTION libp2p_on_connected
    .option push
    .option norvc
    UNWIND_END_PROLOGUE
    ld      a4, LIBP2P_EV_CONN(a2)
    slli    a5, a4, 32
    srli    a5, a5, 32
    ld      a6, ST_CONN_COUNT(a0)
    bgeu    a5, a6, 9f
    li      a6, C_SIZE
    mul     a5, a5, a6
    ld      a6, ST_CONN_OFF(a0)
    add     a5, a5, a6
    add     a0, a0, a5
    ld      a6, 0(a0)
    srli    a4, a4, 32
    li      a3, PH_DIALING
    slli    a3, a3, 32
    or      a4, a4, a3
    bne     a6, a4, 9f
    ld      a7, C_FLAGS(a0)
    andi    a4, a7, CF_QUIC
    bnez    a4, 9f
    ld      a5, C_OUT_LEN(a0)
    li      a4, (C_OUT_CAP - 28)
    bltu    a4, a5, 8f
    add     a3, a3, a3
    or      a6, a6, a3
    sd      a6, 0(a0)
    ori     a7, a7, CF_SENT_HEADER
    sd      a7, C_FLAGS(a0)
    addi    a7, a5, 28
    sd      a7, C_OUT_LEN(a0)
    sd      a7, C_OUT_RAW(a0)
    addi    a4, a0, C_OUT
    add     a5, a4, a5
    li      a3, 28
    li      a2, 0
1:  beq     a2, a3, 9f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       1b
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
9:  li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_on_connected

/* libp2p_on_dial_failed(state, handle, actions, now) -> status.
 * The input points to the connection handle in the DIAL_FAILED event.
 * Only a dialing TCP slot needs teardown. A closing slot needs only release. */
LOCAL_FUNCTION libp2p_on_dial_failed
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
    call    libp2p_conn
    ld      a4, 48(sp)
    beq     a4, zero, 831f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a6, 8(a4)
    andi    a6, a6, 1024
    bne     a6, zero, 831f
    ld      a5, 0(a4)
    srli    a5, a5, 32
    li      t0, 7
    beq     a5, t0, 830f
    li      t0, 1
    bne     a5, t0, 831f
    li      a4, 1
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
END_FUNCTION libp2p_on_dial_failed

/* libp2p_on_closed(state, handle, actions, now) -> status.
 * The input points to the connection handle in the CLOSED event.
 * Ignore stale handles and QUIC rows. A closing slot needs only its final release. */
LOCAL_FUNCTION libp2p_on_closed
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
    call    libp2p_conn
    ld      a4, 48(sp)
    beq     a4, zero, 831f
    ld      a0, 16(sp)
    add     a4, a4, a0
    ld      a6, 8(a4)
    andi    a6, a6, 1024
    bne     a6, zero, 831f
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
END_FUNCTION libp2p_on_closed

/* libp2p_on_sent(state, event) -> status. */
LOCAL_FUNCTION libp2p_on_sent
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    addi    a1, a1, LIBP2P_EV_CONN
    addi    a2, sp, 16
    call    libp2p_conn
    ld      t2, 16(sp)
    beqz    t2, 8f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    add     t2, a0, t2
    ld      t0, C_INFLIGHT(t2)
    ld      t1, LIBP2P_EV_COUNT(a1)
    bltu    t1, t0, 1f
    mv      t1, t0
1:  sub     t0, t0, t1
    sd      t0, C_INFLIGHT(t2)
    li      a0, 0
    j       9f
8:  li      a0, 2
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_sent

/* Keep the checked conn_ms and peer_find call displacements after the smaller SENT frame. */
.p2align 4
.space 48

.p2align 4
.space 176

/* ---------------------------------------------------------------- Receiving */

/*
 * libp2p_on_received(event): bytes of a TCP connection: into its receive buffer,
 * which is handled each time it fills or the bytes end.
 * s1 conn, s2 data, s3 bytes left, s4 bytes this round.
 */
LOCAL_FUNCTION libp2p_on_received
    ENTER   160
    mv      s1, a0
    addi    s2, s1, LIBP2P_EV_DATA
    ld      s3, LIBP2P_EV_COUNT(s1)
    ld      a0, LIBP2P_EV_CONN(s1)
    CONN_LOOKUP 112
    beqz    a0, 9f
    mv      s1, a0
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_QUIC
    bnez    t0, 9f
1:  beqz    s3, 9f
    lwu     t0, C_PHASE(s1)
    li      t1, PH_SECURITY
    bltu    t0, t1, 9f
    li      t1, PH_OPEN
    bltu    t1, t0, 9f
    ld      t0, C_RX_LEN(s1)
    li      t1, LIBP2P_RX_SIZE
    sub     t1, t1, t0
    beqz    t1, 8f                          # full, and nothing could be taken
    mv      s4, s3
    bltu    s3, t1, 2f
    mv      s4, t1
2:  ld      a0, C_RX(s1)
    add     a0, s9, a0
    add     a0, a0, t0
    mv      a1, s2
    mv      a2, s4
    COPY_PACKED FL
    ld      t0, C_RX_LEN(s1)
    add     t0, t0, s4
    sd      t0, C_RX_LEN(s1)
    add     s2, s2, s4
    sub     s3, s3, s4
    mv      a0, s1
    call    libp2p_conn_process
    j       1b
8:  mv      a0, s1
    li      a1, LIBP2P_REASON_CLOSED
    CALL_CONN_CLOSE 112
9:  LEAVE   160
END_FUNCTION libp2p_on_received

/* Read one phase word and write the live Boolean. */
LOCAL_FUNCTION libp2p_conn_live
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    addi    a2, a2, -PH_SECURITY
    sltiu   a2, a2, (PH_OPEN - PH_SECURITY + 1)
    sd      a2, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_conn_live

/*
 * libp2p_conn_process(conn): handles what the receive buffer holds: multistream
 * messages before Noise, Noise handshake messages, then transport messages,
 * whose plaintext goes on to the muxer. Moves what is left to the front.
 * s1 conn, s2 position, s3 the buffer, s4 bytes in it, s5 bytes available,
 * s6 their start, s7 the message length.
 */
LOCAL_FUNCTION libp2p_conn_process
    ENTER   160
    mv      s1, a0
    li      s2, 0
1:  CONN_LIVE s1, 112
    beqz    a0, 99f
    ld      s3, C_RX(s1)
    add     s3, s9, s3
    ld      s4, C_RX_LEN(s1)
    sub     s5, s4, s2                      # bytes available
    add     s6, s3, s2                      # their start
    lwu     t0, C_PHASE(s1)
    li      t1, PH_SECURITY
    bne     t0, t1, 2f
    beqz    s5, 80f
    addi    a0, s1, C_MS_STATE
    addi    a2, sp, 112
    li      t0, C_MS_CAP
    sd      t0, 0(a2)
    andi    t0, s6, 7
    sd      t0, 8(a2)
    sd      s5, 16(a2)
    andi    a1, s6, -8
    call    libp2p_ms_take
    ld      a0, 136(sp)
    ld      a1, 144(sp)
    add     s2, s2, a0
    li      t0, 2
    beq     a1, t0, 90f
    beqz    a1, 80f
    mv      a0, s1
    call    libp2p_conn_ms
    j       1b
2:  li      t1, 2                           # a Noise message: 2-byte length first
    bltu    s5, t1, 80f
    lbu     t1, 0(s6)
    lbu     t2, 1(s6)
    slli    t1, t1, 8
    or      s7, t1, t2
    addi    t1, s7, 2
    bltu    s5, t1, 80f
    add     s2, s2, t1
    li      t1, PH_NOISE
    bne     t0, t1, 3f
    mv      a0, s1
    addi    a1, s6, 2
    mv      a2, s7
    call    libp2p_noise_message
    li      t0, 2
    beq     a0, t0, 91f
    bnez    a0, 90f
    ld      t0, C_NS_STEP(s1)
    li      t1, 2
    bne     t0, t1, 1b
    li      t0, PH_MUXER                    # the transport keys are ready
    sw      t0, C_PHASE(s1)
    sd      zero, C_MS_LEN(s1)
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, ~(CF_SENT_HEADER | CF_GOT_HEADER)
    sd      t0, C_FLAGS(s1)
    andi    t0, t0, CF_OUTBOUND
    beqz    t0, 1b
    mv      a0, s1
    lla     a1, 444b
    addi    a2, s9, (ST_CONFIG + LIBP2P_CFG_MUXERS)
    call    libp2p_conn_propose_muxer
    bnez    a0, 90f
    j       1b
3:  mv      a0, s1
    addi    a1, s6, 2
    mv      a2, s7
    call    libp2p_noise_open
    bnez    a0, 90f
    mv      a0, s1
    SCR     a1, (SC_PLAIN + LIBP2P_BL_FIXED)
    LDSC    a2, (SC_PLAIN + LIBP2P_BL_COUNT)
    call    libp2p_conn_plain
    j       1b
80:  CONN_LIVE s1, 112
    beqz    a0, 99f
    ld      s3, C_RX(s1)
    add     s3, s9, s3
    ld      s4, C_RX_LEN(s1)
    mv      a0, s3
    add     a1, s3, s2
    sub     a2, s4, s2
    sd      a2, C_RX_LEN(s1)
    COPY_PACKED FL
    j       99f
90: mv      a0, s1
    li      a1, LIBP2P_REASON_HANDSHAKE
    lwu     t0, C_PHASE(s1)
    li      t1, PH_OPEN
    bne     t0, t1, 92f
    li      a1, LIBP2P_REASON_CLOSED
    j       92f
91: mv      a0, s1
    li      a1, LIBP2P_REASON_PEER_ID
92: CALL_CONN_CLOSE 112
99: LEAVE   160
END_FUNCTION libp2p_conn_process

/* Keep the adjacent muxer proposal image fixed. */
.p2align 4
.space 112

/* libp2p_conn_propose_muxer(conn, proposals, muxers) -> status.
 * Reserve the whole pair before publishing either transport frame. */
LOCAL_FUNCTION libp2p_conn_propose_muxer
    .option push
    .option norvc
    UNWIND_END_PROLOGUE
    ld      a5, C_OUT_LEN(a0)
    li      a3, (C_OUT_CAP - 34)
    bltu    a3, a5, 8f
    ld      a6, C_FLAGS(a0)
    ori     a6, a6, CF_SENT_HEADER
    ld      a7, 0(a2)
    andi    a7, a7, 1
    bnez    a7, 2f
    ori     a6, a6, CF_MPLEX_TRIED
2:  andi    a7, a6, CF_MPLEX_TRIED
    beqz    a7, 3f
    addi    a1, a1, 40
3:  sd      a6, C_FLAGS(a0)
    addi    a7, a5, 34
    sd      a7, C_OUT_LEN(a0)
    addi    a4, a0, C_OUT
    add     a5, a4, a5
    li      a3, 34
    li      a2, 0
1:  beq     a2, a3, 9f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       1b
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
9:  li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_conn_propose_muxer
.space 16

/*
 * libp2p_conn_ms(conn): one multistream message of the connection, before Noise
 * (for /noise) or after it (for the muxer). The header comes first; then
 * the listener answers proposals and the dialer reads answers.
 * s1 conn, s2 flags, s3 phase, s4 muxers, s5 the muxer answered.
 */
LOCAL_FUNCTION libp2p_conn_ms
    ENTER   16
    mv      s1, a0
    ld      s2, C_FLAGS(s1)
    lwu     s3, C_PHASE(s1)
    andi    t0, s2, CF_GOT_HEADER
    bnez    t0, 2f
    addi    a0, s1, C_MS_STATE              # the header
    lla     a1, 430b
    li      t0, MS_HEADER_LEN
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 80f
    ori     s2, s2, CF_GOT_HEADER
    sd      s2, C_FLAGS(s1)
    andi    t0, s2, CF_SENT_HEADER
    bnez    t0, 70f
    ori     s2, s2, CF_SENT_HEADER
    sd      s2, C_FLAGS(s1)
    mv      a0, s1
    lla     a1, 430b
    lla     a2, 440b
    call    libp2p_conn_out
    j       70f
2:  andi    t0, s2, CF_OUTBOUND
    bnez    t0, 40f
    li      t0, PH_SECURITY                 # listener
    bne     s3, t0, 20f
    addi    a0, s1, C_MS_STATE
    lla     a1, 432b
    li      t0, 7
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 60f
    mv      a0, s1
    lla     a1, 432b
    lla     a2, 441b
    call    libp2p_conn_out
    j       30f
20: CFG     s4, LIBP2P_CFG_MUXERS
    andi    t0, s4, 1
    beqz    t0, 21f
    addi    a0, s1, C_MS_STATE
    lla     a1, 433b
    li      t0, 13
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 21f
    ori     s2, s2, CF_YAMUX
    lla     s5, 433b
    j       22f
21: andi    t0, s4, 2
    beqz    t0, 60f
    addi    a0, s1, C_MS_STATE
    lla     a1, 434b
    li      t0, 13
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 60f
    ori     s2, s2, CF_MPLEX
    lla     s5, 434b
22: sd      s2, C_FLAGS(s1)
    mv      a0, s1
    mv      a1, s5
    lla     a2, 442b
    call    libp2p_conn_out
    sd      zero, C_MS_LEN(s1)
    mv      a0, s1
    call    libp2p_conn_opened
    j       99f
30: sd      zero, C_MS_LEN(s1)              # /noise selected
    li      t0, PH_NOISE
    sw      t0, C_PHASE(s1)
    mv      a0, s1
    call    libp2p_noise_begin
    j       99f
40: li      t0, PH_SECURITY                 # dialer
    bne     s3, t0, 41f
    addi    a0, s1, C_MS_STATE
    lla     a1, 432b
    li      t0, 7
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 80f
    j       30b
41: andi    t0, s2, CF_MPLEX_TRIED
    lla     s5, 433b
    beqz    t0, 43f
    lla     s5, 434b
43: addi    a0, s1, C_MS_STATE
    mv      a1, s5
    li      t0, 13
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 42f
    andi    t0, s2, CF_MPLEX_TRIED
    li      t1, CF_YAMUX
    beqz    t0, 44f
    li      t1, CF_MPLEX
44: or      s2, s2, t1
    sd      s2, C_FLAGS(s1)
    sd      zero, C_MS_LEN(s1)
    mv      a0, s1
    call    libp2p_conn_opened
    j       99f
42: addi    a0, s1, C_MS_STATE              # na: mplex next, when yamux was refused and mplex is on
    lla     a1, 431b
    li      t0, 3
    sd      t0, 112(sp)
    addi    a2, sp, 112
    addi    a3, sp, 120
    call    libp2p_ms_is
    ld      a0, 120(sp)
    beqz    a0, 80f
    andi    t0, s2, CF_MPLEX_TRIED
    bnez    t0, 80f
    CFG     t0, LIBP2P_CFG_MUXERS
    andi    t0, t0, 2
    beqz    t0, 80f
    ori     s2, s2, CF_MPLEX_TRIED
    sd      s2, C_FLAGS(s1)
    mv      a0, s1
    lla     a1, 434b
    lla     a2, 442b
    call    libp2p_conn_out
    j       70f
60: mv      a0, s1                          # not supported
    lla     a1, 431b
    lla     a2, 443b
    call    libp2p_conn_out
70: sd      zero, C_MS_LEN(s1)
    j       99f
80: mv      a0, s1
    li      a1, LIBP2P_REASON_HANDSHAKE
    CALL_CONN_CLOSE 112
99: LEAVE   16
END_FUNCTION libp2p_conn_ms

/* ---------------------------------------------------------------- Peers */

.p2align 4
.space 80

/* Retain the checked relative call from peer_find to compare. */
.p2align 4

/* Find the first occupied peer slot with the ID and write its state-relative offset. */
LOCAL_FUNCTION libp2p_peer_find
    ENTER   64
    mv      s6, a0
    mv      s1, a1
    ld      s2, 0(a2)
    mv      s5, a3
    ld      s3, ST_PEER_OFF(s6)
    add     s3, s6, s3
    ld      s4, ST_PEER_COUNT(s6)
1:  beqz    s4, 8f
    lwu     t0, P_STATE(s3)
    beqz    t0, 2f
    addi    a0, s3, P_ID
    ld      a1, P_ID_LEN(s3)
    mv      a2, s1
    mv      a3, s2
    COMPARE_BYTES 112, 48, 48, 0, 0
    beqz    a0, 2f
    sub     a0, s3, s6
    j       9f
2:  addi    s3, s3, P_SIZE
    addi    s4, s4, -1
    j       1b
8:  li      a0, 0
9:  sd      a0, 0(s5)
    li      a0, 0
    LEAVE   64
END_FUNCTION libp2p_peer_find

/* libp2p_id_less(a, alen, b, blen, result) -> status. Lengths and result are u64 buffers. */
LOCAL_FUNCTION libp2p_id_less
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a3, 0(a3)
    mv      a7, a4
    mv      a4, a1
    bltu    a1, a3, 1f
    mv      a4, a3
1:  beqz    a4, 2f
    lbu     a5, 0(a0)
    lbu     a6, 0(a2)
    addi    a0, a0, 1
    addi    a2, a2, 1
    bltu    a5, a6, 7f
    bltu    a6, a5, 8f
    addi    a4, a4, -1
    j       1b
2:  bltu    a1, a3, 7f
8:  li      a5, 0
    j       9f
7:  li      a5, 1
9:  sd      a5, 0(a7)
    li      a0, 0
    ret
END_FUNCTION libp2p_id_less

/* Count matching open records in the bounded connection table. */
LOCAL_FUNCTION libp2p_peer_conns
    UNWIND_END_PROLOGUE
    ld      a3, ST_CONN_OFF(a0)
    ld      a4, ST_CONN_COUNT(a0)
    ld      a5, 0(a1)
    li      a6, 0
    li      a7, PH_OPEN
1:  beqz    a4, 9f
    add     t0, a0, a3
    lwu     t1, C_PHASE(t0)
    bne     t1, a7, 2f
    ld      t1, C_PEER(t0)
    bne     t1, a5, 2f
    addi    a6, a6, 1
2:  addi    a3, a3, C_SIZE
    addi    a4, a4, -1
    j       1b
9:  sd      a6, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_peer_conns

/* Search a bounded connection table for the first matching state-relative offset. */
LOCAL_FUNCTION libp2p_peer_other
    UNWIND_END_PROLOGUE
    ld      a3, ST_CONN_OFF(a0)
    ld      a4, ST_CONN_COUNT(a0)
    ld      a5, 0(a1)
    ld      a6, 8(a1)
    li      a7, PH_OPEN
1:  beqz    a4, 8f
    beq     a3, a6, 2f
    add     t0, a0, a3
    lwu     t1, C_PHASE(t0)
    bne     t1, a7, 2f
    ld      t1, C_PEER(t0)
    bne     t1, a5, 2f
    j       9f
2:  addi    a3, a3, C_SIZE
    addi    a4, a4, -1
    j       1b
8:  li      a3, 0
9:  sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_peer_other

.macro EMIT_PEER_BIND
/*
 * libp2p_peer_bind(conn): binds the open connection to its peer. A dial that
 * reached another peer, or ourselves, ends. With an open connection to the
 * peer already: when each side dialled one, the one dialled by the peer
 * with the smaller ID stays; when the peer dialled again, the new one is a
 * secondary connection (up to LIBP2P_PEER_CONNS), which takes over if the
 * first ends; when we dialled again, the new one ends. A retained score
 * comes back. Then PEER_CONNECTED, and gossipsub learns of the peer.
 * s1 conn, s2 peer, s3 other conn, s4 peer index.
 */
LOCAL_FUNCTION libp2p_peer_bind
    ENTER   192
    mv      s1, a0
    ld      a1, C_EXP_ID_LEN(s1)
    beqz    a1, 1f
    addi    a0, s1, C_EXP_ID
    addi    a2, s1, C_RID
    ld      a3, C_RID_LEN(s1)
    /* These local slots become live only after both comparisons. */
    COMPARE_BYTES 112, 48, 48, 0, 0
    beqz    a0, 81f
1:  addi    a0, s9, ST_PEER_ID
    ld      a1, ST_PEER_ID_LEN(s9)
    addi    a2, s1, C_RID
    ld      a3, C_RID_LEN(s1)
    COMPARE_BYTES 112, 48, 48, 0, 0
    bnez    a0, 81f
    mv      a0, s9
    addi    a1, s1, C_RID
    addi    a2, s1, C_RID_LEN
    addi    a3, sp, 112
    call    libp2p_peer_find
    ld      s2, 112(sp)
    beqz    s2, 4f
    add     s2, s9, s2
    lwu     t0, P_STATE(s2)
    li      t1, PS_CONNECTED
    bne     t0, t1, 3f
    ld      t0, P_CONN(s2)                  # a second connection to the peer
    TABLE   t1, ST_CONN_OFF
    li      t2, C_SIZE
    mul     t0, t0, t2
    add     s3, t1, t0
    ld      t0, C_FLAGS(s1)
    ld      t1, C_FLAGS(s3)
    xor     t2, t0, t1
    andi    t2, t2, CF_OUTBOUND
    beqz    t2, 84f                         # same dialer
    addi    a0, s9, ST_PEER_ID              # is our ID the smaller?
    addi    a1, s9, ST_PEER_ID_LEN
    addi    a2, s1, C_RID
    addi    a3, s1, C_RID_LEN
    addi    a4, sp, 112
    call    libp2p_id_less
    ld      a0, 112(sp)
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_OUTBOUND             # 1 when we dialled the new one
    bne     a0, t0, 82f                     # the old one has the smaller dialer
    TABLE   t0, ST_PEER_OFF                 # the new one stays: the old one ends, with any secondary connections
    sub     s4, s2, t0
    li      t1, P_SIZE
    divu    s4, s4, t1
85: PEER_OTHER s4, s3, 112
    beqz    a0, 86f
    add     a0, s9, a0
    li      a1, LIBP2P_REASON_DUPLICATE
    CALL_CONN_CLOSE 112
    j       85b
86: mv      a0, s3
    li      a1, LIBP2P_REASON_DUPLICATE
    CALL_CONN_CLOSE 112
    mv      a0, s9
    addi    a1, s1, C_RID
    addi    a2, s1, C_RID_LEN
    addi    a3, sp, 112
    call    libp2p_peer_find
    ld      s2, 112(sp)
    beqz    s2, 4f
    add     s2, s9, s2
3:  lwu     t0, P_GEN(s2)                   # a retained peer comes back
    addiw   t0, t0, 1
    sw      t0, P_GEN(s2)
    li      t0, PS_CONNECTED
    sw      t0, P_STATE(s2)
    j       5f
4:  ALLOC_SLOT ST_PEER_OFF, ST_PEER_COUNT, P_SIZE
    mv      s2, a0
    bnez    s2, 41f
    ld      t0, ST_TOPIC_COUNT(s9)
    slli    t0, t0, 3
    sd      t0, FL(sp)
    ld      t0, ST_PEER_COUNT(s9)
    sd      t0, (FL + 8)(sp)
    addi    a0, sp, FL
    TABLE   a1, ST_PT_OFF
    TABLE   a2, ST_PEER_OFF
    addi    a3, sp, (FL + 16)
    call    libp2p_peer_evict
    ld      a0, (FL + 16)(sp)
    beqz    a0, 83f
    ALLOC_SLOT ST_PEER_OFF, ST_PEER_COUNT, P_SIZE
    mv      s2, a0
    beqz    s2, 83f
41: addi    a0, s2, P_ID
    addi    a1, s1, C_RID
    ld      a2, C_RID_LEN(s1)
    sd      a2, P_ID_LEN(s2)
    COPY_DIRECT (FL + 32), s2, s1, P_SIZE, C_SIZE
5:  TABLE   t0, ST_CONN_OFF                 # fill in the peer
    sub     t0, s1, t0
    li      t1, C_SIZE
    divu    t0, t0, t1
    sd      t0, P_CONN(s2)
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_OUTBOUND
    sd      t0, P_FLAGS(s2)
    li      t0, NONE
    sd      t0, P_GS_OUT(s2)
    sd      t0, P_GS_IN(s2)
    addi    a0, s2, P_IP
    addi    a1, s1, (C_ADDR + LIBP2P_ADDR_IP)
    li      a2, 16
    COPY_DIRECT (FL + 32), s2, s1, P_SIZE, C_SIZE
    ld      t0, (C_ADDR + LIBP2P_ADDR_FAMILY)(s1)
    sd      t0, P_IP_FAMILY(s2)
    TABLE   t0, ST_PEER_OFF
    sub     t0, s2, t0
    li      t1, P_SIZE
    divu    t0, t0, t1
    sd      t0, C_PEER(s1)
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_REPORTED
    sd      t0, C_FLAGS(s1)
    li      a0, LIBP2P_ACTION_PEER_CONNECTED
    li      a1, LIBP2P_ACT_PC_SIZE
    APPEND_ACTION 112
    beqz    a0, 6f
    mv      s3, a0
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, s2, 112
    sd      a0, LIBP2P_ACT_PEER(s3)
    ld      t0, C_TAG(s1)
    sd      t0, LIBP2P_ACT_PC_TAG(s3)
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_OUTBOUND
    sd      t0, LIBP2P_ACT_PC_DIRECTION(s3)
    addi    a0, s3, LIBP2P_ACT_PC_ADDR
    addi    a1, s1, C_ADDR
    li      a2, LIBP2P_ADDR_SIZE
    COPY_DIRECT (FL + 32), s3, s1, LIBP2P_ACT_PC_SIZE, C_SIZE
    ld      a2, P_ID_LEN(s2)
    sd      a2, LIBP2P_ACT_PC_ID_LEN(s3)
    addi    a0, s3, LIBP2P_ACT_PC_ID
    addi    a1, s2, P_ID
    COPY_DIRECT (FL + 32), s3, s2, LIBP2P_ACT_PC_SIZE, P_SIZE
    ld      t0, C_FLAGS(s1)                 # LIBP2P_QUIC for a QUIC connection
    srli    t0, t0, 10
    andi    t0, t0, 1
    sd      t0, LIBP2P_ACT_PC_TRANSPORT(s3)
6:  ld      t0, C_PEER(s1)
    sd      t0, 112(sp)
    mv      a0, s9
    addi    a1, sp, 112
    call    libp2p_gossip_peer_up
    j       99f
84: ld      t0, C_FLAGS(s1)                 # we dialled the peer again: the new one ends
    andi    t0, t0, CF_OUTBOUND
    bnez    t0, 82f
    TABLE   t0, ST_PEER_OFF                 # the peer dialled us again: a secondary connection
    sub     t0, s2, t0
    li      t1, P_SIZE
    divu    t0, t0, t1
    sd      t0, 112(sp)
    mv      a0, s9
    addi    a1, sp, 112
    addi    a2, sp, 120
    call    libp2p_peer_conns
    ld      a0, 120(sp)
    li      t0, LIBP2P_PEER_CONNS
    bgeu    a0, t0, 82f
    ld      t0, 112(sp)
    sd      t0, C_PEER(s1)
    ld      t0, C_FLAGS(s1)
    ori     t0, t0, CF_REPORTED
    sd      t0, C_FLAGS(s1)
    j       99f
81: mv      a0, s1
    li      a1, LIBP2P_REASON_PEER_ID
    CALL_CONN_CLOSE 112
    j       99f
82: mv      a0, s1
    li      a1, LIBP2P_REASON_DUPLICATE
    CALL_CONN_CLOSE 112
    j       99f
83: mv      a0, s1
    li      a1, LIBP2P_REASON_LIMIT
    CALL_CONN_CLOSE 112
99: LEAVE   192
END_FUNCTION libp2p_peer_bind
.endm

/* Preserve the independently verified Mplex jump displacement. */
.p2align 4
.space 0x1e0

/* A released peer owns one contiguous row of 64-byte topic entries.
 * Marshal the row length in u64 words in the caller's first local slot. */
.macro RELEASE_PEER peer
    TABLE   t0, ST_PEER_OFF
    sub     t0, \peer, t0
    li      t1, P_SIZE
    divu    t0, t0, t1
    ld      t1, ST_TOPIC_COUNT(s9)
    slli    t1, t1, 3
    mul     t0, t0, t1
    slli    t0, t0, 3
    TABLE   a1, ST_PT_OFF
    add     a1, a1, t0
    sd      t1, FL(sp)
    addi    a0, sp, FL
    mv      a2, \peer
    call    libp2p_peer_release
.endm

/* libp2p_peer_evict(shape, rows, peers, released) -> status.
 * Search backwards, replacing ties so the first retained minimum wins.
 * The output is the one-based slot, or zero. Pass the selected peer and
 * its topic row to peer_release for clearing. */
LOCAL_FUNCTION libp2p_peer_evict
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a4, 8(a0)
    li      a5, 0
    li      a6, -1
    li      a7, P_SIZE
    li      t0, PS_RETAINED
1:  beqz    a4, 3f
    addi    a4, a4, -1
    mul     t1, a4, a7
    add     t1, a2, t1
    lwu     t2, P_STATE(t1)
    bne     t2, t0, 1b
    ld      t2, P_EXPIRE(t1)
    bltu    a6, t2, 1b
    mv      a6, t2
    addi    a5, a4, 1
    j       1b
3:  sd      a5, 0(a3)
    beqz    a5, 4f
    addi    a5, a5, -1
    mul     t1, a5, a7
    add     a2, a2, t1
    ld      a4, 0(a0)
    mul     a4, a4, a5
    slli    a4, a4, 3
    add     a1, a1, a4
    call    libp2p_peer_release
4:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_peer_evict

/* Preserve the layout of the following helpers. */
.p2align 4
.space 48

/* libp2p_peer_release(words, row, peer) -> status.
 * Clear the peer state field and every word of this peer's topic row. */
LOCAL_FUNCTION libp2p_peer_release
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    sw      zero, P_STATE(a2)
    li      a2, 0
1:  beq     a2, a3, 2f
    sd      zero, 0(a1)
    addi    a1, a1, 8
    addi    a2, a2, 1
    j       1b
2:  li      a0, 0
    ret
END_FUNCTION libp2p_peer_release

/* libp2p_peer_down(state, request, actions) -> status.
 * Borrow the first five request words for GossipPeerDown. The last gives
 * the state-relative peer offset. Publish its old generation before reuse. */
.macro EMIT_PEER_DOWN
LOCAL_FUNCTION libp2p_peer_down
    .option push
    .option norvc
    addi    sp, sp, -96
    sd      ra, 88(sp)
    sd      a0, 48(sp)
    sd      a1, 56(sp)
    sd      a2, 64(sp)
    ld      t0, 40(a1)
    add     t0, a0, t0
    sd      t0, 72(sp)
    call    libp2p_gossip_peer_down
    li      t0, LIBP2P_ACT_PD_SIZE
    sd      t0, 0(sp)
    li      t0, LIBP2P_ACTION_PEER_DISCONNECTED
    sd      t0, 8(sp)
    ld      a0, 64(sp)
    mv      a1, sp
    call    libp2p_action
    bnez    a0, 1f
    ld      a2, 64(sp)
    ld      a1, 72(sp)
    ld      t0, LIBP2P_BL_COUNT(a2)
    add     a2, a2, t0
    addi    a2, a2, (LIBP2P_BL_FIXED - LIBP2P_ACT_PD_SIZE)
    ld      t0, 56(sp)
    ld      t0, 0(t0)
    ld      t1, P_GEN(a1)
    slli    t1, t1, 32
    add     t1, t1, t0
    sd      t1, LIBP2P_ACT_PEER(a2)
    ld      t2, P_ID_LEN(a1)
    sd      t2, LIBP2P_ACT_PD_ID_LEN(a2)
    li      t0, 48
    sd      zero, 0(sp)
    sd      t0, 8(sp)
    sd      t0, 16(sp)
    sd      zero, 24(sp)
    sd      zero, 32(sp)
    sd      t2, 40(sp)
    mv      a0, sp
    addi    a1, a1, P_ID
    addi    a2, a2, LIBP2P_ACT_PD_ID
    call    libp2p_copy
1:  ld      a0, 48(sp)
    ld      a1, 56(sp)
    ld      a2, 72(sp)
    li      t0, NONE
    sd      t0, P_CONN(a2)
    sd      t0, P_GS_OUT(a2)
    sd      t0, P_GS_IN(a2)
    ld      t0, (ST_CONFIG + LIBP2P_CFG_SCORING)(a0)
    ld      t1, (ST_CONFIG + LIBP2P_CFG_RETAIN_SCORE_MS)(a0)
    beqz    t0, 2f
    beqz    t1, 2f
    ld      t0, 8(a1)
    add     t0, t0, t1
    sd      t0, P_EXPIRE(a2)
    ld      t0, P_GEN(a2)
    addi    t0, t0, 1
    slli    t0, t0, 32
    srli    t0, t0, 32
    li      t1, PS_RETAINED
    slli    t1, t1, 32
    add     t0, t0, t1
    sd      t0, P_GEN(a2)
    j       9f
2:  ld      t0, 16(a1)
    slli    t0, t0, 3
    sd      t0, 0(sp)
    ld      t0, 24(a1)
    add     a1, a0, t0
    mv      a0, sp
    call    libp2p_peer_release
9:  li      a0, 0
    ld      ra, 88(sp)
    addi    sp, sp, 96
    ret
    .option pop
END_FUNCTION libp2p_peer_down
.endm
.p2align 4
.space 352
