/*
 * Connections of the ARM64 core: the shell events of a TCP connection,
 * multistream-select 1.0, the upgrade (multistream for /noise, Noise,
 * multistream for the muxer), QUIC dials, and the binding of a connection
 * to a peer. Included by libp2p.s.
 */

/* Set up the portable search arguments; leave the relative result in the caller's result register. */
.macro PEER_OTHER peer, excluded, slot
    sub     x12, \excluded, x27
    stp     \peer, x12, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 16)
    bl      libp2p_peer_other
    ldr     x0, [sp, #(\slot + 16)]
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
    .p2align 2

/* libp2p_ms_put(slice, source, encoded) -> status. Slice holds length and start.
 * The fixed output holds a u64 wire length and 136 private byte slots. */
LOCAL_FUNCTION libp2p_ms_put
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    ldr     x4, [x0, #8]
    add     x1, x1, x4
    add     x4, x3, #0
    strb    w4, [x2, #8]
    add     x5, x2, #9
    cmp     x4, #128
    b.lo    1f
    mov     x6, #1
    strb    w6, [x5]
    add     x5, x5, #1
    add     x4, x4, #1
1:  add     x4, x4, #1
    str     x4, [x2]
    mov     x2, #0
2:  cmp     x2, x3
    b.eq    3f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       2b
3:  mov     x0, #0
    ret
END_FUNCTION libp2p_ms_put

/* Preserve the checked downstream offsets to the shared wire helpers. */
.p2align 4
.space 288

/* libp2p_ms_put_proto(slice, source, encoded) -> status. Slice excludes the final LF.
 * The fixed output holds a u64 wire length and 136 private byte slots. */
LOCAL_FUNCTION libp2p_ms_put_proto
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    ldr     x4, [x0, #8]
    add     x1, x1, x4
    add     x4, x3, #1
    strb    w4, [x2, #8]
    add     x5, x2, #9
    cmp     x4, #128
    b.lo    1f
    mov     x6, #1
    strb    w6, [x5]
    add     x5, x5, #1
    add     x4, x4, #1
1:  add     x4, x4, #1
    str     x4, [x2]
    mov     x2, #0
2:  cmp     x2, x3
    b.eq    3f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       2b
3:  mov     x6, #10
    strb    w6, [x5, x2]
    mov     x0, #0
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
.space 96

.set MS_STATE, 0
.set MS_LEN, 8
.set MS_NEED, 16
.set MS_BUF, 24

.macro EMIT_MS_TAKE
/* libp2p_ms_take(ms, source, transfer) -> status.
 * Transfer holds capacity, source offset, available bytes, bytes taken
 * and outcome. Scan only the accumulated prefix, stopping at the first
 * complete multistream message or malformed length. */
LOCAL_FUNCTION libp2p_ms_take
    UNWIND_END_PROLOGUE
    ldr     x3, [x2, #8]
    add     x1, x1, x3
    ldr     x5, [x2, #16]
    ldr     x6, [x2]
    ldr     x4, [x0, #MS_LEN]
    add     x7, x0, #MS_BUF
    mov     x3, #0
1:  cmp     x3, x5
    b.hs    7f
    cmp     x4, x6
    b.hs    8f
    ldrb    w11, [x1, x3]
    strb    w11, [x7, x4]
    add     x3, x3, #1
    add     x4, x4, #1
    str     x4, [x0, #MS_LEN]
    mov     x8, #0
    mov     x9, #0
    mov     x10, #0
2:  cmp     x8, x4
    b.hs    1b
    ldrb    w11, [x7, x8]
    add     x8, x8, #1
    cmp     x8, #10
    b.eq    3f
    and     x12, x11, #127
    lsl     x12, x12, x9
    add     x10, x10, x12
    add     x9, x9, #7
    tbnz    w11, #7, 2b
    b       4f
3:  cbz     x11, 4f
    and     x11, x11, #254
    cmp     x11, #128
    b.ne    8f
    cmp     x4, #10
    b.eq    1b
    b       8f
4:  cbz     x10, 8f
    sub     x11, x6, x8
    cmp     x11, x10
    b.lo    8f
    add     x11, x10, x8
    cmp     x4, x11
    b.lo    1b
    str     x8, [x0, #MS_NEED]
    add     x11, x0, #23
    ldrb    w11, [x11, x4]
    cmp     x11, #10
    b.ne    8f
    mov     x13, #1
    b       9f
7:  mov     x13, #0
    b       9f
8:  mov     x13, #2
9:  str     x3, [x2, #24]
    str     x13, [x2, #32]
    mov     x0, #0
    ret
END_FUNCTION libp2p_ms_take
.endm

/*
 * libp2p_conn_plain(conn, p, n): plaintext of a transport message: multistream
 * messages for the muxer first, then muxer frames.
 */
LOCAL_FUNCTION libp2p_conn_plain
    ENTER   48
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
1:  cbz     x21, 9f
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_MUXER
    b.ne    2f
    add     x0, x19, #C_MS_STATE
    add     x2, sp, #96
    mov     x9, #C_MS_CAP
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
    bl      libp2p_conn_ms
    b       1b
2:  cmp     w9, #PH_OPEN
    b.ne    9f
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    bl      libp2p_mux_feed
    add     x20, x20, x0
    sub     x21, x21, x0
    b       1b
8:  mov     x0, x19
    mov     x1, #LIBP2P_REASON_HANDSHAKE
    CALL_CONN_CLOSE 96
9:  LEAVE   48
END_FUNCTION libp2p_conn_plain
.p2align 4
.space 80


/* libp2p_ms_is(ms, bytes, length, result) -> status. */
LOCAL_FUNCTION libp2p_ms_is
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x2]
    str     xzr, [x3]
    cmp     x9, #128
    b.hi    1f
    ldr     x10, [x0, #MS_NEED]
    ldr     x11, [x0, #MS_LEN]
    sub     x11, x11, x10
    mov     x12, #136
    stp     x12, x10, [sp, #16]
    stp     x9, xzr, [sp, #32]
    stp     x11, x9, [sp, #48]
    mov     x2, x1
    add     x1, x0, #MS_BUF
    add     x0, sp, #16
    bl      libp2p_compare
1:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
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
    ldr     x3, [x28, #SC_NOW]
    stp     x0, x3, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #112
    bl      libp2p_conn_new
    ldr     x0, [sp, #112]
    cbz     x0, 9042f
    add     x0, x27, x0
9042:
.endm

.macro EMIT_CONN_NEW
LOCAL_FUNCTION libp2p_conn_new
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    mov     x1, x0
    ldr     x3, [x1, #ST_CONN_OFF]
    ldr     x4, [x1, #ST_CONN_COUNT]
    stp     x3, x4, [sp, #40]
    mov     x3, #C_SIZE
    str     x3, [sp, #56]
    add     x0, sp, #40
    bl      libp2p_alloc_slot
    ldr     x2, [sp, #32]
    ldr     x3, [x2]
    cbz     x3, 9f
    ldp     x0, x1, [sp, #16]
    ldr     x4, [x1]
    tst     x4, #CF_QUIC
    b.ne    1f
    mov     x4, #65536
    add     x4, x4, #(LIBP2P_RX_SIZE - 65536)
    str     x4, [sp, #64]
    add     x1, sp, #64
    add     x2, sp, #72
    bl      libp2p_heap_alloc
    ldp     x0, x1, [sp, #16]
    ldr     x2, [sp, #32]
    ldr     x3, [x2]
    ldr     x5, [sp, #72]
    cbnz    x5, 2f
    add     x3, x0, x3
    ldr     x4, [x3]
    and     x4, x4, #0xffffffff
    str     x4, [x3]
    str     xzr, [x2]
    b       9f
2:  add     x6, x0, x3
    str     x5, [x6, #C_RX]
1:  add     x3, x0, x3
    ldp     x4, x5, [x1]
    str     x4, [x3, #C_FLAGS]
    mov     x4, #NONE
    str     x4, [x3, #C_PEER]
    str     x4, [x3, #C_STREAM_HEAD]
    str     x4, [x3, #C_MX_STREAM]
    str     x4, [x3, #C_CURSOR]
    ldr     x6, [x0, #(ST_CONFIG + LIBP2P_CFG_HANDSHAKE_MS)]
    add     x5, x5, x6
    str     x5, [x3, #C_DEADLINE]
    ldr     x4, [x0, #ST_CONN_LIVE]
    add     x4, x4, #1
    str     x4, [x0, #ST_CONN_LIVE]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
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
    mov     x19, x0
    mov     w9, #PH_OPEN
    str     w9, [x19, #C_PHASE]
    ldr     x9, [x19, #C_FLAGS]
    mov     x10, #0
    tst     x9, #CF_YAMUX
    b.eq    1f
    tst     x9, #CF_OUTBOUND
    mov     x10, #1
    mov     x11, #2
    csel    x10, x10, x11, ne
1:  str     x10, [x19, #C_MX_NEXT_ID]
    str     xzr, [x19, #C_MX_HLEN]
    str     xzr, [x19, #C_MX_REMAIN]
    mov     x0, x19
    bl      libp2p_peer_bind
    LEAVE   0
END_FUNCTION libp2p_conn_opened
.p2align 4
.space 128

/* Pack the handle for an existing State-relative connection record. */
LOCAL_FUNCTION libp2p_conn_handle
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    str     x3, [sp, #16]
    ldr     x3, [x0, #ST_CONN_OFF]
    str     x3, [sp, #24]
    movz    x3, #(HANDLE_CONN_SCALE & 0xffff)
    movk    x3, #((HANDLE_CONN_SCALE >> 16) & 0xffff), lsl #16
    movk    x3, #(HANDLE_CONN_SCALE >> 32), lsl #32
    str     x3, [sp, #32]
    add     x1, sp, #16
    bl      libp2p_handle
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_handle

/* The caller reserves its aligned relative-offset input in its frame. */
.macro CONN_HANDLE slot, output, field, off
    sub     x3, \slot, x27
    str     x3, [sp, #\off]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 8)
    bl      libp2p_conn_handle
    ldr     x3, [sp, #(\off + 8)]
    str     x3, [\output, #\field]
.endm

/* libp2p_conn_free(state, request) -> status. Clear a live slot by state offset,
 * update the live count and release the old receive allocation. */
LOCAL_FUNCTION libp2p_conn_free
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x9, x0, x9
    ldr     x10, [x9, #C_RX]
    str     xzr, [x9, #C_RX]
    str     wzr, [x9, #C_PHASE]
    ldr     x11, [x0, #ST_CONN_LIVE]
    sub     x11, x11, #1
    str     x11, [x0, #ST_CONN_LIVE]
    str     x10, [sp, #16]
    add     x1, sp, #16
    bl      libp2p_heap_free
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_free
.p2align 4
.space 32

/* libp2p_conn_out(conn, source, slice) -> status.
 * Stage the complete frame on the stack. Reserve before changing any payload
 * bytes and return the reservation status on insufficient space. */
LOCAL_FUNCTION libp2p_conn_out
    stp     x29, x30, [sp, #-176]!
    UNWIND_SAVE_FPLR_X 176
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    mov     x0, x2
    add     x2, sp, #32
    bl      libp2p_ms_put
    ldr     x0, [sp, #16]
    add     x1, sp, #32
    add     x2, sp, #24
    bl      libp2p_noise_out
    cbnz    x0, 9f
    ldr     x4, [sp, #16]
    ldr     x5, [sp, #24]
    add     x4, x4, #C_OUT
    add     x5, x4, x5
    add     x1, sp, #40
    ldr     x3, [sp, #32]
    mov     x2, #0
1:  cmp     x2, x3
    b.eq    9f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       1b
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #176
    UNWIND_RESTORE_FPLR_X 176
    UNWIND_END_EPILOGUE
    ret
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
    stp     x29, x30, [sp, #-240]!
    UNWIND_SAVE_FPLR_X 240
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    ldr     x3, [x3, #0]
    str     x3, [sp, #32]
    ldr     x4, [x1, #0]
    str     x4, [sp, #40]
    ldr     x4, [x1, #8]
    str     x4, [sp, #48]

/* Unlink the head stream, preserving its generation and pending notifications. */
830:
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x3, [x4, #1520]
    cmn     x3, #1
    b.eq    833f
    str     x3, [sp, #88]
    ldr     x5, [x0, #1312]
    mov     x6, #368
    mul     x3, x3, x6
    add     x3, x3, x5
    str     x3, [sp, #64]
    add     x3, x3, x0
    ldr     x6, [x3, #312]
    str     x6, [sp, #72]
    ldr     x6, [x3, #288]
    str     x6, [sp, #80]
    ldr     x6, [sp, #48]
    str     x6, [sp, #96]
    add     x6, x6, #1520
    str     x6, [sp, #104]
    ldr     x6, [x4, #1528]
    str     x6, [sp, #176]
    ldr     x6, [x4, #1544]
    str     x6, [sp, #184]
    ldr     x6, [x4, #1464]
    str     x6, [sp, #192]
    ldr     x6, [x3, #24]
    str     x6, [sp, #128]
    ldr     x6, [x3, #96]
    str     x6, [sp, #136]
    ldr     x6, [x3, #104]
    str     x6, [sp, #144]
    ldr     x6, [x3, #0]
    lsl     x6, x6, #32
    ldr     x7, [sp, #88]
    orr     x7, x7, x6
    str     x7, [sp, #224]
    lsr     x6, x6, #32
    str     x6, [sp, #152]
    mov     x6, #7
    str     x6, [sp, #232]
    mov     x6, #-1
    str     x6, [sp, #168]
    ldr     x7, [x3, #112]
    str     x7, [sp, #160]
    mov     x6, #0
    str     x6, [sp, #112]
    cmn     x7, #1
    b.eq    831f
    mov     x6, #368
    mul     x7, x7, x6
    add     x7, x7, x5
    add     x7, x7, #120
    str     x7, [sp, #112]

/* Save the owning peer row for GossipSub streams only. */
831:
    mov     x6, #0
    str     x6, [sp, #120]
    ldr     x6, [x3, #32]
    sub     x6, x6, #1
    cmp     x6, #2
    b.hs    832f
    ldr     x6, [x3, #56]
    cmn     x6, #1
    b.eq    832f
    mov     x7, #184
    mul     x6, x6, x7
    ldr     x7, [x0, #1328]
    add     x6, x6, x7
    str     x6, [sp, #120]
    add     x6, x6, x0
    ldr     x7, [x6, #80]
    str     x7, [sp, #200]
    ldr     x7, [x6, #88]
    str     x7, [sp, #208]
    ldr     x7, [x6, #72]
    str     x7, [sp, #216]

/* Report the stream closure and release its storage. */
832:
    add     x1, sp, #64
    ldr     x2, [sp, #24]
    bl      libp2p_stream_kill
    b       830b

/* Detach the peer and check whether this was its primary connection. */
833:
    ldr     x3, [x4, #16]
    cmn     x3, #1
    b.eq    836f
    mov     x5, #-1
    str     x5, [x4, #16]
    str     x3, [sp, #64]
    ldr     x6, [sp, #48]
    str     x6, [sp, #72]
    mov     x5, #184
    mul     x3, x3, x5
    ldr     x5, [x0, #1328]
    add     x3, x3, x5
    add     x3, x3, x0
    str     x3, [sp, #56]
    ldr     x5, [x3, #8]
    mov     x7, #1680
    mul     x5, x5, x7
    ldr     x7, [x0, #1296]
    add     x5, x5, x7
    cmp     x5, x6
    b.ne    838f
    add     x1, sp, #64
    add     x2, sp, #80
    bl      libp2p_peer_other
    ldr     x3, [sp, #80]
    cmp     x3, #0
    b.eq    835f

/* Move the peer to the surviving connection and reopen its outbound stream. */
834:
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #56]
    ldr     x5, [x0, #1296]
    mov     x6, x3
    sub     x6, x6, x5
    movz    x5, #((HANDLE_CONN_SCALE >> 0) & 0xffff), lsl #0
    movk    x5, #((HANDLE_CONN_SCALE >> 16) & 0xffff), lsl #16
    movk    x5, #((HANDLE_CONN_SCALE >> 32) & 0xffff), lsl #32
    mul     x6, x6, x5
    lsl     x6, x6, #27
    lsr     x6, x6, #32
    str     x6, [x4, #8]
    add     x3, x3, x0
    ldr     x5, [x3, #8]
    and     x5, x5, #1
    ldr     x6, [x4, #72]
    and     x6, x6, #-2
    orr     x6, x6, x5
    str     x6, [x4, #72]
    ldr     x5, [x3, #48]
    str     x5, [x4, #96]
    ldr     x5, [x3, #56]
    str     x5, [x4, #104]
    ldr     x5, [x3, #32]
    str     x5, [x4, #112]
    add     x1, sp, #64
    bl      libp2p_gossip_peer_up
    b       838f

/* No connection remains. Supply the topic row and node time for departure. */
835:
    ldr     x0, [sp, #16]
    ldr     x3, [sp, #32]
    str     x3, [sp, #72]
    ldr     x3, [x0, #1352]
    str     x3, [sp, #80]
    ldr     x4, [sp, #64]
    mul     x3, x3, x4
    lsl     x3, x3, #6
    ldr     x4, [x0, #1360]
    add     x3, x3, x4
    str     x3, [sp, #88]
    ldr     x4, [x0, #1344]
    str     x4, [sp, #96]
    ldr     x4, [sp, #56]
    sub     x4, x4, x0
    str     x4, [sp, #104]
    add     x1, sp, #64
    ldr     x2, [sp, #24]
    bl      libp2p_peer_down
    b       838f

/* An unreported outbound dial needs a failure notification. */
836:
    ldr     x3, [x4, #8]
    mov     x5, x3
    and     x5, x5, #1
    cmp     x5, #0
    b.eq    838f
    mov     x5, x3
    and     x5, x5, #256
    cmp     x5, #0
    b.ne    838f
    orr     x3, x3, #256
    str     x3, [x4, #8]
    mov     x5, #32
    str     x5, [sp, #64]
    mov     x5, #9
    str     x5, [sp, #72]
    ldr     x0, [sp, #24]
    add     x1, sp, #64
    bl      libp2p_action
    cmp     x0, #0
    b.ne    838f

/* Fill the record only when the reservation succeeded. */
837:
    ldr     x3, [sp, #24]
    ldr     x5, [x3, #8]
    ldr     x6, [x3, #16]
    add     x3, x3, x5
    add     x3, x3, x6
    sub     x3, x3, #32
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x5, [x4, #24]
    str     x5, [x3, #16]
    ldr     x5, [sp, #40]
    str     x5, [x3, #24]

/* Release the receive allocation and discard the output queue. */
838:
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x5, [x4, #128]
    str     x5, [sp, #64]
    add     x1, sp, #64
    bl      libp2p_heap_free
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    mov     x5, #0
    str     x5, [x4, #128]
    str     x5, [x4, #136]
    str     x5, [x4, #152]
    str     x5, [x4, #1624]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #240
    UNWIND_RESTORE_FPLR_X 240
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_teardown
.endm
.p2align 4

/* libp2p_on_disconnect(state, handle, actions, now) -> status.
 * Drain secondary connections before closing the primary. */
LOCAL_FUNCTION libp2p_on_disconnect
    stp     x29, x30, [sp, #-96]!
    UNWIND_SAVE_FPLR_X 96
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    str     x1, [sp, #56]
    add     x2, sp, #48
    bl      libp2p_peer
    ldr     x4, [sp, #48]
    cmp     x4, #0
    b.eq    832f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x4, [x4, #8]
    mov     x5, #1680
    mul     x4, x4, x5
    ldr     x5, [x0, #1296]
    add     x4, x4, x5
    str     x4, [sp, #72]
    ldr     x1, [sp, #56]
    ldr     x5, [x1, #0]
    lsl     x5, x5, #32
    lsr     x5, x5, #32
    str     x5, [sp, #64]
    mov     x5, #7
    str     x5, [sp, #40]

/* Search for another active connection, excluding the primary. */
830:
    ldr     x0, [sp, #16]
    add     x1, sp, #64
    add     x2, sp, #80
    bl      libp2p_peer_other
    ldr     x4, [sp, #80]
    cmp     x4, #0
    b.ne    831f
    ldr     x4, [sp, #72]

/* Close the secondary if present, else close the primary last. */
831:
    str     x4, [sp, #48]
    ldr     x0, [sp, #16]
    add     x1, sp, #40
    ldr     x2, [sp, #24]
    ldr     x3, [sp, #32]
    bl      libp2p_conn_close
    ldr     x4, [sp, #80]
    cmp     x4, #0
    b.ne    830b

/* A stale handle is a successful no-op. */
832:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #96
    UNWIND_RESTORE_FPLR_X 96
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_disconnect
.p2align 4
.space 240

/* libp2p_conn_close(state, request, actions, now) -> status.
 * The request holds the reason and connection offset. A live connection
 * enters CLOSING and retains the close obligation if the action cannot fit. */
LOCAL_FUNCTION libp2p_conn_close
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    str     x1, [sp, #56]
    ldr     x4, [x1, #8]
    add     x4, x4, x0
    ldr     x5, [x4, #0]
    lsr     x5, x5, #32
    sub     x5, x5, #1
    cmp     x5, #6
    b.hs    830f
    bl      libp2p_conn_teardown
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #56]
    add     x1, x1, #8
    ldr     x4, [x1, #0]
    add     x4, x4, x0
    ldr     x5, [x4, #0]
    lsl     x5, x5, #32
    lsr     x5, x5, #32
    mov     x6, #7
    lsl     x6, x6, #32
    add     x5, x5, x6
    str     x5, [x4, #0]
    add     x2, sp, #48
    bl      libp2p_conn_handle
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #56]
    ldr     x4, [x1, #8]
    add     x0, x0, x4
    ldr     x1, [sp, #24]
    add     x2, sp, #48
    bl      libp2p_conn_send_close

/* Return success, including a released or already closing slot. */
830:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_close
.p2align 4

/* libp2p_conn_send_close(conn, actions, handle) -> status.
 * Queue a TCP CLOSE if it fits. Otherwise retain the obligation in the
 * connection, as for a QUIC close handed to the gather pass. */
LOCAL_FUNCTION libp2p_conn_send_close
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #C_FLAGS]
    tbnz    x3, #10, 7f
    ldr     x5, [x1, #LIBP2P_BL_SIZE]
    ldr     x6, [x1, #LIBP2P_BL_OFFSET]
    ldr     x7, [x1, #LIBP2P_BL_COUNT]
    add     x6, x6, x7
    sub     x5, x5, x6
    cmp     x5, #LIBP2P_ACT_CLOSE_SIZE
    b.lo    7f
    add     x6, x1, x6
    add     x7, x7, #LIBP2P_ACT_CLOSE_SIZE
    ldr     x8, [x2]
    mov     x9, #LIBP2P_ACT_CLOSE_SIZE
    mov     x10, #LIBP2P_ACTION_CLOSE
    str     x7, [x1, #LIBP2P_BL_COUNT]
    str     x9, [x6, #LIBP2P_ACT_SIZE]
    str     x10, [x6, #LIBP2P_ACT_KIND]
    str     x8, [x6, #LIBP2P_ACT_CONN]
    and     x3, x3, #~CF_NEED_CLOSE
    b       8f
7:  orr     x3, x3, #CF_NEED_CLOSE
8:  str     x3, [x0, #C_FLAGS]
    mov     x0, #LIBP2P_OK
    ret
END_FUNCTION libp2p_conn_send_close

/* ---------------------------------------------------------------- Shell events */

/* libp2p_on_accepted(state, event, actions, clock) -> status.
 * ConnNew sets DIALING in the high word. Advance it to SECURITY, preserving
 * the low generation word. Publish each fixed record only once complete.
 * Release an allocated connection if its ADOPT record does not fit. */
.macro EMIT_ON_ACCEPTED
LOCAL_FUNCTION libp2p_on_accepted
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ldr     x4, [x3]
    stp     xzr, x4, [sp, #40]
    add     x1, sp, #40
    add     x2, sp, #56
    bl      libp2p_conn_new
    ldp     x0, x1, [sp, #16]
    ldr     x2, [sp, #32]
    ldr     x3, [sp, #56]
    ldr     x4, [x2, #LIBP2P_BL_COUNT]
    add     x5, x4, #LIBP2P_BL_FIXED
    ldr     x6, [x2, #LIBP2P_BL_SIZE]
    sub     x6, x6, x5
    add     x5, x2, x5
    ldr     x7, [x1, #LIBP2P_EV_TOKEN]
    cbnz    x3, 1f
    cmp     x6, #LIBP2P_ACT_REFUSE_SIZE
    b.lo    9f
    mov     x8, #LIBP2P_ACT_REFUSE_SIZE
    mov     x9, #LIBP2P_ACTION_REFUSE
    stp     x8, x9, [x5]
    str     x7, [x5, #LIBP2P_ACT_TOKEN]
    add     x4, x4, #LIBP2P_ACT_REFUSE_SIZE
    str     x4, [x2, #LIBP2P_BL_COUNT]
    b       9f
1:  add     x8, x0, x3
    ldp     x9, x10, [x1, #LIBP2P_EV_ACCEPTED_ADDR]
    stp     x9, x10, [x8, #C_ADDR]
    ldp     x9, x10, [x1, #(LIBP2P_EV_ACCEPTED_ADDR + 16)]
    stp     x9, x10, [x8, #(C_ADDR + 16)]
    ldr     x9, [x8]
    mov     x10, #2
    add     x10, x9, x10, lsl #32
    str     x10, [x8]
    cmp     x6, #LIBP2P_ACT_ADOPT_SIZE
    b.lo    8f
    ldr     x10, [x0, #ST_CONN_OFF]
    sub     x3, x3, x10
    movz    x10, #(HANDLE_CONN_SCALE & 0xffff)
    movk    x10, #((HANDLE_CONN_SCALE >> 16) & 0xffff), lsl #16
    movk    x10, #(HANDLE_CONN_SCALE >> 32), lsl #32
    mul     x3, x3, x10
    ubfx    x3, x3, #5, #32
    orr     x3, x3, x9, lsl #32
    mov     x8, #LIBP2P_ACT_ADOPT_SIZE
    mov     x9, #LIBP2P_ACTION_ADOPT
    stp     x8, x9, [x5]
    stp     x7, x3, [x5, #LIBP2P_ACT_TOKEN]
    add     x4, x4, #LIBP2P_ACT_ADOPT_SIZE
    str     x4, [x2, #LIBP2P_BL_COUNT]
    b       9f
8:  add     x1, sp, #56
    bl      libp2p_conn_free
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_accepted
.endm
.p2align 4
.space 112

/*
 * libp2p_on_dial(state, event, actions, clock): the application asks for a connection: a DIAL
 * action for TCP, the asm-quic DIAL (written by the next round of asm-quic)
 * for QUIC, or DIAL_FAILED when no slot is free.
 */
LOCAL_FUNCTION libp2p_on_dial
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ldr     x4, [x3]
    ldr     x5, [x1, #LIBP2P_EV_DIAL_TRANSPORT]
    mov     x6, #1
    add     x5, x6, x5, lsl #10
    stp     x5, x4, [sp, #40]
    add     x1, sp, #40
    add     x2, sp, #56
    bl      libp2p_conn_new
    ldp     x0, x1, [sp, #16]
    ldr     x2, [sp, #32]
    ldr     x3, [sp, #56]
    ldr     x4, [x2, #LIBP2P_BL_COUNT]
    add     x5, x4, #LIBP2P_BL_FIXED
    ldr     x6, [x2, #LIBP2P_BL_SIZE]
    sub     x6, x6, x5
    add     x5, x2, x5
    ldr     x7, [x1, #LIBP2P_EV_TAG]
    cbnz    x3, 1f
    cmp     x6, #LIBP2P_ACT_FAILED_SIZE
    b.lo    9f
    mov     x8, #LIBP2P_ACT_FAILED_SIZE
    mov     x9, #LIBP2P_ACTION_DIAL_FAILED
    stp     x8, x9, [x5]
    mov     x10, #LIBP2P_REASON_LIMIT
    stp     x7, x10, [x5, #LIBP2P_ACT_TAG]
    add     x4, x4, #LIBP2P_ACT_FAILED_SIZE
    str     x4, [x2, #LIBP2P_BL_COUNT]
    b       9f
1:  add     x8, x0, x3
    str     x7, [x8, #C_TAG]
    ldp     x9, x10, [x1, #LIBP2P_EV_DIAL_ADDR]
    stp     x9, x10, [x8, #C_ADDR]
    ldp     x9, x10, [x1, #(LIBP2P_EV_DIAL_ADDR + 16)]
    stp     x9, x10, [x8, #(C_ADDR + 16)]
    ldr     x9, [x1, #LIBP2P_EV_DIAL_ID_LEN]
    str     x9, [x8, #C_EXP_ID_LEN]
    add     x10, x1, #LIBP2P_EV_DIAL_ID
    add     x11, x8, #C_EXP_ID
3:  cbz     x9, 4f
    sub     x9, x9, #1
    ldrb    w12, [x10, x9]
    strb    w12, [x11, x9]
    b       3b
4:  ldr     x9, [x1, #LIBP2P_EV_DIAL_TRANSPORT]
    cbz     x9, 2f
    mov     x10, #(1 + CF_QUIC + CF_QDIAL)
    str     x10, [x8, #C_FLAGS]
    ldr     x10, [x1, #LIBP2P_EV_DIAL_SOCKET]
    str     x10, [x8, #C_QSOCK]
    b       9f
2:  ldr     x9, [x8]
    cmp     x6, #LIBP2P_ACT_DIAL_SIZE
    b.lo    8f
    ldr     x10, [x0, #ST_CONN_OFF]
    sub     x3, x3, x10
    movz    x10, #(HANDLE_CONN_SCALE & 0xffff)
    movk    x10, #((HANDLE_CONN_SCALE >> 16) & 0xffff), lsl #16
    movk    x10, #(HANDLE_CONN_SCALE >> 32), lsl #32
    mul     x3, x3, x10
    ubfx    x3, x3, #5, #32
    orr     x3, x3, x9, lsl #32
    mov     x8, #LIBP2P_ACT_DIAL_SIZE
    mov     x9, #LIBP2P_ACTION_DIAL
    stp     x8, x9, [x5]
    str     x3, [x5, #LIBP2P_ACT_CONN]
    ldp     x9, x10, [x1, #LIBP2P_EV_DIAL_ADDR]
    stp     x9, x10, [x5, #LIBP2P_ACT_DIAL_ADDR]
    ldp     x9, x10, [x1, #(LIBP2P_EV_DIAL_ADDR + 16)]
    stp     x9, x10, [x5, #(LIBP2P_ACT_DIAL_ADDR + 16)]
    add     x4, x4, #LIBP2P_ACT_DIAL_SIZE
    str     x4, [x2, #LIBP2P_BL_COUNT]
    b       9f
8:  add     x1, sp, #56
    bl      libp2p_conn_free
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_dial
.p2align 4
.space 480

/* libp2p_on_connected(state, proposal, event) -> status.
 * The packed header must match both generation and DIALING phase. */
LOCAL_FUNCTION libp2p_on_connected
    UNWIND_END_PROLOGUE
    ldr     x4, [x2, #LIBP2P_EV_CONN]
    mov     w5, w4
    ldr     x6, [x0, #ST_CONN_COUNT]
    cmp     x5, x6
    b.hs    9f
    mov     x6, #C_SIZE
    ldr     x8, [x0, #ST_CONN_OFF]
    madd    x5, x5, x6, x8
    add     x0, x0, x5
    ldr     x6, [x0]
    lsr     x4, x4, #32
    orr     x4, x4, #(PH_DIALING << 32)
    cmp     x6, x4
    b.ne    9f
    ldr     x7, [x0, #C_FLAGS]
    tbnz    x7, #10, 9f
    ldr     x5, [x0, #C_OUT_LEN]
    cmp     x5, #(C_OUT_CAP - 28)
    b.hi    8f
    orr     x6, x6, #((PH_SECURITY - PH_DIALING) << 32)
    str     x6, [x0]
    orr     x7, x7, #CF_SENT_HEADER
    str     x7, [x0, #C_FLAGS]
    add     x7, x5, #28
    str     x7, [x0, #C_OUT_LEN]
    str     x7, [x0, #C_OUT_RAW]
    add     x4, x0, #C_OUT
    add     x5, x4, x5
    mov     x3, #28
    mov     x2, #0
1:  cmp     x2, x3
    b.eq    9f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       1b
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_on_connected
.space 32

/* libp2p_on_dial_failed(state, handle, actions, now) -> status.
 * The input points to the connection handle in the DIAL_FAILED event.
 * Only a dialing TCP slot needs teardown. A closing slot needs only release. */
LOCAL_FUNCTION libp2p_on_dial_failed
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    add     x2, sp, #48
    bl      libp2p_conn
    ldr     x4, [sp, #48]
    cmp     x4, #0
    b.eq    831f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x6, [x4, #8]
    and     x6, x6, #1024
    cmp     x6, #0
    b.ne    831f
    ldr     x5, [x4, #0]
    lsr     x5, x5, #32
    cmp     x5, #7
    b.eq    830f
    cmp     x5, #1
    b.ne    831f
    mov     x4, #1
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
END_FUNCTION libp2p_on_dial_failed
.p2align 4
.space 32

/* libp2p_on_closed(state, handle, actions, now) -> status.
 * The input points to the connection handle in the CLOSED event.
 * Ignore stale handles and QUIC rows. A closing slot needs only its final release. */
LOCAL_FUNCTION libp2p_on_closed
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    add     x2, sp, #48
    bl      libp2p_conn
    ldr     x4, [sp, #48]
    cmp     x4, #0
    b.eq    831f
    ldr     x0, [sp, #16]
    add     x4, x4, x0
    ldr     x6, [x4, #8]
    and     x6, x6, #1024
    cmp     x6, #0
    b.ne    831f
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
END_FUNCTION libp2p_on_closed
.p2align 4
.space 32

/* libp2p_on_sent(state, event) -> status. */
LOCAL_FUNCTION libp2p_on_sent
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    add     x1, x1, #LIBP2P_EV_CONN
    add     x2, sp, #32
    bl      libp2p_conn
    ldr     x8, [sp, #32]
    cbz     x8, 8f
    ldp     x0, x1, [sp, #16]
    add     x8, x0, x8
    ldr     x9, [x8, #C_INFLIGHT]
    ldr     x10, [x1, #LIBP2P_EV_COUNT]
    cmp     x10, x9
    csel    x10, x10, x9, lo
    sub     x9, x9, x10
    str     x9, [x8, #C_INFLIGHT]
    mov     x0, #0
    b       9f
8:  mov     x0, #2
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_sent

/* Keep the checked conn_ms and peer_find call displacements after the smaller SENT frame. */
.p2align 4
.space 32

.p2align 4
.space 192

/* ---------------------------------------------------------------- Receiving */

/*
 * libp2p_on_received(event): bytes of a TCP connection: into its receive buffer,
 * which is handled each time it fills or the bytes end.
 * x19 conn, x20 data, x21 bytes left.
 */
LOCAL_FUNCTION libp2p_on_received
    ENTER   160
    mov     x19, x0
    add     x20, x19, #LIBP2P_EV_DATA
    ldr     x21, [x19, #LIBP2P_EV_COUNT]
    ldr     x0, [x19, #LIBP2P_EV_CONN]
    CONN_LOOKUP 96
    cbz     x0, 9f
    mov     x19, x0
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_QUIC
    b.ne    9f
1:  cbz     x21, 9f
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_SECURITY
    b.lo    9f
    cmp     w9, #PH_OPEN
    b.hi    9f
    ldr     x9, [x19, #C_RX_LEN]
    MOV64   x10, LIBP2P_RX_SIZE
    sub     x10, x10, x9
    cbz     x10, 8f                         /* full, and nothing could be taken */
    cmp     x21, x10
    csel    x22, x21, x10, lo
    ldr     x0, [x19, #C_RX]
    add     x0, x27, x0
    add     x0, x0, x9
    mov     x1, x20
    mov     x2, x22
    COPY_PACKED 96
    ldr     x9, [x19, #C_RX_LEN]
    add     x9, x9, x22
    str     x9, [x19, #C_RX_LEN]
    add     x20, x20, x22
    sub     x21, x21, x22
    mov     x0, x19
    bl      libp2p_conn_process
    b       1b
8:  mov     x0, x19
    mov     x1, #LIBP2P_REASON_CLOSED
    CALL_CONN_CLOSE 96
9:  LEAVE   160
END_FUNCTION libp2p_on_received

/* Read one phase word and write the live Boolean. */
LOCAL_FUNCTION libp2p_conn_live
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    sub     x2, x2, #PH_SECURITY
    mov     x3, #1
    cmp     x2, #(PH_OPEN - PH_SECURITY + 1)
    csel    x2, x3, xzr, lo
    str     x2, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_conn_live

/*
 * libp2p_conn_process(conn): handles what the receive buffer holds: multistream
 * messages before Noise, Noise handshake messages, then transport messages,
 * whose plaintext goes on to the muxer. Moves what is left to the front.
 * x19 conn, x20 position, x21 the buffer, x22 bytes in it.
 */
LOCAL_FUNCTION libp2p_conn_process
    ENTER   160
    mov     x19, x0
    mov     x20, #0
1:  CONN_LIVE x19, 96
    cbz     x0, 99f
    ldr     x21, [x19, #C_RX]
    add     x21, x27, x21
    ldr     x22, [x19, #C_RX_LEN]
    sub     x23, x22, x20                   /* bytes available */
    add     x24, x21, x20                   /* their start */
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_SECURITY
    b.ne    2f
    cbz     x23, 80f
    add     x0, x19, #C_MS_STATE
    add     x2, sp, #96
    mov     x9, #C_MS_CAP
    and     x10, x24, #7
    stp     x9, x10, [x2]
    str     x23, [x2, #16]
    and     x1, x24, #-8
    bl      libp2p_ms_take
    ldp     x0, x1, [sp, #120]
    add     x20, x20, x0
    cmp     x1, #2
    b.eq    90f
    cbz     x1, 80f
    mov     x0, x19
    bl      libp2p_conn_ms
    b       1b
2:  cmp     x23, #2                         /* a Noise message: 2-byte length first */
    b.lo    80f
    ldrb    w9, [x24]
    ldrb    w10, [x24, #1]
    orr     x25, x10, x9, lsl #8
    add     x9, x25, #2
    cmp     x23, x9
    b.lo    80f
    add     x20, x20, x9
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_NOISE
    b.ne    3f
    mov     x0, x19
    add     x1, x24, #2
    mov     x2, x25
    bl      libp2p_noise_message
    cmp     x0, #2
    b.eq    91f
    cbnz    x0, 90f
    ldr     x9, [x19, #C_NS_STEP]
    cmp     x9, #2
    b.ne    1b
    mov     w9, #PH_MUXER                   /* the transport keys are ready */
    str     w9, [x19, #C_PHASE]
    str     xzr, [x19, #C_MS_LEN]
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #~(CF_SENT_HEADER | CF_GOT_HEADER)
    str     x9, [x19, #C_FLAGS]
    tst     x9, #CF_OUTBOUND
    b.eq    1b
    mov     x0, x19
    adr     x1, 444b
    add     x2, x27, #(ST_CONFIG + LIBP2P_CFG_MUXERS)
    bl      libp2p_conn_propose_muxer
    cbnz    x0, 90f
    b       1b
3:  mov     x0, x19
    add     x1, x24, #2
    mov     x2, x25
    bl      libp2p_noise_open
    cbnz    x0, 90f
    mov     x0, x19
    SCR     x1, (SC_PLAIN + LIBP2P_BL_FIXED)
    ldr     x2, [x28, #SC_PLAIN + LIBP2P_BL_COUNT]
    bl      libp2p_conn_plain
    b       1b
80:  CONN_LIVE x19, 96
    cbz     x0, 99f
    ldr     x21, [x19, #C_RX]
    add     x21, x27, x21
    ldr     x22, [x19, #C_RX_LEN]
    mov     x0, x21
    add     x1, x21, x20
    sub     x2, x22, x20
    str     x2, [x19, #C_RX_LEN]
    COPY_PACKED 96
    b       99f
90: mov     x0, x19
    mov     x1, #LIBP2P_REASON_HANDSHAKE
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_OPEN
    mov     x9, #LIBP2P_REASON_CLOSED
    csel    x1, x9, x1, eq
    b       92f
91: mov     x0, x19
    mov     x1, #LIBP2P_REASON_PEER_ID
92: CALL_CONN_CLOSE 96
99: LEAVE   160
END_FUNCTION libp2p_conn_process

/* Keep the adjacent muxer proposal image fixed. */
.p2align 4
.space 144

/* libp2p_conn_propose_muxer(conn, proposals, muxers) -> status.
 * Reserve the whole pair before publishing either transport frame. */
LOCAL_FUNCTION libp2p_conn_propose_muxer
    UNWIND_END_PROLOGUE
    ldr     x5, [x0, #C_OUT_LEN]
    cmp     x5, #(C_OUT_CAP - 34)
    b.hi    8f
    ldr     x6, [x0, #C_FLAGS]
    orr     x6, x6, #CF_SENT_HEADER
    ldr     x7, [x2]
    tst     x7, #1
    b.ne    2f
    orr     x6, x6, #CF_MPLEX_TRIED
2:  tst     x6, #CF_MPLEX_TRIED
    b.eq    3f
    add     x1, x1, #40
3:  str     x6, [x0, #C_FLAGS]
    add     x7, x5, #34
    str     x7, [x0, #C_OUT_LEN]
    add     x4, x0, #C_OUT
    add     x5, x4, x5
    mov     x3, #34
    mov     x2, #0
1:  cmp     x2, x3
    b.eq    9f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       1b
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_conn_propose_muxer
.space 16

/*
 * libp2p_conn_ms(conn): one multistream message of the connection, before Noise
 * (for /noise) or after it (for the muxer). The header comes first; then
 * the listener answers proposals and the dialer reads answers.
 * x19 conn, x20 flags, x21 phase.
 */
LOCAL_FUNCTION libp2p_conn_ms
    ENTER   16
    mov     x19, x0
    ldr     x20, [x19, #C_FLAGS]
    ldr     w21, [x19, #C_PHASE]
    tst     x20, #CF_GOT_HEADER
    b.ne    2f
    add     x0, x19, #C_MS_STATE            /* the header */
    adr     x1, 430b
    mov     x9, #MS_HEADER_LEN
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 80f
    orr     x20, x20, #CF_GOT_HEADER
    str     x20, [x19, #C_FLAGS]
    tst     x20, #CF_SENT_HEADER
    b.ne    70f
    orr     x20, x20, #CF_SENT_HEADER
    str     x20, [x19, #C_FLAGS]
    mov     x0, x19
    adr     x1, 430b
    adr     x2, 440b
    bl      libp2p_conn_out
    b       70f
2:  tst     x20, #CF_OUTBOUND
    b.ne    40f
    cmp     w21, #PH_SECURITY               /* listener */
    b.ne    20f
    add     x0, x19, #C_MS_STATE
    adr     x1, 432b
    mov     x9, #7
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 60f
    mov     x0, x19
    adr     x1, 432b
    adr     x2, 441b
    bl      libp2p_conn_out
    b       30f
20: CFG     x22, LIBP2P_CFG_MUXERS
    tst     x22, #1
    b.eq    21f
    add     x0, x19, #C_MS_STATE
    adr     x1, 433b
    mov     x9, #13
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 21f
    orr     x20, x20, #CF_YAMUX
    adr     x23, 433b
    b       22f
21: tst     x22, #2
    b.eq    60f
    add     x0, x19, #C_MS_STATE
    adr     x1, 434b
    mov     x9, #13
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 60f
    orr     x20, x20, #CF_MPLEX
    adr     x23, 434b
22: str     x20, [x19, #C_FLAGS]
    mov     x0, x19
    mov     x1, x23
    adr     x2, 442b
    bl      libp2p_conn_out
    str     xzr, [x19, #C_MS_LEN]
    mov     x0, x19
    bl      libp2p_conn_opened
    b       99f
30: str     xzr, [x19, #C_MS_LEN]           /* /noise selected */
    mov     w9, #PH_NOISE
    str     w9, [x19, #C_PHASE]
    mov     x0, x19
    bl      libp2p_noise_begin
    b       99f
40: cmp     w21, #PH_SECURITY               /* dialer */
    b.ne    41f
    add     x0, x19, #C_MS_STATE
    adr     x1, 432b
    mov     x9, #7
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 80f
    b       30b
41: tst     x20, #CF_MPLEX_TRIED
    adr     x23, 433b
    adr     x9, 434b
    csel    x23, x9, x23, ne
    add     x0, x19, #C_MS_STATE
    mov     x1, x23
    mov     x9, #13
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 42f
    tst     x20, #CF_MPLEX_TRIED
    mov     x9, #CF_YAMUX
    mov     x10, #CF_MPLEX
    csel    x9, x10, x9, ne
    orr     x20, x20, x9
    str     x20, [x19, #C_FLAGS]
    str     xzr, [x19, #C_MS_LEN]
    mov     x0, x19
    bl      libp2p_conn_opened
    b       99f
42: add     x0, x19, #C_MS_STATE            /* na: mplex next, when yamux was refused and mplex is on */
    adr     x1, 431b
    mov     x9, #3
    str     x9, [sp, #96]
    add     x2, sp, #96
    add     x3, sp, #104
    bl      libp2p_ms_is
    ldr     x0, [sp, #104]
    cbz     x0, 80f
    tst     x20, #CF_MPLEX_TRIED
    b.ne    80f
    CFG     x9, LIBP2P_CFG_MUXERS
    tst     x9, #2
    b.eq    80f
    orr     x20, x20, #CF_MPLEX_TRIED
    str     x20, [x19, #C_FLAGS]
    mov     x0, x19
    adr     x1, 434b
    adr     x2, 442b
    bl      libp2p_conn_out
    b       70f
60: mov     x0, x19                         /* not supported */
    adr     x1, 431b
    adr     x2, 443b
    bl      libp2p_conn_out
70: str     xzr, [x19, #C_MS_LEN]
    b       99f
80: mov     x0, x19
    mov     x1, #LIBP2P_REASON_HANDSHAKE
    CALL_CONN_CLOSE 96
99: LEAVE   16
END_FUNCTION libp2p_conn_ms

/* ---------------------------------------------------------------- Peers */

.p2align 4
.space 112

/* Retain the checked relative call from peer_find to compare. */
.p2align 4
.space 16

/* Find the first occupied peer slot with the ID and write its state-relative offset. */
LOCAL_FUNCTION libp2p_peer_find
    ENTER   64
    mov     x24, x0
    mov     x19, x1
    ldr     x20, [x2]
    mov     x23, x3
    ldr     x21, [x24, #ST_PEER_OFF]
    add     x21, x24, x21
    ldr     x22, [x24, #ST_PEER_COUNT]
1:  cbz     x22, 8f
    ldr     w9, [x21, #P_STATE]
    cbz     w9, 2f
    add     x0, x21, #P_ID
    ldr     x1, [x21, #P_ID_LEN]
    mov     x2, x19
    mov     x3, x20
    COMPARE_BYTES 96, 48, 48, 0, 0
    cbz     x0, 2f
    sub     x0, x21, x24
    b       9f
2:  add     x21, x21, #P_SIZE
    sub     x22, x22, #1
    b       1b
8:  mov     x0, #0
9:  str     x0, [x23]
    mov     x0, #0
    LEAVE   64
END_FUNCTION libp2p_peer_find

/* libp2p_id_less(a, alen, b, blen, result) -> status. Lengths and result are u64 buffers. */
LOCAL_FUNCTION libp2p_id_less
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x3, [x3]
    mov     x7, x4
    cmp     x1, x3
    csel    x4, x1, x3, lo
1:  cbz     x4, 2f
    ldrb    w5, [x0], #1
    ldrb    w6, [x2], #1
    cmp     w5, w6
    b.lo    7f
    b.hi    8f
    sub     x4, x4, #1
    b       1b
2:  cmp     x1, x3
    b.lo    7f
8:  mov     x5, #0
    b       9f
7:  mov     x5, #1
9:  str     x5, [x7]
    mov     x0, #0
    ret
END_FUNCTION libp2p_id_less

/* Count matching open records in the bounded connection table. */
LOCAL_FUNCTION libp2p_peer_conns
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_CONN_OFF]
    ldr     x4, [x0, #ST_CONN_COUNT]
    ldr     x5, [x1]
    mov     x6, #0
1:  cbz     x4, 9f
    add     x7, x0, x3
    ldr     w8, [x7, #C_PHASE]
    cmp     w8, #PH_OPEN
    b.ne    2f
    ldr     x8, [x7, #C_PEER]
    cmp     x8, x5
    b.ne    2f
    add     x6, x6, #1
2:  add     x3, x3, #C_SIZE
    sub     x4, x4, #1
    b       1b
9:  str     x6, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_peer_conns

/* Search a bounded connection table for the first matching state-relative offset. */
LOCAL_FUNCTION libp2p_peer_other
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_CONN_OFF]
    ldr     x4, [x0, #ST_CONN_COUNT]
    ldp     x5, x6, [x1]
1:  cbz     x4, 8f
    cmp     x3, x6
    b.eq    2f
    add     x7, x0, x3
    ldr     w8, [x7, #C_PHASE]
    cmp     w8, #PH_OPEN
    b.ne    2f
    ldr     x8, [x7, #C_PEER]
    cmp     x8, x5
    b.ne    2f
    b       9f
2:  add     x3, x3, #C_SIZE
    sub     x4, x4, #1
    b       1b
8:  mov     x3, #0
9:  str     x3, [x2]
    mov     x0, #0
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
 * x19 conn, x20 peer, x21 other conn, x22 peer index.
 */
LOCAL_FUNCTION libp2p_peer_bind
    ENTER   192
    mov     x19, x0
    ldr     x9, [x19, #C_EXP_ID_LEN]
    cbz     x9, 1f
    add     x0, x19, #C_EXP_ID
    mov     x1, x9
    add     x2, x19, #C_RID
    ldr     x3, [x19, #C_RID_LEN]
    /* These local slots become live only after both comparisons. */
    COMPARE_BYTES 96, 48, 48, 0, 0
    cbz     x0, 81f
1:  add     x0, x27, #ST_PEER_ID
    ldr     x1, [x27, #ST_PEER_ID_LEN]
    add     x2, x19, #C_RID
    ldr     x3, [x19, #C_RID_LEN]
    COMPARE_BYTES 96, 48, 48, 0, 0
    cbnz    x0, 81f
    mov     x0, x27
    add     x1, x19, #C_RID
    add     x2, x19, #C_RID_LEN
    add     x3, sp, #96
    bl      libp2p_peer_find
    ldr     x20, [sp, #96]
    cbz     x20, 4f
    add     x20, x27, x20
    ldr     w9, [x20, #P_STATE]
    cmp     w9, #PS_CONNECTED
    b.ne    3f
    ldr     x9, [x20, #P_CONN]              /* a second connection to the peer */
    TABLE   x10, ST_CONN_OFF
    mov     x11, #C_SIZE
    madd    x21, x9, x11, x10
    ldr     x9, [x19, #C_FLAGS]
    ldr     x10, [x21, #C_FLAGS]
    eor     x11, x9, x10
    tst     x11, #CF_OUTBOUND
    b.eq    84f                             /* same dialer */
    add     x0, x27, #ST_PEER_ID            /* is our ID the smaller? */
    add     x1, x27, #ST_PEER_ID_LEN
    add     x2, x19, #C_RID
    add     x3, x19, #C_RID_LEN
    add     x4, sp, #96
    bl      libp2p_id_less
    ldr     x0, [sp, #96]
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #CF_OUTBOUND            /* 1 when we dialled the new one */
    cmp     x0, x9
    b.ne    82f                             /* the old one has the smaller dialer */
    TABLE   x9, ST_PEER_OFF                 /* the new one stays: the old one ends, with any secondary connections */
    sub     x22, x20, x9
    mov     x10, #P_SIZE
    udiv    x22, x22, x10
85: PEER_OTHER x22, x21, 96
    cbz     x0, 86f
    add     x0, x27, x0
    mov     x1, #LIBP2P_REASON_DUPLICATE
    CALL_CONN_CLOSE 96
    b       85b
86: mov     x0, x21
    mov     x1, #LIBP2P_REASON_DUPLICATE
    CALL_CONN_CLOSE 96
    mov     x0, x27
    add     x1, x19, #C_RID
    add     x2, x19, #C_RID_LEN
    add     x3, sp, #96
    bl      libp2p_peer_find
    ldr     x20, [sp, #96]
    cbz     x20, 4f
    add     x20, x27, x20
3:  ldr     w9, [x20, #P_GEN]               /* a retained peer comes back */
    add     w9, w9, #1
    str     w9, [x20, #P_GEN]
    mov     w9, #PS_CONNECTED
    str     w9, [x20, #P_STATE]
    b       5f
4:  ALLOC_SLOT ST_PEER_OFF, ST_PEER_COUNT, P_SIZE
    mov     x20, x0
    cbnz    x20, 41f
    ldr     x9, [x27, #ST_TOPIC_COUNT]
    lsl     x9, x9, #3
    ldr     x10, [x27, #ST_PEER_COUNT]
    stp     x9, x10, [sp, #96]
    add     x0, sp, #96
    TABLE   x1, ST_PT_OFF
    TABLE   x2, ST_PEER_OFF
    add     x3, sp, #112
    bl      libp2p_peer_evict
    ldr     x0, [sp, #112]
    cbz     x0, 83f
    ALLOC_SLOT ST_PEER_OFF, ST_PEER_COUNT, P_SIZE
    mov     x20, x0
    cbz     x20, 83f
41: add     x0, x20, #P_ID
    add     x1, x19, #C_RID
    ldr     x2, [x19, #C_RID_LEN]
    str     x2, [x20, #P_ID_LEN]
    COPY_DIRECT (96 + 32), x20, x19, P_SIZE, C_SIZE
5:  TABLE   x9, ST_CONN_OFF                 /* fill in the peer */
    sub     x9, x19, x9
    mov     x10, #C_SIZE
    udiv    x9, x9, x10
    str     x9, [x20, #P_CONN]
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #CF_OUTBOUND
    str     x9, [x20, #P_FLAGS]
    mov     x9, #NONE
    str     x9, [x20, #P_GS_OUT]
    str     x9, [x20, #P_GS_IN]
    add     x0, x20, #P_IP
    add     x1, x19, #C_ADDR + LIBP2P_ADDR_IP
    mov     x2, #16
    COPY_DIRECT (96 + 32), x20, x19, P_SIZE, C_SIZE
    ldr     x9, [x19, #C_ADDR + LIBP2P_ADDR_FAMILY]
    str     x9, [x20, #P_IP_FAMILY]
    TABLE   x9, ST_PEER_OFF
    sub     x9, x20, x9
    mov     x10, #P_SIZE
    udiv    x9, x9, x10
    str     x9, [x19, #C_PEER]
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_REPORTED
    str     x9, [x19, #C_FLAGS]
    mov     x0, #LIBP2P_ACTION_PEER_CONNECTED
    mov     x1, #LIBP2P_ACT_PC_SIZE
    APPEND_ACTION 96
    cbz     x0, 6f
    mov     x21, x0
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, x20, 96
    str     x0, [x21, #LIBP2P_ACT_PEER]
    ldr     x9, [x19, #C_TAG]
    str     x9, [x21, #LIBP2P_ACT_PC_TAG]
    ldr     x9, [x19, #C_FLAGS]
    and     x9, x9, #CF_OUTBOUND
    str     x9, [x21, #LIBP2P_ACT_PC_DIRECTION]
    add     x0, x21, #LIBP2P_ACT_PC_ADDR
    add     x1, x19, #C_ADDR
    mov     x2, #LIBP2P_ADDR_SIZE
    COPY_DIRECT (96 + 32), x21, x19, LIBP2P_ACT_PC_SIZE, C_SIZE
    ldr     x2, [x20, #P_ID_LEN]
    str     x2, [x21, #LIBP2P_ACT_PC_ID_LEN]
    add     x0, x21, #LIBP2P_ACT_PC_ID
    add     x1, x20, #P_ID
    COPY_DIRECT (96 + 32), x21, x20, LIBP2P_ACT_PC_SIZE, P_SIZE
    ldr     x9, [x19, #C_FLAGS]             /* LIBP2P_QUIC for a QUIC connection */
    ubfx    x9, x9, #10, #1
    str     x9, [x21, #LIBP2P_ACT_PC_TRANSPORT]
6:  ldr     x9, [x19, #C_PEER]
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gossip_peer_up
    b       99f
84: tst     x9, #CF_OUTBOUND                /* we dialled the peer again: the new one ends */
    b.ne    82f
    TABLE   x9, ST_PEER_OFF                 /* the peer dialled us again: a secondary connection */
    sub     x9, x20, x9
    mov     x10, #P_SIZE
    udiv    x9, x9, x10
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    bl      libp2p_peer_conns
    ldr     x9, [sp, #104]
    cmp     x9, #LIBP2P_PEER_CONNS
    b.hs    82f
    ldr     x9, [sp, #96]
    str     x9, [x19, #C_PEER]
    ldr     x9, [x19, #C_FLAGS]
    orr     x9, x9, #CF_REPORTED
    str     x9, [x19, #C_FLAGS]
    b       99f
81: mov     x0, x19
    mov     x1, #LIBP2P_REASON_PEER_ID
    CALL_CONN_CLOSE 96
    b       99f
82: mov     x0, x19
    mov     x1, #LIBP2P_REASON_DUPLICATE
    CALL_CONN_CLOSE 96
    b       99f
83: mov     x0, x19
    mov     x1, #LIBP2P_REASON_LIMIT
    CALL_CONN_CLOSE 96
99: LEAVE   192
END_FUNCTION libp2p_peer_bind
.endm

/* Preserve the independently verified Mplex jump displacement. */
.p2align 4
.space 0x1b0

/* A released peer owns one contiguous row of 64-byte topic entries.
 * Marshal the row length in u64 words in the caller's first local slot. */
.macro RELEASE_PEER peer
    TABLE   x9, ST_PEER_OFF
    sub     x9, \peer, x9
    mov     x10, #P_SIZE
    udiv    x9, x9, x10
    ldr     x10, [x27, #ST_TOPIC_COUNT]
    lsl     x10, x10, #3
    mul     x9, x9, x10
    TABLE   x1, ST_PT_OFF
    add     x1, x1, x9, lsl #3
    str     x10, [sp, #96]
    add     x0, sp, #96
    mov     x2, \peer
    bl      libp2p_peer_release
.endm

/* libp2p_peer_evict(shape, rows, peers, released) -> status.
 * Search backwards, replacing ties so the first retained minimum wins.
 * The output is the one-based slot, or zero. Pass the selected peer and
 * its topic row to peer_release for clearing. */
LOCAL_FUNCTION libp2p_peer_evict
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x4, [x0, #8]
    mov     x5, #0
    mov     x6, #-1
    mov     x7, #P_SIZE
1:  cbz     x4, 3f
    sub     x4, x4, #1
    madd    x8, x4, x7, x2
    ldr     w9, [x8, #P_STATE]
    cmp     w9, #PS_RETAINED
    b.ne    1b
    ldr     x9, [x8, #P_EXPIRE]
    cmp     x9, x6
    b.hi    1b
    mov     x6, x9
    add     x5, x4, #1
    b       1b
3:  str     x5, [x3]
    cbz     x5, 4f
    sub     x5, x5, #1
    madd    x2, x5, x7, x2
    ldr     x4, [x0]
    mul     x4, x4, x5
    add     x1, x1, x4, lsl #3
    bl      libp2p_peer_release
4:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer_evict

/* Preserve the layout of the following helpers. */
.p2align 4
.space 80

/* libp2p_peer_release(words, row, peer) -> status.
 * Clear the peer state field and every word of this peer's topic row. */
LOCAL_FUNCTION libp2p_peer_release
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    str     wzr, [x2, #P_STATE]
    mov     x2, #0
1:  cmp     x2, x3
    b.eq    2f
    str     xzr, [x1]
    add     x1, x1, #8
    add     x2, x2, #1
    b       1b
2:  mov     x0, #0
    ret
END_FUNCTION libp2p_peer_release

/* libp2p_peer_down(state, request, actions) -> status.
 * Borrow the first five request words for GossipPeerDown. The last gives
 * the state-relative peer offset. Publish its old generation before reuse. */
.macro EMIT_PEER_DOWN
LOCAL_FUNCTION libp2p_peer_down
    stp     x29, x30, [sp, #-96]!
    UNWIND_SAVE_FPLR_X 96
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    ldr     x3, [x1, #40]
    add     x3, x0, x3
    stp     x2, x3, [sp, #32]
    bl      libp2p_gossip_peer_down
    mov     x4, #LIBP2P_ACT_PD_SIZE
    mov     x5, #LIBP2P_ACTION_PEER_DISCONNECTED
    stp     x4, x5, [sp, #48]
    ldr     x0, [sp, #32]
    add     x1, sp, #48
    bl      libp2p_action
    cbnz    x0, 1f
    ldp     x2, x1, [sp, #32]
    ldr     x3, [x2, #LIBP2P_BL_COUNT]
    add     x2, x2, x3
    sub     x2, x2, #(LIBP2P_ACT_PD_SIZE - LIBP2P_BL_FIXED)
    ldr     x3, [sp, #24]
    ldr     x3, [x3]
    ldr     x4, [x1, #P_GEN]
    lsl     x4, x4, #32
    add     x4, x4, x3
    ldr     x5, [x1, #P_ID_LEN]
    stp     x4, x5, [x2, #LIBP2P_ACT_PEER]
    mov     x3, #48
    stp     xzr, x3, [sp, #48]
    stp     x3, xzr, [sp, #64]
    stp     xzr, x5, [sp, #80]
    add     x0, sp, #48
    add     x1, x1, #P_ID
    add     x2, x2, #LIBP2P_ACT_PD_ID
    bl      libp2p_copy
1:  ldp     x0, x1, [sp, #16]
    ldr     x2, [sp, #40]
    mov     x3, #NONE
    str     x3, [x2, #P_CONN]
    stp     x3, x3, [x2, #P_GS_OUT]
    ldr     x3, [x0, #(ST_CONFIG + LIBP2P_CFG_SCORING)]
    ldr     x4, [x0, #(ST_CONFIG + LIBP2P_CFG_RETAIN_SCORE_MS)]
    cbz     x3, 2f
    cbz     x4, 2f
    ldr     x3, [x1, #8]
    add     x3, x3, x4
    str     x3, [x2, #P_EXPIRE]
    ldr     x3, [x2, #P_GEN]
    add     x3, x3, #1
    and     x3, x3, #0xffffffff
    mov     x4, #(PS_RETAINED << 32)
    add     x3, x3, x4
    str     x3, [x2, #P_GEN]
    b       9f
2:  ldp     x3, x4, [x1, #16]
    lsl     x3, x3, #3
    str     x3, [sp, #48]
    add     x1, x0, x4
    add     x0, sp, #48
    bl      libp2p_peer_release
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #96
    UNWIND_RESTORE_FPLR_X 96
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer_down
.endm
.p2align 4
.space 464
