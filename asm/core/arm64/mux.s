/*
 * Muxers of the ARM64 core: yamux (/yamux/1.0.0) and mplex (/mplex/6.7.0)
 * frame parsing, frame output, and the drain of queued bytes into SEND
 * actions. Included by libp2p.s.
 */

/* yamux frame types and flags. */
.set YT_DATA, 0
.set YT_WINDOW, 1
.set YT_PING, 2
.set YT_GOAWAY, 3
.set YF_SYN, 1
.set YF_ACK, 2
.set YF_FIN, 4
.set YF_RST, 8

/* mplex flags. */
.set MP_NEW, 0
.set MP_MSG_RECEIVER, 1
.set MP_MSG_INITIATOR, 2
.set MP_CLOSE_RECEIVER, 3
.set MP_CLOSE_INITIATOR, 4
.set MP_RESET_RECEIVER, 5
.set MP_RESET_INITIATOR, 6

/* libp2p_mux_feed(conn, p, n) -> the bytes the muxer of the connection took. */
LOCAL_FUNCTION libp2p_mux_feed
    ENTER   0
    ldr     x9, [x0, #C_FLAGS]
    tst     x9, #CF_YAMUX
    b.eq    1f
    bl      libp2p_yamux_feed
    b       9f
1:  bl      libp2p_mplex_feed
9:  LEAVE   0
END_FUNCTION libp2p_mux_feed

/*
 * libp2p_mux_data(conn, p, n) -> n: data bytes of the current frame go to its
 * stream (with the yamux window counted); when the frame ends, its flags
 * act.
 */
.macro END_MUX_FRAME
    sub     x9, x19, x27
    str     x9, [sp, #272]
    str     xzr, [sp, #280]
    ldr     x9, [x19, #C_MX_STREAM]
    cmn     x9, #1
    b.eq    85f
    ldr     x10, [x27, #ST_STREAM_OFF]
    mov     x11, #S_SIZE
    madd    x9, x9, x11, x10
    add     x0, x27, x9
    ldr     w10, [x0, #S_USED]
    cbz     w10, 85f
    str     x10, [sp, #280]
    PACK_KILL
    mov     x9, #NONE
    str     x9, [x1, #128]
85: mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_mux_end_frame
.endm

.macro EMIT_MUX_DATA
LOCAL_FUNCTION libp2p_mux_data
    ENTER   192
    mov     x19, x0
    mov     x20, x1
    ldr     x9, [x19, #C_MX_REMAIN]
    cmp     x2, x9
    csel    x21, x2, x9, lo
    sub     x9, x9, x21
    str     x9, [x19, #C_MX_REMAIN]
    ldr     x9, [x19, #C_MX_STREAM]
    cmn     x9, #1
    b.eq    2f
    mov     x0, x9
    STREAM_AT 96
    mov     x22, x0
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_YAMUX
    b.eq    1f
    ldr     x9, [x22, #S_RECV_WIN]
    sub     x9, x9, x21
    str     x9, [x22, #S_RECV_WIN]
    ldr     x9, [x22, #S_RECV_PEND]
    add     x9, x9, x21
    str     x9, [x22, #S_RECV_PEND]
1:  mov     x0, x22
    mov     x1, x20
    mov     x2, x21
    bl      libp2p_stream_data
2:  ldr     x9, [x19, #C_MX_REMAIN]
    cbnz    x9, 9f
    END_MUX_FRAME
9:  mov     x0, x21
    LEAVE   192
END_FUNCTION libp2p_mux_data
.endm
.p2align 4
.space 224

/* Finish a frame using the explicit state, packed stream snapshot and
 * action list. Release observes the already cleared current-stream field. */
.macro EMIT_MUX_END_FRAME
LOCAL_FUNCTION libp2p_mux_end_frame
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1, #176]
    add     x3, x0, x3
    mov     x4, #NONE
    str     x4, [x3, #C_MX_STREAM]
    ldr     x4, [x1, #184]
    cbz     x4, 9f
    ldr     x4, [x3, #C_MX_FLAGS]
    tbnz    x4, #3, 8f
    tbz     x4, #2, 9f
    ldr     x3, [x1]
    add     x0, x0, x3
    add     x3, x1, #160
    add     x1, x2, #0
    add     x2, x3, #0
    bl      libp2p_stream_remote_fin
    b       9f
8:  bl      libp2p_stream_kill
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mux_end_frame
.endm
.p2align 4
.space 208

/* libp2p_mux_find(state, query, result) -> status.
 * Query contains the connection head, stream ID and opening side.
 * The result is a state offset, zero for a miss. */
LOCAL_FUNCTION libp2p_mux_find
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_STREAM_OFF]
    ldr     x4, [x1]
    ldr     x5, [x1, #8]
    ldr     x6, [x1, #16]
    mov     x7, #S_SIZE
    mov     x11, #NONE
1:  cmp     x4, x11
    b.eq    8f
    madd    x8, x4, x7, x3
    add     x9, x0, x8
    ldr     x10, [x9, #S_ID]
    cmp     x10, x5
    b.ne    2f
    ldr     x10, [x9, #S_FLAGS]
    and     x10, x10, #SF_LOCAL
    cmp     x10, x6
    b.eq    9f
2:  ldr     x4, [x9, #S_NEXT]
    b       1b
8:  mov     x8, #0
9:  str     x8, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_mux_find

/* The frame holds the query and separate result in 32 local bytes. */
.macro MUX_FIND
    ldr     x9, [x19, #C_STREAM_HEAD]
    stp     x9, x20, [sp, #96]
    str     x2, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #120
    bl      libp2p_mux_find
    ldr     x0, [sp, #120]
    cbz     x0, 98f
    add     x0, x27, x0
98:
.endm

/* libp2p_mux_rst(queue, input): append the u32 reset word if the queue has room. */
LOCAL_FUNCTION libp2p_mux_rst
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    cmp     x2, #6
    b.hs    9f
    ldr     w1, [x1]
    add     x3, x0, #(C_RST_IDS - C_RSTS)
    str     w1, [x3, x2, lsl #2]
    add     x2, x2, #1
    str     x2, [x0]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_mux_rst

/* libp2p_mux_error(state, selection, actions, now) -> status.
 * Load the connection offset and close with LIBP2P_REASON_CLOSED. */
LOCAL_FUNCTION libp2p_mux_error
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x4, [x1, #0]
    mov     x5, #7
    str     x5, [sp, #16]
    str     x4, [sp, #24]
    add     x1, sp, #16
    bl      libp2p_conn_close
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mux_error
.p2align 4
.space 48

.macro CALL_MUX_ERROR
    sub     x9, x19, x27
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_mux_error
.endm

/* ---------------------------------------------------------------- yamux input */

/* libp2p_yamux_feed(conn, p, n) -> bytes taken: frame data, or header bytes; a whole header is handled. */
LOCAL_FUNCTION libp2p_yamux_feed
    ENTER   160
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x9, [x19, #C_MX_REMAIN]
    cbz     x9, 1f
    bl      libp2p_mux_data
    b       9f
1:  ldr     x22, [x19, #C_MX_HLEN]
    mov     x9, #12
    sub     x9, x9, x22
    cmp     x21, x9
    csel    x23, x21, x9, lo
    add     x0, x19, #C_MX_HDR
    add     x0, x0, x22
    mov     x1, x20
    mov     x2, x23
    COPY_PACKED 96
    add     x22, x22, x23
    str     x22, [x19, #C_MX_HLEN]
    cmp     x22, #12
    b.lo    8f
    str     xzr, [x19, #C_MX_HLEN]
    sub     x9, x19, x27
    str     x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_yamux_frame
8:  mov     x0, x23
9:  LEAVE   160
END_FUNCTION libp2p_yamux_feed

.macro EMIT_YAMUX_FRAME
/* libp2p_yamux_frame(state, request, actions, now) -> status.
 * The selection holds the connection offset. Read 12 big-endian header bytes. */
LOCAL_FUNCTION libp2p_yamux_frame
    stp     x29, x30, [sp, #-256]!
    UNWIND_SAVE_FPLR_X 256
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    str     x1, [sp, #56]
    ldr     x4, [x1, #0]
    str     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x7, [x4, #1432]
    mov     x5, x7
    and     x5, x5, #255
    cmp     x5, #0
    b.ne    842f
    mov     x5, x7
    lsr     x5, x5, #8
    and     x5, x5, #255
    str     x5, [sp, #104]
    mov     x5, x7
    lsr     x5, x5, #16
    and     x5, x5, #255
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #24
    and     x6, x6, #255
    orr     x5, x5, x6
    str     x5, [sp, #112]
    mov     x5, x7
    lsr     x5, x5, #32
    and     x5, x5, #255
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #40
    and     x6, x6, #255
    orr     x5, x5, x6
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #48
    and     x6, x6, #255
    orr     x5, x5, x6
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #56
    orr     x5, x5, x6
    str     x5, [sp, #72]
    ldr     x7, [x4, #1440]
    mov     x5, x7
    and     x5, x5, #255
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #8
    and     x6, x6, #255
    orr     x5, x5, x6
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #16
    and     x6, x6, #255
    orr     x5, x5, x6
    lsl     x5, x5, #8
    mov     x6, x7
    lsr     x6, x6, #24
    and     x6, x6, #255
    orr     x5, x5, x6
    str     x5, [sp, #40]
    ldr     x6, [sp, #104]
    cmp     x6, #2
    b.eq    837f
    cmp     x6, #2
    b.hs    842f
    ldr     x5, [sp, #72]
    cmp     x5, #0
    b.eq    842f
    ldr     x6, [sp, #48]
    str     x6, [sp, #64]
    ldr     x5, [sp, #112]
    and     x5, x5, #1
    mov     x6, #1
    sub     x6, x6, x5
    str     x6, [sp, #80]
    add     x1, sp, #64
    add     x2, sp, #88
    bl      libp2p_yamux_stream
    ldr     x5, [sp, #88]
    cmn     x5, #1
    b.eq    842f
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x6, [sp, #112]
    str     x6, [x4, #1480]
    cmp     x5, #0
    b.eq    836f
    add     x1, sp, #88
    add     x2, sp, #96
    bl      libp2p_stream_index
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x3, [sp, #96]
    str     x3, [x4, #1464]
    ldr     x5, [sp, #88]
    add     x5, x5, x0
    ldr     x6, [sp, #40]
    ldr     x7, [sp, #104]
    cmp     x7, #0
    b.ne    831f
    ldr     x7, [x5, #72]
    cmp     x7, x6
    b.hs    830f
    b       842f

/* Accept data inside the receive window. */
830:
    str     x6, [x4, #1472]
    cmp     x6, #0
    b.ne    843f
    b       832f

/* Add credit to the send window. */
831:
    ldr     x7, [x5, #64]
    add     x7, x7, x6
    str     x7, [x5, #64]

/* Handle FIN or RST when no payload remains. */
832:
    ldr     x5, [sp, #88]
    str     x5, [sp, #64]
    add     x5, x5, x0
    ldr     x6, [sp, #48]
    str     x6, [sp, #240]
    mov     x6, #1
    str     x6, [sp, #248]
    ldr     x6, [x5, #0]
    lsl     x6, x6, #32
    orr     x6, x6, x3
    str     x6, [sp, #224]
    mov     x6, #7
    str     x6, [sp, #232]
    ldr     x6, [x4, #1480]
    and     x6, x6, #8
    cmp     x6, #0
    b.eq    835f
    str     x3, [sp, #88]
    mov     x3, x5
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
    ldr     x6, [x3, #24]
    str     x6, [sp, #128]
    ldr     x6, [x3, #96]
    str     x6, [sp, #136]
    ldr     x6, [x3, #104]
    str     x6, [sp, #144]
    ldr     x6, [x3, #0]
    lsl     x6, x6, #32
    lsr     x6, x6, #32
    str     x6, [sp, #152]
    mov     x6, #-1
    str     x6, [sp, #192]
    ldr     x7, [x3, #120]
    str     x7, [sp, #168]
    ldr     x5, [x0, #1312]
    cmn     x7, #1
    b.eq    833f
    mov     x6, #368
    mul     x7, x7, x6
    add     x7, x7, x5
    add     x7, x7, #112
    str     x7, [sp, #104]

/* The next link points back through this slot. */
833:
    ldr     x7, [x3, #112]
    str     x7, [sp, #160]
    mov     x6, #0
    str     x6, [sp, #112]
    cmn     x7, #1
    b.eq    834f
    mov     x6, #368
    mul     x7, x7, x6
    add     x7, x7, x5
    add     x7, x7, #120
    str     x7, [sp, #112]

/* Only GossipSub streams carry peer links. */
834:
    mov     x6, #0
    str     x6, [sp, #120]
    ldr     x6, [x3, #32]
    sub     x6, x6, #1
    cmp     x6, #2
    b.hs    835f
    ldr     x6, [x3, #56]
    cmn     x6, #1
    b.eq    835f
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

/* Detach the slot and apply the frame flags. */
835:
    add     x1, sp, #64
    ldr     x2, [sp, #24]
    bl      libp2p_mux_end_frame
    b       843f

/* Discard unclaimed data and clear the current index. */
836:
    mov     x5, #-1
    str     x5, [x4, #1464]
    ldr     x6, [sp, #104]
    cmp     x6, #0
    b.ne    843f
    ldr     x6, [sp, #40]
    str     x6, [x4, #1472]
    b       843f

/* Queue the opaque ping value only for SYN with capacity. */
837:
    ldr     x6, [sp, #112]
    and     x6, x6, #1
    cmp     x6, #0
    b.eq    843f
    ldr     x6, [x4, #1496]
    cmp     x6, #4
    b.hs    843f
    cmp     x6, #2
    b.hs    839f
    cmp     x6, #0
    b.ne    838f
    ldr     x7, [x4, #1504]
    lsr     x7, x7, #32
    lsl     x7, x7, #32
    orr     x7, x7, x5
    str     x7, [x4, #1504]
    b       841f

/* Write ping 1 and preserve ping 0. */
838:
    ldr     x7, [x4, #1504]
    lsl     x7, x7, #32
    lsr     x7, x7, #32
    lsl     x5, x5, #32
    orr     x7, x7, x5
    str     x7, [x4, #1504]
    b       841f

/* Use the second pair of ping slots. */
839:
    cmp     x6, #2
    b.ne    840f
    ldr     x7, [x4, #1512]
    lsr     x7, x7, #32
    lsl     x7, x7, #32
    orr     x7, x7, x5
    str     x7, [x4, #1512]
    b       841f

/* Write ping 3 and preserve ping 2. */
840:
    ldr     x7, [x4, #1512]
    lsl     x7, x7, #32
    lsr     x7, x7, #32
    lsl     x5, x5, #32
    orr     x7, x7, x5
    str     x7, [x4, #1512]

/* Publish the new count. */
841:
    add     x6, x6, #1
    str     x6, [x4, #1496]
    b       843f

/* End the connection for GO_AWAY or protocol error. */
842:
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #56]
    ldr     x2, [sp, #24]
    ldr     x3, [sp, #32]
    bl      libp2p_mux_error

/* Return success after recording any required action. */
843:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #256
    UNWIND_RESTORE_FPLR_X 256
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_yamux_frame
.endm
.p2align 4
.space 352

/*
 * libp2p_yamux_stream(state, request, out) returns status zero.
 * Request words are connection offset, stream ID, and first side (0 for SYN,
 * 1 otherwise). Return a stream offset, zero to drop or NONE for an error.
 * The query starts with the list head. Replacing it with the connection
 * offset converts the peer-side query into the stream allocation request.
 */
LOCAL_FUNCTION libp2p_yamux_stream
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ldr     x3, [x1]
    add     x3, x0, x3
    str     x3, [sp, #64]
    ldr     x4, [x3, #C_STREAM_HEAD]
    str     x4, [sp, #40]
    ldr     x4, [x1, #8]
    str     x4, [sp, #48]
    ldr     x4, [x1, #16]
    str     x4, [sp, #56]
    add     x1, sp, #40
    bl      libp2p_mux_find
    ldr     x2, [sp, #32]
    ldr     x3, [x2]
    ldr     x4, [sp, #56]
    cbz     x4, 1f
    cbnz    x3, 9f
    str     xzr, [sp, #56]
    ldr     x0, [sp, #16]
    add     x1, sp, #40
    bl      libp2p_mux_find
    b       9f
1:  cbnz    x3, 8f
    ldr     x3, [sp, #64]
    ldr     x4, [x3, #C_FLAGS]
    ldr     x5, [sp, #48]
    eor     x4, x4, x5
    and     x4, x4, #1
    cbz     x4, 8f
    ldr     x4, [x3, #C_BACKLOG]
    cmp     x4, #LIBP2P_YAMUX_BACKLOG
    b.hs    7f
    add     x4, x4, #1
    str     x4, [sp, #72]
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x4, [x1]
    str     x4, [sp, #40]
    add     x1, sp, #40
    bl      libp2p_stream_new
    ldr     x2, [sp, #32]
    ldr     x3, [x2]
    cbz     x3, 7f
    ldr     x0, [sp, #16]
    add     x3, x0, x3
    mov     x4, #SF_ACK
    str     x4, [x3, #S_FLAGS]
    ldr     x3, [sp, #64]
    ldr     x4, [sp, #72]
    str     x4, [x3, #C_BACKLOG]
    b       9f
7:  ldr     x0, [sp, #64]
    add     x0, x0, #C_RSTS
    add     x1, sp, #48
    bl      libp2p_mux_rst
    b       9f
8:  mov     x4, #NONE
    str     x4, [x2]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_yamux_stream
.p2align 4
.space 80

/* ---------------------------------------------------------------- mplex input */

/*
 * libp2p_mplex_feed(conn, p, n) -> bytes taken: message data, or header bytes
 * one at a time until both varints of the header are whole.
 */
LOCAL_FUNCTION libp2p_mplex_feed
    ENTER   48
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x9, [x19, #C_MX_REMAIN]
    cbz     x9, 1f
    bl      libp2p_mux_data
    b       9f
1:  ldr     x22, [x19, #C_MX_HLEN]
    mov     x23, #0
2:  cmp     x23, x21
    b.hs    8f
    cmp     x22, #20
    b.hs    80f
    ldrb    w9, [x20, x23]
    add     x10, x19, #C_MX_HDR
    strb    w9, [x10, x22]
    add     x22, x22, #1
    add     x23, x23, #1
    str     x22, [x19, #C_MX_HLEN]
    add     x0, x19, #C_MX_HDR
    add     x1, x0, x22
    VARINT_GET
    cmn     x1, #1
    b.eq    80f
    cbz     x1, 2b
    mov     x24, x0
    add     x0, x19, #C_MX_HDR
    add     x0, x0, x1
    add     x1, x19, #C_MX_HDR
    add     x1, x1, x22
    VARINT_GET
    cmn     x1, #1
    b.eq    80f
    cbz     x1, 2b
    str     xzr, [x19, #C_MX_HLEN]
    sub     x9, x19, x27
    stp     x9, x24, [sp, #96]
    str     x0, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_mplex_frame
    b       8f
80: CALL_MUX_ERROR
8:  mov     x0, x23
9:  LEAVE   48
END_FUNCTION libp2p_mplex_feed

.macro EMIT_MPLEX_FRAME
/* libp2p_mplex_frame(state, request, actions, now) -> status.
 * The request holds the connection offset, header and payload length. */
LOCAL_FUNCTION libp2p_mplex_frame
    stp     x29, x30, [sp, #-256]!
    UNWIND_SAVE_FPLR_X 256
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    str     x1, [sp, #56]
    ldr     x4, [x1, #0]
    str     x4, [sp, #48]
    ldr     x5, [x1, #16]
    mov     x6, #1
    lsl     x6, x6, #20
    add     x6, x6, #1
    cmp     x5, x6
    b.hs    837f
    ldr     x6, [x1, #8]
    lsr     x6, x6, #31
    cmp     x6, #0
    b.ne    837f
    ldr     x6, [x1, #8]
    and     x6, x6, #7
    cmp     x6, #7
    b.eq    837f
    add     x4, x4, x0
    str     x5, [x4, #1472]
    mov     x7, #-1
    str     x7, [x4, #1464]
    mov     x7, #0
    str     x7, [x4, #1480]
    ldr     x5, [x4, #1520]
    str     x5, [sp, #64]
    ldr     x5, [x1, #8]
    lsr     x5, x5, #3
    str     x5, [sp, #72]
    and     x6, x6, #1
    str     x6, [sp, #80]
    add     x1, sp, #64
    add     x2, sp, #88
    bl      libp2p_mux_find
    ldr     x1, [sp, #56]
    ldr     x5, [x1, #8]
    and     x5, x5, #7
    ldr     x4, [sp, #88]
    cmp     x5, #0
    b.ne    830f
    cmp     x4, #0
    b.ne    837f
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    str     x4, [sp, #64]
    add     x1, sp, #64
    add     x2, sp, #88
    bl      libp2p_stream_new
    ldr     x4, [sp, #88]
    cmp     x4, #0
    b.ne    838f
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x1, [sp, #56]
    ldr     x5, [x1, #8]
    add     x5, x5, #5
    str     x5, [sp, #64]
    add     x4, x4, #1632
    str     x4, [sp, #72]
    ldr     x0, [sp, #72]
    add     x1, sp, #64
    bl      libp2p_mux_rst
    b       838f

/* Message, close or reset. Ignore a missing stream. */
830:
    cmp     x4, #0
    b.eq    838f
    ldr     x0, [sp, #16]
    add     x1, sp, #88
    add     x2, sp, #96
    bl      libp2p_stream_index
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #48]
    add     x4, x4, x0
    ldr     x3, [sp, #96]
    str     x3, [x4, #1464]
    ldr     x1, [sp, #56]
    ldr     x5, [x1, #8]
    and     x5, x5, #7
    cmp     x5, #3
    b.hs    831f
    ldr     x6, [x1, #16]
    cmp     x6, #0
    b.ne    838f
    mov     x6, #-1
    str     x6, [x4, #1464]
    b       838f

/* Store FIN for Close or RST for Reset. Defer until the data is consumed. */
831:
    cmp     x5, #5
    b.hs    832f
    mov     x6, #4
    b       833f

/* Reset on either side. */
832:
    mov     x6, #8

/* For an empty signal, finish the stream now. */
833:
    str     x6, [x4, #1480]
    ldr     x6, [x1, #16]
    cmp     x6, #0
    b.ne    838f
    ldr     x5, [sp, #88]
    str     x5, [sp, #64]
    add     x5, x5, x0
    ldr     x6, [sp, #48]
    str     x6, [sp, #240]
    mov     x6, #1
    str     x6, [sp, #248]
    ldr     x6, [x5, #0]
    lsl     x6, x6, #32
    orr     x6, x6, x3
    str     x6, [sp, #224]
    mov     x6, #7
    str     x6, [sp, #232]
    ldr     x6, [x4, #1480]
    cmp     x6, #4
    b.eq    836f
    str     x3, [sp, #88]
    mov     x3, x5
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
    ldr     x6, [x3, #24]
    str     x6, [sp, #128]
    ldr     x6, [x3, #96]
    str     x6, [sp, #136]
    ldr     x6, [x3, #104]
    str     x6, [sp, #144]
    ldr     x6, [x3, #0]
    lsl     x6, x6, #32
    lsr     x6, x6, #32
    str     x6, [sp, #152]
    mov     x6, #-1
    str     x6, [sp, #192]
    ldr     x7, [x3, #120]
    str     x7, [sp, #168]
    ldr     x5, [x0, #1312]
    cmn     x7, #1
    b.eq    834f
    mov     x6, #368
    mul     x7, x7, x6
    add     x7, x7, x5
    add     x7, x7, #112
    str     x7, [sp, #104]

/* The next link points back through this slot. */
834:
    ldr     x7, [x3, #112]
    str     x7, [sp, #160]
    mov     x6, #0
    str     x6, [sp, #112]
    cmn     x7, #1
    b.eq    835f
    mov     x6, #368
    mul     x7, x7, x6
    add     x7, x7, x5
    add     x7, x7, #120
    str     x7, [sp, #112]

/* Only GossipSub streams carry peer links. */
835:
    mov     x6, #0
    str     x6, [sp, #120]
    ldr     x6, [x3, #32]
    sub     x6, x6, #1
    cmp     x6, #2
    b.hs    836f
    ldr     x6, [x3, #56]
    cmn     x6, #1
    b.eq    836f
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

/* Consume FIN or RST after detaching the current slot. */
836:
    add     x1, sp, #64
    ldr     x2, [sp, #24]
    bl      libp2p_mux_end_frame
    b       838f

/* End the connection on malformed input or a duplicate NewStream. */
837:
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #56]
    ldr     x2, [sp, #24]
    ldr     x3, [sp, #32]
    bl      libp2p_mux_error

/* Return success after recording any required protocol action. */
838:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #256
    UNWIND_RESTORE_FPLR_X 256
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mplex_frame
.endm
.p2align 4
.space 320

/* ---------------------------------------------------------------- Frame output */

/* Marshal aligned u64 inputs and a fixed-size output in the caller's frame. */
.macro YAMUX_HEADER_CALL off
    stp     x1, x2, [sp, #(\off)]
    stp     x3, x4, [sp, #(\off + 16)]
    str     x0, [sp, #(\off + 48)]
    add     x0, sp, #(\off)
    add     x1, sp, #(\off + 8)
    add     x2, sp, #(\off + 16)
    add     x3, sp, #(\off + 24)
    add     x4, sp, #(\off + 32)
    bl      libp2p_yamux_header
    ldr     x0, [sp, #(\off + 48)]
    ldr     x9, [sp, #(\off + 32)]
    str     x9, [x0]
    ldr     w9, [sp, #(\off + 40)]
    str     w9, [x0, #8]
    add     x0, x0, #12
.endm

/* Aligned u64 inputs; writes a fixed 12-byte header and returns status zero. */
LOCAL_FUNCTION libp2p_yamux_header
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    ldr     x11, [x2]
    ldr     x12, [x3]
    strb    wzr, [x4]
    strb    w9, [x4, #1]
    rev16   w10, w10
    strh    w10, [x4, #2]
    rev     w11, w11
    str     w11, [x4, #4]
    rev     w12, w12
    str     w12, [x4, #8]
    mov     x0, #0
    ret
END_FUNCTION libp2p_yamux_header

/* Copy the two used byte prefixes from the aligned result to the wire. */
.macro MPLEX_HEADER_CALL off
    stp     x1, x2, [sp, #(\off)]
    str     x0, [sp, #(\off + 64)]
    add     x0, sp, #(\off)
    add     x1, sp, #(\off + 16)
    bl      libp2p_mplex_header
    ldr     x0, [sp, #(\off + 64)]
    ldr     x1, [sp, #(\off + 16)]
    add     x3, sp, #(\off + 24)
91: ldrb    w2, [x3], #1
    strb    w2, [x0], #1
    subs    x1, x1, #1
    b.ne    91b
    ldr     x1, [sp, #(\off + 40)]
    add     x3, sp, #(\off + 48)
92: ldrb    w2, [x3], #1
    strb    w2, [x0], #1
    subs    x1, x1, #1
    b.ne    92b
.endm

/* Input: two u64 words. Output: two aligned 24-byte varint records. */
LOCAL_FUNCTION libp2p_mplex_header
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    bl      libp2p_varint_put
    ldp     x0, x1, [sp, #16]
    add     x0, x0, #8
    add     x1, x1, #24
    bl      libp2p_varint_put
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mplex_header
/* The protobuf caller supplies its type-0 key as the first word. */
.set libp2p_pb_varint, libp2p_mplex_header

/* libp2p_chunk_take(state, request, destination) -> status.
 * The request holds the head, limit, stream offset and destination shift.
 * Replace the limit with the byte count and release a completed head. */
LOCAL_FUNCTION libp2p_chunk_take
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    add     x4, x0, x3
    ldr     x5, [x4, #(CH_LEN - HB_HEADER)]
    ldr     x6, [x4, #(CH_DONE - HB_HEADER)]
    sub     x7, x5, x6
    ldr     x8, [x1, #8]
    cmp     x7, x8
    b.lo    1f
    mov     x7, x8
1:  ldr     x8, [x1, #24]
    add     x2, x2, x8
    add     x3, x4, #(CH_DATA - HB_HEADER)
    add     x3, x3, x6
    mov     x8, x7
2:  cbz     x8, 3f
    ldrb    w9, [x3]
    strb    w9, [x2]
    add     x3, x3, #1
    add     x2, x2, #1
    sub     x8, x8, #1
    b       2b
3:  ldr     x2, [x1, #16]
    add     x2, x0, x2
    ldr     x3, [x2, #S_Q_BYTES]
    sub     x3, x3, x7
    add     x6, x6, x7
    str     x7, [x1, #8]
    str     x6, [x4, #(CH_DONE - HB_HEADER)]
    str     x3, [x2, #S_Q_BYTES]
    cmp     x6, x5
    b.eq    4f
    mov     x0, #0
    b       9f
4:  ldr     x3, [x4, #(CH_NEXT - HB_HEADER)]
    str     x3, [x2, #S_Q_HEAD]
    cmn     x3, #1
    b.ne    5f
    str     x3, [x2, #S_Q_TAIL]
5:  bl      libp2p_heap_free
9:
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_chunk_take

/* Borrow a byte range in the aligned transport buffer. */
.macro TAKE_CHUNK off
    ldr     x3, [x0, #S_Q_HEAD]
    sub     x0, x0, x27
    and     x4, x1, #7
    stp     x3, x2, [sp, #\off]
    stp     x0, x4, [sp, #(\off + 16)]
    and     x2, x1, #~7
    mov     x0, x27
    add     x1, sp, #\off
    bl      libp2p_chunk_take
    ldr     x0, [sp, #(\off + 8)]
.endm

/*
 * libp2p_yamux_emit(state, request, destination, written) -> status.
 * The request gives the connection and stream offsets within state, the
 * first byte in the aligned destination and the remaining byte budget.
 * Return the appended count separately, including when no frame fits.
 */
LOCAL_FUNCTION libp2p_yamux_emit
    ENTER   64
    mov     x27, x0
    mov     x28, x3
    ldp     x19, x20, [x1]
    ldp     x26, x22, [x1, #16]
    add     x19, x27, x19
    add     x20, x27, x20
    add     x21, x2, x26
    mov     x26, x21
    add     x22, x21, x22
    ldr     x23, [x20, #S_FLAGS]
    ldr     x24, [x20, #S_ID]
    tst     x23, #SF_RST
    b.eq    1f
    sub     x9, x22, x21
    cmp     x9, #12
    b.lo    90f
    mov     x0, x21
    mov     x1, #YT_WINDOW
    mov     x2, #YF_RST
    mov     x3, x24
    mov     x4, #0
    YAMUX_HEADER_CALL 96
    mov     x21, x0
    orr     x23, x23, #SF_DEAD
    b       90f
1:  tst     x23, #(SF_SYN | SF_ACK)
    b.eq    2f
    sub     x9, x22, x21
    cmp     x9, #12
    b.lo    90f
    and     x2, x23, #SF_SYN                /* SF_SYN is 2: YF_ACK; SF_ACK is 4 */
    lsr     x2, x2, #1                      /* YF_SYN */
    tst     x23, #SF_ACK
    mov     x9, #YF_ACK
    csel    x2, x9, x2, ne
    mov     x0, x21
    mov     x1, #YT_WINDOW
    mov     x3, x24
    mov     x4, #0
    YAMUX_HEADER_CALL 96
    mov     x21, x0
    tst     x23, #SF_ACK
    b.eq    11f
    ldr     x9, [x19, #C_BACKLOG]
    sub     x9, x9, #1
    str     x9, [x19, #C_BACKLOG]
11: and     x23, x23, #~(SF_SYN | SF_ACK)
2:  ldr     x9, [x20, #S_RECV_PEND]
    cmp     x9, #65536
    b.lo    3f
    sub     x10, x22, x21
    cmp     x10, #12
    b.lo    90f
    mov     x0, x21
    mov     x1, #YT_WINDOW
    mov     x2, #0
    mov     x3, x24
    mov     x4, x9
    YAMUX_HEADER_CALL 96
    mov     x21, x0
    ldr     x9, [x20, #S_RECV_PEND]
    ldr     x10, [x20, #S_RECV_WIN]
    add     x10, x10, x9
    str     x10, [x20, #S_RECV_WIN]
    str     xzr, [x20, #S_RECV_PEND]
3:  ldr     x9, [x20, #S_Q_HEAD]            /* data */
    cmn     x9, #1
    b.eq    4f
    ldr     x10, [x20, #S_SEND_WIN]
    cbz     x10, 90f
    sub     x11, x22, x21
    cmp     x11, #13
    b.lo    90f
    sub     x11, x11, #12
    cmp     x10, x11
    csel    x2, x10, x11, lo
    mov     x0, x20
    add     x1, x21, #12
    TAKE_CHUNK 96
    mov     x25, x0
    mov     x4, x0
    mov     x0, x21
    mov     x1, #YT_DATA
    mov     x2, #0
    mov     x3, x24
    YAMUX_HEADER_CALL 96
    add     x21, x0, x25
    ldr     x9, [x20, #S_SEND_WIN]
    sub     x9, x9, x25
    str     x9, [x20, #S_SEND_WIN]
    b       3b
4:  tst     x23, #SF_FIN                    /* FIN after the queue */
    b.eq    5f
    tst     x23, #SF_FIN_SENT
    b.ne    5f
    sub     x9, x22, x21
    cmp     x9, #12
    b.lo    90f
    mov     x0, x21
    mov     x1, #YT_WINDOW
    mov     x2, #YF_FIN
    mov     x3, x24
    mov     x4, #0
    YAMUX_HEADER_CALL 96
    mov     x21, x0
    orr     x23, x23, #SF_FIN_SENT
5:  mov     x10, #(SF_FIN_SENT | SF_REMOTE_FIN)
    and     x9, x23, x10
    cmp     x9, x10
    b.ne    90f
    orr     x23, x23, #SF_DEAD
90: str     x23, [x20, #S_FLAGS]
    sub     x9, x21, x26
    str     x9, [x28]
    mov     x0, #0
    LEAVE   64
END_FUNCTION libp2p_yamux_emit

/*
 * libp2p_mplex_emit(state, request, destination, written) -> status.
 * Use the same stream offset, skip and capacity words as yamux_emit.
 * The connection word is reserved. Format the public decimal name in
 * reverse order. Select a payload length before encoding the header so
 * ChunkTake writes directly to its final position in the wire buffer.
 */
LOCAL_FUNCTION libp2p_mplex_emit
    ENTER   112
    mov     x27, x0
    mov     x28, x3
    ldr     x20, [x1, #8]
    ldp     x19, x22, [x1, #16]
    add     x20, x27, x20
    add     x19, x2, x19
    mov     x21, x19
    add     x22, x19, x22
    ldr     x23, [x20, #S_FLAGS]
    ldr     x24, [x20, #S_ID]
    tst     x23, #SF_RST
    b.eq    1f
    sub     x9, x22, x21
    cmp     x9, #16
    b.lo    90f
    and     x25, x23, #SF_LOCAL
    add     x25, x25, #MP_RESET_RECEIVER
    mov     x26, #0
    b       6f
1:  tst     x23, #SF_SYN
    b.eq    3f
    sub     x9, x22, x21
    cmp     x9, #48
    b.lo    90f
    mov     x25, #MP_NEW
    mov     x26, #0
    mov     x9, x24
    mov     x12, #10
    add     x14, sp, #96
2:  udiv    x11, x9, x12
    msub    x13, x11, x12, x9
    add     x13, x13, #'0'
    strb    w13, [x14, x26]
    add     x26, x26, #1
    mov     x9, x11
    cbnz    x9, 2b
    b       6f
3:  ldr     x9, [x20, #S_Q_HEAD]
    cmn     x9, #1
    b.eq    4f
    sub     x11, x22, x21
    cmp     x11, #17
    b.lo    90f
    sub     x11, x11, #16
    add     x9, x27, x9
    ldr     x10, [x9, #(CH_LEN - HB_HEADER)]
    ldr     x12, [x9, #(CH_DONE - HB_HEADER)]
    sub     x26, x10, x12
    cmp     x26, x11
    csel    x26, x26, x11, lo
    and     x25, x23, #SF_LOCAL
    add     x25, x25, #MP_MSG_RECEIVER
    b       6f
4:  tst     x23, #SF_FIN
    b.eq    5f
    tst     x23, #SF_FIN_SENT
    b.ne    5f
    sub     x9, x22, x21
    cmp     x9, #16
    b.lo    90f
    and     x25, x23, #SF_LOCAL
    add     x25, x25, #MP_CLOSE_RECEIVER
    mov     x26, #0
    b       6f
5:  and     x9, x23, #SF_REMOTE_FIN
    cbz     x9, 90f
    tst     x23, #SF_FIN_SENT
    b.eq    90f
    orr     x23, x23, #SF_DEAD
    b       90f
6:  lsl     x1, x24, #3
    orr     x1, x1, x25
    mov     x2, x26
    mov     x0, x21
    MPLEX_HEADER_CALL 128
    mov     x21, x0
    cbz     x25, 7f
    cmp     x25, #MP_CLOSE_RECEIVER
    b.lo    8f
    cmp     x25, #MP_RESET_RECEIVER
    b.lo    9f
    orr     x23, x23, #SF_DEAD
    b       90f
7:  add     x14, sp, #96
71: sub     x26, x26, #1
    ldrb    w9, [x14, x26]
    strb    w9, [x21], #1
    cbnz    x26, 71b
    and     x23, x23, #~SF_SYN
    b       3b
8:  mov     x0, x20
    mov     x1, x21
    mov     x2, x26
    TAKE_CHUNK 128
    add     x21, x21, x0
    b       3b
9:  orr     x23, x23, #SF_FIN_SENT
    b       5b
90: str     x23, [x20, #S_FLAGS]
    sub     x9, x21, x19
    str     x9, [x28]
    mov     x0, #0
    LEAVE   112
END_FUNCTION libp2p_mplex_emit
.p2align 4
.space 640

/*
 * libp2p_mux_gather(conn, dst, room) -> bytes written: connection frames
 * (pongs, resets of streams without a slot), then the frames of each
 * stream in turn from the cursor; dead streams are freed.
 * x19 conn, x20 position, x21 end, x22 stream index, x23 streams visited.
 */
.macro EMIT_MUX_GATHER
LOCAL_FUNCTION libp2p_mux_gather
    ENTER   160, 80
    mov     x19, x0
    mov     x20, x1
    add     x21, x1, x2
    str     x1, [sp]
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_YAMUX
    b.eq    3f
1:  ldr     x9, [x19, #C_PING_COUNT]        /* yamux pongs */
    cbz     x9, 2f
    sub     x10, x21, x20
    cmp     x10, #12
    b.lo    9f
    sub     x9, x9, #1
    str     x9, [x19, #C_PING_COUNT]
    add     x10, x19, #C_PINGS
    ldr     w4, [x10, x9, lsl #2]
    mov     x0, x20
    mov     x1, #YT_PING
    mov     x2, #YF_ACK
    mov     x3, #0
    YAMUX_HEADER_CALL 16
    mov     x20, x0
    b       1b
2:  ldr     x9, [x19, #C_RSTS]              /* yamux resets */
    cbz     x9, 5f
    sub     x10, x21, x20
    cmp     x10, #12
    b.lo    9f
    sub     x9, x9, #1
    str     x9, [x19, #C_RSTS]
    add     x10, x19, #C_RST_IDS
    ldr     w3, [x10, x9, lsl #2]
    mov     x0, x20
    mov     x1, #YT_WINDOW
    mov     x2, #YF_RST
    mov     x4, #0
    YAMUX_HEADER_CALL 16
    mov     x20, x0
    b       2b
3:  ldr     x9, [x19, #C_RSTS]              /* mplex resets: the header is stored */
    cbz     x9, 5f
    sub     x10, x21, x20
    cmp     x10, #16
    b.lo    9f
    sub     x9, x9, #1
    str     x9, [x19, #C_RSTS]
    add     x10, x19, #C_RST_IDS
    ldr     w1, [x10, x9, lsl #2]
    mov     x0, x20
    mov     x2, #0
    MPLEX_HEADER_CALL 8
    mov     x20, x0
    b       3b
5:  ldr     x22, [x19, #C_CURSOR]           /* the streams, from the cursor */
    cmn     x22, #1
    b.ne    51f
    ldr     x22, [x19, #C_STREAM_HEAD]
51: ldr     x23, [x19, #C_STREAMS]
6:  cbz     x23, 8f
    cmn     x22, #1
    b.ne    61f
    ldr     x22, [x19, #C_STREAM_HEAD]
    cmn     x22, #1
    b.eq    8f
61: mov     x0, x22
    STREAM_AT (96 + 80)
    mov     x24, x0
    ldr     x25, [x24, #S_NEXT]
    ldr     x9, [x24, #S_FLAGS]
    tst     x9, #SF_DEAD
    b.ne    63f
    sub     x3, x21, x20
    sub     x9, x19, x27
    sub     x10, x24, x27
    stp     x9, x10, [sp, #16]
    and     x9, x20, #7
    stp     x9, x3, [sp, #32]
    mov     x0, x27
    add     x1, sp, #16
    and     x2, x20, #~7
    add     x3, sp, #48
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_YAMUX
    b.eq    62f
    bl      libp2p_yamux_emit
    b       621f
62: bl      libp2p_mplex_emit
621:
    ldr     x0, [sp, #48]
    add     x0, x20, x0
    mov     x20, x0
    sub     x9, x21, x20                    /* out of room: resume here next time */
    cmp     x9, #32
    b.hs    63f
    str     x22, [x19, #C_CURSOR]
    b       64f
63: ldr     x9, [x24, #S_FLAGS]
    tst     x9, #SF_DEAD
    b.eq    64f
    mov     x0, x24
    RELEASE_STREAM 176
64: sub     x9, x21, x20
    cmp     x9, #32
    b.lo    9f
    mov     x22, x25
    sub     x23, x23, #1
    b       6b
8:  mov     x9, #NONE
    str     x9, [x19, #C_CURSOR]
9:  ldr     x9, [sp]
    sub     x0, x20, x9
    LEAVE   160, 80
END_FUNCTION libp2p_mux_gather
.endm
.p2align 4
.space 672

/* ---------------------------------------------------------------- Drain */

/*
 * libp2p_drain(): for each TCP connection, while the action list has room and the
 * connection has send window: pending CLOSE actions; bytes before the
 * transport keys as they are; then Noise transport messages of bytes
 * before the muxer and muxer frames, as many as fit in one SEND action.
 * Room that runs out asks for an immediate wakeup.
 * x19 connection, x20 connections left.
 */
.macro EMIT_DRAIN
LOCAL_FUNCTION libp2p_drain
    ENTER   16
    TABLE   x19, ST_CONN_OFF
    ldr     x20, [x27, #ST_CONN_COUNT]
1:  cbz     x20, 9f
    ldr     w9, [x19, #C_PHASE]
    cbz     w9, 3f
    ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_QUIC                    /* asm-quic sends for QUIC connections */
    b.ne    3f
    tst     x9, #CF_NEED_CLOSE
    b.eq    2f
    ACTION_ROOM 96
    cmp     x0, #64
    b.lo    8f
    sub     x3, x19, x27
    str     x3, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    bl      libp2p_conn_handle
    mov     x0, x19
    ldr     x1, [x28, #SC_ACTIONS]
    add     x2, sp, #104
    bl      libp2p_conn_send_close
    b       3f
2:  CONN_LIVE x19, 96
    cbz     x0, 3f
21: mov     x0, x19
    bl      libp2p_drain_conn
    cmp     x0, #2
    b.eq    8f                              /* the action list is full */
    cmp     x0, #1
    b.eq    21b                             /* it sent: try again */
3:  add     x19, x19, #C_SIZE
    sub     x20, x20, #1
    b       1b
8:  WAKE_AT_FIELD x28, SC_NOW
9:  LEAVE   16
END_FUNCTION libp2p_drain
.endm
.p2align 4
.space 80

/*
 * libp2p_drain_conn(conn) -> 1 when it wrote one SEND action, 0 when the
 * connection has nothing to send or no send window, 2 when the action list
 * has no room.
 * x19 conn, x20 action, x21 data start, x22 bytes written, x23 capacity.
 */
LOCAL_FUNCTION libp2p_drain_conn
    ENTER   176
    mov     x19, x0
    CFG     x10, LIBP2P_CFG_SEND_WINDOW
    ldr     x11, [x19, #C_INFLIGHT]
    sub     x23, x10, x11                   /* send window left */
    mov     x0, #0
    cmp     x23, #4096
    b.lo    99f
    mov     x9, #262144                      /* at most 256 KiB in one action */
    cmp     x23, x9
    csel    x23, x23, x9, lo
    ACTION_ROOM 256
    sub     x9, x0, #(LIBP2P_ACT_SEND_DATA + 64)
    mov     x0, #2
    cmp     x9, #4096
    b.lt    99f
    cmp     x23, x9
    csel    x23, x23, x9, lo
    ldr     x9, [x19, #C_OUT_RAW]           /* anything to send? */
    ldr     x10, [x19, #C_OUT_LEN]
    orr     x9, x9, x10
    cbnz    x9, 1f
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_OPEN
    mov     x0, #0
    b.ne    99f
    mov     x0, x27
    mov     x1, x19
    add     x2, sp, #96
    bl      libp2p_conn_pending
    ldr     x0, [sp, #96]
    cbz     x0, 99f
1:  add     x1, x23, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x1, x1, #~7
    mov     x0, #LIBP2P_ACTION_SEND
    APPEND_ACTION 96
    mov     x20, x0
    mov     x0, #2
    cbz     x20, 99f
    add     x21, x20, #LIBP2P_ACT_SEND_DATA
    mov     x22, #0
    ldr     x24, [x19, #C_OUT_RAW]          /* bytes that go out as they are */
    cbz     x24, 2f
    mov     x0, x21
    add     x1, x19, #C_OUT
    mov     x2, x24
    COPY_PACKED 96
    mov     x22, x24
    str     x24, [sp, #96]
    add     x0, sp, #96
    add     x1, x19, #C_OUT_LEN
    bl      libp2p_out_drop
    str     xzr, [x19, #C_OUT_RAW]
2:  ldr     x9, [x19, #C_FLAGS]
    tst     x9, #CF_TRANSPORT
    b.eq    7f
3:  sub     x25, x23, x22                   /* one Noise message */
    cmp     x25, #(18 + 16)
    b.lo    7f
    sub     x25, x25, #18
    MOV64   x9, LIBP2P_NOISE_PLAIN
    cmp     x25, x9
    csel    x25, x25, x9, lo
    SCR     x26, (SC_PLAIN + LIBP2P_BL_FIXED)
    mov     x24, #0
    ldr     x9, [x19, #C_OUT_LEN]           /* bytes before the muxer */
    cbz     x9, 4f
    cmp     x9, x25
    csel    x24, x9, x25, lo
    mov     x0, x26
    add     x1, x19, #C_OUT
    mov     x2, x24
    COPY_PACKED 96
    str     x24, [sp, #96]
    add     x0, sp, #96
    add     x1, x19, #C_OUT_LEN
    bl      libp2p_out_drop
4:  ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_OPEN
    b.ne    5f
    mov     x0, x19
    add     x1, x26, x24
    sub     x2, x25, x24
    bl      libp2p_mux_gather
    add     x24, x24, x0
5:  cbz     x24, 7f
    mov     x0, x19
    mov     x1, x26
    mov     x2, x24
    add     x3, x21, x22
    bl      libp2p_noise_seal
    add     x22, x22, x24
    add     x22, x22, #18
    b       3b
7:  cbz     x22, 8f
    str     x22, [x20, #LIBP2P_ACT_SEND_COUNT]
    CONN_HANDLE x19, x20, LIBP2P_ACT_CONN, 96
    add     x9, x22, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x9, x9, #~7
    str     x9, [sp, #96]
    add     x0, sp, #96
    mov     x1, x20
    ldr     x2, [x28, #SC_ACTIONS]
    add     x2, x2, #LIBP2P_BL_COUNT
    bl      libp2p_action_shrink
    ldr     x9, [x19, #C_INFLIGHT]
    add     x9, x9, x22
    str     x9, [x19, #C_INFLIGHT]
    mov     x0, #1
    b       99f
8:  str     xzr, [sp, #96]                /* nothing after all: drop the action */
    add     x0, sp, #96
    mov     x1, x20
    ldr     x2, [x28, #SC_ACTIONS]
    add     x2, x2, #LIBP2P_BL_COUNT
    bl      libp2p_action_shrink
    mov     x0, #0
99: LEAVE   176
END_FUNCTION libp2p_drain_conn

/* libp2p_out_drop(count, output): remove a prefix from the output bytes. */
LOCAL_FUNCTION libp2p_out_drop
    stp     x29, x30, [sp, #-96]!
    UNWIND_SAVE_FPLR_X 96
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    cmp     x10, #C_OUT_CAP
    b.hi    1f
    cmp     x9, x10
    b.hi    1f
    sub     x10, x10, x9
    stp     x1, x10, [sp, #72]
    mov     x11, #1
    stp     x11, xzr, [sp, #16]
    mov     x11, #C_OUT_CAP
    stp     x11, x9, [sp, #32]
    stp     xzr, x10, [sp, #48]
    add     x2, x1, #8
    add     x1, sp, #64
    add     x0, sp, #16
    bl      libp2p_copy
    cbnz    x0, 2f
    ldp     x9, x10, [sp, #72]
    str     x10, [x9]
    b       2f
1:  mov     x0, #1
2:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #96
    UNWIND_RESTORE_FPLR_X 96
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_out_drop

/* Keep checked calls beyond the smaller output-drop wrapper at their reviewed offsets. */
.p2align 4
.space 112

/* libp2p_conn_pending(state, conn, result) writes one when the open
 * connection has a control frame, window update or sendable data. */
LOCAL_FUNCTION libp2p_conn_pending
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_STREAM_OFF]
    ldr     x4, [x1, #C_STREAM_HEAD]
    mov     x7, #1
    ldr     x10, [x1, #C_PING_COUNT]
    cbnz    x10, 9f
    ldr     x10, [x1, #C_RSTS]
    cbnz    x10, 9f
    mov     x5, #S_SIZE
    mov     x6, #NONE
    mov     x12, #(SF_SYN | SF_ACK | SF_RST | SF_DEAD)
    mov     x13, #SF_FIN
1:  cmp     x4, x6
    b.eq    8f
    madd    x8, x4, x5, x3
    add     x9, x0, x8
    ldr     x10, [x9, #S_FLAGS]
    and     x11, x10, x12
    cbnz    x11, 9f
    and     x11, x10, #(SF_FIN | SF_FIN_SENT)
    cmp     x11, x13
    b.eq    9f
    ldr     x10, [x9, #S_RECV_PEND]
    and     x11, x10, #~65535
    cbnz    x11, 9f
    ldr     x10, [x9, #S_Q_HEAD]
    cmp     x10, x6
    b.eq    2f
    ldr     x10, [x1, #C_FLAGS]
    and     x11, x10, #CF_YAMUX
    cbz     x11, 9f
    ldr     x10, [x9, #S_SEND_WIN]
    cbnz    x10, 9f
2:  ldr     x4, [x9, #S_NEXT]
    b       1b
8:  mov     x7, #0
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_conn_pending

/* Preserve the reviewed placement of the following gossip section. */
.p2align 4
.space 64
