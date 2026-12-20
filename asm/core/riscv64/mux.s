/*
 * Muxers of the RISC-V core: yamux (/yamux/1.0.0) and mplex (/mplex/6.7.0)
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
    ld      t0, C_FLAGS(a0)
    andi    t0, t0, CF_YAMUX
    beqz    t0, 1f
    call    libp2p_yamux_feed
    j       9f
1:  call    libp2p_mplex_feed
9:  LEAVE   0
END_FUNCTION libp2p_mux_feed

/*
 * libp2p_mux_data(conn, p, n) -> n: data bytes of the current frame go to its
 * stream (with the yamux window counted); when the frame ends, its flags
 * act.
 */
.macro END_MUX_FRAME
    sub     t0, s1, s9
    sd      t0, 288(sp)
    sd      zero, 296(sp)
    ld      t0, C_MX_STREAM(s1)
    li      t1, NONE
    beq     t0, t1, 85f
    li      t1, S_SIZE
    mul     t0, t0, t1
    ld      t1, ST_STREAM_OFF(s9)
    add     t0, t0, t1
    add     a0, s9, t0
    lwu     t1, S_USED(a0)
    beqz    t1, 85f
    sd      t1, 296(sp)
    PACK_KILL
    li      t0, NONE
    sd      t0, 128(a1)
85: mv      a0, s9
    addi    a1, sp, 112
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_mux_end_frame
.endm

.macro EMIT_MUX_DATA
LOCAL_FUNCTION libp2p_mux_data
    ENTER   192
    mv      s1, a0
    mv      s2, a1
    ld      t0, C_MX_REMAIN(s1)
    mv      s3, a2
    bltu    a2, t0, 1f
    mv      s3, t0
1:  sub     t0, t0, s3
    sd      t0, C_MX_REMAIN(s1)
    ld      t0, C_MX_STREAM(s1)
    li      t1, NONE
    beq     t0, t1, 3f
    mv      a0, t0
    STREAM_AT FL
    mv      s4, a0
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_YAMUX
    beqz    t0, 2f
    ld      t0, S_RECV_WIN(s4)
    sub     t0, t0, s3
    sd      t0, S_RECV_WIN(s4)
    ld      t0, S_RECV_PEND(s4)
    add     t0, t0, s3
    sd      t0, S_RECV_PEND(s4)
2:  mv      a0, s4
    mv      a1, s2
    mv      a2, s3
    call    libp2p_stream_data
3:  ld      t0, C_MX_REMAIN(s1)
    bnez    t0, 9f
    END_MUX_FRAME
9:  mv      a0, s3
    LEAVE   192
END_FUNCTION libp2p_mux_data
.endm
.p2align 4
.space 176

/* Finish a frame using the explicit state, packed stream snapshot and
 * action list. Release observes the already cleared current-stream field. */
.macro EMIT_MUX_END_FRAME
LOCAL_FUNCTION libp2p_mux_end_frame
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a3, 176(a1)
    add     a3, a0, a3
    li      a4, NONE
    sd      a4, C_MX_STREAM(a3)
    ld      a4, 184(a1)
    beqz    a4, 9f
    ld      a4, C_MX_FLAGS(a3)
    andi    a5, a4, YF_RST
    bnez    a5, 8f
    andi    a5, a4, YF_FIN
    beqz    a5, 9f
    ld      a3, 0(a1)
    add     a0, a0, a3
    addi    a3, a1, 160
    mv      a1, a2
    mv      a2, a3
    call    libp2p_stream_remote_fin
    j       9f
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
END_FUNCTION libp2p_mux_end_frame
.endm
.p2align 4
.space 176

/* libp2p_mux_find(state, query, result) -> status.
 * Query contains the connection head, stream ID and opening side.
 * The result is a state offset, zero for a miss. */
LOCAL_FUNCTION libp2p_mux_find
    UNWIND_END_PROLOGUE
    ld      a3, ST_STREAM_OFF(a0)
    ld      a4, 0(a1)
    ld      a5, 8(a1)
    ld      a6, 16(a1)
    li      a7, S_SIZE
    li      t0, NONE
1:  beq     a4, t0, 8f
    mul     t1, a4, a7
    add     t1, t1, a3
    add     t2, a0, t1
    ld      t3, S_ID(t2)
    bne     t3, a5, 2f
    ld      t3, S_FLAGS(t2)
    andi    t3, t3, SF_LOCAL
    beq     t3, a6, 9f
2:  ld      a4, S_NEXT(t2)
    j       1b
8:  li      t1, 0
9:  sd      t1, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_mux_find

/* The frame holds the query and separate result in 32 local bytes. */
.macro MUX_FIND
    ld      t0, C_STREAM_HEAD(s1)
    sd      t0, FL(sp)
    sd      s2, (FL + 8)(sp)
    sd      a2, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 24)
    call    libp2p_mux_find
    ld      a0, (FL + 24)(sp)
    beqz    a0, 98f
    add     a0, a0, s9
98:
.endm

/* libp2p_mux_rst(queue, input): append the u32 reset word if the queue has room. */
LOCAL_FUNCTION libp2p_mux_rst
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    li      a3, 6
    bgeu    a2, a3, 9f
    lwu     a1, 0(a1)
    addi    a3, a0, (C_RST_IDS - C_RSTS)
    slli    a4, a2, 2
    add     a3, a3, a4
    sw      a1, 0(a3)
    addi    a2, a2, 1
    sd      a2, 0(a0)
9:  li      a0, 0
    ret
END_FUNCTION libp2p_mux_rst

/* libp2p_mux_error(state, selection, actions, now) -> status.
 * Load the connection offset and close with LIBP2P_REASON_CLOSED. */
LOCAL_FUNCTION libp2p_mux_error
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      a4, 0(a1)
    li      a5, 7
    sd      a5, 16(sp)
    sd      a4, 24(sp)
    addi    a1, sp, 16
    call    libp2p_conn_close
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_mux_error
.p2align 4
.space 48

.macro CALL_MUX_ERROR
    sub     t0, s1, s9
    sd      t0, 112(sp)
    mv      a0, s9
    addi    a1, sp, 112
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_mux_error
.endm

/* ---------------------------------------------------------------- yamux input */

/* libp2p_yamux_feed(conn, p, n) -> bytes taken: frame data, or header bytes; a whole header is handled. */
LOCAL_FUNCTION libp2p_yamux_feed
    ENTER   160
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      t0, C_MX_REMAIN(s1)
    beqz    t0, 1f
    call    libp2p_mux_data
    j       9f
1:  ld      s4, C_MX_HLEN(s1)
    li      t0, 12
    sub     t0, t0, s4
    mv      s5, s3
    bltu    s3, t0, 2f
    mv      s5, t0
2:  addi    a0, s1, C_MX_HDR
    add     a0, a0, s4
    mv      a1, s2
    mv      a2, s5
    COPY_PACKED FL
    add     s4, s4, s5
    sd      s4, C_MX_HLEN(s1)
    li      t0, 12
    bltu    s4, t0, 8f
    sd      zero, C_MX_HLEN(s1)
    sub     t0, s1, s9
    sd      t0, 112(sp)
    mv      a0, s9
    addi    a1, sp, 112
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_yamux_frame
8:  mv      a0, s5
9:  LEAVE   160
END_FUNCTION libp2p_yamux_feed

/* rd = the n (2 or 4) bytes at base + off, big endian. Uses tmp. */
.macro BEN rd, base, off, n, tmp
    lbu     \rd, \off(\base)
    .irp i, 1, 2, 3
    .if \i < \n
    lbu     \tmp, (\off + \i)(\base)
    slli    \rd, \rd, 8
    or      \rd, \rd, \tmp
    .endif
    .endr
.endm

.macro EMIT_YAMUX_FRAME
/* libp2p_yamux_frame(state, request, actions, now) -> status.
 * The selection holds the connection offset. Read 12 big-endian header bytes. */
LOCAL_FUNCTION libp2p_yamux_frame
    .option push
    .option norvc
    addi    sp, sp, -256
    UNWIND_ALLOC 256
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
    sd      a1, 56(sp)
    ld      a4, 0(a1)
    sd      a4, 48(sp)
    add     a4, a4, a0
    ld      a7, 1432(a4)
    mv      a5, a7
    andi    a5, a5, 255
    bne     a5, zero, 842f
    mv      a5, a7
    srli    a5, a5, 8
    andi    a5, a5, 255
    sd      a5, 104(sp)
    mv      a5, a7
    srli    a5, a5, 16
    andi    a5, a5, 255
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 24
    andi    a6, a6, 255
    or      a5, a5, a6
    sd      a5, 112(sp)
    mv      a5, a7
    srli    a5, a5, 32
    andi    a5, a5, 255
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 40
    andi    a6, a6, 255
    or      a5, a5, a6
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 48
    andi    a6, a6, 255
    or      a5, a5, a6
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 56
    or      a5, a5, a6
    sd      a5, 72(sp)
    ld      a7, 1440(a4)
    mv      a5, a7
    andi    a5, a5, 255
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 8
    andi    a6, a6, 255
    or      a5, a5, a6
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 16
    andi    a6, a6, 255
    or      a5, a5, a6
    slli    a5, a5, 8
    mv      a6, a7
    srli    a6, a6, 24
    andi    a6, a6, 255
    or      a5, a5, a6
    sd      a5, 40(sp)
    ld      a6, 104(sp)
    li      t0, 2
    beq     a6, t0, 837f
    li      t0, 2
    bgeu    a6, t0, 842f
    ld      a5, 72(sp)
    beq     a5, zero, 842f
    ld      a6, 48(sp)
    sd      a6, 64(sp)
    ld      a5, 112(sp)
    andi    a5, a5, 1
    li      a6, 1
    sub     a6, a6, a5
    sd      a6, 80(sp)
    addi    a1, sp, 64
    addi    a2, sp, 88
    call    libp2p_yamux_stream
    ld      a5, 88(sp)
    li      t0, -1
    beq     a5, t0, 842f
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a6, 112(sp)
    sd      a6, 1480(a4)
    beq     a5, zero, 836f
    addi    a1, sp, 88
    addi    a2, sp, 96
    call    libp2p_stream_index
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a3, 96(sp)
    sd      a3, 1464(a4)
    ld      a5, 88(sp)
    add     a5, a5, a0
    ld      a6, 40(sp)
    ld      a7, 104(sp)
    bne     a7, zero, 831f
    ld      a7, 72(a5)
    bgeu    a7, a6, 830f
    j       842f

/* Accept data inside the receive window. */
830:
    sd      a6, 1472(a4)
    bne     a6, zero, 843f
    j       832f

/* Add credit to the send window. */
831:
    ld      a7, 64(a5)
    add     a7, a7, a6
    sd      a7, 64(a5)

/* Handle FIN or RST when no payload remains. */
832:
    ld      a5, 88(sp)
    sd      a5, 64(sp)
    add     a5, a5, a0
    ld      a6, 48(sp)
    sd      a6, 240(sp)
    li      a6, 1
    sd      a6, 248(sp)
    ld      a6, 0(a5)
    slli    a6, a6, 32
    or      a6, a6, a3
    sd      a6, 224(sp)
    li      a6, 7
    sd      a6, 232(sp)
    ld      a6, 1480(a4)
    andi    a6, a6, 8
    beq     a6, zero, 835f
    sd      a3, 88(sp)
    mv      a3, a5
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
    ld      a6, 24(a3)
    sd      a6, 128(sp)
    ld      a6, 96(a3)
    sd      a6, 136(sp)
    ld      a6, 104(a3)
    sd      a6, 144(sp)
    ld      a6, 0(a3)
    slli    a6, a6, 32
    srli    a6, a6, 32
    sd      a6, 152(sp)
    li      a6, -1
    sd      a6, 192(sp)
    ld      a7, 120(a3)
    sd      a7, 168(sp)
    ld      a5, 1312(a0)
    li      t0, -1
    beq     a7, t0, 833f
    li      a6, 368
    mul     a7, a7, a6
    add     a7, a7, a5
    addi    a7, a7, 112
    sd      a7, 104(sp)

/* The next link points back through this slot. */
833:
    ld      a7, 112(a3)
    sd      a7, 160(sp)
    li      a6, 0
    sd      a6, 112(sp)
    li      t0, -1
    beq     a7, t0, 834f
    li      a6, 368
    mul     a7, a7, a6
    add     a7, a7, a5
    addi    a7, a7, 120
    sd      a7, 112(sp)

/* Only GossipSub streams carry peer links. */
834:
    li      a6, 0
    sd      a6, 120(sp)
    ld      a6, 32(a3)
    addi    a6, a6, -1
    li      t0, 2
    bgeu    a6, t0, 835f
    ld      a6, 56(a3)
    li      t0, -1
    beq     a6, t0, 835f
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

/* Detach the slot and apply the frame flags. */
835:
    addi    a1, sp, 64
    ld      a2, 24(sp)
    call    libp2p_mux_end_frame
    j       843f

/* Discard unclaimed data and clear the current index. */
836:
    li      a5, -1
    sd      a5, 1464(a4)
    ld      a6, 104(sp)
    bne     a6, zero, 843f
    ld      a6, 40(sp)
    sd      a6, 1472(a4)
    j       843f

/* Queue the opaque ping value only for SYN with capacity. */
837:
    ld      a6, 112(sp)
    andi    a6, a6, 1
    beq     a6, zero, 843f
    ld      a6, 1496(a4)
    li      t0, 4
    bgeu    a6, t0, 843f
    li      t0, 2
    bgeu    a6, t0, 839f
    bne     a6, zero, 838f
    ld      a7, 1504(a4)
    srli    a7, a7, 32
    slli    a7, a7, 32
    or      a7, a7, a5
    sd      a7, 1504(a4)
    j       841f

/* Write ping 1 and preserve ping 0. */
838:
    ld      a7, 1504(a4)
    slli    a7, a7, 32
    srli    a7, a7, 32
    slli    a5, a5, 32
    or      a7, a7, a5
    sd      a7, 1504(a4)
    j       841f

/* Use the second pair of ping slots. */
839:
    li      t0, 2
    bne     a6, t0, 840f
    ld      a7, 1512(a4)
    srli    a7, a7, 32
    slli    a7, a7, 32
    or      a7, a7, a5
    sd      a7, 1512(a4)
    j       841f

/* Write ping 3 and preserve ping 2. */
840:
    ld      a7, 1512(a4)
    slli    a7, a7, 32
    srli    a7, a7, 32
    slli    a5, a5, 32
    or      a7, a7, a5
    sd      a7, 1512(a4)

/* Publish the new count. */
841:
    addi    a6, a6, 1
    sd      a6, 1496(a4)
    j       843f

/* End the connection for GO_AWAY or protocol error. */
842:
    ld      a0, 16(sp)
    ld      a1, 56(sp)
    ld      a2, 24(sp)
    ld      a3, 32(sp)
    call    libp2p_mux_error

/* Return success after recording any required action. */
843:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 256
    UNWIND_FREE 256
    UNWIND_END_EPILOGUE
    ret
    .option pop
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
    ld      a3, 0(a1)
    add     a3, a0, a3
    sd      a3, 64(sp)
    ld      a4, C_STREAM_HEAD(a3)
    sd      a4, 40(sp)
    ld      a4, 8(a1)
    sd      a4, 48(sp)
    ld      a4, 16(a1)
    sd      a4, 56(sp)
    addi    a1, sp, 40
    call    libp2p_mux_find
    ld      a2, 32(sp)
    ld      a3, 0(a2)
    ld      a4, 56(sp)
    beqz    a4, 1f
    bnez    a3, 9f
    sd      zero, 56(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 40
    call    libp2p_mux_find
    j       9f
1:  bnez    a3, 8f
    ld      a3, 64(sp)
    ld      a4, C_FLAGS(a3)
    ld      a5, 48(sp)
    xor     a4, a4, a5
    andi    a4, a4, 1
    beqz    a4, 8f
    ld      a4, C_BACKLOG(a3)
    li      a5, LIBP2P_YAMUX_BACKLOG
    bgeu    a4, a5, 7f
    addi    a4, a4, 1
    sd      a4, 72(sp)
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a4, 0(a1)
    sd      a4, 40(sp)
    addi    a1, sp, 40
    call    libp2p_stream_new
    ld      a2, 32(sp)
    ld      a3, 0(a2)
    beqz    a3, 7f
    ld      a0, 16(sp)
    add     a3, a0, a3
    li      a4, SF_ACK
    sd      a4, S_FLAGS(a3)
    ld      a3, 64(sp)
    ld      a4, 72(sp)
    sd      a4, C_BACKLOG(a3)
    j       9f
7:  ld      a0, 64(sp)
    addi    a0, a0, C_RSTS
    addi    a1, sp, 48
    call    libp2p_mux_rst
    j       9f
8:  li      a4, NONE
    sd      a4, 0(a2)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_yamux_stream

/* ---------------------------------------------------------------- mplex input */

/*
 * libp2p_mplex_feed(conn, p, n) -> bytes taken: message data, or header bytes
 * one at a time until both varints of the header are whole.
 * s1 conn, s2 p, s3 n, s4 header bytes, s5 taken, s6 the first varint.
 */
LOCAL_FUNCTION libp2p_mplex_feed
    ENTER   48
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      t0, C_MX_REMAIN(s1)
    beqz    t0, 1f
    call    libp2p_mux_data
    j       9f
1:  ld      s4, C_MX_HLEN(s1)
    li      s5, 0
2:  bgeu    s5, s3, 8f
    li      t0, 20
    bgeu    s4, t0, 80f
    add     t0, s2, s5
    lbu     t0, 0(t0)
    addi    t1, s1, C_MX_HDR
    add     t1, t1, s4
    sb      t0, 0(t1)
    addi    s4, s4, 1
    addi    s5, s5, 1
    sd      s4, C_MX_HLEN(s1)
    addi    a0, s1, C_MX_HDR
    add     a1, a0, s4
    VARINT_GET
    li      t0, NONE
    beq     a1, t0, 80f
    beqz    a1, 2b
    mv      s6, a0
    addi    a0, s1, C_MX_HDR
    add     a0, a0, a1
    addi    a1, s1, C_MX_HDR
    add     a1, a1, s4
    VARINT_GET
    li      t0, NONE
    beq     a1, t0, 80f
    beqz    a1, 2b
    sd      zero, C_MX_HLEN(s1)
    sub     t0, s1, s9
    sd      t0, 112(sp)
    sd      s6, 120(sp)
    sd      a0, 128(sp)
    mv      a0, s9
    addi    a1, sp, 112
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_mplex_frame
    j       8f
80: CALL_MUX_ERROR
8:  mv      a0, s5
9:  LEAVE   48
END_FUNCTION libp2p_mplex_feed

.macro EMIT_MPLEX_FRAME
/* libp2p_mplex_frame(state, request, actions, now) -> status.
 * The request holds the connection offset, header and payload length. */
LOCAL_FUNCTION libp2p_mplex_frame
    .option push
    .option norvc
    addi    sp, sp, -256
    UNWIND_ALLOC 256
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
    sd      a1, 56(sp)
    ld      a4, 0(a1)
    sd      a4, 48(sp)
    ld      a5, 16(a1)
    li      a6, 1
    slli    a6, a6, 20
    addi    a6, a6, 1
    bgeu    a5, a6, 837f
    ld      a6, 8(a1)
    srli    a6, a6, 31
    bne     a6, zero, 837f
    ld      a6, 8(a1)
    andi    a6, a6, 7
    li      t0, 7
    beq     a6, t0, 837f
    add     a4, a4, a0
    sd      a5, 1472(a4)
    li      a7, -1
    sd      a7, 1464(a4)
    li      a7, 0
    sd      a7, 1480(a4)
    ld      a5, 1520(a4)
    sd      a5, 64(sp)
    ld      a5, 8(a1)
    srli    a5, a5, 3
    sd      a5, 72(sp)
    andi    a6, a6, 1
    sd      a6, 80(sp)
    addi    a1, sp, 64
    addi    a2, sp, 88
    call    libp2p_mux_find
    ld      a1, 56(sp)
    ld      a5, 8(a1)
    andi    a5, a5, 7
    ld      a4, 88(sp)
    bne     a5, zero, 830f
    bne     a4, zero, 837f
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    sd      a4, 64(sp)
    addi    a1, sp, 64
    addi    a2, sp, 88
    call    libp2p_stream_new
    ld      a4, 88(sp)
    bne     a4, zero, 838f
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a1, 56(sp)
    ld      a5, 8(a1)
    addi    a5, a5, 5
    sd      a5, 64(sp)
    addi    a4, a4, 1632
    sd      a4, 72(sp)
    ld      a0, 72(sp)
    addi    a1, sp, 64
    call    libp2p_mux_rst
    j       838f

/* Message, close or reset. Ignore a missing stream. */
830:
    beq     a4, zero, 838f
    ld      a0, 16(sp)
    addi    a1, sp, 88
    addi    a2, sp, 96
    call    libp2p_stream_index
    ld      a0, 16(sp)
    ld      a4, 48(sp)
    add     a4, a4, a0
    ld      a3, 96(sp)
    sd      a3, 1464(a4)
    ld      a1, 56(sp)
    ld      a5, 8(a1)
    andi    a5, a5, 7
    li      t0, 3
    bgeu    a5, t0, 831f
    ld      a6, 16(a1)
    bne     a6, zero, 838f
    li      a6, -1
    sd      a6, 1464(a4)
    j       838f

/* Store FIN for Close or RST for Reset. Defer until the data is consumed. */
831:
    li      t0, 5
    bgeu    a5, t0, 832f
    li      a6, 4
    j       833f

/* Reset on either side. */
832:
    li      a6, 8

/* For an empty signal, finish the stream now. */
833:
    sd      a6, 1480(a4)
    ld      a6, 16(a1)
    bne     a6, zero, 838f
    ld      a5, 88(sp)
    sd      a5, 64(sp)
    add     a5, a5, a0
    ld      a6, 48(sp)
    sd      a6, 240(sp)
    li      a6, 1
    sd      a6, 248(sp)
    ld      a6, 0(a5)
    slli    a6, a6, 32
    or      a6, a6, a3
    sd      a6, 224(sp)
    li      a6, 7
    sd      a6, 232(sp)
    ld      a6, 1480(a4)
    li      t0, 4
    beq     a6, t0, 836f
    sd      a3, 88(sp)
    mv      a3, a5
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
    ld      a6, 24(a3)
    sd      a6, 128(sp)
    ld      a6, 96(a3)
    sd      a6, 136(sp)
    ld      a6, 104(a3)
    sd      a6, 144(sp)
    ld      a6, 0(a3)
    slli    a6, a6, 32
    srli    a6, a6, 32
    sd      a6, 152(sp)
    li      a6, -1
    sd      a6, 192(sp)
    ld      a7, 120(a3)
    sd      a7, 168(sp)
    ld      a5, 1312(a0)
    li      t0, -1
    beq     a7, t0, 834f
    li      a6, 368
    mul     a7, a7, a6
    add     a7, a7, a5
    addi    a7, a7, 112
    sd      a7, 104(sp)

/* The next link points back through this slot. */
834:
    ld      a7, 112(a3)
    sd      a7, 160(sp)
    li      a6, 0
    sd      a6, 112(sp)
    li      t0, -1
    beq     a7, t0, 835f
    li      a6, 368
    mul     a7, a7, a6
    add     a7, a7, a5
    addi    a7, a7, 120
    sd      a7, 112(sp)

/* Only GossipSub streams carry peer links. */
835:
    li      a6, 0
    sd      a6, 120(sp)
    ld      a6, 32(a3)
    addi    a6, a6, -1
    li      t0, 2
    bgeu    a6, t0, 836f
    ld      a6, 56(a3)
    li      t0, -1
    beq     a6, t0, 836f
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

/* Consume FIN or RST after detaching the current slot. */
836:
    addi    a1, sp, 64
    ld      a2, 24(sp)
    call    libp2p_mux_end_frame
    j       838f

/* End the connection on malformed input or a duplicate NewStream. */
837:
    ld      a0, 16(sp)
    ld      a1, 56(sp)
    ld      a2, 24(sp)
    ld      a3, 32(sp)
    call    libp2p_mux_error

/* Return success after recording any required protocol action. */
838:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 256
    UNWIND_FREE 256
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_mplex_frame
.endm
.p2align 4
.space 208

/* ---------------------------------------------------------------- Frame output */

/* Marshal aligned u64 inputs and a fixed-size output in the caller's frame. */
.macro YAMUX_HEADER_CALL off
    sd      a1, (\off)(sp)
    sd      a2, (\off + 8)(sp)
    sd      a3, (\off + 16)(sp)
    sd      a4, (\off + 24)(sp)
    sd      a0, (\off + 48)(sp)
    addi    a0, sp, (\off)
    addi    a1, sp, (\off + 8)
    addi    a2, sp, (\off + 16)
    addi    a3, sp, (\off + 24)
    addi    a4, sp, (\off + 32)
    call    libp2p_yamux_header
    ld      a0, (\off + 48)(sp)
    lbu     t0, (\off + 32)(sp)
    sb      t0, 0(a0)
    lbu     t0, (\off + 33)(sp)
    sb      t0, 1(a0)
    lbu     t0, (\off + 34)(sp)
    sb      t0, 2(a0)
    lbu     t0, (\off + 35)(sp)
    sb      t0, 3(a0)
    lbu     t0, (\off + 36)(sp)
    sb      t0, 4(a0)
    lbu     t0, (\off + 37)(sp)
    sb      t0, 5(a0)
    lbu     t0, (\off + 38)(sp)
    sb      t0, 6(a0)
    lbu     t0, (\off + 39)(sp)
    sb      t0, 7(a0)
    lbu     t0, (\off + 40)(sp)
    sb      t0, 8(a0)
    lbu     t0, (\off + 41)(sp)
    sb      t0, 9(a0)
    lbu     t0, (\off + 42)(sp)
    sb      t0, 10(a0)
    lbu     t0, (\off + 43)(sp)
    sb      t0, 11(a0)
    addi    a0, a0, 12
.endm

/* Aligned u64 inputs; writes a fixed 12-byte header and returns status zero. */
LOCAL_FUNCTION libp2p_yamux_header
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ld      t1, 0(a1)
    ld      t2, 0(a2)
    ld      t3, 0(a3)
    sb      zero, 0(a4)
    sb      t0, 1(a4)
    srli    t4, t1, 8
    sb      t4, 2(a4)
    sb      t1, 3(a4)
    srli    t4, t2, 24
    sb      t4, 4(a4)
    srli    t4, t2, 16
    sb      t4, 5(a4)
    srli    t4, t2, 8
    sb      t4, 6(a4)
    sb      t2, 7(a4)
    srli    t4, t3, 24
    sb      t4, 8(a4)
    srli    t4, t3, 16
    sb      t4, 9(a4)
    srli    t4, t3, 8
    sb      t4, 10(a4)
    sb      t3, 11(a4)
    li      a0, 0
    ret
END_FUNCTION libp2p_yamux_header

/* Copy the two used byte prefixes from the aligned result to the wire. */
.macro MPLEX_HEADER_CALL off
    sd      a1, (\off)(sp)
    sd      a2, (\off + 8)(sp)
    sd      a0, (\off + 64)(sp)
    addi    a0, sp, (\off)
    addi    a1, sp, (\off + 16)
    call    libp2p_mplex_header
    ld      a0, (\off + 64)(sp)
    ld      a1, (\off + 16)(sp)
    addi    a2, sp, (\off + 24)
91: lbu     a3, 0(a2)
    sb      a3, 0(a0)
    addi    a2, a2, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    bnez    a1, 91b
    ld      a1, (\off + 40)(sp)
    addi    a2, sp, (\off + 48)
92: lbu     a3, 0(a2)
    sb      a3, 0(a0)
    addi    a2, a2, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    bnez    a1, 92b
.endm

/* Input: two u64 words. Output: two aligned 24-byte varint records. */
LOCAL_FUNCTION libp2p_mplex_header
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    call    libp2p_varint_put
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    addi    a0, a0, 8
    addi    a1, a1, 24
    call    libp2p_varint_put
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mplex_header
/* The protobuf caller supplies its type-0 key as the first word. */
.set libp2p_pb_varint, libp2p_mplex_header

/* libp2p_chunk_take(state, request, destination) -> status.
 * The request holds the head, limit, stream offset and destination shift.
 * Replace the limit with the byte count and release a completed head. */
LOCAL_FUNCTION libp2p_chunk_take
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    add     a4, a0, a3
    ld      a5, (CH_LEN - HB_HEADER)(a4)
    ld      a6, (CH_DONE - HB_HEADER)(a4)
    sub     a7, a5, a6
    ld      t0, 8(a1)
    bltu    a7, t0, 1f
    mv      a7, t0
1:  ld      t0, 24(a1)
    add     a2, a2, t0
    addi    a3, a4, (CH_DATA - HB_HEADER)
    add     a3, a3, a6
    mv      t0, a7
2:  beqz    t0, 3f
    lbu     t1, 0(a3)
    sb      t1, 0(a2)
    addi    a3, a3, 1
    addi    a2, a2, 1
    addi    t0, t0, -1
    j       2b
3:  ld      a2, 16(a1)
    add     a2, a0, a2
    ld      a3, S_Q_BYTES(a2)
    sub     a3, a3, a7
    add     a6, a6, a7
    sd      a7, 8(a1)
    sd      a6, (CH_DONE - HB_HEADER)(a4)
    sd      a3, S_Q_BYTES(a2)
    beq     a6, a5, 4f
    li      a0, 0
    j       9f
4:  ld      a3, (CH_NEXT - HB_HEADER)(a4)
    sd      a3, S_Q_HEAD(a2)
    li      t0, NONE
    bne     a3, t0, 5f
    sd      a3, S_Q_TAIL(a2)
5:  call    libp2p_heap_free
9:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_chunk_take

/* Borrow a byte range in the aligned transport buffer. */
.macro TAKE_CHUNK off
    ld      t0, S_Q_HEAD(a0)
    sub     a0, a0, s9
    andi    t1, a1, 7
    sd      t0, \off(sp)
    sd      a2, (\off + 8)(sp)
    sd      a0, (\off + 16)(sp)
    sd      t1, (\off + 24)(sp)
    andi    a2, a1, -8
    mv      a0, s9
    addi    a1, sp, \off
    call    libp2p_chunk_take
    ld      a0, (\off + 8)(sp)
.endm

/*
 * libp2p_yamux_emit(state, request, destination, written) -> status.
 * The request gives the connection and stream offsets within state, the
 * first byte in the aligned destination and the remaining byte budget.
 * Return the appended count separately, including when no frame fits.
 */
.option push
.option norvc
LOCAL_FUNCTION libp2p_yamux_emit
    ENTER   64
    mv      s9, a0
    mv      s10, a3
    ld      s1, 0(a1)
    ld      s2, 8(a1)
    ld      s8, 16(a1)
    ld      s4, 24(a1)
    add     s1, s9, s1
    add     s2, s9, s2
    add     s3, a2, s8
    mv      s8, s3
    add     s4, s3, s4
    ld      s5, S_FLAGS(s2)
    ld      s6, S_ID(s2)
    andi    t0, s5, SF_RST
    beqz    t0, 1f
    sub     t0, s4, s3
    li      t1, 12
    bltu    t0, t1, 90f
    mv      a0, s3
    li      a1, YT_WINDOW
    li      a2, YF_RST
    mv      a3, s6
    li      a4, 0
    YAMUX_HEADER_CALL FL
    mv      s3, a0
    ori     s5, s5, SF_DEAD
    j       90f
1:  andi    t0, s5, (SF_SYN | SF_ACK)
    beqz    t0, 2f
    sub     t0, s4, s3
    li      t1, 12
    bltu    t0, t1, 90f
    andi    a2, s5, SF_SYN                  # SF_SYN is 2: YF_SYN after the shift; SF_ACK is 4
    srli    a2, a2, 1
    andi    t0, s5, SF_ACK
    beqz    t0, 10f
    li      a2, YF_ACK
10: mv      a0, s3
    li      a1, YT_WINDOW
    mv      a3, s6
    li      a4, 0
    YAMUX_HEADER_CALL FL
    mv      s3, a0
    andi    t0, s5, SF_ACK
    beqz    t0, 11f
    ld      t0, C_BACKLOG(s1)
    addi    t0, t0, -1
    sd      t0, C_BACKLOG(s1)
11: andi    s5, s5, ~(SF_SYN | SF_ACK)
2:  ld      t0, S_RECV_PEND(s2)
    li      t1, 65536
    bltu    t0, t1, 3f
    sub     t1, s4, s3
    li      t2, 12
    bltu    t1, t2, 90f
    mv      a0, s3
    li      a1, YT_WINDOW
    li      a2, 0
    mv      a3, s6
    mv      a4, t0
    YAMUX_HEADER_CALL FL
    mv      s3, a0
    ld      t0, S_RECV_PEND(s2)
    ld      t1, S_RECV_WIN(s2)
    add     t1, t1, t0
    sd      t1, S_RECV_WIN(s2)
    sd      zero, S_RECV_PEND(s2)
3:  ld      t0, S_Q_HEAD(s2)                # data
    li      t1, NONE
    beq     t0, t1, 4f
    ld      t1, S_SEND_WIN(s2)
    beqz    t1, 90f
    sub     t2, s4, s3
    li      t3, 13
    bltu    t2, t3, 90f
    addi    t2, t2, -12
    mv      a2, t1
    bltu    t1, t2, 31f
    mv      a2, t2
31: mv      a0, s2
    addi    a1, s3, 12
    TAKE_CHUNK 112
    mv      s7, a0
    mv      a4, a0
    mv      a0, s3
    li      a1, YT_DATA
    li      a2, 0
    mv      a3, s6
    YAMUX_HEADER_CALL FL
    add     s3, a0, s7
    ld      t0, S_SEND_WIN(s2)
    sub     t0, t0, s7
    sd      t0, S_SEND_WIN(s2)
    j       3b
4:  andi    t0, s5, SF_FIN                  # FIN after the queue
    beqz    t0, 5f
    andi    t0, s5, SF_FIN_SENT
    bnez    t0, 5f
    sub     t0, s4, s3
    li      t1, 12
    bltu    t0, t1, 90f
    mv      a0, s3
    li      a1, YT_WINDOW
    li      a2, YF_FIN
    mv      a3, s6
    li      a4, 0
    YAMUX_HEADER_CALL FL
    mv      s3, a0
    ori     s5, s5, SF_FIN_SENT
5:  andi    t0, s5, (SF_FIN_SENT | SF_REMOTE_FIN)
    li      t1, (SF_FIN_SENT | SF_REMOTE_FIN)
    bne     t0, t1, 90f
    ori     s5, s5, SF_DEAD
90: sd      s5, S_FLAGS(s2)
    sub     t0, s3, s8
    sd      t0, 0(s10)
    li      a0, 0
    LEAVE   64
END_FUNCTION libp2p_yamux_emit
.option pop

/*
 * libp2p_mplex_emit(state, request, destination, written) -> status.
 * Use the same stream offset, skip and capacity words as yamux_emit.
 * The connection word is reserved. Format the public decimal name in
 * reverse order. Select a payload length before encoding the header so
 * ChunkTake writes directly to its final position in the wire buffer.
 */
.option push
.option norvc
LOCAL_FUNCTION libp2p_mplex_emit
    ENTER   112
    mv      s9, a0
    mv      s10, a3
    ld      s2, 8(a1)
    ld      s1, 16(a1)
    ld      s4, 24(a1)
    add     s2, s9, s2
    add     s1, a2, s1
    mv      s3, s1
    add     s4, s1, s4
    ld      s5, S_FLAGS(s2)
    ld      s6, S_ID(s2)
    andi    t0, s5, SF_RST
    beqz    t0, 1f
    sub     t0, s4, s3
    li      t1, 16
    bltu    t0, t1, 90f
    andi    s7, s5, SF_LOCAL
    addi    s7, s7, MP_RESET_RECEIVER
    li      s8, 0
    j       6f
1:  andi    t0, s5, SF_SYN
    beqz    t0, 3f
    sub     t0, s4, s3
    li      t1, 48
    bltu    t0, t1, 90f
    li      s7, MP_NEW
    li      s8, 0
    mv      t0, s6
    li      t2, 10
    addi    t5, sp, FL
2:  divu    t3, t0, t2
    remu    t4, t0, t2
    addi    t4, t4, '0'
    add     t6, t5, s8
    sb      t4, 0(t6)
    addi    s8, s8, 1
    mv      t0, t3
    bnez    t0, 2b
    j       6f
3:  ld      t0, S_Q_HEAD(s2)
    li      t1, NONE
    beq     t0, t1, 4f
    sub     t2, s4, s3
    li      t1, 17
    bltu    t2, t1, 90f
    addi    t2, t2, -16
    add     t0, s9, t0
    ld      t1, (CH_LEN - HB_HEADER)(t0)
    ld      t3, (CH_DONE - HB_HEADER)(t0)
    sub     s8, t1, t3
    bltu    s8, t2, 31f
    mv      s8, t2
31: andi    s7, s5, SF_LOCAL
    addi    s7, s7, MP_MSG_RECEIVER
    j       6f
4:  andi    t0, s5, SF_FIN
    beqz    t0, 5f
    andi    t0, s5, SF_FIN_SENT
    bnez    t0, 5f
    sub     t0, s4, s3
    li      t1, 16
    bltu    t0, t1, 90f
    andi    s7, s5, SF_LOCAL
    addi    s7, s7, MP_CLOSE_RECEIVER
    li      s8, 0
    j       6f
5:  andi    t0, s5, SF_REMOTE_FIN
    beqz    t0, 90f
    andi    t0, s5, SF_FIN_SENT
    beqz    t0, 90f
    ori     s5, s5, SF_DEAD
    j       90f
6:  slli    a1, s6, 3
    or      a1, a1, s7
    mv      a2, s8
    mv      a0, s3
    MPLEX_HEADER_CALL FL + 32
    mv      s3, a0
    beqz    s7, 7f
    li      t0, MP_CLOSE_RECEIVER
    bltu    s7, t0, 8f
    li      t0, MP_RESET_RECEIVER
    bltu    s7, t0, 9f
    ori     s5, s5, SF_DEAD
    j       90f
7:  addi    t5, sp, FL
71: addi    s8, s8, -1
    add     t6, t5, s8
    lbu     t0, 0(t6)
    sb      t0, 0(s3)
    addi    s3, s3, 1
    bnez    s8, 71b
    andi    s5, s5, ~SF_SYN
    j       3b
8:  mv      a0, s2
    mv      a1, s3
    mv      a2, s8
    TAKE_CHUNK 144
    add     s3, s3, a0
    j       3b
9:  ori     s5, s5, SF_FIN_SENT
    j       5b
90: sd      s5, S_FLAGS(s2)
    sub     t0, s3, s1
    sd      t0, 0(s10)
    li      a0, 0
    LEAVE   112
END_FUNCTION libp2p_mplex_emit
.option pop
.p2align 4
.space 144

/*
 * libp2p_mux_gather(conn, dst, room) -> bytes written: connection frames
 * (pongs, resets of streams without a slot), then the frames of each
 * stream in turn from the cursor; dead streams are freed.
 * s1 conn, s2 position, s3 end, s4 stream index, s5 streams visited,
 * s6 stream, s7 next. The start at sp + FL.
 */
.macro EMIT_MUX_GATHER
LOCAL_FUNCTION libp2p_mux_gather
    ENTER   160, 80
    mv      s1, a0
    mv      s2, a1
    add     s3, a1, a2
    sd      a1, FL(sp)
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_YAMUX
    beqz    t0, 3f
1:  ld      t0, C_PING_COUNT(s1)            # yamux pongs
    beqz    t0, 2f
    sub     t1, s3, s2
    li      t2, 12
    bltu    t1, t2, 9f
    addi    t0, t0, -1
    sd      t0, C_PING_COUNT(s1)
    addi    t1, s1, C_PINGS
    slli    t2, t0, 2
    add     t1, t1, t2
    lwu     a4, 0(t1)
    mv      a0, s2
    li      a1, YT_PING
    li      a2, YF_ACK
    li      a3, 0
    YAMUX_HEADER_CALL FL + 16
    mv      s2, a0
    j       1b
2:  ld      t0, C_RSTS(s1)                  # yamux resets
    beqz    t0, 5f
    sub     t1, s3, s2
    li      t2, 12
    bltu    t1, t2, 9f
    addi    t0, t0, -1
    sd      t0, C_RSTS(s1)
    addi    t1, s1, C_RST_IDS
    slli    t2, t0, 2
    add     t1, t1, t2
    lwu     a3, 0(t1)
    mv      a0, s2
    li      a1, YT_WINDOW
    li      a2, YF_RST
    li      a4, 0
    YAMUX_HEADER_CALL FL + 16
    mv      s2, a0
    j       2b
3:  ld      t0, C_RSTS(s1)                  # mplex resets: the header is stored
    beqz    t0, 5f
    sub     t1, s3, s2
    li      t2, 16
    bltu    t1, t2, 9f
    addi    t0, t0, -1
    sd      t0, C_RSTS(s1)
    addi    t1, s1, C_RST_IDS
    slli    t2, t0, 2
    add     t1, t1, t2
    lwu     a1, 0(t1)
    mv      a0, s2
    li      a2, 0
    MPLEX_HEADER_CALL FL + 8
    mv      s2, a0
    j       3b
5:  ld      s4, C_CURSOR(s1)                # the streams, from the cursor
    li      t0, NONE
    bne     s4, t0, 51f
    ld      s4, C_STREAM_HEAD(s1)
51: ld      s5, C_STREAMS(s1)
6:  beqz    s5, 8f
    li      t0, NONE
    bne     s4, t0, 61f
    ld      s4, C_STREAM_HEAD(s1)
    beq     s4, t0, 8f
61: mv      a0, s4
    STREAM_AT (FL + 80)
    mv      s6, a0
    ld      s7, S_NEXT(s6)
    ld      t0, S_FLAGS(s6)
    andi    t0, t0, SF_DEAD
    bnez    t0, 63f
    sub     a3, s3, s2
    sub     t0, s1, s9
    sub     t1, s6, s9
    sd      t0, (FL + 16)(sp)
    sd      t1, (FL + 24)(sp)
    andi    t0, s2, 7
    sd      t0, (FL + 32)(sp)
    sd      a3, (FL + 40)(sp)
    mv      a0, s9
    addi    a1, sp, (FL + 16)
    andi    a2, s2, -8
    addi    a3, sp, (FL + 48)
    ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_YAMUX
    beqz    t0, 62f
    call    libp2p_yamux_emit
    j       621f
62: call    libp2p_mplex_emit
621:
    ld      a0, (FL + 48)(sp)
    add     a0, s2, a0
    mv      s2, a0
    sub     t0, s3, s2                      # out of room: resume here next time
    li      t1, 32
    bgeu    t0, t1, 63f
    sd      s4, C_CURSOR(s1)
    j       64f
63: ld      t0, S_FLAGS(s6)
    andi    t0, t0, SF_DEAD
    beqz    t0, 64f
    mv      a0, s6
    RELEASE_STREAM 192
64: sub     t0, s3, s2
    li      t1, 32
    bltu    t0, t1, 9f
    mv      s4, s7
    addi    s5, s5, -1
    j       6b
8:  li      t0, NONE
    sd      t0, C_CURSOR(s1)
9:  ld      t0, FL(sp)
    sub     a0, s2, t0
    LEAVE   160, 80
END_FUNCTION libp2p_mux_gather
.endm
.p2align 4
.space 384

/* ---------------------------------------------------------------- Drain */

/*
 * libp2p_drain(): for each TCP connection, while the action list has room and the
 * connection has send window: pending CLOSE actions; bytes before the
 * transport keys as they are; then Noise transport messages of bytes
 * before the muxer and muxer frames, as many as fit in one SEND action.
 * Room that runs out asks for an immediate wakeup.
 * s1 connection, s2 connections left.
 */
.macro EMIT_DRAIN
LOCAL_FUNCTION libp2p_drain
    ENTER   16
    TABLE   s1, ST_CONN_OFF
    ld      s2, ST_CONN_COUNT(s9)
1:  beqz    s2, 9f
    lwu     t0, C_PHASE(s1)
    beqz    t0, 3f
    ld      t0, C_FLAGS(s1)
    andi    t1, t0, CF_QUIC                 # asm-quic sends for QUIC connections
    bnez    t1, 3f
    andi    t0, t0, CF_NEED_CLOSE
    beqz    t0, 2f
    ACTION_ROOM 112
    li      t0, 64
    bltu    a0, t0, 8f
    sub     t0, s1, s9
    sd      t0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_conn_handle
    mv      a0, s1
    ld      a1, SC_ACTIONS(s10)
    addi    a2, sp, (FL + 8)
    call    libp2p_conn_send_close
    j       3f
2:  CONN_LIVE s1, 112
    beqz    a0, 3f
21: mv      a0, s1
    call    libp2p_drain_conn
    li      t0, 2
    beq     a0, t0, 8f                      # the action list is full
    li      t0, 1
    beq     a0, t0, 21b                     # it sent: try again
3:  addi    s1, s1, C_SIZE
    addi    s2, s2, -1
    j       1b
8:  WAKE_AT_FIELD s10, SC_NOW
9:  LEAVE   16
END_FUNCTION libp2p_drain
.endm
.p2align 4
.space 96

/*
 * libp2p_drain_conn(conn) -> 1 when it wrote one SEND action, 0 when the
 * connection has nothing to send or no send window, 2 when the action list
 * has no room.
 * s1 conn, s2 action, s3 data start, s4 bytes written, s5 capacity,
 * s6 bytes of one message, s7 the plaintext, s8 bytes in it.
 */
LOCAL_FUNCTION libp2p_drain_conn
    ENTER   176
    mv      s1, a0
    CFG     t1, LIBP2P_CFG_SEND_WINDOW
    ld      t2, C_INFLIGHT(s1)
    sub     s5, t1, t2                      # send window left
    li      a0, 0
    li      t0, 4096
    bltu    s5, t0, 99f
    li      t0, 262144                      # at most 256 KiB in one action
    bltu    s5, t0, 10f
    mv      s5, t0
10: ACTION_ROOM 272
    addi    t0, a0, -(LIBP2P_ACT_SEND_DATA + 64)
    li      a0, 2
    li      t1, 4096
    blt     t0, t1, 99f
    bltu    s5, t0, 11f
    mv      s5, t0
11: ld      a1, C_OUT_RAW(s1)               # anything to send?
    ld      a2, C_OUT_LEN(s1)
    or      a1, a1, a2
    bnez    a1, 1f
    lwu     a1, C_PHASE(s1)
    li      t1, PH_OPEN
    li      a0, 0
    bne     a1, t1, 99f
    mv      a0, s9
    mv      a1, s1
    addi    a2, sp, FL
    call    libp2p_conn_pending
    ld      a0, FL(sp)
    beqz    a0, 99f
1:  addi    a1, s5, (LIBP2P_ACT_SEND_DATA + 7)
    andi    a1, a1, -8
    li      a0, LIBP2P_ACTION_SEND
    APPEND_ACTION 112
    mv      s2, a0
    li      a0, 2
    beqz    s2, 99f
    addi    s3, s2, LIBP2P_ACT_SEND_DATA
    li      s4, 0
    ld      s8, C_OUT_RAW(s1)               # bytes that go out as they are
    beqz    s8, 2f
    mv      a0, s3
    addi    a1, s1, C_OUT
    mv      a2, s8
    COPY_PACKED FL
    mv      s4, s8
    sd      s8, FL(sp)
    addi    a0, sp, FL
    addi    a1, s1, C_OUT_LEN
    call    libp2p_out_drop
    sd      zero, C_OUT_RAW(s1)
2:  ld      t0, C_FLAGS(s1)
    andi    t0, t0, CF_TRANSPORT
    beqz    t0, 7f
3:  sub     s6, s5, s4                      # one Noise message
    li      t0, (18 + 16)
    bltu    s6, t0, 7f
    addi    s6, s6, -18
    li      t0, LIBP2P_NOISE_PLAIN
    bltu    s6, t0, 31f
    mv      s6, t0
31: SCR     s7, (SC_PLAIN + LIBP2P_BL_FIXED)
    li      s8, 0
    ld      t0, C_OUT_LEN(s1)               # bytes before the muxer
    beqz    t0, 4f
    mv      s8, t0
    bltu    t0, s6, 32f
    mv      s8, s6
32: mv      a0, s7
    addi    a1, s1, C_OUT
    mv      a2, s8
    COPY_PACKED FL
    sd      s8, FL(sp)
    addi    a0, sp, FL
    addi    a1, s1, C_OUT_LEN
    call    libp2p_out_drop
4:  lwu     t0, C_PHASE(s1)
    li      t1, PH_OPEN
    bne     t0, t1, 5f
    mv      a0, s1
    add     a1, s7, s8
    sub     a2, s6, s8
    call    libp2p_mux_gather
    add     s8, s8, a0
5:  beqz    s8, 7f
    mv      a0, s1
    mv      a1, s7
    mv      a2, s8
    add     a3, s3, s4
    call    libp2p_noise_seal
    add     s4, s4, s8
    addi    s4, s4, 18
    j       3b
7:  beqz    s4, 8f
    sd      s4, LIBP2P_ACT_SEND_COUNT(s2)
    CONN_HANDLE s1, s2, LIBP2P_ACT_CONN, 112
    addi    t0, s4, (LIBP2P_ACT_SEND_DATA + 7)
    andi    t0, t0, -8
    sd      t0, FL(sp)
    addi    a0, sp, FL
    mv      a1, s2
    ld      a2, SC_ACTIONS(s10)
    addi    a2, a2, LIBP2P_BL_COUNT
    call    libp2p_action_shrink
    ld      t0, C_INFLIGHT(s1)
    add     t0, t0, s4
    sd      t0, C_INFLIGHT(s1)
    li      a0, 1
    j       99f
8:  sd      zero, FL(sp)                   # nothing after all: drop the action
    addi    a0, sp, FL
    mv      a1, s2
    ld      a2, SC_ACTIONS(s10)
    addi    a2, a2, LIBP2P_BL_COUNT
    call    libp2p_action_shrink
    li      a0, 0
99: LEAVE   176
END_FUNCTION libp2p_drain_conn

/* libp2p_out_drop(count, output): remove a prefix from the output bytes. */
LOCAL_FUNCTION libp2p_out_drop
    ld      t0, 0(a0)
    ld      t1, 0(a1)
    li      t2, C_OUT_CAP
    bltu    t2, t1, 1f
    bltu    t1, t0, 1f
    addi    sp, sp, -80
    sub     t1, t1, t0
    sd      a1, 56(sp)
    sd      t1, 64(sp)
    sd      ra, 72(sp)
    li      t3, 1
    sd      t3, 0(sp)
    sd      zero, 8(sp)
    sd      t2, 16(sp)
    sd      t0, 24(sp)
    sd      zero, 32(sp)
    sd      t1, 40(sp)
    addi    a2, a1, 8
    addi    a1, sp, 48
    mv      a0, sp
    call    libp2p_copy
    bnez    a0, 2f
    ld      t0, 56(sp)
    ld      t1, 64(sp)
    sd      t1, 0(t0)
2:  ld      ra, 72(sp)
    addi    sp, sp, 80
    ret
1:  li      a0, 1
    ret
END_FUNCTION libp2p_out_drop

/* Keep checked calls beyond the smaller output-drop wrapper at their reviewed offsets. */
.p2align 4
.space 64

/* libp2p_conn_pending(state, conn, result) writes one when the open
 * connection has a control frame, window update or sendable data. */
LOCAL_FUNCTION libp2p_conn_pending
    UNWIND_END_PROLOGUE
    ld      a3, ST_STREAM_OFF(a0)
    ld      a4, C_STREAM_HEAD(a1)
    li      a5, 1
    ld      t3, C_PING_COUNT(a1)
    bne     t3, zero, 9f
    ld      t3, C_RSTS(a1)
    bne     t3, zero, 9f
    li      a7, S_SIZE
    li      t0, NONE
    li      a6, SF_FIN
1:  beq     a4, t0, 8f
    mul     t1, a4, a7
    add     t1, t1, a3
    add     t2, a0, t1
    ld      t3, S_FLAGS(t2)
    andi    t4, t3, (SF_SYN | SF_ACK | SF_RST | SF_DEAD)
    bne     t4, zero, 9f
    andi    t4, t3, (SF_FIN | SF_FIN_SENT)
    beq     t4, a6, 9f
    ld      t3, S_RECV_PEND(t2)
    srli    t4, t3, 16
    bne     t4, zero, 9f
    ld      t3, S_Q_HEAD(t2)
    beq     t3, t0, 2f
    ld      t3, C_FLAGS(a1)
    andi    t4, t3, CF_YAMUX
    beq     t4, zero, 9f
    ld      t3, S_SEND_WIN(t2)
    bne     t3, zero, 9f
2:  ld      a4, S_NEXT(t2)
    j       1b
8:  li      a5, 0
9:  sd      a5, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_conn_pending

/* Preserve the reviewed placement of the following gossip section. */
.p2align 4
.space 64
