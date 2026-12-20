/* Convert peer and topic slot indices to disjoint record pointers. */
.macro MESH_REMOVE
    ld      a2, ST_TOPIC_COUNT(s9)
    mul     a0, a0, a2
    add     a0, a0, a1
    slli    a0, a0, 6
    ld      a2, ST_PT_OFF(s9)
    add     a0, a0, a2
    add     a0, s9, a0
    li      a2, T_SIZE
    mul     a1, a1, a2
    ld      a2, ST_TOPIC_OFF(s9)
    add     a1, a1, a2
    add     a1, s9, a1
    MESH_REMOVE_RECORDS
.endm

/* The cell and topic pointers are already in the first two argument registers. */
.macro MESH_REMOVE_RECORDS
    addi    a2, s10, SC_NOW
    addi    a3, s9, (ST_CONFIG + LIBP2P_CFG_SCORING)
    call    libp2p_mesh_remove
.endm

/*
 * gossipsub input of the RISC-V core: the RPC reader of a peer's stream,
 * subscriptions, messages, control messages, the gossipsub events of the
 * application, and peers coming and going. Included by gossip.s.
 */

.macro PARTIAL_FLAGS off
    sd      a0, \off(sp)
    sd      a1, (\off + 8)(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 16)
    call    libp2p_partial_flags
    ld      a0, (\off + 16)(sp)
.endm

/* ---------------------------------------------------------------- Peers */

/*
 * libp2p_gossip_peer_up(state, peerIndex): a peer connected: its IDONTWANT ring is empty,
 * and our gossipsub stream to it opens, with /meshsub/1.3.0 when
 * gossipsub_v13 is on, /meshsub/1.2.0 when gossipsub_v12 is on, then
 * /meshsub/1.1.0 to propose.
 */
LOCAL_FUNCTION libp2p_gossip_peer_up
    .option push
    .option norvc
    addi    sp, sp, -112
    UNWIND_ALLOC 112
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    ld      a5, 0(a1)
    li      a6, P_SIZE
    mul     a5, a5, a6
    ld      a4, ST_PEER_OFF(a0)
    add     a4, a4, a5
    sd      a4, 32(sp)
    add     a4, a4, a0
    li      a3, 0
    sd      a3, P_DW_HEAD(a4)
    sd      a3, P_DW_COUNT(a4)
    addi    a2, sp, 48
    call    libp2p_dw_ring
    ld      a1, 16(sp)
    ld      a5, (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(a1)
    li      a6, DW_SIZE
    mul     a5, a5, a6
    sd      a5, 56(sp)
    li      a3, 0
    sd      a3, 64(sp)
    sd      a5, 72(sp)
    ld      a4, 48(sp)
    add     a1, a1, a4
    addi    a0, sp, 56
    call    libp2p_zero
    ld      a0, 16(sp)
    ld      a4, 32(sp)
    add     a4, a4, a0
    ld      a5, P_CONN(a4)
    li      a6, C_SIZE
    mul     a5, a5, a6
    ld      a4, ST_CONN_OFF(a0)
    add     a4, a4, a5
    sd      a4, 48(sp)
    li      a3, SK_GOSSIP_OUT
    sd      a3, 56(sp)
    li      a3, 0
    sd      a3, 64(sp)
    sd      a3, 72(sp)
    ld      a4, (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(a0)
    ld      a5, (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(a0)
    add     a4, a4, a5
    li      a3, 1
    add     a4, a4, a3
    sd      a4, 80(sp)
    addi    a1, sp, 48
    addi    a2, sp, 88
    call    libp2p_stream_open
    ld      a3, 88(sp)
    beqz    a3, 9f
    ld      a0, 16(sp)
    addi    a1, sp, 88
    addi    a2, sp, 96
    call    libp2p_stream_index
    ld      a0, 16(sp)
    ld      a4, 32(sp)
    add     a4, a4, a0
    ld      a3, 96(sp)
    sd      a3, P_GS_OUT(a4)
9:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 112
    UNWIND_FREE 112
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gossip_peer_up

/* libp2p_gossip_peer_down(state, request) -> status.
 * The request holds the peer index, current time, topic count and state-relative
 * offsets of the peer's first cell and the first topic. Borrow its first word
 * for promise removal. Preserve the peer's backoffs and retained scores. */
LOCAL_FUNCTION libp2p_gossip_peer_down
    .option push
    .option norvc
    addi    sp, sp, -64
    sd      ra, 56(sp)
    addi    t0, a1, 8
    sd      t0, 8(sp)
    addi    t0, a0, (ST_CONFIG + LIBP2P_CFG_SCORING)
    sd      t0, 16(sp)
    ld      t0, 16(a1)
    sd      t0, 24(sp)
    ld      t0, 24(a1)
    add     t0, a0, t0
    sd      t0, 32(sp)
    ld      t0, 32(a1)
    add     t0, a0, t0
    sd      t0, 40(sp)
    call    libp2p_promise_drop_peer
1:  ld      t0, 24(sp)
    beqz    t0, 9f
    ld      a0, 32(sp)
    ld      a1, 40(sp)
    ld      t0, T_USED(a1)
    beqz    t0, 3f
    ld      t0, PT_FLAGS(a0)
    andi    t0, t0, PTF_MESH
    beqz    t0, 2f
    ld      a2, 8(sp)
    ld      a3, 16(sp)
    call    libp2p_mesh_remove
    ld      a0, 32(sp)
    ld      a1, 40(sp)
2:  ld      t0, PT_FLAGS(a0)
    andi    t1, t0, PTF_SUBSCRIBED
    ld      t2, T_PEERS(a1)
    sub     t2, t2, t1
    sd      t2, T_PEERS(a1)
    srli    t0, t0, 2
    andi    t1, t0, 1
    ld      t3, T_FANOUT(a1)
    sub     t3, t3, t1
    sd      t3, T_FANOUT(a1)
    sd      zero, PT_FLAGS(a0)
    ld      t0, T_FLAGS(a1)
    ld      t1, T_MESH(a1)
    or      t0, t0, t2
    or      t0, t0, t1
    or      t0, t0, t3
    bnez    t0, 3f
    sd      zero, T_USED(a1)
3:  addi    a0, a0, PT_SIZE
    addi    a1, a1, T_SIZE
    sd      a0, 32(sp)
    sd      a1, 40(sp)
    ld      t0, 24(sp)
    addi    t0, t0, -1
    sd      t0, 24(sp)
    j       1b
9:  li      a0, 0
    ld      ra, 56(sp)
    addi    sp, sp, 64
    ret
    .option pop
END_FUNCTION libp2p_gossip_peer_down

/* libp2p_gossip_out_ready(state, request) -> status.
 * Advertise negotiated extensions before sending active subscriptions.
 * Topic used words are zero or one. Bit zero of the flags selects subscriptions. */
LOCAL_FUNCTION libp2p_gossip_out_ready
    .option push
    .option norvc
    addi    sp, sp, -128
    UNWIND_ALLOC 128
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, 16(a1)
    sd      a2, 88(sp)
    add     a2, a0, a2
    ld      a3, P_FLAGS(a2)
    ld      a4, 24(a1)
    or      a3, a3, a4
    sd      a3, P_FLAGS(a2)
    ld      a3, 32(a1)
    beqz    a3, 4f
    addi    a1, sp, 48
    call    libp2p_gs_send_ext
4:  ld      a1, 16(sp)
    ld      a4, 8(a1)
    ld      a2, 0(a1)
1:  beqz    a4, 9f
    sd      a2, 96(sp)
    ld      a0, 8(sp)
    add     a0, a0, a2
    addi    a2, a2, T_SIZE
    addi    a4, a4, -1
    sd      a2, 24(sp)
    sd      a4, 32(sp)
    ld      a3, 16(a1)
    sd      a3, 88(sp)
    li      a3, 1
    sd      a3, 104(sp)
    ld      a5, T_USED(a0)
    ld      a6, T_FLAGS(a0)
    srli    a7, a6, 2
    and     a7, a7, a3
    sd      a7, 112(sp)
    srli    a7, a6, 3
    and     a7, a7, a3
    sd      a7, 120(sp)
    and     a3, a5, a6
    beqz    a3, 2f
    ld      a0, 8(sp)
    addi    a1, sp, 48
    call    libp2p_gs_send_sub
2:  ld      a2, 24(sp)
    ld      a4, 32(sp)
    ld      a1, 16(sp)
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 128
    UNWIND_FREE 128
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gossip_out_ready
.p2align 4
.space 32

/*
 * libp2p_gossip_in_ready(state, query) records the peer's inbound stream.
 * The aligned query word is the stream's state-relative offset.
 * Clears the three extension-negotiation flags and returns status zero.
 */
LOCAL_FUNCTION libp2p_gossip_in_ready
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    addi    a2, sp, 24
    call    libp2p_stream_index
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      t0, 0(a1)
    add     t0, a0, t0
    ld      t0, S_PEER(t0)
    sd      t0, 32(sp)
    addi    a1, sp, 32
    addi    a2, sp, 40
    call    libp2p_peer_at
    ld      t0, 40(sp)
    ld      t1, 8(sp)
    add     t0, t0, t1
    ld      t1, 24(sp)
    sd      t1, P_GS_IN(t0)
    ld      t1, P_FLAGS(t0)
    andi    t1, t1, ~(PF_EXT_SEEN | PF_EXT_GOT | PF_PARTIAL)
    sd      t1, P_FLAGS(t0)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_in_ready

/* libp2p_gs_announce(state, request) -> status.
 * The request contains the peer table offset and count, topic offset, subscription
 * bit and two negotiated extension bits. The sender gets a private record. */
.macro GS_ANNOUNCE
    ld      t0, ST_PEER_OFF(s9)
    sd      t0, FL(sp)
    ld      t0, ST_PEER_COUNT(s9)
    sd      t0, (FL + 8)(sp)
    sub     t0, a0, s9
    sd      t0, (FL + 16)(sp)
    sd      a1, (FL + 24)(sp)
    ld      t0, T_FLAGS(a0)
    srli    t1, t0, 2
    and     t1, t1, a1
    srli    t0, t0, 3
    and     t0, t0, a1
    sd      t1, (FL + 32)(sp)
    sd      t0, (FL + 40)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_gs_announce
.endm
LOCAL_FUNCTION libp2p_gs_announce
    .option push
    .option norvc
    addi    sp, sp, -128
    UNWIND_ALLOC 128
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a4, 8(a1)
    ld      a2, 0(a1)
1:  beqz    a4, 9f
    sd      a2, 88(sp)
    ld      a0, 8(sp)
    add     a0, a0, a2
    addi    a2, a2, P_SIZE
    addi    a4, a4, -1
    sd      a2, 24(sp)
    sd      a4, 32(sp)
    ld      a3, 16(a1)
    sd      a3, 96(sp)
    ld      a3, 24(a1)
    sd      a3, 104(sp)
    ld      a3, 32(a1)
    sd      a3, 112(sp)
    ld      a3, 40(a1)
    sd      a3, 120(sp)
    addi    a1, sp, 48
    call    libp2p_gs_ready
    ld      a3, 48(sp)
    beqz    a3, 2f
    ld      a0, 8(sp)
    addi    a1, sp, 48
    call    libp2p_gs_send_sub
2:  ld      a2, 24(sp)
    ld      a4, 32(sp)
    ld      a1, 16(sp)
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 128
    UNWIND_FREE 128
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_announce


/* ---------------------------------------------------------------- RPC reader */

/*
 * libp2p_gossip_rx(stream, p, n): bytes of a peer's gossipsub stream: each RPC
 * is a varint length, then that many bytes, read into one heap block and
 * handled whole. An RPC above max_rpc resets the stream; one the heap
 * cannot hold is skipped. A block that PARTIAL actions refer to stays, on
 * the ST_KEPT_RPC list, until the next step.
 * s1 stream, s2 p, s3 bytes left, s4 RPC length, s5 got, s6 bytes, s7 block.
 */
.macro EMIT_GOSSIP_RX
LOCAL_FUNCTION libp2p_gossip_rx
    ENTER   160
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
1:  beqz    s3, 9f
    lwu     t0, S_USED(s1)
    beqz    t0, 9f
    ld      s4, S_RPC_LEN(s1)
    bnez    s4, 3f
    lbu     t0, 0(s2)                       # the length prefix
    addi    s2, s2, 1
    addi    s3, s3, -1
    ld      t1, S_RPC_VARINT(s1)
    ld      t2, S_RPC_SHIFT(s1)
    li      t3, 35
    bltu    t3, t2, 8f
    andi    t3, t0, 0x7F
    sll     t3, t3, t2
    or      t1, t1, t3
    addi    t2, t2, 7
    sd      t1, S_RPC_VARINT(s1)
    sd      t2, S_RPC_SHIFT(s1)
    andi    t0, t0, 0x80
    bnez    t0, 1b
    sd      zero, S_RPC_VARINT(s1)
    sd      zero, S_RPC_SHIFT(s1)
    beqz    t1, 1b                          # an empty RPC
    CFG     t3, LIBP2P_CFG_MAX_RPC
    bltu    t3, t1, 8f
    sd      t1, S_RPC_LEN(s1)
    sd      zero, S_RPC_GOT(s1)
    mv      a0, t1
    HEAP_ALLOC
    sd      a0, S_RPC_BUF(s1)               # 0: the bytes are skipped
    j       1b
3:  ld      s5, S_RPC_GOT(s1)               # the body
    sub     t0, s4, s5
    mv      s6, s3
    bltu    s3, t0, 31f
    mv      s6, t0
31: ld      s7, S_RPC_BUF(s1)
    beqz    s7, 4f
    add     a0, s9, s7
    add     a0, a0, s5
    mv      a1, s2
    mv      a2, s6
    COPY_PACKED FL
4:  add     s2, s2, s6
    sub     s3, s3, s6
    add     s5, s5, s6
    sd      s5, S_RPC_GOT(s1)
    bltu    s5, s4, 1b
    sd      zero, S_RPC_LEN(s1)
    sd      zero, S_RPC_GOT(s1)
    sd      zero, S_RPC_BUF(s1)
    beqz    s7, 1b
    ld      a0, S_PEER(s1)
    add     a1, s9, s7
    mv      a2, s4
    call    libp2p_rpc_handle
    beqz    a0, 5f
    add     t0, s9, s7                      # kept until the next step
    ld      t1, ST_KEPT_RPC(s9)
    sd      t1, (HB_NEXT - HB_HEADER)(t0)
    sd      s7, ST_KEPT_RPC(s9)
    j       1b
5:  mv      a0, s7
    sd      a0, 104(sp)
    mv      a0, s9
    addi    a1, sp, 104
    call    libp2p_heap_free
    j       1b
8:  ABORT_STREAM s1, LIBP2P_REASON_PROTOCOL
9:  LEAVE   160
END_FUNCTION libp2p_gossip_rx
.endm
.p2align 4
.space 272

/*
 * libp2p_rpc_handle(peer index, p, n) -> 1 when a PARTIAL action refers to
 * the bytes of the RPC, else 0: one whole RPC of a peer: subscriptions,
 * published messages, control and partial messages, in their order. A
 * graylisted peer is not heard; a field that is not well formed ends the
 * RPC. After the first RPC, the extensions of the peer are known.
 * s1 peer index, s2 p, s3 end, s4 peer, s5 result.
 */
.macro EMIT_RPC_HANDLE
LOCAL_FUNCTION libp2p_rpc_handle
    ENTER   80
    mv      s1, a0
    mv      s2, a1
    add     s3, a1, a2
    li      s5, 0
    mv      a0, s1
    PEER_AT FL
    mv      s4, a0
    lwu     t0, P_STATE(s4)
    li      t1, PS_CONNECTED
    bne     t0, t1, 9f
    mv      a0, s4
    mv      a1, a0
    mv      a0, s9
    addi    a2, s10, SC_NOW
    addi    a3, sp, 112
    call    libp2p_score
    fld     fa0, 112(sp)
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_GRAYLIST_THRESHOLD)(s9)
    flt.d   t0, fa0, fa1
    bnez    t0, 8f
1:  mv      a0, s2
    mv      a1, s3
    PB_NEXT 144, s2
    li      t0, 1
    bne     a0, t0, 8f
    mv      s2, a5
    li      t0, 2
    bne     a2, t0, 1b
    mv      a0, s1
    mv      t1, a1
    mv      a1, a3
    mv      a2, a4
    li      t0, 1
    bne     t1, t0, 2f
    sub     a1, a1, s9
    sd      a0, 144(sp)
    sd      a1, 152(sp)
    sd      a2, 160(sp)
    mv      a0, s9
    addi    a1, sp, 144
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_rpc_sub
    j       1b
2:  li      t0, 2
    bne     t1, t0, 3f
    sub     a1, a1, s9
    sd      a0, 144(sp)
    sd      a1, 152(sp)
    sd      a2, 160(sp)
    mv      a0, s9
    addi    a1, sp, 144
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_rpc_msg
    j       1b
3:  li      t0, 3
    bne     t1, t0, 4f
    call    libp2p_rpc_control
    j       1b
4:  li      t0, 10
    bne     t1, t0, 1b
    sub     a1, a1, s9
    sd      a0, 144(sp)
    sd      a1, 152(sp)
    sd      a2, 160(sp)
    mv      a0, s9
    addi    a1, sp, 144
    ld      a2, SC_ACTIONS(s10)
    addi    a3, sp, 168
    call    libp2p_rpc_partial
    bnez    a0, 1b
    ld      a0, 168(sp)
    or      s5, s5, a0
    j       1b
8:  ld      t0, P_FLAGS(s4)                 # its extensions are known now
    ori     t0, t0, PF_EXT_SEEN
    sd      t0, P_FLAGS(s4)
9:  mv      a0, s5
    LEAVE   80
END_FUNCTION libp2p_rpc_handle
.endm

.p2align 4
.space 224

.p2align 4
.space 64

/* Append a PEER_TOPIC action. The request holds the handle and subscription bit.
 * Clear the final aligned word before writing the name and its length. */
LOCAL_FUNCTION libp2p_peer_topic
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a3, T_LEN(a1)
    addi    a4, a3, (LIBP2P_ACT_PT_TOPIC + 7)
    andi    a4, a4, -8
    ld      a5, 8(a0)
    ld      a6, 16(a0)
    add     a5, a5, a6
    ld      a7, 0(a0)
    sub     a7, a7, a5
    bltu    a7, a4, 8f
    add     a5, a0, a5
    ld      a7, 0(a2)
    ld      t0, 8(a2)
    add     a6, a6, a4
    sd      a6, 16(a0)
    sd      a4, 0(a5)
    li      a6, LIBP2P_ACTION_PEER_TOPIC
    sd      a6, 8(a5)
    sd      a7, 16(a5)
    sd      t0, 24(a5)
    add     a6, a5, a4
    sd      zero, -8(a6)
    sd      a3, 32(a5)
    addi    a1, a1, T_NAME
    addi    a5, a5, LIBP2P_ACT_PT_TOPIC
    li      a2, 0
1:  beq     a2, a3, 2f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       1b
2:  li      a0, 0
    ret
8:  li      a0, 1
    ret
    .option pop
END_FUNCTION libp2p_peer_topic

/* Preserve downstream verified code locations. */
.p2align 4
.space 192

.macro EMIT_RPC_SUB
/* libp2p_rpc_sub(state, request, actions, now) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_sub
    .option push
    .option norvc
    addi    sp, sp, -640
    UNWIND_ALLOC 640
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    sd      a3, 40(sp)
    ld      a5, 0(a1)
    ld      a4, 1328(a0)
    add     a4, a4, a0
    mv      a6, a5
    li      a7, 184
    mul     a6, a6, a7
    add     a4, a4, a6
    ld      a6, 0(a4)
    slli    a6, a6, 32
    or      a6, a6, a5
    sd      a6, 48(sp)
    ld      a4, 8(a1)
    sd      a4, 56(sp)
    ld      a5, 16(a1)
    sd      a5, 64(sp)
    li      a6, 0
    sd      a6, 72(sp)
    sd      a6, 80(sp)
    sd      a6, 120(sp)
    sd      a6, 128(sp)

/* Decode the next SubOpts field from the packet. */
830:
    ld      a0, 16(sp)
    ld      a4, 56(sp)
    add     a0, a0, a4
    andi    a0, a0, -8
    andi    a4, a4, 7
    sd      a4, 144(sp)
    ld      a5, 64(sp)
    sd      a5, 152(sp)
    addi    a1, sp, 144
    call    libp2p_pb_next
    ld      a4, 144(sp)
    beq     a4, zero, 835f
    li      t0, 1
    bne     a4, t0, 846f
    ld      a4, 56(sp)
    ld      a5, 64(sp)
    ld      a6, 184(sp)
    sub     a5, a5, a6
    sd      a5, 64(sp)
    add     a6, a6, a4
    sd      a6, 56(sp)
    ld      a5, 152(sp)
    ld      a6, 160(sp)
    ld      a7, 168(sp)
    li      t0, 2
    bne     a5, t0, 831f
    li      t0, 2
    bne     a6, t0, 830b
    add     a4, a4, a7
    sd      a4, 120(sp)
    ld      a7, 176(sp)
    sd      a7, 128(sp)
    j       830b

/* Ignore non-varint options. */
831:
    bne     a6, zero, 830b
    li      t0, 1
    bne     a5, t0, 833f
    beq     a7, zero, 832f
    li      a7, 1

/* Store the subscription bit. */
832:
    sd      a7, 72(sp)
    j       830b

/* A request also declares support. */
833:
    beq     a7, zero, 830b
    li      t0, 3
    bne     a5, t0, 834f
    li      a7, 24
    sd      a7, 80(sp)
    j       830b

/* Remember support without clearing requests. */
834:
    li      t0, 4
    bne     a5, t0, 830b
    ld      a7, 80(sp)
    ori     a7, a7, 16
    sd      a7, 80(sp)
    j       830b

/* Require a topic of 1 to 256 bytes. */
835:
    ld      a6, 128(sp)
    beq     a6, zero, 846f
    li      t0, 257
    bgeu    a6, t0, 846f
    ld      a4, 16(sp)
    ld      a5, 120(sp)
    add     a4, a4, a5
    addi    a5, sp, 208
    sd      a6, 192(sp)

/* Stage the topic in a private, aligned record. */
836:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 836b
    addi    a0, sp, 208
    addi    a1, sp, 192
    addi    a2, sp, 200
    call    libp2p_hash
    ld      a0, 16(sp)
    addi    a1, sp, 192
    addi    a2, sp, 464
    call    libp2p_topic_find
    ld      a4, 464(sp)
    li      t0, -1
    bne     a4, t0, 838f
    ld      a6, 72(sp)
    beq     a6, zero, 846f
    ld      a0, 16(sp)
    ld      a5, 1344(a0)
    add     a5, a5, a0
    ld      a6, 1352(a0)
    li      a4, 0

/* Find the first unused topic row. */
837:
    beq     a6, zero, 846f
    ld      a7, 0(a5)
    beq     a7, zero, 838f
    addi    a5, a5, 456
    addi    a4, a4, 1
    addi    a6, a6, -1
    j       837b

/* Compute the selected topic and peer membership addresses. */
838:
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a5, 0(a1)
    ld      a6, 1352(a0)
    mul     a5, a5, a6
    add     a5, a5, a4
    slli    a5, a5, 6
    ld      a6, 1360(a0)
    add     a5, a5, a6
    add     a5, a5, a0
    sd      a5, 96(sp)
    li      a7, 456
    mul     a4, a4, a7
    ld      a6, 1344(a0)
    add     a4, a4, a6
    add     a4, a4, a0
    sd      a4, 104(sp)
    ld      a6, 0(a5)
    andi    a6, a6, 1
    ld      a7, 72(sp)
    bne     a6, a7, 839f
    beq     a7, zero, 846f
    j       843f

/* Queue the transition before changing any state. */
839:
    sd      a7, 56(sp)
    ld      a0, 32(sp)
    addi    a1, sp, 176
    addi    a2, sp, 48
    call    libp2p_peer_topic
    bne     a0, zero, 847f
    ld      a6, 72(sp)
    beq     a6, zero, 844f
    ld      a6, 464(sp)
    li      t0, -1
    bne     a6, t0, 842f
    ld      a4, 104(sp)
    li      a7, 1
    sd      a7, 0(a4)
    li      a7, 0
    sd      a7, 8(a4)
    ld      a6, 128(sp)
    sd      a6, 16(a4)
    ld      a6, 200(sp)
    sd      a6, 24(a4)
    mv      a5, a4
    addi    a5, a5, 32
    li      a6, 53

/* Clear the name and counters of the new row. */
840:
    sd      a7, 0(a5)
    addi    a5, a5, 8
    addi    a6, a6, -1
    bne     a6, zero, 840b
    mv      a5, a4
    addi    a5, a5, 32
    addi    a4, sp, 208
    ld      a6, 128(sp)

/* Copy the exact name into the new topic. */
841:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 841b

/* Count the new subscriber. */
842:
    ld      a4, 104(sp)
    ld      a5, 312(a4)
    addi    a5, a5, 1
    sd      a5, 312(a4)

/* Replace the partial flags and set the subscribed bit. */
843:
    ld      a5, 96(sp)
    ld      a6, 0(a5)
    andi    a6, a6, -25
    ld      a7, 80(sp)
    or      a6, a6, a7
    ori     a6, a6, 1
    sd      a6, 0(a5)
    j       846f

/* Apply the mesh departure penalty when needed. */
844:
    ld      a0, 96(sp)
    ld      a6, 0(a0)
    andi    a6, a6, 2
    beq     a6, zero, 845f
    ld      a1, 104(sp)
    ld      a2, 40(sp)
    ld      a3, 16(sp)
    addi    a3, a3, 920
    /* Initialize the scratch registers required by the scoring ABI. */
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      a4, 0
    li      a5, 0
    li      a6, 0
    li      a7, 0
    li      t3, 0
    li      t4, 0
    li      t5, 0
    li      t6, 0
    call    libp2p_mesh_remove

/* Drop membership and release an unreferenced topic. */
845:
    ld      a0, 96(sp)
    ld      a1, 104(sp)
    ld      a4, 0(a0)
    mv      a5, a4
    srli    a5, a5, 2
    andi    a5, a5, 1
    ld      a6, 296(a1)
    sub     a6, a6, a5
    sd      a6, 296(a1)
    andi    a4, a4, -32
    sd      a4, 0(a0)
    ld      a5, 312(a1)
    addi    a5, a5, -1
    sd      a5, 312(a1)
    ld      a4, 8(a1)
    ld      a7, 288(a1)
    or      a4, a4, a7
    or      a4, a4, a6
    or      a4, a4, a5
    bne     a4, zero, 846f
    sd      a4, 0(a1)

/* Return success. */
846:
    li      a0, 0

/* On insufficient action space the node state is untouched. */
847:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 640
    UNWIND_FREE 640
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_rpc_sub
.endm

.macro EMIT_RPC_MSG
/* libp2p_rpc_msg(state, request, actions, now) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_msg
    .option push
    .option norvc
    addi    sp, sp, -640
    UNWIND_ALLOC 640
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    sd      a3, 40(sp)
    ld      a5, 0(a1)
    ld      a4, 1328(a0)
    add     a4, a4, a0
    mv      a6, a5
    li      a7, 184
    mul     a6, a6, a7
    add     a4, a4, a6
    ld      a6, 0(a4)
    slli    a6, a6, 32
    or      a6, a6, a5
    sd      a6, 48(sp)
    ld      a4, 8(a1)
    sd      a4, 56(sp)
    ld      a5, 16(a1)
    sd      a5, 64(sp)
    li      a6, 0
    sd      a6, 72(sp)
    sd      a6, 80(sp)
    sd      a6, 88(sp)
    sd      a6, 120(sp)
    sd      a6, 128(sp)

/* Read the next protobuf field. */
830:
    ld      a0, 16(sp)
    ld      a4, 56(sp)
    add     a0, a0, a4
    andi    a0, a0, -8
    andi    a4, a4, 7
    sd      a4, 144(sp)
    ld      a5, 64(sp)
    sd      a5, 152(sp)
    addi    a1, sp, 144
    call    libp2p_pb_next
    ld      a4, 144(sp)
    beq     a4, zero, 833f
    li      t0, 1
    bne     a4, t0, 844f
    ld      a4, 56(sp)
    ld      a5, 64(sp)
    ld      a6, 184(sp)
    sub     a5, a5, a6
    sd      a5, 64(sp)
    add     a6, a6, a4
    sd      a6, 56(sp)
    ld      a5, 152(sp)
    ld      a6, 160(sp)
    ld      a7, 168(sp)
    li      t0, 4
    bne     a5, t0, 831f
    li      t0, 2
    bne     a6, t0, 830b
    add     a4, a4, a7
    sd      a4, 120(sp)
    ld      a7, 176(sp)
    sd      a7, 128(sp)
    j       830b

/* Remember the last data field. */
831:
    li      t0, 2
    bne     a5, t0, 832f
    li      t0, 2
    bne     a6, t0, 830b
    add     a4, a4, a7
    sd      a4, 72(sp)
    ld      a7, 176(sp)
    sd      a7, 80(sp)
    j       830b

/* Reject signing fields under StrictNoSign. */
832:
    li      t0, 7
    bgeu    a5, t0, 830b
    li      a7, 1
    sd      a7, 88(sp)
    j       830b

/* Require a topic of 1 to 256 bytes. */
833:
    ld      a6, 128(sp)
    beq     a6, zero, 844f
    li      t0, 257
    bgeu    a6, t0, 844f
    ld      a4, 16(sp)
    ld      a5, 120(sp)
    add     a4, a4, a5
    addi    a5, sp, 208
    sd      a6, 192(sp)

/* Stage the topic for hashing and lookup. */
834:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 834b
    addi    a0, sp, 208
    addi    a1, sp, 192
    addi    a2, sp, 200
    call    libp2p_hash
    ld      a0, 16(sp)
    addi    a1, sp, 192
    addi    a2, sp, 464
    call    libp2p_topic_find
    ld      a4, 464(sp)
    li      t0, -1
    beq     a4, t0, 844f
    ld      a0, 16(sp)
    ld      a6, 1344(a0)
    add     a6, a6, a0
    li      a7, 456
    mul     a4, a4, a7
    add     a6, a6, a4
    ld      a7, 8(a6)
    andi    a7, a7, 1
    beq     a7, zero, 844f
    ld      a4, 88(sp)
    bne     a4, zero, 835f
    ld      a4, 80(sp)
    ld      a5, 696(a0)
    bgeu    a5, a4, 836f

/* Count invalid messages for subscribed topics. */
835:
    ld      a1, 24(sp)
    ld      a4, 0(a1)
    sd      a4, 96(sp)
    ld      a4, 464(sp)
    sd      a4, 104(sp)
    li      a4, 1
    sd      a4, 112(sp)
    addi    a1, sp, 96
    /* Initialize the scratch registers required by the scoring ABI. */
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      a2, 0
    li      a3, 0
    li      a4, 0
    li      a5, 0
    li      a6, 0
    li      a7, 0
    li      t3, 0
    li      t4, 0
    li      t5, 0
    li      t6, 0
    call    libp2p_score_invalid
    j       844f

/* Find a pending slot without modifying it. */
836:
    ld      a5, 1424(a0)
    add     a5, a5, a0
    ld      a6, 1432(a0)
    li      a4, 0

/* Check the high half of the pending header. */
837:
    beq     a6, zero, 844f
    ld      a7, 0(a5)
    mv      a3, a7
    srli    a3, a3, 32
    beq     a3, zero, 838f
    addi    a5, a5, 96
    addi    a4, a4, 1
    addi    a6, a6, -1
    j       837b

/* Check action capacity before allocating. */
838:
    sd      a5, 96(sp)
    addi    a7, a7, 1
    slli    a7, a7, 32
    or      a7, a7, a4
    sd      a7, 104(sp)
    ld      a1, 32(sp)
    ld      a4, 0(a1)
    ld      a5, 8(a1)
    ld      a6, 16(a1)
    add     a5, a5, a6
    sub     a4, a4, a5
    ld      a7, 128(sp)
    addi    a7, a7, 63
    andi    a7, a7, -8
    li      a0, 1
    bgeu    a4, a7, 839f
    j       845f

/* Save the action geometry and reserve heap space. */
839:
    add     a5, a5, a1
    sd      a5, 480(sp)
    sd      a7, 488(sp)
    add     a6, a6, a7
    sd      a6, 496(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 80
    addi    a2, sp, 472
    call    libp2p_heap_alloc
    ld      a5, 472(sp)
    beq     a5, zero, 844f
    ld      a4, 16(sp)
    add     a5, a5, a4
    ld      a6, 80(sp)
    beq     a6, zero, 841f
    ld      a7, 72(sp)
    add     a4, a4, a7

/* Copy packet data to the allocation. */
840:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 840b

/* Initialize the pending request and generation. */
841:
    ld      a4, 96(sp)
    ld      a5, 104(sp)
    srli    a5, a5, 32
    li      a6, 1
    slli    a6, a6, 32
    or      a5, a5, a6
    sd      a5, 0(a4)
    ld      a1, 24(sp)
    ld      a5, 0(a1)
    sd      a5, 8(a4)
    ld      a5, 464(sp)
    sd      a5, 16(a4)
    ld      a5, 472(sp)
    sd      a5, 24(a4)
    ld      a5, 80(sp)
    sd      a5, 32(a4)
    ld      a1, 40(sp)
    ld      a5, 0(a1)
    sd      a5, 40(a4)
    li      a5, 0
    sd      a5, 48(a4)
    sd      a5, 56(a4)
    sd      a5, 64(a4)
    sd      a5, 72(a4)
    sd      a5, 80(a4)
    sd      a5, 88(a4)

/* Write MESSAGE and zero the final word before copying. */
842:
    ld      a1, 32(sp)
    ld      a5, 496(sp)
    sd      a5, 16(a1)
    ld      a4, 480(sp)
    ld      a6, 488(sp)
    sd      a6, 0(a4)
    li      a5, 16
    sd      a5, 8(a4)
    ld      a5, 104(sp)
    sd      a5, 16(a4)
    ld      a5, 48(sp)
    sd      a5, 24(a4)
    ld      a5, 472(sp)
    sd      a5, 32(a4)
    ld      a5, 80(sp)
    sd      a5, 40(a4)
    ld      a5, 128(sp)
    sd      a5, 48(a4)
    add     a6, a6, a4
    li      a5, 0
    addi    a6, a6, -8
    sd      a5, 0(a6)
    mv      a5, a4
    addi    a5, a5, 56
    addi    a4, sp, 208
    ld      a6, 128(sp)

/* Copy the topic into the action. */
843:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 843b

/* Return success. */
844:
    li      a0, 0

/* Report capacity failure without modifying state. */
845:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 640
    UNWIND_FREE 640
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_rpc_msg
.endm
.p2align 4
.space 896

/* Keep the reviewed code after the larger IHAVE request setup in place. */
.p2align 4
.space 48


.p2align 4
.space 192

.macro EMIT_RPC_PARTIAL
/* libp2p_rpc_partial(state, request, actions, retained) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_partial
    .option push
    .option norvc
    addi    sp, sp, -496
    UNWIND_ALLOC 496
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    sd      a2, 32(sp)
    sd      a3, 40(sp)
    ld      a4, 1216(a0)
    beq     a4, zero, 841f
    ld      a5, 0(a1)
    ld      a4, 1328(a0)
    add     a4, a4, a0
    mv      a6, a5
    li      a7, 184
    mul     a6, a6, a7
    add     a4, a4, a6
    ld      a7, 72(a4)
    andi    a7, a7, 64
    beq     a7, zero, 841f
    ld      a6, 0(a4)
    slli    a6, a6, 32
    or      a6, a6, a5
    sd      a6, 48(sp)
    ld      a4, 8(a1)
    sd      a4, 56(sp)
    ld      a5, 16(a1)
    sd      a5, 64(sp)
    li      a6, 0
    sd      a6, 72(sp)
    sd      a6, 80(sp)
    sd      a6, 88(sp)
    sd      a6, 96(sp)
    sd      a6, 104(sp)
    sd      a6, 112(sp)
    sd      a6, 120(sp)
    sd      a6, 128(sp)
    sd      a6, 136(sp)

/* Read one protobuf field from the unconsumed slice. */
830:
    ld      a0, 16(sp)
    ld      a4, 56(sp)
    add     a0, a0, a4
    andi    a0, a0, -8
    andi    a4, a4, 7
    sd      a4, 144(sp)
    ld      a5, 64(sp)
    sd      a5, 152(sp)
    addi    a1, sp, 144
    call    libp2p_pb_next
    ld      a4, 144(sp)
    beq     a4, zero, 834f
    li      t0, 1
    bne     a4, t0, 841f
    ld      a4, 56(sp)
    ld      a5, 64(sp)
    ld      a6, 184(sp)
    sub     a5, a5, a6
    sd      a5, 64(sp)
    add     a6, a6, a4
    sd      a6, 56(sp)
    ld      a5, 160(sp)
    li      t0, 2
    bne     a5, t0, 830b
    ld      a5, 152(sp)
    ld      a6, 168(sp)
    add     a4, a4, a6
    ld      a7, 176(sp)
    li      t0, 1
    beq     a5, t0, 831f
    li      t0, 2
    beq     a5, t0, 832f
    li      t0, 3
    beq     a5, t0, 833f
    li      t0, 4
    bne     a5, t0, 830b
    sd      a4, 104(sp)
    sd      a7, 112(sp)
    j       830b

/* Retain the last topic. */
831:
    sd      a4, 120(sp)
    sd      a7, 128(sp)
    j       830b

/* Retain the last group. */
832:
    sd      a4, 72(sp)
    sd      a7, 80(sp)
    j       830b

/* Retain the last message. */
833:
    sd      a4, 88(sp)
    sd      a7, 96(sp)
    j       830b

/* Require a group field and a topic of 1 to 256 bytes. */
834:
    ld      a5, 72(sp)
    beq     a5, zero, 841f
    ld      a6, 128(sp)
    beq     a6, zero, 841f
    li      t0, 257
    bgeu    a6, t0, 841f
    ld      a4, 16(sp)
    ld      a5, 120(sp)
    add     a4, a4, a5
    addi    a5, sp, 208
    sd      a6, 192(sp)

/* Copy the topic into the aligned lookup key. */
835:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 835b
    addi    a0, sp, 208
    addi    a1, sp, 192
    addi    a2, sp, 200
    call    libp2p_hash
    ld      a0, 16(sp)
    addi    a1, sp, 192
    addi    a2, sp, 464
    call    libp2p_topic_find
    ld      a4, 464(sp)
    li      t0, -1
    beq     a4, t0, 836f
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a5, 0(a1)
    ld      a6, 1352(a0)
    mul     a5, a5, a6
    add     a5, a5, a4
    slli    a5, a5, 6
    ld      a6, 1360(a0)
    add     a5, a5, a6
    add     a5, a5, a0
    ld      a6, 0(a5)
    srli    a6, a6, 3
    andi    a6, a6, 3
    sd      a6, 136(sp)
    li      a7, 456
    mul     a4, a4, a7
    ld      a5, 1344(a0)
    add     a4, a4, a5
    add     a4, a4, a0
    ld      a5, 8(a4)
    andi    a5, a5, 4
    bne     a5, zero, 837f

/* Ignore messages on topics without a local request. */
836:
    li      a6, 0
    sd      a6, 96(sp)

/* Reserve the action only if metadata or a message remains. */
837:
    ld      a4, 112(sp)
    ld      a5, 96(sp)
    or      a4, a4, a5
    beq     a4, zero, 841f
    ld      a0, 32(sp)
    ld      a4, 8(a0)
    ld      a5, 16(a0)
    add     a4, a4, a5
    add     a4, a4, a0
    sd      a4, 488(sp)
    ld      a4, 128(sp)
    addi    a4, a4, 95
    andi    a4, a4, -8
    sd      a4, 472(sp)
    li      a6, 20
    sd      a6, 480(sp)
    addi    a1, sp, 472
    call    libp2p_action
    bne     a0, zero, 843f
    ld      a4, 488(sp)
    ld      a6, 48(sp)
    sd      a6, 16(a4)
    ld      a6, 136(sp)
    sd      a6, 24(a4)
    ld      a6, 128(sp)
    sd      a6, 32(a4)
    ld      a6, 72(sp)
    sd      a6, 40(a4)
    ld      a6, 80(sp)
    sd      a6, 48(a4)
    ld      a6, 112(sp)
    sd      a6, 64(a4)
    beq     a6, zero, 838f
    ld      a7, 104(sp)
    sd      a7, 56(a4)

/* A zero length leaves the metadata offset cleared. */
838:
    ld      a6, 96(sp)
    sd      a6, 80(a4)
    beq     a6, zero, 839f
    ld      a7, 88(sp)
    sd      a7, 72(a4)

/* A zero length leaves the message offset cleared. */
839:
    mv      a5, a4
    addi    a5, a5, 88
    addi    a4, sp, 208
    ld      a6, 128(sp)

/* Append the exact topic bytes to the record. */
840:
    lbu     a7, 0(a4)
    sb      a7, 0(a5)
    addi    a4, a4, 1
    addi    a5, a5, 1
    addi    a6, a6, -1
    bne     a6, zero, 840b
    li      a6, 1
    j       842f

/* No action refers to the RPC. */
841:
    li      a6, 0

/* Publish the retention decision and return success. */
842:
    ld      a3, 40(sp)
    sd      a6, 0(a3)
    li      a0, 0

/* A failed reservation returns its status without publishing output. */
843:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 496
    UNWIND_FREE 496
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_rpc_partial
.endm

.p2align 4
.space 736

/*
 * libp2p_backoff_secs(ms, seconds): two aligned little-endian u64 words.
 * High-half reciprocal multiply gives floor((ms >> 3) / 125).
 * Increment when 1000 times the quotient differs from ms.
 */
LOCAL_FUNCTION libp2p_backoff_secs
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    srli    t1, t0, 3
    li      t2, 0x20c49ba5e353f7cf
    mulhu   t1, t1, t2
    srli    t1, t1, 4
    li      t2, 1000
    mul     t2, t1, t2
    sltu    t2, t2, t0
    add     t1, t1, t2
    sd      t1, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_backoff_secs

/* libp2p_prune_to(state, request) -> status.
 * Read the peer and topic indices, current time and backoff in milliseconds.
 * Keep both converted seconds and the PRUNE record on our private stack. */
.macro PRUNE_TO
    sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, (FL + 16)(sp)
    sd      a2, (FL + 24)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_prune_to
.endm
LOCAL_FUNCTION libp2p_prune_to
    .option push
    .option norvc
    addi    sp, sp, -112
    UNWIND_ALLOC 112
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    ld      a2, 0(a1)
    ld      a3, 8(a1)
    ld      a4, 16(a1)
    ld      a5, ST_TOPIC_COUNT(a0)
    mul     a5, a2, a5
    add     a5, a5, a3
    li      a6, 64
    mul     a5, a5, a6
    ld      a6, ST_PT_OFF(a0)
    add     a5, a5, a6
    add     a5, a0, a5
    li      a6, P_SIZE
    mul     a2, a2, a6
    ld      a6, ST_PEER_OFF(a0)
    add     a6, a2, a6
    li      a7, T_SIZE
    mul     a3, a3, a7
    ld      a7, ST_TOPIC_OFF(a0)
    add     a7, a3, a7
    ld      t0, 24(a1)
    ld      a2, PT_BACKOFF(a5)
    add     a4, a4, t0
    sltu    a3, a4, a2
    sub     a3, zero, a3
    xor     a2, a2, a4
    and     a2, a2, a3
    xor     a2, a2, a4
    sd      a2, PT_BACKOFF(a5)
    sd      a6, 72(sp)
    sd      a7, 80(sp)
    sd      t0, 24(sp)
    addi    a0, sp, 24
    addi    a1, sp, 96
    call    libp2p_backoff_secs
    ld      a0, 8(sp)
    addi    a1, sp, 32
    call    libp2p_gs_send_prune
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 112
    UNWIND_FREE 112
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_prune_to

/* Prepare the mesh request in 64 bytes of private frame storage. */
.macro JOIN_MESH
    sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_mesh_add
.endm

/*
 * libp2p_ctl_graft(peer index, p, n): a GRAFT. Ignored for a topic we do not
 * subscribe to or a peer already in the mesh. Within a backoff it costs a
 * behaviour penalty (two within graft_flood of the PRUNE) and gets PRUNE;
 * a negative score, or a full mesh and an inbound peer, also get PRUNE.
 * Otherwise the peer joins the mesh.
 * s1 peer index, s2 topic, s3 topic index, s4 entry, s5 now, s6 peer.
 */
LOCAL_FUNCTION libp2p_ctl_graft
    ENTER   368
    mv      s1, a0
    mv      s2, a1
    andi    a0, s2, -8
    andi    t0, s2, 7
    sd      t0, 112(sp)
    sd      a2, 120(sp)
    li      t0, 1
    sd      t0, 128(sp)
    addi    a1, sp, 112
    call    libp2p_field_bytes
    ld      a0, 112(sp)
    ld      a1, 120(sp)
    beqz    a0, 9f
    add     a0, s2, a0
    FIND_TOPIC 192
    beqz    a0, 9f
    mv      s2, a0
    ld      t0, T_FLAGS(s2)
    andi    t0, t0, TF_SUBSCRIBED
    beqz    t0, 9f
    TOPIC_IDX (FL + 32)
    mv      s3, a0
    mv      a0, s1
    mv      a1, s3
    PEER_TOPIC_AT 160
    mv      s4, a0
    ld      t0, PT_FLAGS(s4)
    andi    t0, t0, PTF_MESH
    bnez    t0, 9f
    ld      s5, SC_NOW(s10)
    ld      t0, PT_BACKOFF(s4)
    bgeu    s5, t0, 2f
    mv      a0, s1                          # within the backoff
    PEER_AT FL
    mv      s6, a0
    addi    a0, a0, P_BEHAVIOUR
    lla     a1, .Llibp2p_penalty_one
    call    libp2p_behaviour_penalty
    ld      t0, PT_BACKOFF(s4)
    CFG     t1, LIBP2P_CFG_PRUNE_BACKOFF_MS
    sub     t0, t0, t1
    CFG     t1, LIBP2P_CFG_GRAFT_FLOOD_MS
    add     t0, t0, t1
    bgeu    s5, t0, 8f
    mv      a0, s6
    addi    a0, a0, P_BEHAVIOUR
    lla     a1, .Llibp2p_penalty_one
    call    libp2p_behaviour_penalty
    j       8f
2:  mv      a0, s1
    PEER_AT FL
    mv      s6, a0
    mv      a1, a0
    mv      a0, s9
    addi    a2, s10, SC_NOW
    addi    a3, sp, 112
    call    libp2p_score
    fld     fa0, 112(sp)
    fmv.d.x ft0, zero
    flt.d   t0, fa0, ft0
    bnez    t0, 8f
    ld      t0, T_MESH(s2)
    CFG     t1, LIBP2P_CFG_D_HIGH
    bltu    t0, t1, 3f
    ld      t0, P_FLAGS(s6)
    andi    t0, t0, PF_OUTBOUND
    beqz    t0, 8f
3:  mv      a0, s1
    mv      a1, s3
    JOIN_MESH
    j       9f
8:  mv      a0, s1
    mv      a1, s3
    CFG     a2, LIBP2P_CFG_PRUNE_BACKOFF_MS
    PRUNE_TO
9:  LEAVE   368
END_FUNCTION libp2p_ctl_graft

/* libp2p_ctl_prune(input, request, topics, cells) -> status.
 * Decode the last name and backoff, then compare occupied topic names.
 * The request holds byte offset, length, topic count, default, now and scoring.
 * The peer's cells are in the same order as the topic records. */
.macro EMIT_CTL_PRUNE
LOCAL_FUNCTION libp2p_ctl_prune
    .option push
    .option norvc
    addi    sp, sp, -128
    sd      ra, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
    ld      a4, 0(a1)
    add     a4, a0, a4
    sd      a4, 40(sp)
    ld      a5, 8(a1)
    sd      a5, 48(sp)
    sd      zero, 56(sp)
    li      a6, -1
    sd      a6, 64(sp)
    ld      a6, 24(a1)
    sd      a6, 72(sp)
1:  ld      a4, 40(sp)
    ld      a5, 48(sp)
    andi    a0, a4, -8
    andi    a6, a4, 7
    sd      a6, 80(sp)
    sd      a5, 88(sp)
    addi    a1, sp, 80
    call    libp2p_pb_next
    ld      a4, 80(sp)
    li      a5, 1
    bne     a4, a5, 4f
    ld      a4, 40(sp)
    ld      a5, 48(sp)
    ld      a6, 120(sp)
    add     a7, a4, a6
    sd      a7, 40(sp)
    sub     a5, a5, a6
    sd      a5, 48(sp)
    ld      a5, 88(sp)
    ld      a6, 96(sp)
    ld      a7, 104(sp)
    li      t0, 1
    bne     a5, t0, 2f
    li      t0, 2
    bne     a6, t0, 1b
    add     a7, a4, a7
    sd      a7, 56(sp)
    ld      a7, 112(sp)
    sd      a7, 64(sp)
    j       1b
2:  li      t0, 3
    bne     a5, t0, 1b
    bnez    a6, 1b
    li      t0, 1350
    slli    t0, t0, 6
    bltu    a7, t0, 3f
    mv      a7, t0
3:  li      t0, 1000
    mul     a7, a7, t0
    sd      a7, 72(sp)
    j       1b
4:  ld      a4, 64(sp)
    li      t0, 257
    bgeu    a4, t0, 9f
    ld      a5, 56(sp)
    ld      a6, 16(sp)
    ld      a6, 16(a6)
    ld      a1, 24(sp)
    ld      a0, 32(sp)
5:  beqz    a6, 9f
    ld      a7, T_USED(a1)
    beqz    a7, 7f
    ld      a7, T_LEN(a1)
    bne     a7, a4, 7f
    addi    a2, a1, T_NAME
    li      a3, 0
6:  beq     a3, a4, 8f
    add     a7, a5, a3
    lbu     a7, 0(a7)
    add     t0, a2, a3
    lbu     t0, 0(t0)
    bne     a7, t0, 7f
    addi    a3, a3, 1
    j       6b
7:  addi    a0, a0, 64
    addi    a1, a1, T_SIZE
    addi    a6, a6, -1
    j       5b
8:  sd      a0, 32(sp)
    ld      a4, PT_FLAGS(a0)
    andi    a4, a4, PTF_MESH
    beqz    a4, 81f
    ld      a2, 16(sp)
    addi    a2, a2, 32
    addi    a3, a2, 8
    call    libp2p_mesh_remove
81: ld      a0, 32(sp)
    ld      a1, 16(sp)
    ld      a1, 32(a1)
    ld      a2, 72(sp)
    add     a1, a1, a2
    ld      a2, PT_BACKOFF(a0)
    bgeu    a2, a1, 9f
    sd      a1, PT_BACKOFF(a0)
9:  li      a0, 0
    ld      ra, 8(sp)
    addi    sp, sp, 128
    ret
    .option pop
END_FUNCTION libp2p_ctl_prune
.endm

.p2align 4
.space 320

/* Stage the packed ID and cache geometry in 88 bytes of caller stack. */
.macro FIND_CACHE off, metadata, lookup
    li      t0, LIBP2P_MAX_MSG_ID
    bgtu    a1, t0, 73f
    sd      a1, (\off + 40)(sp)
    addi    a2, sp, (\off + 48)
    li      t0, 0
71: bgeu    t0, a1, 72f
    add     t1, a0, t0
    lbu     t1, 0(t1)
    add     t2, a2, t0
    sb      t1, 0(t2)
    addi    t0, t0, 1
    j       71b
72: mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 8)
    addi    a3, sp, (\off + 16)
    addi    a4, sp, (\off + 24)
    call    \metadata
    addi    a0, sp, (\off + 48)
    addi    a1, sp, (\off + 40)
    addi    a2, sp, (\off + 32)
    call    libp2p_hash
    ld      t0, (\off + 32)(sp)
    ld      t1, (\off + 8)(sp)
    remu    t0, t0, t1
    sd      t0, (\off + 32)(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 80)
    call    \lookup
    ld      a0, (\off + 80)(sp)
    beqz    a0, 74f
    add     a0, a0, s9
    j       74f
73: li      a0, 0
74:
.endm

/*
 * libp2p_ctl_ihave(peer index, p, n): an IHAVE. Heard only from a peer at or
 * above gossip_threshold, at most max_ihave_messages times and
 * max_ihave_length IDs in a heartbeat, for a topic we subscribe to. The IDs
 * not seen go back as one IWANT, and one of them, at random, becomes a
 * promise.
 * s1 peer index, s2 p, s3 end, s4 peer, s5 list, s6 count, s7 room,
 * s8 topic. Locals: an ID (address, length) at sp + FL.
 */
.macro EMIT_CTL_IHAVE
LOCAL_FUNCTION libp2p_ctl_ihave
    ENTER   400
    mv      s1, a0
    mv      s2, a1
    add     s3, a1, a2
    mv      a0, s1
    PEER_AT (FL + 16)
    mv      s4, a0
    mv      a1, a0
    mv      a0, s9
    addi    a2, s10, SC_NOW
    addi    a3, sp, 128
    call    libp2p_score
    fld     fa0, 128(sp)
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)(s9)
    flt.d   t0, fa0, fa1
    bnez    t0, 9f
    ld      t0, P_IHAVE_COUNT(s4)
    addi    t0, t0, 1
    sd      t0, P_IHAVE_COUNT(s4)
    CFG     t1, LIBP2P_CFG_MAX_IHAVE_MESSAGES
    bltu    t1, t0, 9f
    CFG     s7, LIBP2P_CFG_MAX_IHAVE_LENGTH
    ld      t0, P_IHAVE_IDS(s4)
    bgeu    t0, s7, 9f
    sub     s7, s7, t0
    sub     a2, s3, s2
    andi    a0, s2, -8
    andi    t0, s2, 7
    sd      t0, 112(sp)
    sd      a2, 120(sp)
    li      t0, 1
    sd      t0, 128(sp)
    addi    a1, sp, 112
    call    libp2p_field_bytes
    ld      a0, 112(sp)
    ld      a1, 120(sp)
    beqz    a0, 9f
    add     a0, s2, a0
    FIND_TOPIC 176
    beqz    a0, 9f
    mv      s8, a0
    ld      t0, T_FLAGS(s8)
    andi    t0, t0, TF_SUBSCRIBED
    beqz    t0, 9f
    SCR     s5, SC_IDS
    li      s6, 0
1:  bgeu    s6, s7, 3f
    li      t0, (SC_IDS_SIZE / 16)
    bgeu    s6, t0, 3f
    mv      a0, s2
    mv      a1, s3
    PB_NEXT 464, s2
    li      t0, 1
    bne     a0, t0, 3f
    mv      s2, a5
    li      t0, 2
    bne     a1, t0, 1b
    bne     a2, t0, 1b
    beqz    a4, 1b
    li      t0, LIBP2P_MAX_MSG_ID
    bltu    t0, a4, 1b
    sd      a3, FL(sp)
    sd      a4, (FL + 8)(sp)
    mv      a0, a3
    mv      a1, a4
    FIND_CACHE 176, libp2p_seen_args, libp2p_seen_find
    ld      a3, FL(sp)
    ld      a4, (FL + 8)(sp)
    bnez    a0, 1b
    slli    t0, s6, 4
    add     t0, s5, t0
    sd      a3, 0(t0)
    sd      a4, 8(t0)
    addi    s6, s6, 1
    j       1b
3:  beqz    s6, 9f
    ld      t0, P_IHAVE_IDS(s4)
    add     t0, t0, s6
    sd      t0, P_IHAVE_IDS(s4)
    mv      a0, s4
    mv      a1, s8
    mv      a2, s5
    mv      a3, s6
    SEND_IDS 2, SC_LIST
    sd      s6, FL(sp)
    addi    a1, sp, FL
    addi    a0, s9, ST_DRBG_KEY
    call    libp2p_random_below
    ld      a0, FL(sp)
    slli    t0, a0, 4
    add     t0, s5, t0
    ld      a1, 0(t0)
    ld      a2, 8(t0)
    /* Copy only the validated ID from the borrowed protobuf slice. */
    sd      s1, FL(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, (FL + 8)(sp)
    sd      a2, (FL + 16)(sp)
    sd      zero, (FL + 24)(sp)
    sd      zero, (FL + 32)(sp)
    sd      zero, (FL + 40)(sp)
    sd      zero, (FL + 48)(sp)
    CFG     t0, LIBP2P_CFG_IWANT_FOLLOWUP_MS
    sd      t0, (FL + 56)(sp)
    addi    a0, sp, (FL + 24)
4:  lbu     t0, 0(a1)
    sb      t0, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    bnez    a2, 4b
    addi    a0, sp, FL
    TABLE   a1, ST_PROMISE_OFF
    call    libp2p_promise_add
9:  LEAVE   400
END_FUNCTION libp2p_ctl_ihave
.endm

.p2align 4
.space 624

/*
 * libp2p_ctl_iwant(peer index, p, n): an IWANT from a peer at or above
 * gossip_threshold: each message still in the cache goes to it, at most
 * retransmission times, unless the peer sent IDONTWANT for it.
 * s1 peer index, s2 p, s3 end, s4 peer, s5 entry.
 */
.macro EMIT_CTL_IWANT
LOCAL_FUNCTION libp2p_ctl_iwant
    ENTER   144
    mv      s1, a0
    mv      s2, a1
    add     s3, a1, a2
    mv      a0, s1
    PEER_AT FL
    mv      s4, a0
    mv      a1, a0
    mv      a0, s9
    addi    a2, s10, SC_NOW
    addi    a3, sp, 112
    call    libp2p_score
    fld     fa0, 112(sp)
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)(s9)
    flt.d   t0, fa0, fa1
    bnez    t0, 9f
1:  mv      a0, s2
    mv      a1, s3
    PB_NEXT 208, s2
    li      t0, 1
    bne     a0, t0, 9f
    mv      s2, a5
    bne     a1, t0, 1b
    li      t0, 2
    bne     a2, t0, 1b
    mv      a0, a3
    mv      a1, a4
    FIND_CACHE 112, libp2p_mc_args, libp2p_mc_find
    beqz    a0, 1b
    mv      s5, a0
    mv      a0, s1
    addi    a1, s5, MC_ID
    ld      a2, MC_ID_LEN(s5)
    sd      a0, FL(sp)
    sd      a2, (FL + 8)(sp)
    mv      a0, s9
    addi    a2, sp, FL
    call    libp2p_dontwant
    ld      a0, FL(sp)
    bnez    a0, 1b
    CFG     t0, LIBP2P_CFG_RETRANSMISSION
    sd      s1, FL(sp)
    sd      t0, (FL + 8)(sp)
    mv      a0, s5
    addi    a1, sp, FL
    addi    a2, sp, (FL + 16)
    call    libp2p_mc_sent
    ld      t0, (FL + 16)(sp)
    beqz    t0, 1b
    ld      a0, MC_TOPIC(s5)
    TOPIC_AT FL
    sub     a3, a0, s9
    sub     a2, s4, s9
    ld      a4, MC_DATA_LEN(s5)
    ld      a5, MC_DATA(s5)
    sd      a2, 152(sp)
    sd      a3, 160(sp)
    sd      a4, 168(sp)
    sd      a5, 176(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_gs_send_msg
    j       1b
9:  LEAVE   144
END_FUNCTION libp2p_ctl_iwant
.endm
.p2align 4
.space 48


.p2align 4
.space 352

/* ---------------------------------------------------------------- Mesh */

/* libp2p_mesh_add(state, request) -> status.
 * The 64-byte record starts with peer index, topic index and current time.
 * Publish both slot offsets in the same record and call GRAFT. */
LOCAL_FUNCTION libp2p_mesh_add
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      a2, 0(a1)
    ld      a3, 8(a1)
    ld      a4, 16(a1)
    ld      a5, ST_TOPIC_COUNT(a0)
    mul     a5, a2, a5
    add     a5, a5, a3
    li      a6, 64
    mul     a5, a5, a6
    ld      a6, ST_PT_OFF(a0)
    add     a5, a5, a6
    add     a5, a0, a5
    li      a6, P_SIZE
    mul     a2, a2, a6
    ld      a6, ST_PEER_OFF(a0)
    add     a6, a2, a6
    li      a7, T_SIZE
    mul     a3, a3, a7
    ld      a7, ST_TOPIC_OFF(a0)
    add     a7, a3, a7
    add     a2, a0, a7
    ld      a3, PT_FLAGS(a5)
    ori     a3, a3, PTF_MESH
    ld      t0, T_MESH(a2)
    addi    t0, t0, 1
    sd      a3, PT_FLAGS(a5)
    sd      a4, PT_GRAFT_TIME(a5)
    sd      t0, T_MESH(a2)
    sd      a6, 40(a1)
    sd      a7, 48(a1)
    call    libp2p_gs_send_graft
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_mesh_add
.p2align 4
.space 48

/* libp2p_mesh_remove(cell, topic, now, scoring) -> status.
 * Charge the penalty before clearing membership and decrementing the count. */
LOCAL_FUNCTION libp2p_mesh_remove
    .option push
    .option norvc
    addi    sp, sp, -32
    sd      ra, 24(sp)
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    call    libp2p_score_mesh_leave
    ld      a2, 0(sp)
    ld      a3, 8(sp)
    ld      t0, PT_FLAGS(a2)
    andi    t0, t0, ~PTF_MESH
    sd      t0, PT_FLAGS(a2)
    ld      t0, T_MESH(a3)
    addi    t0, t0, -1
    sd      t0, T_MESH(a3)
    ld      ra, 24(sp)
    addi    sp, sp, 32
    ret
    .option pop
END_FUNCTION libp2p_mesh_remove
.p2align 4
.space 80

/* libp2p_candidates(peers, column, transfer, list) -> status 0.
 * Scan the peer records and one topic column in peer order. Comparing
 * the integer keys rejects only a strictly lower, ordered score. */
.set CAND_BACKOFF, 0x100
.set CAND_OUTBOUND, 0x200               /* need: outbound peers only */
.macro EMIT_CANDIDATES
LOCAL_FUNCTION libp2p_candidates
    .option push
    .option norvc
    li      a4, 0
    li      a5, 0
1:  ld      a6, 0(a2)
    bgeu    a4, a6, 9f
    lwu     a6, P_STATE(a0)
    li      t1, PS_CONNECTED
    bne     a6, t1, 2f
    ld      a6, P_FLAGS(a0)
    andi    a7, a6, PF_GOSSIP
    beqz    a7, 2f
    ld      a7, P_GS_OUT(a0)
    li      t1, -1
    beq     a7, t1, 2f
    ld      a7, 16(a2)
    andi    a7, a7, CAND_OUTBOUND
    beqz    a7, 3f
    andi    a6, a6, PF_OUTBOUND
    beqz    a6, 2f
3:  ld      a6, PT_FLAGS(a1)
    ld      a7, 16(a2)
    ori     a7, a7, PTF_SUBSCRIBED
    andi    a7, a7, 0xff
    and     t1, a6, a7
    bne     t1, a7, 2f
    ld      a7, 24(a2)
    andi    t1, a7, 0xff
    and     t1, a6, t1
    bnez    t1, 2f
    andi    a7, a7, CAND_BACKOFF
    beqz    a7, 4f
    ld      a6, PT_BACKOFF(a1)
    ld      a7, 40(a2)
    bltu    a7, a6, 2f
4:  ld      a6, P_SCORE(a0)
    li      t1, 0x8000000000000000
    bltu    a6, t1, 11f
    li      t1, 0xfff0000000000000
    bltu    t1, a6, 12f
    sub     a6, zero, a6
    j       13f
11: li      t1, 0x7ff0000000000000
    bltu    t1, a6, 12f
    li      t1, 0x8000000000000000
    add     a6, a6, t1
    j       13f
12: li      a6, -1
13:
    ld      a7, 32(a2)
    li      t1, 0x8000000000000000
    bltu    a7, t1, 21f
    li      t1, 0xfff0000000000000
    bltu    t1, a7, 22f
    sub     a7, zero, a7
    j       23f
21: li      t1, 0x7ff0000000000000
    bltu    t1, a7, 22f
    li      t1, 0x8000000000000000
    add     a7, a7, t1
    j       23f
22: li      a7, 0
23:
    bltu    a6, a7, 2f
    slli    t1, a5, 2
    add     t1, a3, t1
    sw      a4, 0(t1)
    addi    a5, a5, 1
2:  addi    a4, a4, 1
    addi    a0, a0, P_SIZE
    ld      a6, 8(a2)
    add     a1, a1, a6
    j       1b
9:  sd      a5, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_candidates
.endm
.p2align 4
.space 272

/* libp2p_shuffle(list, range, drbg) -> status.
 * The range holds the first u32 index and count. Keep the list pointer
 * aligned even when the protected prefix contains an odd number of peers. */
LOCAL_FUNCTION libp2p_shuffle
    addi    sp, sp, -48
    sd      ra, 40(sp)
    ld      t0, 0(a1)
    ld      t1, 8(a1)
    slli    t0, t0, 2
    add     t0, a0, t0
    sd      a2, 8(sp)
    sd      t0, 16(sp)
1:  li      t2, 1
    bgeu    t2, t1, 9f
    sd      t1, 0(sp)
    addi    t1, t1, -1
    sd      t1, 24(sp)
    ld      a0, 8(sp)
    mv      a1, sp
    call    libp2p_random_below
    ld      t0, 0(sp)
    ld      t2, 16(sp)
    ld      t1, 24(sp)
    slli    t0, t0, 2
    add     t0, t2, t0
    slli    t3, t1, 2
    add     t3, t2, t3
    lw      t4, 0(t0)
    lw      t5, 0(t3)
    sw      t5, 0(t0)
    sw      t4, 0(t3)
    j       1b
9:  li      a0, 0
    ld      ra, 40(sp)
    addi    sp, sp, 48
    .option push
    .option norvc
    ret
    .option pop
END_FUNCTION libp2p_shuffle

/* ---------------------------------------------------------------- Application events */

/* libp2p_on_subscribe(event): SUBSCRIBE: libp2p_subscribe, the partial flags kept. */
LOCAL_FUNCTION libp2p_on_subscribe
    FRAME
    ld      a1, LIBP2P_EV_TOPIC_LEN(a0)
    addi    a0, a0, LIBP2P_EV_TOPIC
    li      a2, NONE
    call    libp2p_subscribe
    UNFRAME
END_FUNCTION libp2p_on_subscribe

/* libp2p_on_partial_subscribe(event): PARTIAL_SUBSCRIBE: libp2p_subscribe with its flags. */
LOCAL_FUNCTION libp2p_on_partial_subscribe
    FRAME
    ld      a1, LIBP2P_EV_PS_TOPIC_LEN(a0)
    ld      a2, LIBP2P_EV_PS_FLAGS(a0)
    addi    a0, a0, LIBP2P_EV_PS_TOPIC
    call    libp2p_subscribe
    UNFRAME
END_FUNCTION libp2p_on_partial_subscribe

/*
 * libp2p_subscribe(name, n, flags): we join a topic. flags (LIBP2P_PARTIAL_*,
 * REQUESTS implying SUPPORTS) become our partial flags of it, or NONE keeps
 * them. A topic we subscribe to already: when its flags change, every
 * gossipsub peer hears the new SubOpts. Else our fanout peers of it, then
 * other subscribed peers at random, fill the mesh up to D (score 0 or
 * more, outside backoff), each with GRAFT; every gossipsub peer hears of it.
 * s1 topic, s2 topic index, s3 mesh count, s4 list, s5 count, s6 i,
 * s7 flags.
 */
.macro EMIT_SUBSCRIBE
LOCAL_FUNCTION libp2p_subscribe
    ENTER   544
    mv      s7, a2
    GET_TOPIC 160
    beqz    a0, 9f
    mv      s1, a0
    ld      t0, T_FLAGS(s1)
    li      t1, NONE
    beq     s7, t1, 11f
    andi    t1, s7, LIBP2P_PARTIAL_REQUESTS
    beqz    t1, 10f
    ori     s7, s7, LIBP2P_PARTIAL_SUPPORTS
10: andi    t2, t0, ~(TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL)
    slli    t1, s7, 2
    or      t2, t2, t1
    sd      t2, T_FLAGS(s1)
    andi    t1, t0, TF_SUBSCRIBED
    beqz    t1, 12f
    beq     t2, t0, 9f
    j       5f
11: andi    t1, t0, TF_SUBSCRIBED
    bnez    t1, 9f
12: ld      t0, T_FLAGS(s1)
    ori     t0, t0, TF_SUBSCRIBED
    sd      t0, T_FLAGS(s1)
    mv      a0, s1
    TOPIC_IDX FL
    mv      s2, a0
    call    libp2p_score_all
    li      s3, 0
    fmv.d.x fa0, zero                       # fanout peers first
    mv      a0, s2
    li      a1, PTF_FANOUT
    li      a2, CAND_BACKOFF
    CANDIDATES 112
    mv      s5, a0
    SCR     s4, SC_LIST
    li      s6, 0
1:  bgeu    s6, s5, 3f
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s2
    PEER_TOPIC_AT 128
    ld      t0, PT_FLAGS(a0)
    andi    t0, t0, ~PTF_FANOUT
    sd      t0, PT_FLAGS(a0)
    ld      t0, T_FANOUT(s1)
    addi    t0, t0, -1
    sd      t0, T_FANOUT(s1)
    CFG     t0, LIBP2P_CFG_D
    bgeu    s3, t0, 2f
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s2
    JOIN_MESH
    addi    s3, s3, 1
2:  addi    s6, s6, 1
    j       1b
3:  sub     t0, s1, s9
    sd      s2, 128(sp)
    sd      t0, 136(sp)
    mv      a0, s9
    addi    a1, sp, 128
    call    libp2p_fanout_clear_topic
    CFG     t0, LIBP2P_CFG_D
    bgeu    s3, t0, 5f
    fmv.d.x fa0, zero
    mv      a0, s2
    li      a1, 0
    li      a2, (PTF_MESH | CAND_BACKOFF)
    CANDIDATES 112
    mv      s5, a0
    mv      a0, s4
    mv      a1, s5
    sd      zero, 112(sp)
    sd      a1, 120(sp)
    addi    a1, sp, 112
    addi    a2, s9, ST_DRBG_KEY
    call    libp2p_shuffle
    li      s6, 0
4:  bgeu    s6, s5, 5f
    CFG     t0, LIBP2P_CFG_D
    bgeu    s3, t0, 5f
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s2
    JOIN_MESH
    addi    s3, s3, 1
    addi    s6, s6, 1
    j       4b
5:  mv      a0, s1
    li      a1, 1
    GS_ANNOUNCE
9:  LEAVE   544
END_FUNCTION libp2p_subscribe
.endm
.p2align 4
.space 384

/* Clear each selected fanout flag and decrement the topic's count. */
LOCAL_FUNCTION libp2p_fanout_clear_topic
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    UNWIND_END_PROLOGUE
    mv      s1, a0
    ld      s4, 0(a1)
    ld      s2, 8(a1)
    add     s2, s1, s2
    li      s3, 0
1:  ld      t0, ST_PEER_COUNT(s1)
    bgeu    s3, t0, 9f
    sd      s3, 40(sp)
    sd      s4, 48(sp)
    mv      a0, s1
    addi    a1, sp, 40
    addi    a2, sp, 56
    call    libp2p_pt
    ld      t0, 56(sp)
    add     a0, s1, t0
    ld      t0, PT_FLAGS(a0)
    andi    t1, t0, PTF_FANOUT
    beqz    t1, 2f
    andi    t0, t0, ~PTF_FANOUT
    sd      t0, PT_FLAGS(a0)
    ld      t0, T_FANOUT(s2)
    addi    t0, t0, -1
    sd      t0, T_FANOUT(s2)
2:  addi    s3, s3, 1
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_clear_topic

/* libp2p_on_unsubscribe(event, state, now) -> status.
 * The checked event contains a length and inline name. Walk the matching
 * column in peer order. The PRUNE and announcement requests share the
 * final three words of the announcement record. */
.macro EMIT_ON_UNSUBSCRIBE
LOCAL_FUNCTION libp2p_on_unsubscribe
    .option push
    .option norvc
    addi    sp, sp, -128
    sd      ra, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 112(sp)
    ld      a4, LIBP2P_EV_TOPIC_LEN(a0)
    addi    a5, a0, LIBP2P_EV_TOPIC
    ld      a6, ST_TOPIC_COUNT(a1)
    ld      a7, ST_TOPIC_OFF(a1)
    add     a1, a1, a7
    li      a0, 0
5:  beqz    a6, 9f
    ld      a7, T_USED(a1)
    beqz    a7, 7f
    ld      a7, T_LEN(a1)
    bne     a7, a4, 7f
    addi    a2, a1, T_NAME
    li      a3, 0
6:  beq     a3, a4, 8f
    add     a7, a5, a3
    lbu     a7, 0(a7)
    add     t0, a2, a3
    lbu     t0, 0(t0)
    bne     a7, t0, 7f
    addi    a3, a3, 1
    j       6b
7:  addi    a0, a0, 1
    addi    a1, a1, T_SIZE
    addi    a6, a6, -1
    j       5b
8:  ld      a7, T_FLAGS(a1)
    andi    t0, a7, TF_SUBSCRIBED
    beqz    t0, 9f
    andi    a7, a7, ~(TF_SUBSCRIBED | TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL)
    sd      a7, T_FLAGS(a1)
    sd      a1, 24(sp)
    sd      a0, 88(sp)
    ld      a4, 16(sp)
    sub     a5, a1, a4
    sd      a5, 72(sp)
    ld      a5, ST_PEER_OFF(a4)
    sd      a5, 56(sp)
    ld      a5, ST_PEER_COUNT(a4)
    sd      a5, 64(sp)
    ld      a6, ST_TOPIC_COUNT(a4)
    slli    a6, a6, 6
    sd      a6, 40(sp)
    ld      a6, ST_PT_OFF(a4)
    add     a6, a4, a6
    slli    a0, a0, 6
    add     a0, a6, a0
    ld      a2, 112(sp)
    ld      a6, 0(a2)
    sd      a6, 96(sp)
    ld      a6, (ST_CONFIG + LIBP2P_CFG_UNSUB_BACKOFF_MS)(a4)
    sd      a6, 104(sp)
    li      a3, 0
1:  beqz    a5, 3f
    ld      a6, PT_FLAGS(a0)
    andi    a6, a6, PTF_MESH
    beqz    a6, 2f
    sd      a0, 32(sp)
    sd      a5, 48(sp)
    sd      a3, 80(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 80
    call    libp2p_prune_to
    /* Give the scoring call a fully defined integer register file
       independent of the send path's caller-saved scratch values. */
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      a4, 0
    li      a5, 0
    li      a6, 0
    li      a7, 0
    li      t3, 0
    li      t4, 0
    li      t5, 0
    li      t6, 0
    ld      a0, 32(sp)
    ld      a1, 24(sp)
    addi    a2, sp, 96
    ld      a3, 16(sp)
    addi    a3, a3, (ST_CONFIG + LIBP2P_CFG_SCORING)
    call    libp2p_mesh_remove
    ld      a0, 32(sp)
    ld      a5, 48(sp)
    ld      a3, 80(sp)
2:  ld      a6, 40(sp)
    add     a0, a0, a6
    addi    a5, a5, -1
    addi    a3, a3, 1
    j       1b
3:  sd      zero, 80(sp)
    sd      zero, 88(sp)
    sd      zero, 96(sp)
    ld      a0, 16(sp)
    addi    a1, sp, 56
    call    libp2p_gs_announce
    ld      a0, 24(sp)
    ld      a1, T_FLAGS(a0)
    ld      a2, T_PEERS(a0)
    or      a1, a1, a2
    ld      a2, T_MESH(a0)
    or      a1, a1, a2
    ld      a2, T_FANOUT(a0)
    or      a1, a1, a2
    bnez    a1, 9f
    sd      zero, T_USED(a0)
9:  li      a0, 0
    ld      ra, 8(sp)
    addi    sp, sp, 128
    ret
    .option pop
END_FUNCTION libp2p_on_unsubscribe
.endm
.p2align 4
.space 112
.p2align 4
.space 48

/* Stage the ID before taking the mutable state borrow. The tail lookup
 * is needed only when the next insertion replaces a live payload. */
.macro CACHE_MESSAGE
    sd      a1, (FL + 72)(sp)
    sd      a2, (FL + 112)(sp)
    sd      a3, (FL + 120)(sp)
    sd      a4, (FL + 128)(sp)
    ld      t0, ST_HEARTBEATS(s9)
    sd      t0, (FL + 136)(sp)
    sd      zero, (FL + 80)(sp)
    sd      zero, (FL + 88)(sp)
    sd      zero, (FL + 96)(sp)
    sd      zero, (FL + 104)(sp)
    addi    a2, sp, (FL + 80)
    beqz    a1, 72f
71: lbu     t0, 0(a0)
    sb      t0, 0(a2)
    addi    a0, a0, 1
    addi    a2, a2, 1
    addi    a1, a1, -1
    bnez    a1, 71b
72: addi    a0, sp, (FL + 80)
    addi    a1, sp, (FL + 72)
    addi    a2, sp, (FL + 16)
    call    libp2p_hash
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    addi    a3, sp, (FL + 64)
    addi    a4, sp, (FL + 56)
    call    libp2p_mc_args
    ld      t0, (FL + 8)(sp)
    ld      t1, ST_MC_HEAD(s9)
    sd      t1, (FL + 24)(sp)
    sd      zero, (FL + 32)(sp)
    sd      t0, (FL + 40)(sp)
    sd      t1, (FL + 48)(sp)
    ld      t0, ST_MC_USED(s9)
    ld      t1, ST_MC_COUNT(s9)
    bltu    t0, t1, 73f
    mv      a0, s9
    addi    a1, sp, (FL + 144)
    call    libp2p_mc_tail
    ld      t0, (FL + 144)(sp)
    add     t0, t0, s9
    ld      t0, MC_DATA(t0)
    sd      t0, (FL + 32)(sp)
73: ld      t0, (FL + 64)(sp)
    ld      t1, (FL + 24)(sp)
    ld      t2, (FL + 56)(sp)
    mul     t1, t1, t2
    add     t0, t0, t1
    sd      t0, (FL + 64)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_mc_put
.endm

/* Pack the index views and the checked ID before borrowing writable state.
 * The pending slot may reside in that same instance. */
.macro INSERT_SEEN
    sd      a1, (FL + 56)(sp)
    sd      a2, (FL + 112)(sp)
    sd      a3, (FL + 104)(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, (FL + 96)(sp)
    sd      zero, (FL + 64)(sp)
    sd      zero, (FL + 72)(sp)
    sd      zero, (FL + 80)(sp)
    sd      zero, (FL + 88)(sp)
    addi    a2, sp, (FL + 64)
    beqz    a1, 72f
71: lbu     t0, 0(a0)
    sb      t0, 0(a2)
    addi    a0, a0, 1
    addi    a2, a2, 1
    addi    a1, a1, -1
    bnez    a1, 71b
72: addi    a0, sp, (FL + 64)
    addi    a1, sp, (FL + 56)
    addi    a2, sp, (FL + 16)
    call    libp2p_hash
    addi    a0, s9, ST_SEEN_COUNT
    addi    a1, sp, FL
    call    libp2p_seen_args_keep
    ld      t0, (FL + 8)(sp)
    ld      t1, ST_SEEN_HEAD(s9)
    sd      t1, (FL + 24)(sp)
    sd      t0, (FL + 32)(sp)
    sd      t1, (FL + 40)(sp)
    li      t0, SN_SIZE
    sd      t0, (FL + 48)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 120)
    call    libp2p_seen_add
.endm

/* Called by the PUBLISH and PARTIAL_PEERS handlers with the topic and
 * its index live. Reuse the 48-byte candidate transfer in the caller. */
.macro FANOUT_LIST
    ld      t0, ST_PEER_COUNT(s9)
    sd      t0, 112(sp)
    ld      t0, ST_TOPIC_COUNT(s9)
    slli    t0, t0, 6
    sd      t0, 120(sp)
    CFG     t0, LIBP2P_CFG_D
    sd      t0, 128(sp)
    sd      zero, 136(sp)
    CFG     t0, LIBP2P_CFG_PUBLISH_THRESHOLD
    sd      t0, 144(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, 152(sp)
    TABLE   a0, ST_PEER_OFF
    TABLE   a1, ST_PT_OFF
    slli    t0, s3, 6
    add     a1, a1, t0
    addi    a2, sp, 112
    SCR     a3, SC_LIST
    mv      a4, s2
    addi    a5, s9, ST_DRBG_KEY
    call    libp2p_fanout_list
    ld      a0, 112(sp)
.endm

/*
 * libp2p_on_publish(event): our own message. Already seen: not sent. Else it is
 * seen (valid), cached, and sent: with flood_publish to every subscribed
 * peer at or above publish_threshold; else to the mesh, or to the fanout
 * of a topic we do not subscribe to (libp2p_fanout_list); never to a peer
 * that sent IDONTWANT for it or that gets partial messages of the topic
 * from us. PUBLISHED gives the number of peers.
 * s1 event, s2 topic, s3 topic index, s4 data block, s5 peers sent,
 * s6 list, s7 count, s8 i.
 */
.macro EMIT_ON_PUBLISH
LOCAL_FUNCTION libp2p_on_publish
    ENTER   544
    mv      s1, a0
    li      s5, 0
    addi    a0, s1, LIBP2P_EV_PUB_ID
    ld      a1, LIBP2P_EV_PUB_ID_LEN(s1)
    FIND_CACHE 128, libp2p_seen_args, libp2p_seen_find
    bnez    a0, 8f
    addi    a0, s1, LIBP2P_EV_PUB_TOPIC
    ld      a1, LIBP2P_EV_PUB_TOPIC_LEN(s1)
    GET_TOPIC 160
    beqz    a0, 8f
    mv      s2, a0
    TOPIC_IDX (FL + 32)
    mv      s3, a0
    ld      a0, LIBP2P_EV_PUB_DATA_LEN(s1)
    HEAP_ALLOC
    beqz    a0, 8f
    mv      s4, a0
    ld      t0, LIBP2P_EV_PUB_TOPIC_LEN(s1) # the data follows the topic, at a multiple of 8
    addi    t0, t0, 7
    andi    t0, t0, -8
    addi    a1, s1, LIBP2P_EV_PUB_TOPIC
    add     a1, a1, t0
    add     a0, s9, s4
    ld      a2, LIBP2P_EV_PUB_DATA_LEN(s1)
    COPY_PACKED (FL + 48)
    addi    a0, s1, LIBP2P_EV_PUB_ID
    ld      a1, LIBP2P_EV_PUB_ID_LEN(s1)
    mv      a2, s3
    li      a3, SS_VALID
    INSERT_SEEN
    addi    a0, s1, LIBP2P_EV_PUB_ID
    ld      a1, LIBP2P_EV_PUB_ID_LEN(s1)
    mv      a2, s3
    mv      a3, s4
    ld      a4, LIBP2P_EV_PUB_DATA_LEN(s1)
    CACHE_MESSAGE
    call    libp2p_score_all
    CFG     t0, LIBP2P_CFG_FLOOD_PUBLISH
    beqz    t0, 2f
    fld     fa0, (ST_CONFIG + LIBP2P_CFG_PUBLISH_THRESHOLD)(s9)
    mv      a0, s3
    li      a1, 0
    li      a2, 0
    CANDIDATES 112
    j       6f
2:  ld      t0, T_FLAGS(s2)
    andi    t0, t0, TF_SUBSCRIBED
    beqz    t0, 3f
    li      t0, 0xFFF0000000000000          # the mesh, at any score: -infinity
    fmv.d.x fa0, t0
    mv      a0, s3
    li      a1, PTF_MESH
    li      a2, 0
    CANDIDATES 112
    j       6f
3:  FANOUT_LIST
6:  mv      s7, a0                          # send to the list
    SCR     s6, SC_LIST
    li      s8, 0
7:  bgeu    s8, s7, 8f
    slli    t0, s8, 2
    add     t0, s6, t0
    lwu     a0, 0(t0)
    mv      a1, s3
    PARTIAL_PREDICATE libp2p_wants_partial, FL
    bnez    a0, 71f
    slli    t0, s8, 2
    add     t0, s6, t0
    lwu     a0, 0(t0)
    addi    a1, s1, LIBP2P_EV_PUB_ID
    ld      a2, LIBP2P_EV_PUB_ID_LEN(s1)
    sd      a0, FL(sp)
    sd      a2, (FL + 8)(sp)
    mv      a0, s9
    addi    a2, sp, FL
    call    libp2p_dontwant
    ld      a0, FL(sp)
    bnez    a0, 71f
    slli    t0, s8, 2
    add     t0, s6, t0
    lwu     a0, 0(t0)
    PEER_AT FL
    sub     a2, a0, s9
    sub     a3, s2, s9
    ld      a4, LIBP2P_EV_PUB_DATA_LEN(s1)
    mv      a5, s4
    sd      a2, 152(sp)
    sd      a3, 160(sp)
    sd      a4, 168(sp)
    sd      a5, 176(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_gs_send_msg
    ld      a0, 120(sp)
    add     s5, s5, a0
71: addi    s8, s8, 1
    j       7b
8:  li      a0, LIBP2P_ACTION_PUBLISHED
    li      a1, LIBP2P_ACT_PUB_SIZE
    APPEND_ACTION 112
    beqz    a0, 9f
    mv      s6, a0
    ld      a2, LIBP2P_EV_PUB_ID_LEN(s1)
    sd      a2, LIBP2P_ACT_PUB_ID_LEN(s6)
    addi    a0, s6, LIBP2P_ACT_PUB_ID
    addi    a1, s1, LIBP2P_EV_PUB_ID
    COPY_PACKED (FL + 48)
    sd      s5, LIBP2P_ACT_PUB_PEERS(s6)
9:  LEAVE   544
END_FUNCTION libp2p_on_publish
.endm
.p2align 4
.space 784

/* FanoutList takes the same four buffers as Candidates, then the topic
 * and the generator. The transfer begins with count, stride, degree, zero,
 * score floor and time. Its first word receives the final peer count. */
.macro EMIT_FANOUT_LIST
LOCAL_FUNCTION libp2p_fanout_list
    .option push
    .option norvc
    addi    sp, sp, -96
    sd      ra, 88(sp)
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    sd      a4, 32(sp)
    sd      a5, 40(sp)
    ld      t0, 0(a2)
    sd      t0, 48(sp)
    ld      t0, 16(a2)
    sd      t0, 56(sp)
    ld      t0, 40(a2)
    sd      t0, T_FANOUT_LAST(a4)
    ld      t0, T_FANOUT(a4)
    bnez    t0, 5f
    sd      zero, 16(a2)
    call    libp2p_candidates
    ld      a1, 16(sp)
    ld      a0, 24(sp)
    ld      t0, 0(a1)
    sd      zero, 64(sp)
    sd      t0, 72(sp)
    addi    a1, sp, 64
    ld      a2, 40(sp)
    call    libp2p_shuffle
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      a3, 24(sp)
    ld      a4, 32(sp)
    ld      a5, 56(sp)
    ld      t0, 72(sp)
    bgeu    t0, a5, 3f
    mv      a5, t0
3:  sd      a5, T_FANOUT(a4)
    ld      a4, 8(a2)
    li      t0, 0
4:  bgeu    t0, a5, 5f
    slli    t1, t0, 2
    add     t1, a3, t1
    lwu     t1, 0(t1)
    mul     t1, t1, a4
    add     t1, a1, t1
    ld      t2, PT_FLAGS(t1)
    ori     t2, t2, PTF_FANOUT
    sd      t2, PT_FLAGS(t1)
    addi    t0, t0, 1
    j       4b
5:  ld      t0, 48(sp)
    sd      t0, 0(a2)
    li      t0, PTF_FANOUT
    sd      t0, 16(a2)
    li      t0, -1
    slli    t0, t0, 52
    sd      t0, 32(a2)
    call    libp2p_candidates
    ld      ra, 88(sp)
    addi    sp, sp, 96
    ret
    .option pop
END_FUNCTION libp2p_fanout_list
.endm
.p2align 4
.space 208

/*
 * libp2p_on_message_id(event): the ID of a message waiting for one. Seen
 * before: a duplicate (scores, promises), MESSAGE_STATUS duplicate, and
 * the slot is free. Else it is seen (pending), promises of it are kept,
 * IDONTWANT goes to the mesh at once, and MESSAGE_STATUS new asks for a
 * VALIDATION.
 * s1 event, s2 pending, s3 seen.
 */
.macro EMIT_ON_MESSAGE_ID
LOCAL_FUNCTION libp2p_on_message_id
    ENTER   160
    mv      s1, a0
    ld      a0, LIBP2P_EV_HANDLE(s1)
    LIVE_SLOT_LOOKUP libp2p_pend, 112
    beqz    a0, 9f
    mv      s2, a0
    lwu     t0, PD_STATE(s2)
    li      t1, PDS_WAIT_ID
    bne     t0, t1, 9f
    ld      a2, LIBP2P_EV_MSG_ID_LEN(s1)
    sd      a2, PD_ID_LEN(s2)
    addi    a0, s2, PD_ID
    addi    a1, s1, LIBP2P_EV_MSG_ID
    COPY_PACKED FL
    addi    a0, s2, PD_ID_LEN
    TABLE   a1, ST_PROMISE_OFF
    call    libp2p_promise_keep
    addi    a0, s2, PD_ID
    ld      a1, PD_ID_LEN(s2)
    FIND_CACHE 128, libp2p_seen_args, libp2p_seen_find
    beqz    a0, 1f
    mv      s3, a0                          # a duplicate
    ld      t0, PD_PEER(s2)
    lwu     t1, SN_COUNT(s3)
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    sd      zero, (FL + 16)(sp)
    ld      t0, SN_STATUS(s3)
    bnez    t0, 77f
    addi    a0, sp, FL
    addi    a1, s3, SN_PEERS
    addi    a2, sp, (FL + 16)
    call    libp2p_seen_delivered
77: sub     t0, s3, s9
    ld      t1, SC_NOW(s10)
    sd      t0, (FL + 24)(sp)
    sd      t1, (FL + 32)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_score_duplicate
    ld      a0, LIBP2P_EV_HANDLE(s1)
    li      t0, LIBP2P_ACTION_MESSAGE_STATUS
    sd      t0, FL(sp)
    sd      a0, (FL + 8)(sp)
    li      t0, LIBP2P_MSG_DUPLICATE
    sd      t0, (FL + 16)(sp)
    ld      a0, SC_ACTIONS(s10)
    addi    a1, sp, FL
    call    libp2p_pend_status
    sub     t1, s2, s9
    sd      t1, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_pend_free
    j       9f
1:  addi    a0, s2, PD_ID
    ld      a1, PD_ID_LEN(s2)
    ld      a2, PD_TOPIC(s2)
    li      a3, SS_PENDING
    INSERT_SEEN
    ld      t0, (FL + 120)(sp)
    sd      t0, PD_SEEN(s2)
    li      t0, PDS_WAIT_VERDICT
    sw      t0, PD_STATE(s2)
    /* Build the mesh scan header and the single-ID RPC record. */
    SCR     a1, SC_LIST
    ld      t0, PD_DATA_LEN(s2)
    sd      t0, 0(a1)
    ld      t0, PD_PEER(s2)
    li      t1, P_SIZE
    mul     t0, t0, t1
    ld      t1, ST_PEER_OFF(s9)
    add     t0, t0, t1
    sd      t0, 8(a1)
    ld      t0, PD_TOPIC(s2)
    slli    t1, t0, 6
    ld      t2, ST_PT_OFF(s9)
    add     t1, t1, t2
    sd      t1, 16(a1)
    ld      t1, ST_TOPIC_COUNT(s9)
    slli    t1, t1, 6
    sd      t1, 24(a1)
    CFG     t1, LIBP2P_CFG_PARTIAL_MESSAGES
    beqz    t1, 951f
    TABLE   t1, ST_TOPIC_OFF
    li      t2, T_SIZE
    mul     t2, t0, t2
    add     t1, t1, t2
    ld      t1, T_FLAGS(t1)
    andi    t1, t1, TF_REQUESTS_PARTIAL
    slli    t1, t1, 2
951:
    sd      t1, 32(a1)
    li      t0, 42
    sd      t0, 96(a1)
    ld      t0, PD_ID_LEN(s2)
    addi    t1, t0, 2
    sd      t1, 104(a1)
    sd      zero, 112(a1)
    li      t1, 10
    sd      t1, 120(a1)
    sd      t0, 128(a1)
    sub     t0, s2, s9
    addi    t0, t0, PD_ID
    sd      t0, 136(a1)
    sd      zero, 144(a1)
    mv      a0, s9
    call    libp2p_gs_idontwant
    ld      a0, LIBP2P_EV_HANDLE(s1)
    li      t0, LIBP2P_ACTION_MESSAGE_STATUS
    sd      t0, FL(sp)
    sd      a0, (FL + 8)(sp)
    li      t0, LIBP2P_MSG_NEW
    sd      t0, (FL + 16)(sp)
    ld      a0, SC_ACTIONS(s10)
    addi    a1, sp, FL
    call    libp2p_pend_status
9:  LEAVE   160
END_FUNCTION libp2p_on_message_id
.endm
.p2align 4
.space 80

/*
 * libp2p_on_validation(event): the application judged a new message. ACCEPT:
 * seen valid, first-delivery and mesh-delivery scores, cached, and sent to
 * the mesh of the topic except the peers that already sent it, sent
 * IDONTWANT for it or get partial messages of the topic from us. REJECT:
 * seen invalid and an invalid message for those peers. IGNORE: seen
 * ignored. Then the slot is free.
 * s1 event, s2 pending, s3 seen, s4 result, s5 topic, s6 i, s7 list,
 * s8 count.
 */
.macro EMIT_ON_VALIDATION
LOCAL_FUNCTION libp2p_on_validation
    ENTER   160
    mv      s1, a0
    ld      a0, LIBP2P_EV_HANDLE(s1)
    LIVE_SLOT_LOOKUP libp2p_pend, 112
    beqz    a0, 9f
    mv      s2, a0
    lwu     t0, PD_STATE(s2)
    li      t1, PDS_WAIT_VERDICT
    bne     t0, t1, 9f
    ld      s4, LIBP2P_EV_RESULT(s1)
    ld      t0, PD_SEEN(s2)                 # the seen entry, if it is still that message
    TABLE   s3, ST_SEEN_OFF
    li      t1, SN_SIZE
    mul     t0, t0, t1
    add     s3, s3, t0
    addi    a0, s3, SN_ID
    ld      a1, SN_ID_LEN(s3)
    addi    a2, s2, PD_ID
    ld      a3, PD_ID_LEN(s2)
    COMPARE_BYTES 144, 32, 32, 0, 0
    bnez    a0, 1f
    li      s3, 0
1:  li      t0, LIBP2P_ACCEPT
    bne     s4, t0, 5f
    beqz    s3, 2f
    li      t0, SS_VALID
    sd      t0, SN_STATUS(s3)
    ld      t0, SC_NOW(s10)
    sd      t0, SN_VALIDATED(s3)
2:  li      t1, 1
    beqz    s3, 21f
    lwu     t1, SN_COUNT(s3)
    addi    t1, t1, 1
    ld      t0, SN_PEERS(s3)
    sd      t0, (FL + 24)(sp)
    ld      t0, (SN_PEERS + 8)(s3)
    sd      t0, (FL + 32)(sp)
    ld      t0, (SN_PEERS + 16)(s3)
    sd      t0, (FL + 40)(sp)
21: ld      t0, PD_TOPIC(s2)
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    ld      t0, PD_PEER(s2)
    slli    t0, t0, 48
    sd      t0, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_score_valid
    addi    a0, s2, PD_ID                   # cached: the cache owns the data now
    ld      a1, PD_ID_LEN(s2)
    ld      a2, PD_TOPIC(s2)
    ld      a3, PD_DATA(s2)
    ld      a4, PD_DATA_LEN(s2)
    CACHE_MESSAGE
    ld      a0, PD_TOPIC(s2)
    TOPIC_AT FL
    mv      s5, a0
    li      t0, 0xFFF0000000000000
    fmv.d.x fa0, t0
    ld      a0, PD_TOPIC(s2)
    li      a1, PTF_MESH
    li      a2, 0
    CANDIDATES 192
    mv      s8, a0
    SCR     s7, SC_LIST
    li      s6, 0
3:  bgeu    s6, s8, 4f
    slli    t0, s6, 2
    add     t0, s7, t0
    lwu     a0, 0(t0)
    ld      t1, PD_PEER(s2)
    beq     a0, t1, 31f
    ld      a1, PD_TOPIC(s2)
    PARTIAL_PREDICATE libp2p_wants_partial, FL
    bnez    a0, 31f
    slli    t0, s6, 2
    add     t0, s7, t0
    lwu     t0, 0(t0)
    sd      t0, FL(sp)
    li      t1, 0
    addi    a1, sp, FL + 24
    beqz    s3, 30f
    lwu     t1, SN_COUNT(s3)
    addi    a1, s3, SN_PEERS
30: sd      t1, FL + 8(sp)
    addi    a0, sp, FL
    addi    a2, sp, FL + 16
    call    libp2p_seen_delivered
    ld      t0, FL + 16(sp)
    bnez    t0, 31f
    slli    t0, s6, 2
    add     t0, s7, t0
    lwu     a0, 0(t0)
    addi    a1, s2, PD_ID
    ld      a2, PD_ID_LEN(s2)
    sd      a0, FL(sp)
    sd      a2, (FL + 8)(sp)
    mv      a0, s9
    addi    a2, sp, FL
    call    libp2p_dontwant
    ld      a0, FL(sp)
    bnez    a0, 31f
    slli    t0, s6, 2
    add     t0, s7, t0
    lwu     a0, 0(t0)
    PEER_AT FL
    sub     a2, a0, s9
    sub     a3, s5, s9
    ld      a4, PD_DATA_LEN(s2)
    ld      a5, PD_DATA(s2)
    sd      a2, 152(sp)
    sd      a3, 160(sp)
    sd      a4, 168(sp)
    sd      a5, 176(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_gs_send_msg
31: addi    s6, s6, 1
    j       3b
4:  sd      zero, PD_DATA(s2)
    j       8f
5:  li      t0, LIBP2P_REJECT
    bne     s4, t0, 6f
    li      t1, 1
    beqz    s3, 51f
    li      t0, SS_INVALID
    sd      t0, SN_STATUS(s3)
    lwu     t1, SN_COUNT(s3)
    addi    t1, t1, 1
    ld      t0, SN_PEERS(s3)
    sd      t0, (FL + 24)(sp)
    ld      t0, (SN_PEERS + 8)(s3)
    sd      t0, (FL + 32)(sp)
    ld      t0, (SN_PEERS + 16)(s3)
    sd      t0, (FL + 40)(sp)
51: ld      t0, PD_TOPIC(s2)
    sd      t0, FL(sp)
    sd      t1, (FL + 8)(sp)
    ld      t0, PD_PEER(s2)
    slli    t0, t0, 48
    sd      t0, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_score_rejected
    j       8f
6:  beqz    s3, 8f
    li      t0, SS_IGNORED
    sd      t0, SN_STATUS(s3)
8:  sub     t1, s2, s9
    sd      t1, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_pend_free
9:  LEAVE   160
END_FUNCTION libp2p_on_validation
.endm
.p2align 4
.space 752

/* Inputs are {u64 peer, u64 count} and u16 slots[count]. The output is u64 membership. */
LOCAL_FUNCTION libp2p_seen_delivered
    UNWIND_END_PROLOGUE
    ld      a3, 8(a0)
    ld      a4, 0(a0)
1:  beqz    a3, 8f
    lhu     a5, 0(a1)
    beq     a5, a4, 7f
    addi    a1, a1, 2
    addi    a3, a3, -1
    j       1b
7:  li      a5, 1
    sd      a5, 0(a2)
    j       9f
8:  sd      zero, 0(a2)
9:  li      a0, 0
    ret
END_FUNCTION libp2p_seen_delivered

/* libp2p_on_app_score(state, scoreIn) -> status. */
LOCAL_FUNCTION libp2p_on_app_score
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    addi    a2, sp, 16
    call    libp2p_peer
    ld      t0, 16(sp)
    beqz    t0, 9f
    ld      t1, 0(sp)
    ld      t2, 8(sp)
    ld      t2, 8(t2)
    add     t1, t1, t0
    sd      t2, P_APP_SCORE(t1)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_app_score

/* Keep the checked TopicAt call displacements in SendsPartial and WantsPartial. */
.p2align 4
.space 48

/* Install a complete template for a new topic. For a hit, replace only
 * the parameters and set their presence bit. */
.macro EMIT_ON_TOPIC_PARAMS
LOCAL_FUNCTION libp2p_on_topic_params
    UNWIND_END_PROLOGUE
    ld      a3, ST_TOPIC_OFF(a0)
    add     a3, a0, a3
    ld      a4, ST_TOPIC_COUNT(a0)
    ld      a5, 0(a1)
    addi    a5, a5, 8
    addi    a6, a1, 8
    li      a7, 0
1:  beq     a7, a4, 8f
    ld      t0, T_LEN(a3)
    ld      t1, T_USED(a3)
    addi    t0, t0, 8
    mul     t0, t0, t1
    bne     t0, a5, 3f
    li      t1, 0
2:  beq     t1, a5, 9f
    add     t2, a6, t1
    add     t3, a3, t1
    lbu     t2, 0(t2)
    lbu     t3, T_HASH(t3)
    bne     t2, t3, 3f
    addi    t1, t1, 1
    j       2b
3:  addi    a3, a3, T_SIZE
    addi    a7, a7, 1
    j       1b
8:  li      a7, NONE
    .option push
    .option norvc
9:  li      t0, NONE
    bne     a7, t0, 10f
    li      t0, T_SIZE
    mul     t0, a4, t0
    sub     a3, a3, t0
    li      a7, 0
4:  beq     a7, a4, 8f
    ld      t0, 0(a3)
    beqz    t0, 5f
    addi    a3, a3, T_SIZE
    addi    a7, a7, 1
    j       4b
5:  li      t0, 1
    sd      t0, 0(a3)
    li      t0, TF_PARAMS
    sd      t0, T_FLAGS(a3)
    addi    a3, a3, 16
    addi    a6, a6, -8
    li      t0, 0
11: li      t1, 440
6:  add     t2, a6, t0
    ld      t2, 0(t2)
    add     t3, a3, t0
    sd      t2, 0(t3)
    addi    t0, t0, 8
    bne     t0, t1, 6b
    j       7f
10: ld      t0, T_FLAGS(a3)
    ori     t0, t0, TF_PARAMS
    sd      t0, T_FLAGS(a3)
    addi    a3, a3, 16
    addi    a6, a6, -8
    li      t0, T_PARAMS - 16
    j       11b
8:  li      a7, NONE
7:  sd      a7, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_on_topic_params
.endm
.p2align 4
.space 240

/* ---------------------------------------------------------------- Partial messages */

/*
 * libp2p_partial_flags(state, query, output) stores the subscription flags
 * and returns status zero. The aligned query contains two u64 indices,
 * peer then topic. The aligned output contains one u64.
 */
LOCAL_FUNCTION libp2p_partial_flags
    UNWIND_END_PROLOGUE
    ld      t0, (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(a0)
    beqz    t0, 8f
    ld      t1, 0(a1)
    ld      t0, ST_PEER_OFF(a0)
    add     t0, a0, t0
    li      t2, P_SIZE
    mul     t2, t1, t2
    add     t0, t0, t2
    ld      t0, P_FLAGS(t0)
    andi    t0, t0, PF_PARTIAL
    beqz    t0, 8f
    ld      t0, ST_TOPIC_COUNT(a0)
    mul     t1, t1, t0
    ld      t0, 8(a1)
    add     t1, t1, t0
    slli    t1, t1, 6
    ld      t0, ST_PT_OFF(a0)
    add     t0, a0, t0
    add     t1, t1, t0
    ld      t1, PT_FLAGS(t1)
    srli    t1, t1, 3
    andi    t1, t1, 3
    j       9f
8:  li      t1, 0
9:  sd      t1, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_partial_flags

/*
 * libp2p_wants_partial(state, query, output) stores 1 when the peer
 * requests partial messages and the topic supports sending them, else 0.
 * The query holds aligned u64 peer and topic indices. Status is zero.
 */
LOCAL_FUNCTION libp2p_wants_partial
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    addi    a2, sp, 32
    call    libp2p_partial_flags
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    addi    a1, a1, 8
    addi    a2, sp, 40
    call    libp2p_topic_at
    ld      t0, 8(sp)
    ld      t1, 40(sp)
    add     t0, t0, t1
    ld      t0, T_FLAGS(t0)
    srli    t0, t0, 3                       # TF_SUPPORTS_PARTIAL
    ld      t1, 32(sp)
    andi    t1, t1, 1                       # LIBP2P_PARTIAL_REQUESTS
    and     t0, t0, t1
    andi    t0, t0, 1
    ld      a2, 24(sp)
    sd      t0, 0(a2)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_wants_partial

/*
 * libp2p_sends_partial(state, query, output) stores 1 when the topic
 * requests partial messages and the peer supports them, else 0.
 * The query holds aligned u64 peer and topic indices. Status is zero.
 */
LOCAL_FUNCTION libp2p_sends_partial
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    addi    a2, sp, 32
    call    libp2p_partial_flags
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    addi    a1, a1, 8
    addi    a2, sp, 40
    call    libp2p_topic_at
    ld      t0, 8(sp)
    ld      t1, 40(sp)
    add     t0, t0, t1
    ld      t0, T_FLAGS(t0)
    srli    t0, t0, 2                       # TF_REQUESTS_PARTIAL
    ld      t1, 32(sp)
    srli    t1, t1, 1                       # LIBP2P_PARTIAL_SUPPORTS
    and     t0, t0, t1
    andi    t0, t0, 1
    ld      a2, 24(sp)
    sd      t0, 0(a2)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_sends_partial

/*
 * libp2p_on_partial_peers(event): PARTIAL_PEERS gives the peers of a topic to
 * send partial messages to, with their LIBP2P_PARTIAL_* flags: the mesh
 * peers of a topic we subscribe to with libp2p_wants_partial or
 * libp2p_sends_partial; else the fanout peers (libp2p_fanout_list) that
 * want partial messages. The list is empty when the topic table is full.
 * s1 event, s2 topic, s3 topic index, s4 list, s5 count kept, s6 i,
 * s7 count, then the action, s8 entry.
 */
.macro EMIT_ON_PARTIAL_PEERS
LOCAL_FUNCTION libp2p_on_partial_peers
    ENTER   544
    mv      s1, a0
    li      s5, 0
    call    libp2p_score_all
    addi    a0, s1, LIBP2P_EV_PP_TOPIC
    ld      a1, LIBP2P_EV_PP_TOPIC_LEN(s1)
    GET_TOPIC 160
    beqz    a0, 5f
    mv      s2, a0
    TOPIC_IDX (FL + 64)
    mv      s3, a0
    ld      t0, T_FLAGS(s2)
    andi    t0, t0, TF_SUBSCRIBED
    beqz    t0, 1f
    li      t0, 0xFFF0000000000000          # the mesh, at any score: -infinity
    fmv.d.x fa0, t0
    mv      a0, s3
    li      a1, PTF_MESH
    li      a2, 0
    CANDIDATES 112
    j       2f
1:  FANOUT_LIST
2:  mv      s7, a0
    SCR     s4, SC_LIST
    li      s6, 0
3:  bgeu    s6, s7, 5f                      # keep the peers that take part
    ld      t0, T_FLAGS(s2)
    andi    t0, t0, TF_SUBSCRIBED
    bnez    t0, 31f
    slli    t0, s6, 2                       # the fanout: the peers that want them
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s3
    PARTIAL_FLAGS (FL + 176)
    andi    a0, a0, LIBP2P_PARTIAL_REQUESTS
    j       32f
31: slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s3
    PARTIAL_PREDICATE libp2p_wants_partial, (FL + 176)
    mv      s8, a0
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s3
    SENDS_PARTIAL (FL + 176)
    or      a0, a0, s8
32: beqz    a0, 4f
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     t1, 0(t0)
    slli    t0, s5, 2
    add     t0, s4, t0
    sw      t1, 0(t0)
    addi    s5, s5, 1
4:  addi    s6, s6, 1
    j       3b
5:  ld      t0, LIBP2P_EV_PP_TOPIC_LEN(s1)
    addi    t0, t0, (LIBP2P_ACT_PL_TOPIC + 7)
    andi    s6, t0, ~7                      # the list, in the action
    slli    a1, s5, 4
    add     a1, a1, s6
    li      a0, LIBP2P_ACTION_PARTIAL_PEERS
    APPEND_ACTION 112
    beqz    a0, 9f
    mv      s7, a0
    ld      a2, LIBP2P_EV_PP_TOPIC_LEN(s1)
    sd      a2, LIBP2P_ACT_PL_TOPIC_LEN(s7)
    sd      s5, LIBP2P_ACT_PL_COUNT(s7)
    addi    a0, s7, LIBP2P_ACT_PL_TOPIC
    addi    a1, s1, LIBP2P_EV_PP_TOPIC
    COPY_PACKED (FL + 80)
    add     s8, s7, s6
    li      s6, 0
6:  bgeu    s6, s5, 9f
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    PEER_AT (FL + 32)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, a0, 112
    sd      a0, 0(s8)
    slli    t0, s6, 2
    add     t0, s4, t0
    lwu     a0, 0(t0)
    mv      a1, s3
    PARTIAL_FLAGS (FL + 176)
    sd      a0, 8(s8)
    addi    s8, s8, 16
    addi    s6, s6, 1
    j       6b
9:  LEAVE   544
END_FUNCTION libp2p_on_partial_peers
.endm
.p2align 4
.space 416

/* libp2p_on_partial_send(state, request, event) -> status.
 * A checked event supplies the bytes of the extension. Its request holds
 * the topic key and two field lists. Select the list with message data
 * only for an opted-in subscription on the current peer generation. */
LOCAL_FUNCTION libp2p_on_partial_send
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
    ld      a3, (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(a0)
    beqz    a3, 9f
    ld      a3, 272(a1)
    slli    a4, a3, 32
    srli    a4, a4, 32
    ld      a5, ST_PEER_COUNT(a0)
    bgeu    a4, a5, 9f
    li      a5, P_SIZE
    mul     a5, a4, a5
    ld      a6, ST_PEER_OFF(a0)
    add     a5, a5, a6
    add     a7, a0, a5
    ld      t0, 0(a7)
    srli    a3, a3, 32
    li      a6, 1
    slli    a6, a6, 32
    add     a3, a3, a6
    bne     t0, a3, 9f
    ld      a6, P_FLAGS(a7)
    andi    a6, a6, PF_PARTIAL
    beqz    a6, 9f
    sd      a4, 40(sp)
    sd      a5, 56(sp)
    ld      a3, 280(a1)
    beqz    a3, 6f
    addi    a2, sp, 48
    call    libp2p_topic_find
    ld      a3, 48(sp)
    li      a4, NONE
    beq     a3, a4, 6f
    ld      a0, 16(sp)
    ld      a4, 40(sp)
    ld      a5, ST_TOPIC_COUNT(a0)
    mul     a4, a4, a5
    add     a3, a4, a3
    li      a6, PT_SIZE
    mul     a3, a3, a6
    ld      a5, ST_PT_OFF(a0)
    add     a3, a3, a5
    add     a3, a0, a3
    ld      a3, PT_FLAGS(a3)
    andi    a3, a3, PTF_REQUESTS_PARTIAL
    beqz    a3, 6f
    ld      a1, 24(sp)
    addi    a1, a1, 448
    j       7f
6:  ld      a1, 24(sp)
    ld      a3, 288(a1)
    beqz    a3, 9f
    addi    a1, a1, 296
7:  ld      a3, 56(sp)
    sd      a3, 40(a1)
    ld      a0, 16(sp)
    ld      a2, 32(sp)
    call    libp2p_gs_send_partial
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_on_partial_send
.p2align 4
.space 160

/* libp2p_on_partial_score(state, request) -> status.
 * Request holds a hashed topic query, the peer handle and the decision.
 * Match the full connected peer header before looking up the topic.
 * The two scorers take the same triple (peer, topic, one). */
.macro EMIT_ON_PARTIAL_SCORE
LOCAL_FUNCTION libp2p_on_partial_score
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    ld      a3, 272(a1)
    slli    a4, a3, 32
    srli    a4, a4, 32
    ld      a5, ST_PEER_COUNT(a0)
    bgeu    a4, a5, 9f
    li      a5, P_SIZE
    mul     a5, a4, a5
    ld      a6, ST_PEER_OFF(a0)
    add     a5, a5, a6
    add     a5, a0, a5
    ld      a5, 0(a5)
    srli    a3, a3, 32
    li      a6, 1
    slli    a6, a6, 32
    add     a3, a3, a6
    bne     a5, a3, 9f
    sd      a4, 40(sp)
    addi    a2, sp, 48
    call    libp2p_topic_find
    ld      a3, 48(sp)
    li      a4, NONE
    beq     a3, a4, 9f
    ld      a0, 16(sp)
    ld      a3, 24(sp)
    ld      a3, 280(a3)
    li      a4, 1
    sd      a4, 56(sp)
    addi    a1, sp, 40
    bne     a3, a4, 1f
    call    libp2p_score_delivery
    j       9f
1:  call    libp2p_score_invalid
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_on_partial_score
.endm
.p2align 4
.space 16
