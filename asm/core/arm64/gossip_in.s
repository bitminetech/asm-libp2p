/* Convert peer and topic slot indices to disjoint record pointers. */
.macro MESH_REMOVE
    ldr     x2, [x27, #ST_TOPIC_COUNT]
    madd    x0, x0, x2, x1
    ldr     x2, [x27, #ST_PT_OFF]
    add     x0, x2, x0, lsl #6
    add     x0, x27, x0
    ldr     x2, [x27, #ST_TOPIC_OFF]
    mov     x3, #T_SIZE
    madd    x1, x1, x3, x2
    add     x1, x27, x1
    MESH_REMOVE_RECORDS
.endm

/* The cell and topic pointers are already in the first two argument registers. */
.macro MESH_REMOVE_RECORDS
    add     x2, x28, #SC_NOW
    add     x3, x27, #(ST_CONFIG + LIBP2P_CFG_SCORING)
    bl      libp2p_mesh_remove
.endm

/*
 * gossipsub input of the ARM64 core: the RPC reader of a peer's stream,
 * subscriptions, messages, control messages, the gossipsub events of the
 * application, and peers coming and going. Included by gossip.s.
 */

.macro PARTIAL_FLAGS off
    str     x0, [sp, #\off]
    str     x1, [sp, #(\off + 8)]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 16)
    bl      libp2p_partial_flags
    ldr     x0, [sp, #(\off + 16)]
.endm

/* ---------------------------------------------------------------- Peers */

/*
 * libp2p_gossip_peer_up(state, peerIndex): a peer connected: its IDONTWANT ring is empty,
 * and our gossipsub stream to it opens, with /meshsub/1.3.0 when
 * gossipsub_v13 is on, /meshsub/1.2.0 when gossipsub_v12 is on, then
 * /meshsub/1.1.0 to propose.
 */
LOCAL_FUNCTION libp2p_gossip_peer_up
    stp     x29, x30, [sp, #-112]!
    UNWIND_SAVE_FPLR_X 112
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x5, [x1, #0]
    mov     x6, #P_SIZE
    mul     x5, x5, x6
    ldr     x4, [x0, #ST_PEER_OFF]
    add     x4, x4, x5
    str     x4, [sp, #32]
    add     x4, x4, x0
    mov     x3, #0
    str     x3, [x4, #P_DW_HEAD]
    str     x3, [x4, #P_DW_COUNT]
    add     x2, sp, #48
    bl      libp2p_dw_ring
    ldr     x1, [sp, #16]
    ldr     x5, [x1, #(ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)]
    mov     x6, #DW_SIZE
    mul     x5, x5, x6
    str     x5, [sp, #56]
    mov     x3, #0
    str     x3, [sp, #64]
    str     x5, [sp, #72]
    ldr     x4, [sp, #48]
    add     x1, x1, x4
    add     x0, sp, #56
    bl      libp2p_zero
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #32]
    add     x4, x4, x0
    ldr     x5, [x4, #P_CONN]
    mov     x6, #C_SIZE
    mul     x5, x5, x6
    ldr     x4, [x0, #ST_CONN_OFF]
    add     x4, x4, x5
    str     x4, [sp, #48]
    mov     x3, #SK_GOSSIP_OUT
    str     x3, [sp, #56]
    mov     x3, #0
    str     x3, [sp, #64]
    str     x3, [sp, #72]
    ldr     x4, [x0, #(ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)]
    ldr     x5, [x0, #(ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)]
    add     x4, x4, x5
    mov     x3, #1
    add     x4, x4, x3
    str     x4, [sp, #80]
    add     x1, sp, #48
    add     x2, sp, #88
    bl      libp2p_stream_open
    ldr     x3, [sp, #88]
    cbz     x3, 9f
    ldr     x0, [sp, #16]
    add     x1, sp, #88
    add     x2, sp, #96
    bl      libp2p_stream_index
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #32]
    add     x4, x4, x0
    ldr     x3, [sp, #96]
    str     x3, [x4, #P_GS_OUT]
9:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #112
    UNWIND_RESTORE_FPLR_X 112
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_peer_up

/* libp2p_gossip_peer_down(state, request) -> status.
 * The request holds the peer index, current time, topic count and state-relative
 * offsets of the peer's first cell and the first topic. Borrow its first word
 * for promise removal. Preserve the peer's backoffs and retained scores. */
LOCAL_FUNCTION libp2p_gossip_peer_down
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    add     x3, x1, #8
    add     x4, x0, #(ST_CONFIG + LIBP2P_CFG_SCORING)
    ldr     x5, [x1, #16]
    ldr     x6, [x1, #24]
    ldr     x7, [x1, #32]
    add     x6, x0, x6
    add     x7, x0, x7
    str     x3, [sp, #24]
    stp     x4, x5, [sp, #32]
    stp     x6, x7, [sp, #48]
    bl      libp2p_promise_drop_peer
1:  ldr     x4, [sp, #40]
    cbz     x4, 9f
    ldp     x0, x1, [sp, #48]
    ldr     x4, [x1, #T_USED]
    cbz     x4, 3f
    ldr     x4, [x0, #PT_FLAGS]
    and     x4, x4, #PTF_MESH
    cbz     x4, 2f
    ldr     x2, [sp, #24]
    ldr     x3, [sp, #32]
    bl      libp2p_mesh_remove
    ldp     x0, x1, [sp, #48]
2:  ldr     x4, [x0, #PT_FLAGS]
    and     x5, x4, #PTF_SUBSCRIBED
    ldr     x6, [x1, #T_PEERS]
    sub     x6, x6, x5
    str     x6, [x1, #T_PEERS]
    lsr     x4, x4, #2
    and     x5, x4, #1
    ldr     x7, [x1, #T_FANOUT]
    sub     x7, x7, x5
    str     x7, [x1, #T_FANOUT]
    str     xzr, [x0, #PT_FLAGS]
    ldr     x4, [x1, #T_FLAGS]
    ldr     x5, [x1, #T_MESH]
    orr     x4, x4, x6
    orr     x4, x4, x5
    orr     x4, x4, x7
    cbnz    x4, 3f
    str     xzr, [x1, #T_USED]
3:  add     x0, x0, #PT_SIZE
    add     x1, x1, #T_SIZE
    stp     x0, x1, [sp, #48]
    ldr     x4, [sp, #40]
    sub     x4, x4, #1
    str     x4, [sp, #40]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_peer_down
.p2align 4
.space 96

/* libp2p_gossip_out_ready(state, request) -> status.
 * Advertise negotiated extensions before sending active subscriptions.
 * Topic used words are zero or one. Bit zero of the flags selects subscriptions. */
LOCAL_FUNCTION libp2p_gossip_out_ready
    stp     x29, x30, [sp, #-128]!
    UNWIND_SAVE_FPLR_X 128
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #40]
    ldr     x2, [x1, #16]
    str     x2, [sp, #88]
    add     x2, x0, x2
    ldr     x3, [x2, #P_FLAGS]
    ldr     x4, [x1, #24]
    orr     x3, x3, x4
    str     x3, [x2, #P_FLAGS]
    ldr     x3, [x1, #32]
    cbz     x3, 4f
    add     x1, sp, #48
    bl      libp2p_gs_send_ext
4:  ldr     x1, [sp, #40]
    ldr     x4, [x1, #8]
    ldr     x2, [x1]
1:  cbz     x4, 9f
    str     x2, [sp, #96]
    ldr     x0, [sp, #16]
    add     x0, x0, x2
    add     x2, x2, #T_SIZE
    sub     x4, x4, #1
    str     x2, [sp, #24]
    str     x4, [sp, #32]
    ldr     x3, [x1, #16]
    str     x3, [sp, #88]
    mov     x3, #1
    str     x3, [sp, #104]
    ldr     x5, [x0, #T_USED]
    ldr     x6, [x0, #T_FLAGS]
    lsr     x7, x6, #2
    and     x7, x7, x3
    str     x7, [sp, #112]
    lsr     x7, x6, #3
    and     x7, x7, x3
    str     x7, [sp, #120]
    and     x3, x5, x6
    cbz     x3, 2f
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    bl      libp2p_gs_send_sub
2:  ldr     x2, [sp, #24]
    ldr     x4, [sp, #32]
    ldr     x1, [sp, #40]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #128
    UNWIND_RESTORE_FPLR_X 128
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_out_ready
.p2align 4
.space 80

/*
 * libp2p_gossip_in_ready(state, query) records the peer's inbound stream.
 * The aligned query word is the stream's state-relative offset.
 * Clears the three extension-negotiation flags and returns status zero.
 */
LOCAL_FUNCTION libp2p_gossip_in_ready
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    add     x2, sp, #32
    bl      libp2p_stream_index
    ldp     x0, x1, [sp, #16]
    ldr     x9, [x1]
    add     x9, x0, x9
    ldr     x9, [x9, #S_PEER]
    str     x9, [sp, #40]
    add     x1, sp, #40
    add     x2, sp, #48
    bl      libp2p_peer_at
    ldr     x0, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [sp, #48]
    add     x0, x0, x10
    str     x9, [x0, #P_GS_IN]
    ldr     x9, [x0, #P_FLAGS]
    and     x9, x9, #~(PF_EXT_SEEN | PF_EXT_GOT | PF_PARTIAL)
    str     x9, [x0, #P_FLAGS]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_in_ready

/* libp2p_gs_announce(state, request) -> status.
 * The request contains the peer table offset and count, topic offset, subscription
 * bit and two negotiated extension bits. The sender gets a private record. */
.macro GS_ANNOUNCE
    ldr     x9, [x27, #ST_PEER_OFF]
    ldr     x10, [x27, #ST_PEER_COUNT]
    stp     x9, x10, [sp, #96]
    sub     x9, x0, x27
    stp     x9, x1, [sp, #112]
    ldr     x10, [x0, #T_FLAGS]
    lsr     x9, x10, #2
    and     x9, x9, x1
    lsr     x10, x10, #3
    and     x10, x10, x1
    stp     x9, x10, [sp, #128]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gs_announce
.endm
LOCAL_FUNCTION libp2p_gs_announce
    stp     x29, x30, [sp, #-128]!
    UNWIND_SAVE_FPLR_X 128
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #40]
    ldr     x4, [x1, #8]
    ldr     x2, [x1]
1:  cbz     x4, 9f
    str     x2, [sp, #88]
    ldr     x0, [sp, #16]
    add     x0, x0, x2
    add     x2, x2, #P_SIZE
    sub     x4, x4, #1
    str     x2, [sp, #24]
    str     x4, [sp, #32]
    ldr     x3, [x1, #16]
    str     x3, [sp, #96]
    ldr     x3, [x1, #24]
    str     x3, [sp, #104]
    ldr     x3, [x1, #32]
    str     x3, [sp, #112]
    ldr     x3, [x1, #40]
    str     x3, [sp, #120]
    add     x1, sp, #48
    bl      libp2p_gs_ready
    ldr     x3, [sp, #48]
    cbz     x3, 2f
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    bl      libp2p_gs_send_sub
2:  ldr     x2, [sp, #24]
    ldr     x4, [sp, #32]
    ldr     x1, [sp, #40]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #128
    UNWIND_RESTORE_FPLR_X 128
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_announce


/* ---------------------------------------------------------------- RPC reader */

/*
 * libp2p_gossip_rx(stream, p, n): bytes of a peer's gossipsub stream: each RPC
 * is a varint length, then that many bytes, read into one heap block and
 * handled whole. An RPC above max_rpc resets the stream; one the heap
 * cannot hold is skipped. A block that PARTIAL actions refer to stays, on
 * the ST_KEPT_RPC list, until the next step.
 * x19 stream, x20 p, x21 bytes left.
 */
.macro EMIT_GOSSIP_RX
LOCAL_FUNCTION libp2p_gossip_rx
    ENTER   160
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
1:  cbz     x21, 9f
    ldr     w9, [x19, #S_USED]
    cbz     w9, 9f
    ldr     x22, [x19, #S_RPC_LEN]
    cbnz    x22, 3f
    ldrb    w9, [x20], #1                   /* the length prefix */
    sub     x21, x21, #1
    ldr     x10, [x19, #S_RPC_VARINT]
    ldr     x11, [x19, #S_RPC_SHIFT]
    cmp     x11, #35
    b.hi    8f
    and     x12, x9, #0x7F
    lsl     x12, x12, x11
    orr     x10, x10, x12
    add     x11, x11, #7
    str     x10, [x19, #S_RPC_VARINT]
    str     x11, [x19, #S_RPC_SHIFT]
    tbnz    w9, #7, 1b
    str     xzr, [x19, #S_RPC_VARINT]
    str     xzr, [x19, #S_RPC_SHIFT]
    cbz     x10, 1b                         /* an empty RPC */
    CFG     x12, LIBP2P_CFG_MAX_RPC
    cmp     x10, x12
    b.hi    8f
    str     x10, [x19, #S_RPC_LEN]
    str     xzr, [x19, #S_RPC_GOT]
    mov     x0, x10
    HEAP_ALLOC
    str     x0, [x19, #S_RPC_BUF]           /* 0: the bytes are skipped */
    b       1b
3:  ldr     x23, [x19, #S_RPC_GOT]          /* the body */
    sub     x9, x22, x23
    cmp     x21, x9
    csel    x24, x21, x9, lo
    ldr     x25, [x19, #S_RPC_BUF]
    cbz     x25, 4f
    add     x0, x27, x25
    add     x0, x0, x23
    mov     x1, x20
    mov     x2, x24
    COPY_PACKED 96
4:  add     x20, x20, x24
    sub     x21, x21, x24
    add     x23, x23, x24
    str     x23, [x19, #S_RPC_GOT]
    cmp     x23, x22
    b.lo    1b
    str     xzr, [x19, #S_RPC_LEN]
    str     xzr, [x19, #S_RPC_GOT]
    str     xzr, [x19, #S_RPC_BUF]
    cbz     x25, 1b
    ldr     x0, [x19, #S_PEER]
    add     x1, x27, x25
    mov     x2, x22
    bl      libp2p_rpc_handle
    cbz     x0, 5f
    sub     x9, x25, #HB_HEADER             /* kept until the next step */
    add     x9, x27, x9
    ldr     x10, [x27, #ST_KEPT_RPC]
    str     x10, [x9, #HB_NEXT]
    str     x25, [x27, #ST_KEPT_RPC]
    b       1b
5:  mov     x0, x25
    str     x0, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_heap_free
    b       1b
8:  ABORT_STREAM x19, LIBP2P_REASON_PROTOCOL
9:  LEAVE   160
END_FUNCTION libp2p_gossip_rx
.endm
.p2align 4
.space 448

/*
 * libp2p_rpc_handle(peer index, p, n) -> 1 when a PARTIAL action refers to
 * the bytes of the RPC, else 0: one whole RPC of a peer: subscriptions,
 * published messages, control and partial messages, in their order. A
 * graylisted peer is not heard; a field that is not well formed ends the
 * RPC. After the first RPC, the extensions of the peer are known.
 * x19 peer index, x20 p, x21 end, x22 peer, x23 result.
 */
.macro EMIT_RPC_HANDLE
LOCAL_FUNCTION libp2p_rpc_handle
    ENTER   80
    mov     x19, x0
    mov     x20, x1
    add     x21, x1, x2
    mov     x23, #0
    mov     x0, x19
    PEER_AT 96
    mov     x22, x0
    ldr     w9, [x22, #P_STATE]
    cmp     w9, #PS_CONNECTED
    b.ne    9f
    mov     x0, x22
    mov     x1, x0
    mov     x0, x27
    add     x2, x28, #SC_NOW
    add     x3, sp, #96
    bl      libp2p_score
    ldr     d0, [sp, #96]
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_GRAYLIST_THRESHOLD)]
    fcmp    d0, d1
    b.mi    8f
1:  mov     x0, x20
    mov     x1, x21
    PB_NEXT 128, x20
    cmp     x0, #1
    b.ne    8f
    mov     x20, x5
    cmp     x2, #2
    b.ne    1b
    mov     x0, x19
    mov     x9, x1
    mov     x1, x3
    mov     x2, x4
    cmp     x9, #1
    b.ne    2f
    sub     x1, x1, x27
    str     x0, [sp, #128]
    str     x1, [sp, #136]
    str     x2, [sp, #144]
    mov     x0, x27
    add     x1, sp, #128
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_rpc_sub
    b       1b
2:  cmp     x9, #2
    b.ne    3f
    sub     x1, x1, x27
    str     x0, [sp, #128]
    str     x1, [sp, #136]
    str     x2, [sp, #144]
    mov     x0, x27
    add     x1, sp, #128
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_rpc_msg
    b       1b
3:  cmp     x9, #3
    b.ne    4f
    bl      libp2p_rpc_control
    b       1b
4:  cmp     x9, #10
    b.ne    1b
    sub     x1, x1, x27
    str     x0, [sp, #128]
    str     x1, [sp, #136]
    str     x2, [sp, #144]
    mov     x0, x27
    add     x1, sp, #128
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, sp, #152
    bl      libp2p_rpc_partial
    cbnz    x0, 1b
    ldr     x0, [sp, #152]
    orr     x23, x23, x0
    b       1b
8:  ldr     x9, [x22, #P_FLAGS]             /* its extensions are known now */
    orr     x9, x9, #PF_EXT_SEEN
    str     x9, [x22, #P_FLAGS]
9:  mov     x0, x23
    LEAVE   80
END_FUNCTION libp2p_rpc_handle
.endm

.p2align 4
.space 288

.p2align 4
.space 48

/* Append a PEER_TOPIC action. The request holds the handle and subscription bit.
 * Clear the final aligned word before writing the name and its length. */
LOCAL_FUNCTION libp2p_peer_topic
    UNWIND_END_PROLOGUE
    ldr     x3, [x1, #T_LEN]
    add     x4, x3, #(LIBP2P_ACT_PT_TOPIC + 7)
    and     x4, x4, #-8
    ldr     x5, [x0, #8]
    ldr     x6, [x0, #16]
    add     x5, x5, x6
    ldr     x7, [x0]
    sub     x7, x7, x5
    cmp     x7, x4
    b.lo    8f
    add     x5, x0, x5
    ldr     x7, [x2]
    ldr     x8, [x2, #8]
    add     x6, x6, x4
    str     x6, [x0, #16]
    str     x4, [x5]
    mov     x6, #LIBP2P_ACTION_PEER_TOPIC
    str     x6, [x5, #8]
    str     x7, [x5, #16]
    str     x8, [x5, #24]
    sub     x4, x4, #8
    str     xzr, [x5, x4]
    str     x3, [x5, #32]
    add     x1, x1, #T_NAME
    add     x5, x5, #LIBP2P_ACT_PT_TOPIC
    mov     x2, #0
1:  cmp     x2, x3
    b.eq    2f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       1b
2:  mov     x0, #0
    ret
8:  mov     x0, #1
    ret
END_FUNCTION libp2p_peer_topic

/* Preserve downstream verified code locations. */
.p2align 4
.space 368

.macro EMIT_RPC_SUB
/* libp2p_rpc_sub(state, request, actions, now) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_sub
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #624
    UNWIND_ALLOC 624
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    str     x3, [sp, #40]
    ldr     x5, [x1, #0]
    ldr     x4, [x0, #1328]
    add     x4, x4, x0
    mov     x6, x5
    mov     x7, #184
    mul     x6, x6, x7
    add     x4, x4, x6
    ldr     x6, [x4, #0]
    lsl     x6, x6, #32
    orr     x6, x6, x5
    str     x6, [sp, #48]
    ldr     x4, [x1, #8]
    str     x4, [sp, #56]
    ldr     x5, [x1, #16]
    str     x5, [sp, #64]
    mov     x6, #0
    str     x6, [sp, #72]
    str     x6, [sp, #80]
    str     x6, [sp, #120]
    str     x6, [sp, #128]

/* Decode the next SubOpts field from the packet. */
830:
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #56]
    add     x0, x0, x4
    and     x0, x0, #-8
    and     x4, x4, #7
    str     x4, [sp, #144]
    ldr     x5, [sp, #64]
    str     x5, [sp, #152]
    add     x1, sp, #144
    bl      libp2p_pb_next
    ldr     x4, [sp, #144]
    cmp     x4, #0
    b.eq    835f
    cmp     x4, #1
    b.ne    846f
    ldr     x4, [sp, #56]
    ldr     x5, [sp, #64]
    ldr     x6, [sp, #184]
    sub     x5, x5, x6
    str     x5, [sp, #64]
    add     x6, x6, x4
    str     x6, [sp, #56]
    ldr     x5, [sp, #152]
    ldr     x6, [sp, #160]
    ldr     x7, [sp, #168]
    cmp     x5, #2
    b.ne    831f
    cmp     x6, #2
    b.ne    830b
    add     x4, x4, x7
    str     x4, [sp, #120]
    ldr     x7, [sp, #176]
    str     x7, [sp, #128]
    b       830b

/* Ignore non-varint options. */
831:
    cmp     x6, #0
    b.ne    830b
    cmp     x5, #1
    b.ne    833f
    cmp     x7, #0
    b.eq    832f
    mov     x7, #1

/* Store the subscription bit. */
832:
    str     x7, [sp, #72]
    b       830b

/* A request also declares support. */
833:
    cmp     x7, #0
    b.eq    830b
    cmp     x5, #3
    b.ne    834f
    mov     x7, #24
    str     x7, [sp, #80]
    b       830b

/* Remember support without clearing requests. */
834:
    cmp     x5, #4
    b.ne    830b
    ldr     x7, [sp, #80]
    orr     x7, x7, #16
    str     x7, [sp, #80]
    b       830b

/* Require a topic of 1 to 256 bytes. */
835:
    ldr     x6, [sp, #128]
    cmp     x6, #0
    b.eq    846f
    cmp     x6, #257
    b.hs    846f
    ldr     x4, [sp, #16]
    ldr     x5, [sp, #120]
    add     x4, x4, x5
    add     x5, sp, #208
    str     x6, [sp, #192]

/* Stage the topic in a private, aligned record. */
836:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    836b
    add     x0, sp, #208
    add     x1, sp, #192
    add     x2, sp, #200
    bl      libp2p_hash
    ldr     x0, [sp, #16]
    add     x1, sp, #192
    add     x2, sp, #464
    bl      libp2p_topic_find
    ldr     x4, [sp, #464]
    cmn     x4, #1
    b.ne    838f
    ldr     x6, [sp, #72]
    cmp     x6, #0
    b.eq    846f
    ldr     x0, [sp, #16]
    ldr     x5, [x0, #1344]
    add     x5, x5, x0
    ldr     x6, [x0, #1352]
    mov     x4, #0

/* Find the first unused topic row. */
837:
    cmp     x6, #0
    b.eq    846f
    ldr     x7, [x5, #0]
    cmp     x7, #0
    b.eq    838f
    add     x5, x5, #456
    add     x4, x4, #1
    sub     x6, x6, #1
    b       837b

/* Compute the selected topic and peer membership addresses. */
838:
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x5, [x1, #0]
    ldr     x6, [x0, #1352]
    mul     x5, x5, x6
    add     x5, x5, x4
    lsl     x5, x5, #6
    ldr     x6, [x0, #1360]
    add     x5, x5, x6
    add     x5, x5, x0
    str     x5, [sp, #96]
    mov     x7, #456
    mul     x4, x4, x7
    ldr     x6, [x0, #1344]
    add     x4, x4, x6
    add     x4, x4, x0
    str     x4, [sp, #104]
    ldr     x6, [x5, #0]
    and     x6, x6, #1
    ldr     x7, [sp, #72]
    cmp     x6, x7
    b.ne    839f
    cmp     x7, #0
    b.eq    846f
    b       843f

/* Queue the transition before changing any state. */
839:
    str     x7, [sp, #56]
    ldr     x0, [sp, #32]
    add     x1, sp, #176
    add     x2, sp, #48
    bl      libp2p_peer_topic
    cmp     x0, #0
    b.ne    847f
    ldr     x6, [sp, #72]
    cmp     x6, #0
    b.eq    844f
    ldr     x6, [sp, #464]
    cmn     x6, #1
    b.ne    842f
    ldr     x4, [sp, #104]
    mov     x7, #1
    str     x7, [x4, #0]
    mov     x7, #0
    str     x7, [x4, #8]
    ldr     x6, [sp, #128]
    str     x6, [x4, #16]
    ldr     x6, [sp, #200]
    str     x6, [x4, #24]
    mov     x5, x4
    add     x5, x5, #32
    mov     x6, #53

/* Clear the name and counters of the new row. */
840:
    str     x7, [x5, #0]
    add     x5, x5, #8
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    840b
    mov     x5, x4
    add     x5, x5, #32
    add     x4, sp, #208
    ldr     x6, [sp, #128]

/* Copy the exact name into the new topic. */
841:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    841b

/* Count the new subscriber. */
842:
    ldr     x4, [sp, #104]
    ldr     x5, [x4, #312]
    add     x5, x5, #1
    str     x5, [x4, #312]

/* Replace the partial flags and set the subscribed bit. */
843:
    ldr     x5, [sp, #96]
    ldr     x6, [x5, #0]
    and     x6, x6, #-25
    ldr     x7, [sp, #80]
    orr     x6, x6, x7
    orr     x6, x6, #1
    str     x6, [x5, #0]
    b       846f

/* Apply the mesh departure penalty when needed. */
844:
    ldr     x0, [sp, #96]
    ldr     x6, [x0, #0]
    and     x6, x6, #2
    cmp     x6, #0
    b.eq    845f
    ldr     x1, [sp, #104]
    ldr     x2, [sp, #40]
    ldr     x3, [sp, #16]
    add     x3, x3, #920
    bl      libp2p_mesh_remove

/* Drop membership and release an unreferenced topic. */
845:
    ldr     x0, [sp, #96]
    ldr     x1, [sp, #104]
    ldr     x4, [x0, #0]
    mov     x5, x4
    lsr     x5, x5, #2
    and     x5, x5, #1
    ldr     x6, [x1, #296]
    sub     x6, x6, x5
    str     x6, [x1, #296]
    and     x4, x4, #-32
    str     x4, [x0, #0]
    ldr     x5, [x1, #312]
    sub     x5, x5, #1
    str     x5, [x1, #312]
    ldr     x4, [x1, #8]
    ldr     x7, [x1, #288]
    orr     x4, x4, x7
    orr     x4, x4, x6
    orr     x4, x4, x5
    cmp     x4, #0
    b.ne    846f
    str     x4, [x1, #0]

/* Return success. */
846:
    mov     x0, #0

/* On insufficient action space the node state is untouched. */
847:
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #624
    UNWIND_FREE 624
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_rpc_sub
.endm
.p2align 4
.space 64

.macro EMIT_RPC_MSG
/* libp2p_rpc_msg(state, request, actions, now) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_msg
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #624
    UNWIND_ALLOC 624
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    str     x3, [sp, #40]
    ldr     x5, [x1, #0]
    ldr     x4, [x0, #1328]
    add     x4, x4, x0
    mov     x6, x5
    mov     x7, #184
    mul     x6, x6, x7
    add     x4, x4, x6
    ldr     x6, [x4, #0]
    lsl     x6, x6, #32
    orr     x6, x6, x5
    str     x6, [sp, #48]
    ldr     x4, [x1, #8]
    str     x4, [sp, #56]
    ldr     x5, [x1, #16]
    str     x5, [sp, #64]
    mov     x6, #0
    str     x6, [sp, #72]
    str     x6, [sp, #80]
    str     x6, [sp, #88]
    str     x6, [sp, #120]
    str     x6, [sp, #128]

/* Read the next protobuf field. */
830:
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #56]
    add     x0, x0, x4
    and     x0, x0, #-8
    and     x4, x4, #7
    str     x4, [sp, #144]
    ldr     x5, [sp, #64]
    str     x5, [sp, #152]
    add     x1, sp, #144
    bl      libp2p_pb_next
    ldr     x4, [sp, #144]
    cmp     x4, #0
    b.eq    833f
    cmp     x4, #1
    b.ne    844f
    ldr     x4, [sp, #56]
    ldr     x5, [sp, #64]
    ldr     x6, [sp, #184]
    sub     x5, x5, x6
    str     x5, [sp, #64]
    add     x6, x6, x4
    str     x6, [sp, #56]
    ldr     x5, [sp, #152]
    ldr     x6, [sp, #160]
    ldr     x7, [sp, #168]
    cmp     x5, #4
    b.ne    831f
    cmp     x6, #2
    b.ne    830b
    add     x4, x4, x7
    str     x4, [sp, #120]
    ldr     x7, [sp, #176]
    str     x7, [sp, #128]
    b       830b

/* Remember the last data field. */
831:
    cmp     x5, #2
    b.ne    832f
    cmp     x6, #2
    b.ne    830b
    add     x4, x4, x7
    str     x4, [sp, #72]
    ldr     x7, [sp, #176]
    str     x7, [sp, #80]
    b       830b

/* Reject signing fields under StrictNoSign. */
832:
    cmp     x5, #7
    b.hs    830b
    mov     x7, #1
    str     x7, [sp, #88]
    b       830b

/* Require a topic of 1 to 256 bytes. */
833:
    ldr     x6, [sp, #128]
    cmp     x6, #0
    b.eq    844f
    cmp     x6, #257
    b.hs    844f
    ldr     x4, [sp, #16]
    ldr     x5, [sp, #120]
    add     x4, x4, x5
    add     x5, sp, #208
    str     x6, [sp, #192]

/* Stage the topic for hashing and lookup. */
834:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    834b
    add     x0, sp, #208
    add     x1, sp, #192
    add     x2, sp, #200
    bl      libp2p_hash
    ldr     x0, [sp, #16]
    add     x1, sp, #192
    add     x2, sp, #464
    bl      libp2p_topic_find
    ldr     x4, [sp, #464]
    cmn     x4, #1
    b.eq    844f
    ldr     x0, [sp, #16]
    ldr     x6, [x0, #1344]
    add     x6, x6, x0
    mov     x7, #456
    mul     x4, x4, x7
    add     x6, x6, x4
    ldr     x7, [x6, #8]
    and     x7, x7, #1
    cmp     x7, #0
    b.eq    844f
    ldr     x4, [sp, #88]
    cmp     x4, #0
    b.ne    835f
    ldr     x4, [sp, #80]
    ldr     x5, [x0, #696]
    cmp     x5, x4
    b.hs    836f

/* Count invalid messages for subscribed topics. */
835:
    ldr     x1, [sp, #24]
    ldr     x4, [x1, #0]
    str     x4, [sp, #96]
    ldr     x4, [sp, #464]
    str     x4, [sp, #104]
    mov     x4, #1
    str     x4, [sp, #112]
    add     x1, sp, #96
    bl      libp2p_score_invalid
    b       844f

/* Find a pending slot without modifying it. */
836:
    ldr     x5, [x0, #1424]
    add     x5, x5, x0
    ldr     x6, [x0, #1432]
    mov     x4, #0

/* Check the high half of the pending header. */
837:
    cmp     x6, #0
    b.eq    844f
    ldr     x7, [x5, #0]
    mov     x3, x7
    lsr     x3, x3, #32
    cmp     x3, #0
    b.eq    838f
    add     x5, x5, #96
    add     x4, x4, #1
    sub     x6, x6, #1
    b       837b

/* Check action capacity before allocating. */
838:
    str     x5, [sp, #96]
    add     x7, x7, #1
    lsl     x7, x7, #32
    orr     x7, x7, x4
    str     x7, [sp, #104]
    ldr     x1, [sp, #32]
    ldr     x4, [x1, #0]
    ldr     x5, [x1, #8]
    ldr     x6, [x1, #16]
    add     x5, x5, x6
    sub     x4, x4, x5
    ldr     x7, [sp, #128]
    add     x7, x7, #63
    and     x7, x7, #-8
    mov     x0, #1
    cmp     x4, x7
    b.hs    839f
    b       845f

/* Save the action geometry and reserve heap space. */
839:
    add     x5, x5, x1
    str     x5, [sp, #480]
    str     x7, [sp, #488]
    add     x6, x6, x7
    str     x6, [sp, #496]
    ldr     x0, [sp, #16]
    add     x1, sp, #80
    add     x2, sp, #472
    bl      libp2p_heap_alloc
    ldr     x5, [sp, #472]
    cmp     x5, #0
    b.eq    844f
    ldr     x4, [sp, #16]
    add     x5, x5, x4
    ldr     x6, [sp, #80]
    cmp     x6, #0
    b.eq    841f
    ldr     x7, [sp, #72]
    add     x4, x4, x7

/* Copy packet data to the allocation. */
840:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    840b

/* Initialize the pending request and generation. */
841:
    ldr     x4, [sp, #96]
    ldr     x5, [sp, #104]
    lsr     x5, x5, #32
    mov     x6, #1
    lsl     x6, x6, #32
    orr     x5, x5, x6
    str     x5, [x4, #0]
    ldr     x1, [sp, #24]
    ldr     x5, [x1, #0]
    str     x5, [x4, #8]
    ldr     x5, [sp, #464]
    str     x5, [x4, #16]
    ldr     x5, [sp, #472]
    str     x5, [x4, #24]
    ldr     x5, [sp, #80]
    str     x5, [x4, #32]
    ldr     x1, [sp, #40]
    ldr     x5, [x1, #0]
    str     x5, [x4, #40]
    mov     x5, #0
    str     x5, [x4, #48]
    str     x5, [x4, #56]
    str     x5, [x4, #64]
    str     x5, [x4, #72]
    str     x5, [x4, #80]
    str     x5, [x4, #88]

/* Write MESSAGE and zero the final word before copying. */
842:
    ldr     x1, [sp, #32]
    ldr     x5, [sp, #496]
    str     x5, [x1, #16]
    ldr     x4, [sp, #480]
    ldr     x6, [sp, #488]
    str     x6, [x4, #0]
    mov     x5, #16
    str     x5, [x4, #8]
    ldr     x5, [sp, #104]
    str     x5, [x4, #16]
    ldr     x5, [sp, #48]
    str     x5, [x4, #24]
    ldr     x5, [sp, #472]
    str     x5, [x4, #32]
    ldr     x5, [sp, #80]
    str     x5, [x4, #40]
    ldr     x5, [sp, #128]
    str     x5, [x4, #48]
    add     x6, x6, x4
    mov     x5, #0
    sub     x6, x6, #8
    str     x5, [x6, #0]
    mov     x5, x4
    add     x5, x5, #56
    add     x4, sp, #208
    ldr     x6, [sp, #128]

/* Copy the topic into the action. */
843:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    843b

/* Return success. */
844:
    mov     x0, #0

/* Report capacity failure without modifying state. */
845:
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #624
    UNWIND_FREE 624
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_rpc_msg
.endm
.p2align 4
.space 1312

/* Keep the reviewed code after the larger IHAVE request setup in place. */
.p2align 4
.space 80


.p2align 4
.space 224

.macro EMIT_RPC_PARTIAL
/* libp2p_rpc_partial(state, request, actions, retained) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_partial
    stp     x29, x30, [sp, #-496]!
    UNWIND_SAVE_FPLR_X 496
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    str     x3, [sp, #40]
    ldr     x4, [x0, #1216]
    cmp     x4, #0
    b.eq    841f
    ldr     x5, [x1, #0]
    ldr     x4, [x0, #1328]
    add     x4, x4, x0
    mov     x6, x5
    mov     x7, #184
    mul     x6, x6, x7
    add     x4, x4, x6
    ldr     x7, [x4, #72]
    and     x7, x7, #64
    cmp     x7, #0
    b.eq    841f
    ldr     x6, [x4, #0]
    lsl     x6, x6, #32
    orr     x6, x6, x5
    str     x6, [sp, #48]
    ldr     x4, [x1, #8]
    str     x4, [sp, #56]
    ldr     x5, [x1, #16]
    str     x5, [sp, #64]
    mov     x6, #0
    str     x6, [sp, #72]
    str     x6, [sp, #80]
    str     x6, [sp, #88]
    str     x6, [sp, #96]
    str     x6, [sp, #104]
    str     x6, [sp, #112]
    str     x6, [sp, #120]
    str     x6, [sp, #128]
    str     x6, [sp, #136]

/* Read one protobuf field from the unconsumed slice. */
830:
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #56]
    add     x0, x0, x4
    and     x0, x0, #-8
    and     x4, x4, #7
    str     x4, [sp, #144]
    ldr     x5, [sp, #64]
    str     x5, [sp, #152]
    add     x1, sp, #144
    bl      libp2p_pb_next
    ldr     x4, [sp, #144]
    cmp     x4, #0
    b.eq    834f
    cmp     x4, #1
    b.ne    841f
    ldr     x4, [sp, #56]
    ldr     x5, [sp, #64]
    ldr     x6, [sp, #184]
    sub     x5, x5, x6
    str     x5, [sp, #64]
    add     x6, x6, x4
    str     x6, [sp, #56]
    ldr     x5, [sp, #160]
    cmp     x5, #2
    b.ne    830b
    ldr     x5, [sp, #152]
    ldr     x6, [sp, #168]
    add     x4, x4, x6
    ldr     x7, [sp, #176]
    cmp     x5, #1
    b.eq    831f
    cmp     x5, #2
    b.eq    832f
    cmp     x5, #3
    b.eq    833f
    cmp     x5, #4
    b.ne    830b
    str     x4, [sp, #104]
    str     x7, [sp, #112]
    b       830b

/* Retain the last topic. */
831:
    str     x4, [sp, #120]
    str     x7, [sp, #128]
    b       830b

/* Retain the last group. */
832:
    str     x4, [sp, #72]
    str     x7, [sp, #80]
    b       830b

/* Retain the last message. */
833:
    str     x4, [sp, #88]
    str     x7, [sp, #96]
    b       830b

/* Require a group field and a topic of 1 to 256 bytes. */
834:
    ldr     x5, [sp, #72]
    cmp     x5, #0
    b.eq    841f
    ldr     x6, [sp, #128]
    cmp     x6, #0
    b.eq    841f
    cmp     x6, #257
    b.hs    841f
    ldr     x4, [sp, #16]
    ldr     x5, [sp, #120]
    add     x4, x4, x5
    add     x5, sp, #208
    str     x6, [sp, #192]

/* Copy the topic into the aligned lookup key. */
835:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    835b
    add     x0, sp, #208
    add     x1, sp, #192
    add     x2, sp, #200
    bl      libp2p_hash
    ldr     x0, [sp, #16]
    add     x1, sp, #192
    add     x2, sp, #464
    bl      libp2p_topic_find
    ldr     x4, [sp, #464]
    cmn     x4, #1
    b.eq    836f
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x5, [x1, #0]
    ldr     x6, [x0, #1352]
    mul     x5, x5, x6
    add     x5, x5, x4
    lsl     x5, x5, #6
    ldr     x6, [x0, #1360]
    add     x5, x5, x6
    add     x5, x5, x0
    ldr     x6, [x5, #0]
    lsr     x6, x6, #3
    and     x6, x6, #3
    str     x6, [sp, #136]
    mov     x7, #456
    mul     x4, x4, x7
    ldr     x5, [x0, #1344]
    add     x4, x4, x5
    add     x4, x4, x0
    ldr     x5, [x4, #8]
    and     x5, x5, #4
    cmp     x5, #0
    b.ne    837f

/* Ignore messages on topics without a local request. */
836:
    mov     x6, #0
    str     x6, [sp, #96]

/* Reserve the action only if metadata or a message remains. */
837:
    ldr     x4, [sp, #112]
    ldr     x5, [sp, #96]
    orr     x4, x4, x5
    cmp     x4, #0
    b.eq    841f
    ldr     x0, [sp, #32]
    ldr     x4, [x0, #8]
    ldr     x5, [x0, #16]
    add     x4, x4, x5
    add     x4, x4, x0
    str     x4, [sp, #488]
    ldr     x4, [sp, #128]
    add     x4, x4, #95
    and     x4, x4, #-8
    str     x4, [sp, #472]
    mov     x6, #20
    str     x6, [sp, #480]
    add     x1, sp, #472
    bl      libp2p_action
    cmp     x0, #0
    b.ne    843f
    ldr     x4, [sp, #488]
    ldr     x6, [sp, #48]
    str     x6, [x4, #16]
    ldr     x6, [sp, #136]
    str     x6, [x4, #24]
    ldr     x6, [sp, #128]
    str     x6, [x4, #32]
    ldr     x6, [sp, #72]
    str     x6, [x4, #40]
    ldr     x6, [sp, #80]
    str     x6, [x4, #48]
    ldr     x6, [sp, #112]
    str     x6, [x4, #64]
    cmp     x6, #0
    b.eq    838f
    ldr     x7, [sp, #104]
    str     x7, [x4, #56]

/* A zero length leaves the metadata offset cleared. */
838:
    ldr     x6, [sp, #96]
    str     x6, [x4, #80]
    cmp     x6, #0
    b.eq    839f
    ldr     x7, [sp, #88]
    str     x7, [x4, #72]

/* A zero length leaves the message offset cleared. */
839:
    mov     x5, x4
    add     x5, x5, #88
    add     x4, sp, #208
    ldr     x6, [sp, #128]

/* Append the exact topic bytes to the record. */
840:
    ldrb    w7, [x4, #0]
    strb    w7, [x5, #0]
    add     x4, x4, #1
    add     x5, x5, #1
    sub     x6, x6, #1
    cmp     x6, #0
    b.ne    840b
    mov     x6, #1
    b       842f

/* No action refers to the RPC. */
841:
    mov     x6, #0

/* Publish the retention decision and return success. */
842:
    ldr     x3, [sp, #40]
    str     x6, [x3, #0]
    mov     x0, #0

/* A failed reservation returns its status without publishing output. */
843:
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #496
    UNWIND_RESTORE_FPLR_X 496
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_rpc_partial
.endm

.p2align 4
.space 1040

/*
 * libp2p_backoff_secs(ms, seconds): two aligned little-endian u64 words.
 * High-half reciprocal multiply gives floor((ms >> 3) / 125).
 * Increment when 1000 times the quotient differs from ms.
 */
LOCAL_FUNCTION libp2p_backoff_secs
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    lsr     x2, x3, #3
    movz    x4, #0xf7cf
    movk    x4, #0xe353, lsl #16
    movk    x4, #0x9ba5, lsl #32
    movk    x4, #0x20c4, lsl #48
    umulh   x2, x2, x4
    lsr     x2, x2, #4
    mov     x4, #1000
    mul     x4, x2, x4
    cmp     x4, x3
    cinc    x2, x2, ne
    str     x2, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_backoff_secs

/* libp2p_prune_to(state, request) -> status.
 * Read the peer and topic indices, current time and backoff in milliseconds.
 * Keep both converted seconds and the PRUNE record on our private stack. */
.macro PRUNE_TO
    stp     x0, x1, [sp, #96]
    ldr     x9, [x28, #SC_NOW]
    stp     x9, x2, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_prune_to
.endm
LOCAL_FUNCTION libp2p_prune_to
    stp     x29, x30, [sp, #-112]!
    UNWIND_SAVE_FPLR_X 112
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x2, [x1]
    ldr     x3, [x1, #8]
    ldr     x4, [x1, #16]
    ldr     x5, [x0, #ST_TOPIC_COUNT]
    madd    x5, x2, x5, x3
    ldr     x6, [x0, #ST_PT_OFF]
    mov     x7, #64
    madd    x5, x5, x7, x6
    add     x5, x0, x5
    ldr     x6, [x0, #ST_PEER_OFF]
    mov     x7, #P_SIZE
    madd    x6, x2, x7, x6
    ldr     x7, [x0, #ST_TOPIC_OFF]
    mov     x8, #T_SIZE
    madd    x7, x3, x8, x7
    ldr     x8, [x1, #24]
    ldr     x2, [x5, #PT_BACKOFF]
    add     x4, x4, x8
    cmp     x2, x4
    csel    x2, x2, x4, hi
    str     x2, [x5, #PT_BACKOFF]
    str     x6, [sp, #72]
    str     x7, [sp, #80]
    str     x8, [sp, #24]
    add     x0, sp, #24
    add     x1, sp, #96
    bl      libp2p_backoff_secs
    ldr     x0, [sp, #16]
    add     x1, sp, #32
    bl      libp2p_gs_send_prune
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #112
    UNWIND_RESTORE_FPLR_X 112
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_prune_to
.p2align 4
.space 112

/* Prepare the mesh request in 64 bytes of private frame storage. */
.macro JOIN_MESH
    stp     x0, x1, [sp, #96]
    ldr     x9, [x28, #SC_NOW]
    str     x9, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_mesh_add
.endm

/*
 * libp2p_ctl_graft(peer index, p, n): a GRAFT. Ignored for a topic we do not
 * subscribe to or a peer already in the mesh. Within a backoff it costs a
 * behaviour penalty (two within graft_flood of the PRUNE) and gets PRUNE;
 * a negative score, or a full mesh and an inbound peer, also get PRUNE.
 * Otherwise the peer joins the mesh.
 * x19 peer index, x20 topic, x21 topic index, x22 entry, x23 now.
 */
LOCAL_FUNCTION libp2p_ctl_graft
    ENTER   368
    mov     x19, x0
    mov     x20, x1
    and     x3, x20, #7
    and     x0, x20, #-8
    add     x1, sp, #96
    stp     x3, x2, [x1]
    mov     x4, #1
    str     x4, [x1, #16]
    bl      libp2p_field_bytes
    ldp     x0, x1, [sp, #96]
    cbz     x0, 9f
    add     x0, x20, x0
    FIND_TOPIC 176
    cbz     x0, 9f
    mov     x20, x0
    ldr     x9, [x20, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.eq    9f
    TOPIC_IDX 128
    mov     x21, x0
    mov     x0, x19
    mov     x1, x21
    PEER_TOPIC_AT 144
    mov     x22, x0
    ldr     x9, [x22, #PT_FLAGS]
    tst     x9, #PTF_MESH
    b.ne    9f
    ldr     x23, [x28, #SC_NOW]
    ldr     x9, [x22, #PT_BACKOFF]
    cmp     x23, x9
    b.hs    2f
    mov     x0, x19                         /* within the backoff */
    PEER_AT 96
    mov     x24, x0
    add     x0, x0, #P_BEHAVIOUR
    adr     x1, .Llibp2p_penalty_one
    bl      libp2p_behaviour_penalty
    ldr     x9, [x22, #PT_BACKOFF]
    CFG     x10, LIBP2P_CFG_PRUNE_BACKOFF_MS
    sub     x9, x9, x10
    CFG     x10, LIBP2P_CFG_GRAFT_FLOOD_MS
    add     x9, x9, x10
    cmp     x23, x9
    b.hs    8f
    mov     x0, x24
    add     x0, x0, #P_BEHAVIOUR
    adr     x1, .Llibp2p_penalty_one
    bl      libp2p_behaviour_penalty
    b       8f
2:  mov     x0, x19
    PEER_AT 96
    mov     x24, x0
    mov     x1, x0
    mov     x0, x27
    add     x2, x28, #SC_NOW
    add     x3, sp, #96
    bl      libp2p_score
    ldr     d0, [sp, #96]
    fcmp    d0, #0.0
    b.mi    8f
    ldr     x9, [x20, #T_MESH]
    CFG     x10, LIBP2P_CFG_D_HIGH
    cmp     x9, x10
    b.lo    3f
    ldr     x9, [x24, #P_FLAGS]
    tst     x9, #PF_OUTBOUND
    b.eq    8f
3:  mov     x0, x19
    mov     x1, x21
    JOIN_MESH
    b       9f
8:  mov     x0, x19
    mov     x1, x21
    CFG     x2, LIBP2P_CFG_PRUNE_BACKOFF_MS
    PRUNE_TO
9:  LEAVE   368
END_FUNCTION libp2p_ctl_graft

/* libp2p_ctl_prune(input, request, topics, cells) -> status.
 * Decode the last name and backoff, then compare occupied topic names.
 * The request holds byte offset, length, topic count, default, now and scoring.
 * The peer's cells are in the same order as the topic records. */
.macro EMIT_CTL_PRUNE
LOCAL_FUNCTION libp2p_ctl_prune
    stp     x29, x30, [sp, #-128]!
    UNWIND_SAVE_FPLR_X 128
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x1, [sp, #16]
    str     x2, [sp, #24]
    str     x3, [sp, #32]
    ldr     x4, [x1]
    add     x4, x0, x4
    str     x4, [sp, #40]
    ldr     x5, [x1, #8]
    str     x5, [sp, #48]
    str     xzr, [sp, #56]
    mov     x6, #-1
    str     x6, [sp, #64]
    ldr     x6, [x1, #24]
    str     x6, [sp, #72]
1:  ldr     x4, [sp, #40]
    ldr     x5, [sp, #48]
    and     x0, x4, #-8
    and     x6, x4, #7
    str     x6, [sp, #80]
    str     x5, [sp, #88]
    add     x1, sp, #80
    bl      libp2p_pb_next
    ldr     x4, [sp, #80]
    cmp     x4, #1
    b.ne    4f
    ldr     x4, [sp, #40]
    ldr     x5, [sp, #48]
    ldr     x6, [sp, #120]
    add     x7, x4, x6
    str     x7, [sp, #40]
    sub     x5, x5, x6
    str     x5, [sp, #48]
    ldr     x5, [sp, #88]
    ldr     x6, [sp, #96]
    ldr     x7, [sp, #104]
    cmp     x5, #1
    b.ne    2f
    cmp     x6, #2
    b.ne    1b
    add     x7, x4, x7
    str     x7, [sp, #56]
    ldr     x7, [sp, #112]
    str     x7, [sp, #64]
    b       1b
2:  cmp     x5, #3
    b.ne    1b
    cbnz    x6, 1b
    mov     x8, #1350
    lsl     x8, x8, #6
    cmp     x7, x8
    b.lo    3f
    mov     x7, x8
3:  mov     x8, #1000
    mul     x7, x7, x8
    str     x7, [sp, #72]
    b       1b
4:  ldr     x4, [sp, #64]
    cmp     x4, #257
    b.hs    9f
    ldr     x5, [sp, #56]
    ldr     x6, [sp, #16]
    ldr     x6, [x6, #16]
    ldr     x1, [sp, #24]
    ldr     x0, [sp, #32]
5:  cbz     x6, 9f
    ldr     x7, [x1, #T_USED]
    cbz     x7, 7f
    ldr     x7, [x1, #T_LEN]
    cmp     x7, x4
    b.ne    7f
    add     x2, x1, #T_NAME
    mov     x3, #0
6:  cmp     x3, x4
    b.eq    8f
    ldrb    w7, [x5, x3]
    ldrb    w8, [x2, x3]
    cmp     x7, x8
    b.ne    7f
    add     x3, x3, #1
    b       6b
7:  add     x0, x0, #64
    add     x1, x1, #T_SIZE
    sub     x6, x6, #1
    b       5b
8:  str     x0, [sp, #32]
    ldr     x4, [x0, #PT_FLAGS]
    and     x4, x4, #PTF_MESH
    cbz     x4, 81f
    ldr     x2, [sp, #16]
    add     x2, x2, #32
    add     x3, x2, #8
    bl      libp2p_mesh_remove
81: ldr     x0, [sp, #32]
    ldr     x1, [sp, #16]
    ldr     x1, [x1, #32]
    ldr     x2, [sp, #72]
    add     x1, x1, x2
    ldr     x2, [x0, #PT_BACKOFF]
    cmp     x2, x1
    b.hs    9f
    str     x1, [x0, #PT_BACKOFF]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #128
    UNWIND_RESTORE_FPLR_X 128
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_ctl_prune
.endm

.p2align 4
.space 432

/* Stage the packed ID and cache geometry in 88 bytes of caller stack. */
.macro FIND_CACHE off, metadata, lookup
    cmp     x1, #LIBP2P_MAX_MSG_ID
    b.hi    73f
    str     x1, [sp, #(\off + 40)]
    add     x2, sp, #(\off + 48)
    mov     x9, #0
71: cmp     x9, x1
    b.hs    72f
    ldrb    w10, [x0, x9]
    strb    w10, [x2, x9]
    add     x9, x9, #1
    b       71b
72: mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 8)
    add     x3, sp, #(\off + 16)
    add     x4, sp, #(\off + 24)
    bl      \metadata
    add     x0, sp, #(\off + 48)
    add     x1, sp, #(\off + 40)
    add     x2, sp, #(\off + 32)
    bl      libp2p_hash
    ldr     x9, [sp, #(\off + 32)]
    ldr     x10, [sp, #(\off + 8)]
    udiv    x11, x9, x10
    msub    x9, x11, x10, x9
    str     x9, [sp, #(\off + 32)]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 80)
    bl      \lookup
    ldr     x0, [sp, #(\off + 80)]
    cbz     x0, 74f
    add     x0, x27, x0
    b       74f
73: mov     x0, #0
74:
.endm

/*
 * libp2p_ctl_ihave(peer index, p, n): an IHAVE. Heard only from a peer at or
 * above gossip_threshold, at most max_ihave_messages times and
 * max_ihave_length IDs in a heartbeat, for a topic we subscribe to. The IDs
 * not seen go back as one IWANT, and one of them, at random, becomes a
 * promise.
 * x19 peer index, x20 p, x21 end, x22 peer, x23 list, x24 count, x25 room.
 */
.macro EMIT_CTL_IHAVE
LOCAL_FUNCTION libp2p_ctl_ihave
    ENTER   400
    mov     x19, x0
    mov     x20, x1
    add     x21, x1, x2
    mov     x0, x19
    PEER_AT (96 + 16)
    mov     x22, x0
    mov     x1, x0
    mov     x0, x27
    add     x2, x28, #SC_NOW
    add     x3, sp, #112
    bl      libp2p_score
    ldr     d0, [sp, #112]
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)]
    fcmp    d0, d1
    b.mi    9f
    ldr     x9, [x22, #P_IHAVE_COUNT]
    add     x9, x9, #1
    str     x9, [x22, #P_IHAVE_COUNT]
    CFG     x10, LIBP2P_CFG_MAX_IHAVE_MESSAGES
    cmp     x9, x10
    b.hi    9f
    CFG     x25, LIBP2P_CFG_MAX_IHAVE_LENGTH
    ldr     x9, [x22, #P_IHAVE_IDS]
    subs    x25, x25, x9
    b.ls    9f
    sub     x2, x21, x20
    and     x3, x20, #7
    and     x0, x20, #-8
    add     x1, sp, #96
    stp     x3, x2, [x1]
    mov     x4, #1
    str     x4, [x1, #16]
    bl      libp2p_field_bytes
    ldp     x0, x1, [sp, #96]
    cbz     x0, 9f
    add     x0, x20, x0
    FIND_TOPIC 160
    cbz     x0, 9f
    mov     x26, x0
    ldr     x9, [x26, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.eq    9f
    SCR     x23, SC_IDS
    mov     x24, #0
1:  cmp     x24, x25
    b.hs    3f
    MOV64   x9, (SC_IDS_SIZE / 16)
    cmp     x24, x9
    b.hs    3f
    mov     x0, x20
    mov     x1, x21
    PB_NEXT 448, x20
    cmp     x0, #1
    b.ne    3f
    mov     x20, x5
    cmp     x1, #2
    b.ne    1b
    cmp     x2, #2
    b.ne    1b
    cbz     x4, 1b
    cmp     x4, #LIBP2P_MAX_MSG_ID
    b.hi    1b
    stp     x3, x4, [sp, #96]
    mov     x0, x3
    mov     x1, x4
    FIND_CACHE 160, libp2p_seen_args, libp2p_seen_find
    ldp     x3, x4, [sp, #96]
    cbnz    x0, 1b
    add     x9, x23, x24, lsl #4
    stp     x3, x4, [x9]
    add     x24, x24, #1
    b       1b
3:  cbz     x24, 9f
    ldr     x9, [x22, #P_IHAVE_IDS]
    add     x9, x9, x24
    str     x9, [x22, #P_IHAVE_IDS]
    mov     x0, x22
    mov     x1, x26
    mov     x2, x23
    mov     x3, x24
    SEND_IDS 2, SC_LIST
    str     x24, [sp, #96]
    add     x1, sp, #96
    add     x0, x27, #ST_DRBG_KEY
    bl      libp2p_random_below
    ldr     x0, [sp, #96]
    add     x9, x23, x0, lsl #4
    ldp     x1, x2, [x9]
    /* Copy only the validated ID from the borrowed protobuf slice. */
    ldr     x9, [x28, #SC_NOW]
    stp     x19, x9, [sp, #96]
    str     x2, [sp, #112]
    stp     xzr, xzr, [sp, #120]
    stp     xzr, xzr, [sp, #136]
    CFG     x9, LIBP2P_CFG_IWANT_FOLLOWUP_MS
    str     x9, [sp, #152]
    add     x0, sp, #120
4:  ldrb    w9, [x1], #1
    strb    w9, [x0], #1
    subs    x2, x2, #1
    b.ne    4b
    add     x0, sp, #96
    TABLE   x1, ST_PROMISE_OFF
    bl      libp2p_promise_add
9:  LEAVE   400
END_FUNCTION libp2p_ctl_ihave
.endm

.p2align 4
.space 832

/*
 * libp2p_ctl_iwant(peer index, p, n): an IWANT from a peer at or above
 * gossip_threshold: each message still in the cache goes to it, at most
 * retransmission times, unless the peer sent IDONTWANT for it.
 * x19 peer index, x20 p, x21 end, x22 peer.
 */
.macro EMIT_CTL_IWANT
LOCAL_FUNCTION libp2p_ctl_iwant
    ENTER   144
    mov     x19, x0
    mov     x20, x1
    add     x21, x1, x2
    mov     x0, x19
    PEER_AT 96
    mov     x22, x0
    mov     x1, x0
    mov     x0, x27
    add     x2, x28, #SC_NOW
    add     x3, sp, #96
    bl      libp2p_score
    ldr     d0, [sp, #96]
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)]
    fcmp    d0, d1
    b.mi    9f
1:  mov     x0, x20
    mov     x1, x21
    PB_NEXT 192, x20
    cmp     x0, #1
    b.ne    9f
    mov     x20, x5
    cmp     x1, #1
    b.ne    1b
    cmp     x2, #2
    b.ne    1b
    mov     x0, x3
    mov     x1, x4
    FIND_CACHE 96, libp2p_mc_args, libp2p_mc_find
    cbz     x0, 1b
    mov     x23, x0
    mov     x0, x19
    add     x1, x23, #MC_ID
    ldr     x2, [x23, #MC_ID_LEN]
    stp     x0, x2, [sp, #96]
    mov     x0, x27
    add     x2, sp, #96
    bl      libp2p_dontwant
    ldr     x0, [sp, #96]
    cbnz    x0, 1b
    ldr     x9, [x27, #(ST_CONFIG + LIBP2P_CFG_RETRANSMISSION)]
    stp     x19, x9, [sp, #96]
    mov     x0, x23
    add     x1, sp, #96
    add     x2, sp, #112
    bl      libp2p_mc_sent
    ldr     x9, [sp, #112]
    cbz     x9, 1b
    ldr     x0, [x23, #MC_TOPIC]
    TOPIC_AT 96
    sub     x3, x0, x27
    sub     x2, x22, x27
    ldr     x4, [x23, #MC_DATA_LEN]
    ldr     x5, [x23, #MC_DATA]
    stp     x2, x3, [sp, #136]
    stp     x4, x5, [sp, #152]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gs_send_msg
    b       1b
9:  LEAVE   144
END_FUNCTION libp2p_ctl_iwant
.endm
.p2align 4
.space 32


.p2align 4
.space 528

/* ---------------------------------------------------------------- Mesh */

/* libp2p_mesh_add(state, request) -> status.
 * The 64-byte record starts with peer index, topic index and current time.
 * Publish both slot offsets in the same record and call GRAFT. */
LOCAL_FUNCTION libp2p_mesh_add
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x2, [x1]
    ldr     x3, [x1, #8]
    ldr     x4, [x1, #16]
    ldr     x5, [x0, #ST_TOPIC_COUNT]
    madd    x5, x2, x5, x3
    ldr     x6, [x0, #ST_PT_OFF]
    mov     x7, #64
    madd    x5, x5, x7, x6
    add     x5, x0, x5
    ldr     x6, [x0, #ST_PEER_OFF]
    mov     x7, #P_SIZE
    madd    x6, x2, x7, x6
    ldr     x7, [x0, #ST_TOPIC_OFF]
    mov     x8, #T_SIZE
    madd    x7, x3, x8, x7
    add     x8, x0, x7
    ldr     x2, [x5, #PT_FLAGS]
    orr     x2, x2, #PTF_MESH
    ldr     x3, [x8, #T_MESH]
    add     x3, x3, #1
    str     x2, [x5, #PT_FLAGS]
    str     x4, [x5, #PT_GRAFT_TIME]
    str     x3, [x8, #T_MESH]
    str     x6, [x1, #40]
    str     x7, [x1, #48]
    bl      libp2p_gs_send_graft
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mesh_add
.p2align 4
.space 128

/* libp2p_mesh_remove(cell, topic, now, scoring) -> status.
 * Charge the penalty before clearing membership and decrementing the count. */
LOCAL_FUNCTION libp2p_mesh_remove
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    bl      libp2p_score_mesh_leave
    ldp     x2, x3, [sp, #16]
    ldr     x4, [x2, #PT_FLAGS]
    and     x4, x4, #~PTF_MESH
    str     x4, [x2, #PT_FLAGS]
    ldr     x4, [x3, #T_MESH]
    sub     x4, x4, #1
    str     x4, [x3, #T_MESH]
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mesh_remove
.p2align 4
.space 128

/* libp2p_candidates(peers, column, transfer, list) -> status 0.
 * Scan the peer records and one topic column in peer order. Comparing
 * the integer keys rejects only a strictly lower, ordered score. */
.set CAND_BACKOFF, 0x100
.set CAND_OUTBOUND, 0x200               /* need: outbound peers only */
.macro EMIT_CANDIDATES
LOCAL_FUNCTION libp2p_candidates
    UNWIND_END_PROLOGUE
    mov     x4, #0
    mov     x5, #0
1:  ldr     x6, [x2]
    cmp     x4, x6
    b.hs    9f
    ldr     w6, [x0, #P_STATE]
    cmp     x6, #PS_CONNECTED
    b.ne    2f
    ldr     x6, [x0, #P_FLAGS]
    and     x7, x6, #PF_GOSSIP
    cbz     x7, 2f
    ldr     x7, [x0, #P_GS_OUT]
    mov     x9, #-1
    cmp     x7, x9
    b.eq    2f
    ldr     x7, [x2, #16]
    and     x7, x7, #CAND_OUTBOUND
    cbz     x7, 3f
    and     x6, x6, #PF_OUTBOUND
    cbz     x6, 2f
3:  ldr     x6, [x1, #PT_FLAGS]
    ldr     x7, [x2, #16]
    orr     x7, x7, #PTF_SUBSCRIBED
    and     x7, x7, #0xff
    and     x9, x6, x7
    cmp     x9, x7
    b.ne    2f
    ldr     x7, [x2, #24]
    and     x9, x7, #0xff
    and     x9, x6, x9
    cbnz    x9, 2f
    and     x7, x7, #CAND_BACKOFF
    cbz     x7, 4f
    ldr     x6, [x1, #PT_BACKOFF]
    ldr     x7, [x2, #40]
    cmp     x7, x6
    b.lo    2f
4:  ldr     x6, [x0, #P_SCORE]
    mov     x9, #0x8000000000000000
    cmp     x6, x9
    b.lo    11f
    mov     x9, #0xfff0000000000000
    cmp     x9, x6
    b.lo    12f
    sub     x6, xzr, x6
    b       13f
11: mov     x9, #0x7ff0000000000000
    cmp     x9, x6
    b.lo    12f
    mov     x9, #0x8000000000000000
    add     x6, x6, x9
    b       13f
12: mov     x6, #-1
13:
    ldr     x7, [x2, #32]
    mov     x9, #0x8000000000000000
    cmp     x7, x9
    b.lo    21f
    mov     x9, #0xfff0000000000000
    cmp     x9, x7
    b.lo    22f
    sub     x7, xzr, x7
    b       23f
21: mov     x9, #0x7ff0000000000000
    cmp     x9, x7
    b.lo    22f
    mov     x9, #0x8000000000000000
    add     x7, x7, x9
    b       23f
22: mov     x7, #0
23:
    cmp     x6, x7
    b.lo    2f
    str     w4, [x3, x5, lsl #2]
    add     x5, x5, #1
2:  add     x4, x4, #1
    add     x0, x0, #P_SIZE
    ldr     x6, [x2, #8]
    add     x1, x1, x6
    b       1b
9:  str     x5, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_candidates
.endm
.p2align 4
.space 336

/* libp2p_shuffle(list, range, drbg) -> status.
 * The range holds the first u32 index and count. Keep the list pointer
 * aligned even when the protected prefix contains an odd number of peers. */
LOCAL_FUNCTION libp2p_shuffle
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #32
    UNWIND_ALLOC 32
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    ldr     x4, [x1, #8]
    add     x3, x0, x3, lsl #2
    str     x2, [sp, #8]
    str     x3, [sp, #16]
1:  cmp     x4, #1
    b.ls    9f
    str     x4, [sp]
    sub     x4, x4, #1
    str     x4, [sp, #24]
    ldr     x0, [sp, #8]
    mov     x1, sp
    bl      libp2p_random_below
    ldr     x2, [sp]
    ldr     x3, [sp, #16]
    ldr     x4, [sp, #24]
    ldr     w5, [x3, x2, lsl #2]
    ldr     w6, [x3, x4, lsl #2]
    str     w6, [x3, x2, lsl #2]
    str     w5, [x3, x4, lsl #2]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #32
    UNWIND_FREE 32
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shuffle

/* ---------------------------------------------------------------- Application events */

/* libp2p_on_subscribe(event): SUBSCRIBE: libp2p_subscribe, the partial flags kept. */
LOCAL_FUNCTION libp2p_on_subscribe
    ENTER   0
    add     x0, x0, #LIBP2P_EV_TOPIC
    ldr     x1, [x0, #(LIBP2P_EV_TOPIC_LEN - LIBP2P_EV_TOPIC)]
    mov     x2, #NONE
    bl      libp2p_subscribe
    LEAVE   0
END_FUNCTION libp2p_on_subscribe

/* libp2p_on_partial_subscribe(event): PARTIAL_SUBSCRIBE: libp2p_subscribe with its flags. */
LOCAL_FUNCTION libp2p_on_partial_subscribe
    ENTER   0
    mov     x9, x0
    add     x0, x9, #LIBP2P_EV_PS_TOPIC
    ldr     x1, [x9, #LIBP2P_EV_PS_TOPIC_LEN]
    ldr     x2, [x9, #LIBP2P_EV_PS_FLAGS]
    bl      libp2p_subscribe
    LEAVE   0
END_FUNCTION libp2p_on_partial_subscribe

/*
 * libp2p_subscribe(name, n, flags): we join a topic. flags (LIBP2P_PARTIAL_*,
 * REQUESTS implying SUPPORTS) become our partial flags of it, or NONE keeps
 * them. A topic we subscribe to already: when its flags change, every
 * gossipsub peer hears the new SubOpts. Else our fanout peers of it, then
 * other subscribed peers at random, fill the mesh up to D (score 0 or
 * more, outside backoff), each with GRAFT; every gossipsub peer hears of it.
 * x19 topic, x20 topic index, x21 mesh count, x22 list, x23 count, x24 i,
 * x25 flags.
 */
.macro EMIT_SUBSCRIBE
LOCAL_FUNCTION libp2p_subscribe
    ENTER   0, 608
    mov     x25, x2
    GET_TOPIC 144
    cbz     x0, 9f
    mov     x19, x0
    ldr     x9, [x19, #T_FLAGS]
    cmn     x25, #1
    b.eq    11f
    tst     x25, #LIBP2P_PARTIAL_REQUESTS
    b.eq    10f
    orr     x25, x25, #LIBP2P_PARTIAL_SUPPORTS
10: mov     x10, #(TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL)
    bic     x11, x9, x10
    orr     x11, x11, x25, lsl #2
    str     x11, [x19, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.eq    12f
    cmp     x11, x9
    b.eq    9f
    b       5f
11: tst     x9, #TF_SUBSCRIBED
    b.ne    9f
12: ldr     x9, [x19, #T_FLAGS]
    orr     x9, x9, #TF_SUBSCRIBED
    str     x9, [x19, #T_FLAGS]
    mov     x0, x19
    TOPIC_IDX 96
    mov     x20, x0
    bl      libp2p_score_all
    mov     x21, #0
    fmov    d0, xzr                         /* fanout peers first */
    mov     x0, x20
    mov     x1, #PTF_FANOUT
    mov     x2, #CAND_BACKOFF
    CANDIDATES 96
    mov     x23, x0
    SCR     x22, SC_LIST
    mov     x24, #0
1:  cmp     x24, x23
    b.hs    3f
    ldr     w0, [x22, x24, lsl #2]
    mov     x1, x20
    PEER_TOPIC_AT 112
    ldr     x9, [x0, #PT_FLAGS]
    and     x9, x9, #~PTF_FANOUT
    str     x9, [x0, #PT_FLAGS]
    ldr     x9, [x19, #T_FANOUT]
    sub     x9, x9, #1
    str     x9, [x19, #T_FANOUT]
    CFG     x9, LIBP2P_CFG_D
    cmp     x21, x9
    b.hs    2f
    ldr     w0, [x22, x24, lsl #2]
    mov     x1, x20
    JOIN_MESH
    add     x21, x21, #1
2:  add     x24, x24, #1
    b       1b
3:  sub     x9, x19, x27
    stp     x20, x9, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_fanout_clear_topic
    CFG     x9, LIBP2P_CFG_D
    cmp     x21, x9
    b.hs    5f
    fmov    d0, xzr
    mov     x0, x20
    mov     x1, #0
    mov     x2, #(PTF_MESH | CAND_BACKOFF)
    CANDIDATES 96
    mov     x23, x0
    mov     x0, x22
    mov     x1, x23
    stp     xzr, x1, [sp, #96]
    add     x1, sp, #96
    add     x2, x27, #ST_DRBG_KEY
    bl      libp2p_shuffle
    mov     x24, #0
4:  cmp     x24, x23
    b.hs    5f
    CFG     x9, LIBP2P_CFG_D
    cmp     x21, x9
    b.hs    5f
    ldr     w0, [x22, x24, lsl #2]
    mov     x1, x20
    JOIN_MESH
    add     x21, x21, #1
    add     x24, x24, #1
    b       4b
5:  mov     x0, x19
    mov     x1, #1
    GS_ANNOUNCE
9:  LEAVE   0, 608
END_FUNCTION libp2p_subscribe
.endm
.p2align 4
.space 496

/* Clear each selected fanout flag and decrement the topic's count. */
LOCAL_FUNCTION libp2p_fanout_clear_topic
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 80
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 80
    UNWIND_END_PROLOGUE
    mov     x19, x0
    ldp     x22, x20, [x1]
    add     x20, x19, x20
    mov     x21, #0
1:  ldr     x9, [x19, #ST_PEER_COUNT]
    cmp     x21, x9
    b.hs    9f
    stp     x21, x22, [sp, #48]
    mov     x0, x19
    add     x1, sp, #48
    add     x2, sp, #64
    bl      libp2p_pt
    ldr     x9, [sp, #64]
    add     x0, x19, x9
    ldr     x9, [x0, #PT_FLAGS]
    tst     x9, #PTF_FANOUT
    b.eq    2f
    and     x9, x9, #~PTF_FANOUT
    str     x9, [x0, #PT_FLAGS]
    ldr     x9, [x20, #T_FANOUT]
    sub     x9, x9, #1
    str     x9, [x20, #T_FANOUT]
2:  add     x21, x21, #1
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_clear_topic

/* libp2p_on_unsubscribe(event, state, now) -> status.
 * The checked event contains a length and inline name. Walk the matching
 * column in peer order. The PRUNE and announcement requests share the
 * final three words of the announcement record. */
.macro EMIT_ON_UNSUBSCRIBE
LOCAL_FUNCTION libp2p_on_unsubscribe
    stp     x29, x30, [sp, #-128]!
    UNWIND_SAVE_FPLR_X 128
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x1, [sp, #16]
    str     x2, [sp, #112]
    ldr     x4, [x0, #LIBP2P_EV_TOPIC_LEN]
    add     x5, x0, #LIBP2P_EV_TOPIC
    ldr     x6, [x1, #ST_TOPIC_COUNT]
    ldr     x7, [x1, #ST_TOPIC_OFF]
    add     x1, x1, x7
    mov     x0, #0
5:  cbz     x6, 9f
    ldr     x7, [x1, #T_USED]
    cbz     x7, 7f
    ldr     x7, [x1, #T_LEN]
    cmp     x7, x4
    b.ne    7f
    add     x2, x1, #T_NAME
    mov     x3, #0
6:  cmp     x3, x4
    b.eq    8f
    ldrb    w7, [x5, x3]
    ldrb    w8, [x2, x3]
    cmp     x7, x8
    b.ne    7f
    add     x3, x3, #1
    b       6b
7:  add     x0, x0, #1
    add     x1, x1, #T_SIZE
    sub     x6, x6, #1
    b       5b
8:  ldr     x7, [x1, #T_FLAGS]
    and     x8, x7, #TF_SUBSCRIBED
    cbz     x8, 9f
    and     x7, x7, #~TF_SUBSCRIBED
    and     x7, x7, #~(TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL)
    str     x7, [x1, #T_FLAGS]
    str     x1, [sp, #24]
    str     x0, [sp, #88]
    ldr     x4, [sp, #16]
    sub     x5, x1, x4
    str     x5, [sp, #72]
    ldr     x5, [x4, #ST_PEER_OFF]
    str     x5, [sp, #56]
    ldr     x5, [x4, #ST_PEER_COUNT]
    str     x5, [sp, #64]
    ldr     x6, [x4, #ST_TOPIC_COUNT]
    lsl     x6, x6, #6
    str     x6, [sp, #40]
    ldr     x6, [x4, #ST_PT_OFF]
    add     x6, x4, x6
    lsl     x0, x0, #6
    add     x0, x6, x0
    ldr     x2, [sp, #112]
    ldr     x6, [x2]
    str     x6, [sp, #96]
    ldr     x6, [x4, #(ST_CONFIG + LIBP2P_CFG_UNSUB_BACKOFF_MS)]
    str     x6, [sp, #104]
    mov     x3, #0
1:  cbz     x5, 3f
    ldr     x6, [x0, #PT_FLAGS]
    and     x6, x6, #PTF_MESH
    cbz     x6, 2f
    str     x0, [sp, #32]
    str     x5, [sp, #48]
    str     x3, [sp, #80]
    ldr     x0, [sp, #16]
    add     x1, sp, #80
    bl      libp2p_prune_to
    ldr     x0, [sp, #32]
    ldr     x1, [sp, #24]
    add     x2, sp, #96
    ldr     x3, [sp, #16]
    add     x3, x3, #(ST_CONFIG + LIBP2P_CFG_SCORING)
    bl      libp2p_mesh_remove
    ldr     x0, [sp, #32]
    ldr     x5, [sp, #48]
    ldr     x3, [sp, #80]
2:  ldr     x6, [sp, #40]
    add     x0, x0, x6
    sub     x5, x5, #1
    add     x3, x3, #1
    b       1b
3:  str     xzr, [sp, #80]
    str     xzr, [sp, #88]
    str     xzr, [sp, #96]
    ldr     x0, [sp, #16]
    add     x1, sp, #56
    bl      libp2p_gs_announce
    ldr     x0, [sp, #24]
    ldr     x1, [x0, #T_FLAGS]
    ldr     x2, [x0, #T_PEERS]
    orr     x1, x1, x2
    ldr     x2, [x0, #T_MESH]
    orr     x1, x1, x2
    ldr     x2, [x0, #T_FANOUT]
    orr     x1, x1, x2
    cbnz    x1, 9f
    str     xzr, [x0, #T_USED]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #128
    UNWIND_RESTORE_FPLR_X 128
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_unsubscribe
.endm
.p2align 4
.space 128
.p2align 4
.space 48

/* Stage the ID before taking the mutable state borrow. The tail lookup
 * is needed only when the next insertion replaces a live payload. */
.macro CACHE_MESSAGE
    str     x1, [sp, #168]
    str     x2, [sp, #208]
    str     x3, [sp, #216]
    str     x4, [sp, #224]
    ldr     x9, [x27, #ST_HEARTBEATS]
    str     x9, [sp, #232]
    stp     xzr, xzr, [sp, #176]
    stp     xzr, xzr, [sp, #192]
    add     x2, sp, #176
    mov     x9, #0
    cbz     x1, 72f
71: ldrb    w10, [x0, x9]
    strb    w10, [x2, x9]
    add     x9, x9, #1
    cmp     x9, x1
    b.lo    71b
72: mov     x0, x2
    add     x1, sp, #168
    add     x2, sp, #112
    bl      libp2p_hash
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    add     x3, sp, #160
    add     x4, sp, #152
    bl      libp2p_mc_args
    ldr     x9, [sp, #104]
    ldr     x10, [x27, #ST_MC_HEAD]
    str     x10, [sp, #120]
    str     xzr, [sp, #128]
    stp     x9, x10, [sp, #136]
    ldr     x9, [x27, #ST_MC_USED]
    ldr     x11, [x27, #ST_MC_COUNT]
    cmp     x9, x11
    b.lo    73f
    mov     x0, x27
    add     x1, sp, #240
    bl      libp2p_mc_tail
    ldr     x9, [sp, #240]
    add     x9, x27, x9
    ldr     x9, [x9, #MC_DATA]
    str     x9, [sp, #128]
73: ldr     x9, [sp, #160]
    ldr     x10, [sp, #120]
    ldr     x11, [sp, #152]
    madd    x9, x10, x11, x9
    str     x9, [sp, #160]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_mc_put
.endm

/* Pack the index views and the checked ID before borrowing writable state.
 * The pending slot may reside in that same instance. */
.macro INSERT_SEEN
    str     x1, [sp, #152]
    str     x2, [sp, #208]
    str     x3, [sp, #200]
    ldr     x9, [x28, #SC_NOW]
    str     x9, [sp, #192]
    stp     xzr, xzr, [sp, #160]
    stp     xzr, xzr, [sp, #176]
    add     x2, sp, #160
    mov     x9, #0
    cbz     x1, 72f
71: ldrb    w10, [x0, x9]
    strb    w10, [x2, x9]
    add     x9, x9, #1
    cmp     x9, x1
    b.lo    71b
72: mov     x0, x2
    add     x1, sp, #152
    add     x2, sp, #112
    bl      libp2p_hash
    add     x0, x27, #ST_SEEN_COUNT
    add     x1, sp, #96
    bl      libp2p_seen_args_keep
    ldr     x9, [sp, #104]
    ldr     x10, [x27, #ST_SEEN_HEAD]
    str     x10, [sp, #120]
    stp     x9, x10, [sp, #128]
    mov     x9, #SN_SIZE
    str     x9, [sp, #144]
72: mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #216
    bl      libp2p_seen_add
.endm

/* Called by the PUBLISH and PARTIAL_PEERS handlers with the topic and
 * its index live. Reuse the 48-byte candidate transfer in the caller. */
.macro FANOUT_LIST
    ldr     x9, [x27, #ST_PEER_COUNT]
    ldr     x10, [x27, #ST_TOPIC_COUNT]
    lsl     x10, x10, #6
    stp     x9, x10, [sp, #96]
    CFG     x9, LIBP2P_CFG_D
    stp     x9, xzr, [sp, #112]
    CFG     x9, LIBP2P_CFG_PUBLISH_THRESHOLD
    ldr     x10, [x28, #SC_NOW]
    stp     x9, x10, [sp, #128]
    TABLE   x0, ST_PEER_OFF
    TABLE   x1, ST_PT_OFF
    add     x1, x1, x21, lsl #6
    add     x2, sp, #96
    SCR     x3, SC_LIST
    mov     x4, x20
    add     x5, x27, #ST_DRBG_KEY
    bl      libp2p_fanout_list
    ldr     x0, [sp, #96]
.endm

/*
 * libp2p_on_publish(event): our own message. Already seen: not sent. Else it is
 * seen (valid), cached, and sent: with flood_publish to every subscribed
 * peer at or above publish_threshold; else to the mesh, or to the fanout
 * of a topic we do not subscribe to (libp2p_fanout_list); never to a peer
 * that sent IDONTWANT for it or that gets partial messages of the topic
 * from us. PUBLISHED gives the number of peers.
 * x19 event, x20 topic, x21 topic index, x22 data block, x23 peers sent,
 * x24 list, x25 count.
 */
.macro EMIT_ON_PUBLISH
LOCAL_FUNCTION libp2p_on_publish
    ENTER   0, 608
    mov     x19, x0
    mov     x23, #0
    add     x0, x19, #LIBP2P_EV_PUB_ID
    ldr     x1, [x19, #LIBP2P_EV_PUB_ID_LEN]
    FIND_CACHE 112, libp2p_seen_args, libp2p_seen_find
    cbnz    x0, 8f
    add     x0, x19, #LIBP2P_EV_PUB_TOPIC
    ldr     x1, [x19, #LIBP2P_EV_PUB_TOPIC_LEN]
    GET_TOPIC 144
    cbz     x0, 8f
    mov     x20, x0
    TOPIC_IDX 128
    mov     x21, x0
    ldr     x0, [x19, #LIBP2P_EV_PUB_DATA_LEN]
    HEAP_ALLOC
    cbz     x0, 8f
    mov     x22, x0
    ldr     x9, [x19, #LIBP2P_EV_PUB_TOPIC_LEN] /* the data follows the topic, at a multiple of 8 */
    add     x9, x9, #7
    and     x9, x9, #~7
    add     x1, x19, #LIBP2P_EV_PUB_TOPIC
    add     x1, x1, x9
    add     x0, x27, x22
    ldr     x2, [x19, #LIBP2P_EV_PUB_DATA_LEN]
    COPY_PACKED (96 + 48)
    add     x0, x19, #LIBP2P_EV_PUB_ID
    ldr     x1, [x19, #LIBP2P_EV_PUB_ID_LEN]
    mov     x2, x21
    mov     x3, #SS_VALID
    INSERT_SEEN
    add     x0, x19, #LIBP2P_EV_PUB_ID
    ldr     x1, [x19, #LIBP2P_EV_PUB_ID_LEN]
    mov     x2, x21
    mov     x3, x22
    ldr     x4, [x19, #LIBP2P_EV_PUB_DATA_LEN]
    CACHE_MESSAGE
    bl      libp2p_score_all
    CFG     x9, LIBP2P_CFG_FLOOD_PUBLISH
    cbz     x9, 2f
    ldr     d0, [x27, #(ST_CONFIG + LIBP2P_CFG_PUBLISH_THRESHOLD)]
    mov     x0, x21
    mov     x1, #0
    mov     x2, #0
    CANDIDATES 96
    b       6f
2:  ldr     x9, [x20, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.eq    3f
    mov     x9, #0xFFF0000000000000         /* the mesh, at any score: -infinity */
    fmov    d0, x9
    mov     x0, x21
    mov     x1, #PTF_MESH
    mov     x2, #0
    CANDIDATES 96
    b       6f
3:  FANOUT_LIST
6:  mov     x25, x0                         /* send to the list */
    SCR     x24, SC_LIST
    mov     x26, #0
7:  cmp     x26, x25
    b.hs    8f
    ldr     w0, [x24, x26, lsl #2]
    mov     x1, x21
    PARTIAL_PREDICATE libp2p_wants_partial, 96
    cbnz    x0, 71f
    ldr     w0, [x24, x26, lsl #2]
    add     x1, x19, #LIBP2P_EV_PUB_ID
    ldr     x2, [x19, #LIBP2P_EV_PUB_ID_LEN]
    stp     x0, x2, [sp, #96]
    mov     x0, x27
    add     x2, sp, #96
    bl      libp2p_dontwant
    ldr     x0, [sp, #96]
    cbnz    x0, 71f
    ldr     w0, [x24, x26, lsl #2]
    PEER_AT 96
    sub     x2, x0, x27
    sub     x3, x20, x27
    ldr     x4, [x19, #LIBP2P_EV_PUB_DATA_LEN]
    mov     x5, x22
    stp     x2, x3, [sp, #136]
    stp     x4, x5, [sp, #152]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gs_send_msg
    ldr     x0, [sp, #104]
    add     x23, x23, x0
71: add     x26, x26, #1
    b       7b
8:  mov     x0, #LIBP2P_ACTION_PUBLISHED
    mov     x1, #LIBP2P_ACT_PUB_SIZE
    APPEND_ACTION 96
    cbz     x0, 9f
    mov     x24, x0
    ldr     x2, [x19, #LIBP2P_EV_PUB_ID_LEN]
    str     x2, [x24, #LIBP2P_ACT_PUB_ID_LEN]
    add     x0, x24, #LIBP2P_ACT_PUB_ID
    add     x1, x19, #LIBP2P_EV_PUB_ID
    COPY_PACKED (96 + 48)
    str     x23, [x24, #LIBP2P_ACT_PUB_PEERS]
9:  LEAVE   0, 608
END_FUNCTION libp2p_on_publish
.endm
.p2align 4
.space 1200

/* FanoutList takes the same four buffers as Candidates, then the topic
 * and the generator. The transfer begins with count, stride, degree, zero,
 * score floor and time. Its first word receives the final peer count. */
.macro EMIT_FANOUT_LIST
LOCAL_FUNCTION libp2p_fanout_list
    stp     x29, x30, [sp, #-96]!
    UNWIND_SAVE_FPLR_X 96
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    stp     x4, x5, [sp, #48]
    ldr     x6, [x2]
    ldr     x7, [x2, #16]
    stp     x6, x7, [sp, #64]
    ldr     x6, [x2, #40]
    str     x6, [x4, #T_FANOUT_LAST]
    ldr     x6, [x4, #T_FANOUT]
    cbnz    x6, 5f
    str     xzr, [x2, #16]
    bl      libp2p_candidates
    ldp     x1, x0, [sp, #32]
    ldr     x3, [x1]
    stp     xzr, x3, [sp, #80]
    add     x1, sp, #80
    ldr     x2, [sp, #56]
    bl      libp2p_shuffle
    ldp     x0, x1, [sp, #16]
    ldp     x2, x3, [sp, #32]
    ldr     x4, [sp, #48]
    ldr     x5, [sp, #72]
    ldr     x6, [sp, #88]
    cmp     x6, x5
    b.hs    3f
    mov     x5, x6
3:  str     x5, [x4, #T_FANOUT]
    ldr     x6, [x2, #8]
    mov     x7, #0
4:  cmp     x7, x5
    b.hs    5f
    ldr     w8, [x3, x7, lsl #2]
    madd    x8, x8, x6, x1
    ldr     x9, [x8, #PT_FLAGS]
    orr     x9, x9, #PTF_FANOUT
    str     x9, [x8, #PT_FLAGS]
    add     x7, x7, #1
    b       4b
5:  ldr     x4, [sp, #64]
    str     x4, [x2]
    mov     x4, #PTF_FANOUT
    str     x4, [x2, #16]
    mov     x4, #0xfff0000000000000
    str     x4, [x2, #32]
    bl      libp2p_candidates
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #96
    UNWIND_RESTORE_FPLR_X 96
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_list
.endm
.p2align 4
.space 272

/*
 * libp2p_on_message_id(event): the ID of a message waiting for one. Seen
 * before: a duplicate (scores, promises), MESSAGE_STATUS duplicate, and
 * the slot is free. Else it is seen (pending), promises of it are kept,
 * IDONTWANT goes to the mesh at once, and MESSAGE_STATUS new asks for a
 * VALIDATION.
 * x19 event, x20 pending, x21 seen.
 */
.macro EMIT_ON_MESSAGE_ID
LOCAL_FUNCTION libp2p_on_message_id
    ENTER   160
    mov     x19, x0
    ldr     x0, [x19, #LIBP2P_EV_HANDLE]
    LIVE_SLOT_LOOKUP libp2p_pend, 96
    cbz     x0, 9f
    mov     x20, x0
    ldr     w9, [x20, #PD_STATE]
    cmp     w9, #PDS_WAIT_ID
    b.ne    9f
    ldr     x9, [x19, #LIBP2P_EV_MSG_ID_LEN]
    str     x9, [x20, #PD_ID_LEN]
    add     x0, x20, #PD_ID
    add     x1, x19, #LIBP2P_EV_MSG_ID
    mov     x2, x9
    COPY_PACKED 96
    add     x0, x20, #PD_ID_LEN
    TABLE   x1, ST_PROMISE_OFF
    bl      libp2p_promise_keep
    add     x0, x20, #PD_ID
    ldr     x1, [x20, #PD_ID_LEN]
    FIND_CACHE 112, libp2p_seen_args, libp2p_seen_find
    cbz     x0, 1f
    mov     x21, x0                         /* a duplicate */
    ldr     x9, [x20, #PD_PEER]
    ldr     w10, [x21, #SN_COUNT]
    stp     x9, x10, [sp, #96]
    str     xzr, [sp, #112]
    ldr     x9, [x21, #SN_STATUS]
    cbnz    x9, 77f
    add     x0, sp, #96
    add     x1, x21, #SN_PEERS
    add     x2, sp, #112
    bl      libp2p_seen_delivered
77: sub     x9, x21, x27
    ldr     x10, [x28, #SC_NOW]
    stp     x9, x10, [sp, #120]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_score_duplicate
    ldr     x0, [x19, #LIBP2P_EV_HANDLE]
    mov     x9, #LIBP2P_ACTION_MESSAGE_STATUS
    stp     x9, x0, [sp, #96]
    mov     x9, #LIBP2P_MSG_DUPLICATE
    str     x9, [sp, #112]
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, sp, #96
    bl      libp2p_pend_status
    sub     x10, x20, x27
    str     x10, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_pend_free
    b       9f
1:  add     x0, x20, #PD_ID
    ldr     x1, [x20, #PD_ID_LEN]
    ldr     x2, [x20, #PD_TOPIC]
    mov     x3, #SS_PENDING
    INSERT_SEEN
    ldr     x9, [sp, #216]
    str     x9, [x20, #PD_SEEN]
    mov     w9, #PDS_WAIT_VERDICT
    str     w9, [x20, #PD_STATE]
    /* Build the mesh scan header and the single-ID RPC record. */
    SCR     x1, SC_LIST
    ldr     x3, [x20, #PD_DATA_LEN]
    ldr     x4, [x20, #PD_PEER]
    ldr     x5, [x27, #ST_PEER_OFF]
    mov     x6, #P_SIZE
    madd    x4, x4, x6, x5
    stp     x3, x4, [x1]
    ldr     x3, [x20, #PD_TOPIC]
    ldr     x4, [x27, #ST_PT_OFF]
    add     x4, x4, x3, lsl #6
    ldr     x5, [x27, #ST_TOPIC_COUNT]
    lsl     x5, x5, #6
    stp     x4, x5, [x1, #16]
    CFG     x4, LIBP2P_CFG_PARTIAL_MESSAGES
    cbz     x4, 951f
    TABLE   x5, ST_TOPIC_OFF
    mov     x6, #T_SIZE
    madd    x5, x3, x6, x5
    ldr     x4, [x5, #T_FLAGS]
    and     x4, x4, #TF_REQUESTS_PARTIAL
    lsl     x4, x4, #2
951:
    str     x4, [x1, #32]
    mov     x3, #42
    ldr     x4, [x20, #PD_ID_LEN]
    add     x5, x4, #2
    stp     x3, x5, [x1, #96]
    str     xzr, [x1, #112]
    mov     x3, #10
    stp     x3, x4, [x1, #120]
    sub     x5, x20, x27
    add     x5, x5, #PD_ID
    stp     x5, xzr, [x1, #136]
    mov     x0, x27
    bl      libp2p_gs_idontwant
    ldr     x0, [x19, #LIBP2P_EV_HANDLE]
    mov     x9, #LIBP2P_ACTION_MESSAGE_STATUS
    stp     x9, x0, [sp, #96]
    mov     x9, #LIBP2P_MSG_NEW
    str     x9, [sp, #112]
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, sp, #96
    bl      libp2p_pend_status
9:  LEAVE   160
END_FUNCTION libp2p_on_message_id
.endm
.p2align 4
.space 96

/*
 * libp2p_on_validation(event): the application judged a new message. ACCEPT:
 * seen valid, first-delivery and mesh-delivery scores, cached, and sent to
 * the mesh of the topic except the peers that already sent it, sent
 * IDONTWANT for it or get partial messages of the topic from us. REJECT:
 * seen invalid and an invalid message for those peers. IGNORE: seen
 * ignored. Then the slot is free.
 * x19 event, x20 pending, x21 seen, x22 result, x23 topic, x24 i, x25 list,
 * x26 count.
 */
.macro EMIT_ON_VALIDATION
LOCAL_FUNCTION libp2p_on_validation
    ENTER   160
    mov     x19, x0
    ldr     x0, [x19, #LIBP2P_EV_HANDLE]
    LIVE_SLOT_LOOKUP libp2p_pend, 96
    cbz     x0, 9f
    mov     x20, x0
    ldr     w9, [x20, #PD_STATE]
    cmp     w9, #PDS_WAIT_VERDICT
    b.ne    9f
    ldr     x22, [x19, #LIBP2P_EV_RESULT]
    ldr     x9, [x20, #PD_SEEN]             /* the seen entry, if it is still that message */
    TABLE   x21, ST_SEEN_OFF
    mov     x10, #SN_SIZE
    madd    x21, x9, x10, x21
    add     x0, x21, #SN_ID
    ldr     x1, [x21, #SN_ID_LEN]
    add     x2, x20, #PD_ID
    ldr     x3, [x20, #PD_ID_LEN]
    COMPARE_BYTES 128, 32, 32, 0, 0
    cbnz    x0, 1f
    mov     x21, #0
1:  cmp     x22, #LIBP2P_ACCEPT
    b.ne    5f
    cbz     x21, 2f
    mov     x9, #SS_VALID
    str     x9, [x21, #SN_STATUS]
    ldr     x9, [x28, #SC_NOW]
    str     x9, [x21, #SN_VALIDATED]
2:  mov     x10, #1
    cbz     x21, 21f
    ldr     w10, [x21, #SN_COUNT]
    add     x10, x10, #1
    ldp     x11, x12, [x21, #SN_PEERS]
    ldr     x13, [x21, #(SN_PEERS + 16)]
    stp     x11, x12, [sp, #120]
    str     x13, [sp, #136]
21: ldr     x9, [x20, #PD_TOPIC]
    stp     x9, x10, [sp, #96]
    ldr     x9, [x20, #PD_PEER]
    lsl     x9, x9, #48
    str     x9, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_score_valid
    add     x0, x20, #PD_ID                 /* cached: the cache owns the data now */
    ldr     x1, [x20, #PD_ID_LEN]
    ldr     x2, [x20, #PD_TOPIC]
    ldr     x3, [x20, #PD_DATA]
    ldr     x4, [x20, #PD_DATA_LEN]
    CACHE_MESSAGE
    ldr     x0, [x20, #PD_TOPIC]
    TOPIC_AT 96
    mov     x23, x0
    mov     x9, #0xFFF0000000000000
    fmov    d0, x9
    ldr     x0, [x20, #PD_TOPIC]
    mov     x1, #PTF_MESH
    mov     x2, #0
    CANDIDATES 176
    mov     x26, x0
    SCR     x25, SC_LIST
    mov     x24, #0
3:  cmp     x24, x26
    b.hs    4f
    ldr     w0, [x25, x24, lsl #2]
    ldr     x9, [x20, #PD_PEER]
    cmp     x0, x9
    b.eq    31f
    ldr     x1, [x20, #PD_TOPIC]
    PARTIAL_PREDICATE libp2p_wants_partial, 96
    cbnz    x0, 31f
    ldr     w9, [x25, x24, lsl #2]
    str     x9, [sp, #96]
    mov     x10, #0
    add     x1, sp, #120
    cbz     x21, 30f
    ldr     w10, [x21, #SN_COUNT]
    add     x1, x21, #SN_PEERS
30: str     x10, [sp, #104]
    add     x0, sp, #96
    add     x2, sp, #112
    bl      libp2p_seen_delivered
    ldr     x9, [sp, #112]
    cbnz    x9, 31f
    ldr     w0, [x25, x24, lsl #2]
    add     x1, x20, #PD_ID
    ldr     x2, [x20, #PD_ID_LEN]
    stp     x0, x2, [sp, #96]
    mov     x0, x27
    add     x2, sp, #96
    bl      libp2p_dontwant
    ldr     x0, [sp, #96]
    cbnz    x0, 31f
    ldr     w0, [x25, x24, lsl #2]
    PEER_AT 96
    sub     x2, x0, x27
    sub     x3, x23, x27
    ldr     x4, [x20, #PD_DATA_LEN]
    ldr     x5, [x20, #PD_DATA]
    stp     x2, x3, [sp, #136]
    stp     x4, x5, [sp, #152]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gs_send_msg
31: add     x24, x24, #1
    b       3b
4:  str     xzr, [x20, #PD_DATA]
    b       8f
5:  cmp     x22, #LIBP2P_REJECT
    b.ne    6f
    mov     x10, #1
    cbz     x21, 51f
    mov     x9, #SS_INVALID
    str     x9, [x21, #SN_STATUS]
    ldr     w10, [x21, #SN_COUNT]
    add     x10, x10, #1
    ldp     x11, x12, [x21, #SN_PEERS]
    ldr     x13, [x21, #(SN_PEERS + 16)]
    stp     x11, x12, [sp, #120]
    str     x13, [sp, #136]
51: ldr     x9, [x20, #PD_TOPIC]
    stp     x9, x10, [sp, #96]
    ldr     x9, [x20, #PD_PEER]
    lsl     x9, x9, #48
    str     x9, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_score_rejected
    b       8f
6:  cbz     x21, 8f
    mov     x9, #SS_IGNORED
    str     x9, [x21, #SN_STATUS]
8:  sub     x10, x20, x27
    str     x10, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_pend_free
9:  LEAVE   160
END_FUNCTION libp2p_on_validation
.endm
.p2align 4
.space 992

/* Inputs are {u64 peer, u64 count} and u16 slots[count]. The output is u64 membership. */
LOCAL_FUNCTION libp2p_seen_delivered
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #8]
    ldr     x4, [x0]
1:  cbz     x3, 8f
    ldrh    w5, [x1], #2
    cmp     x5, x4
    b.eq    7f
    sub     x3, x3, #1
    b       1b
7:  mov     x5, #1
    str     x5, [x2]
    b       9f
8:  str     xzr, [x2]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_seen_delivered

/* libp2p_on_app_score(state, scoreIn) -> status. */
LOCAL_FUNCTION libp2p_on_app_score
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    add     x2, sp, #32
    bl      libp2p_peer
    ldr     x3, [sp, #32]
    cbz     x3, 9f
    ldp     x4, x5, [sp, #16]
    ldr     x6, [x5, #8]
    add     x4, x4, x3
    str     x6, [x4, #P_APP_SCORE]
9:  mov     x0, xzr
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_app_score

/* Keep the checked TopicAt call displacements in SendsPartial and WantsPartial. */
.p2align 4
.space 64

/* Install a complete template for a new topic. For a hit, replace only
 * the parameters and set their presence bit. */
.macro EMIT_ON_TOPIC_PARAMS
LOCAL_FUNCTION libp2p_on_topic_params
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_TOPIC_OFF]
    add     x3, x0, x3
    ldr     x4, [x0, #ST_TOPIC_COUNT]
    ldr     x5, [x1]
    add     x5, x5, #8
    add     x6, x1, #8
    mov     x7, #0
1:  cmp     x7, x4
    b.eq    8f
    ldr     x8, [x3, #T_LEN]
    ldr     x9, [x3, #T_USED]
    add     x8, x8, #8
    mul     x8, x8, x9
    cmp     x8, x5
    b.ne    3f
    mov     x9, #0
2:  cmp     x9, x5
    b.eq    9f
    add     x10, x6, x9
    add     x11, x3, x9
    ldrb    w10, [x10]
    ldrb    w11, [x11, #T_HASH]
    cmp     x10, x11
    b.ne    3f
    add     x9, x9, #1
    b       2b
3:  add     x3, x3, #T_SIZE
    add     x7, x7, #1
    b       1b
8:  mov     x7, #NONE
9:  cmn     x7, #1
    b.ne    10f
    mov     x8, #T_SIZE
    mul     x8, x4, x8
    sub     x3, x3, x8
    mov     x7, #0
4:  cmp     x7, x4
    b.eq    8f
    ldr     x8, [x3]
    cbz     x8, 5f
    add     x3, x3, #T_SIZE
    add     x7, x7, #1
    b       4b
8:  mov     x7, #NONE
    b       7f
5:  mov     x8, #1
    str     x8, [x3]
    mov     x8, #TF_PARAMS
    str     x8, [x3, #8]
    add     x3, x3, #16
    mov     x8, #0
6:  ldr     x9, [x1, x8]
    str     x9, [x3, x8]
    add     x8, x8, #8
    cmp     x8, #440
    b.ne    6b
7:  str     x7, [x2]
    mov     x0, #0
    ret
10: ldr     x8, [x3, #T_FLAGS]
    orr     x8, x8, #TF_PARAMS
    str     x8, [x3, #T_FLAGS]
    add     x3, x3, #16
    mov     x8, #(T_PARAMS - 16)
    b       6b
END_FUNCTION libp2p_on_topic_params
.endm
.p2align 4
.space 352

/* ---------------------------------------------------------------- Partial messages */

/*
 * libp2p_partial_flags(state, query, output) stores the subscription flags
 * and returns status zero. The aligned query contains two u64 indices,
 * peer then topic. The aligned output contains one u64.
 */
LOCAL_FUNCTION libp2p_partial_flags
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #(ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)]
    cbz     x3, 8f
    ldr     x3, [x1]
    ldr     x4, [x0, #ST_PEER_OFF]
    add     x4, x0, x4
    mov     x5, #P_SIZE
    madd    x4, x3, x5, x4
    ldr     x4, [x4, #P_FLAGS]
    tst     x4, #PF_PARTIAL
    b.eq    8f
    ldr     x4, [x0, #ST_TOPIC_COUNT]
    ldr     x5, [x1, #8]
    madd    x3, x3, x4, x5
    ldr     x4, [x0, #ST_PT_OFF]
    add     x4, x0, x4
    mov     x5, #PT_SIZE
    madd    x3, x3, x5, x4
    ldr     x3, [x3, #PT_FLAGS]
    ubfx    x3, x3, #3, #2
    b       9f
8:  mov     x3, #0
9:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_partial_flags

/*
 * libp2p_wants_partial(state, query, output) stores 1 when the peer
 * requests partial messages and the topic supports sending them, else 0.
 * The query holds aligned u64 peer and topic indices. Status is zero.
 */
LOCAL_FUNCTION libp2p_wants_partial
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    add     x2, sp, #40
    bl      libp2p_partial_flags
    ldp     x0, x1, [sp, #16]
    add     x1, x1, #8
    add     x2, sp, #48
    bl      libp2p_topic_at
    ldr     x3, [sp, #16]
    ldp     x4, x5, [sp, #40]
    add     x3, x3, x5
    ldr     x3, [x3, #T_FLAGS]
    ubfx    x3, x3, #3, #1                  /* TF_SUPPORTS_PARTIAL */
    and     x3, x3, x4                      /* LIBP2P_PARTIAL_REQUESTS */
    ldr     x2, [sp, #32]
    str     x3, [x2]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_wants_partial

/*
 * libp2p_sends_partial(state, query, output) stores 1 when the topic
 * requests partial messages and the peer supports them, else 0.
 * The query holds aligned u64 peer and topic indices. Status is zero.
 */
LOCAL_FUNCTION libp2p_sends_partial
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    add     x2, sp, #40
    bl      libp2p_partial_flags
    ldp     x0, x1, [sp, #16]
    add     x1, x1, #8
    add     x2, sp, #48
    bl      libp2p_topic_at
    ldr     x3, [sp, #16]
    ldp     x4, x5, [sp, #40]
    add     x3, x3, x5
    ldr     x3, [x3, #T_FLAGS]
    ubfx    x3, x3, #2, #1                  /* TF_REQUESTS_PARTIAL */
    and     x3, x3, x4, lsr #1              /* LIBP2P_PARTIAL_SUPPORTS */
    ldr     x2, [sp, #32]
    str     x3, [x2]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_sends_partial

/*
 * libp2p_on_partial_peers(event): PARTIAL_PEERS gives the peers of a topic to
 * send partial messages to, with their LIBP2P_PARTIAL_* flags: the mesh
 * peers of a topic we subscribe to with libp2p_wants_partial or
 * libp2p_sends_partial; else the fanout peers (libp2p_fanout_list) that
 * want partial messages. The list is empty when the topic table is full.
 * x19 event, x20 topic, x21 topic index, x22 list, x23 count kept, x24 i,
 * x25 count, then the action, x26 entry.
 */
.macro EMIT_ON_PARTIAL_PEERS
LOCAL_FUNCTION libp2p_on_partial_peers
    ENTER   0, 608
    mov     x19, x0
    mov     x23, #0
    bl      libp2p_score_all
    add     x0, x19, #LIBP2P_EV_PP_TOPIC
    ldr     x1, [x19, #LIBP2P_EV_PP_TOPIC_LEN]
    GET_TOPIC 144
    cbz     x0, 5f
    mov     x20, x0
    TOPIC_IDX 160
    mov     x21, x0
    ldr     x9, [x20, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.eq    1f
    mov     x9, #0xFFF0000000000000         /* the mesh, at any score: -infinity */
    fmov    d0, x9
    mov     x0, x21
    mov     x1, #PTF_MESH
    mov     x2, #0
    CANDIDATES 96
    b       2f
1:  FANOUT_LIST
2:  mov     x25, x0
    SCR     x22, SC_LIST
    mov     x24, #0
3:  cmp     x24, x25                        /* keep the peers that take part */
    b.hs    5f
    ldr     x9, [x20, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.ne    31f
    ldr     w0, [x22, x24, lsl #2]          /* the fanout: the peers that want them */
    mov     x1, x21
    PARTIAL_FLAGS 272
    and     x0, x0, #LIBP2P_PARTIAL_REQUESTS
    b       32f
31: ldr     w0, [x22, x24, lsl #2]
    mov     x1, x21
    PARTIAL_PREDICATE libp2p_wants_partial, 272
    mov     x26, x0
    ldr     w0, [x22, x24, lsl #2]
    mov     x1, x21
    SENDS_PARTIAL 272
    orr     x0, x0, x26
32: cbz     x0, 4f
    ldr     w9, [x22, x24, lsl #2]
    str     w9, [x22, x23, lsl #2]
    add     x23, x23, #1
4:  add     x24, x24, #1
    b       3b
5:  ldr     x9, [x19, #LIBP2P_EV_PP_TOPIC_LEN]
    add     x9, x9, #(LIBP2P_ACT_PL_TOPIC + 7)
    and     x24, x9, #~7                    /* the list, in the action */
    add     x1, x24, x23, lsl #4
    mov     x0, #LIBP2P_ACTION_PARTIAL_PEERS
    APPEND_ACTION 96
    cbz     x0, 9f
    mov     x25, x0
    ldr     x2, [x19, #LIBP2P_EV_PP_TOPIC_LEN]
    str     x2, [x25, #LIBP2P_ACT_PL_TOPIC_LEN]
    str     x23, [x25, #LIBP2P_ACT_PL_COUNT]
    add     x0, x25, #LIBP2P_ACT_PL_TOPIC
    add     x1, x19, #LIBP2P_EV_PP_TOPIC
    COPY_PACKED (96 + 80)
    add     x26, x25, x24
    mov     x24, #0
6:  cmp     x24, x23
    b.hs    9f
    ldr     w0, [x22, x24, lsl #2]
    PEER_AT (96 + 32)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, x0, 96
    str     x0, [x26]
    ldr     w0, [x22, x24, lsl #2]
    mov     x1, x21
    PARTIAL_FLAGS 272
    str     x0, [x26, #8]
    add     x26, x26, #16
    add     x24, x24, #1
    b       6b
9:  LEAVE   0, 608
END_FUNCTION libp2p_on_partial_peers
.endm
.p2align 4
.space 608

/* libp2p_on_partial_send(state, request, event) -> status.
 * A checked event supplies the bytes of the extension. Its request holds
 * the topic key and two field lists. Select the list with message data
 * only for an opted-in subscription on the current peer generation. */
LOCAL_FUNCTION libp2p_on_partial_send
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ldr     x3, [x0, #(ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)]
    cbz     x3, 9f
    ldr     x3, [x1, #272]
    lsl     x4, x3, #32
    lsr     x4, x4, #32
    ldr     x5, [x0, #ST_PEER_COUNT]
    cmp     x4, x5
    b.hs    9f
    ldr     x5, [x0, #ST_PEER_OFF]
    mov     x6, #P_SIZE
    madd    x5, x4, x6, x5
    add     x7, x0, x5
    ldr     x8, [x7]
    lsr     x3, x3, #32
    mov     x6, #0x100000000
    add     x3, x3, x6
    cmp     x8, x3
    b.ne    9f
    ldr     x8, [x7, #P_FLAGS]
    and     x8, x8, #PF_PARTIAL
    cbz     x8, 9f
    str     x4, [sp, #40]
    str     x5, [sp, #56]
    ldr     x3, [x1, #280]
    cbz     x3, 6f
    add     x2, sp, #48
    bl      libp2p_topic_find
    ldr     x3, [sp, #48]
    mov     x4, #NONE
    cmp     x3, x4
    b.eq    6f
    ldr     x0, [sp, #16]
    ldr     x4, [sp, #40]
    ldr     x5, [x0, #ST_TOPIC_COUNT]
    madd    x3, x4, x5, x3
    ldr     x5, [x0, #ST_PT_OFF]
    mov     x6, #PT_SIZE
    madd    x3, x3, x6, x5
    add     x3, x0, x3
    ldr     x3, [x3, #PT_FLAGS]
    and     x3, x3, #PTF_REQUESTS_PARTIAL
    cbz     x3, 6f
    ldr     x1, [sp, #24]
    add     x1, x1, #448
    b       7f
6:  ldr     x1, [sp, #24]
    ldr     x3, [x1, #288]
    cbz     x3, 9f
    add     x1, x1, #296
7:  ldr     x3, [sp, #56]
    str     x3, [x1, #40]
    ldr     x0, [sp, #16]
    ldr     x2, [sp, #32]
    bl      libp2p_gs_send_partial
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_partial_send
.p2align 4
.space 272

/* libp2p_on_partial_score(state, request) -> status.
 * Request holds a hashed topic query, the peer handle and the decision.
 * Match the full connected peer header before looking up the topic.
 * The two scorers take the same triple (peer, topic, one). */
.macro EMIT_ON_PARTIAL_SCORE
LOCAL_FUNCTION libp2p_on_partial_score
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    ldr     x3, [x1, #272]
    lsl     x4, x3, #32
    lsr     x4, x4, #32
    ldr     x5, [x0, #ST_PEER_COUNT]
    cmp     x4, x5
    b.hs    9f
    ldr     x5, [x0, #ST_PEER_OFF]
    mov     x6, #P_SIZE
    madd    x5, x4, x6, x5
    add     x5, x0, x5
    ldr     x5, [x5]
    lsr     x3, x3, #32
    mov     x6, #0x100000000
    add     x3, x3, x6
    cmp     x5, x3
    b.ne    9f
    str     x4, [sp, #40]
    add     x2, sp, #48
    bl      libp2p_topic_find
    ldr     x3, [sp, #48]
    mov     x4, #NONE
    cmp     x3, x4
    b.eq    9f
    ldr     x0, [sp, #16]
    ldr     x3, [sp, #24]
    ldr     x3, [x3, #280]
    mov     x4, #1
    str     x4, [sp, #56]
    add     x1, sp, #40
    cmp     x3, #LIBP2P_ACCEPT
    b.ne    1f
    bl      libp2p_score_delivery
    b       9f
1:  bl      libp2p_score_invalid
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_partial_score
.endm
.p2align 4
.space 16
