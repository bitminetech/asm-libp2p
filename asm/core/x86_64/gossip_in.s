/* Convert peer and topic slot indices to disjoint record pointers. */
.macro MESH_REMOVE
    imul    ST_TOPIC_COUNT(%r15), %rdi
    add     %rsi, %rdi
    shl     $(6), %rdi
    add     ST_PT_OFF(%r15), %rdi
    add     %r15, %rdi
    imul    $T_SIZE, %rsi, %rsi
    add     ST_TOPIC_OFF(%r15), %rsi
    add     %r15, %rsi
    MESH_REMOVE_RECORDS
.endm

/* The cell and topic pointers are already in the first two argument registers. */
.macro MESH_REMOVE_RECORDS
    lea     SC_NOW(%r14), %rdx
    lea     (ST_CONFIG + LIBP2P_CFG_SCORING)(%r15), %rcx
    call    libp2p_mesh_remove
.endm

/*
 * gossipsub input of the x86-64 core: the RPC reader of a peer's stream,
 * subscriptions, messages, control messages, the gossipsub events of the
 * application, and peers coming and going. Included by gossip.s.
 *
 * Score comparisons follow the ARM64 conditions, unordered results
 * included: "fcmp a, b; b.mi" (a < b) is "ucomisd a, b; ja" (b > a).
 */

.macro PARTIAL_FLAGS off
    mov     %rdi, \off(%rsp)
    mov     %rsi, (\off + 8)(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 16)(%rsp), %rdx
    call    libp2p_partial_flags
    mov     (\off + 16)(%rsp), %rax
.endm

/* ---------------------------------------------------------------- Peers */

/*
 * libp2p_gossip_peer_up(state, peerIndex): a peer connected: its IDONTWANT ring is empty,
 * and our gossipsub stream to it opens, with /meshsub/1.3.0 when
 * gossipsub_v13 is on, /meshsub/1.2.0 when gossipsub_v12 is on, then
 * /meshsub/1.1.0 to propose.
 */
LOCAL_FUNCTION libp2p_gossip_peer_up
    sub     $(136), %rsp
    UNWIND_ALLOC 136
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     0(%rsi), %r9
    mov     $(P_SIZE), %r10
    imul    %r10, %r9
    mov     ST_PEER_OFF(%rdi), %r8
    add     %r9, %r8
    mov     %r8, 48(%rsp)
    add     %rdi, %r8
    mov     $(0), %rcx
    mov     %rcx, P_DW_HEAD(%r8)
    mov     %rcx, P_DW_COUNT(%r8)
    lea     64(%rsp), %rdx
    call    libp2p_dw_ring
    mov     32(%rsp), %rsi
    mov     (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(%rsi), %r9
    mov     $(DW_SIZE), %r10
    imul    %r10, %r9
    mov     %r9, 72(%rsp)
    mov     $(0), %rcx
    mov     %rcx, 80(%rsp)
    mov     %r9, 88(%rsp)
    mov     64(%rsp), %r8
    add     %r8, %rsi
    lea     72(%rsp), %rdi
    call    libp2p_zero
    mov     32(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     P_CONN(%r8), %r9
    mov     $(C_SIZE), %r10
    imul    %r10, %r9
    mov     ST_CONN_OFF(%rdi), %r8
    add     %r9, %r8
    mov     %r8, 64(%rsp)
    mov     $(SK_GOSSIP_OUT), %rcx
    mov     %rcx, 72(%rsp)
    mov     $(0), %rcx
    mov     %rcx, 80(%rsp)
    mov     %rcx, 88(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(%rdi), %r8
    mov     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(%rdi), %r9
    add     %r9, %r8
    mov     $(1), %rcx
    add     %rcx, %r8
    mov     %r8, 96(%rsp)
    lea     64(%rsp), %rsi
    lea     104(%rsp), %rdx
    call    libp2p_stream_open
    mov     104(%rsp), %rcx
    test    %rcx, %rcx
    jz      9f
    mov     32(%rsp), %rdi
    lea     104(%rsp), %rsi
    lea     112(%rsp), %rdx
    call    libp2p_stream_index
    mov     32(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     112(%rsp), %rcx
    mov     %rcx, P_GS_OUT(%r8)
9:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(136), %rsp
    UNWIND_FREE 136
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_peer_up

/* libp2p_gossip_peer_down(state, request) -> status.
 * The request holds the peer index, current time, topic count and state-relative
 * offsets of the peer's first cell and the first topic. Borrow its first word
 * for promise removal. Preserve the peer's backoffs and retained scores. */
LOCAL_FUNCTION libp2p_gossip_peer_down
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    lea     8(%rsi), %rax
    mov     %rax, 8(%rsp)
    lea     (ST_CONFIG + LIBP2P_CFG_SCORING)(%rdi), %rax
    mov     %rax, 16(%rsp)
    mov     16(%rsi), %rax
    mov     %rax, 24(%rsp)
    mov     24(%rsi), %rax
    add     %rdi, %rax
    mov     %rax, 32(%rsp)
    mov     32(%rsi), %rax
    add     %rdi, %rax
    mov     %rax, 40(%rsp)
    call    libp2p_promise_drop_peer
1:  mov     24(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rsi
    mov     T_USED(%rsi), %rax
    test    %rax, %rax
    jz      3f
    mov     PT_FLAGS(%rdi), %rax
    and     $PTF_MESH, %rax
    jz      2f
    mov     8(%rsp), %rdx
    mov     16(%rsp), %rcx
    call    libp2p_mesh_remove
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rsi
2:  mov     PT_FLAGS(%rdi), %rax
    mov     %rax, %rcx
    and     $PTF_SUBSCRIBED, %rcx
    mov     T_PEERS(%rsi), %rdx
    sub     %rcx, %rdx
    mov     %rdx, T_PEERS(%rsi)
    shr     $2, %rax
    and     $1, %rax
    mov     T_FANOUT(%rsi), %r8
    sub     %rax, %r8
    mov     %r8, T_FANOUT(%rsi)
    xor     %eax, %eax
    mov     %rax, PT_FLAGS(%rdi)
    mov     T_FLAGS(%rsi), %rcx
    mov     T_MESH(%rsi), %r9
    or      %rdx, %rcx
    or      %r9, %rcx
    or      %r8, %rcx
    jnz     3f
    mov     %rax, T_USED(%rsi)
3:  add     $PT_SIZE, %rdi
    add     $T_SIZE, %rsi
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     24(%rsp), %rax
    sub     $1, %rax
    mov     %rax, 24(%rsp)
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_peer_down
.p2align 4
.space 48

/* libp2p_gossip_out_ready(state, request) -> status.
 * Advertise negotiated extensions before sending active subscriptions.
 * Topic used words are zero or one. Bit zero of the flags selects subscriptions. */
LOCAL_FUNCTION libp2p_gossip_out_ready
    sub     $(120), %rsp
    UNWIND_ALLOC 120
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     16(%rsi), %rdx
    mov     %rdx, 80(%rsp)
    add     %rdi, %rdx
    mov     P_FLAGS(%rdx), %rcx
    mov     24(%rsi), %r8
    or      %r8, %rcx
    mov     %rcx, P_FLAGS(%rdx)
    mov     32(%rsi), %rcx
    test    %rcx, %rcx
    jz      4f
    lea     40(%rsp), %rsi
    call    libp2p_gs_send_ext
4:  mov     8(%rsp), %rsi
    mov     8(%rsi), %r8
    mov     (%rsi), %rdx
1:  test    %r8, %r8
    jz      9f
    mov     %rdx, 88(%rsp)
    mov     (%rsp), %rdi
    add     %rdx, %rdi
    add     $T_SIZE, %rdx
    sub     $(1), %r8
    mov     %rdx, 16(%rsp)
    mov     %r8, 24(%rsp)
    mov     16(%rsi), %rcx
    mov     %rcx, 80(%rsp)
    mov     $(1), %ecx
    mov     %rcx, 96(%rsp)
    mov     T_USED(%rdi), %r9
    mov     T_FLAGS(%rdi), %r10
    mov     %r10, %r11
    shr     $(2), %r11
    and     %rcx, %r11
    mov     %r11, 104(%rsp)
    mov     %r10, %r11
    shr     $(3), %r11
    and     %rcx, %r11
    mov     %r11, 112(%rsp)
    and     %r10, %r9
    jz      2f
    mov     (%rsp), %rdi
    lea     40(%rsp), %rsi
    call    libp2p_gs_send_sub
2:  mov     16(%rsp), %rdx
    mov     24(%rsp), %r8
    mov     8(%rsp), %rsi
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(120), %rsp
    UNWIND_FREE 120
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
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    lea     16(%rsp), %rdx
    call    libp2p_stream_index
    mov     (%rsp), %rdi
    mov     8(%rsp), %rax
    mov     (%rax), %rax
    mov     S_PEER(%rdi,%rax), %rax
    mov     %rax, 24(%rsp)
    lea     24(%rsp), %rsi
    lea     32(%rsp), %rdx
    call    libp2p_peer_at
    mov     32(%rsp), %rax
    add     (%rsp), %rax
    mov     16(%rsp), %rcx
    mov     %rcx, P_GS_IN(%rax)
    andq    $~(PF_EXT_SEEN | PF_EXT_GOT | PF_PARTIAL), P_FLAGS(%rax)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gossip_in_ready

/* libp2p_gs_announce(state, request) -> status.
 * The request contains the peer table offset and count, topic offset, subscription
 * bit and two negotiated extension bits. The sender gets a private record. */
.macro GS_ANNOUNCE
    mov     ST_PEER_OFF(%r15), %rax
    mov     %rax, 32(%rsp)
    mov     ST_PEER_COUNT(%r15), %rax
    mov     %rax, 40(%rsp)
    mov     T_FLAGS(%rdi), %rax
    sub     %r15, %rdi
    mov     %rdi, 48(%rsp)
    mov     %rsi, 56(%rsp)
    mov     %rax, %rdx
    shr     $(2), %rdx
    and     %rsi, %rdx
    shr     $(3), %rax
    and     %rsi, %rax
    mov     %rdx, 64(%rsp)
    mov     %rax, 72(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gs_announce
.endm
LOCAL_FUNCTION libp2p_gs_announce
    sub     $(120), %rsp
    UNWIND_ALLOC 120
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     8(%rsi), %r8
    mov     (%rsi), %rdx
1:  test    %r8, %r8
    jz      9f
    mov     %rdx, 80(%rsp)
    mov     (%rsp), %rdi
    add     %rdx, %rdi
    add     $P_SIZE, %rdx
    sub     $(1), %r8
    mov     %rdx, 16(%rsp)
    mov     %r8, 24(%rsp)
    mov     16(%rsi), %rcx
    mov     %rcx, 88(%rsp)
    mov     24(%rsi), %rcx
    mov     %rcx, 96(%rsp)
    mov     32(%rsi), %rcx
    mov     %rcx, 104(%rsp)
    mov     40(%rsi), %rcx
    mov     %rcx, 112(%rsp)
    lea     40(%rsp), %rsi
    call    libp2p_gs_ready
    mov     40(%rsp), %rcx
    test    %rcx, %rcx
    jz      2f
    mov     (%rsp), %rdi
    lea     40(%rsp), %rsi
    call    libp2p_gs_send_sub
2:  mov     16(%rsp), %rdx
    mov     24(%rsp), %r8
    mov     8(%rsp), %rsi
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(120), %rsp
    UNWIND_FREE 120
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
 * rbx stream, rbp p, r12 bytes left, r13 the RPC length, X23 bytes got,
 * X24 bytes taken now, X25 the buffer.
 */
.macro EMIT_GOSSIP_RX
LOCAL_FUNCTION libp2p_gossip_rx
    ENTER   160
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
1:  test    %r12, %r12
    jz      9f
    cmpl    $(0), S_USED(%rbx)
    je      9f
    mov     S_RPC_LEN(%rbx), %r13
    test    %r13, %r13
    jnz     3f
    movzbl  (%rbp), %eax                    /* the length prefix */
    inc     %rbp
    dec     %r12
    mov     S_RPC_VARINT(%rbx), %rdx
    mov     S_RPC_SHIFT(%rbx), %rcx
    cmp     $(35), %rcx
    ja      8f
    mov     %rax, %r8
    and     $(0x7F), %r8
    shl     %cl, %r8
    or      %r8, %rdx
    add     $(7), %rcx
    mov     %rdx, S_RPC_VARINT(%rbx)
    mov     %rcx, S_RPC_SHIFT(%rbx)
    test    $(0x80), %eax
    jnz     1b
    movq    $(0), S_RPC_VARINT(%rbx)
    movq    $(0), S_RPC_SHIFT(%rbx)
    test    %rdx, %rdx
    jz      1b                              /* an empty RPC */
    cmp     (ST_CONFIG + LIBP2P_CFG_MAX_RPC)(%r15), %rdx
    ja      8f
    mov     %rdx, S_RPC_LEN(%rbx)
    movq    $(0), S_RPC_GOT(%rbx)
    mov     %rdx, %rdi
    HEAP_ALLOC
    mov     %rax, S_RPC_BUF(%rbx)           /* 0: the bytes are skipped */
    jmp     1b
3:  mov     S_RPC_GOT(%rbx), %rax           /* the body */
    mov     %rax, X23(%rsp)
    mov     %r13, %rcx
    sub     %rax, %rcx
    mov     %r12, %rdx
    cmp     %rcx, %rdx
    cmova   %rcx, %rdx
    mov     %rdx, X24(%rsp)
    mov     S_RPC_BUF(%rbx), %rcx
    mov     %rcx, X25(%rsp)
    test    %rcx, %rcx
    jz      4f
    lea     (%r15,%rcx), %rdi
    add     %rax, %rdi
    mov     %rbp, %rsi
    COPY_PACKED 40
4:  mov     X24(%rsp), %rax
    add     %rax, %rbp
    sub     %rax, %r12
    add     X23(%rsp), %rax
    mov     %rax, S_RPC_GOT(%rbx)
    cmp     %r13, %rax
    jb      1b
    movq    $(0), S_RPC_LEN(%rbx)
    movq    $(0), S_RPC_GOT(%rbx)
    movq    $(0), S_RPC_BUF(%rbx)
    cmpq    $(0), X25(%rsp)
    je      1b
    mov     S_PEER(%rbx), %rdi
    mov     X25(%rsp), %rsi
    add     %r15, %rsi
    mov     %r13, %rdx
    call    libp2p_rpc_handle
    test    %rax, %rax
    jz      5f
    mov     X25(%rsp), %rax                 /* kept until the next step */
    lea     -HB_HEADER(%r15,%rax), %rcx
    mov     ST_KEPT_RPC(%r15), %rdx
    mov     %rdx, HB_NEXT(%rcx)
    mov     %rax, ST_KEPT_RPC(%r15)
    jmp     1b
5:  mov     X25(%rsp), %rdi
    mov     %rdi, 192(%rsp)
    mov     %r15, %rdi
    lea     192(%rsp), %rsi
    call    libp2p_heap_free
    jmp     1b
8:  ABORT_STREAM %rbx, LIBP2P_REASON_PROTOCOL
9:  LEAVE   160
END_FUNCTION libp2p_gossip_rx
.endm
.p2align 4
.space 592

/*
 * libp2p_rpc_handle(peer index, p, n) -> 1 when a PARTIAL action refers to
 * the bytes of the RPC, else 0: one whole RPC of a peer: subscriptions,
 * published messages, control and partial messages, in their order. A
 * graylisted peer is not heard; a field that is not well formed ends the
 * RPC. After the first RPC, the extensions of the peer are known.
 * rbx peer index, rbp p, r12 end, r13 peer, X23 result.
 */
.macro EMIT_RPC_HANDLE
LOCAL_FUNCTION libp2p_rpc_handle
    ENTER   80
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    movq    $(0), X23(%rsp)
    PEER_AT 32
    mov     %rax, %r13
    cmpl    $PS_CONNECTED, P_STATE(%r13)
    jne     9f
    mov     %r13, %rdi
    mov     %rdi, %rsi
    mov     %r15, %rdi
    lea     SC_NOW(%r14), %rdx
    lea     32(%rsp), %rcx
    call    libp2p_score
    movsd   32(%rsp), %xmm0
    movsd   (ST_CONFIG + LIBP2P_CFG_GRAYLIST_THRESHOLD)(%r15), %xmm1
    ucomisd %xmm0, %xmm1
    ja      8f
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 64, %rbp
    cmp     $(1), %rax
    jne     8f
    mov     %r8, %rbp
    cmp     $(2), %rcx
    jne     1b
    mov     %rdx, %r9
    mov     %rdi, %rdx
    mov     %rbx, %rdi
    cmp     $(1), %r9
    jne     2f
    sub     %r15, %rsi
    mov     %rdi, 64(%rsp)
    mov     %rsi, 72(%rsp)
    mov     %rdx, 80(%rsp)
    mov     %r15, %rdi
    lea     64(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_rpc_sub
    jmp     1b
2:  cmp     $(2), %r9
    jne     3f
    sub     %r15, %rsi
    mov     %rdi, 64(%rsp)
    mov     %rsi, 72(%rsp)
    mov     %rdx, 80(%rsp)
    mov     %r15, %rdi
    lea     64(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_rpc_msg
    jmp     1b
3:  cmp     $(3), %r9
    jne     4f
    call    libp2p_rpc_control
    jmp     1b
4:  cmp     $(10), %r9
    jne     1b
    sub     %r15, %rsi
    mov     %rdi, 64(%rsp)
    mov     %rsi, 72(%rsp)
    mov     %rdx, 80(%rsp)
    mov     %r15, %rdi
    lea     64(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     88(%rsp), %rcx
    call    libp2p_rpc_partial
    test    %rax, %rax
    jne     1b
    mov     88(%rsp), %rax
    or      %rax, X23(%rsp)
    jmp     1b
8:  orq     $PF_EXT_SEEN, P_FLAGS(%r13)     /* its extensions are known now */
9:  mov     X23(%rsp), %rax
    LEAVE   80
END_FUNCTION libp2p_rpc_handle
.endm

.p2align 4
.space 240

.p2align 4
.space 16

/* Append a PEER_TOPIC action. The request holds the handle and subscription bit.
 * Clear the final aligned word before writing the name and its length. */
LOCAL_FUNCTION libp2p_peer_topic
    UNWIND_END_PROLOGUE
    mov     T_LEN(%rsi), %rcx
    mov     %rcx, %rax
    add     $(LIBP2P_ACT_PT_TOPIC + 7), %rax
    and     $-8, %rax
    mov     8(%rdi), %r9
    mov     16(%rdi), %r10
    add     %r10, %r9
    mov     (%rdi), %r11
    sub     %r9, %r11
    cmp     %rax, %r11
    jb      8f
    add     %rdi, %r9
    mov     (%rdx), %r8
    mov     8(%rdx), %r11
    add     %rax, %r10
    mov     %r10, 16(%rdi)
    mov     %rax, (%r9)
    mov     $LIBP2P_ACTION_PEER_TOPIC, %r10d
    mov     %r10, 8(%r9)
    mov     %r8, 16(%r9)
    mov     %r11, 24(%r9)
    xor     %edx, %edx
    mov     %rdx, -8(%r9,%rax)
    mov     %rcx, 32(%r9)
    add     $T_NAME, %rsi
    add     $LIBP2P_ACT_PT_TOPIC, %r9
    mov     $0, %eax
1:  cmp     %rcx, %rax
    je      2f
    movzbq  (%rsi,%rax), %r8
    mov     %r8b, (%r9,%rax)
    add     $1, %rax
    jmp     1b
2:  xor     %eax, %eax
    ret
8:  mov     $1, %eax
    ret
END_FUNCTION libp2p_peer_topic

/* Preserve downstream verified code locations. */
.p2align 4
.space 480

.macro EMIT_RPC_SUB
/* libp2p_rpc_sub(state, request, actions, now) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_sub
    sub     $(648), %rsp
    UNWIND_ALLOC 648
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rsi, 24(%rsp)
    mov     %rdx, 32(%rsp)
    mov     %rcx, 40(%rsp)
    mov     0(%rsi), %r9
    mov     1328(%rdi), %r8
    add     %rdi, %r8
    mov     %r9, %r10
    mov     $(184), %r11
    imul    %r11, %r10
    add     %r10, %r8
    mov     0(%r8), %r10
    shl     $(32), %r10
    or      %r9, %r10
    mov     %r10, 48(%rsp)
    mov     8(%rsi), %r8
    mov     %r8, 56(%rsp)
    mov     16(%rsi), %r9
    mov     %r9, 64(%rsp)
    mov     $(0), %r10
    mov     %r10, 72(%rsp)
    mov     %r10, 80(%rsp)
    mov     %r10, 120(%rsp)
    mov     %r10, 128(%rsp)

/* Decode the next SubOpts field from the packet. */
830:
    mov     16(%rsp), %rdi
    mov     56(%rsp), %r8
    add     %r8, %rdi
    and     $(-8), %rdi
    and     $(7), %r8
    mov     %r8, 144(%rsp)
    mov     64(%rsp), %r9
    mov     %r9, 152(%rsp)
    lea     144(%rsp), %rsi
    call    libp2p_pb_next
    mov     144(%rsp), %r8
    cmp     $(0), %r8
    je      835f
    cmp     $(1), %r8
    jne     846f
    mov     56(%rsp), %r8
    mov     64(%rsp), %r9
    mov     184(%rsp), %r10
    sub     %r10, %r9
    mov     %r9, 64(%rsp)
    add     %r8, %r10
    mov     %r10, 56(%rsp)
    mov     152(%rsp), %r9
    mov     160(%rsp), %r10
    mov     168(%rsp), %r11
    cmp     $(2), %r9
    jne     831f
    cmp     $(2), %r10
    jne     830b
    add     %r11, %r8
    mov     %r8, 120(%rsp)
    mov     176(%rsp), %r11
    mov     %r11, 128(%rsp)
    jmp     830b

/* Ignore non-varint options. */
831:
    cmp     $(0), %r10
    jne     830b
    cmp     $(1), %r9
    jne     833f
    cmp     $(0), %r11
    je      832f
    mov     $(1), %r11

/* Store the subscription bit. */
832:
    mov     %r11, 72(%rsp)
    jmp     830b

/* A request also declares support. */
833:
    cmp     $(0), %r11
    je      830b
    cmp     $(3), %r9
    jne     834f
    mov     $(24), %r11
    mov     %r11, 80(%rsp)
    jmp     830b

/* Remember support without clearing requests. */
834:
    cmp     $(4), %r9
    jne     830b
    mov     80(%rsp), %r11
    or      $(16), %r11
    mov     %r11, 80(%rsp)
    jmp     830b

/* Require a topic of 1 to 256 bytes. */
835:
    mov     128(%rsp), %r10
    cmp     $(0), %r10
    je      846f
    cmp     $(257), %r10
    jae     846f
    mov     16(%rsp), %r8
    mov     120(%rsp), %r9
    add     %r9, %r8
    lea     208(%rsp), %r9
    mov     %r10, 192(%rsp)

/* Stage the topic in a private, aligned record. */
836:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     836b
    lea     208(%rsp), %rdi
    lea     192(%rsp), %rsi
    lea     200(%rsp), %rdx
    call    libp2p_hash
    mov     16(%rsp), %rdi
    lea     192(%rsp), %rsi
    lea     464(%rsp), %rdx
    call    libp2p_topic_find
    mov     464(%rsp), %r8
    cmp     $(-1), %r8
    jne     838f
    mov     72(%rsp), %r10
    cmp     $(0), %r10
    je      846f
    mov     16(%rsp), %rdi
    mov     1344(%rdi), %r9
    add     %rdi, %r9
    mov     1352(%rdi), %r10
    mov     $(0), %r8

/* Find the first unused topic row. */
837:
    cmp     $(0), %r10
    je      846f
    mov     0(%r9), %r11
    cmp     $(0), %r11
    je      838f
    add     $(456), %r9
    add     $(1), %r8
    sub     $(1), %r10
    jmp     837b

/* Compute the selected topic and peer membership addresses. */
838:
    mov     16(%rsp), %rdi
    mov     24(%rsp), %rsi
    mov     0(%rsi), %r9
    mov     1352(%rdi), %r10
    imul    %r10, %r9
    add     %r8, %r9
    shl     $(6), %r9
    mov     1360(%rdi), %r10
    add     %r10, %r9
    add     %rdi, %r9
    mov     %r9, 96(%rsp)
    mov     $(456), %r11
    imul    %r11, %r8
    mov     1344(%rdi), %r10
    add     %r10, %r8
    add     %rdi, %r8
    mov     %r8, 104(%rsp)
    mov     0(%r9), %r10
    and     $(1), %r10
    mov     72(%rsp), %r11
    cmp     %r11, %r10
    jne     839f
    cmp     $(0), %r11
    je      846f
    jmp     843f

/* Queue the transition before changing any state. */
839:
    mov     %r11, 56(%rsp)
    mov     32(%rsp), %rdi
    lea     176(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_peer_topic
    cmp     $(0), %rax
    jne     847f
    mov     72(%rsp), %r10
    cmp     $(0), %r10
    je      844f
    mov     464(%rsp), %r10
    cmp     $(-1), %r10
    jne     842f
    mov     104(%rsp), %r8
    mov     $(1), %r11
    mov     %r11, 0(%r8)
    mov     $(0), %r11
    mov     %r11, 8(%r8)
    mov     128(%rsp), %r10
    mov     %r10, 16(%r8)
    mov     200(%rsp), %r10
    mov     %r10, 24(%r8)
    mov     %r8, %r9
    add     $(32), %r9
    mov     $(53), %r10

/* Clear the name and counters of the new row. */
840:
    mov     %r11, 0(%r9)
    add     $(8), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     840b
    mov     %r8, %r9
    add     $(32), %r9
    lea     208(%rsp), %r8
    mov     128(%rsp), %r10

/* Copy the exact name into the new topic. */
841:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     841b

/* Count the new subscriber. */
842:
    mov     104(%rsp), %r8
    mov     312(%r8), %r9
    add     $(1), %r9
    mov     %r9, 312(%r8)

/* Replace the partial flags and set the subscribed bit. */
843:
    mov     96(%rsp), %r9
    mov     0(%r9), %r10
    and     $(-25), %r10
    mov     80(%rsp), %r11
    or      %r11, %r10
    or      $(1), %r10
    mov     %r10, 0(%r9)
    jmp     846f

/* Apply the mesh departure penalty when needed. */
844:
    mov     96(%rsp), %rdi
    mov     0(%rdi), %r10
    and     $(2), %r10
    cmp     $(0), %r10
    je      845f
    mov     104(%rsp), %rsi
    mov     40(%rsp), %rdx
    mov     16(%rsp), %rcx
    add     $(920), %rcx
    call    libp2p_mesh_remove

/* Drop membership and release an unreferenced topic. */
845:
    mov     96(%rsp), %rdi
    mov     104(%rsp), %rsi
    mov     0(%rdi), %r8
    mov     %r8, %r9
    shr     $(2), %r9
    and     $(1), %r9
    mov     296(%rsi), %r10
    sub     %r9, %r10
    mov     %r10, 296(%rsi)
    and     $(-32), %r8
    mov     %r8, 0(%rdi)
    mov     312(%rsi), %r9
    sub     $(1), %r9
    mov     %r9, 312(%rsi)
    mov     8(%rsi), %r8
    mov     288(%rsi), %r11
    or      %r11, %r8
    or      %r10, %r8
    or      %r9, %r8
    cmp     $(0), %r8
    jne     846f
    mov     %r8, 0(%rsi)

/* Return success. */
846:
    mov     $(0), %rax

/* On insufficient action space the node state is untouched. */
847:
    UNWIND_BEGIN_EPILOGUE
    add     $(648), %rsp
    UNWIND_FREE 648
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_rpc_sub
.endm
.p2align 4

.macro EMIT_RPC_MSG
/* libp2p_rpc_msg(state, request, actions, now) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_msg
    sub     $(648), %rsp
    UNWIND_ALLOC 648
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rsi, 24(%rsp)
    mov     %rdx, 32(%rsp)
    mov     %rcx, 40(%rsp)
    mov     0(%rsi), %r9
    mov     1328(%rdi), %r8
    add     %rdi, %r8
    mov     %r9, %r10
    mov     $(184), %r11
    imul    %r11, %r10
    add     %r10, %r8
    mov     0(%r8), %r10
    shl     $(32), %r10
    or      %r9, %r10
    mov     %r10, 48(%rsp)
    mov     8(%rsi), %r8
    mov     %r8, 56(%rsp)
    mov     16(%rsi), %r9
    mov     %r9, 64(%rsp)
    mov     $(0), %r10
    mov     %r10, 72(%rsp)
    mov     %r10, 80(%rsp)
    mov     %r10, 88(%rsp)
    mov     %r10, 120(%rsp)
    mov     %r10, 128(%rsp)

/* Read the next protobuf field. */
830:
    mov     16(%rsp), %rdi
    mov     56(%rsp), %r8
    add     %r8, %rdi
    and     $(-8), %rdi
    and     $(7), %r8
    mov     %r8, 144(%rsp)
    mov     64(%rsp), %r9
    mov     %r9, 152(%rsp)
    lea     144(%rsp), %rsi
    call    libp2p_pb_next
    mov     144(%rsp), %r8
    cmp     $(0), %r8
    je      833f
    cmp     $(1), %r8
    jne     844f
    mov     56(%rsp), %r8
    mov     64(%rsp), %r9
    mov     184(%rsp), %r10
    sub     %r10, %r9
    mov     %r9, 64(%rsp)
    add     %r8, %r10
    mov     %r10, 56(%rsp)
    mov     152(%rsp), %r9
    mov     160(%rsp), %r10
    mov     168(%rsp), %r11
    cmp     $(4), %r9
    jne     831f
    cmp     $(2), %r10
    jne     830b
    add     %r11, %r8
    mov     %r8, 120(%rsp)
    mov     176(%rsp), %r11
    mov     %r11, 128(%rsp)
    jmp     830b

/* Remember the last data field. */
831:
    cmp     $(2), %r9
    jne     832f
    cmp     $(2), %r10
    jne     830b
    add     %r11, %r8
    mov     %r8, 72(%rsp)
    mov     176(%rsp), %r11
    mov     %r11, 80(%rsp)
    jmp     830b

/* Reject signing fields under StrictNoSign. */
832:
    cmp     $(7), %r9
    jae     830b
    mov     $(1), %r11
    mov     %r11, 88(%rsp)
    jmp     830b

/* Require a topic of 1 to 256 bytes. */
833:
    mov     128(%rsp), %r10
    cmp     $(0), %r10
    je      844f
    cmp     $(257), %r10
    jae     844f
    mov     16(%rsp), %r8
    mov     120(%rsp), %r9
    add     %r9, %r8
    lea     208(%rsp), %r9
    mov     %r10, 192(%rsp)

/* Stage the topic for hashing and lookup. */
834:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     834b
    lea     208(%rsp), %rdi
    lea     192(%rsp), %rsi
    lea     200(%rsp), %rdx
    call    libp2p_hash
    mov     16(%rsp), %rdi
    lea     192(%rsp), %rsi
    lea     464(%rsp), %rdx
    call    libp2p_topic_find
    mov     464(%rsp), %r8
    cmp     $(-1), %r8
    je      844f
    mov     16(%rsp), %rdi
    mov     1344(%rdi), %r10
    add     %rdi, %r10
    mov     $(456), %r11
    imul    %r11, %r8
    add     %r8, %r10
    mov     8(%r10), %r11
    and     $(1), %r11
    cmp     $(0), %r11
    je      844f
    mov     88(%rsp), %r8
    cmp     $(0), %r8
    jne     835f
    mov     80(%rsp), %r8
    mov     696(%rdi), %r9
    cmp     %r8, %r9
    jae     836f

/* Count invalid messages for subscribed topics. */
835:
    mov     24(%rsp), %rsi
    mov     0(%rsi), %r8
    mov     %r8, 96(%rsp)
    mov     464(%rsp), %r8
    mov     %r8, 104(%rsp)
    mov     $(1), %r8
    mov     %r8, 112(%rsp)
    lea     96(%rsp), %rsi
    call    libp2p_score_invalid
    jmp     844f

/* Find a pending slot without modifying it. */
836:
    mov     1424(%rdi), %r9
    add     %rdi, %r9
    mov     1432(%rdi), %r10
    mov     $(0), %r8

/* Check the high half of the pending header. */
837:
    cmp     $(0), %r10
    je      844f
    mov     0(%r9), %r11
    mov     %r11, %rcx
    shr     $(32), %rcx
    cmp     $(0), %rcx
    je      838f
    add     $(96), %r9
    add     $(1), %r8
    sub     $(1), %r10
    jmp     837b

/* Check action capacity before allocating. */
838:
    mov     %r9, 96(%rsp)
    add     $(1), %r11
    shl     $(32), %r11
    or      %r8, %r11
    mov     %r11, 104(%rsp)
    mov     32(%rsp), %rsi
    mov     0(%rsi), %r8
    mov     8(%rsi), %r9
    mov     16(%rsi), %r10
    add     %r10, %r9
    sub     %r9, %r8
    mov     128(%rsp), %r11
    add     $(63), %r11
    and     $(-8), %r11
    mov     $(1), %rax
    cmp     %r11, %r8
    jae     839f
    jmp     845f

/* Save the action geometry and reserve heap space. */
839:
    add     %rsi, %r9
    mov     %r9, 480(%rsp)
    mov     %r11, 488(%rsp)
    add     %r11, %r10
    mov     %r10, 496(%rsp)
    mov     16(%rsp), %rdi
    lea     80(%rsp), %rsi
    lea     472(%rsp), %rdx
    call    libp2p_heap_alloc
    mov     472(%rsp), %r9
    cmp     $(0), %r9
    je      844f
    mov     16(%rsp), %r8
    add     %r8, %r9
    mov     80(%rsp), %r10
    cmp     $(0), %r10
    je      841f
    mov     72(%rsp), %r11
    add     %r11, %r8

/* Copy packet data to the allocation. */
840:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     840b

/* Initialize the pending request and generation. */
841:
    mov     96(%rsp), %r8
    mov     104(%rsp), %r9
    shr     $(32), %r9
    mov     $(1), %r10
    shl     $(32), %r10
    or      %r10, %r9
    mov     %r9, 0(%r8)
    mov     24(%rsp), %rsi
    mov     0(%rsi), %r9
    mov     %r9, 8(%r8)
    mov     464(%rsp), %r9
    mov     %r9, 16(%r8)
    mov     472(%rsp), %r9
    mov     %r9, 24(%r8)
    mov     80(%rsp), %r9
    mov     %r9, 32(%r8)
    mov     40(%rsp), %rsi
    mov     0(%rsi), %r9
    mov     %r9, 40(%r8)
    mov     $(0), %r9
    mov     %r9, 48(%r8)
    mov     %r9, 56(%r8)
    mov     %r9, 64(%r8)
    mov     %r9, 72(%r8)
    mov     %r9, 80(%r8)
    mov     %r9, 88(%r8)

/* Write MESSAGE and zero the final word before copying. */
842:
    mov     32(%rsp), %rsi
    mov     496(%rsp), %r9
    mov     %r9, 16(%rsi)
    mov     480(%rsp), %r8
    mov     488(%rsp), %r10
    mov     %r10, 0(%r8)
    mov     $(16), %r9
    mov     %r9, 8(%r8)
    mov     104(%rsp), %r9
    mov     %r9, 16(%r8)
    mov     48(%rsp), %r9
    mov     %r9, 24(%r8)
    mov     472(%rsp), %r9
    mov     %r9, 32(%r8)
    mov     80(%rsp), %r9
    mov     %r9, 40(%r8)
    mov     128(%rsp), %r9
    mov     %r9, 48(%r8)
    add     %r8, %r10
    mov     $(0), %r9
    sub     $(8), %r10
    mov     %r9, 0(%r10)
    mov     %r8, %r9
    add     $(56), %r9
    lea     208(%rsp), %r8
    mov     128(%rsp), %r10

/* Copy the topic into the action. */
843:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     843b

/* Return success. */
844:
    mov     $(0), %rax

/* Report capacity failure without modifying state. */
845:
    UNWIND_BEGIN_EPILOGUE
    add     $(648), %rsp
    UNWIND_FREE 648
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_rpc_msg
.endm
.p2align 4
.space 1632

/* Keep the reviewed code after the larger IHAVE request setup in place. */
.p2align 4



.p2align 4
.space 208

.macro EMIT_RPC_PARTIAL
/* libp2p_rpc_partial(state, request, actions, retained) -> status.
 * The request holds the peer index, state-relative RPC offset and length. */
LOCAL_FUNCTION libp2p_rpc_partial
    sub     $(504), %rsp
    UNWIND_ALLOC 504
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rsi, 24(%rsp)
    mov     %rdx, 32(%rsp)
    mov     %rcx, 40(%rsp)
    mov     1216(%rdi), %r8
    cmp     $(0), %r8
    je      841f
    mov     0(%rsi), %r9
    mov     1328(%rdi), %r8
    add     %rdi, %r8
    mov     %r9, %r10
    mov     $(184), %r11
    imul    %r11, %r10
    add     %r10, %r8
    mov     72(%r8), %r11
    and     $(64), %r11
    cmp     $(0), %r11
    je      841f
    mov     0(%r8), %r10
    shl     $(32), %r10
    or      %r9, %r10
    mov     %r10, 48(%rsp)
    mov     8(%rsi), %r8
    mov     %r8, 56(%rsp)
    mov     16(%rsi), %r9
    mov     %r9, 64(%rsp)
    mov     $(0), %r10
    mov     %r10, 72(%rsp)
    mov     %r10, 80(%rsp)
    mov     %r10, 88(%rsp)
    mov     %r10, 96(%rsp)
    mov     %r10, 104(%rsp)
    mov     %r10, 112(%rsp)
    mov     %r10, 120(%rsp)
    mov     %r10, 128(%rsp)
    mov     %r10, 136(%rsp)

/* Read one protobuf field from the unconsumed slice. */
830:
    mov     16(%rsp), %rdi
    mov     56(%rsp), %r8
    add     %r8, %rdi
    and     $(-8), %rdi
    and     $(7), %r8
    mov     %r8, 144(%rsp)
    mov     64(%rsp), %r9
    mov     %r9, 152(%rsp)
    lea     144(%rsp), %rsi
    call    libp2p_pb_next
    mov     144(%rsp), %r8
    cmp     $(0), %r8
    je      834f
    cmp     $(1), %r8
    jne     841f
    mov     56(%rsp), %r8
    mov     64(%rsp), %r9
    mov     184(%rsp), %r10
    sub     %r10, %r9
    mov     %r9, 64(%rsp)
    add     %r8, %r10
    mov     %r10, 56(%rsp)
    mov     160(%rsp), %r9
    cmp     $(2), %r9
    jne     830b
    mov     152(%rsp), %r9
    mov     168(%rsp), %r10
    add     %r10, %r8
    mov     176(%rsp), %r11
    cmp     $(1), %r9
    je      831f
    cmp     $(2), %r9
    je      832f
    cmp     $(3), %r9
    je      833f
    cmp     $(4), %r9
    jne     830b
    mov     %r8, 104(%rsp)
    mov     %r11, 112(%rsp)
    jmp     830b

/* Retain the last topic. */
831:
    mov     %r8, 120(%rsp)
    mov     %r11, 128(%rsp)
    jmp     830b

/* Retain the last group. */
832:
    mov     %r8, 72(%rsp)
    mov     %r11, 80(%rsp)
    jmp     830b

/* Retain the last message. */
833:
    mov     %r8, 88(%rsp)
    mov     %r11, 96(%rsp)
    jmp     830b

/* Require a group field and a topic of 1 to 256 bytes. */
834:
    mov     72(%rsp), %r9
    cmp     $(0), %r9
    je      841f
    mov     128(%rsp), %r10
    cmp     $(0), %r10
    je      841f
    cmp     $(257), %r10
    jae     841f
    mov     16(%rsp), %r8
    mov     120(%rsp), %r9
    add     %r9, %r8
    lea     208(%rsp), %r9
    mov     %r10, 192(%rsp)

/* Copy the topic into the aligned lookup key. */
835:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     835b
    lea     208(%rsp), %rdi
    lea     192(%rsp), %rsi
    lea     200(%rsp), %rdx
    call    libp2p_hash
    mov     16(%rsp), %rdi
    lea     192(%rsp), %rsi
    lea     464(%rsp), %rdx
    call    libp2p_topic_find
    mov     464(%rsp), %r8
    cmp     $(-1), %r8
    je      836f
    mov     16(%rsp), %rdi
    mov     24(%rsp), %rsi
    mov     0(%rsi), %r9
    mov     1352(%rdi), %r10
    imul    %r10, %r9
    add     %r8, %r9
    shl     $(6), %r9
    mov     1360(%rdi), %r10
    add     %r10, %r9
    add     %rdi, %r9
    mov     0(%r9), %r10
    shr     $(3), %r10
    and     $(3), %r10
    mov     %r10, 136(%rsp)
    mov     $(456), %r11
    imul    %r11, %r8
    mov     1344(%rdi), %r9
    add     %r9, %r8
    add     %rdi, %r8
    mov     8(%r8), %r9
    and     $(4), %r9
    cmp     $(0), %r9
    jne     837f

/* Ignore messages on topics without a local request. */
836:
    mov     $(0), %r10
    mov     %r10, 96(%rsp)

/* Reserve the action only if metadata or a message remains. */
837:
    mov     112(%rsp), %r8
    mov     96(%rsp), %r9
    or      %r9, %r8
    cmp     $(0), %r8
    je      841f
    mov     32(%rsp), %rdi
    mov     8(%rdi), %r8
    mov     16(%rdi), %r9
    add     %r9, %r8
    add     %rdi, %r8
    mov     %r8, 488(%rsp)
    mov     128(%rsp), %r8
    add     $(95), %r8
    and     $(-8), %r8
    mov     %r8, 472(%rsp)
    mov     $(20), %r10
    mov     %r10, 480(%rsp)
    lea     472(%rsp), %rsi
    call    libp2p_action
    cmp     $(0), %rax
    jne     843f
    mov     488(%rsp), %r8
    mov     48(%rsp), %r10
    mov     %r10, 16(%r8)
    mov     136(%rsp), %r10
    mov     %r10, 24(%r8)
    mov     128(%rsp), %r10
    mov     %r10, 32(%r8)
    mov     72(%rsp), %r10
    mov     %r10, 40(%r8)
    mov     80(%rsp), %r10
    mov     %r10, 48(%r8)
    mov     112(%rsp), %r10
    mov     %r10, 64(%r8)
    cmp     $(0), %r10
    je      838f
    mov     104(%rsp), %r11
    mov     %r11, 56(%r8)

/* A zero length leaves the metadata offset cleared. */
838:
    mov     96(%rsp), %r10
    mov     %r10, 80(%r8)
    cmp     $(0), %r10
    je      839f
    mov     88(%rsp), %r11
    mov     %r11, 72(%r8)

/* A zero length leaves the message offset cleared. */
839:
    mov     %r8, %r9
    add     $(88), %r9
    lea     208(%rsp), %r8
    mov     128(%rsp), %r10

/* Append the exact topic bytes to the record. */
840:
    movzbq  0(%r8), %r11
    movb    %r11b, 0(%r9)
    add     $(1), %r8
    add     $(1), %r9
    sub     $(1), %r10
    cmp     $(0), %r10
    jne     840b
    mov     $(1), %r10
    jmp     842f

/* No action refers to the RPC. */
841:
    mov     $(0), %r10

/* Publish the retention decision and return success. */
842:
    mov     40(%rsp), %rcx
    mov     %r10, 0(%rcx)
    mov     $(0), %rax

/* A failed reservation returns its status without publishing output. */
843:
    UNWIND_BEGIN_EPILOGUE
    add     $(504), %rsp
    UNWIND_FREE 504
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_rpc_partial
.endm

.p2align 4
.space 1344

/*
 * libp2p_backoff_secs(ms, seconds): two aligned little-endian u64 words.
 * High-half reciprocal multiply gives floor((ms >> 3) / 125).
 * Increment when 1000 times the quotient differs from ms.
 */
LOCAL_FUNCTION libp2p_backoff_secs
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     %r8, %rax
    shr     $3, %rax
    movabs  $0x20c49ba5e353f7cf, %rcx
    mul     %rcx
    shr     $4, %rdx
    imul    $1000, %rdx, %rcx
    xor     %eax, %eax
    cmp     %r8, %rcx
    setne   %al
    add     %rdx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_backoff_secs

/* libp2p_prune_to(state, request) -> status.
 * Read the peer and topic indices, current time and backoff in milliseconds.
 * Keep both converted seconds and the PRUNE record on our private stack. */
.macro PRUNE_TO
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 48(%rsp)
    mov     %rdx, 56(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_prune_to
.endm
LOCAL_FUNCTION libp2p_prune_to
    sub     $(104), %rsp
    UNWIND_ALLOC 104
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %rdx
    mov     ST_TOPIC_COUNT(%rdi), %r8
    imul    %rax, %r8
    add     %rcx, %r8
    imul    $(64), %r8, %r8
    add     ST_PT_OFF(%rdi), %r8
    add     %rdi, %r8
    imul    $P_SIZE, %rax, %r9
    add     ST_PEER_OFF(%rdi), %r9
    imul    $T_SIZE, %rcx, %r10
    add     ST_TOPIC_OFF(%rdi), %r10
    mov     24(%rsi), %r11
    mov     PT_BACKOFF(%r8), %rax
    add     %r11, %rdx
    cmp     %rdx, %rax
    cmova   %rax, %rdx
    mov     %rdx, PT_BACKOFF(%r8)
    mov     %r9, 64(%rsp)
    mov     %r10, 72(%rsp)
    mov     %r11, 16(%rsp)
    lea     16(%rsp), %rdi
    lea     88(%rsp), %rsi
    call    libp2p_backoff_secs
    mov     (%rsp), %rdi
    lea     24(%rsp), %rsi
    call    libp2p_gs_send_prune
    UNWIND_BEGIN_EPILOGUE
    add     $(104), %rsp
    UNWIND_FREE 104
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_prune_to
.p2align 4
.space 112

/* Prepare the mesh request in 64 bytes of private frame storage. */
.macro JOIN_MESH
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_mesh_add
.endm

/*
 * libp2p_ctl_graft(peer index, p, n): a GRAFT. Ignored for a topic we do not
 * subscribe to or a peer already in the mesh. Within a backoff it costs a
 * behaviour penalty (two within graft_flood of the PRUNE) and gets PRUNE;
 * a negative score, or a full mesh and an inbound peer, also get PRUNE.
 * Otherwise the peer joins the mesh.
 * rbx peer index, rbp topic, r12 topic index, r13 entry, X23 now, X24 peer.
 */
LOCAL_FUNCTION libp2p_ctl_graft
    ENTER   368
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rbp, %rdi
    and     $(-8), %rdi
    mov     %rbp, %rax
    and     $(7), %rax
    mov     %rax, 32(%rsp)
    mov     %rdx, 40(%rsp)
    movq    $(1), 48(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_field_bytes
    mov     32(%rsp), %rax
    mov     40(%rsp), %rsi
    test    %rax, %rax
    jz      9f
    lea     (%rbp,%rax), %rdi
    FIND_TOPIC 112
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbp
    testq   $TF_SUBSCRIBED, T_FLAGS(%rbp)
    jz      9f
    mov     %rbp, %rdi
    TOPIC_IDX 64
    mov     %rax, %r12
    mov     %rbx, %rdi
    mov     %r12, %rsi
    PEER_TOPIC_AT 80
    mov     %rax, %r13
    testq   $PTF_MESH, PT_FLAGS(%r13)
    jnz     9f
    mov     SC_NOW(%r14), %rax
    mov     %rax, X23(%rsp)
    cmp     PT_BACKOFF(%r13), %rax
    jae     2f
    mov     %rbx, %rdi                      /* within the backoff */
    PEER_AT 32
    mov     %rax, X24(%rsp)
    mov     %rax, %rdi
    add     $P_BEHAVIOUR, %rdi
    lea     .Llibp2p_penalty_one(%rip), %rsi
    call    libp2p_behaviour_penalty
    mov     PT_BACKOFF(%r13), %rax
    sub     (ST_CONFIG + LIBP2P_CFG_PRUNE_BACKOFF_MS)(%r15), %rax
    add     (ST_CONFIG + LIBP2P_CFG_GRAFT_FLOOD_MS)(%r15), %rax
    cmp     %rax, X23(%rsp)
    jae     8f
    mov     X24(%rsp), %rdi
    add     $P_BEHAVIOUR, %rdi
    lea     .Llibp2p_penalty_one(%rip), %rsi
    call    libp2p_behaviour_penalty
    jmp     8f
2:  mov     %rbx, %rdi
    PEER_AT 32
    mov     %rax, X24(%rsp)
    mov     %rax, %rdi
    mov     %rdi, %rsi
    mov     %r15, %rdi
    lea     SC_NOW(%r14), %rdx
    lea     32(%rsp), %rcx
    call    libp2p_score
    movsd   32(%rsp), %xmm0
    xorpd   %xmm1, %xmm1
    ucomisd %xmm0, %xmm1
    ja      8f
    mov     T_MESH(%rbp), %rax
    cmp     (ST_CONFIG + LIBP2P_CFG_D_HIGH)(%r15), %rax
    jb      3f
    mov     X24(%rsp), %rax
    testq   $PF_OUTBOUND, P_FLAGS(%rax)
    jz      8f
3:  mov     %rbx, %rdi
    mov     %r12, %rsi
    JOIN_MESH
    jmp     9f
8:  mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     (ST_CONFIG + LIBP2P_CFG_PRUNE_BACKOFF_MS)(%r15), %rdx
    PRUNE_TO
9:  LEAVE   368
END_FUNCTION libp2p_ctl_graft

/* libp2p_ctl_prune(input, request, topics, cells) -> status.
 * Decode the last name and backoff, then compare occupied topic names.
 * The request holds byte offset, length, topic count, default, now and scoring.
 * The peer's cells are in the same order as the topic records. */
.macro EMIT_CTL_PRUNE
LOCAL_FUNCTION libp2p_ctl_prune
    sub     $(136), %rsp
    UNWIND_ALLOC 136
    UNWIND_END_PROLOGUE
    mov     %rsi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    add     0(%rsi), %rdi
    mov     %rdi, 40(%rsp)
    mov     8(%rsi), %r8
    mov     %r8, 48(%rsp)
    movq    $(0), 56(%rsp)
    movq    $(-1), 64(%rsp)
    mov     24(%rsi), %r8
    mov     %r8, 72(%rsp)
1:  mov     40(%rsp), %rdi
    mov     48(%rsp), %r8
    mov     %rdi, %r9
    and     $(-8), %rdi
    and     $(7), %r9
    mov     %r9, 80(%rsp)
    mov     %r8, 88(%rsp)
    lea     80(%rsp), %rsi
    call    libp2p_pb_next
    mov     80(%rsp), %rax
    cmp     $(1), %rax
    jne     4f
    mov     40(%rsp), %rdi
    mov     48(%rsp), %r8
    mov     120(%rsp), %r9
    lea     (%rdi,%r9), %r10
    mov     %r10, 40(%rsp)
    sub     %r9, %r8
    mov     %r8, 48(%rsp)
    mov     88(%rsp), %r8
    mov     96(%rsp), %r9
    mov     104(%rsp), %r10
    cmp     $(1), %r8
    jne     2f
    cmp     $(2), %r9
    jne     1b
    add     %rdi, %r10
    mov     %r10, 56(%rsp)
    mov     112(%rsp), %r10
    mov     %r10, 64(%rsp)
    jmp     1b
2:  cmp     $(3), %r8
    jne     1b
    test    %r9, %r9
    jne     1b
    cmp     $(86400), %r10
    jb      3f
    mov     $(86400), %r10
3:  mov     $(1000), %r9
    imul    %r9, %r10
    mov     %r10, 72(%rsp)
    jmp     1b
4:  mov     64(%rsp), %r8
    cmp     $(257), %r8
    jae     9f
    mov     56(%rsp), %r9
    mov     16(%rsp), %r10
    mov     16(%r10), %r10
    mov     24(%rsp), %rsi
    mov     32(%rsp), %rdi
5:  test    %r10, %r10
    je      9f
    mov     T_USED(%rsi), %rax
    test    %rax, %rax
    je      7f
    mov     T_LEN(%rsi), %rax
    cmp     %r8, %rax
    jne     7f
    lea     T_NAME(%rsi), %rdx
    xor     %ecx, %ecx
6:  cmp     %r8, %rcx
    je      8f
    movzbl  (%r9,%rcx), %eax
    movzbl  (%rdx,%rcx), %r11d
    cmp     %r11, %rax
    jne     7f
    add     $(1), %rcx
    jmp     6b
7:  add     $(64), %rdi
    add     $T_SIZE, %rsi
    sub     $(1), %r10
    jmp     5b
8:  mov     %rdi, 32(%rsp)
    mov     PT_FLAGS(%rdi), %rax
    and     $PTF_MESH, %rax
    je      81f
    mov     16(%rsp), %rdx
    add     $(32), %rdx
    lea     8(%rdx), %rcx
    call    libp2p_mesh_remove
81: mov     32(%rsp), %rdi
    mov     16(%rsp), %rsi
    mov     32(%rsi), %rsi
    add     72(%rsp), %rsi
    mov     PT_BACKOFF(%rdi), %rdx
    cmp     %rsi, %rdx
    jae     9f
    mov     %rsi, PT_BACKOFF(%rdi)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(136), %rsp
    UNWIND_FREE 136
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_ctl_prune
.endm

.p2align 4
.space 384

/* Stage the packed ID and cache geometry in 88 bytes of caller stack. */
.macro FIND_CACHE off, metadata, lookup
    cmp     $LIBP2P_MAX_MSG_ID, %rsi
    ja      73f
    mov     %rsi, (\off + 40)(%rsp)
    lea     (\off + 48)(%rsp), %rdx
    xor     %ecx, %ecx
71: cmp     %rsi, %rcx
    jae     72f
    mov     (%rdi,%rcx), %al
    mov     %al, (%rdx,%rcx)
    inc     %rcx
    jmp     71b
72: mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 8)(%rsp), %rdx
    lea     (\off + 16)(%rsp), %rcx
    lea     (\off + 24)(%rsp), %r8
    call    \metadata
    lea     (\off + 48)(%rsp), %rdi
    lea     (\off + 40)(%rsp), %rsi
    lea     (\off + 32)(%rsp), %rdx
    call    libp2p_hash
    mov     (\off + 32)(%rsp), %rax
    xor     %edx, %edx
    divq    (\off + 8)(%rsp)
    mov     %rdx, (\off + 32)(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 80)(%rsp), %rdx
    call    \lookup
    mov     (\off + 80)(%rsp), %rax
    test    %rax, %rax
    jz      74f
    add     %r15, %rax
    jmp     74f
73: xor     %eax, %eax
74:
.endm

/*
 * libp2p_ctl_ihave(peer index, p, n): an IHAVE. Heard only from a peer at or
 * above gossip_threshold, at most max_ihave_messages times and
 * max_ihave_length IDs in a heartbeat, for a topic we subscribe to. The IDs
 * not seen go back as one IWANT, and one of them, at random, becomes a
 * promise.
 * rbx peer index, rbp p, r12 end, r13 peer, X23 list, X24 count, X25 room,
 * X26 topic; 32(%rsp) and 40(%rsp) an ID and its length.
 */
.macro EMIT_CTL_IHAVE
LOCAL_FUNCTION libp2p_ctl_ihave
    ENTER   400
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    PEER_AT (32 + 16)
    mov     %rax, %r13
    mov     %rax, %rdi
    mov     %rdi, %rsi
    mov     %r15, %rdi
    lea     SC_NOW(%r14), %rdx
    lea     48(%rsp), %rcx
    call    libp2p_score
    movsd   48(%rsp), %xmm0
    movsd   (ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)(%r15), %xmm1
    ucomisd %xmm0, %xmm1
    ja      9f
    mov     P_IHAVE_COUNT(%r13), %rax
    inc     %rax
    mov     %rax, P_IHAVE_COUNT(%r13)
    cmp     (ST_CONFIG + LIBP2P_CFG_MAX_IHAVE_MESSAGES)(%r15), %rax
    ja      9f
    mov     (ST_CONFIG + LIBP2P_CFG_MAX_IHAVE_LENGTH)(%r15), %rax
    sub     P_IHAVE_IDS(%r13), %rax
    jbe     9f
    mov     %rax, X25(%rsp)
    mov     %r12, %rdx
    sub     %rbp, %rdx
    mov     %rbp, %rdi
    and     $(-8), %rdi
    mov     %rbp, %rax
    and     $(7), %rax
    mov     %rax, 32(%rsp)
    mov     %rdx, 40(%rsp)
    movq    $(1), 48(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_field_bytes
    mov     32(%rsp), %rax
    mov     40(%rsp), %rsi
    test    %rax, %rax
    jz      9f
    lea     (%rbp,%rax), %rdi
    FIND_TOPIC 96
    test    %rax, %rax
    jz      9f
    mov     %rax, X26(%rsp)
    testq   $TF_SUBSCRIBED, T_FLAGS(%rax)
    jz      9f
    SCR     %rax, SC_IDS
    mov     %rax, X23(%rsp)
    movq    $(0), X24(%rsp)
1:  mov     X24(%rsp), %rax
    cmp     X25(%rsp), %rax
    jae     3f
    cmp     $(SC_IDS_SIZE / 16), %rax
    jae     3f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 384, %rbp
    cmp     $(1), %rax
    jne     3f
    mov     %r8, %rbp
    cmp     $(2), %rdx
    jne     1b
    cmp     $(2), %rcx
    jne     1b
    test    %rdi, %rdi
    jz      1b
    cmp     $LIBP2P_MAX_MSG_ID, %rdi
    ja      1b
    mov     %rsi, 32(%rsp)
    mov     %rdi, 40(%rsp)
    mov     %rdi, %rax
    mov     %rsi, %rdi
    mov     %rax, %rsi
    FIND_CACHE 96, libp2p_seen_args, libp2p_seen_find
    test    %rax, %rax
    jnz     1b
    mov     X24(%rsp), %rax
    shl     $(4), %rax
    add     X23(%rsp), %rax
    mov     32(%rsp), %rcx
    mov     %rcx, (%rax)
    mov     40(%rsp), %rcx
    mov     %rcx, 8(%rax)
    incq    X24(%rsp)
    jmp     1b
3:  cmpq    $(0), X24(%rsp)
    je      9f
    mov     X24(%rsp), %rax
    add     %rax, P_IHAVE_IDS(%r13)
    mov     %r13, %rdi
    mov     X26(%rsp), %rsi
    mov     X23(%rsp), %rdx
    mov     X24(%rsp), %rcx
    SEND_IDS 2, SC_LIST
    lea     X24(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdi
    call    libp2p_random_below
    mov     X24(%rsp), %rax
    shl     $(4), %rax
    add     X23(%rsp), %rax
    mov     (%rax), %rsi
    mov     8(%rax), %rdx
    /* Copy only the validated ID from the borrowed protobuf slice. */
    mov     %rbx, 32(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 40(%rsp)
    mov     %rdx, 48(%rsp)
    xor     %eax, %eax
    mov     %rax, 56(%rsp)
    mov     %rax, 64(%rsp)
    mov     %rax, 72(%rsp)
    mov     %rax, 80(%rsp)
    CFG     %rax, LIBP2P_CFG_IWANT_FOLLOWUP_MS
    mov     %rax, 88(%rsp)
    lea     56(%rsp), %rdi
4:  mov     (%rsi), %al
    mov     %al, (%rdi)
    inc     %rsi
    inc     %rdi
    dec     %rdx
    jne     4b
    lea     32(%rsp), %rdi
    TABLE   %rsi, ST_PROMISE_OFF
    call    libp2p_promise_add
9:  LEAVE   400
END_FUNCTION libp2p_ctl_ihave
.endm

.p2align 4
.space 944

/*
 * libp2p_ctl_iwant(peer index, p, n): an IWANT from a peer at or above
 * gossip_threshold: each message still in the cache goes to it, at most
 * retransmission times, unless the peer sent IDONTWANT for it.
 * rbx peer index, rbp p, r12 end, r13 peer, X23 entry.
 */
.macro EMIT_CTL_IWANT
LOCAL_FUNCTION libp2p_ctl_iwant
    ENTER   144
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    PEER_AT 32
    mov     %rax, %r13
    mov     %rax, %rdi
    mov     %rdi, %rsi
    mov     %r15, %rdi
    lea     SC_NOW(%r14), %rdx
    lea     32(%rsp), %rcx
    call    libp2p_score
    movsd   32(%rsp), %xmm0
    movsd   (ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)(%r15), %xmm1
    ucomisd %xmm0, %xmm1
    ja      9f
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 128, %rbp
    cmp     $(1), %rax
    jne     9f
    mov     %r8, %rbp
    cmp     $(1), %rdx
    jne     1b
    cmp     $(2), %rcx
    jne     1b
    mov     %rdi, %rax
    mov     %rsi, %rdi
    mov     %rax, %rsi
    FIND_CACHE 32, libp2p_mc_args, libp2p_mc_find
    test    %rax, %rax
    jz      1b
    mov     %rax, X23(%rsp)
    mov     %rbx, %rdi
    lea     MC_ID(%rax), %rsi
    mov     MC_ID_LEN(%rax), %rdx
    mov     %rdi, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rdx
    call    libp2p_dontwant
    mov     32(%rsp), %rax
    test    %rax, %rax
    jnz     1b
    mov     (ST_CONFIG + LIBP2P_CFG_RETRANSMISSION)(%r15), %rax
    mov     %rbx, 32(%rsp)
    mov     %rax, 40(%rsp)
    mov     X23(%rsp), %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_mc_sent
    cmpq    $(0), 48(%rsp)
    je      1b
    mov     X23(%rsp), %rax
    mov     MC_TOPIC(%rax), %rdi
    TOPIC_AT 32
    mov     %rax, %rsi
    mov     %r13, %rdi
    mov     X23(%rsp), %rax
    mov     MC_DATA(%rax), %rdx
    mov     MC_DATA_LEN(%rax), %rcx
    sub     %r15, %rdi
    sub     %r15, %rsi
    mov     %rdi, 72(%rsp)
    mov     %rsi, 80(%rsp)
    mov     %rcx, 88(%rsp)
    mov     %rdx, 96(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gs_send_msg
    jmp     1b
9:  LEAVE   144
END_FUNCTION libp2p_ctl_iwant
.endm
.p2align 4
.space 64


.p2align 4
.space 624

/* ---------------------------------------------------------------- Mesh */

/* libp2p_mesh_add(state, request) -> status.
 * The 64-byte record starts with peer index, topic index and current time.
 * Publish both slot offsets in the same record and call GRAFT. */
LOCAL_FUNCTION libp2p_mesh_add
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %rdx
    mov     ST_TOPIC_COUNT(%rdi), %r8
    imul    %rax, %r8
    add     %rcx, %r8
    imul    $(64), %r8, %r8
    add     ST_PT_OFF(%rdi), %r8
    add     %rdi, %r8
    imul    $P_SIZE, %rax, %r9
    add     ST_PEER_OFF(%rdi), %r9
    imul    $T_SIZE, %rcx, %r10
    add     ST_TOPIC_OFF(%rdi), %r10
    mov     %r10, %r11
    add     %rdi, %r11
    mov     PT_FLAGS(%r8), %rax
    or      $PTF_MESH, %rax
    mov     T_MESH(%r11), %rcx
    add     $(1), %rcx
    mov     %rax, PT_FLAGS(%r8)
    mov     %rdx, PT_GRAFT_TIME(%r8)
    mov     %rcx, T_MESH(%r11)
    mov     %r9, 40(%rsi)
    mov     %r10, 48(%rsi)
    call    libp2p_gs_send_graft
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mesh_add
.p2align 4
.space 144

/* libp2p_mesh_remove(cell, topic, now, scoring) -> status.
 * Charge the penalty before clearing membership and decrementing the count. */
LOCAL_FUNCTION libp2p_mesh_remove
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    call    libp2p_score_mesh_leave
    mov     (%rsp), %rdx
    mov     8(%rsp), %rcx
    mov     PT_FLAGS(%rdx), %r8
    and     $~PTF_MESH, %r8
    mov     %r8, PT_FLAGS(%rdx)
    mov     T_MESH(%rcx), %r8
    sub     $1, %r8
    mov     %r8, T_MESH(%rcx)
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mesh_remove
.p2align 4
.space 112

/* libp2p_candidates(peers, column, transfer, list) -> status 0.
 * Scan the peer records and one topic column in peer order. Comparing
 * the integer keys rejects only a strictly lower, ordered score. */
.set CAND_BACKOFF, 0x100
.set CAND_OUTBOUND, 0x200               /* need: outbound peers only */
.macro EMIT_CANDIDATES
LOCAL_FUNCTION libp2p_candidates
    UNWIND_END_PROLOGUE
    mov     $(0), %r8d
    mov     $(0), %r9d
1:  mov     (%rdx), %rax
    cmp     %rax, %r8
    jae     9f
    mov     P_STATE(%rdi), %r10d
    cmp     $PS_CONNECTED, %r10
    jne     2f
    mov     P_FLAGS(%rdi), %r10
    test    $PF_GOSSIP, %r10
    je      2f
    mov     P_GS_OUT(%rdi), %r11
    cmp     $(-1), %r11
    je      2f
    mov     16(%rdx), %r11
    test    $CAND_OUTBOUND, %r11
    je      3f
    test    $PF_OUTBOUND, %r10
    je      2f
3:  mov     PT_FLAGS(%rsi), %r10
    mov     16(%rdx), %r11
    or      $PTF_SUBSCRIBED, %r11
    and     $(0xff), %r11
    mov     %r10, %rax
    and     %r11, %rax
    cmp     %r11, %rax
    jne     2f
    mov     24(%rdx), %r11
    mov     %r11, %rax
    and     $(0xff), %rax
    test    %rax, %r10
    jne     2f
    test    $CAND_BACKOFF, %r11
    je      4f
    mov     PT_BACKOFF(%rsi), %r10
    mov     40(%rdx), %r11
    cmp     %r10, %r11
    jb      2f
4:  mov     P_SCORE(%rdi), %r10
    movabs  $(0x8000000000000000), %rax
    cmp     %rax, %r10
    jb      11f
    movabs  $(0xfff0000000000000), %rax
    cmp     %r10, %rax
    jb      12f
    mov     $(0), %eax
    sub     %r10, %rax
    mov     %rax, %r10
    jmp     13f
11: movabs  $(0x7ff0000000000000), %rax
    cmp     %r10, %rax
    jb      12f
    movabs  $(0x8000000000000000), %rax
    add     %rax, %r10
    jmp     13f
12: mov     $(-1), %r10
13:
    mov     32(%rdx), %r11
    movabs  $(0x8000000000000000), %rax
    cmp     %rax, %r11
    jb      21f
    movabs  $(0xfff0000000000000), %rax
    cmp     %r11, %rax
    jb      22f
    mov     $(0), %eax
    sub     %r11, %rax
    mov     %rax, %r11
    jmp     23f
21: movabs  $(0x7ff0000000000000), %rax
    cmp     %r11, %rax
    jb      22f
    movabs  $(0x8000000000000000), %rax
    add     %rax, %r11
    jmp     23f
22: mov     $(0), %r11
23:
    cmp     %r11, %r10
    jb      2f
    mov     %r8d, (%rcx,%r9,4)
    add     $(1), %r9
2:  add     $(1), %r8
    add     $P_SIZE, %rdi
    mov     8(%rdx), %rax
    add     %rax, %rsi
    jmp     1b
9:  mov     %r9, (%rdx)
    mov     $(0), %eax
    ret
END_FUNCTION libp2p_candidates
.endm
.p2align 4
.space 352

/* libp2p_shuffle(list, range, drbg) -> status.
 * The range holds the first u32 index and count. Keep the list pointer
 * aligned even when the protected prefix contains an odd number of peers. */
LOCAL_FUNCTION libp2p_shuffle
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    lea     (%rdi,%rax,4), %rax
    mov     %rdx, 8(%rsp)
    mov     %rax, 16(%rsp)
1:  cmp     $1, %rcx
    jbe     9f
    mov     %rcx, (%rsp)
    sub     $1, %rcx
    mov     %rcx, 24(%rsp)
    mov     8(%rsp), %rdi
    mov     %rsp, %rsi
    call    libp2p_random_below
    mov     (%rsp), %rdx
    mov     16(%rsp), %rax
    mov     24(%rsp), %rcx
    movl    (%rax,%rdx,4), %r8d
    movl    (%rax,%rcx,4), %r9d
    movl    %r9d, (%rax,%rdx,4)
    movl    %r8d, (%rax,%rcx,4)
    jmp     1b
9:  mov     $0, %rax
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shuffle

/* ---------------------------------------------------------------- Application events */

/* libp2p_on_subscribe(event): SUBSCRIBE: libp2p_subscribe, the partial flags kept. */
LOCAL_FUNCTION libp2p_on_subscribe
    FRAME
    lea     LIBP2P_EV_TOPIC(%rdi), %rax
    mov     LIBP2P_EV_TOPIC_LEN(%rdi), %rsi
    mov     %rax, %rdi
    mov     $NONE, %rdx
    call    libp2p_subscribe
    UNFRAME
END_FUNCTION libp2p_on_subscribe

/* libp2p_on_partial_subscribe(event): PARTIAL_SUBSCRIBE: libp2p_subscribe with its flags. */
LOCAL_FUNCTION libp2p_on_partial_subscribe
    FRAME
    lea     LIBP2P_EV_PS_TOPIC(%rdi), %rax
    mov     LIBP2P_EV_PS_TOPIC_LEN(%rdi), %rsi
    mov     LIBP2P_EV_PS_FLAGS(%rdi), %rdx
    mov     %rax, %rdi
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
 * rbx topic, rbp topic index, r12 mesh count, r13 list, X23 count, X24 i,
 * X25 flags.
 */
.macro EMIT_SUBSCRIBE
LOCAL_FUNCTION libp2p_subscribe
    ENTER   544
    mov     %rdx, X25(%rsp)
    GET_TOPIC 80
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbx
    mov     T_FLAGS(%rbx), %rax
    mov     X25(%rsp), %rcx
    cmp     $NONE, %rcx
    je      11f
    test    $LIBP2P_PARTIAL_REQUESTS, %rcx
    jz      10f
    or      $LIBP2P_PARTIAL_SUPPORTS, %rcx
10: shl     $(2), %rcx
    mov     %rax, %rdx
    and     $~(TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL), %rdx
    or      %rcx, %rdx
    mov     %rdx, T_FLAGS(%rbx)
    test    $TF_SUBSCRIBED, %rax
    jz      12f
    cmp     %rax, %rdx
    je      9f
    jmp     5f
11: test    $TF_SUBSCRIBED, %rax
    jnz     9f
12: orq     $TF_SUBSCRIBED, T_FLAGS(%rbx)
    mov     %rbx, %rdi
    TOPIC_IDX 32
    mov     %rax, %rbp
    call    libp2p_score_all
    xor     %r12d, %r12d
    xorpd   %xmm0, %xmm0                    /* fanout peers first */
    mov     %rbp, %rdi
    mov     $PTF_FANOUT, %esi
    mov     $CAND_BACKOFF, %edx
    CANDIDATES 32
    mov     %rax, X23(%rsp)
    SCR     %r13, SC_LIST
    movq    $(0), X24(%rsp)
1:  mov     X24(%rsp), %rax
    cmp     X23(%rsp), %rax
    jae     3f
    movl    (%r13,%rax,4), %edi
    mov     %rbp, %rsi
    PEER_TOPIC_AT 48
    andq    $~PTF_FANOUT, PT_FLAGS(%rax)
    decq    T_FANOUT(%rbx)
    cmp     (ST_CONFIG + LIBP2P_CFG_D)(%r15), %r12
    jae     2f
    mov     X24(%rsp), %rax
    movl    (%r13,%rax,4), %edi
    mov     %rbp, %rsi
    JOIN_MESH
    inc     %r12
2:  incq    X24(%rsp)
    jmp     1b
3:  mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rbp, 48(%rsp)
    mov     %rax, 56(%rsp)
    mov     %r15, %rdi
    lea     48(%rsp), %rsi
    call    libp2p_fanout_clear_topic
    cmp     (ST_CONFIG + LIBP2P_CFG_D)(%r15), %r12
    jae     5f
    xorpd   %xmm0, %xmm0
    mov     %rbp, %rdi
    xor     %esi, %esi
    mov     $(PTF_MESH | CAND_BACKOFF), %edx
    CANDIDATES 32
    mov     %rax, X23(%rsp)
    mov     %r13, %rdi
    mov     %rax, %rsi
    movq    $(0), 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdx
    call    libp2p_shuffle
    movq    $(0), X24(%rsp)
4:  mov     X24(%rsp), %rax
    cmp     X23(%rsp), %rax
    jae     5f
    cmp     (ST_CONFIG + LIBP2P_CFG_D)(%r15), %r12
    jae     5f
    movl    (%r13,%rax,4), %edi
    mov     %rbp, %rsi
    JOIN_MESH
    inc     %r12
    incq    X24(%rsp)
    jmp     4b
5:  mov     %rbx, %rdi
    mov     $(1), %esi
    GS_ANNOUNCE
9:  LEAVE   544
END_FUNCTION libp2p_subscribe
.endm
.p2align 4
.space 480

/* Clear each selected fanout flag and decrement the topic's count. */
LOCAL_FUNCTION libp2p_fanout_clear_topic
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     (%rsi), %r13
    mov     8(%rsi), %rbp
    add     %rbx, %rbp
    xor     %r12d, %r12d
1:  cmp     ST_PEER_COUNT(%rbx), %r12
    jae     9f
    mov     %r12, (%rsp)
    mov     %r13, 8(%rsp)
    mov     %rbx, %rdi
    mov     %rsp, %rsi
    lea     16(%rsp), %rdx
    call    libp2p_pt
    mov     16(%rsp), %rax
    add     %rbx, %rax
    mov     PT_FLAGS(%rax), %rcx
    test    $PTF_FANOUT, %rcx
    jz      2f
    and     $~PTF_FANOUT, %rcx
    mov     %rcx, PT_FLAGS(%rax)
    mov     T_FANOUT(%rbp), %rcx
    sub     $1, %rcx
    mov     %rcx, T_FANOUT(%rbp)
2:  inc     %r12
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_clear_topic

/* libp2p_on_unsubscribe(event, state, now) -> status.
 * The checked event contains a length and inline name. Walk the matching
 * column in peer order. The PRUNE and announcement requests share the
 * final three words of the announcement record. */
.macro EMIT_ON_UNSUBSCRIBE
LOCAL_FUNCTION libp2p_on_unsubscribe
    sub     $(136), %rsp
    UNWIND_ALLOC 136
    UNWIND_END_PROLOGUE
    mov     %rsi, 16(%rsp)
    mov     %rdx, 112(%rsp)
    mov     LIBP2P_EV_TOPIC_LEN(%rdi), %r8
    lea     LIBP2P_EV_TOPIC(%rdi), %r9
    mov     ST_TOPIC_COUNT(%rsi), %r10
    add     ST_TOPIC_OFF(%rsi), %rsi
    xor     %edi, %edi
5:  test    %r10, %r10
    je      9f
    mov     T_USED(%rsi), %rax
    test    %rax, %rax
    je      7f
    mov     T_LEN(%rsi), %rax
    cmp     %r8, %rax
    jne     7f
    lea     T_NAME(%rsi), %rdx
    xor     %ecx, %ecx
6:  cmp     %r8, %rcx
    je      8f
    movzbl  (%r9,%rcx), %eax
    movzbl  (%rdx,%rcx), %r11d
    cmp     %r11, %rax
    jne     7f
    add     $(1), %rcx
    jmp     6b
7:  add     $(1), %rdi
    add     $T_SIZE, %rsi
    sub     $(1), %r10
    jmp     5b
8:  mov     T_FLAGS(%rsi), %rax
    test    $TF_SUBSCRIBED, %rax
    je      9f
    and     $~(TF_SUBSCRIBED | TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL), %rax
    mov     %rax, T_FLAGS(%rsi)
    mov     %rsi, 24(%rsp)
    mov     %rdi, 88(%rsp)
    mov     16(%rsp), %r8
    sub     %r8, %rsi
    mov     %rsi, 72(%rsp)
    mov     ST_PEER_OFF(%r8), %r9
    mov     %r9, 56(%rsp)
    mov     ST_PEER_COUNT(%r8), %r9
    mov     %r9, 64(%rsp)
    mov     ST_TOPIC_COUNT(%r8), %r10
    shl     $(6), %r10
    mov     %r10, 40(%rsp)
    mov     ST_PT_OFF(%r8), %r10
    add     %r8, %r10
    shl     $(6), %rdi
    add     %r10, %rdi
    mov     112(%rsp), %rdx
    mov     (%rdx), %r10
    mov     %r10, 96(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_UNSUB_BACKOFF_MS)(%r8), %r10
    mov     %r10, 104(%rsp)
    xor     %ecx, %ecx
1:  test    %r9, %r9
    je      3f
    mov     PT_FLAGS(%rdi), %r10
    and     $PTF_MESH, %r10
    je      2f
    mov     %rdi, 32(%rsp)
    mov     %r9, 48(%rsp)
    mov     %rcx, 80(%rsp)
    mov     16(%rsp), %rdi
    lea     80(%rsp), %rsi
    call    libp2p_prune_to
    mov     32(%rsp), %rdi
    mov     24(%rsp), %rsi
    lea     96(%rsp), %rdx
    mov     16(%rsp), %rcx
    add     $(ST_CONFIG + LIBP2P_CFG_SCORING), %rcx
    call    libp2p_mesh_remove
    mov     32(%rsp), %rdi
    mov     48(%rsp), %r9
    mov     80(%rsp), %rcx
2:  add     40(%rsp), %rdi
    sub     $(1), %r9
    add     $(1), %rcx
    jmp     1b
3:  movq    $(0), 80(%rsp)
    movq    $(0), 88(%rsp)
    movq    $(0), 96(%rsp)
    mov     16(%rsp), %rdi
    lea     56(%rsp), %rsi
    call    libp2p_gs_announce
    mov     24(%rsp), %rdi
    mov     T_FLAGS(%rdi), %rsi
    or      T_PEERS(%rdi), %rsi
    or      T_MESH(%rdi), %rsi
    or      T_FANOUT(%rdi), %rsi
    jne     9f
    movq    $(0), T_USED(%rdi)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(136), %rsp
    UNWIND_FREE 136
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_unsubscribe
.endm
.p2align 4
.space 96
.p2align 4
.space 48

/* Stage the ID before taking the mutable state borrow. The tail lookup
 * is needed only when the next insertion replaces a live payload. */
.macro CACHE_MESSAGE
    mov     %rsi, 104(%rsp)
    mov     %rdx, 144(%rsp)
    mov     %rcx, 152(%rsp)
    mov     %r8, 160(%rsp)
    mov     ST_HEARTBEATS(%r15), %rax
    mov     %rax, 168(%rsp)
    xor     %eax, %eax
    mov     %rax, 112(%rsp)
    mov     %rax, 120(%rsp)
    mov     %rax, 128(%rsp)
    mov     %rax, 136(%rsp)
    test    %rsi, %rsi
    jz      72f
71: mov     (%rdi,%rax), %cl
    mov     %cl, 112(%rsp,%rax)
    inc     %rax
    cmp     %rsi, %rax
    jb      71b
72: lea     112(%rsp), %rdi
    lea     104(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_hash
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    lea     96(%rsp), %rcx
    lea     88(%rsp), %r8
    call    libp2p_mc_args
    mov     40(%rsp), %rax
    mov     ST_MC_HEAD(%r15), %rcx
    mov     %rcx, 56(%rsp)
    movq    $(0), 64(%rsp)
    mov     %rax, 72(%rsp)
    mov     %rcx, 80(%rsp)
    mov     ST_MC_USED(%r15), %rax
    cmp     ST_MC_COUNT(%r15), %rax
    jb      73f
    mov     %r15, %rdi
    lea     176(%rsp), %rsi
    call    libp2p_mc_tail
    mov     176(%rsp), %rax
    mov     MC_DATA(%r15,%rax), %rax
    mov     %rax, 64(%rsp)
73: mov     56(%rsp), %rax
    imul    88(%rsp), %rax
    add     %rax, 96(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_mc_put
.endm

/* Pack the index views and the checked ID before borrowing writable state.
 * The pending slot may reside in that same instance. */
.macro INSERT_SEEN
    mov     %rsi, 88(%rsp)
    mov     %rdx, 144(%rsp)
    mov     %rcx, 136(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 128(%rsp)
    xor     %eax, %eax
    mov     %rax, 96(%rsp)
    mov     %rax, 104(%rsp)
    mov     %rax, 112(%rsp)
    mov     %rax, 120(%rsp)
    test    %rsi, %rsi
    jz      72f
71: mov     (%rdi,%rax), %cl
    mov     %cl, 96(%rsp,%rax)
    inc     %rax
    cmp     %rsi, %rax
    jb      71b
72: lea     96(%rsp), %rdi
    lea     88(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_hash
    lea     ST_SEEN_COUNT(%r15), %rdi
    lea     32(%rsp), %rsi
    call    libp2p_seen_args_keep
    mov     40(%rsp), %rax
    mov     ST_SEEN_HEAD(%r15), %rcx
    mov     %rcx, 56(%rsp)
    mov     %rax, 64(%rsp)
    mov     %rcx, 72(%rsp)
    movq    $SN_SIZE, 80(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     152(%rsp), %rdx
    call    libp2p_seen_add
.endm

/* Called by the PUBLISH and PARTIAL_PEERS handlers with the topic and
 * its index live. Reuse the 48-byte candidate transfer in the caller. */
.macro FANOUT_LIST
    mov     ST_PEER_COUNT(%r15), %rax
    mov     %rax, 32(%rsp)
    mov     ST_TOPIC_COUNT(%r15), %rax
    shl     $(6), %rax
    mov     %rax, 40(%rsp)
    CFG     %rax, LIBP2P_CFG_D
    mov     %rax, 48(%rsp)
    movq    $(0), 56(%rsp)
    CFG     %rax, LIBP2P_CFG_PUBLISH_THRESHOLD
    mov     %rax, 64(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 72(%rsp)
    TABLE   %rdi, ST_PEER_OFF
    TABLE   %rsi, ST_PT_OFF
    mov     %r12, %rax
    shl     $(6), %rax
    add     %rax, %rsi
    lea     32(%rsp), %rdx
    SCR     %rcx, SC_LIST
    mov     %rbp, %r8
    lea     ST_DRBG_KEY(%r15), %r9
    call    libp2p_fanout_list
    mov     32(%rsp), %rax
.endm

/*
 * libp2p_on_publish(event): our own message. Already seen: not sent. Else it is
 * seen (valid), cached, and sent: with flood_publish to every subscribed
 * peer at or above publish_threshold; else to the mesh, or to the fanout
 * of a topic we do not subscribe to (libp2p_fanout_list); never to a peer
 * that sent IDONTWANT for it or that gets partial messages of the topic
 * from us. PUBLISHED gives the number of peers.
 * rbx event, rbp topic, r12 topic index, r13 data block, X23 peers sent,
 * X24 list, X25 count, X26 i.
 */
.macro EMIT_ON_PUBLISH
LOCAL_FUNCTION libp2p_on_publish
    ENTER   544
    mov     %rdi, %rbx
    movq    $(0), X23(%rsp)
    lea     LIBP2P_EV_PUB_ID(%rbx), %rdi
    mov     LIBP2P_EV_PUB_ID_LEN(%rbx), %rsi
    FIND_CACHE 48, libp2p_seen_args, libp2p_seen_find
    test    %rax, %rax
    jnz     8f
    lea     LIBP2P_EV_PUB_TOPIC(%rbx), %rdi
    mov     LIBP2P_EV_PUB_TOPIC_LEN(%rbx), %rsi
    GET_TOPIC 80
    test    %rax, %rax
    jz      8f
    mov     %rax, %rbp
    mov     %rax, %rdi
    TOPIC_IDX 64
    mov     %rax, %r12
    mov     LIBP2P_EV_PUB_DATA_LEN(%rbx), %rdi
    HEAP_ALLOC
    test    %rax, %rax
    jz      8f
    mov     %rax, %r13
    mov     LIBP2P_EV_PUB_TOPIC_LEN(%rbx), %rcx /* the data follows the topic, at a multiple of 8 */
    add     $(7), %rcx
    and     $(-8), %rcx
    lea     LIBP2P_EV_PUB_TOPIC(%rbx,%rcx), %rsi
    lea     (%r15,%r13), %rdi
    mov     LIBP2P_EV_PUB_DATA_LEN(%rbx), %rdx
    COPY_PACKED (40 + 48)
    lea     LIBP2P_EV_PUB_ID(%rbx), %rdi
    mov     LIBP2P_EV_PUB_ID_LEN(%rbx), %rsi
    mov     %r12, %rdx
    mov     $SS_VALID, %ecx
    INSERT_SEEN
    lea     LIBP2P_EV_PUB_ID(%rbx), %rdi
    mov     LIBP2P_EV_PUB_ID_LEN(%rbx), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     LIBP2P_EV_PUB_DATA_LEN(%rbx), %r8
    CACHE_MESSAGE
    call    libp2p_score_all
    cmpq    $(0), (ST_CONFIG + LIBP2P_CFG_FLOOD_PUBLISH)(%r15)
    je      2f
    movsd   (ST_CONFIG + LIBP2P_CFG_PUBLISH_THRESHOLD)(%r15), %xmm0
    mov     %r12, %rdi
    xor     %esi, %esi
    xor     %edx, %edx
    CANDIDATES 32
    jmp     6f
2:  testq   $TF_SUBSCRIBED, T_FLAGS(%rbp)
    jz      3f
    movabs  $(0xFFF0000000000000), %rax       /* the mesh, at any score: -infinity */
    movq    %rax, %xmm0
    mov     %r12, %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    CANDIDATES 32
    jmp     6f
3:  FANOUT_LIST
6:  mov     %rax, X25(%rsp)                 /* send to the list */
    SCR     %rax, SC_LIST
    mov     %rax, X24(%rsp)
    movq    $(0), X26(%rsp)
7:  mov     X26(%rsp), %rax
    cmp     X25(%rsp), %rax
    jae     8f
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    mov     %r12, %rsi
    PARTIAL_PREDICATE libp2p_wants_partial, 32
    test    %rax, %rax
    jnz     71f
    mov     X26(%rsp), %rax
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    lea     LIBP2P_EV_PUB_ID(%rbx), %rsi
    mov     LIBP2P_EV_PUB_ID_LEN(%rbx), %rdx
    mov     %rdi, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rdx
    call    libp2p_dontwant
    mov     32(%rsp), %rax
    test    %rax, %rax
    jnz     71f
    mov     X26(%rsp), %rax
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    PEER_AT 32
    mov     %rax, %rdi
    mov     %rbp, %rsi
    mov     %r13, %rdx
    mov     LIBP2P_EV_PUB_DATA_LEN(%rbx), %rcx
    sub     %r15, %rdi
    sub     %r15, %rsi
    mov     %rdi, 72(%rsp)
    mov     %rsi, 80(%rsp)
    mov     %rcx, 88(%rsp)
    mov     %rdx, 96(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gs_send_msg
    mov     40(%rsp), %rax
    add     %rax, X23(%rsp)
71: incq    X26(%rsp)
    jmp     7b
8:  mov     $LIBP2P_ACTION_PUBLISHED, %edi
    mov     $LIBP2P_ACT_PUB_SIZE, %esi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      9f
    mov     %rax, X24(%rsp)
    mov     LIBP2P_EV_PUB_ID_LEN(%rbx), %rdx
    mov     %rdx, LIBP2P_ACT_PUB_ID_LEN(%rax)
    lea     LIBP2P_ACT_PUB_ID(%rax), %rdi
    lea     LIBP2P_EV_PUB_ID(%rbx), %rsi
    COPY_PACKED (40 + 48)
    mov     X24(%rsp), %rax
    mov     X23(%rsp), %rcx
    mov     %rcx, LIBP2P_ACT_PUB_PEERS(%rax)
9:  LEAVE   544
END_FUNCTION libp2p_on_publish
.endm
.p2align 4
.space 1408

/* FanoutList takes the same four buffers as Candidates, then the topic
 * and the generator. The transfer begins with count, stride, degree, zero,
 * score floor and time. Its first word receives the final peer count. */
.macro EMIT_FANOUT_LIST
LOCAL_FUNCTION libp2p_fanout_list
    sub     $(88), %rsp
    UNWIND_ALLOC 88
    UNWIND_END_PROLOGUE
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
    mov     %r8, 32(%rsp)
    mov     %r9, 40(%rsp)
    mov     0(%rdx), %rax
    mov     %rax, 48(%rsp)
    mov     16(%rdx), %rax
    mov     %rax, 56(%rsp)
    mov     40(%rdx), %rax
    mov     %rax, T_FANOUT_LAST(%r8)
    mov     T_FANOUT(%r8), %rax
    test    %rax, %rax
    jnz     5f
    movq    $(0), 16(%rdx)
    call    libp2p_candidates
    mov     16(%rsp), %rsi
    mov     24(%rsp), %rdi
    mov     0(%rsi), %rax
    movq    $(0), 64(%rsp)
    mov     %rax, 72(%rsp)
    lea     64(%rsp), %rsi
    mov     40(%rsp), %rdx
    call    libp2p_shuffle
    mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     24(%rsp), %rcx
    mov     32(%rsp), %r8
    mov     56(%rsp), %r9
    mov     72(%rsp), %rax
    cmp     %r9, %rax
    jae     3f
    mov     %rax, %r9
3:  mov     %r9, T_FANOUT(%r8)
    mov     8(%rdx), %r8
    xor     %eax, %eax
4:  cmp     %r9, %rax
    jae     5f
    mov     (%rcx,%rax,4), %r10d
    imul    %r8, %r10
    add     %rsi, %r10
    mov     PT_FLAGS(%r10), %r11
    or      $PTF_FANOUT, %r11
    mov     %r11, PT_FLAGS(%r10)
    add     $(1), %rax
    jmp     4b
5:  mov     48(%rsp), %rax
    mov     %rax, 0(%rdx)
    movq    $PTF_FANOUT, 16(%rdx)
    movabs  $(0xfff0000000000000), %rax
    mov     %rax, 32(%rdx)
    call    libp2p_candidates
    UNWIND_BEGIN_EPILOGUE
    add     $(88), %rsp
    UNWIND_FREE 88
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_list
.endm
.p2align 4
.space 256

/*
 * libp2p_on_message_id(event): the ID of a message waiting for one. Seen
 * before: a duplicate (scores, promises), MESSAGE_STATUS duplicate, and
 * the slot is free. Else it is seen (pending), promises of it are kept,
 * IDONTWANT goes to the mesh at once, and MESSAGE_STATUS new asks for a
 * VALIDATION.
 * rbx event, rbp pending, r12 seen.
 */
.macro EMIT_ON_MESSAGE_ID
LOCAL_FUNCTION libp2p_on_message_id
    ENTER   160
    mov     %rdi, %rbx
    mov     LIBP2P_EV_HANDLE(%rbx), %rdi
    LIVE_SLOT_LOOKUP libp2p_pend, 32
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbp
    cmpl    $PDS_WAIT_ID, PD_STATE(%rbp)
    jne     9f
    mov     LIBP2P_EV_MSG_ID_LEN(%rbx), %rdx
    mov     %rdx, PD_ID_LEN(%rbp)
    lea     PD_ID(%rbp), %rdi
    lea     LIBP2P_EV_MSG_ID(%rbx), %rsi
    COPY_PACKED 40
    lea     PD_ID_LEN(%rbp), %rdi
    TABLE   %rsi, ST_PROMISE_OFF
    call    libp2p_promise_keep
    lea     PD_ID(%rbp), %rdi
    mov     PD_ID_LEN(%rbp), %rsi
    FIND_CACHE 48, libp2p_seen_args, libp2p_seen_find
    test    %rax, %rax
    jz      1f
    mov     %rax, %r12                      /* a duplicate */
    mov     PD_PEER(%rbp), %rax
    movl    SN_COUNT(%r12), %ecx
    mov     %rax, 32(%rsp)
    mov     %rcx, 40(%rsp)
    movq    $(0), 48(%rsp)
    cmpq    $SS_PENDING, SN_STATUS(%r12)
    jne     77f
    lea     32(%rsp), %rdi
    lea     SN_PEERS(%r12), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_seen_delivered
77: mov     %r12, %rcx
    sub     %r15, %rcx
    mov     %rcx, 56(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 64(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_score_duplicate
    mov     LIBP2P_EV_HANDLE(%rbx), %rax
    movq    $LIBP2P_ACTION_MESSAGE_STATUS, 32(%rsp)
    mov     %rax, 40(%rsp)
    movq    $LIBP2P_MSG_DUPLICATE, 48(%rsp)
    mov     SC_ACTIONS(%r14), %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_status
    mov     %rbp, %rcx
    sub     %r15, %rcx
    mov     %rcx, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_free
    jmp     9f
1:  lea     PD_ID(%rbp), %rdi
    mov     PD_ID_LEN(%rbp), %rsi
    mov     PD_TOPIC(%rbp), %rdx
    mov     $SS_PENDING, %ecx
    INSERT_SEEN
    mov     152(%rsp), %rax
    mov     %rax, PD_SEEN(%rbp)
    movl    $PDS_WAIT_VERDICT, PD_STATE(%rbp)
    /* Build the mesh scan header and the single-ID RPC record. */
    SCR     %rsi, SC_LIST
    mov     PD_DATA_LEN(%rbp), %rax
    mov     %rax, (%rsi)
    imul    $P_SIZE, PD_PEER(%rbp), %rax
    add     ST_PEER_OFF(%r15), %rax
    mov     %rax, 8(%rsi)
    mov     PD_TOPIC(%rbp), %rcx
    mov     %rcx, %rax
    shl     $(6), %rax
    add     ST_PT_OFF(%r15), %rax
    mov     %rax, 16(%rsi)
    mov     ST_TOPIC_COUNT(%r15), %rax
    shl     $(6), %rax
    mov     %rax, 24(%rsi)
    xor     %eax, %eax
    cmpq    $(0), (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(%r15)
    je      951f
    imul    $T_SIZE, %rcx, %rax
    add     ST_TOPIC_OFF(%r15), %rax
    mov     T_FLAGS(%r15,%rax), %rax
    and     $TF_REQUESTS_PARTIAL, %rax
    shl     $(2), %rax
951:
    mov     %rax, 32(%rsi)
    movq    $(42), 96(%rsi)
    mov     PD_ID_LEN(%rbp), %rcx
    lea     2(%rcx), %rax
    mov     %rax, 104(%rsi)
    movq    $(0), 112(%rsi)
    movq    $(10), 120(%rsi)
    mov     %rcx, 128(%rsi)
    lea     PD_ID(%rbp), %rax
    sub     %r15, %rax
    mov     %rax, 136(%rsi)
    movq    $(0), 144(%rsi)
    mov     %r15, %rdi
    call    libp2p_gs_idontwant
    mov     LIBP2P_EV_HANDLE(%rbx), %rax
    movq    $LIBP2P_ACTION_MESSAGE_STATUS, 32(%rsp)
    mov     %rax, 40(%rsp)
    movq    $LIBP2P_MSG_NEW, 48(%rsp)
    mov     SC_ACTIONS(%r14), %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_status
9:  LEAVE   160
END_FUNCTION libp2p_on_message_id
.endm
.p2align 4

/*
 * libp2p_on_validation(event): the application judged a new message. ACCEPT:
 * seen valid, first-delivery and mesh-delivery scores, cached, and sent to
 * the mesh of the topic except the peers that already sent it, sent
 * IDONTWANT for it or get partial messages of the topic from us. REJECT:
 * seen invalid and an invalid message for those peers. IGNORE: seen
 * ignored. Then the slot is free.
 * rbx event, rbp pending, r12 seen, r13 result, X23 topic, X24 i, X25 list,
 * X26 count.
 */
.macro EMIT_ON_VALIDATION
LOCAL_FUNCTION libp2p_on_validation
    ENTER   160
    mov     %rdi, %rbx
    mov     LIBP2P_EV_HANDLE(%rbx), %rdi
    LIVE_SLOT_LOOKUP libp2p_pend, 32
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbp
    cmpl    $PDS_WAIT_VERDICT, PD_STATE(%rbp)
    jne     9f
    mov     LIBP2P_EV_RESULT(%rbx), %r13
    imul    $SN_SIZE, PD_SEEN(%rbp), %r12   /* the seen entry, if it is still that message */
    add     ST_SEEN_OFF(%r15), %r12
    add     %r15, %r12
    lea     SN_ID(%r12), %rdi
    mov     SN_ID_LEN(%r12), %rsi
    lea     PD_ID(%rbp), %rdx
    mov     PD_ID_LEN(%rbp), %rcx
    COMPARE_BYTES 64, 32, 32, 0, 0
    test    %rax, %rax
    jnz     1f
    xor     %r12d, %r12d
1:  cmp     $LIBP2P_ACCEPT, %r13
    jne     5f
    test    %r12, %r12
    jz      2f
    movq    $SS_VALID, SN_STATUS(%r12)
    mov     SC_NOW(%r14), %rax
    mov     %rax, SN_VALIDATED(%r12)
2:  mov     $(1), %ecx
    test    %r12, %r12
    jz      21f
    mov     SN_COUNT(%r12), %ecx
    inc     %rcx
    mov     SN_PEERS(%r12), %rax
    mov     %rax, 56(%rsp)
    mov     SN_PEERS+8(%r12), %rax
    mov     %rax, 64(%rsp)
    mov     SN_PEERS+16(%r12), %rax
    mov     %rax, 72(%rsp)
21: mov     PD_TOPIC(%rbp), %rax
    mov     %rax, 32(%rsp)
    mov     %rcx, 40(%rsp)
    mov     PD_PEER(%rbp), %rax
    shl     $(48), %rax
    mov     %rax, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_score_valid
    lea     PD_ID(%rbp), %rdi               /* cached: the cache owns the data now */
    mov     PD_ID_LEN(%rbp), %rsi
    mov     PD_TOPIC(%rbp), %rdx
    mov     PD_DATA(%rbp), %rcx
    mov     PD_DATA_LEN(%rbp), %r8
    CACHE_MESSAGE
    mov     PD_TOPIC(%rbp), %rdi
    TOPIC_AT 32
    mov     %rax, X23(%rsp)
    movabs  $(0xFFF0000000000000), %rax
    movq    %rax, %xmm0
    mov     PD_TOPIC(%rbp), %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    CANDIDATES 112
    mov     %rax, X26(%rsp)
    SCR     %rax, SC_LIST
    mov     %rax, X25(%rsp)
    movq    $(0), X24(%rsp)
3:  mov     X24(%rsp), %rax
    cmp     X26(%rsp), %rax
    jae     4f
    mov     X25(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    cmp     PD_PEER(%rbp), %rdi
    je      31f
    mov     PD_TOPIC(%rbp), %rsi
    PARTIAL_PREDICATE libp2p_wants_partial, 32
    test    %rax, %rax
    jnz     31f
    mov     X24(%rsp), %rax
    mov     X25(%rsp), %rcx
    movl    (%rcx,%rax,4), %eax
    mov     %rax, 32(%rsp)
    xor     %ecx, %ecx
    lea     56(%rsp), %rsi
    test    %r12, %r12
    jz      30f
    movl    SN_COUNT(%r12), %ecx
    lea     SN_PEERS(%r12), %rsi
30: mov     %rcx, 40(%rsp)
    lea     32(%rsp), %rdi
    lea     48(%rsp), %rdx
    call    libp2p_seen_delivered
    cmpq    $(0), 48(%rsp)
    jnz     31f
    mov     X24(%rsp), %rax
    mov     X25(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    lea     PD_ID(%rbp), %rsi
    mov     PD_ID_LEN(%rbp), %rdx
    mov     %rdi, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rdx
    call    libp2p_dontwant
    mov     32(%rsp), %rax
    test    %rax, %rax
    jnz     31f
    mov     X24(%rsp), %rax
    mov     X25(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    PEER_AT 32
    mov     %rax, %rdi
    mov     X23(%rsp), %rsi
    mov     PD_DATA(%rbp), %rdx
    mov     PD_DATA_LEN(%rbp), %rcx
    sub     %r15, %rdi
    sub     %r15, %rsi
    mov     %rdi, 72(%rsp)
    mov     %rsi, 80(%rsp)
    mov     %rcx, 88(%rsp)
    mov     %rdx, 96(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gs_send_msg
31: incq    X24(%rsp)
    jmp     3b
4:  movq    $(0), PD_DATA(%rbp)
    jmp     8f
5:  cmp     $LIBP2P_REJECT, %r13
    jne     6f
    mov     $(1), %ecx
    test    %r12, %r12
    jz      51f
    movq    $SS_INVALID, SN_STATUS(%r12)
    mov     SN_COUNT(%r12), %ecx
    inc     %rcx
    mov     SN_PEERS(%r12), %rax
    mov     %rax, 56(%rsp)
    mov     SN_PEERS+8(%r12), %rax
    mov     %rax, 64(%rsp)
    mov     SN_PEERS+16(%r12), %rax
    mov     %rax, 72(%rsp)
51: mov     PD_TOPIC(%rbp), %rax
    mov     %rax, 32(%rsp)
    mov     %rcx, 40(%rsp)
    mov     PD_PEER(%rbp), %rax
    shl     $(48), %rax
    mov     %rax, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_score_rejected
    jmp     8f
6:  test    %r12, %r12
    jz      8f
    movq    $SS_IGNORED, SN_STATUS(%r12)
8:  mov     %rbp, %rcx
    sub     %r15, %rcx
    mov     %rcx, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_free
9:  LEAVE   160
END_FUNCTION libp2p_on_validation
.endm
.p2align 4
.space 1248

/* Inputs are {u64 peer, u64 count} and u16 slots[count]. The output is u64 membership. */
LOCAL_FUNCTION libp2p_seen_delivered
    UNWIND_END_PROLOGUE
    mov     8(%rdi), %rcx
    mov     (%rdi), %rdi
1:  test    %rcx, %rcx
    jz      8f
    movzwl  (%rsi), %eax
    cmp     %rdi, %rax
    je      7f
    add     $2, %rsi
    dec     %rcx
    jmp     1b
7:  movq    $1, (%rdx)
    jmp     9f
8:  movq    $0, (%rdx)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_seen_delivered

/* libp2p_on_app_score(state, scoreIn) -> status. */
LOCAL_FUNCTION libp2p_on_app_score
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_peer
    mov     48(%rsp), %rax
    test    %rax, %rax
    jz      9f
    add     32(%rsp), %rax
    mov     40(%rsp), %rcx
    mov     8(%rcx), %rdx
    mov     %rdx, P_APP_SCORE(%rax)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_app_score

/* Keep the checked TopicAt call displacements in SendsPartial and WantsPartial. */
.p2align 4
.space 32

/* Install a complete template for a new topic. For a hit, replace only
 * the parameters and set their presence bit. */
.macro EMIT_ON_TOPIC_PARAMS
LOCAL_FUNCTION libp2p_on_topic_params
    UNWIND_END_PROLOGUE
    mov     ST_TOPIC_OFF(%rdi), %r8
    add     %rdi, %r8
    mov     ST_TOPIC_COUNT(%rdi), %r9
    mov     (%rsi), %r10
    add     $(8), %r10
    xor     %edi, %edi
1:  cmp     %r9, %rdi
    je      8f
    mov     T_LEN(%r8), %rax
    add     $(8), %rax
    imul    T_USED(%r8), %rax
    cmp     %r10, %rax
    jne     3f
    xor     %ecx, %ecx
2:  cmp     %r10, %rcx
    je      9f
    movzbl  8(%rsi,%rcx), %eax
    movzbl  T_HASH(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     3f
    inc     %rcx
    jmp     2b
3:  add     $T_SIZE, %r8
    inc     %rdi
    jmp     1b
8:  mov     $NONE, %rdi
9:  cmp     $NONE, %rdi
    jne     10f
    imul    $T_SIZE, %r9, %rax
    sub     %rax, %r8
    xor     %edi, %edi
4:  cmp     %r9, %rdi
    je      8f
    mov     (%r8), %rax
    test    %rax, %rax
    je      5f
    add     $T_SIZE, %r8
    inc     %rdi
    jmp     4b
8:  mov     $NONE, %rdi
    jmp     7f
5:  mov     $(1), %eax
    mov     %rax, (%r8)
    mov     $TF_PARAMS, %eax
    mov     %rax, 8(%r8)
    add     $(16), %r8
    xor     %ecx, %ecx
6:  mov     (%rsi,%rcx), %rax
    mov     %rax, (%r8,%rcx)
    add     $(8), %rcx
    cmp     $(440), %rcx
    jne     6b
7:  mov     %rdi, (%rdx)
    xor     %eax, %eax
    ret
10: mov     T_FLAGS(%r8), %rax
    or      $TF_PARAMS, %rax
    mov     %rax, T_FLAGS(%r8)
    add     $(16), %r8
    mov     $(T_PARAMS - 16), %ecx
    jmp     6b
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
    xor     %eax, %eax
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(%rdi)
    je      9f
    mov     (%rsi), %rax
    imul    $P_SIZE, %rax, %rcx
    add     ST_PEER_OFF(%rdi), %rcx
    testq   $PF_PARTIAL, P_FLAGS(%rdi,%rcx)
    jz      8f
    imul    ST_TOPIC_COUNT(%rdi), %rax
    add     8(%rsi), %rax
    imul    $PT_SIZE, %rax, %rax
    add     ST_PT_OFF(%rdi), %rax
    mov     PT_FLAGS(%rdi,%rax), %rax
    shr     $3, %rax
    and     $3, %eax
    jmp     9f
8:  xor     %eax, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_partial_flags

/*
 * libp2p_wants_partial(state, query, output) stores 1 when the peer
 * requests partial messages and the topic supports sending them, else 0.
 * The query holds aligned u64 peer and topic indices. Status is zero.
 */
LOCAL_FUNCTION libp2p_wants_partial
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    lea     24(%rsp), %rdx
    call    libp2p_partial_flags
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     $8, %rsi
    lea     32(%rsp), %rdx
    call    libp2p_topic_at
    mov     32(%rsp), %rax
    add     (%rsp), %rax
    mov     T_FLAGS(%rax), %rax
    shr     $3, %rax                        /* TF_SUPPORTS_PARTIAL */
    mov     24(%rsp), %rcx
    and     $1, %ecx                        /* LIBP2P_PARTIAL_REQUESTS */
    and     %rcx, %rax
    and     $1, %eax
    mov     16(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_wants_partial

/*
 * libp2p_sends_partial(state, query, output) stores 1 when the topic
 * requests partial messages and the peer supports them, else 0.
 * The query holds aligned u64 peer and topic indices. Status is zero.
 */
LOCAL_FUNCTION libp2p_sends_partial
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    lea     24(%rsp), %rdx
    call    libp2p_partial_flags
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     $8, %rsi
    lea     32(%rsp), %rdx
    call    libp2p_topic_at
    mov     32(%rsp), %rax
    add     (%rsp), %rax
    mov     T_FLAGS(%rax), %rax
    shr     $2, %rax                        /* TF_REQUESTS_PARTIAL */
    mov     24(%rsp), %rcx
    shr     $1, %rcx                        /* LIBP2P_PARTIAL_SUPPORTS */
    and     %rcx, %rax
    and     $1, %eax
    mov     16(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_sends_partial

/*
 * libp2p_on_partial_peers(event): PARTIAL_PEERS gives the peers of a topic to
 * send partial messages to, with their LIBP2P_PARTIAL_* flags: the mesh
 * peers of a topic we subscribe to with libp2p_wants_partial or
 * libp2p_sends_partial; else the fanout peers (libp2p_fanout_list) that
 * want partial messages. The list is empty when the topic table is full.
 * rbx event, rbp topic, r12 topic index, r13 list, X23 count kept, X24 i,
 * X25 count, then the action, X26 the result of libp2p_wants_partial, then
 * the entry.
 */
.macro EMIT_ON_PARTIAL_PEERS
LOCAL_FUNCTION libp2p_on_partial_peers
    ENTER   544
    mov     %rdi, %rbx
    movq    $(0), X23(%rsp)
    call    libp2p_score_all
    lea     LIBP2P_EV_PP_TOPIC(%rbx), %rdi
    mov     LIBP2P_EV_PP_TOPIC_LEN(%rbx), %rsi
    GET_TOPIC 80
    test    %rax, %rax
    jz      5f
    mov     %rax, %rbp
    mov     %rax, %rdi
    TOPIC_IDX 96
    mov     %rax, %r12
    testq   $TF_SUBSCRIBED, T_FLAGS(%rbp)
    jz      1f
    movabs  $(0xFFF0000000000000), %rax       /* the mesh, at any score: -infinity */
    movq    %rax, %xmm0
    mov     %r12, %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    CANDIDATES 32
    jmp     2f
1:  FANOUT_LIST
2:  mov     %rax, X25(%rsp)
    SCR     %r13, SC_LIST
    movq    $(0), X24(%rsp)
3:  mov     X24(%rsp), %rax                 /* keep the peers that take part */
    cmp     X25(%rsp), %rax
    jae     5f
    testq   $TF_SUBSCRIBED, T_FLAGS(%rbp)
    jnz     31f
    movl    (%r13,%rax,4), %edi             /* the fanout: the peers that want them */
    mov     %r12, %rsi
    PARTIAL_FLAGS 208
    and     $LIBP2P_PARTIAL_REQUESTS, %eax
    jmp     32f
31: movl    (%r13,%rax,4), %edi
    mov     %r12, %rsi
    PARTIAL_PREDICATE libp2p_wants_partial, 208
    mov     %rax, X26(%rsp)
    mov     X24(%rsp), %rax
    movl    (%r13,%rax,4), %edi
    mov     %r12, %rsi
    SENDS_PARTIAL 208
    or      X26(%rsp), %rax
32: test    %rax, %rax
    jz      4f
    mov     X24(%rsp), %rax
    movl    (%r13,%rax,4), %ecx
    mov     X23(%rsp), %rax
    movl    %ecx, (%r13,%rax,4)
    incq    X23(%rsp)
4:  incq    X24(%rsp)
    jmp     3b
5:  mov     LIBP2P_EV_PP_TOPIC_LEN(%rbx), %rax
    add     $(LIBP2P_ACT_PL_TOPIC + 7), %rax
    and     $~7, %rax
    mov     %rax, X24(%rsp)                 /* the list, in the action */
    mov     X23(%rsp), %rsi
    shl     $(4), %rsi
    add     %rax, %rsi
    mov     $LIBP2P_ACTION_PARTIAL_PEERS, %edi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      9f
    mov     %rax, X25(%rsp)
    mov     LIBP2P_EV_PP_TOPIC_LEN(%rbx), %rdx
    mov     %rdx, LIBP2P_ACT_PL_TOPIC_LEN(%rax)
    mov     X23(%rsp), %rcx
    mov     %rcx, LIBP2P_ACT_PL_COUNT(%rax)
    lea     LIBP2P_ACT_PL_TOPIC(%rax), %rdi
    lea     LIBP2P_EV_PP_TOPIC(%rbx), %rsi
    COPY_PACKED (40 + 80)
    mov     X25(%rsp), %rax
    add     X24(%rsp), %rax
    mov     %rax, X26(%rsp)
    movq    $(0), X24(%rsp)
6:  mov     X24(%rsp), %rax
    cmp     X23(%rsp), %rax
    jae     9f
    movl    (%r13,%rax,4), %edi
    PEER_AT (32 + 32)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, %rax, 32
    mov     X26(%rsp), %rcx
    mov     %rax, (%rcx)
    mov     X24(%rsp), %rax
    movl    (%r13,%rax,4), %edi
    mov     %r12, %rsi
    PARTIAL_FLAGS 208
    mov     X26(%rsp), %rcx
    mov     %rax, 8(%rcx)
    addq    $(16), X26(%rsp)
    incq    X24(%rsp)
    jmp     6b
9:  LEAVE   544
END_FUNCTION libp2p_on_partial_peers
.endm
.p2align 4
.space 832

/* libp2p_on_partial_send(state, request, event) -> status.
 * A checked event supplies the bytes of the extension. Its request holds
 * the topic key and two field lists. Select the list with message data
 * only for an opted-in subscription on the current peer generation. */
LOCAL_FUNCTION libp2p_on_partial_send
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(%rdi)
    je      9f
    mov     272(%rsi), %rcx
    mov     %rcx, %rdx
    shl     $32, %rdx
    shr     $32, %rdx
    cmp     ST_PEER_COUNT(%rdi), %rdx
    jae     9f
    imul    $P_SIZE, %rdx, %rax
    add     ST_PEER_OFF(%rdi), %rax
    lea     (%rdi,%rax), %r9
    shr     $32, %rcx
    movabs  $0x100000000, %r8
    add     %r8, %rcx
    cmp     (%r9), %rcx
    jne     9f
    mov     P_FLAGS(%r9), %r8
    and     $PF_PARTIAL, %r8
    je      9f
    mov     %rdx, 24(%rsp)
    mov     %rax, 40(%rsp)
    cmpq    $0, 280(%rsi)
    je      6f
    lea     32(%rsp), %rdx
    call    libp2p_topic_find
    mov     32(%rsp), %rax
    cmp     $NONE, %rax
    je      6f
    mov     (%rsp), %rdi
    mov     24(%rsp), %rcx
    imul    ST_TOPIC_COUNT(%rdi), %rcx
    add     %rcx, %rax
    imul    $PT_SIZE, %rax, %rax
    add     ST_PT_OFF(%rdi), %rax
    add     %rdi, %rax
    mov     PT_FLAGS(%rax), %rax
    and     $PTF_REQUESTS_PARTIAL, %rax
    je      6f
    mov     8(%rsp), %rsi
    add     $448, %rsi
    jmp     7f
6:  mov     8(%rsp), %rsi
    cmpq    $0, 288(%rsi)
    je      9f
    add     $296, %rsi
7:  mov     40(%rsp), %rax
    mov     %rax, 40(%rsi)
    mov     (%rsp), %rdi
    mov     16(%rsp), %rdx
    call    libp2p_gs_send_partial
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_partial_send
.p2align 4
.space 288

/* libp2p_on_partial_score(state, request) -> status.
 * Request holds a hashed topic query, the peer handle and the decision.
 * Match the full connected peer header before looking up the topic.
 * The two scorers take the same triple (peer, topic, one). */
.macro EMIT_ON_PARTIAL_SCORE
LOCAL_FUNCTION libp2p_on_partial_score
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     272(%rsi), %rcx
    mov     %rcx, %rdx
    shl     $(32), %rdx
    shr     $(32), %rdx
    cmp     ST_PEER_COUNT(%rdi), %rdx
    jae     9f
    imul    $P_SIZE, %rdx, %rax
    add     ST_PEER_OFF(%rdi), %rax
    add     %rdi, %rax
    shr     $(32), %rcx
    movabs  $(0x100000000), %r8
    add     %r8, %rcx
    cmp     (%rax), %rcx
    jne     9f
    mov     %rdx, 24(%rsp)
    lea     32(%rsp), %rdx
    call    libp2p_topic_find
    mov     32(%rsp), %rax
    cmp     $NONE, %rax
    je      9f
    mov     (%rsp), %rdi
    mov     8(%rsp), %rcx
    mov     280(%rcx), %rcx
    movq    $(1), 40(%rsp)
    lea     24(%rsp), %rsi
    cmp     $LIBP2P_ACCEPT, %rcx
    jne     1f
    call    libp2p_score_delivery
    jmp     9f
1:  call    libp2p_score_invalid
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_partial_score
.endm
.p2align 4
