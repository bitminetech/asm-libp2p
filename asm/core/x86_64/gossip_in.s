/* Pack the peer, topic and unit increment in the caller's scratch frame. */
.macro COUNT_INVALID
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    movq    $(1), 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_score_invalid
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
 * libp2p_gossip_peer_up(peer): a peer connected: its IDONTWANT ring is empty,
 * and our gossipsub stream to it opens, with /meshsub/1.3.0 when
 * gossipsub_v13 is on, /meshsub/1.2.0 when gossipsub_v12 is on, then
 * /meshsub/1.1.0 to propose.
 */
LOCAL_FUNCTION libp2p_gossip_peer_up
    ENTER   48
    mov     %rdi, %rbx
    movq    $0, P_DW_HEAD(%rbx)
    movq    $0, P_DW_COUNT(%rbx)
    PEER_IDX 32
    mov     %rax, %rdi
    DW_RING 32
    mov     %rax, %rdi
    imul    $DW_SIZE, (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(%r15), %rsi
    ZERO_FULL 56
    imul    $C_SIZE, P_CONN(%rbx), %rdi
    add     ST_CONN_OFF(%r15), %rdi
    add     %r15, %rdi
    mov     $SK_GOSSIP_OUT, %esi
    xor     %edx, %edx
    xor     %ecx, %ecx
    mov     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(%r15), %r8
    add     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(%r15), %r8
    inc     %r8
    call    libp2p_stream_open
    test    %rax, %rax
    jz      9f
    mov     %rax, %rdi
    STREAM_INDEX 32
    mov     %rax, P_GS_OUT(%rbx)
9:  LEAVE   48
END_FUNCTION libp2p_gossip_peer_up

/*
 * libp2p_gossip_peer_down(peer): a peer left: out of every mesh (with the mesh
 * failure penalty), fanout and topic; its promises are forgotten. Its
 * score counters and backoffs stay for a retained score.
 * rbx peer, rbp peer index, r12 topic index, r13 topics, X23 topic, X24 entry.
 */
LOCAL_FUNCTION libp2p_gossip_peer_down
    ENTER   64
    mov     %rdi, %rbx
    PEER_IDX 32
    mov     %rax, %rbp
    mov     %r15, %rdi
    lea     40(%rsp), %rsi
    call    libp2p_promise_drop_peer
    xor     %r12d, %r12d
    mov     ST_TOPIC_COUNT(%r15), %r13
1:  cmp     %r13, %r12
    jae     9f
    mov     %r12, %rdi
    TOPIC_AT 32
    mov     %rax, X23(%rsp)
    cmpq    $0, T_USED(%rax)
    je      3f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    PEER_TOPIC_AT 64
    mov     %rax, X24(%rsp)
    testq   $PTF_MESH, PT_FLAGS(%rax)
    jz      2f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    call    libp2p_mesh_remove
2:  mov     X24(%rsp), %rax
    mov     PT_FLAGS(%rax), %rcx
    mov     X23(%rsp), %rdx
    test    $PTF_SUBSCRIBED, %cl
    jz      21f
    decq    T_PEERS(%rdx)
21: test    $PTF_FANOUT, %cl
    jz      22f
    decq    T_FANOUT(%rdx)
22: movq    $0, PT_FLAGS(%rax)
    mov     %rdx, %rdi
    call    libp2p_topic_tidy
3:  inc     %r12
    jmp     1b
9:  LEAVE   64
END_FUNCTION libp2p_gossip_peer_down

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
    call    libp2p_score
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
    call    libp2p_rpc_sub
    jmp     1b
2:  cmp     $(2), %r9
    jne     3f
    call    libp2p_rpc_msg
    jmp     1b
3:  cmp     $(3), %r9
    jne     4f
    call    libp2p_rpc_control
    jmp     1b
4:  cmp     $(10), %r9
    jne     1b
    call    libp2p_rpc_partial
    or      %rax, X23(%rsp)
    jmp     1b
8:  orq     $PF_EXT_SEEN, P_FLAGS(%r13)     /* its extensions are known now */
9:  mov     X23(%rsp), %rax
    LEAVE   80
END_FUNCTION libp2p_rpc_handle
.endm

.p2align 4
.space 240

/*
 * libp2p_field_bytes(p, end, field) -> rax the start and rdx the length of the
 * first type 2 field with the number, or rax = 0.
 */
.macro EMIT_FIELD_BYTES
LOCAL_FUNCTION libp2p_field_bytes
    ENTER   48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
1:  mov     %rbx, %rdi
    mov     %rbp, %rsi
    PB_NEXT 32, %rbx
    cmp     $(1), %rax
    jne     8f
    mov     %r8, %rbx
    cmp     %r12, %rdx
    jne     1b
    cmp     $(2), %rcx
    jne     1b
    mov     %rsi, %rax
    mov     %rdi, %rdx
    jmp     9f
8:  xor     %eax, %eax
    xor     %edx, %edx
9:  LEAVE   48
END_FUNCTION libp2p_field_bytes
.endm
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

.macro NOTIFY_PEER_TOPIC
    imul    $(P_SIZE), %rdi, %rax
    add     ST_PEER_OFF(%r15), %rax
    mov     P_GEN(%r15,%rax), %eax
    shl     $(32), %rax
    or      %rdi, %rax
    mov     %rax, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     SC_ACTIONS(%r14), %rdi
    lea     32(%rsp), %rdx
    call    libp2p_peer_topic
.endm

/*
 * libp2p_rpc_sub(peer index, p, n): one SubOpts: subscribe (field 1), topicid
 * (field 2), requestsPartial (3) and supportsSendingPartial (4). The peer's
 * subscription and its partial flags are noted, with PEER_TOPIC for a new
 * one; leaving a topic takes it out of our mesh and fanout of the topic.
 * rbx peer index, rbp p, r12 end, r13 subscribe, X23 topic name then the
 * entry, X24 length, X25 topic, X26 partial flags (LIBP2P_PARTIAL_*) then
 * the topic index.
 */
.macro EMIT_RPC_SUB
LOCAL_FUNCTION libp2p_rpc_sub
    ENTER   592
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    xor     %r13d, %r13d
    movq    $(0), X23(%rsp)
    movq    $(0), X26(%rsp)
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 576, %rbp
    cmp     $(1), %rax
    jne     2f
    mov     %r8, %rbp
    cmp     $(1), %rdx
    jne     11f
    xor     %r13d, %r13d
    test    %rsi, %rsi
    setne   %r13b
    jmp     1b
11: cmp     $(2), %rdx
    jne     12f
    cmp     $(2), %rcx
    jne     1b
    mov     %rsi, X23(%rsp)
    mov     %rdi, X24(%rsp)
    jmp     1b
12: test    %rcx, %rcx                      /* requestsPartial: supports too */
    jnz     1b
    test    %rsi, %rsi
    jz      1b
    cmp     $(3), %rdx
    jne     13f
    orq     $(LIBP2P_PARTIAL_REQUESTS | LIBP2P_PARTIAL_SUPPORTS), X26(%rsp)
    jmp     1b
13: cmp     $(4), %rdx
    jne     1b
    orq     $LIBP2P_PARTIAL_SUPPORTS, X26(%rsp)
    jmp     1b
2:  cmp     $NONE, %rax
    je      9f
    mov     X23(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     X24(%rsp), %rcx
    test    %rcx, %rcx
    jz      9f
    cmp     $LIBP2P_MAX_TOPIC, %rcx
    ja      9f
    test    %r13, %r13
    jz      5f
    mov     %rax, %rdi                      /* subscribe */
    mov     %rcx, %rsi
    GET_TOPIC 80
    test    %rax, %rax
    jz      9f
    mov     %rax, X25(%rsp)
    mov     %rax, %rdi
    TOPIC_IDX 32
    mov     %rax, %rsi
    mov     %rbx, %rdi
    PEER_TOPIC_AT 48
    mov     PT_FLAGS(%rax), %rcx
    mov     %rcx, %rdx
    and     $~(PTF_REQUESTS_PARTIAL | PTF_SUPPORTS_PARTIAL), %rdx
    mov     X26(%rsp), %rsi
    shl     $(3), %rsi
    or      %rsi, %rdx
    or      $PTF_SUBSCRIBED, %rdx
    mov     %rdx, PT_FLAGS(%rax)
    test    $PTF_SUBSCRIBED, %rcx
    jnz     9f
    mov     X25(%rsp), %rax
    incq    T_PEERS(%rax)
    mov     %rbx, %rdi
    mov     %rax, %rsi
    mov     $(1), %edx
    NOTIFY_PEER_TOPIC
    jmp     9f
5:  mov     %rax, %rdi                      /* unsubscribe */
    mov     %rcx, %rsi
    FIND_TOPIC 80
    test    %rax, %rax
    jz      9f
    mov     %rax, X25(%rsp)
    mov     %rax, %rdi
    TOPIC_IDX 32
    mov     %rax, X26(%rsp)
    mov     %rax, %rsi
    mov     %rbx, %rdi
    PEER_TOPIC_AT 48
    mov     %rax, X23(%rsp)
    mov     PT_FLAGS(%rax), %rcx
    test    $PTF_SUBSCRIBED, %rcx
    jz      9f
    test    $PTF_MESH, %rcx
    jz      6f
    mov     %rbx, %rdi
    mov     X26(%rsp), %rsi
    call    libp2p_mesh_remove
6:  mov     X23(%rsp), %rax
    mov     PT_FLAGS(%rax), %rcx
    test    $PTF_FANOUT, %rcx
    jz      7f
    mov     X25(%rsp), %rdx
    decq    T_FANOUT(%rdx)
7:  and     $~(PTF_SUBSCRIBED | PTF_FANOUT | PTF_REQUESTS_PARTIAL | PTF_SUPPORTS_PARTIAL), %rcx
    mov     %rcx, PT_FLAGS(%rax)
    mov     X25(%rsp), %rax
    decq    T_PEERS(%rax)
    mov     %rbx, %rdi
    mov     %rax, %rsi
    xor     %edx, %edx
    NOTIFY_PEER_TOPIC
    mov     X25(%rsp), %rdi
    call    libp2p_topic_tidy
9:  LEAVE   592
END_FUNCTION libp2p_rpc_sub
.endm
.p2align 4

/*
 * libp2p_rpc_msg(peer index, p, n): one published Message. Only data (2) and
 * topic (4) may be there (StrictNoSign); from, seqno, signature or key, or
 * data above max_data, count as an invalid message of the peer. A message
 * of a topic we do not subscribe to is dropped. Otherwise it waits in a
 * pending slot, with MESSAGE, for its ID.
 * rbx peer index, rbp p then the topic, r12 end then the topic index,
 * r13 data, X23 data length, X24 topic name then the pending slot, X25 its
 * length then the action, X26 nonzero when a signing field is there.
 */
.macro EMIT_RPC_MSG
LOCAL_FUNCTION libp2p_rpc_msg
    ENTER   592
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    xor     %r13d, %r13d
    movq    $(0), X23(%rsp)
    movq    $(0), X24(%rsp)
    movq    $(0), X26(%rsp)
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 576, %rbp
    cmp     $(1), %rax
    jne     2f
    mov     %r8, %rbp
    cmp     $(2), %rdx
    jne     11f
    mov     %rsi, %r13
    mov     %rdi, X23(%rsp)
    jmp     1b
11: cmp     $(4), %rdx
    jne     12f
    mov     %rsi, X24(%rsp)
    mov     %rdi, X25(%rsp)
    jmp     1b
12: cmp     $(6), %rdx
    ja      1b
    movq    $(1), X26(%rsp)                   /* from, seqno, signature or key */
    jmp     1b
2:  cmp     $NONE, %rax
    je      9f
    mov     X24(%rsp), %rdi
    test    %rdi, %rdi
    jz      9f
    mov     X25(%rsp), %rsi
    FIND_TOPIC 288
    test    %rax, %rax
    jz      9f
    testq   $TF_SUBSCRIBED, T_FLAGS(%rax)
    jz      9f
    mov     %rax, %rbp
    mov     %rax, %rdi
    TOPIC_IDX 112
    mov     %rax, %r12
    mov     X23(%rsp), %rax
    cmp     (ST_CONFIG + LIBP2P_CFG_MAX_DATA)(%r15), %rax
    jbe     21f
    movq    $(1), X26(%rsp)
21: cmpq    $(0), X26(%rsp)
    je      3f
    jmp     70f
    .fill 11, 1, 0x90
3:  ALLOC_SLOT ST_PEND_OFF, ST_PEND_COUNT, PD_SIZE
    test    %rax, %rax
    jz      9f
    mov     %rax, X24(%rsp)
    mov     X23(%rsp), %rdi
    HEAP_ALLOC
    test    %rax, %rax
    jz      8f
    mov     X24(%rsp), %rcx
    mov     %rax, PD_DATA(%rcx)
    lea     (%r15,%rax), %rdi
    mov     %r13, %rsi
    mov     X23(%rsp), %rdx
    COPY_PACKED (40 + 96)
    mov     X24(%rsp), %rax
    mov     %rbx, PD_PEER(%rax)
    mov     %r12, PD_TOPIC(%rax)
    mov     X23(%rsp), %rcx
    mov     %rcx, PD_DATA_LEN(%rax)
    mov     SC_NOW(%r14), %rcx
    mov     %rcx, PD_TIME(%rax)
    movl    $PDS_WAIT_ID, PD_STATE(%rax)
    mov     T_LEN(%rbp), %rsi               /* MESSAGE */
    add     $(LIBP2P_ACT_MSG_TOPIC + 7), %rsi
    and     $-8, %rsi
    mov     $LIBP2P_ACTION_MESSAGE, %edi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      8f
    mov     %rax, X25(%rsp)
    HANDLE_LOOKUP ST_PEND_OFF, HANDLE_PEND_SCALE, X24(%rsp), 48
    mov     X25(%rsp), %rcx
    mov     %rax, LIBP2P_ACT_HANDLE(%rcx)
    mov     %rbx, %rdi
    PEER_AT (32 + 48)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, %rax, 48
    mov     X25(%rsp), %rcx
    mov     %rax, LIBP2P_ACT_MSG_PEER(%rcx)
    mov     X24(%rsp), %rax
    mov     PD_DATA(%rax), %rdx
    mov     %rdx, LIBP2P_ACT_MSG_DATA_OFF(%rcx)
    mov     X23(%rsp), %rdx
    mov     %rdx, LIBP2P_ACT_MSG_DATA_LEN(%rcx)
    mov     T_LEN(%rbp), %rdx
    mov     %rdx, LIBP2P_ACT_MSG_TOPIC_LEN(%rcx)
    lea     LIBP2P_ACT_MSG_TOPIC(%rcx), %rdi
    lea     T_NAME(%rbp), %rsi
    COPY_PACKED (40 + 96)
    jmp     9f
8:  mov     X24(%rsp), %rdi
    mov     %rdi, %rcx
    sub     %r15, %rcx
    mov     %rcx, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_free
    jmp     9f
70: mov     %rbx, %rdi                      /* invalid */
    mov     %r12, %rsi
    COUNT_INVALID
9:  LEAVE   592
END_FUNCTION libp2p_rpc_msg
.endm
.p2align 4
.space 1632

/* Keep the reviewed code after the larger IHAVE request setup in place. */
.p2align 4


/*
 * libp2p_ctl_extensions(peer index, p, n): the Extensions control message of
 * a peer. Only its first RPC on the stream may hold one, once; another costs
 * a behaviour penalty. partialMessages (field 10) set marks the peer.
 * rbx peer index, rbp p, r12 end, r13 peer, X23 partialMessages.
 */
.macro EMIT_CTL_EXTENSIONS
LOCAL_FUNCTION libp2p_ctl_extensions
    ENTER   80
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    PEER_AT 32
    mov     %rax, %r13
    testq   $(PF_EXT_SEEN | PF_EXT_GOT), P_FLAGS(%r13)
    jz      1f
    mov     %r13, %rdi                      /* not the first: a protocol violation */
    add     $P_BEHAVIOUR, %rdi
    lea     .Llibp2p_penalty_one(%rip), %rsi
    call    libp2p_behaviour_penalty
    jmp     9f
1:  orq     $PF_EXT_GOT, P_FLAGS(%r13)
    movq    $(0), X23(%rsp)
2:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 64, %rbp
    cmp     $(1), %rax
    jne     3f
    mov     %r8, %rbp
    cmp     $(10), %rdx
    jne     2b
    test    %rcx, %rcx
    jnz     2b
    xor     %eax, %eax
    test    %rsi, %rsi
    setne   %al
    mov     %rax, X23(%rsp)
    jmp     2b
3:  cmpq    $(0), X23(%rsp)
    je      9f
    orq     $PF_PARTIAL, P_FLAGS(%r13)
9:  LEAVE   80
END_FUNCTION libp2p_ctl_extensions
.endm

.p2align 4
.space 208

/*
 * libp2p_rpc_partial(peer index, p, n) -> 1 when a PARTIAL action refers to
 * the bytes of the RPC, else 0: the PartialMessagesExtension of a peer that
 * has the extension, when partial_messages is on: topicID (field 1, 1 to
 * LIBP2P_MAX_TOPIC bytes) and groupID (2) must be there; partialMessage (3)
 * counts only on a topic we want partial messages on; partsMetadata (4).
 * PARTIAL gives the bytes, with the peer's flags on the topic, when metadata
 * or a message is left.
 * rbx peer index, rbp p, r12 end, r13 topic, X23 topic length, X24 group,
 * X25 group length, X26 action then the result. 32(%rsp): metadata, then
 * message (address and length each); 64(%rsp): the peer's flags;
 * 72(%rsp): our topic flags.
 */
.macro EMIT_RPC_PARTIAL
LOCAL_FUNCTION libp2p_rpc_partial
    ENTER   624
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    xor     %r13d, %r13d
    movq    $(0), X24(%rsp)
    movq    $(0), X26(%rsp)
    movq    $(0), 32(%rsp)
    movq    $(0), 40(%rsp)
    movq    $(0), 48(%rsp)
    movq    $(0), 56(%rsp)
    cmpq    $(0), (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(%r15)
    je      9f
    PEER_AT (32 + 80)
    testq   $PF_PARTIAL, P_FLAGS(%rax)
    jz      9f
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 608, %rbp
    cmp     $(1), %rax
    jne     2f
    mov     %r8, %rbp
    cmp     $(2), %rcx
    jne     1b
    cmp     $(1), %rdx
    jne     11f
    mov     %rsi, %r13
    mov     %rdi, X23(%rsp)
    jmp     1b
11: cmp     $(2), %rdx
    jne     12f
    mov     %rsi, X24(%rsp)
    mov     %rdi, X25(%rsp)
    jmp     1b
12: cmp     $(3), %rdx
    jne     13f
    mov     %rsi, 48(%rsp)                  /* the message */
    mov     %rdi, 56(%rsp)
    jmp     1b
13: cmp     $(4), %rdx
    jne     1b
    mov     %rsi, 32(%rsp)                  /* the metadata */
    mov     %rdi, 40(%rsp)
    jmp     1b
2:  cmp     $NONE, %rax
    je      9f
    test    %r13, %r13
    jz      9f
    cmpq    $(0), X24(%rsp)
    je      9f
    mov     X23(%rsp), %rax                 /* 1 to LIBP2P_MAX_TOPIC bytes */
    dec     %rax
    cmp     $(LIBP2P_MAX_TOPIC - 1), %rax
    ja      9f
    movq    $(0), 64(%rsp)                    /* the peer's flags, our topic flags */
    movq    $(0), 72(%rsp)
    mov     %r13, %rdi
    mov     X23(%rsp), %rsi
    FIND_TOPIC 320
    test    %rax, %rax
    jz      21f
    mov     T_FLAGS(%rax), %rcx
    mov     %rcx, 72(%rsp)
    mov     %rax, %rdi
    TOPIC_IDX 144
    mov     %rax, %rsi
    mov     %rbx, %rdi
    PARTIAL_FLAGS 144
    mov     %rax, 64(%rsp)
    testq   $TF_REQUESTS_PARTIAL, 72(%rsp)  /* a message: only on a topic we want them on */
    jnz     3f
21: movq    $(0), 48(%rsp)
    movq    $(0), 56(%rsp)
3:  mov     40(%rsp), %rax
    or      56(%rsp), %rax
    jz      9f                              /* nothing to give */
    mov     X23(%rsp), %rsi
    add     $(LIBP2P_ACT_PM_TOPIC + 7), %rsi
    and     $~7, %rsi
    mov     $LIBP2P_ACTION_PARTIAL, %edi
    APPEND_ACTION 80
    test    %rax, %rax
    jz      9f
    mov     %rax, X26(%rsp)
    mov     %rbx, %rdi
    PEER_AT (32 + 80)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, %rax, 80
    mov     X26(%rsp), %rcx
    mov     %rax, LIBP2P_ACT_PM_PEER(%rcx)
    mov     64(%rsp), %rax
    mov     %rax, LIBP2P_ACT_PM_FLAGS(%rcx)
    mov     X23(%rsp), %rax
    mov     %rax, LIBP2P_ACT_PM_TOPIC_LEN(%rcx)
    mov     X24(%rsp), %rax                 /* offsets from the start of the state */
    sub     %r15, %rax
    mov     %rax, LIBP2P_ACT_PM_GROUP_OFF(%rcx)
    mov     X25(%rsp), %rax
    mov     %rax, LIBP2P_ACT_PM_GROUP_LEN(%rcx)
    mov     32(%rsp), %rax
    sub     %r15, %rax
    mov     40(%rsp), %rdx
    test    %rdx, %rdx
    jnz     4f
    xor     %eax, %eax
4:  mov     %rax, LIBP2P_ACT_PM_META_OFF(%rcx)
    mov     %rdx, LIBP2P_ACT_PM_META_LEN(%rcx)
    mov     48(%rsp), %rax
    sub     %r15, %rax
    mov     56(%rsp), %rdx
    test    %rdx, %rdx
    jnz     5f
    xor     %eax, %eax
5:  mov     %rax, LIBP2P_ACT_PM_MSG_OFF(%rcx)
    mov     %rdx, LIBP2P_ACT_PM_MSG_LEN(%rcx)
    lea     LIBP2P_ACT_PM_TOPIC(%rcx), %rdi
    mov     %r13, %rsi
    mov     X23(%rsp), %rdx
    COPY_PACKED (40 + 128)
    movq    $(1), X26(%rsp)
9:  mov     X26(%rsp), %rax
    LEAVE   624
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
    mov     %rsi, %rdi
    lea     (%rsi,%rdx), %rsi
    mov     $1, %edx
    call    libp2p_field_bytes
    test    %rax, %rax
    jz      9f
    mov     %rax, %rdi
    mov     %rdx, %rsi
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
    call    libp2p_score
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

/*
 * libp2p_ctl_prune(peer index, p, n): a PRUNE: the peer leaves our mesh of the
 * topic, and we do not GRAFT it again for its backoff (in seconds) or
 * prune_backoff. Exchanged peers are not used.
 * rbx peer index, rbp p then the entry, r12 end then the topic index,
 * r13 topic name, X23 its length, X24 backoff ms.
 */
.macro EMIT_CTL_PRUNE
LOCAL_FUNCTION libp2p_ctl_prune
    ENTER   384
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    xor     %r13d, %r13d
    mov     (ST_CONFIG + LIBP2P_CFG_PRUNE_BACKOFF_MS)(%r15), %rax
    mov     %rax, X24(%rsp)
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 368, %rbp
    cmp     $(1), %rax
    jne     2f
    mov     %r8, %rbp
    cmp     $(1), %rdx
    jne     11f
    cmp     $(2), %rcx
    jne     1b
    mov     %rsi, %r13
    mov     %rdi, X23(%rsp)
    jmp     1b
11: cmp     $(3), %rdx
    jne     1b
    test    %rcx, %rcx
    jnz     1b
    mov     $(86400), %eax                    /* at most a day */
    cmp     %rax, %rsi
    cmovae  %rax, %rsi
    imul    $(1000), %rsi, %rsi
    mov     %rsi, X24(%rsp)
    jmp     1b
2:  test    %r13, %r13
    jz      9f
    mov     %r13, %rdi
    mov     X23(%rsp), %rsi
    FIND_TOPIC 80
    test    %rax, %rax
    jz      9f
    mov     %rax, %rdi
    TOPIC_IDX 32
    mov     %rax, %r12
    mov     %rbx, %rdi
    mov     %r12, %rsi
    PEER_TOPIC_AT 48
    mov     %rax, %rbp
    testq   $PTF_MESH, PT_FLAGS(%rbp)
    jz      3f
    mov     %rbx, %rdi
    mov     %r12, %rsi
    call    libp2p_mesh_remove
3:  mov     SC_NOW(%r14), %rcx
    add     X24(%rsp), %rcx
    mov     PT_BACKOFF(%rbp), %rdx
    cmp     %rcx, %rdx
    cmova   %rdx, %rcx
    mov     %rcx, PT_BACKOFF(%rbp)
9:  LEAVE   384
END_FUNCTION libp2p_ctl_prune
.endm

.p2align 4
.space 432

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
    call    libp2p_score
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
    mov     %rbp, %rdi
    mov     %r12, %rsi
    mov     $(1), %edx
    call    libp2p_field_bytes
    test    %rax, %rax
    jz      9f
    mov     %rax, %rdi
    mov     %rdx, %rsi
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
    mov     X24(%rsp), %rdi
    call    libp2p_random_below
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
    call    libp2p_score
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

/*
 * libp2p_ctl_idontwant(peer index, p, n): an IDONTWANT of a peer: up to
 * max_idontwant_length of its message IDs (1 to LIBP2P_MAX_MSG_ID bytes)
 * go in the peer's ring with the heartbeat number, each over the oldest.
 * With no slots, or past max_idontwant_messages in this heartbeat, it is
 * not heard.
 * rbx peer index, rbp p, r12 end, r13 peer, X23 IDs left, X24 ring,
 * X25 slots.
 */
.macro EMIT_CTL_IDONTWANT
LOCAL_FUNCTION libp2p_ctl_idontwant
    ENTER   240
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    mov     (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(%r15), %rax
    test    %rax, %rax
    jz      9f
    mov     %rax, X25(%rsp)
    PEER_AT 32
    mov     %rax, %r13
    mov     P_DW_COUNT(%r13), %rax
    cmp     (ST_CONFIG + LIBP2P_CFG_MAX_IDONTWANT_MESSAGES)(%r15), %rax
    jae     9f
    inc     %rax
    mov     %rax, P_DW_COUNT(%r13)
    mov     (ST_CONFIG + LIBP2P_CFG_MAX_IDONTWANT_LENGTH)(%r15), %rax
    mov     %rax, X23(%rsp)
    mov     %rbx, %rdi
    DW_RING 32
    mov     %rax, X24(%rsp)
1:  cmpq    $(0), X23(%rsp)
    je      9f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 224, %rbp
    cmp     $(1), %rax
    jne     9f
    mov     %r8, %rbp
    cmp     $(1), %rdx
    jne     1b
    cmp     $(2), %rcx
    jne     1b
    decq    X23(%rsp)
    lea     -1(%rdi), %rax                  /* 1 to LIBP2P_MAX_MSG_ID bytes */
    cmp     $(LIBP2P_MAX_MSG_ID - 1), %rax
    ja      1b
    mov     P_DW_HEAD(%r13), %rax
    imul    $DW_SIZE, %rax, %rcx
    add     X24(%rsp), %rcx
    inc     %rax
    xor     %edx, %edx
    cmp     X25(%rsp), %rax
    cmovae  %rdx, %rax
    mov     %rax, P_DW_HEAD(%r13)
    mov     ST_HEARTBEATS(%r15), %rax
    mov     %rax, DW_HB(%rcx)
    mov     %rdi, DW_ID_LEN(%rcx)
    mov     %rdi, %rdx
    lea     DW_ID(%rcx), %rdi
    COPY_PACKED (40 + 32)
    jmp     1b
9:  LEAVE   240
END_FUNCTION libp2p_ctl_idontwant
.endm

.p2align 4
.space 640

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

/* libp2p_mesh_remove(peer index, topic index): the peer leaves our mesh of the topic, with the mesh failure penalty. */
LOCAL_FUNCTION libp2p_mesh_remove
    ENTER   64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    call    libp2p_score_mesh_leave
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    PEER_TOPIC_AT 64
    andq    $~PTF_MESH, PT_FLAGS(%rax)
    mov     %rbp, %rdi
    TOPIC_AT 32
    decq    T_MESH(%rax)
    LEAVE   64
END_FUNCTION libp2p_mesh_remove

/*
 * libp2p_candidates(topic index, need flags, refuse flags, floor) -> the count
 * of peers in the list at SC_LIST (u32 peer indexes): gossipsub peers
 * subscribed to the topic whose entry has every need flag and no refuse
 * flag, whose score is at or above floor (xmm0), and, when the backoff bit
 * of refuse is set, outside a backoff.
 * rbx topic index, rbp need, r12 refuse, r13 peer index, X23 count,
 * X24 list, X25 peer; 32(%rsp) the floor.
 */
.set CAND_BACKOFF, 0x100
.set CAND_OUTBOUND, 0x200               /* need: outbound peers only */
LOCAL_FUNCTION libp2p_candidates
    ENTER   80
    movsd   %xmm0, 32(%rsp)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    or      $PTF_SUBSCRIBED, %rbp
    mov     %rdx, %r12
    xor     %r13d, %r13d
    movq    $0, X23(%rsp)
    SCR     %rax, SC_LIST
    mov     %rax, X24(%rsp)
1:  cmp     ST_PEER_COUNT(%r15), %r13
    jae     9f
    mov     %r13, %rdi
    PEER_AT (32 + 16)
    mov     %rax, X25(%rsp)
    mov     %rax, %rdi
    GS_READY (32 + 16)
    test    %rax, %rax
    jz      2f
    mov     X25(%rsp), %rax
    movsd   P_SCORE(%rax), %xmm0
    movsd   32(%rsp), %xmm1
    ucomisd %xmm0, %xmm1
    ja      2f
    test    $CAND_OUTBOUND, %rbp
    jz      11f
    testq   $PF_OUTBOUND, P_FLAGS(%rax)
    jz      2f
11: mov     %r13, %rdi
    mov     %rbx, %rsi
    PEER_TOPIC_AT 80
    mov     PT_FLAGS(%rax), %rcx
    mov     %rbp, %rdx
    and     $0xFF, %rdx
    mov     %rcx, %r8
    and     %rdx, %r8
    cmp     %rdx, %r8
    jne     2f
    mov     %r12, %rdx
    and     $0xFF, %rdx
    test    %rdx, %rcx
    jnz     2f
    test    $CAND_BACKOFF, %r12
    jz      12f
    mov     SC_NOW(%r14), %rdx
    cmp     PT_BACKOFF(%rax), %rdx
    jb      2f
12: mov     X24(%rsp), %rax
    mov     X23(%rsp), %rcx
    movl    %r13d, (%rax,%rcx,4)
    incq    X23(%rsp)
2:  inc     %r13
    jmp     1b
9:  mov     X23(%rsp), %rax
    LEAVE   80
END_FUNCTION libp2p_candidates

/* libp2p_shuffle(list, count): a random order of the u32 values (Fisher-Yates). rbx list, rbp count. */
LOCAL_FUNCTION libp2p_shuffle
    ENTER   0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
1:  cmp     $1, %rbp
    jbe     9f
    mov     %rbp, %rdi
    call    libp2p_random_below
    dec     %rbp
    movl    (%rbx,%rax,4), %ecx
    movl    (%rbx,%rbp,4), %edx
    movl    %edx, (%rbx,%rax,4)
    movl    %ecx, (%rbx,%rbp,4)
    jmp     1b
9:  LEAVE   0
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
    call    libp2p_candidates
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
    call    libp2p_candidates
    mov     %rax, X23(%rsp)
    mov     %r13, %rdi
    mov     %rax, %rsi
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

/*
 * libp2p_on_unsubscribe(event): we leave a topic, and our partial flags of it
 * end: every mesh peer gets PRUNE with unsubscribe_backoff and leaves the
 * mesh; every gossipsub peer hears of it. rbx topic, rbp topic index, r12
 * peer index.
 */
.macro EMIT_ON_UNSUBSCRIBE
LOCAL_FUNCTION libp2p_on_unsubscribe
    ENTER   336
    lea     LIBP2P_EV_TOPIC(%rdi), %rax
    mov     LIBP2P_EV_TOPIC_LEN(%rdi), %rsi
    mov     %rax, %rdi
    FIND_TOPIC 80
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbx
    mov     T_FLAGS(%rbx), %rax
    test    $TF_SUBSCRIBED, %rax
    jz      9f
    and     $~(TF_SUBSCRIBED | TF_REQUESTS_PARTIAL | TF_SUPPORTS_PARTIAL), %rax
    mov     %rax, T_FLAGS(%rbx)
    mov     %rbx, %rdi
    TOPIC_IDX 32
    mov     %rax, %rbp
    xor     %r12d, %r12d
1:  cmp     ST_PEER_COUNT(%r15), %r12
    jae     3f
    mov     %r12, %rdi
    mov     %rbp, %rsi
    PEER_TOPIC_AT 48
    testq   $PTF_MESH, PT_FLAGS(%rax)
    jz      2f
    mov     %r12, %rdi
    mov     %rbp, %rsi
    mov     (ST_CONFIG + LIBP2P_CFG_UNSUB_BACKOFF_MS)(%r15), %rdx
    PRUNE_TO
    mov     %r12, %rdi
    mov     %rbp, %rsi
    call    libp2p_mesh_remove
2:  inc     %r12
    jmp     1b
3:  mov     %rbx, %rdi
    xor     %esi, %esi
    GS_ANNOUNCE
    mov     %rbx, %rdi
    call    libp2p_topic_tidy
9:  LEAVE   336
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
    and     $-8, %rcx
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
    call    libp2p_candidates
    jmp     6f
2:  testq   $TF_SUBSCRIBED, T_FLAGS(%rbp)
    jz      3f
    movabs  $(0xFFF0000000000000), %rax       /* the mesh, at any score: -infinity */
    movq    %rax, %xmm0
    mov     %r12, %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    call    libp2p_candidates
    jmp     6f
3:  mov     %rbp, %rdi                      /* the fanout */
    mov     %r12, %rsi
    call    libp2p_fanout_list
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

/*
 * libp2p_fanout_list(topic, topic index) -> the count of the fanout peers of
 * a topic we do not subscribe to, in SC_LIST: an empty fanout is filled
 * first with up to D subscribed peers at or above publish_threshold, at
 * random. Our last publish to the topic is now.
 * rbx topic, rbp topic index, r12 list, r13 count, X23 i.
 */
LOCAL_FUNCTION libp2p_fanout_list
    ENTER   32
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     SC_NOW(%r14), %rax
    mov     %rax, T_FANOUT_LAST(%rbx)
    cmpq    $0, T_FANOUT(%rbx)
    jne     5f
    movsd   (ST_CONFIG + LIBP2P_CFG_PUBLISH_THRESHOLD)(%r15), %xmm0
    mov     %rbp, %rdi
    xor     %esi, %esi
    xor     %edx, %edx
    call    libp2p_candidates
    mov     %rax, %r13
    SCR     %r12, SC_LIST
    mov     %r12, %rdi
    mov     %r13, %rsi
    call    libp2p_shuffle
    mov     (ST_CONFIG + LIBP2P_CFG_D)(%r15), %rcx
    cmp     %rcx, %r13
    cmovae  %rcx, %r13
    movq    $0, X23(%rsp)
4:  mov     X23(%rsp), %rax
    cmp     %r13, %rax
    jae     5f
    movl    (%r12,%rax,4), %edi
    mov     %rbp, %rsi
    PEER_TOPIC_AT 32
    orq     $PTF_FANOUT, PT_FLAGS(%rax)
    incq    T_FANOUT(%rbx)
    incq    X23(%rsp)
    jmp     4b
5:  movabs  $0xFFF0000000000000, %rax       /* the fanout, at any score: -infinity */
    movq    %rax, %xmm0
    mov     %rbp, %rdi
    mov     $PTF_FANOUT, %esi
    xor     %edx, %edx
    call    libp2p_candidates
    LEAVE   32
END_FUNCTION libp2p_fanout_list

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
    mov     %rbp, %rdi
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
    movabs  $0xFFF0000000000000, %rax
    movq    %rax, %xmm0
    mov     PD_TOPIC(%rbp), %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    call    libp2p_candidates
    mov     %rax, X26(%rsp)
    SCR     %rax, SC_LIST
    mov     %rax, X25(%rsp)
    movq    $0, X24(%rsp)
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
    cmpq    $0, 48(%rsp)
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
4:  movq    $0, PD_DATA(%rbp)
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
    call    libp2p_candidates
    jmp     2f
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    call    libp2p_fanout_list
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

/*
 * libp2p_on_partial_send(event): PARTIAL_SEND: one PartialMessagesExtension
 * to a connected peer that has the extension, when partial_messages is on.
 * The message goes only to a peer that wants partial messages on the topic.
 * Nothing goes when no metadata or message is left.
 * rbx event, rbp peer, r12 with message, r13 peer index.
 */
LOCAL_FUNCTION libp2p_on_partial_send
    ENTER   320
    mov     %rdi, %rbx
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(%r15)
    je      9f
    mov     LIBP2P_EV_PSEND_PEER(%rbx), %rdi
    LIVE_SLOT_LOOKUP libp2p_peer, 32
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbp
    testq   $PF_PARTIAL, P_FLAGS(%rbp)
    jz      9f
    mov     %rbp, %rdi
    PEER_IDX 32
    mov     %rax, %r13
    xor     %r12d, %r12d
    cmpq    $0, LIBP2P_EV_PSEND_MSG_LEN(%rbx)
    je      1f
    lea     LIBP2P_EV_PSEND_BYTES(%rbx), %rdi
    mov     LIBP2P_EV_PSEND_TOPIC_LEN(%rbx), %rsi
    FIND_TOPIC 64
    test    %rax, %rax
    jz      1f
    mov     %rax, %rdi
    TOPIC_IDX 32
    mov     %rax, %rsi
    mov     %r13, %rdi
    PARTIAL_FLAGS 32
    and     $LIBP2P_PARTIAL_REQUESTS, %eax
    mov     %rax, %r12
1:  mov     LIBP2P_EV_PSEND_META_LEN(%rbx), %rax
    or      %r12, %rax
    jz      9f
    sub     %r15, %rbp
    lea     32(%rsp), %rsi
    mov     %rbp, 40(%rsi)
    movq    $(10), 48(%rsi)
    mov     LIBP2P_EV_PSEND_TOPIC_LEN(%rbx), %rax
    mov     %rax, 56(%rsi)
    movq    $(LIBP2P_EV_PSEND_BYTES), 64(%rsi)
    add     $(LIBP2P_EV_PSEND_BYTES + 7), %rax
    and     $(-8), %rax
    movq    $(18), 72(%rsi)
    mov     LIBP2P_EV_PSEND_GROUP_LEN(%rbx), %rcx
    mov     %rcx, 80(%rsi)
    mov     %rax, 88(%rsi)
    add     %rcx, %rax
    add     $(7), %rax
    and     $(-8), %rax
    lea     96(%rsi), %rdi
    mov     LIBP2P_EV_PSEND_META_LEN(%rbx), %rcx
    test    %r12, %r12
    jz      2f
    movq    $(26), (%rdi)
    mov     LIBP2P_EV_PSEND_MSG_LEN(%rbx), %rdx
    mov     %rdx, 8(%rdi)
    lea     7(%rax,%rcx), %rdx
    and     $(-8), %rdx
    mov     %rdx, 16(%rdi)
    add     $(24), %rdi
2:  test    %rcx, %rcx
    jz      3f
    movq    $(34), (%rdi)
    mov     %rcx, 8(%rdi)
    mov     %rax, 16(%rdi)
    add     $(24), %rdi
3:  movq    $(0), (%rdi)
    mov     %r15, %rdi
    mov     %rbx, %rdx
    call    libp2p_gs_send_partial
9:  LEAVE   320
END_FUNCTION libp2p_on_partial_send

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
