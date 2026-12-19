/*
 * gossipsub timers of the x86-64 core: validation timeouts, retained
 * scores, the heartbeat (promises, mesh and fanout maintenance, gossip, the
 * message cache windows, the seen cache) and score decay. Included by
 * gossip.s.
 */

/*
 * libp2p_gossip_timers(): messages the application did not judge within
 * validation_ms are dropped (MESSAGE_STATUS dropped); retained scores past
 * retain_score end; the heartbeat and decay run when due. Then a wakeup at
 * the next of these times.
 * rbx slot, rbp slots left, r12 now.
 */
LOCAL_FUNCTION libp2p_gossip_timers
    ENTER   32
    mov     SC_NOW(%r14), %r12
    TABLE   %rbx, ST_PEND_OFF
    mov     ST_PEND_COUNT(%r15), %rbp
1:  test    %rbp, %rbp
    jz      3f
    cmpl    $0, PD_STATE(%rbx)
    je      2f
    mov     PD_TIME(%rbx), %rdi
    add     (ST_CONFIG + LIBP2P_CFG_VALIDATION_MS)(%r15), %rdi
    cmp     %rdi, %r12
    jb      11f
    ACTION_ROOM 48
    cmp     $64, %rax
    jb      12f
    HANDLE_LOOKUP ST_PEND_OFF, HANDLE_PEND_SCALE, %rbx, 32
    movq    $LIBP2P_ACTION_MESSAGE_STATUS, 32(%rsp)
    mov     %rax, 40(%rsp)
    movq    $LIBP2P_MSG_DROPPED, 48(%rsp)
    mov     SC_ACTIONS(%r14), %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_status
    mov     %rbx, %rcx
    sub     %r15, %rcx
    mov     %rcx, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_pend_free
    jmp     2f
11: WAKE_AT 32
    jmp     2f
12: mov     %r12, %rdi                      /* no room: next step */
    WAKE_AT 32
2:  add     $PD_SIZE, %rbx
    dec     %rbp
    jmp     1b
3:  TABLE   %rbx, ST_PEER_OFF               /* retained scores */
    mov     ST_PEER_COUNT(%r15), %rbp
4:  test    %rbp, %rbp
    jz      5f
    cmpl    $PS_RETAINED, P_STATE(%rbx)
    jne     41f
    mov     P_EXPIRE(%rbx), %rdi
    cmp     %rdi, %r12
    jb      42f
    RELEASE_PEER %rbx
    jmp     41f
42: WAKE_AT 32
41: add     $P_SIZE, %rbx
    dec     %rbp
    jmp     4b
5:  cmp     ST_HEARTBEAT_AT(%r15), %r12     /* the heartbeat */
    jb      6f
    call    libp2p_heartbeat
    mov     ST_HEARTBEAT_AT(%r15), %rax
    mov     (ST_CONFIG + LIBP2P_CFG_HEARTBEAT_MS)(%r15), %rcx
    add     %rcx, %rax
    lea     (%r12,%rcx), %rdx
    cmp     %r12, %rax
    cmovbe  %rdx, %rax
    mov     %rax, ST_HEARTBEAT_AT(%r15)
6:  WAKE_AT_FIELD %r15, ST_HEARTBEAT_AT
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_SCORING)(%r15)
    je      9f
    cmp     ST_DECAY_AT(%r15), %r12         /* score decay */
    jb      8f
    mov     %r15, %rdi
    call    libp2p_score_decay
    mov     ST_DECAY_AT(%r15), %rax
    mov     (ST_CONFIG + LIBP2P_CFG_DECAY_INTERVAL_MS)(%r15), %rcx
    add     %rcx, %rax
    lea     (%r12,%rcx), %rdx
    cmp     %r12, %rax
    cmovbe  %rdx, %rax
    mov     %rax, ST_DECAY_AT(%r15)
8:  WAKE_AT_FIELD %r15, ST_DECAY_AT
9:  LEAVE   32
END_FUNCTION libp2p_gossip_timers

.p2align 4
.space 496

.macro EMIT_HEARTBEAT
/*
 * libp2p_heartbeat(): scores of this heartbeat; IHAVE and IDONTWANT counters reset; broken
 * promises cost a behaviour penalty; mesh maintenance of each topic we
 * subscribe to, fanout maintenance of the others; gossip; then the message
 * cache moves to a new window and old seen entries leave.
 * rbx slot or topic index, rbp count, r12 topic, r13 now.
 */
LOCAL_FUNCTION libp2p_heartbeat
    ENTER   64
    mov     SC_NOW(%r14), %r13
    call    libp2p_score_all
    TABLE   %rbx, ST_PEER_OFF               /* IHAVE and IDONTWANT counters */
    mov     ST_PEER_COUNT(%r15), %rbp
1:  test    %rbp, %rbp
    jz      2f
    movq    $(0), P_IHAVE_COUNT(%rbx)
    movq    $(0), P_IHAVE_IDS(%rbx)
    movq    $(0), P_DW_COUNT(%rbx)
    add     $P_SIZE, %rbx
    dec     %rbp
    jmp     1b
2:  TABLE   %rbx, ST_PROMISE_OFF            /* broken promises */
    mov     $LIBP2P_PROMISES, %ebp
3:  test    %rbp, %rbp
    jz      4f
    mov     PR_PEER(%rbx), %rdi
    cmp     $NONE, %rdi
    je      31f
    cmp     PR_DEADLINE(%rbx), %r13
    jb      31f
    movq    $NONE, PR_PEER(%rbx)
    PEER_AT 32
    mov     %rax, %rdi
    add     $P_BEHAVIOUR, %rdi
    lea     .Llibp2p_penalty_one(%rip), %rsi
    call    libp2p_behaviour_penalty
31: add     $PR_SIZE, %rbx
    dec     %rbp
    jmp     3b
4:  xor     %ebx, %ebx                      /* the topics */
    mov     ST_TOPIC_COUNT(%r15), %rbp
5:  cmp     %rbp, %rbx
    jae     7f
    mov     %rbx, %rdi
    TOPIC_AT 32
    mov     %rax, %r12
    cmpq    $(0), T_USED(%r12)
    je      6f
    testq   $TF_SUBSCRIBED, T_FLAGS(%r12)
    jz      51f
    mov     %rbx, %rdi
    call    libp2p_mesh_maintain
    jmp     52f
51: cmpq    $(0), T_FANOUT(%r12)
    je      6f
    mov     ST_PEER_COUNT(%r15), %rax
    mov     %rax, 32(%rsp)
    mov     ST_TOPIC_COUNT(%r15), %rax
    shl     $(6), %rax
    mov     %rax, 40(%rsp)
    mov     $PTF_FANOUT, %rax
    mov     %rax, 48(%rsp)
    movq    $(0), 56(%rsp)
    CFG     %rax, LIBP2P_CFG_PUBLISH_THRESHOLD
    mov     %rax, 64(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 72(%rsp)
    CFG     %rax, LIBP2P_CFG_D
    mov     %rax, 80(%rsp)
    CFG     %rax, LIBP2P_CFG_FANOUT_TTL_MS
    mov     %rax, 88(%rsp)
    TABLE   %rdi, ST_PEER_OFF
    TABLE   %rsi, ST_PT_OFF
    mov     %rbx, %rax
    shl     $(6), %rax
    add     %rax, %rsi
    lea     32(%rsp), %rdx
    SCR     %rcx, SC_LIST
    mov     %r12, %r8
    lea     ST_DRBG_KEY(%r15), %r9
    call    libp2p_fanout_maintain
52: mov     %rbx, %rdi
    call    libp2p_emit_gossip
6:  inc     %rbx
    jmp     5b
7:  incq    ST_HEARTBEATS(%r15)
    mov     %r15, %rdi
    call    libp2p_mc_shift
    TABLE   %rdi, ST_SEEN_INDEX_OFF
    lea     32(%rsp), %rsi
    TABLE   %rdx, ST_SEEN_OFF
    lea     ST_SEEN_USED(%r15), %rcx
    mov     ST_SEEN_COUNT(%r15), %rax
    mov     %rax, 32(%rsi)
    shl     $(1), %rax
    mov     %rax, (%rsi)
    movq    $(0), 8(%rsi)
    movq    $SN_SIZE, 16(%rsi)
    mov     ST_SEEN_HEAD(%r15), %rax
    mov     %rax, 24(%rsi)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 40(%rsi)
    CFG     %rax, LIBP2P_CFG_SEEN_TTL_MS
    mov     %rax, 48(%rsi)
    call    libp2p_seen_expire
    LEAVE   64
END_FUNCTION libp2p_heartbeat
.endm

/*
 * libp2p_list_score(list, index, state, result) -> status 0.
 * Copy the selected peer's eight score bytes to the caller's result word.
 */
LOCAL_FUNCTION libp2p_list_score
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    movl    (%rdi,%rsi,4), %eax
    imul    $P_SIZE, %rax, %rax
    add     ST_PEER_OFF(%rdx), %rax
    add     %rdx, %rax
    mov     P_SCORE(%rax), %rax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_list_score

/*
 * libp2p_list_outbound(list, index, state, result) -> status 0.
 * Read the aligned heartbeat list's selected u32 peer ID, and write the
 * outbound flag as a u64. The caller supplies established list/table bounds.
 */
LOCAL_FUNCTION libp2p_list_outbound
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    movl    (%rdi,%rsi,4), %eax
    imul    $P_SIZE, %rax, %rax
    add     ST_PEER_OFF(%rdx), %rax
    add     %rdx, %rax
    mov     P_FLAGS(%rax), %rax
    and     $PF_OUTBOUND, %rax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_list_outbound

/* libp2p_sort_score(list, count, peers) -> status 0.
 * Stable descending insertion. Use the binary64 ordering of raw score bits,
 * folding the signed zeros together. An unordered pair always shifts, as
 * with the original ordered >= test (new NaN gets the top sentinel, old
 * NaN gets the bottom one). Neither sentinel is a numeric score.
 */
.macro EMIT_SORT_SCORE
LOCAL_FUNCTION libp2p_sort_score
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     $(1), %ecx
1:  cmp     %rsi, %rcx
    jae     9f
    mov     (%rdi,%rcx,4), %r9d
    imul    $P_SIZE, %r9, %r10
    add     %rdx, %r10
    mov     P_SCORE(%r10), %r10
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
    mov     %rcx, %r8
2:  cmp     $(0), %r8
    je      3f
    lea     -1(%r8), %rax
    mov     (%rdi,%rax,4), %r11d
    imul    $P_SIZE, %r11, %r11
    add     %rdx, %r11
    mov     P_SCORE(%r11), %r11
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
    cmp     %r10, %r11
    jae     3f
    lea     -1(%r8), %rax
    mov     (%rdi,%rax,4), %r11d
    mov     %r11d, (%rdi,%r8,4)
    mov     %rax, %r8
    jmp     2b
3:  mov     %r9d, (%rdi,%r8,4)
    add     $(1), %rcx
    jmp     1b
9:  mov     $(0), %eax
    ret
END_FUNCTION libp2p_sort_score
.endm

/* libp2p_add_from_list(state, request, list) -> status.
 * Request holds the topic index, entry count and current time.
 * Each list element is a little-endian u32 peer index. */
.macro EMIT_ADD_FROM_LIST
LOCAL_FUNCTION libp2p_add_from_list
    sub     $(104), %rsp
    UNWIND_ALLOC 104
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     8(%rsi), %r8
1:  test    %r8, %r8
    jz      9f
    movl    (%rdx), %eax
    add     $(4), %rdx
    sub     $(1), %r8
    mov     %rdx, 16(%rsp)
    mov     %r8, 24(%rsp)
    mov     %rax, 40(%rsp)
    mov     (%rsi), %rcx
    mov     %rcx, 48(%rsp)
    mov     16(%rsi), %rcx
    mov     %rcx, 56(%rsp)
    mov     (%rsp), %rdi
    lea     40(%rsp), %rsi
    call    libp2p_mesh_add
    mov     16(%rsp), %rdx
    mov     24(%rsp), %r8
    mov     8(%rsp), %rsi
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(104), %rsp
    UNWIND_FREE 104
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_add_from_list
.endm
.p2align 4


/*
 * libp2p_mesh_maintain(topic index): mesh peers that are not ready or score
 * below 0 leave with PRUNE; below D_low the mesh grows to D; above D_high
 * it shrinks to D, keeping the D_score best and D_out outbound peers;
 * then it takes outbound peers up to D_out; every opportunistic_ticks
 * heartbeats, a mesh whose median score is below the threshold takes peers
 * above the median.
 * rbx topic index, rbp topic, r12 list, r13 count, X23 i, X24 mesh count
 * or peer, X25 a limit.
 */
.macro ADD_LIST
    mov     %rbx, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 16(%rsp)
    mov     %r15, %rdi
    mov     %rsp, %rsi
    mov     %r12, %rdx
    call    libp2p_add_from_list
.endm
.macro EMIT_MESH_MAINTAIN
LOCAL_FUNCTION libp2p_mesh_maintain
    ENTER   64
    mov     %rdi, %rbx
    TOPIC_AT 32
    mov     %rax, %rbp
    SCR     %r12, SC_LIST
    movq    $(0), X23(%rsp)                   /* mesh peers not ready or below 0 */
1:  mov     X23(%rsp), %rax
    cmp     ST_PEER_COUNT(%r15), %rax
    jae     3f
    mov     %rax, %rdi
    mov     %rbx, %rsi
    PEER_TOPIC_AT 64
    testq   $PTF_MESH, PT_FLAGS(%rax)
    jz      2f
    mov     X23(%rsp), %rdi
    PEER_AT 32
    mov     %rax, X24(%rsp)
    mov     %rax, %rdi
    GS_READY 32
    test    %rax, %rax
    jz      11f
    mov     X24(%rsp), %rax
    movsd   P_SCORE(%rax), %xmm0
    xorpd   %xmm1, %xmm1
    ucomisd %xmm0, %xmm1
    jbe     2f
    mov     X23(%rsp), %rdi
    mov     %rbx, %rsi
    mov     (ST_CONFIG + LIBP2P_CFG_PRUNE_BACKOFF_MS)(%r15), %rdx
    PRUNE_TO
11: mov     X23(%rsp), %rdi
    mov     %rbx, %rsi
    MESH_REMOVE
2:  incq    X23(%rsp)
    jmp     1b
3:  mov     T_MESH(%rbp), %rax              /* too few */
    mov     %rax, X24(%rsp)
    cmp     (ST_CONFIG + LIBP2P_CFG_D_LOW)(%r15), %rax
    jae     4f
    xorpd   %xmm0, %xmm0
    mov     %rbx, %rdi
    xor     %esi, %esi
    mov     $(PTF_MESH | CAND_BACKOFF), %edx
    CANDIDATES 32
    mov     %rax, %r13
    mov     %r12, %rdi
    mov     %r13, %rsi
    movq    $(0), 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdx
    call    libp2p_shuffle
    mov     (ST_CONFIG + LIBP2P_CFG_D)(%r15), %rsi
    sub     X24(%rsp), %rsi
    cmp     %rsi, %r13
    cmovb   %r13, %rsi
    ADD_LIST
4:  mov     T_MESH(%rbp), %rax              /* too many */
    mov     %rax, X24(%rsp)
    cmp     (ST_CONFIG + LIBP2P_CFG_D_HIGH)(%r15), %rax
    jbe     6f
    movabs  $(0xFFF0000000000000), %rax
    movq    %rax, %xmm0
    mov     %rbx, %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    CANDIDATES 32
    mov     %rax, %r13
    mov     %r12, %rdi
    mov     %r13, 80(%rsp)
    lea     80(%rsp), %rsi
    TABLE   %rdx, ST_PEER_OFF
    call    libp2p_sort_score
    mov     (ST_CONFIG + LIBP2P_CFG_D_SCORE)(%r15), %rax    /* the best D_score stay; the rest in random order */
    cmp     %r13, %rax
    cmovae  %r13, %rax
    mov     %r12, %rdi
    mov     %r13, %rsi
    sub     %rax, %rsi
    movq    %rax, 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdx
    call    libp2p_shuffle
    mov     (ST_CONFIG + LIBP2P_CFG_D)(%r15), %rax          /* kept: list[0..D) */
    mov     %rax, X25(%rsp)
    mov     %rax, 32(%rsp)
    mov     %r13, 40(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_D_OUT)(%r15), %rcx
    mov     %rcx, 48(%rsp)
    mov     %r12, %rdi
    lea     32(%rsp), %rsi
    mov     %r15, %rdx
    call    libp2p_keep_outbound
    mov     X25(%rsp), %rax
    mov     %rax, X23(%rsp)
5:  mov     X23(%rsp), %rax
    cmp     %r13, %rax
    jae     6f
    movl    (%r12,%rax,4), %edi
    mov     %rbx, %rsi
    mov     (ST_CONFIG + LIBP2P_CFG_PRUNE_BACKOFF_MS)(%r15), %rdx
    PRUNE_TO
    mov     X23(%rsp), %rax
    movl    (%r12,%rax,4), %edi
    mov     %rbx, %rsi
    MESH_REMOVE
    incq    X23(%rsp)
    jmp     5b
6:  mov     T_MESH(%rbp), %rax              /* outbound quota */
    mov     %rax, X24(%rsp)
    cmp     (ST_CONFIG + LIBP2P_CFG_D_LOW)(%r15), %rax
    jb      7f
    movabs  $(0xFFF0000000000000), %rax
    movq    %rax, %xmm0
    mov     %rbx, %rdi
    mov     $(PTF_MESH | CAND_OUTBOUND), %esi
    xor     %edx, %edx
    CANDIDATES 32
    mov     (ST_CONFIG + LIBP2P_CFG_D_OUT)(%r15), %rcx
    sub     %rax, %rcx
    jbe     7f
    mov     %rcx, X25(%rsp)
    xorpd   %xmm0, %xmm0
    mov     %rbx, %rdi
    mov     $CAND_OUTBOUND, %esi
    mov     $(PTF_MESH | CAND_BACKOFF), %edx
    CANDIDATES 32
    mov     %rax, %r13
    mov     %r12, %rdi
    mov     %r13, %rsi
    movq    $(0), 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdx
    call    libp2p_shuffle
    mov     X25(%rsp), %rsi
    cmp     %rsi, %r13
    cmovb   %r13, %rsi
    ADD_LIST
7:  mov     (ST_CONFIG + LIBP2P_CFG_OPPORTUNISTIC_TICKS)(%r15), %rcx    /* opportunistic grafting */
    test    %rcx, %rcx
    jz      9f
    mov     ST_HEARTBEATS(%r15), %rax
    xor     %edx, %edx
    div     %rcx
    test    %rdx, %rdx
    jnz     9f
    mov     T_MESH(%rbp), %rax
    mov     %rax, X24(%rsp)
    cmp     $(1), %rax
    jbe     9f
    movabs  $(0xFFF0000000000000), %rax
    movq    %rax, %xmm0
    mov     %rbx, %rdi
    mov     $PTF_MESH, %esi
    xor     %edx, %edx
    CANDIDATES 32
    mov     %rax, %r13
    cmp     $(1), %r13
    jbe     9f
    mov     %r12, %rdi
    mov     %r13, 80(%rsp)
    lea     80(%rsp), %rsi
    TABLE   %rdx, ST_PEER_OFF
    call    libp2p_sort_score
    mov     %r13, %rax
    shr     $(1), %rax
    mov     %rax, 80(%rsp)
    mov     %r12, %rdi
    lea     80(%rsp), %rsi
    mov     %r15, %rdx
    lea     88(%rsp), %rcx
    call    libp2p_list_score
    movsd   88(%rsp), %xmm0
    movsd   (ST_CONFIG + LIBP2P_CFG_OPPORTUNISTIC_THRESHOLD)(%r15), %xmm1
    ucomisd %xmm1, %xmm0
    jae     9f
    movq    %xmm0, %rax                     /* above the median: the next double up is the floor */
    inc     %rax
    xorpd   %xmm1, %xmm1
    ucomisd %xmm1, %xmm0
    jae     71f
    sub     $(2), %rax
71: movq    %rax, %xmm0
    mov     %rbx, %rdi
    xor     %esi, %esi
    mov     $(PTF_MESH | CAND_BACKOFF), %edx
    CANDIDATES 32
    mov     %rax, %r13
    mov     %r12, %rdi
    mov     %r13, %rsi
    movq    $(0), 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdx
    call    libp2p_shuffle
    mov     (ST_CONFIG + LIBP2P_CFG_OPPORTUNISTIC_PEERS)(%r15), %rsi
    cmp     %rsi, %r13
    cmovb   %r13, %rsi
    ADD_LIST
9:  LEAVE   64
END_FUNCTION libp2p_mesh_maintain
.endm
.p2align 4
.space 1184
.p2align 4
.space 80

/*
 * libp2p_keep_outbound(list, limits, state): limits holds kept, count and
 * the quota as three u64 words. Outbound peers from list[kept..count) take the
 * places of the last inbound kept peers.
 * rbx list, rbp kept, r12 count, r13 outbound kept, X23 i, X24 j.
 */
/* The two words are disjoint from the borrowed list and state. */
.macro LIST_OUTBOUND
    mov     %rsi, 32(%rsp)
    mov     %rbx, %rdi
    lea     32(%rsp), %rsi
    mov     X26(%rsp), %rdx
    lea     40(%rsp), %rcx
    call    libp2p_list_outbound
    mov     40(%rsp), %rax
.endm

LOCAL_FUNCTION libp2p_keep_outbound
    ENTER   16
    mov     %rdi, %rbx
    mov     %rdx, X26(%rsp)
    mov     (%rsi), %rbp
    mov     8(%rsi), %r12
    mov     16(%rsi), %rax
    mov     %rax, X25(%rsp)
    cmp     %r12, %rbp
    cmovae  %r12, %rbp
    xor     %r13d, %r13d
    movq    $0, X23(%rsp)
1:  mov     X23(%rsp), %rsi
    cmp     %rbp, %rsi
    jae     2f
    LIST_OUTBOUND
    add     %rax, %r13
    incq    X23(%rsp)
    jmp     1b
2:  mov     %rbp, X23(%rsp)                 /* outbound candidates beyond the kept part */
    mov     %rbp, X24(%rsp)                 /* the next kept place to give up, from the end */
3:  cmp     X25(%rsp), %r13
    jae     9f
    mov     X23(%rsp), %rsi
    cmp     %r12, %rsi
    jae     9f
    LIST_OUTBOUND
    test    %rax, %rax
    jz      5f
4:  mov     X24(%rsp), %rsi                 /* an inbound kept peer to swap out */
    test    %rsi, %rsi
    jz      9f
    dec     %rsi
    mov     %rsi, X24(%rsp)
    LIST_OUTBOUND
    test    %rax, %rax
    jnz     4b
    mov     X23(%rsp), %rax
    mov     X24(%rsp), %rcx
    movl    (%rbx,%rax,4), %edx
    movl    (%rbx,%rcx,4), %esi
    movl    %edx, (%rbx,%rcx,4)
    movl    %esi, (%rbx,%rax,4)
    inc     %r13
5:  incq    X23(%rsp)
    jmp     3b
9:  xor     %eax, %eax
    LEAVE   16
END_FUNCTION libp2p_keep_outbound

/* Fanout maintenance takes peers, column, transfer, list, topic and drbg.
 * The candidate request selects existing members. Degree and TTL follow it.
 * Rebuild membership from the survivors, then draw only from nonmembers. */
.macro EMIT_FANOUT_MAINTAIN
LOCAL_FUNCTION libp2p_fanout_maintain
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
    mov     48(%rdx), %rax
    mov     %rax, 56(%rsp)
    mov     40(%rdx), %rax
    sub     T_FANOUT_LAST(%r8), %rax
    mov     56(%rdx), %r10
    cmp     %rax, %r10
    jae     1f
    movq    $(0), 0(%rdx)
    movq    $(0), 56(%rsp)
    mov     T_FLAGS(%r8), %rax
    or      T_PEERS(%r8), %rax
    or      T_MESH(%r8), %rax
    jnz     2f
    movq    $(0), T_USED(%r8)
    jmp     2f
1:  call    libp2p_candidates
2:  mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     24(%rsp), %rcx
    mov     32(%rsp), %r8
    mov     0(%rdx), %r9
    mov     %r9, T_FANOUT(%r8)
    mov     8(%rdx), %r8
    mov     48(%rsp), %rax
    mov     %rsi, %r10
6:  test    %rax, %rax
    jz      7f
    mov     PT_FLAGS(%r10), %r11
    and     $(-5), %r11
    mov     %r11, PT_FLAGS(%r10)
    add     %r8, %r10
    sub     $(1), %rax
    jmp     6b
7:  xor     %eax, %eax
8:  cmp     %r9, %rax
    jae     9f
    mov     (%rcx,%rax,4), %r10d
    imul    %r8, %r10
    add     %rsi, %r10
    mov     PT_FLAGS(%r10), %r11
    or      $PTF_FANOUT, %r11
    mov     %r11, PT_FLAGS(%r10)
    add     $(1), %rax
    jmp     8b
9:  mov     56(%rsp), %rax
    cmp     %rax, %r9
    jae     5f
    sub     %r9, %rax
    mov     %rax, 56(%rsp)
    mov     48(%rsp), %rax
    mov     %rax, 0(%rdx)
    movq    $(0), 16(%rdx)
    movq    $PTF_FANOUT, 24(%rdx)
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
3:  mov     T_FANOUT(%r8), %rax
    add     %r9, %rax
    mov     %rax, T_FANOUT(%r8)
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
5:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(88), %rsp
    UNWIND_FREE 88
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_maintain
.endm
.p2align 4
.space 544

/*
 * libp2p_emit_gossip(topic index): the IDs of the topic's messages in the last
 * mcache_gossip windows (at most max_ihave_length, chosen at random) go as
 * IHAVE to max(D_lazy, gossip_factor x candidates) peers at random that are
 * not in the mesh or fanout and are at or above gossip_threshold. Of those
 * peers, the ones that get partial messages of the topic from us
 * (libp2p_wants_partial) get no IHAVE: PARTIAL_GOSSIP lists them for the
 * application, also when there are no IDs.
 * rbx topic index, rbp topic, r12 IDs then the list of the action, r13 ID
 * count, X23 i, X24 list or the count left, X25 peers then the action,
 * X26 the first window then the partial count.
 */
.macro EMIT_EMIT_GOSSIP
LOCAL_FUNCTION libp2p_emit_gossip
    ENTER   256
    mov     %rdi, %rbx
    TOPIC_AT (32 + 32)
    mov     %rax, %rbp
    SCR     %r12, SC_IDS
    xor     %r13d, %r13d
    mov     ST_HEARTBEATS(%r15), %rax       /* windows from heartbeats - mcache_gossip + 1 */
    mov     (ST_CONFIG + LIBP2P_CFG_MCACHE_GOSSIP)(%r15), %rcx
    xor     %edx, %edx
    sub     %rcx, %rax
    cmovb   %rdx, %rax
    inc     %rax
    test    %rcx, %rcx
    jnz     1f
    mov     $NONE, %rax                     /* mcache_gossip 0: none */
1:  mov     %rax, X26(%rsp)
    movq    $(0), X23(%rsp)
2:  mov     X23(%rsp), %rax
    cmp     ST_MC_COUNT(%r15), %rax
    jae     4f
    cmp     $(SC_IDS_SIZE / 16), %r13
    jae     4f
    mov     %r15, %rdi
    lea     256(%rsp), %rsi
    lea     264(%rsp), %rdx
    lea     272(%rsp), %rcx
    lea     280(%rsp), %r8
    call    libp2p_mc_args
    mov     272(%rsp), %rdx
    mov     280(%rsp), %rcx
    add     %r15, %rdx
    mov     X23(%rsp), %rax
    imul    %rcx, %rax
    add     %rdx, %rax
    cmpq    $(0), MC_USED(%rax)
    je      3f
    cmp     MC_TOPIC(%rax), %rbx
    jne     3f
    mov     MC_WINDOW(%rax), %rcx
    cmp     X26(%rsp), %rcx
    jb      3f
    lea     MC_ID(%rax), %rcx
    mov     MC_ID_LEN(%rax), %rdx
    mov     %r13, %rsi
    shl     $(4), %rsi
    add     %r12, %rsi
    mov     %rcx, (%rsi)
    mov     %rdx, 8(%rsi)
    inc     %r13
3:  incq    X23(%rsp)
    jmp     2b
4:  test    %r13, %r13
    jnz     40f
    testq   $TF_SUPPORTS_PARTIAL, T_FLAGS(%rbp) /* no IDs: partial gossip only */
    jz      9f
40: mov     (ST_CONFIG + LIBP2P_CFG_MAX_IHAVE_LENGTH)(%r15), %rax   /* at most max_ihave_length of them, at random */
    cmp     %rax, %r13
    jbe     5f
    mov     %rax, X23(%rsp)
    mov     %r13, X24(%rsp)
41: mov     X24(%rsp), %rdi                 /* move random IDs to the front, then cut */
    cmp     X23(%rsp), %rdi
    jbe     42f
    mov     %rdi, 32(%rsp)
    lea     32(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdi
    call    libp2p_random_below
    mov     32(%rsp), %rax
    decq    X24(%rsp)
    shl     $(4), %rax
    add     %r12, %rax
    mov     X24(%rsp), %rcx
    shl     $(4), %rcx
    add     %r12, %rcx
    mov     (%rax), %rdx
    mov     8(%rax), %rsi
    mov     (%rcx), %rdi
    mov     8(%rcx), %r8
    mov     %rdi, (%rax)
    mov     %r8, 8(%rax)
    mov     %rdx, (%rcx)
    mov     %rsi, 8(%rcx)
    jmp     41b
42: mov     X23(%rsp), %r13
5:  movsd   (ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)(%r15), %xmm0
    mov     %rbx, %rdi
    xor     %esi, %esi
    mov     $(PTF_MESH | PTF_FANOUT), %edx
    CANDIDATES 160
    mov     %rax, X25(%rsp)
    test    %rax, %rax
    jz      9f
    SCR     %rax, SC_LIST
    mov     %rax, X24(%rsp)
    mov     %rax, %rdi
    mov     X25(%rsp), %rsi
    movq    $(0), 160(%rsp)
    mov     %rsi, 168(%rsp)
    lea     160(%rsp), %rsi
    lea     ST_DRBG_KEY(%r15), %rdx
    call    libp2p_shuffle
    cvtsi2sdq X25(%rsp), %xmm0              /* max(D_lazy, gossip_factor x candidates) */
    mulsd   (ST_CONFIG + LIBP2P_CFG_GOSSIP_FACTOR)(%r15), %xmm0
    xor     %eax, %eax                      /* toward zero to an unsigned: 0 when not above 0 */
    xorpd   %xmm1, %xmm1
    ucomisd %xmm1, %xmm0
    jbe     51f
    cvttsd2si %xmm0, %rax
51: mov     (ST_CONFIG + LIBP2P_CFG_D_LAZY)(%r15), %rcx
    cmp     %rcx, %rax
    cmovb   %rcx, %rax
    mov     X25(%rsp), %rcx
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     %rax, X25(%rsp)
    movq    $(0), X23(%rsp)
    movq    $(0), X26(%rsp)
6:  mov     X23(%rsp), %rax
    cmp     X25(%rsp), %rax
    jae     7f
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    mov     %rbx, %rsi
    PARTIAL_PREDICATE libp2p_wants_partial, 64
    test    %rax, %rax
    jz      61f
    mov     X23(%rsp), %rax                 /* partial gossip: to the front of the list */
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edx
    mov     X26(%rsp), %rax
    movl    %edx, (%rcx,%rax,4)
    incq    X26(%rsp)
    jmp     62f
61: test    %r13, %r13
    jz      62f
    mov     X23(%rsp), %rax
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    PEER_AT (32 + 32)
    mov     %rax, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    SEND_IDS 1, SC_PLAIN
62: incq    X23(%rsp)
    jmp     6b
7:  cmpq    $(0), X26(%rsp)                   /* PARTIAL_GOSSIP */
    je      9f
    mov     T_LEN(%rbp), %rax
    add     $(LIBP2P_ACT_PL_TOPIC + 7), %rax
    and     $~7, %rax
    mov     %rax, X23(%rsp)
    mov     X26(%rsp), %rsi
    lea     (%rax,%rsi,8), %rsi
    mov     $LIBP2P_ACTION_PARTIAL_GOSSIP, %edi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      9f
    mov     %rax, X25(%rsp)
    mov     T_LEN(%rbp), %rdx
    mov     %rdx, LIBP2P_ACT_PL_TOPIC_LEN(%rax)
    mov     X26(%rsp), %rcx
    mov     %rcx, LIBP2P_ACT_PL_COUNT(%rax)
    lea     LIBP2P_ACT_PL_TOPIC(%rax), %rdi
    lea     T_NAME(%rbp), %rsi
    COPY_PACKED (40 + 64)
    mov     X25(%rsp), %r12
    add     X23(%rsp), %r12                 /* the list of the action */
    movq    $(0), X23(%rsp)
8:  mov     X23(%rsp), %rax
    cmp     X26(%rsp), %rax
    jae     9f
    mov     X24(%rsp), %rcx
    movl    (%rcx,%rax,4), %edi
    PEER_AT (32 + 32)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, %rax, 32
    mov     X23(%rsp), %rcx
    mov     %rax, (%r12,%rcx,8)
    incq    X23(%rsp)
    jmp     8b
9:  LEAVE   256
END_FUNCTION libp2p_emit_gossip
.endm
.p2align 4
.space 1552
