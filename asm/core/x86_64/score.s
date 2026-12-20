/*
 * gossipsub v1.1 peer scores of the x86-64 core: the score function, the
 * counters of P2, P3, P3b, P4 and P7, and their decay. f64 arithmetic in
 * SSE2 scalar registers. A product and a sum round apart (mulsd, then
 * addsd), so every ISA gets the same scores. Included by gossip.s.
 */

/*
 * dst = the smaller of dst and src, as ARM64 fmin: NaN when either is NaN
 * (minsd gives src), and -0 below +0 (minsd gives src for two zeros). src
 * is an xmm register or memory; tmp an xmm register, not dst.
 */
.macro FMIN src, dst, tmp
    movsd   \src, \tmp
    ucomisd \tmp, \dst
    jp      1001f
    jne     1002f
    orpd    \tmp, \dst                    /* equal: two zeros give -0 when either is -0 */
    jmp     1003f
1001: addsd \tmp, \dst                    /* a NaN operand gives NaN */
    jmp     1003f
1002: minsd \tmp, \dst
1003:
.endm

/* Resolve a topic index to a portable scoring-parameter offset or zero. */
LOCAL_FUNCTION libp2p_params
    UNWIND_END_PROLOGUE
    imul    $T_SIZE, (%rsi), %rax
    add     ST_TOPIC_OFF(%rdi), %rax
    lea     (%rdi,%rax), %rsi
    add     $T_PARAMS, %rax
    xor     %ecx, %ecx
    cmpq    $0, T_USED(%rsi)
    cmove   %rcx, %rax
    testq   $TF_PARAMS, T_FLAGS(%rsi)
    cmove   %rcx, %rax
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_SCORING)(%rdi)
    cmove   %rcx, %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_params

/* Use the caller’s frame, then reconstruct a native address only if present. */
.macro TOPIC_PARAMS slot, absent
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_params
    mov     (\slot + 8)(%rsp), %rax
    mov     \slot(%rsp), %rdi
    mov     (\slot + 16)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %rdx
    test    %rax, %rax
    jz      \absent
    add     %r15, %rax
.endm

/*
 * libp2p_score(state, peer, now, result) -> status. GossipSub v1.1:
 * TopicCap(sum of topic weight x (w1 P1 + w2 P2 + w3 P3 + w3b P3b + w4 P4))
 * + w5 P5 + w6 P6 + w7 P7. 0 when scoring is off.
 * rbx peer, rbp peer index, r12 topic index, r13 topics, X23 now, X24
 * params, X25 entry; 32(%rsp) the total. Within a topic: r10 entry,
 * r11 params, xmm2 the topic score.
 */
LOCAL_FUNCTION libp2p_score
    ENTER   64
    mov     %rdi, %r15
    mov     %rsi, %rbx
    mov     %rcx, %r14
    mov     (%rdx), %rax
    mov     %rax, X23(%rsp)
    mov     %rsi, %rdi
    xorpd   %xmm0, %xmm0
    movsd   %xmm0, 32(%rsp)
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_SCORING)(%r15)
    je      90f
    PEER_IDX 48
    mov     %rax, %rbp
    xor     %r12d, %r12d
    mov     ST_TOPIC_COUNT(%r15), %r13
1:  cmp     %r13, %r12
    jae     5f
    mov     %r12, %rdi
    TOPIC_PARAMS 64, 4f
    mov     %rax, X24(%rsp)
    mov     %rbp, %rdi
    mov     %r12, %rsi
    PEER_TOPIC_AT 64
    mov     %rax, X25(%rsp)
    mov     X24(%rsp), %r11
    mov     X25(%rsp), %r10
    xorpd   %xmm2, %xmm2
    testq   $PTF_MESH, PT_FLAGS(%r10)
    jz      2f
    mov     X23(%rsp), %r8                  /* P1: time in mesh, in quanta, up to the cap */
    sub     PT_GRAFT_TIME(%r10), %r8
    mov     LIBP2P_TP_TIME_QUANTUM_MS(%r11), %r9
    test    %r9, %r9
    jnz     11f
    mov     $1, %r9d
11: mov     %r8, %rax
    xor     %edx, %edx
    div     %r9
    test    %rax, %rax
    jns     12f
    /* Preserve the sticky bit when converting a full-width unsigned time. */
    mov     %rax, %rcx
    and     $1, %ecx
    shr     $1, %rax
    or      %rcx, %rax
    cvtsi2sdq %rax, %xmm0
    addsd   %xmm0, %xmm0
    jmp     13f
12: cvtsi2sdq %rax, %xmm0
13:
    FMIN    LIBP2P_TP_TIME_CAP(%r11), %xmm0, %xmm1
    movsd   LIBP2P_TP_TIME_WEIGHT(%r11), %xmm4
    mulsd   %xmm4, %xmm0
    addsd   %xmm0, %xmm2
    cmp     LIBP2P_TP_MESH_ACTIVATION_MS(%r11), %r8     /* P3: delivery deficit, once active */
    jbe     2f
    movsd   PT_MESH_DEL(%r10), %xmm0
    movsd   LIBP2P_TP_MESH_THRESHOLD(%r11), %xmm1
    ucomisd %xmm0, %xmm1
    jbe     2f
    subsd   %xmm0, %xmm1
    mulsd   %xmm1, %xmm1
    movsd   LIBP2P_TP_MESH_WEIGHT(%r11), %xmm4
    mulsd   %xmm4, %xmm1
    addsd   %xmm1, %xmm2
2:  movsd   PT_FIRST(%r10), %xmm0           /* P2 */
    movsd   LIBP2P_TP_FIRST_WEIGHT(%r11), %xmm4
    mulsd   %xmm4, %xmm0
    addsd   %xmm0, %xmm2
    movsd   PT_MESH_FAIL(%r10), %xmm0       /* P3b */
    movsd   LIBP2P_TP_FAIL_WEIGHT(%r11), %xmm4
    mulsd   %xmm4, %xmm0
    addsd   %xmm0, %xmm2
    movsd   PT_INVALID(%r10), %xmm0         /* P4: squared */
    mulsd   %xmm0, %xmm0
    movsd   LIBP2P_TP_INVALID_WEIGHT(%r11), %xmm4
    mulsd   %xmm4, %xmm0
    addsd   %xmm0, %xmm2
    movsd   LIBP2P_TP_WEIGHT(%r11), %xmm4
    mulsd   %xmm4, %xmm2
    movsd   32(%rsp), %xmm0
    addsd   %xmm2, %xmm0
    movsd   %xmm0, 32(%rsp)
4:  inc     %r12
    jmp     1b
5:  movsd   32(%rsp), %xmm0
    movsd   (ST_CONFIG + LIBP2P_CFG_TOPIC_CAP)(%r15), %xmm1
    xorpd   %xmm2, %xmm2
    ucomisd %xmm2, %xmm1
    jbe     6f
    FMIN    (ST_CONFIG + LIBP2P_CFG_TOPIC_CAP)(%r15), %xmm0, %xmm3
6:  movsd   P_APP_SCORE(%rbx), %xmm1        /* P5 */
    movsd   (ST_CONFIG + LIBP2P_CFG_APP_WEIGHT)(%r15), %xmm4
    mulsd   %xmm4, %xmm1
    addsd   %xmm1, %xmm0
    movsd   %xmm0, 32(%rsp)
    mov     %r15, %rdi                      /* P6: connected peers with the same IP */
    lea     P_IP(%rbx), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_ip_count
    mov     40(%rsp), %rax
    movsd   32(%rsp), %xmm0
    mov     (ST_CONFIG + LIBP2P_CFG_IP_THRESHOLD)(%r15), %rcx
    cmp     %rcx, %rax
    jbe     7f
    sub     %rcx, %rax
    cvtsi2sdq %rax, %xmm1
    mulsd   %xmm1, %xmm1
    movsd   (ST_CONFIG + LIBP2P_CFG_IP_WEIGHT)(%r15), %xmm4
    mulsd   %xmm4, %xmm1
    addsd   %xmm1, %xmm0
7:  movsd   P_BEHAVIOUR(%rbx), %xmm1        /* P7: above the threshold, squared */
    movsd   (ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_THRESHOLD)(%r15), %xmm2
    ucomisd %xmm2, %xmm1
    jbe     91f
    subsd   %xmm2, %xmm1
    mulsd   %xmm1, %xmm1
    movsd   (ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_WEIGHT)(%r15), %xmm4
    mulsd   %xmm4, %xmm1
    addsd   %xmm1, %xmm0
    jmp     91f
90: xorpd   %xmm0, %xmm0
91: movsd   %xmm0, (%r14)
    xor     %eax, %eax
    LEAVE   64
END_FUNCTION libp2p_score

/* libp2p_ip_count(state, address, count) -> status. Compare both address words and the family. */
LOCAL_FUNCTION libp2p_ip_count
    UNWIND_END_PROLOGUE
    mov     ST_PEER_OFF(%rdi), %rax
    mov     ST_PEER_COUNT(%rdi), %rcx
    mov     (%rsi), %r8
    mov     8(%rsi), %r10
    mov     16(%rsi), %r11
    xor     %r9d, %r9d
1:  test    %rcx, %rcx
    jz      9f
    cmpl    $PS_CONNECTED, P_STATE(%rdi,%rax)
    jne     2f
    cmp     P_IP(%rdi,%rax), %r8
    jne     2f
    cmp     (P_IP + 8)(%rdi,%rax), %r10
    jne     2f
    cmp     P_IP_FAMILY(%rdi,%rax), %r11
    jne     2f
    inc     %r9
2:  add     $P_SIZE, %rax
    dec     %rcx
    jmp     1b
9:  mov     %r9, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_ip_count

/* libp2p_score_all(): every connected peer's score, kept in its slot for this step. rbx peer, rbp left. */
.macro EMIT_SCORE_ALL
LOCAL_FUNCTION libp2p_score_all
    ENTER   16
    TABLE   %rbx, ST_PEER_OFF
    mov     ST_PEER_COUNT(%r15), %rbp
1:  test    %rbp, %rbp
    jz      9f
    cmpl    $PS_CONNECTED, P_STATE(%rbx)
    jne     2f
    mov     %rbx, %rdi
    mov     %rdi, %rsi
    mov     %r15, %rdi
    lea     SC_NOW(%r14), %rdx
    lea     32(%rsp), %rcx
    call    libp2p_score
    movsd   32(%rsp), %xmm0
    movsd   %xmm0, P_SCORE(%rbx)
2:  add     $P_SIZE, %rbx
    dec     %rbp
    jmp     1b
9:  LEAVE   16
END_FUNCTION libp2p_score_all
.endm
.p2align 4

/* The four scoring sites pass this aligned u64 input by address. */
.p2align 3
.Llibp2p_penalty_one:
    .quad   1

/* Update the binary64 counter from the separate u64 input. */
.macro ADD_TO_COUNTER
    mov     (%rsi), %rax
    test    %rax, %rax
    js      1f
    cvtsi2sdq %rax, %xmm1
    jmp     2f
1:  /* Halve before the signed conversion. Jam the dropped bit into bit 0. */
    mov     %rax, %rcx
    and     $(1), %ecx
    shr     $(1), %rax
    or      %rcx, %rax
    cvtsi2sdq %rax, %xmm1
    addsd   %xmm1, %xmm1
2:  movsd   (%rdi), %xmm0
    addsd   %xmm1, %xmm0
    movsd   %xmm0, (%rdi)
    xor     %eax, %eax
    ret
.endm

LOCAL_FUNCTION libp2p_behaviour_penalty
    UNWIND_END_PROLOGUE
    ADD_TO_COUNTER
END_FUNCTION libp2p_behaviour_penalty

/* libp2p_score_invalid(state, request) -> status.
 * The topic must be configured for scoring before updating P4. */
.macro EMIT_SCORE_INVALID
LOCAL_FUNCTION libp2p_score_invalid
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rdx
    mov     (ST_CONFIG + LIBP2P_CFG_SCORING)(%rdi), %rax
    test    %rax, %rax
    jz      5f
    imul    $T_SIZE, %rdx, %rcx
    add     ST_TOPIC_OFF(%rdi), %rcx
    add     %rdi, %rcx
    mov     T_USED(%rcx), %rax
    test    %rax, %rax
    jz      5f
    mov     T_FLAGS(%rcx), %rax
    test    $TF_PARAMS, %rax
    jnz     6f
5:  xor     %eax, %eax
    ret
6:  mov     ST_TOPIC_COUNT(%rdi), %rax
    imul    (%rsi), %rax
    add     %rdx, %rax
    imul    $PT_SIZE, %rax, %rax
    add     ST_PT_OFF(%rdi), %rax
    add     %rax, %rdi
    add     $PT_INVALID, %rdi
    add     $(16), %rsi
    ADD_TO_COUNTER
END_FUNCTION libp2p_score_invalid
.endm
.p2align 4
.space 208

/* libp2p_score_delivery(state, request) -> status.
 * Request contains three u64 words for the peer, topic and first-delivery
 * flag. The first and mesh counters have independent eligibility and caps. */
LOCAL_FUNCTION libp2p_score_delivery
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rdx
    mov     (ST_CONFIG + LIBP2P_CFG_SCORING)(%rdi), %rax
    test    %rax, %rax
    jz      5f
    imul    $T_SIZE, %rdx, %rcx
    add     ST_TOPIC_OFF(%rdi), %rcx
    add     %rdi, %rcx
    mov     T_USED(%rcx), %rax
    test    %rax, %rax
    jz      5f
    mov     T_FLAGS(%rcx), %rax
    test    $TF_PARAMS, %rax
    jnz     6f
5:  xor     %eax, %eax
    ret
6:  mov     ST_TOPIC_COUNT(%rdi), %rax
    imul    (%rsi), %rax
    add     %rdx, %rax
    imul    $PT_SIZE, %rax, %rax
    add     ST_PT_OFF(%rdi), %rax
    add     %rax, %rdi
    movabs  $0x3FF0000000000000, %rax
    movq    %rax, %xmm2
    mov     16(%rsi), %rax
    test    %rax, %rax
    jz      1f
    movsd   PT_FIRST(%rdi), %xmm0
    addsd   %xmm2, %xmm0
    FMIN    (T_PARAMS + LIBP2P_TP_FIRST_CAP)(%rcx), %xmm0, %xmm3
    movsd   %xmm0, PT_FIRST(%rdi)
1:  mov     PT_FLAGS(%rdi), %rax
    test    $PTF_MESH, %rax
    jz      9f
    movsd   PT_MESH_DEL(%rdi), %xmm0
    addsd   %xmm2, %xmm0
    FMIN    (T_PARAMS + LIBP2P_TP_MESH_CAP)(%rcx), %xmm0, %xmm3
    movsd   %xmm0, PT_MESH_DEL(%rdi)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_score_delivery

/* libp2p_score_valid(state, acceptance) -> status.
 * Same packed list as a rejection. Only the sender earns first credit.
 * Clear the first flag before scoring any recorded delivery. */
.macro EMIT_SCORE_VALID
LOCAL_FUNCTION libp2p_score_valid
    sub     $(56), %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     (%rsi), %rcx
    mov     8(%rsi), %rdx
    lea     22(%rsi), %rsi
    mov     %rcx, 32(%rsp)
    movq    $(1), 40(%rsp)
1:  test    %rdx, %rdx
    jz      9f
    movzwl  (%rsi), %eax
    add     $(2), %rsi
    sub     $(1), %rdx
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rax, 24(%rsp)
    mov     (%rsp), %rdi
    lea     24(%rsp), %rsi
    call    libp2p_score_delivery
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    movq    $(0), 40(%rsp)
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(56), %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_valid
.endm
.p2align 4
.space 16

/* libp2p_score_rejected(state, rejection) -> status.
 * The fixed request holds topic, delivery count, six padding bytes and
 * thirteen u16 slots, starting with the sender. Charge each slot in order. */
.macro EMIT_SCORE_REJECTED
LOCAL_FUNCTION libp2p_score_rejected
    sub     $(56), %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     (%rsi), %rcx
    mov     8(%rsi), %rdx
    lea     22(%rsi), %rsi
    mov     %rcx, 32(%rsp)
    movq    $(1), 40(%rsp)
1:  test    %rdx, %rdx
    jz      9f
    movzwl  (%rsi), %eax
    add     $(2), %rsi
    sub     $(1), %rdx
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rax, 24(%rsp)
    mov     (%rsp), %rdi
    lea     24(%rsp), %rsi
    call    libp2p_score_invalid
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(56), %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_rejected
.endm

/* libp2p_score_duplicate(state, request) -> status.
 * The message-ID handler supplies the delivering peer, current list length,
 * SeenDelivered result, state-relative seen slot and clock in milliseconds.
 * Only pending entries can gain a deliverer. The scorers gate their own
 * updates on the scoring and topic settings. */
LOCAL_FUNCTION libp2p_score_duplicate
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     24(%rsi), %rcx
    add     %rdi, %rcx
    mov     SN_STATUS(%rcx), %rdx
    mov     (%rsi), %r8
    mov     SN_TOPIC(%rcx), %r9
    cmp     $SS_PENDING, %rdx
    je      2f
    shl     $(32), %r9
    shr     $(32), %r9
    cmp     $SS_INVALID, %rdx
    je      1f
    cmp     $SS_VALID, %rdx
    jne     9f
    imul    $T_SIZE, %r9, %rax
    add     ST_TOPIC_OFF(%rdi), %rax
    add     %rdi, %rax
    mov     T_PARAMS+LIBP2P_TP_MESH_WINDOW_MS(%rax), %rax
    mov     32(%rsi), %rdx
    sub     SN_VALIDATED(%rcx), %rdx
    cmp     %rdx, %rax
    jb      9f
    mov     %r8, 24(%rsp)
    mov     %r9, 32(%rsp)
    movq    $(0), 40(%rsp)
    lea     24(%rsp), %rsi
    call    libp2p_score_delivery
    jmp     9f
1:  mov     %r8, 24(%rsp)
    mov     %r9, 32(%rsp)
    movq    $(1), 40(%rsp)
    lea     24(%rsp), %rsi
    call    libp2p_score_invalid
    jmp     9f
2:  mov     16(%rsi), %rax
    cmp     $(0), %rax
    jne     9f
    mov     8(%rsi), %rax
    cmp     $LIBP2P_MAX_DELIVERERS, %rax
    jae     9f
    shl     $(1), %rax
    add     %rcx, %rax
    movw    %r8w, SN_PEERS(%rax)
    movabs  $(0x100000000), %rdx
    add     %rdx, %r9
    mov     %r9, SN_TOPIC(%rcx)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_duplicate
.p2align 4
.space 64

/* libp2p_score_mesh_leave(cell, topic, now, scoring) -> status.
 * With P3 active and below its threshold, P3b gains the squared deficit. */
LOCAL_FUNCTION libp2p_score_mesh_leave
    UNWIND_END_PROLOGUE
    mov     (%rcx), %rax
    test    %rax, %rax
    jz      9f
    mov     T_USED(%rsi), %rax
    test    %rax, %rax
    jz      9f
    mov     T_FLAGS(%rsi), %rax
    test    $TF_PARAMS, %rax
    jz      9f
    mov     PT_FLAGS(%rdi), %rax
    test    $PTF_MESH, %rax
    jz      9f
    mov     (%rdx), %rax
    sub     PT_GRAFT_TIME(%rdi), %rax
    cmp     (T_PARAMS + LIBP2P_TP_MESH_ACTIVATION_MS)(%rsi), %rax
    jbe     9f
    movsd   PT_MESH_DEL(%rdi), %xmm0
    movsd   (T_PARAMS + LIBP2P_TP_MESH_THRESHOLD)(%rsi), %xmm1
    ucomisd %xmm0, %xmm1
    jbe     9f
    subsd   %xmm0, %xmm1
    mulsd   %xmm1, %xmm1
    movsd   PT_MESH_FAIL(%rdi), %xmm0
    addsd   %xmm0, %xmm1
    movsd   %xmm1, PT_MESH_FAIL(%rdi)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_score_mesh_leave
.p2align 4
.space 128

/* libp2p_decay(counter, factor, threshold): update one binary64 counter. A leaf. */
LOCAL_FUNCTION libp2p_decay
    UNWIND_END_PROLOGUE
    movsd   (%rdi), %xmm1
    movsd   (%rsi), %xmm0
    mulsd   %xmm0, %xmm1
    movsd   (%rdx), %xmm2
    movq    %xmm1, %rcx                     /* the absolute value */
    movabs  $0x7FFFFFFFFFFFFFFF, %rax
    and     %rax, %rcx
    movq    %rcx, %xmm3
    ucomisd %xmm3, %xmm2
    jbe     1f
    xorpd   %xmm1, %xmm1
1:  movsd   %xmm1, (%rdi)
    xorl    %eax, %eax
    ret
END_FUNCTION libp2p_decay

/* libp2p_score_decay(state) -> status.
 * Visit live and retained peers. Advance the peer-topic cursor over a
 * complete row even when the peer is unused. The five Decay calls preserve
 * the loop registers, including the volatile registers used here.
 */
LOCAL_FUNCTION libp2p_score_decay
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     %rdi, %r8
    mov     ST_PEER_OFF(%r8), %r9
    add     %r8, %r9
    mov     ST_PEER_COUNT(%r8), %r10
    mov     ST_PT_OFF(%r8), %rbp
    add     %r8, %rbp
1:
    test    %r10, %r10
    jz      9f
    mov     (%r9), %rax
    shr     $32, %rax
    test    %rax, %rax
    jz      6f
    mov     ST_TOPIC_OFF(%r8), %r11
    add     %r8, %r11
    mov     ST_TOPIC_COUNT(%r8), %rbx
2:
    test    %rbx, %rbx
    jz      4f
    mov     T_USED(%r11), %rax
    test    %rax, %rax
    jz      3f
    mov     T_FLAGS(%r11), %rax
    and     $TF_PARAMS, %rax
    test    %rax, %rax
    jz      3f
    mov     (ST_CONFIG + LIBP2P_CFG_SCORING)(%r8), %rax
    test    %rax, %rax
    jz      3f
    lea     PT_FIRST(%rbp), %rdi
    lea     (T_PARAMS + LIBP2P_TP_FIRST_DECAY)(%r11), %rsi
    lea     (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)(%r8), %rdx
    call    libp2p_decay
    lea     PT_MESH_DEL(%rbp), %rdi
    lea     (T_PARAMS + LIBP2P_TP_MESH_DECAY)(%r11), %rsi
    lea     (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)(%r8), %rdx
    call    libp2p_decay
    lea     PT_MESH_FAIL(%rbp), %rdi
    lea     (T_PARAMS + LIBP2P_TP_FAIL_DECAY)(%r11), %rsi
    lea     (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)(%r8), %rdx
    call    libp2p_decay
    lea     PT_INVALID(%rbp), %rdi
    lea     (T_PARAMS + LIBP2P_TP_INVALID_DECAY)(%r11), %rsi
    lea     (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)(%r8), %rdx
    call    libp2p_decay
3:
    add     $T_SIZE, %r11
    add     $PT_SIZE, %rbp
    sub     $1, %rbx
    jmp     2b
4:
    lea     P_BEHAVIOUR(%r9), %rdi
    lea     (ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_DECAY)(%r8), %rsi
    lea     (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)(%r8), %rdx
    call    libp2p_decay
    jmp     7f
6:
    mov     ST_TOPIC_COUNT(%r8), %rax
    shl     $6, %rax
    add     %rax, %rbp
7:
    add     $P_SIZE, %r9
    sub     $1, %r10
    jmp     1b
9:
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_decay
.p2align 4
.space 112
