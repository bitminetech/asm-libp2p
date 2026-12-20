/*
 * gossipsub v1.1 peer scores of the ARM64 core: the score function, the
 * counters of P2, P3, P3b, P4 and P7, and their decay. f64 arithmetic in
 * d0 to d7 and d16 to d31 only. A product and a sum round apart (fmul, then
 * fadd), so every ISA gets the same scores. Included by gossip.s.
 */

/* Resolve a topic index to a portable scoring-parameter offset or zero. */
LOCAL_FUNCTION libp2p_params
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x3, [x0, #ST_TOPIC_OFF]
    mov     x4, #T_SIZE
    madd    x1, x1, x4, x3
    add     x3, x0, x1
    add     x1, x1, #T_PARAMS
    ldr     x4, [x3, #T_USED]
    cmp     x4, #0
    csel    x1, xzr, x1, eq
    ldr     x4, [x3, #T_FLAGS]
    tst     x4, #TF_PARAMS
    csel    x1, xzr, x1, eq
    ldr     x4, [x0, #(ST_CONFIG + LIBP2P_CFG_SCORING)]
    cmp     x4, #0
    csel    x1, xzr, x1, eq
    str     x1, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_params

/* Use the caller’s frame, then reconstruct a native address only if present. */
.macro TOPIC_PARAMS slot, absent
    str     x0, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_params
    ldr     x0, [sp, #(\slot + 8)]
    cbz     x0, \absent
    add     x0, x27, x0
.endm

/*
 * libp2p_score(state, peer, now, result) -> status. GossipSub v1.1:
 * TopicCap(sum of topic weight x (w1 P1 + w2 P2 + w3 P3 + w3b P3b + w4 P4))
 * + w5 P5 + w6 P6 + w7 P7. 0 when scoring is off.
 * x19 peer, x20 peer index, x21 topic index, x22 topics, x23 now.
 * d16 total, d17 topic score.
 */
LOCAL_FUNCTION libp2p_score
    ENTER   64
    mov     x27, x0
    mov     x19, x1
    ldr     x23, [x2]
    mov     x26, x3
    mov     x0, x1
    fmov    d16, xzr
    CFG     x9, LIBP2P_CFG_SCORING
    cbz     x9, 90f
    PEER_IDX 112
    mov     x20, x0
    mov     x21, #0
    ldr     x22, [x27, #ST_TOPIC_COUNT]
1:  cmp     x21, x22
    b.hs    5f
    mov     x0, x21
    TOPIC_PARAMS 128, 4f
    mov     x24, x0
    mov     x0, x20
    mov     x1, x21
    PEER_TOPIC_AT 128
    mov     x25, x0
    fmov    d17, xzr
    ldr     x9, [x25, #PT_FLAGS]
    tst     x9, #PTF_MESH
    b.eq    2f
    ldr     x10, [x25, #PT_GRAFT_TIME]      /* P1: time in mesh, in quanta, up to the cap */
    sub     x10, x23, x10
    ldr     x11, [x24, #LIBP2P_TP_TIME_QUANTUM_MS]
    cmp     x11, #0
    csinc   x11, x11, xzr, ne
    udiv    x12, x10, x11
    ucvtf   d0, x12
    ldr     d1, [x24, #LIBP2P_TP_TIME_CAP]
    fmin    d0, d0, d1
    ldr     d1, [x24, #LIBP2P_TP_TIME_WEIGHT]
    fmul    d7, d0, d1
    fadd    d17, d17, d7
    ldr     x11, [x24, #LIBP2P_TP_MESH_ACTIVATION_MS] /* P3: delivery deficit, once active */
    cmp     x10, x11
    b.ls    2f
    ldr     d0, [x25, #PT_MESH_DEL]
    ldr     d1, [x24, #LIBP2P_TP_MESH_THRESHOLD]
    fcmp    d0, d1
    b.pl    2f
    fsub    d0, d1, d0
    fmul    d0, d0, d0
    ldr     d1, [x24, #LIBP2P_TP_MESH_WEIGHT]
    fmul    d7, d0, d1
    fadd    d17, d17, d7
2:  ldr     d0, [x25, #PT_FIRST]            /* P2 */
    ldr     d1, [x24, #LIBP2P_TP_FIRST_WEIGHT]
    fmul    d7, d0, d1
    fadd    d17, d17, d7
    ldr     d0, [x25, #PT_MESH_FAIL]        /* P3b */
    ldr     d1, [x24, #LIBP2P_TP_FAIL_WEIGHT]
    fmul    d7, d0, d1
    fadd    d17, d17, d7
    ldr     d0, [x25, #PT_INVALID]          /* P4: squared */
    fmul    d0, d0, d0
    ldr     d1, [x24, #LIBP2P_TP_INVALID_WEIGHT]
    fmul    d7, d0, d1
    fadd    d17, d17, d7
    ldr     d1, [x24, #LIBP2P_TP_WEIGHT]
    fmul    d7, d17, d1
    fadd    d16, d16, d7
4:  add     x21, x21, #1
    b       1b
5:  ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_TOPIC_CAP)]
    fcmp    d1, #0.0
    b.le    6f
    fmin    d16, d16, d1
6:  ldr     d0, [x19, #P_APP_SCORE]         /* P5 */
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_APP_WEIGHT)]
    fmul    d7, d0, d1
    fadd    d16, d16, d7
    str     d16, [sp, #96]
    mov     x0, x27                         /* P6: connected peers with the same IP */
    add     x1, x19, #P_IP
    add     x2, sp, #104
    bl      libp2p_ip_count
    ldr     x0, [sp, #104]
    ldr     d16, [sp, #96]
    CFG     x9, LIBP2P_CFG_IP_THRESHOLD
    cmp     x0, x9
    b.ls    7f
    sub     x0, x0, x9
    ucvtf   d0, x0
    fmul    d0, d0, d0
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_IP_WEIGHT)]
    fmul    d7, d0, d1
    fadd    d16, d16, d7
7:  ldr     d0, [x19, #P_BEHAVIOUR]         /* P7: above the threshold, squared */
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_THRESHOLD)]
    fcmp    d0, d1
    b.le    90f
    fsub    d0, d0, d1
    fmul    d0, d0, d0
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_WEIGHT)]
    fmul    d7, d0, d1
    fadd    d16, d16, d7
90: str     d16, [x26]
    mov     x0, #0
    LEAVE   64
END_FUNCTION libp2p_score

/* libp2p_ip_count(state, address, count) -> status. Compare both address words and the family. */
LOCAL_FUNCTION libp2p_ip_count
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_PEER_OFF]
    ldr     x4, [x0, #ST_PEER_COUNT]
    ldr     x5, [x1]
    ldr     x9, [x1, #8]
    ldr     x10, [x1, #16]
    mov     x6, #0
1:  cbz     x4, 9f
    add     x7, x0, x3
    ldr     w8, [x7, #P_STATE]
    cmp     w8, #PS_CONNECTED
    b.ne    2f
    ldr     x8, [x7, #P_IP]
    cmp     x8, x5
    b.ne    2f
    ldr     x8, [x7, #(P_IP + 8)]
    cmp     x8, x9
    b.ne    2f
    ldr     x8, [x7, #P_IP_FAMILY]
    cmp     x8, x10
    b.ne    2f
    add     x6, x6, #1
2:  add     x3, x3, #P_SIZE
    sub     x4, x4, #1
    b       1b
9:  str     x6, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_ip_count

/* Retain the reviewed QEvDrop displacement to Copy. */
.p2align 4

/* libp2p_score_all(): every connected peer's score, kept in its slot for this step. */
LOCAL_FUNCTION libp2p_score_all
    ENTER   16
    TABLE   x19, ST_PEER_OFF
    ldr     x20, [x27, #ST_PEER_COUNT]
1:  cbz     x20, 9f
    ldr     w9, [x19, #P_STATE]
    cmp     w9, #PS_CONNECTED
    b.ne    2f
    mov     x0, x19
    mov     x1, x0
    mov     x0, x27
    add     x2, x28, #SC_NOW
    add     x3, sp, #96
    bl      libp2p_score
    ldr     d0, [sp, #96]
    str     d0, [x19, #P_SCORE]
2:  add     x19, x19, #P_SIZE
    sub     x20, x20, #1
    b       1b
9:  LEAVE   16
END_FUNCTION libp2p_score_all

/* The four scoring sites pass this aligned u64 input by address. */
.p2align 3
.Llibp2p_penalty_one:
    .quad   1

/* Update the binary64 counter from the separate u64 input. */
.macro ADD_TO_COUNTER
    ldr     x1, [x1]
    ucvtf   d1, x1
    ldr     d0, [x0]
    fadd    d0, d0, d1
    str     d0, [x0]
    mov     x0, #0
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
    ldr     x2, [x1, #8]
    ldr     x3, [x0, #(ST_CONFIG + LIBP2P_CFG_SCORING)]
    cbz     x3, 5f
    ldr     x3, [x0, #ST_TOPIC_OFF]
    mov     x4, #T_SIZE
    madd    x3, x2, x4, x3
    add     x3, x0, x3
    ldr     x4, [x3, #T_USED]
    cbz     x4, 5f
    ldr     x4, [x3, #T_FLAGS]
    tbnz    x4, #1, 6f
5:  mov     x0, #0
    ret
6:  ldr     x3, [x1]
    ldr     x4, [x0, #ST_TOPIC_COUNT]
    madd    x2, x3, x4, x2
    ldr     x3, [x0, #ST_PT_OFF]
    mov     x4, #PT_SIZE
    madd    x3, x2, x4, x3
    add     x0, x0, x3
    add     x0, x0, #PT_INVALID
    add     x1, x1, #16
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
    ldr     x2, [x1, #8]
    ldr     x3, [x0, #(ST_CONFIG + LIBP2P_CFG_SCORING)]
    cbz     x3, 5f
    ldr     x3, [x0, #ST_TOPIC_OFF]
    mov     x4, #T_SIZE
    madd    x3, x2, x4, x3
    add     x3, x0, x3
    ldr     x4, [x3, #T_USED]
    cbz     x4, 5f
    ldr     x4, [x3, #T_FLAGS]
    tbnz    x4, #1, 6f
5:  mov     x0, #0
    ret
6:  mov     x6, x3
    ldr     x3, [x1]
    ldr     x4, [x0, #ST_TOPIC_COUNT]
    madd    x2, x3, x4, x2
    ldr     x3, [x0, #ST_PT_OFF]
    mov     x4, #PT_SIZE
    madd    x3, x2, x4, x3
    add     x0, x0, x3
    ldr     x2, [x1, #16]
    fmov    d2, #1.0
    cbz     x2, 1f
    ldr     d0, [x0, #PT_FIRST]
    fadd    d0, d0, d2
    ldr     d1, [x6, #(T_PARAMS + LIBP2P_TP_FIRST_CAP)]
    fmin    d0, d0, d1
    str     d0, [x0, #PT_FIRST]
1:  ldr     x3, [x0, #PT_FLAGS]
    tbz     x3, #1, 5b
    ldr     d0, [x0, #PT_MESH_DEL]
    fadd    d0, d0, d2
    ldr     d1, [x6, #(T_PARAMS + LIBP2P_TP_MESH_CAP)]
    fmin    d0, d0, d1
    str     d0, [x0, #PT_MESH_DEL]
    mov     x0, #0
    ret
END_FUNCTION libp2p_score_delivery

/* libp2p_score_valid(state, acceptance) -> status.
 * Same packed list as a rejection. Only the sender earns first credit.
 * Clear the first flag before scoring any recorded delivery. */
.macro EMIT_SCORE_VALID
LOCAL_FUNCTION libp2p_score_valid
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x3, [x1]
    ldr     x4, [x1, #8]
    add     x2, x1, #22
    str     x3, [sp, #48]
    mov     x5, #1
    str     x5, [sp, #56]
1:  cbz     x4, 9f
    ldrh    w5, [x2]
    add     x2, x2, #2
    sub     x4, x4, #1
    str     x2, [sp, #24]
    str     x4, [sp, #32]
    str     x5, [sp, #40]
    ldr     x0, [sp, #16]
    add     x1, sp, #40
    bl      libp2p_score_delivery
    ldr     x2, [sp, #24]
    ldr     x4, [sp, #32]
    str     xzr, [sp, #56]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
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
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x3, [x1]
    ldr     x4, [x1, #8]
    add     x2, x1, #22
    str     x3, [sp, #48]
    mov     x5, #1
    str     x5, [sp, #56]
1:  cbz     x4, 9f
    ldrh    w5, [x2]
    add     x2, x2, #2
    sub     x4, x4, #1
    str     x2, [sp, #24]
    str     x4, [sp, #32]
    str     x5, [sp, #40]
    ldr     x0, [sp, #16]
    add     x1, sp, #40
    bl      libp2p_score_invalid
    ldr     x2, [sp, #24]
    ldr     x4, [sp, #32]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_rejected
.endm
.p2align 4
.space 48

/* libp2p_score_duplicate(state, request) -> status.
 * The message-ID handler supplies the delivering peer, current list length,
 * SeenDelivered result, state-relative seen slot and clock in milliseconds.
 * Only pending entries can gain a deliverer. The scorers gate their own
 * updates on the scoring and topic settings. */
LOCAL_FUNCTION libp2p_score_duplicate
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    ldr     x3, [x1, #24]
    add     x3, x0, x3
    ldr     x4, [x3, #SN_STATUS]
    ldr     x5, [x1]
    ldr     x6, [x3, #SN_TOPIC]
    cmp     x4, #SS_PENDING
    b.eq    2f
    lsl     x6, x6, #32
    lsr     x6, x6, #32
    cmp     x4, #SS_INVALID
    b.eq    1f
    cmp     x4, #SS_VALID
    b.ne    9f
    ldr     x7, [x0, #ST_TOPIC_OFF]
    mov     x8, #T_SIZE
    madd    x7, x6, x8, x7
    add     x7, x0, x7
    ldr     x7, [x7, #(T_PARAMS + LIBP2P_TP_MESH_WINDOW_MS)]
    ldr     x8, [x1, #32]
    ldr     x9, [x3, #SN_VALIDATED]
    sub     x8, x8, x9
    cmp     x7, x8
    b.lo    9f
    str     x5, [sp, #40]
    str     x6, [sp, #48]
    mov     x4, #0
    str     x4, [sp, #56]
    add     x1, sp, #40
    bl      libp2p_score_delivery
    b       9f
1:  str     x5, [sp, #40]
    str     x6, [sp, #48]
    mov     x4, #1
    str     x4, [sp, #56]
    add     x1, sp, #40
    bl      libp2p_score_invalid
    b       9f
2:  ldr     x7, [x1, #16]
    cmp     x7, #0
    b.ne    9f
    ldr     x7, [x1, #8]
    cmp     x7, #LIBP2P_MAX_DELIVERERS
    b.hs    9f
    lsl     x7, x7, #1
    add     x7, x3, x7
    strh    w5, [x7, #SN_PEERS]
    mov     x8, #0x100000000
    add     x6, x6, x8
    str     x6, [x3, #SN_TOPIC]
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_duplicate
.p2align 4
.space 64

/* libp2p_score_mesh_leave(cell, topic, now, scoring) -> status.
 * With P3 active and below its threshold, P3b gains the squared deficit. */
LOCAL_FUNCTION libp2p_score_mesh_leave
    UNWIND_END_PROLOGUE
    ldr     x4, [x3]
    cbz     x4, 9f
    ldr     x4, [x1, #T_USED]
    cbz     x4, 9f
    ldr     x4, [x1, #T_FLAGS]
    tbz     x4, #1, 9f
    ldr     x4, [x0, #PT_FLAGS]
    tbz     x4, #1, 9f
    ldr     x4, [x2]
    ldr     x5, [x0, #PT_GRAFT_TIME]
    sub     x4, x4, x5
    ldr     x5, [x1, #(T_PARAMS + LIBP2P_TP_MESH_ACTIVATION_MS)]
    cmp     x4, x5
    b.ls    9f
    ldr     d0, [x0, #PT_MESH_DEL]
    ldr     d1, [x1, #(T_PARAMS + LIBP2P_TP_MESH_THRESHOLD)]
    fcmp    d0, d1
    b.pl    9f
    fsub    d0, d1, d0
    fmul    d0, d0, d0
    ldr     d1, [x0, #PT_MESH_FAIL]
    fadd    d0, d0, d1
    str     d0, [x0, #PT_MESH_FAIL]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_score_mesh_leave
.p2align 4
.space 128

/* libp2p_decay(counter, factor, threshold): update one binary64 counter. A leaf. */
LOCAL_FUNCTION libp2p_decay
    UNWIND_END_PROLOGUE
    ldr     d1, [x0]
    ldr     d0, [x1]
    fmul    d1, d1, d0
    ldr     d2, [x2]
    fabs    d3, d1
    fcmp    d3, d2
    b.pl    1f
    fmov    d1, xzr
1:  str     d1, [x0]
    mov     x0, #0
    ret
END_FUNCTION libp2p_decay

/* libp2p_score_decay(state) -> status.
 * Visit live and retained peers. Advance the peer-topic cursor over a
 * complete row even when the peer is unused. The five Decay calls preserve
 * the loop registers, including the volatile registers used here.
 */
LOCAL_FUNCTION libp2p_score_decay
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    mov     x3, x0
    ldr     x4, [x3, #ST_PEER_OFF]
    add     x4, x3, x4
    ldr     x5, [x3, #ST_PEER_COUNT]
    ldr     x8, [x3, #ST_PT_OFF]
    add     x8, x3, x8
1:
    cbz     x5, 9f
    ldr     x9, [x4]
    lsr     x9, x9, #32
    cbz     x9, 6f
    ldr     x6, [x3, #ST_TOPIC_OFF]
    add     x6, x3, x6
    ldr     x7, [x3, #ST_TOPIC_COUNT]
2:
    cbz     x7, 4f
    ldr     x9, [x6, #T_USED]
    cbz     x9, 3f
    ldr     x9, [x6, #T_FLAGS]
    and     x9, x9, #TF_PARAMS
    cbz     x9, 3f
    ldr     x9, [x3, #(ST_CONFIG + LIBP2P_CFG_SCORING)]
    cbz     x9, 3f
    add     x0, x8, #PT_FIRST
    add     x1, x6, #(T_PARAMS + LIBP2P_TP_FIRST_DECAY)
    add     x2, x3, #(ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    bl      libp2p_decay
    add     x0, x8, #PT_MESH_DEL
    add     x1, x6, #(T_PARAMS + LIBP2P_TP_MESH_DECAY)
    add     x2, x3, #(ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    bl      libp2p_decay
    add     x0, x8, #PT_MESH_FAIL
    add     x1, x6, #(T_PARAMS + LIBP2P_TP_FAIL_DECAY)
    add     x2, x3, #(ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    bl      libp2p_decay
    add     x0, x8, #PT_INVALID
    add     x1, x6, #(T_PARAMS + LIBP2P_TP_INVALID_DECAY)
    add     x2, x3, #(ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    bl      libp2p_decay
3:
    add     x6, x6, #T_SIZE
    add     x8, x8, #PT_SIZE
    sub     x7, x7, #1
    b       2b
4:
    add     x0, x4, #P_BEHAVIOUR
    add     x1, x3, #(ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_DECAY)
    add     x2, x3, #(ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    bl      libp2p_decay
    b       7f
6:
    ldr     x9, [x3, #ST_TOPIC_COUNT]
    lsl     x9, x9, #6
    add     x8, x8, x9
7:
    add     x4, x4, #P_SIZE
    sub     x5, x5, #1
    b       1b
9:
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_decay
.p2align 4
.space 96
