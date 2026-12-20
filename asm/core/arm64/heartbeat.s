/*
 * gossipsub timers of the ARM64 core: validation timeouts, retained scores,
 * the heartbeat (promises, mesh and fanout maintenance, gossip, the message
 * cache windows, the seen cache) and score decay. Included by gossip.s.
 */

/*
 * libp2p_gossip_timers(): messages the application did not judge within
 * validation_ms are dropped (MESSAGE_STATUS dropped); retained scores past
 * retain_score end; the heartbeat and decay run when due. Then a wakeup at
 * the next of these times.
 * x19 slot, x20 slots left, x21 now.
 */
LOCAL_FUNCTION libp2p_gossip_timers
    ENTER   32
    ldr     x21, [x28, #SC_NOW]
    TABLE   x19, ST_PEND_OFF
    ldr     x20, [x27, #ST_PEND_COUNT]
1:  cbz     x20, 3f
    ldr     w9, [x19, #PD_STATE]
    cbz     w9, 2f
    ldr     x0, [x19, #PD_TIME]
    CFG     x9, LIBP2P_CFG_VALIDATION_MS
    add     x0, x0, x9
    cmp     x21, x0
    b.lo    11f
    ACTION_ROOM 112
    cmp     x0, #64
    b.lo    12f
    HANDLE_LOOKUP ST_PEND_OFF, HANDLE_PEND_SCALE, x19, 96
    mov     x9, #LIBP2P_ACTION_MESSAGE_STATUS
    stp     x9, x0, [sp, #96]
    mov     x9, #LIBP2P_MSG_DROPPED
    str     x9, [sp, #112]
    ldr     x0, [x28, #SC_ACTIONS]
    add     x1, sp, #96
    bl      libp2p_pend_status
    sub     x10, x19, x27
    str     x10, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_pend_free
    b       2f
11: WAKE_AT 96
    b       2f
12: mov     x0, x21                         /* no room: next step */
    WAKE_AT 96
2:  add     x19, x19, #PD_SIZE
    sub     x20, x20, #1
    b       1b
3:  TABLE   x19, ST_PEER_OFF                /* retained scores */
    ldr     x20, [x27, #ST_PEER_COUNT]
4:  cbz     x20, 5f
    ldr     w9, [x19, #P_STATE]
    cmp     w9, #PS_RETAINED
    b.ne    41f
    ldr     x0, [x19, #P_EXPIRE]
    cmp     x21, x0
    b.lo    42f
    RELEASE_PEER x19
    b       41f
42: WAKE_AT 96
41: add     x19, x19, #P_SIZE
    sub     x20, x20, #1
    b       4b
5:  ldr     x9, [x27, #ST_HEARTBEAT_AT]     /* the heartbeat */
    cmp     x21, x9
    b.lo    6f
    bl      libp2p_heartbeat
    ldr     x9, [x27, #ST_HEARTBEAT_AT]
    CFG     x10, LIBP2P_CFG_HEARTBEAT_MS
    add     x9, x9, x10
    add     x11, x21, x10
    cmp     x9, x21
    csel    x9, x11, x9, ls
    str     x9, [x27, #ST_HEARTBEAT_AT]
6:  WAKE_AT_FIELD x27, ST_HEARTBEAT_AT
    CFG     x9, LIBP2P_CFG_SCORING
    cbz     x9, 9f
    ldr     x9, [x27, #ST_DECAY_AT]         /* score decay */
    cmp     x21, x9
    b.lo    8f
    mov     x0, x27
    bl      libp2p_score_decay
    ldr     x9, [x27, #ST_DECAY_AT]
    CFG     x10, LIBP2P_CFG_DECAY_INTERVAL_MS
    add     x9, x9, x10
    add     x11, x21, x10
    cmp     x9, x21
    csel    x9, x11, x9, ls
    str     x9, [x27, #ST_DECAY_AT]
8:  WAKE_AT_FIELD x27, ST_DECAY_AT
9:  LEAVE   32
END_FUNCTION libp2p_gossip_timers

.p2align 4
.space 448

.macro EMIT_HEARTBEAT
/*
 * libp2p_heartbeat(): scores of this heartbeat; IHAVE and IDONTWANT counters reset; broken
 * promises cost a behaviour penalty; mesh maintenance of each topic we
 * subscribe to, fanout maintenance of the others; gossip; then the message
 * cache moves to a new window and old seen entries leave.
 * x19 topic index, x20 topics, x21 topic, x22 now.
 */
LOCAL_FUNCTION libp2p_heartbeat
    ENTER   64
    ldr     x22, [x28, #SC_NOW]
    bl      libp2p_score_all
    TABLE   x19, ST_PEER_OFF                /* IHAVE and IDONTWANT counters */
    ldr     x20, [x27, #ST_PEER_COUNT]
1:  cbz     x20, 2f
    str     xzr, [x19, #P_IHAVE_COUNT]
    str     xzr, [x19, #P_IHAVE_IDS]
    str     xzr, [x19, #P_DW_COUNT]
    add     x19, x19, #P_SIZE
    sub     x20, x20, #1
    b       1b
2:  TABLE   x19, ST_PROMISE_OFF             /* broken promises */
    mov     x20, #LIBP2P_PROMISES
3:  cbz     x20, 4f
    ldr     x9, [x19, #PR_PEER]
    cmn     x9, #1
    b.eq    31f
    ldr     x10, [x19, #PR_DEADLINE]
    cmp     x22, x10
    b.lo    31f
    mov     x10, #NONE
    str     x10, [x19, #PR_PEER]
    mov     x0, x9
    PEER_AT 96
    add     x0, x0, #P_BEHAVIOUR
    adr     x1, .Llibp2p_penalty_one
    bl      libp2p_behaviour_penalty
31: add     x19, x19, #PR_SIZE
    sub     x20, x20, #1
    b       3b
4:  mov     x19, #0                         /* the topics */
    ldr     x20, [x27, #ST_TOPIC_COUNT]
5:  cmp     x19, x20
    b.hs    7f
    mov     x0, x19
    TOPIC_AT 96
    mov     x21, x0
    ldr     x9, [x21, #T_USED]
    cbz     x9, 6f
    ldr     x9, [x21, #T_FLAGS]
    tst     x9, #TF_SUBSCRIBED
    b.eq    51f
    mov     x0, x19
    bl      libp2p_mesh_maintain
    b       52f
51: ldr     x9, [x21, #T_FANOUT]
    cbz     x9, 6f
    ldr     x9, [x27, #ST_PEER_COUNT]
    ldr     x10, [x27, #ST_TOPIC_COUNT]
    lsl     x10, x10, #6
    stp     x9, x10, [sp, #96]
    mov     x9, #PTF_FANOUT
    stp     x9, xzr, [sp, #112]
    CFG     x9, LIBP2P_CFG_PUBLISH_THRESHOLD
    ldr     x10, [x28, #SC_NOW]
    stp     x9, x10, [sp, #128]
    CFG     x9, LIBP2P_CFG_D
    CFG     x10, LIBP2P_CFG_FANOUT_TTL_MS
    stp     x9, x10, [sp, #144]
    TABLE   x0, ST_PEER_OFF
    TABLE   x1, ST_PT_OFF
    add     x1, x1, x19, lsl #6
    add     x2, sp, #96
    SCR     x3, SC_LIST
    mov     x4, x21
    add     x5, x27, #ST_DRBG_KEY
    bl      libp2p_fanout_maintain
52: mov     x0, x19
    bl      libp2p_emit_gossip
6:  add     x19, x19, #1
    b       5b
7:  ldr     x9, [x27, #ST_HEARTBEATS]
    add     x9, x9, #1
    str     x9, [x27, #ST_HEARTBEATS]
    mov     x0, x27
    bl      libp2p_mc_shift
    TABLE   x0, ST_SEEN_INDEX_OFF
    add     x1, sp, #96
    TABLE   x2, ST_SEEN_OFF
    add     x3, x27, #ST_SEEN_USED
    ldr     x4, [x27, #ST_SEEN_COUNT]
    str     x4, [x1, #32]
    lsl     x4, x4, #1
    str     x4, [x1]
    str     xzr, [x1, #8]
    mov     x4, #SN_SIZE
    str     x4, [x1, #16]
    ldr     x4, [x27, #ST_SEEN_HEAD]
    str     x4, [x1, #24]
    ldr     x4, [x28, #SC_NOW]
    str     x4, [x1, #40]
    CFG     x4, LIBP2P_CFG_SEEN_TTL_MS
    str     x4, [x1, #48]
    bl      libp2p_seen_expire
    LEAVE   64
END_FUNCTION libp2p_heartbeat
.endm

/*
 * libp2p_list_score(list, index, state, result) -> status 0.
 * Copy the selected peer's eight score bytes to the caller's result word.
 */
LOCAL_FUNCTION libp2p_list_score
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     w0, [x0, x1, lsl #2]
    ldr     x1, [x2, #ST_PEER_OFF]
    add     x1, x2, x1
    mov     x2, #P_SIZE
    madd    x0, x0, x2, x1
    ldr     x0, [x0, #P_SCORE]
    str     x0, [x3]
    mov     x0, #0
    ret
END_FUNCTION libp2p_list_score

/*
 * libp2p_list_outbound(list, index, state, result) -> status 0.
 * Read the aligned heartbeat list's selected u32 peer ID, and write the
 * outbound flag as a u64. The caller supplies established list/table bounds.
 */
LOCAL_FUNCTION libp2p_list_outbound
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     w0, [x0, x1, lsl #2]
    ldr     x1, [x2, #ST_PEER_OFF]
    add     x1, x2, x1
    mov     x2, #P_SIZE
    madd    x0, x0, x2, x1
    ldr     x0, [x0, #P_FLAGS]
    and     x0, x0, #PF_OUTBOUND
    str     x0, [x3]
    mov     x0, #0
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
    ldr     x1, [x1]
    mov     x3, #1
1:  cmp     x3, x1
    b.hs    9f
    ldr     w5, [x0, x3, lsl #2]
    mov     x9, #P_SIZE
    mul     x6, x5, x9
    add     x6, x6, x2
    ldr     x6, [x6, #P_SCORE]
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
    mov     x4, x3
2:  cbz     x4, 3f
    sub     x10, x4, #1
    ldr     w7, [x0, x10, lsl #2]
    mov     x9, #P_SIZE
    mul     x7, x7, x9
    add     x7, x7, x2
    ldr     x7, [x7, #P_SCORE]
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
    cmp     x7, x6
    b.hs    3f
    ldr     w8, [x0, x10, lsl #2]
    str     w8, [x0, x4, lsl #2]
    mov     x4, x10
    b       2b
3:  str     w5, [x0, x4, lsl #2]
    add     x3, x3, #1
    b       1b
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_sort_score
.endm
/* Reserve the original sort and mesh span for checked relative calls. */
.p2align 4
.space 192

/* libp2p_add_from_list(state, request, list) -> status.
 * Request holds the topic index, entry count and current time.
 * Each list element is a little-endian u32 peer index. */
.macro EMIT_ADD_FROM_LIST
LOCAL_FUNCTION libp2p_add_from_list
    stp     x29, x30, [sp, #-112]!
    UNWIND_SAVE_FPLR_X 112
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #40]
    ldr     x4, [x1, #8]
1:  cbz     x4, 9f
    ldr     w5, [x2]
    add     x2, x2, #4
    sub     x4, x4, #1
    str     x2, [sp, #24]
    str     x4, [sp, #32]
    str     x5, [sp, #48]
    ldr     x3, [x1]
    str     x3, [sp, #56]
    ldr     x3, [x1, #16]
    str     x3, [sp, #64]
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    bl      libp2p_mesh_add
    ldr     x2, [sp, #24]
    ldr     x4, [sp, #32]
    ldr     x1, [sp, #40]
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #112
    UNWIND_RESTORE_FPLR_X 112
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
 * x19 topic index, x20 topic, x21 list, x22 count, x23 i, x24 mesh count.
 */
.macro ADD_LIST
    stp     x0, x1, [sp, #96]
    ldr     x9, [x28, #SC_NOW]
    str     x9, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    mov     x2, x21
    bl      libp2p_add_from_list
.endm
.macro EMIT_MESH_MAINTAIN
LOCAL_FUNCTION libp2p_mesh_maintain
    ENTER   64
    mov     x19, x0
    TOPIC_AT 96
    mov     x20, x0
    SCR     x21, SC_LIST
    mov     x23, #0                         /* mesh peers not ready or below 0 */
1:  ldr     x9, [x27, #ST_PEER_COUNT]
    cmp     x23, x9
    b.hs    3f
    mov     x0, x23
    mov     x1, x19
    PEER_TOPIC_AT 128
    ldr     x9, [x0, #PT_FLAGS]
    tst     x9, #PTF_MESH
    b.eq    2f
    mov     x0, x23
    PEER_AT 96
    mov     x24, x0
    GS_READY 96
    cbz     x0, 11f
    ldr     d0, [x24, #P_SCORE]
    fcmp    d0, #0.0
    b.pl    2f
    mov     x0, x23
    mov     x1, x19
    CFG     x2, LIBP2P_CFG_PRUNE_BACKOFF_MS
    PRUNE_TO
11: mov     x0, x23
    mov     x1, x19
    MESH_REMOVE
2:  add     x23, x23, #1
    b       1b
3:  ldr     x24, [x20, #T_MESH]             /* too few */
    CFG     x9, LIBP2P_CFG_D_LOW
    cmp     x24, x9
    b.hs    4f
    fmov    d0, xzr
    mov     x0, x19
    mov     x1, #0
    mov     x2, #(PTF_MESH | CAND_BACKOFF)
    CANDIDATES 96
    mov     x22, x0
    mov     x0, x21
    mov     x1, x22
    stp     xzr, x1, [sp, #96]
    add     x1, sp, #96
    add     x2, x27, #ST_DRBG_KEY
    bl      libp2p_shuffle
    CFG     x9, LIBP2P_CFG_D
    sub     x9, x9, x24
    cmp     x22, x9
    csel    x1, x22, x9, lo
    mov     x0, x19
    ADD_LIST
4:  ldr     x24, [x20, #T_MESH]             /* too many */
    CFG     x9, LIBP2P_CFG_D_HIGH
    cmp     x24, x9
    b.ls    6f
    mov     x9, #0xFFF0000000000000
    fmov    d0, x9
    mov     x0, x19
    mov     x1, #PTF_MESH
    mov     x2, #0
    CANDIDATES 96
    mov     x22, x0
    mov     x0, x21
    str     x22, [sp, #144]
    add     x1, sp, #144
    TABLE   x2, ST_PEER_OFF
    bl      libp2p_sort_score
    CFG     x25, LIBP2P_CFG_D_SCORE         /* the best D_score stay; the rest in random order */
    cmp     x25, x22
    csel    x25, x25, x22, lo
    mov     x0, x21
    sub     x1, x22, x25
    stp     x25, x1, [sp, #96]
    add     x1, sp, #96
    add     x2, x27, #ST_DRBG_KEY
    bl      libp2p_shuffle
    CFG     x25, LIBP2P_CFG_D               /* kept: list[0..D) */
    CFG     x9, LIBP2P_CFG_D_OUT
    stp     x25, x22, [sp, #96]
    str     x9, [sp, #112]
    mov     x0, x21
    add     x1, sp, #96
    mov     x2, x27
    bl      libp2p_keep_outbound
    mov     x23, x25
5:  cmp     x23, x22
    b.hs    6f
    ldr     w0, [x21, x23, lsl #2]
    mov     x1, x19
    CFG     x2, LIBP2P_CFG_PRUNE_BACKOFF_MS
    PRUNE_TO
    ldr     w0, [x21, x23, lsl #2]
    mov     x1, x19
    MESH_REMOVE
    add     x23, x23, #1
    b       5b
6:  ldr     x24, [x20, #T_MESH]             /* outbound quota */
    CFG     x9, LIBP2P_CFG_D_LOW
    cmp     x24, x9
    b.lo    7f
    mov     x9, #0xFFF0000000000000
    fmov    d0, x9
    mov     x0, x19
    mov     x1, #(PTF_MESH | CAND_OUTBOUND)
    mov     x2, #0
    CANDIDATES 96
    CFG     x9, LIBP2P_CFG_D_OUT
    subs    x25, x9, x0
    b.ls    7f
    fmov    d0, xzr
    mov     x0, x19
    mov     x1, #CAND_OUTBOUND
    mov     x2, #(PTF_MESH | CAND_BACKOFF)
    CANDIDATES 96
    mov     x22, x0
    mov     x0, x21
    mov     x1, x22
    stp     xzr, x1, [sp, #96]
    add     x1, sp, #96
    add     x2, x27, #ST_DRBG_KEY
    bl      libp2p_shuffle
    cmp     x22, x25
    csel    x1, x22, x25, lo
    mov     x0, x19
    ADD_LIST
7:  ldr     x9, [x27, #ST_HEARTBEATS]       /* opportunistic grafting */
    CFG     x10, LIBP2P_CFG_OPPORTUNISTIC_TICKS
    cbz     x10, 9f
    udiv    x11, x9, x10
    msub    x11, x11, x10, x9
    cbnz    x11, 9f
    ldr     x24, [x20, #T_MESH]
    cmp     x24, #1
    b.ls    9f
    mov     x9, #0xFFF0000000000000
    fmov    d0, x9
    mov     x0, x19
    mov     x1, #PTF_MESH
    mov     x2, #0
    CANDIDATES 96
    mov     x22, x0
    cmp     x22, #1
    b.ls    9f
    mov     x0, x21
    str     x22, [sp, #144]
    add     x1, sp, #144
    TABLE   x2, ST_PEER_OFF
    bl      libp2p_sort_score
    lsr     x9, x22, #1
    str     x9, [sp, #144]
    mov     x0, x21
    add     x1, sp, #144
    mov     x2, x27
    add     x3, sp, #152
    bl      libp2p_list_score
    ldr     d16, [sp, #152]
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_OPPORTUNISTIC_THRESHOLD)]
    fcmp    d16, d1
    b.ge    9f
    fmov    x9, d16                         /* above the median: the next double up is the floor */
    add     x9, x9, #1
    fmov    d0, x9
    fcmp    d16, #0.0
    b.ge    71f
    sub     x9, x9, #2
    fmov    d0, x9
71: mov     x0, x19
    mov     x1, #0
    mov     x2, #(PTF_MESH | CAND_BACKOFF)
    CANDIDATES 96
    mov     x22, x0
    mov     x0, x21
    mov     x1, x22
    stp     xzr, x1, [sp, #96]
    add     x1, sp, #96
    add     x2, x27, #ST_DRBG_KEY
    bl      libp2p_shuffle
    CFG     x9, LIBP2P_CFG_OPPORTUNISTIC_PEERS
    cmp     x22, x9
    csel    x1, x22, x9, lo
    mov     x0, x19
    ADD_LIST
9:  LEAVE   64
END_FUNCTION libp2p_mesh_maintain
.endm
.p2align 4
.space 992
.p2align 4

/*
 * libp2p_keep_outbound(list, limits, state): limits holds kept, count and
 * the quota as three u64 words. Outbound peers from list[kept..count) take the
 * places of the last inbound kept peers.
 * x19 list, x20 kept, x21 count, x22 outbound kept, x23 i, x24 j.
 */
/* The two words are disjoint from the borrowed list and state. */
.macro LIST_OUTBOUND index
    str     \index, [sp, #96]
    mov     x0, x19
    add     x1, sp, #96
    mov     x2, x26
    add     x3, sp, #104
    bl      libp2p_list_outbound
    ldr     x0, [sp, #104]
.endm

LOCAL_FUNCTION libp2p_keep_outbound
    ENTER   16
    mov     x19, x0
    mov     x26, x2
    ldp     x20, x21, [x1]
    ldr     x25, [x1, #16]
    cmp     x20, x21
    csel    x20, x20, x21, lo
    mov     x22, #0
    mov     x23, #0
1:  cmp     x23, x20
    b.hs    2f
    LIST_OUTBOUND x23
    add     x22, x22, x0
    add     x23, x23, #1
    b       1b
2:  mov     x23, x20                        /* outbound candidates beyond the kept part */
    mov     x24, x20                        /* the next kept place to give up, from the end */
3:  cmp     x22, x25
    b.hs    9f
    cmp     x23, x21
    b.hs    9f
    LIST_OUTBOUND x23
    cbz     x0, 5f
4:  cbz     x24, 9f                         /* an inbound kept peer to swap out */
    sub     x24, x24, #1
    LIST_OUTBOUND x24
    cbnz    x0, 4b
    ldr     w9, [x19, x23, lsl #2]
    ldr     w10, [x19, x24, lsl #2]
    str     w9, [x19, x24, lsl #2]
    str     w10, [x19, x23, lsl #2]
    add     x22, x22, #1
5:  add     x23, x23, #1
    b       3b
9:  mov     x0, #0
    LEAVE   16
END_FUNCTION libp2p_keep_outbound

/* Fanout maintenance takes peers, column, transfer, list, topic and drbg.
 * The candidate request selects existing members. Degree and TTL follow it.
 * Rebuild membership from the survivors, then draw only from nonmembers. */
.macro EMIT_FANOUT_MAINTAIN
LOCAL_FUNCTION libp2p_fanout_maintain
    stp     x29, x30, [sp, #-96]!
    UNWIND_SAVE_FPLR_X 96
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    stp     x4, x5, [sp, #48]
    ldr     x6, [x2]
    ldr     x7, [x2, #48]
    stp     x6, x7, [sp, #64]
    ldr     x6, [x2, #40]
    ldr     x7, [x4, #T_FANOUT_LAST]
    sub     x6, x6, x7
    ldr     x7, [x2, #56]
    cmp     x7, x6
    b.hs    1f
    str     xzr, [x2]
    str     xzr, [sp, #72]
    ldr     x6, [x4, #T_FLAGS]
    ldr     x7, [x4, #T_PEERS]
    orr     x6, x6, x7
    ldr     x7, [x4, #T_MESH]
    orr     x6, x6, x7
    cbnz    x6, 2f
    str     xzr, [x4, #T_USED]
    b       2f
1:  bl      libp2p_candidates
2:  ldp     x0, x1, [sp, #16]
    ldp     x2, x3, [sp, #32]
    ldr     x4, [sp, #48]
    ldr     x5, [x2]
    str     x5, [x4, #T_FANOUT]
    ldr     x6, [x2, #8]
    ldr     x7, [sp, #64]
    mov     x8, x1
6:  cbz     x7, 7f
    ldr     x9, [x8, #PT_FLAGS]
    and     x9, x9, #~PTF_FANOUT
    str     x9, [x8, #PT_FLAGS]
    add     x8, x8, x6
    sub     x7, x7, #1
    b       6b
7:  mov     x7, #0
8:  cmp     x7, x5
    b.hs    9f
    ldr     w8, [x3, x7, lsl #2]
    madd    x8, x8, x6, x1
    ldr     x9, [x8, #PT_FLAGS]
    orr     x9, x9, #PTF_FANOUT
    str     x9, [x8, #PT_FLAGS]
    add     x7, x7, #1
    b       8b
9:  ldr     x6, [sp, #72]
    cmp     x5, x6
    b.hs    5f
    sub     x6, x6, x5
    str     x6, [sp, #72]
    ldr     x6, [sp, #64]
    str     x6, [x2]
    mov     x6, #PTF_FANOUT
    stp     xzr, x6, [x2, #16]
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
3:  ldr     x6, [x4, #T_FANOUT]
    add     x6, x6, x5
    str     x6, [x4, #T_FANOUT]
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
5:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #96
    UNWIND_RESTORE_FPLR_X 96
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_fanout_maintain
.endm
.p2align 4
.space 528

/*
 * libp2p_emit_gossip(topic index): the IDs of the topic's messages in the last
 * mcache_gossip windows (at most max_ihave_length, chosen at random) go as
 * IHAVE to max(D_lazy, gossip_factor x candidates) peers at random that are
 * not in the mesh or fanout and are at or above gossip_threshold. Of those
 * peers, the ones that get partial messages of the topic from us
 * (libp2p_wants_partial) get no IHAVE: PARTIAL_GOSSIP lists them for the
 * application, also when there are no IDs.
 * x19 topic index, x20 topic, x21 IDs, then the list of the action, x22 ID
 * count, x23 i, x24 list, x25 count, then the action, x26 partial count.
 */
.macro EMIT_EMIT_GOSSIP
LOCAL_FUNCTION libp2p_emit_gossip
    ENTER   256
    mov     x19, x0
    TOPIC_AT (96 + 32)
    mov     x20, x0
    SCR     x21, SC_IDS
    mov     x22, #0
    ldr     x9, [x27, #ST_HEARTBEATS]       /* windows from heartbeats - mcache_gossip + 1 */
    CFG     x10, LIBP2P_CFG_MCACHE_GOSSIP
    subs    x26, x9, x10
    csel    x26, xzr, x26, lo
    add     x26, x26, #1
    cbnz    x10, 1f
    mov     x26, #NONE                      /* mcache_gossip 0: none */
1:  mov     x23, #0
2:  ldr     x9, [x27, #ST_MC_COUNT]
    cmp     x23, x9
    b.hs    4f
    MOV64   x9, (SC_IDS_SIZE / 16)
    cmp     x22, x9
    b.hs    4f
    mov     x0, x27
    add     x1, sp, #320
    add     x2, sp, #328
    add     x3, sp, #336
    add     x4, sp, #344
    bl      libp2p_mc_args
    ldp     x2, x3, [sp, #336]
    add     x2, x27, x2
    madd    x0, x23, x3, x2
    ldr     x9, [x0, #MC_USED]
    cbz     x9, 3f
    ldr     x9, [x0, #MC_TOPIC]
    cmp     x9, x19
    b.ne    3f
    ldr     x9, [x0, #MC_WINDOW]
    cmp     x9, x26
    b.lo    3f
    add     x9, x0, #MC_ID
    ldr     x10, [x0, #MC_ID_LEN]
    add     x11, x21, x22, lsl #4
    stp     x9, x10, [x11]
    add     x22, x22, #1
3:  add     x23, x23, #1
    b       2b
4:  cbnz    x22, 40f
    ldr     x9, [x20, #T_FLAGS]             /* no IDs: partial gossip only */
    tst     x9, #TF_SUPPORTS_PARTIAL
    b.eq    9f
40: CFG     x9, LIBP2P_CFG_MAX_IHAVE_LENGTH /* at most max_ihave_length of them, at random */
    cmp     x22, x9
    b.ls    5f
    mov     x23, x9
    mov     x24, x22
41: cmp     x24, x23                        /* move random IDs to the front, then cut */
    b.ls    42f
    str     x24, [sp, #96]
    add     x1, sp, #96
    add     x0, x27, #ST_DRBG_KEY
    bl      libp2p_random_below
    ldr     x0, [sp, #96]
    sub     x24, x24, #1
    add     x9, x21, x0, lsl #4
    add     x10, x21, x24, lsl #4
    ldp     x11, x12, [x9]
    ldp     x13, x14, [x10]
    stp     x13, x14, [x9]
    stp     x11, x12, [x10]
    b       41b
42: mov     x22, x23
5:  ldr     d0, [x27, #(ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)]
    mov     x0, x19
    mov     x1, #0
    mov     x2, #(PTF_MESH | PTF_FANOUT)
    CANDIDATES 224
    mov     x25, x0
    cbz     x25, 9f
    SCR     x24, SC_LIST
    mov     x0, x24
    mov     x1, x25
    stp     xzr, x1, [sp, #224]
    add     x1, sp, #224
    add     x2, x27, #ST_DRBG_KEY
    bl      libp2p_shuffle
    ucvtf   d0, x25                         /* max(D_lazy, gossip_factor x candidates) */
    ldr     d1, [x27, #(ST_CONFIG + LIBP2P_CFG_GOSSIP_FACTOR)]
    fmul    d0, d0, d1
    fcvtzu  x9, d0
    CFG     x10, LIBP2P_CFG_D_LAZY
    cmp     x9, x10
    csel    x9, x9, x10, hs
    cmp     x9, x25
    csel    x25, x9, x25, lo
    mov     x23, #0
    mov     x26, #0
6:  cmp     x23, x25
    b.hs    7f
    ldr     w0, [x24, x23, lsl #2]
    mov     x1, x19
    PARTIAL_PREDICATE libp2p_wants_partial, 128
    cbz     x0, 61f
    ldr     w9, [x24, x23, lsl #2]          /* partial gossip: to the front of the list */
    str     w9, [x24, x26, lsl #2]
    add     x26, x26, #1
    b       62f
61: cbz     x22, 62f
    ldr     w0, [x24, x23, lsl #2]
    PEER_AT (96 + 32)
    mov     x1, x20
    mov     x2, x21
    mov     x3, x22
    SEND_IDS 1, SC_PLAIN
62: add     x23, x23, #1
    b       6b
7:  cbz     x26, 9f                         /* PARTIAL_GOSSIP */
    ldr     x9, [x20, #T_LEN]
    add     x9, x9, #(LIBP2P_ACT_PL_TOPIC + 7)
    and     x23, x9, #~7
    add     x1, x23, x26, lsl #3
    mov     x0, #LIBP2P_ACTION_PARTIAL_GOSSIP
    APPEND_ACTION 96
    cbz     x0, 9f
    mov     x25, x0
    ldr     x2, [x20, #T_LEN]
    str     x2, [x25, #LIBP2P_ACT_PL_TOPIC_LEN]
    str     x26, [x25, #LIBP2P_ACT_PL_COUNT]
    add     x0, x25, #LIBP2P_ACT_PL_TOPIC
    add     x1, x20, #T_NAME
    COPY_PACKED (96 + 64)
    add     x21, x25, x23
    mov     x23, #0
8:  cmp     x23, x26
    b.hs    9f
    ldr     w0, [x24, x23, lsl #2]
    PEER_AT (96 + 32)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, x0, 96
    str     x0, [x21, x23, lsl #3]
    add     x23, x23, #1
    b       8b
9:  LEAVE   256
END_FUNCTION libp2p_emit_gossip
.endm
.p2align 4
.space 1200
