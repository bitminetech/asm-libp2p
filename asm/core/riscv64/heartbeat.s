/*
 * gossipsub timers of the RISC-V core: validation timeouts, retained
 * scores, the heartbeat (promises, mesh and fanout maintenance, gossip, the
 * message cache windows, the seen cache) and score decay. Included by
 * gossip.s.
 */

/*
 * libp2p_gossip_timers(): messages the application did not judge within
 * validation_ms are dropped (MESSAGE_STATUS dropped); retained scores past
 * retain_score end; the heartbeat and decay run when due. Then a wakeup at
 * the next of these times.
 * s1 slot, s2 slots left, s3 now.
 */
LOCAL_FUNCTION libp2p_gossip_timers
    ENTER   32
    ld      s3, SC_NOW(s10)
    TABLE   s1, ST_PEND_OFF
    ld      s2, ST_PEND_COUNT(s9)
1:  beqz    s2, 3f
    lwu     t0, PD_STATE(s1)
    beqz    t0, 2f
    ld      a0, PD_TIME(s1)
    CFG     t0, LIBP2P_CFG_VALIDATION_MS
    add     a0, a0, t0
    bltu    s3, a0, 11f
    ACTION_ROOM 128
    li      t0, 64
    bltu    a0, t0, 12f
    HANDLE_LOOKUP ST_PEND_OFF, HANDLE_PEND_SCALE, s1, 112
    li      t0, LIBP2P_ACTION_MESSAGE_STATUS
    sd      t0, FL(sp)
    sd      a0, (FL + 8)(sp)
    li      t0, LIBP2P_MSG_DROPPED
    sd      t0, (FL + 16)(sp)
    ld      a0, SC_ACTIONS(s10)
    addi    a1, sp, FL
    call    libp2p_pend_status
    sub     t1, s1, s9
    sd      t1, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    call    libp2p_pend_free
    j       2f
11: WAKE_AT 112
    j       2f
12: mv      a0, s3                          # no room: next step
    WAKE_AT 112
2:  addi    s1, s1, PD_SIZE
    addi    s2, s2, -1
    j       1b
3:  TABLE   s1, ST_PEER_OFF                 # retained scores
    ld      s2, ST_PEER_COUNT(s9)
4:  beqz    s2, 5f
    lwu     t0, P_STATE(s1)
    li      t1, PS_RETAINED
    bne     t0, t1, 41f
    ld      a0, P_EXPIRE(s1)
    bltu    s3, a0, 42f
    RELEASE_PEER s1
    j       41f
42: WAKE_AT 112
41: addi    s1, s1, P_SIZE
    addi    s2, s2, -1
    j       4b
5:  ld      t0, ST_HEARTBEAT_AT(s9)         # the heartbeat
    bltu    s3, t0, 6f
    call    libp2p_heartbeat
    ld      t0, ST_HEARTBEAT_AT(s9)
    CFG     t1, LIBP2P_CFG_HEARTBEAT_MS
    add     t0, t0, t1
    bltu    s3, t0, 51f
    add     t0, s3, t1
51: sd      t0, ST_HEARTBEAT_AT(s9)
6:  WAKE_AT_FIELD s9, ST_HEARTBEAT_AT
    CFG     a0, LIBP2P_CFG_SCORING
    beqz    a0, 9f
    ld      t0, ST_DECAY_AT(s9)             # score decay
    bltu    s3, t0, 8f
    mv      a0, s9
    call    libp2p_score_decay
    ld      t0, ST_DECAY_AT(s9)
    CFG     t1, LIBP2P_CFG_DECAY_INTERVAL_MS
    add     t0, t0, t1
    bltu    s3, t0, 71f
    add     t0, s3, t1
71: sd      t0, ST_DECAY_AT(s9)
8:  WAKE_AT_FIELD s9, ST_DECAY_AT
9:  LEAVE   32
END_FUNCTION libp2p_gossip_timers

.p2align 4
.space 352

.macro EMIT_HEARTBEAT
/*
 * libp2p_heartbeat(): scores of this heartbeat; IHAVE and IDONTWANT counters reset; broken
 * promises cost a behaviour penalty; mesh maintenance of each topic we
 * subscribe to, fanout maintenance of the others; gossip; then the message
 * cache moves to a new window and old seen entries leave.
 * s1 topic index, s2 topics, s3 topic, s4 now.
 */
LOCAL_FUNCTION libp2p_heartbeat
    ENTER   64
    ld      s4, SC_NOW(s10)
    call    libp2p_score_all
    TABLE   s1, ST_PEER_OFF                 # IHAVE and IDONTWANT counters
    ld      s2, ST_PEER_COUNT(s9)
1:  beqz    s2, 2f
    sd      zero, P_IHAVE_COUNT(s1)
    sd      zero, P_IHAVE_IDS(s1)
    sd      zero, P_DW_COUNT(s1)
    addi    s1, s1, P_SIZE
    addi    s2, s2, -1
    j       1b
2:  TABLE   s1, ST_PROMISE_OFF              # broken promises
    li      s2, LIBP2P_PROMISES
3:  beqz    s2, 4f
    ld      t0, PR_PEER(s1)
    li      t1, NONE
    beq     t0, t1, 31f
    ld      t2, PR_DEADLINE(s1)
    bltu    s4, t2, 31f
    sd      t1, PR_PEER(s1)
    mv      a0, t0
    PEER_AT FL
    addi    a0, a0, P_BEHAVIOUR
    lla     a1, .Llibp2p_penalty_one
    call    libp2p_behaviour_penalty
31: addi    s1, s1, PR_SIZE
    addi    s2, s2, -1
    j       3b
4:  li      s1, 0                           # the topics
    ld      s2, ST_TOPIC_COUNT(s9)
5:  bgeu    s1, s2, 7f
    mv      a0, s1
    TOPIC_AT FL
    mv      s3, a0
    ld      t0, T_USED(s3)
    beqz    t0, 6f
    ld      t0, T_FLAGS(s3)
    andi    t0, t0, TF_SUBSCRIBED
    beqz    t0, 51f
    mv      a0, s1
    call    libp2p_mesh_maintain
    j       52f
51: ld      t0, T_FANOUT(s3)
    beqz    t0, 6f
    ld      t0, ST_PEER_COUNT(s9)
    sd      t0, 112(sp)
    ld      t0, ST_TOPIC_COUNT(s9)
    slli    t0, t0, 6
    sd      t0, 120(sp)
    li      t0, PTF_FANOUT
    sd      t0, 128(sp)
    sd      zero, 136(sp)
    CFG     t0, LIBP2P_CFG_PUBLISH_THRESHOLD
    sd      t0, 144(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, 152(sp)
    CFG     t0, LIBP2P_CFG_D
    sd      t0, 160(sp)
    CFG     t0, LIBP2P_CFG_FANOUT_TTL_MS
    sd      t0, 168(sp)
    TABLE   a0, ST_PEER_OFF
    TABLE   a1, ST_PT_OFF
    slli    t0, s1, 6
    add     a1, a1, t0
    addi    a2, sp, 112
    SCR     a3, SC_LIST
    mv      a4, s3
    addi    a5, s9, ST_DRBG_KEY
    call    libp2p_fanout_maintain
52: mv      a0, s1
    call    libp2p_emit_gossip
6:  addi    s1, s1, 1
    j       5b
7:  ld      t0, ST_HEARTBEATS(s9)
    addi    t0, t0, 1
    sd      t0, ST_HEARTBEATS(s9)
    mv      a0, s9
    call    libp2p_mc_shift
    TABLE   a0, ST_SEEN_INDEX_OFF
    addi    a1, sp, FL
    TABLE   a2, ST_SEEN_OFF
    addi    a3, s9, ST_SEEN_USED
    ld      a4, ST_SEEN_COUNT(s9)
    sd      a4, 32(a1)
    slli    a4, a4, 1
    sd      a4, 0(a1)
    sd      zero, 8(a1)
    li      a4, SN_SIZE
    sd      a4, 16(a1)
    ld      a4, ST_SEEN_HEAD(s9)
    sd      a4, 24(a1)
    ld      a4, SC_NOW(s10)
    sd      a4, 40(a1)
    CFG     a4, LIBP2P_CFG_SEEN_TTL_MS
    sd      a4, 48(a1)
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
    ld      a1, 0(a1)
    slli    a1, a1, 2
    add     a0, a0, a1
    lwu     a0, 0(a0)
    ld      a1, ST_PEER_OFF(a2)
    add     a1, a2, a1
    li      a2, P_SIZE
    mul     a0, a0, a2
    add     a0, a0, a1
    ld      a0, P_SCORE(a0)
    sd      a0, 0(a3)
    li      a0, 0
    ret
END_FUNCTION libp2p_list_score

/*
 * libp2p_list_outbound(list, index, state, result) -> status 0.
 * Read the aligned heartbeat list's selected u32 peer ID, and write the
 * outbound flag as a u64. The caller supplies established list/table bounds.
 */
LOCAL_FUNCTION libp2p_list_outbound
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    slli    a1, a1, 2
    add     a0, a0, a1
    lwu     a0, 0(a0)
    ld      a1, ST_PEER_OFF(a2)
    add     a1, a2, a1
    li      a2, P_SIZE
    mul     a0, a0, a2
    add     a0, a0, a1
    ld      a0, P_FLAGS(a0)
    andi    a0, a0, PF_OUTBOUND
    sd      a0, 0(a3)
    li      a0, 0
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
    .option push
    .option norvc
    ld      a1, 0(a1)
    li      a3, 1
1:  bgeu    a3, a1, 9f
    slli    t0, a3, 2
    add     t0, a0, t0
    lwu     a5, 0(t0)
    li      t1, P_SIZE
    mul     a6, a5, t1
    add     a6, a6, a2
    ld      a6, P_SCORE(a6)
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
    mv      a4, a3
2:  beqz    a4, 3f
    addi    t2, a4, -1
    slli    t0, t2, 2
    add     t0, a0, t0
    lwu     a7, 0(t0)
    li      t1, P_SIZE
    mul     a7, a7, t1
    add     a7, a7, a2
    ld      a7, P_SCORE(a7)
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
    bgeu    a7, a6, 3f
    lwu     t3, 0(t0)
    slli    t4, a4, 2
    add     t4, a0, t4
    sw      t3, 0(t4)
    mv      a4, t2
    j       2b
3:  slli    t4, a4, 2
    add     t4, a0, t4
    sw      a5, 0(t4)
    addi    a3, a3, 1
    j       1b
9:  li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_sort_score
.endm
/* Reserve the original sort and mesh span for checked relative calls. */
.p2align 4
.space 176

/* libp2p_add_from_list(state, request, list) -> status.
 * Request holds the topic index, entry count and current time.
 * Each list element is a little-endian u32 peer index. */
.macro EMIT_ADD_FROM_LIST
LOCAL_FUNCTION libp2p_add_from_list
    .option push
    .option norvc
    addi    sp, sp, -112
    UNWIND_ALLOC 112
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a4, 8(a1)
1:  beqz    a4, 9f
    lwu     a5, 0(a2)
    addi    a2, a2, 4
    addi    a4, a4, -1
    sd      a2, 24(sp)
    sd      a4, 32(sp)
    sd      a5, 48(sp)
    ld      a3, 0(a1)
    sd      a3, 56(sp)
    ld      a3, 16(a1)
    sd      a3, 64(sp)
    ld      a0, 8(sp)
    addi    a1, sp, 48
    call    libp2p_mesh_add
    ld      a2, 24(sp)
    ld      a4, 32(sp)
    ld      a1, 16(sp)
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 112
    UNWIND_FREE 112
    UNWIND_END_EPILOGUE
    ret
    .option pop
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
 * s1 topic index, s2 topic, s3 list, s4 count, s5 i, s6 mesh count, s7 limit.
 */
.macro ADD_LIST
    sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, (FL + 16)(sp)
    mv      a0, s9
    addi    a1, sp, FL
    mv      a2, s3
    call    libp2p_add_from_list
.endm
.macro EMIT_MESH_MAINTAIN
LOCAL_FUNCTION libp2p_mesh_maintain
    ENTER   64
    mv      s1, a0
    TOPIC_AT FL
    mv      s2, a0
    SCR     s3, SC_LIST
    li      s5, 0                           # mesh peers not ready or below 0
1:  ld      t0, ST_PEER_COUNT(s9)
    bgeu    s5, t0, 3f
    mv      a0, s5
    mv      a1, s1
    PEER_TOPIC_AT 144
    ld      t0, PT_FLAGS(a0)
    andi    t0, t0, PTF_MESH
    beqz    t0, 2f
    mv      a0, s5
    PEER_AT FL
    mv      s6, a0
    GS_READY FL
    beqz    a0, 11f
    fld     fa0, P_SCORE(s6)
    fmv.d.x ft0, zero
    flt.d   t0, fa0, ft0
    beqz    t0, 2f
    mv      a0, s5
    mv      a1, s1
    CFG     a2, LIBP2P_CFG_PRUNE_BACKOFF_MS
    PRUNE_TO
11: mv      a0, s5
    mv      a1, s1
    MESH_REMOVE
2:  addi    s5, s5, 1
    j       1b
3:  ld      s6, T_MESH(s2)                  # too few
    CFG     t0, LIBP2P_CFG_D_LOW
    bgeu    s6, t0, 4f
    fmv.d.x fa0, zero
    mv      a0, s1
    li      a1, 0
    li      a2, (PTF_MESH | CAND_BACKOFF)
    CANDIDATES 112
    mv      s4, a0
    mv      a0, s3
    mv      a1, s4
    sd      zero, 112(sp)
    sd      a1, 120(sp)
    addi    a1, sp, 112
    addi    a2, s9, ST_DRBG_KEY
    call    libp2p_shuffle
    CFG     t0, LIBP2P_CFG_D
    sub     t0, t0, s6
    mv      a1, s4
    bltu    s4, t0, 31f
    mv      a1, t0
31: mv      a0, s1
    ADD_LIST
4:  ld      s6, T_MESH(s2)                  # too many
    CFG     t0, LIBP2P_CFG_D_HIGH
    bgeu    t0, s6, 6f
    li      t0, 0xFFF0000000000000
    fmv.d.x fa0, t0
    mv      a0, s1
    li      a1, PTF_MESH
    li      a2, 0
    CANDIDATES 112
    mv      s4, a0
    mv      a0, s3
    sd      s4, (FL + 48)(sp)
    addi    a1, sp, FL + 48
    TABLE   a2, ST_PEER_OFF
    call    libp2p_sort_score
    CFG     s7, LIBP2P_CFG_D_SCORE          # the best D_score stay; the rest in random order
    bltu    s7, s4, 41f
    mv      s7, s4
41: mv      a0, s3
    sub     a1, s4, s7
    sd      s7, 112(sp)
    sd      a1, 120(sp)
    addi    a1, sp, 112
    addi    a2, s9, ST_DRBG_KEY
    call    libp2p_shuffle
    CFG     s7, LIBP2P_CFG_D                # kept: list[0..D)
    CFG     t0, LIBP2P_CFG_D_OUT
    sd      s7, FL(sp)
    sd      s4, (FL + 8)(sp)
    sd      t0, (FL + 16)(sp)
    mv      a0, s3
    addi    a1, sp, FL
    mv      a2, s9
    call    libp2p_keep_outbound
    mv      s5, s7
5:  bgeu    s5, s4, 6f
    slli    t0, s5, 2
    add     t0, s3, t0
    lwu     a0, 0(t0)
    mv      a1, s1
    CFG     a2, LIBP2P_CFG_PRUNE_BACKOFF_MS
    PRUNE_TO
    slli    t0, s5, 2
    add     t0, s3, t0
    lwu     a0, 0(t0)
    mv      a1, s1
    MESH_REMOVE
    addi    s5, s5, 1
    j       5b
6:  ld      s6, T_MESH(s2)                  # outbound quota
    CFG     t0, LIBP2P_CFG_D_LOW
    bltu    s6, t0, 7f
    li      t0, 0xFFF0000000000000
    fmv.d.x fa0, t0
    mv      a0, s1
    li      a1, (PTF_MESH | CAND_OUTBOUND)
    li      a2, 0
    CANDIDATES 112
    CFG     t0, LIBP2P_CFG_D_OUT
    bgeu    a0, t0, 7f
    sub     s7, t0, a0
    fmv.d.x fa0, zero
    mv      a0, s1
    li      a1, CAND_OUTBOUND
    li      a2, (PTF_MESH | CAND_BACKOFF)
    CANDIDATES 112
    mv      s4, a0
    mv      a0, s3
    mv      a1, s4
    sd      zero, 112(sp)
    sd      a1, 120(sp)
    addi    a1, sp, 112
    addi    a2, s9, ST_DRBG_KEY
    call    libp2p_shuffle
    mv      a1, s4
    bltu    s4, s7, 61f
    mv      a1, s7
61: mv      a0, s1
    ADD_LIST
7:  ld      t0, ST_HEARTBEATS(s9)           # opportunistic grafting
    CFG     t1, LIBP2P_CFG_OPPORTUNISTIC_TICKS
    beqz    t1, 9f
    remu    t2, t0, t1
    bnez    t2, 9f
    ld      s6, T_MESH(s2)
    li      t0, 1
    bgeu    t0, s6, 9f
    li      t0, 0xFFF0000000000000
    fmv.d.x fa0, t0
    mv      a0, s1
    li      a1, PTF_MESH
    li      a2, 0
    CANDIDATES 112
    mv      s4, a0
    li      t0, 1
    bgeu    t0, s4, 9f
    mv      a0, s3
    sd      s4, (FL + 48)(sp)
    addi    a1, sp, FL + 48
    TABLE   a2, ST_PEER_OFF
    call    libp2p_sort_score
    srli    t0, s4, 1
    sd      t0, (FL + 48)(sp)
    mv      a0, s3
    addi    a1, sp, FL + 48
    mv      a2, s9
    addi    a3, sp, FL + 56
    call    libp2p_list_score
    fld     ft0, (FL + 56)(sp)
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_OPPORTUNISTIC_THRESHOLD)(s9)
    fle.d   t0, fa1, ft0
    bnez    t0, 9f
    fmv.x.d t0, ft0                         # above the median: the next double up is the floor
    addi    t0, t0, 1
    fmv.d.x fa0, t0
    fmv.d.x ft1, zero
    fle.d   t1, ft1, ft0
    bnez    t1, 71f
    addi    t0, t0, -2
    fmv.d.x fa0, t0
71: mv      a0, s1
    li      a1, 0
    li      a2, (PTF_MESH | CAND_BACKOFF)
    CANDIDATES 112
    mv      s4, a0
    mv      a0, s3
    mv      a1, s4
    sd      zero, 112(sp)
    sd      a1, 120(sp)
    addi    a1, sp, 112
    addi    a2, s9, ST_DRBG_KEY
    call    libp2p_shuffle
    CFG     t0, LIBP2P_CFG_OPPORTUNISTIC_PEERS
    mv      a1, s4
    bltu    s4, t0, 72f
    mv      a1, t0
72: mv      a0, s1
    ADD_LIST
9:  LEAVE   64
END_FUNCTION libp2p_mesh_maintain
.endm
.p2align 4
.space 768
.p2align 4
.space 16

/*
 * libp2p_keep_outbound(list, limits, state): limits holds kept, count and
 * the quota as three u64 words. Outbound peers from list[kept..count) take the
 * places of the last inbound kept peers.
 * s1 list, s2 kept, s3 count, s4 outbound kept, s5 i, s6 j.
 */
/* The two words are disjoint from the borrowed list and state. */
.macro LIST_OUTBOUND index
    sd      \index, FL(sp)
    mv      a0, s1
    addi    a1, sp, FL
    mv      a2, s8
    addi    a3, sp, (FL + 8)
    call    libp2p_list_outbound
    ld      a0, (FL + 8)(sp)
.endm

LOCAL_FUNCTION libp2p_keep_outbound
    ENTER   16
    mv      s1, a0
    mv      s8, a2
    ld      s2, 0(a1)
    ld      s3, 8(a1)
    ld      s7, 16(a1)
    bltu    s2, s3, 1f
    mv      s2, s3
1:  li      s4, 0
    li      s5, 0
11: bgeu    s5, s2, 2f
    LIST_OUTBOUND s5
    add     s4, s4, a0
    addi    s5, s5, 1
    j       11b
2:  mv      s5, s2                          # outbound candidates beyond the kept part
    mv      s6, s2                          # the next kept place to give up, from the end
3:  bgeu    s4, s7, 9f
    bgeu    s5, s3, 9f
    LIST_OUTBOUND s5
    beqz    a0, 5f
4:  beqz    s6, 9f                          # an inbound kept peer to swap out
    addi    s6, s6, -1
    LIST_OUTBOUND s6
    bnez    a0, 4b
    slli    t0, s5, 2
    add     t0, s1, t0
    slli    t1, s6, 2
    add     t1, s1, t1
    lwu     t2, 0(t0)
    lwu     t3, 0(t1)
    sw      t2, 0(t1)
    sw      t3, 0(t0)
    addi    s4, s4, 1
5:  addi    s5, s5, 1
    j       3b
9:  li      a0, 0
    LEAVE   16
END_FUNCTION libp2p_keep_outbound

/* Fanout maintenance takes peers, column, transfer, list, topic and drbg.
 * The candidate request selects existing members. Degree and TTL follow it.
 * Rebuild membership from the survivors, then draw only from nonmembers. */
.macro EMIT_FANOUT_MAINTAIN
LOCAL_FUNCTION libp2p_fanout_maintain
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
    ld      t0, 48(a2)
    sd      t0, 56(sp)
    ld      t0, 40(a2)
    ld      t1, T_FANOUT_LAST(a4)
    sub     t0, t0, t1
    ld      t1, 56(a2)
    bgeu    t1, t0, 1f
    sd      zero, 0(a2)
    sd      zero, 56(sp)
    ld      t0, T_FLAGS(a4)
    ld      t1, T_PEERS(a4)
    or      t0, t0, t1
    ld      t1, T_MESH(a4)
    or      t0, t0, t1
    bnez    t0, 2f
    sd      zero, T_USED(a4)
    j       2f
1:  call    libp2p_candidates
2:  ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      a3, 24(sp)
    ld      a4, 32(sp)
    ld      a5, 0(a2)
    sd      a5, T_FANOUT(a4)
    ld      a4, 8(a2)
    ld      t0, 48(sp)
    mv      t1, a1
6:  beqz    t0, 7f
    ld      t2, PT_FLAGS(t1)
    andi    t2, t2, -5
    sd      t2, PT_FLAGS(t1)
    add     t1, t1, a4
    addi    t0, t0, -1
    j       6b
7:  li      t0, 0
8:  bgeu    t0, a5, 9f
    slli    t1, t0, 2
    add     t1, a3, t1
    lwu     t1, 0(t1)
    mul     t1, t1, a4
    add     t1, a1, t1
    ld      t2, PT_FLAGS(t1)
    ori     t2, t2, PTF_FANOUT
    sd      t2, PT_FLAGS(t1)
    addi    t0, t0, 1
    j       8b
9:  ld      t0, 56(sp)
    bgeu    a5, t0, 5f
    sub     t0, t0, a5
    sd      t0, 56(sp)
    ld      t0, 48(sp)
    sd      t0, 0(a2)
    sd      zero, 16(a2)
    li      t0, PTF_FANOUT
    sd      t0, 24(a2)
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
3:  ld      t0, T_FANOUT(a4)
    add     t0, t0, a5
    sd      t0, T_FANOUT(a4)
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
5:  li      a0, 0
    ld      ra, 88(sp)
    addi    sp, sp, 96
    ret
    .option pop
END_FUNCTION libp2p_fanout_maintain
.endm
.p2align 4
.space 384

/*
 * libp2p_emit_gossip(topic index): the IDs of the topic's messages in the last
 * mcache_gossip windows (at most max_ihave_length, chosen at random) go as
 * IHAVE to max(D_lazy, gossip_factor x candidates) peers at random that are
 * not in the mesh or fanout and are at or above gossip_threshold. Of those
 * peers, the ones that get partial messages of the topic from us
 * (libp2p_wants_partial) get no IHAVE: PARTIAL_GOSSIP lists them for the
 * application, also when there are no IDs.
 * s1 topic index, s2 topic, s3 IDs then the list of the action, s4 ID
 * count, s5 i, s6 list, s7 count then the action, s8 the first window then
 * the partial count.
 */
.macro EMIT_EMIT_GOSSIP
LOCAL_FUNCTION libp2p_emit_gossip
    ENTER   256
    mv      s1, a0
    TOPIC_AT (FL + 32)
    mv      s2, a0
    SCR     s3, SC_IDS
    li      s4, 0
    ld      t0, ST_HEARTBEATS(s9)           # windows from heartbeats - mcache_gossip + 1
    CFG     t1, LIBP2P_CFG_MCACHE_GOSSIP
    li      s8, 0
    bltu    t0, t1, 10f
    sub     s8, t0, t1
10: addi    s8, s8, 1
    bnez    t1, 1f
    li      s8, NONE                        # mcache_gossip 0: none
1:  li      s5, 0
2:  ld      t0, ST_MC_COUNT(s9)
    bgeu    s5, t0, 4f
    li      t0, (SC_IDS_SIZE / 16)
    bgeu    s4, t0, 4f
    mv      a0, s9
    addi    a1, sp, 336
    addi    a2, sp, 344
    addi    a3, sp, 352
    addi    a4, sp, 360
    call    libp2p_mc_args
    ld      a2, 352(sp)
    ld      a3, 360(sp)
    add     a2, s9, a2
    mul     a0, s5, a3
    add     a0, a0, a2
    ld      t0, MC_USED(a0)
    beqz    t0, 3f
    ld      t0, MC_TOPIC(a0)
    bne     t0, s1, 3f
    ld      t0, MC_WINDOW(a0)
    bltu    t0, s8, 3f
    addi    t0, a0, MC_ID
    ld      t1, MC_ID_LEN(a0)
    slli    t2, s4, 4
    add     t2, s3, t2
    sd      t0, 0(t2)
    sd      t1, 8(t2)
    addi    s4, s4, 1
3:  addi    s5, s5, 1
    j       2b
4:  bnez    s4, 40f
    ld      t0, T_FLAGS(s2)                 # no IDs: partial gossip only
    andi    t0, t0, TF_SUPPORTS_PARTIAL
    beqz    t0, 9f
40: CFG     t0, LIBP2P_CFG_MAX_IHAVE_LENGTH # at most max_ihave_length of them, at random
    bgeu    t0, s4, 5f
    mv      s5, t0
    mv      s6, s4
41: bgeu    s5, s6, 42f                     # move random IDs to the front, then cut
    sd      s6, FL(sp)
    addi    a1, sp, FL
    addi    a0, s9, ST_DRBG_KEY
    call    libp2p_random_below
    ld      a0, FL(sp)
    addi    s6, s6, -1
    slli    t0, a0, 4
    add     t0, s3, t0
    slli    t1, s6, 4
    add     t1, s3, t1
    ld      t2, 0(t0)
    ld      t3, 8(t0)
    ld      t4, 0(t1)
    ld      t5, 8(t1)
    sd      t4, 0(t0)
    sd      t5, 8(t0)
    sd      t2, 0(t1)
    sd      t3, 8(t1)
    j       41b
42: mv      s4, s5
5:  fld     fa0, (ST_CONFIG + LIBP2P_CFG_GOSSIP_THRESHOLD)(s9)
    mv      a0, s1
    li      a1, 0
    li      a2, (PTF_MESH | PTF_FANOUT)
    CANDIDATES 240
    mv      s7, a0
    beqz    s7, 9f
    SCR     s6, SC_LIST
    mv      a0, s6
    mv      a1, s7
    sd      zero, 240(sp)
    sd      a1, 248(sp)
    addi    a1, sp, 240
    addi    a2, s9, ST_DRBG_KEY
    call    libp2p_shuffle
    fcvt.d.lu fa0, s7                       # max(D_lazy, gossip_factor x candidates)
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_GOSSIP_FACTOR)(s9)
    fmul.d  fa0, fa0, fa1
    li      t0, 0                           # as ARM64 fcvtzu: NaN gives 0
    feq.d   t1, fa0, fa0
    beqz    t1, 51f
    fcvt.lu.d t0, fa0, rtz
51: CFG     t1, LIBP2P_CFG_D_LAZY
    bgeu    t0, t1, 52f
    mv      t0, t1
52: bgeu    t0, s7, 53f
    mv      s7, t0
53: li      s5, 0
    li      s8, 0
6:  bgeu    s5, s7, 7f
    slli    t0, s5, 2
    add     t0, s6, t0
    lwu     a0, 0(t0)
    mv      a1, s1
    PARTIAL_PREDICATE libp2p_wants_partial, (FL + 32)
    beqz    a0, 61f
    slli    t0, s5, 2                       # partial gossip: to the front of the list
    add     t0, s6, t0
    lwu     t1, 0(t0)
    slli    t0, s8, 2
    add     t0, s6, t0
    sw      t1, 0(t0)
    addi    s8, s8, 1
    j       62f
61: beqz    s4, 62f
    slli    t0, s5, 2
    add     t0, s6, t0
    lwu     a0, 0(t0)
    PEER_AT (FL + 32)
    mv      a1, s2
    mv      a2, s3
    mv      a3, s4
    SEND_IDS 1, SC_PLAIN
62: addi    s5, s5, 1
    j       6b
7:  beqz    s8, 9f                          # PARTIAL_GOSSIP
    ld      t0, T_LEN(s2)
    addi    t0, t0, (LIBP2P_ACT_PL_TOPIC + 7)
    andi    s5, t0, ~7
    slli    a1, s8, 3
    add     a1, a1, s5
    li      a0, LIBP2P_ACTION_PARTIAL_GOSSIP
    APPEND_ACTION 112
    beqz    a0, 9f
    mv      s7, a0
    ld      a2, T_LEN(s2)
    sd      a2, LIBP2P_ACT_PL_TOPIC_LEN(s7)
    sd      s8, LIBP2P_ACT_PL_COUNT(s7)
    addi    a0, s7, LIBP2P_ACT_PL_TOPIC
    addi    a1, s2, T_NAME
    COPY_PACKED (FL + 64)
    add     s3, s7, s5
    li      s5, 0
8:  bgeu    s5, s8, 9f
    slli    t0, s5, 2
    add     t0, s6, t0
    lwu     a0, 0(t0)
    PEER_AT (FL + 32)
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, a0, 112
    slli    t0, s5, 3
    add     t0, s3, t0
    sd      a0, 0(t0)
    addi    s5, s5, 1
    j       8b
9:  LEAVE   256
END_FUNCTION libp2p_emit_gossip
.endm
.p2align 4
.space 640
