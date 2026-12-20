/*
 * gossipsub v1.1 peer scores of the RISC-V core: the score function, the
 * counters of P2, P3, P3b, P4 and P7, and their decay. f64 arithmetic in
 * fa0 to fa7 and ft0 to ft1 only. A product and a sum round apart (fmul,
 * then fadd), so every ISA gets the same scores. Included by gossip.s.
 */

/* Resolve a topic index to a portable scoring-parameter offset or zero. */
LOCAL_FUNCTION libp2p_params
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a3, ST_TOPIC_OFF(a0)
    li      a4, T_SIZE
    mul     a1, a1, a4
    add     a1, a1, a3
    add     a4, a0, a1
    ld      a3, T_USED(a4)
    sltu    a3, zero, a3
    ld      a4, T_FLAGS(a4)
    andi    a4, a4, TF_PARAMS
    srli    a4, a4, 1
    and     a3, a3, a4
    ld      a4, (ST_CONFIG + LIBP2P_CFG_SCORING)(a0)
    sltu    a4, zero, a4
    and     a3, a3, a4
    addi    a1, a1, T_PARAMS
    mul     a1, a1, a3
    sd      a1, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_params

/* libp2p_score_all(): every connected peer's score, kept in its slot for this step. */
LOCAL_FUNCTION libp2p_score_all
    ENTER   16
    TABLE   s1, ST_PEER_OFF
    ld      s2, ST_PEER_COUNT(s9)
1:  beqz    s2, 9f
    lwu     t0, P_STATE(s1)
    li      t1, PS_CONNECTED
    bne     t0, t1, 2f
    mv      a0, s1
    mv      a1, a0
    mv      a0, s9
    addi    a2, s10, SC_NOW
    addi    a3, sp, 112
    call    libp2p_score
    fld     fa0, 112(sp)
    fsd     fa0, P_SCORE(s1)
2:  addi    s1, s1, P_SIZE
    addi    s2, s2, -1
    j       1b
9:  LEAVE   16
END_FUNCTION libp2p_score_all

.p2align 4

.option push
.option norvc
/* libp2p_score_decay(state) -> status.
 * Visit live and retained peers. Advance the peer-topic cursor over a
 * complete row even when the peer is unused. The five Decay calls preserve
 * the loop registers, including the volatile registers used here.
 */
LOCAL_FUNCTION libp2p_score_decay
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
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    UNWIND_END_PROLOGUE
    mv      s1, a0
    ld      s2, ST_PEER_OFF(s1)
    add     s2, s1, s2
    ld      s3, ST_PEER_COUNT(s1)
    ld      s6, ST_PT_OFF(s1)
    add     s6, s1, s6
1:
    beqz    s3, 9f
    ld      t0, 0(s2)
    srli    t0, t0, 32
    beqz    t0, 6f
    ld      s4, ST_TOPIC_OFF(s1)
    add     s4, s1, s4
    ld      s5, ST_TOPIC_COUNT(s1)
2:
    beqz    s5, 4f
    ld      t0, T_USED(s4)
    beqz    t0, 3f
    ld      t0, T_FLAGS(s4)
    andi    t0, t0, TF_PARAMS
    beqz    t0, 3f
    ld      t0, (ST_CONFIG + LIBP2P_CFG_SCORING)(s1)
    beqz    t0, 3f
    addi    a0, s6, PT_FIRST
    addi    a1, s4, (T_PARAMS + LIBP2P_TP_FIRST_DECAY)
    addi    a2, s1, (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    call    libp2p_decay
    addi    a0, s6, PT_MESH_DEL
    addi    a1, s4, (T_PARAMS + LIBP2P_TP_MESH_DECAY)
    addi    a2, s1, (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    call    libp2p_decay
    addi    a0, s6, PT_MESH_FAIL
    addi    a1, s4, (T_PARAMS + LIBP2P_TP_FAIL_DECAY)
    addi    a2, s1, (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    call    libp2p_decay
    addi    a0, s6, PT_INVALID
    addi    a1, s4, (T_PARAMS + LIBP2P_TP_INVALID_DECAY)
    addi    a2, s1, (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    call    libp2p_decay
3:
    addi    s4, s4, T_SIZE
    addi    s6, s6, PT_SIZE
    addi    s5, s5, -1
    j       2b
4:
    addi    a0, s2, P_BEHAVIOUR
    addi    a1, s1, (ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_DECAY)
    addi    a2, s1, (ST_CONFIG + LIBP2P_CFG_DECAY_TO_ZERO)
    call    libp2p_decay
    j       7f
6:
    ld      t0, ST_TOPIC_COUNT(s1)
    slli    t0, t0, 6
    add     s6, s6, t0
7:
    addi    s2, s2, P_SIZE
    addi    s3, s3, -1
    j       1b
9:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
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
END_FUNCTION libp2p_score_decay
.option pop
.p2align 4

/*
 * rd = the smaller of fx and fy, as ARM64 fmin: NaN when either is NaN
 * (fmin.d alone gives the other operand), and -0 below +0. Uses t5, t6.
 */
.macro FMIN rd, fx, fy
    feq.d   t5, \fx, \fx
    feq.d   t6, \fy, \fy
    and     t5, t5, t6
    fmin.d  \rd, \fx, \fy
    bnez    t5, 1001f
    li      t5, 0x7FF8000000000000
    fmv.d.x \rd, t5
1001:
.endm

/* Use the caller’s frame, then reconstruct a native address only if present. */
.macro TOPIC_PARAMS slot, absent
    sd      a0, \slot(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_params
    ld      a0, (\slot + 8)(sp)
    beqz    a0, \absent
    add     a0, s9, a0
.endm

/*
 * libp2p_score(state, peer, now, result) -> status. GossipSub v1.1:
 * TopicCap(sum of topic weight x (w1 P1 + w2 P2 + w3 P3 + w3b P3b + w4 P4))
 * + w5 P5 + w6 P6 + w7 P7. 0 when scoring is off.
 * s1 peer, s2 peer index, s3 topic index, s4 topics, s5 now, s6 params,
 * s7 entry. ft0 total, ft1 topic score; the total at sp + FL across calls.
 */
.option push
.option norvc
LOCAL_FUNCTION libp2p_score
    ENTER   64
    mv      s9, a0
    mv      s1, a1
    ld      s5, 0(a2)
    mv      s8, a3
    mv      a0, a1
    fmv.d.x ft0, zero
    CFG     t0, LIBP2P_CFG_SCORING
    beqz    t0, 90f
    PEER_IDX (FL + 16)
    mv      s2, a0
    li      s3, 0
    ld      s4, ST_TOPIC_COUNT(s9)
1:  bgeu    s3, s4, 5f
    mv      a0, s3
    TOPIC_PARAMS 144, 4f
    mv      s6, a0
    mv      a0, s2
    mv      a1, s3
    PEER_TOPIC_AT 144
    mv      s7, a0
    fmv.d.x ft1, zero
    ld      t0, PT_FLAGS(s7)
    andi    t0, t0, PTF_MESH
    beqz    t0, 2f
    ld      t1, PT_GRAFT_TIME(s7)           # P1: time in mesh, in quanta, up to the cap
    sub     t1, s5, t1
    ld      t2, LIBP2P_TP_TIME_QUANTUM_MS(s6)
    bnez    t2, 11f
    li      t2, 1
11: divu    t3, t1, t2
    fcvt.d.lu fa0, t3
    fld     fa1, LIBP2P_TP_TIME_CAP(s6)
    FMIN    fa0, fa0, fa1
    fld     fa1, LIBP2P_TP_TIME_WEIGHT(s6)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft1, ft1, fa7
    ld      t2, LIBP2P_TP_MESH_ACTIVATION_MS(s6) # P3: delivery deficit, once active
    bgeu    t2, t1, 2f
    fld     fa0, PT_MESH_DEL(s7)
    fld     fa1, LIBP2P_TP_MESH_THRESHOLD(s6)
    flt.d   t0, fa0, fa1
    beqz    t0, 2f
    fsub.d  fa0, fa1, fa0
    fmul.d  fa0, fa0, fa0
    fld     fa1, LIBP2P_TP_MESH_WEIGHT(s6)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft1, ft1, fa7
2:  fld     fa0, PT_FIRST(s7)               # P2
    fld     fa1, LIBP2P_TP_FIRST_WEIGHT(s6)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft1, ft1, fa7
    fld     fa0, PT_MESH_FAIL(s7)           # P3b
    fld     fa1, LIBP2P_TP_FAIL_WEIGHT(s6)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft1, ft1, fa7
    fld     fa0, PT_INVALID(s7)             # P4: squared
    fmul.d  fa0, fa0, fa0
    fld     fa1, LIBP2P_TP_INVALID_WEIGHT(s6)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft1, ft1, fa7
    fld     fa1, LIBP2P_TP_WEIGHT(s6)
    fmul.d  fa7, ft1, fa1
    fadd.d  ft0, ft0, fa7
4:  addi    s3, s3, 1
    j       1b
5:  fld     fa1, (ST_CONFIG + LIBP2P_CFG_TOPIC_CAP)(s9)
    fmv.d.x fa2, zero
    flt.d   t0, fa2, fa1
    beqz    t0, 6f
    FMIN    ft0, ft0, fa1
6:  fld     fa0, P_APP_SCORE(s1)            # P5
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_APP_WEIGHT)(s9)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft0, ft0, fa7
    fsd     ft0, FL(sp)
    mv      a0, s9                          # P6: connected peers with the same IP
    addi    a1, s1, P_IP
    addi    a2, sp, (FL + 8)
    call    libp2p_ip_count
    ld      a0, (FL + 8)(sp)
    fld     ft0, FL(sp)
    CFG     t0, LIBP2P_CFG_IP_THRESHOLD
    bgeu    t0, a0, 7f
    sub     a0, a0, t0
    fcvt.d.lu fa0, a0
    fmul.d  fa0, fa0, fa0
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_IP_WEIGHT)(s9)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft0, ft0, fa7
7:  fld     fa0, P_BEHAVIOUR(s1)            # P7: above the threshold, squared
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_THRESHOLD)(s9)
    flt.d   t0, fa1, fa0
    beqz    t0, 90f
    fsub.d  fa0, fa0, fa1
    fmul.d  fa0, fa0, fa0
    fld     fa1, (ST_CONFIG + LIBP2P_CFG_BEHAVIOUR_WEIGHT)(s9)
    fmul.d  fa7, fa0, fa1
    fadd.d  ft0, ft0, fa7
90: fsd     ft0, 0(s8)
    li      a0, 0
    LEAVE   64
END_FUNCTION libp2p_score
.option pop

/* libp2p_ip_count(state, address, count) -> status. Compare both address words and the family. */
LOCAL_FUNCTION libp2p_ip_count
    UNWIND_END_PROLOGUE
    ld      a3, ST_PEER_OFF(a0)
    ld      a4, ST_PEER_COUNT(a0)
    ld      a5, 0(a1)
    ld      t2, 8(a1)
    ld      t3, 16(a1)
    li      a6, 0
    li      a7, PS_CONNECTED
1:  beqz    a4, 9f
    add     t0, a0, a3
    lwu     t1, P_STATE(t0)
    bne     t1, a7, 2f
    ld      t1, P_IP(t0)
    bne     t1, a5, 2f
    ld      t1, (P_IP + 8)(t0)
    bne     t1, t2, 2f
    ld      t1, P_IP_FAMILY(t0)
    bne     t1, t3, 2f
    addi    a6, a6, 1
2:  addi    a3, a3, P_SIZE
    addi    a4, a4, -1
    j       1b
9:  sd      a6, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_ip_count

/* Retain the reviewed QEvDrop displacement to Copy. */
.p2align 4
.space 24

/* The four scoring sites pass this aligned u64 input by address. */
.p2align 3
.Llibp2p_penalty_one:
    .quad   1

/* Convert the unsigned count and add it to the binary64 counter, each with
 * nearest-even rounding. The low three bits of an extended significand
 * hold the guard, round and sticky bits. a2 accumulates IEEE exceptions.
 * No floating-point register is modified. */
.macro ADD_TO_COUNTER
    ld      a1, 0(a1)
    ld      a3, 0(a0)
    li      a2, 0
    slli    a4, a3, 1                   # magnitude (without sign)
    srli    a4, a4, 1
    srli    a5, a4, 52                  # counter exponent
    li      t0, 2047
    beq     a5, t0, .Lpenalty_\@_special
    bnez    a1, .Lpenalty_\@_convert
    bnez    a4, .Lpenalty_\@_keep          # x + +0 preserves x, except -0
    li      a3, 0
    j       .Lpenalty_\@_keep

.Lpenalty_\@_special:
    slli    t0, a4, 12
    beqz    t0, .Lpenalty_\@_infinite      # signed infinity + finite
    srli    t0, t0, 63
    bnez    t0, .Lpenalty_\@_nan
    ori     a2, a2, 16                 # NV for signaling NaN
.Lpenalty_\@_nan:
    li      a3, 0x7ff8000000000000
.Lpenalty_\@_infinite:
    # Conversion must still record loss of precision independently.
    beqz    a1, .Lpenalty_\@_keep
    li      t6, 1
    j       .Lpenalty_\@_count

.Lpenalty_\@_convert:
    li      t6, 0
.Lpenalty_\@_count:
    # Normalize to bit 63. a6 holds the biased exponent.
    li      a6, 1086
.Lpenalty_\@_count_normalize:
    bltz    a1, .Lpenalty_\@_count_round
    slli    a1, a1, 1
    addi    a6, a6, -1
    j       .Lpenalty_\@_count_normalize
.Lpenalty_\@_count_round:
    srli    a7, a1, 11
    andi    t0, a1, 2047
    snez    t1, t0
    or      a2, a2, t1                 # NX for nonzero discarded bits
    andi    t1, a7, 1                  # add half minus one, plus retained parity
    addi    t0, t0, 1023
    add     t0, t0, t1
    srli    t0, t0, 11
    add     a7, a7, t0
    srli    t0, a7, 53
    beqz    t0, .Lpenalty_\@_count_ready
    srli    a7, a7, 1
    addi    a6, a6, 1
.Lpenalty_\@_count_ready:
    bnez    t6, .Lpenalty_\@_keep
    # a5/a6 are the counter/count exponents, t1/a7 their significands.
    srli    t2, a3, 63
    slli    t1, a4, 12
    srli    t1, t1, 12
    beqz    a5, .Lpenalty_\@_subnormal
    li      t0, 1
    slli    t0, t0, 52
    or      t1, t1, t0
    j       .Lpenalty_\@_order
.Lpenalty_\@_subnormal:
    li      a5, 1
.Lpenalty_\@_order:
    # Sort by absolute value, retaining the larger operand's sign.
    mv      t3, t2
    bgtu    a5, a6, .Lpenalty_\@_align
    bltu    a5, a6, .Lpenalty_\@_swap
    bgeu    t1, a7, .Lpenalty_\@_align
.Lpenalty_\@_swap:
    mv      t0, a5
    mv      a5, a6
    mv      a6, t0
    mv      t0, t1
    mv      t1, a7
    mv      a7, t0
    li      t3, 0
.Lpenalty_\@_align:
    slli    t1, t1, 3
    slli    a7, a7, 3
    sub     t0, a5, a6
    beqz    t0, .Lpenalty_\@_add_sub
    li      t4, 64
    bgeu    t0, t4, .Lpenalty_\@_far
    sub     t4, t4, t0
    sll     t4, a7, t4
    snez    t4, t4
    srl     a7, a7, t0
    or      a7, a7, t4
    j       .Lpenalty_\@_add_sub
.Lpenalty_\@_far:
    snez    a7, a7
.Lpenalty_\@_add_sub:
    bnez    t2, .Lpenalty_\@_subtract
    add     t1, t1, a7
    srli    t0, t1, 56
    beqz    t0, .Lpenalty_\@_round
    andi    t0, t1, 1
    srli    t1, t1, 1
    or      t1, t1, t0
    addi    a5, a5, 1
    j       .Lpenalty_\@_round
.Lpenalty_\@_subtract:
    sub     t1, t1, a7
    beqz    t1, .Lpenalty_\@_positive_zero
.Lpenalty_\@_sum_normalize:
    srli    t0, t1, 55
    bnez    t0, .Lpenalty_\@_round
    slli    t1, t1, 1
    addi    a5, a5, -1
    j       .Lpenalty_\@_sum_normalize
.Lpenalty_\@_positive_zero:
    li      a3, 0
    j       .Lpenalty_\@_keep

.Lpenalty_\@_round:
    andi    t0, t1, 7
    snez    t0, t0
    or      a2, a2, t0
    srli    t0, t1, 3
    andi    t0, t0, 1
    addi    t1, t1, 3
    add     t1, t1, t0
    srli    t1, t1, 3
    # Adding the leading bit advances the exponent, including a rounding carry.
    addi    a5, a5, -1
    slli    a5, a5, 52
    add     a3, a5, t1
    slli    t3, t3, 63
    or      a3, a3, t3
.Lpenalty_\@_keep:
    csrs    fflags, a2
    sd      a3, 0(a0)
    li      a0, 0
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
    .option push
    .option norvc
    ld      a2, 8(a1)
    ld      a3, (ST_CONFIG + LIBP2P_CFG_SCORING)(a0)
    beqz    a3, 5f
    ld      a3, ST_TOPIC_OFF(a0)
    li      a4, T_SIZE
    mul     a4, a2, a4
    add     a3, a4, a3
    add     a3, a0, a3
    ld      a4, T_USED(a3)
    beqz    a4, 5f
    ld      a4, T_FLAGS(a3)
    andi    a4, a4, TF_PARAMS
    bnez    a4, 6f
5:  li      a0, 0
    ret
6:  ld      a3, 0(a1)
    ld      a4, ST_TOPIC_COUNT(a0)
    mul     a3, a3, a4
    add     a2, a3, a2
    ld      a3, ST_PT_OFF(a0)
    li      a4, PT_SIZE
    mul     a4, a2, a4
    add     a3, a4, a3
    add     a0, a0, a3
    addi    a0, a0, PT_INVALID
    addi    a1, a1, 16
    .option pop
    ADD_TO_COUNTER
END_FUNCTION libp2p_score_invalid
.endm
.p2align 4
.space 16

/* libp2p_score_delivery(state, request) -> status.
 * Request contains three u64 words for the peer, topic and first-delivery
 * flag. The first and mesh counters have independent eligibility and caps. */
LOCAL_FUNCTION libp2p_score_delivery
    .option push
    .option norvc
    ld      a2, 8(a1)
    ld      a3, (ST_CONFIG + LIBP2P_CFG_SCORING)(a0)
    beqz    a3, 5f
    ld      a3, ST_TOPIC_OFF(a0)
    li      a4, T_SIZE
    mul     a4, a2, a4
    add     a3, a4, a3
    add     a3, a0, a3
    ld      a4, T_USED(a3)
    beqz    a4, 5f
    ld      a4, T_FLAGS(a3)
    andi    a4, a4, TF_PARAMS
    bnez    a4, 6f
5:  li      a0, 0
    ret
6:  mv      a6, a3
    ld      a3, 0(a1)
    ld      a4, ST_TOPIC_COUNT(a0)
    mul     a3, a3, a4
    add     a2, a3, a2
    ld      a3, ST_PT_OFF(a0)
    li      a4, PT_SIZE
    mul     a4, a2, a4
    add     a3, a4, a3
    add     a0, a0, a3
    ld      a2, 16(a1)
    ld      a3, PT_FLAGS(a0)
    andi    a3, a3, PTF_MESH
    addi    sp, sp, -64
    sd      ra, 0(sp)
    sd      a0, 8(sp)
    sd      a6, 16(sp)
    sd      a3, 24(sp)
    li      a4, 1
    sd      a4, 48(sp)
    beqz    a2, 2f
    addi    a0, a0, PT_FIRST
    ld      a3, (T_PARAMS + LIBP2P_TP_FIRST_CAP)(a6)
1:  sd      a0, 32(sp)
    sd      a3, 40(sp)
    addi    a1, sp, 48
    call    libp2p_behaviour_penalty
    ld      a0, 32(sp)
    ld      a3, 40(sp)
    ld      a4, 0(a0)
    # NaN if the unsigned magnitude exceeds infinity. The addition already
    # quieted the counter. Only a signaling cap can raise invalid here.
    li      a5, -1
    slli    a5, a5, 53
    slli    a6, a3, 1
    bltu    a5, a6, 3f
    slli    a6, a4, 1
    bltu    a5, a6, 2f
    # Reflect the low 63 bits for negatives to compare in signed order.
    srai    a5, a3, 63
    srli    a5, a5, 1
    xor     a5, a3, a5
    srai    a6, a4, 63
    srli    a6, a6, 1
    xor     a6, a4, a6
    bge     a5, a6, 2f
    sd      a3, 0(a0)
    j       2f
3:  slli    a5, a3, 12
    blt     a5, zero, 4f
    li      a2, 16
    csrs    fflags, a2
4:  li      a3, 4095
    slli    a3, a3, 51
    sd      a3, 0(a0)
2:  ld      a3, 24(sp)
    beqz    a3, 9f
    sd      zero, 24(sp)
    ld      a0, 8(sp)
    ld      a6, 16(sp)
    addi    a0, a0, PT_MESH_DEL
    ld      a3, (T_PARAMS + LIBP2P_TP_MESH_CAP)(a6)
    j       1b
9:  ld      ra, 0(sp)
    addi    sp, sp, 64
    li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_score_delivery

/* libp2p_score_valid(state, acceptance) -> status.
 * Same packed list as a rejection. Only the sender earns first credit.
 * Clear the first flag before scoring any recorded delivery. */
.macro EMIT_SCORE_VALID
LOCAL_FUNCTION libp2p_score_valid
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    addi    a2, a1, 22
    sd      a3, 48(sp)
    li      a5, 1
    sd      a5, 56(sp)
1:  beqz    a4, 9f
    lhu     a5, 0(a2)
    addi    a2, a2, 2
    addi    a4, a4, -1
    sd      a2, 24(sp)
    sd      a4, 32(sp)
    sd      a5, 40(sp)
    ld      a0, 8(sp)
    addi    a1, sp, 40
    call    libp2p_score_delivery
    ld      a2, 24(sp)
    ld      a4, 32(sp)
    sd      zero, 56(sp)
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_score_valid
.endm
.p2align 4
.space 48

/* libp2p_score_rejected(state, rejection) -> status.
 * The fixed request holds topic, delivery count, six padding bytes and
 * thirteen u16 slots, starting with the sender. Charge each slot in order. */
.macro EMIT_SCORE_REJECTED
LOCAL_FUNCTION libp2p_score_rejected
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    addi    a2, a1, 22
    sd      a3, 48(sp)
    li      a5, 1
    sd      a5, 56(sp)
1:  beqz    a4, 9f
    lhu     a5, 0(a2)
    addi    a2, a2, 2
    addi    a4, a4, -1
    sd      a2, 24(sp)
    sd      a4, 32(sp)
    sd      a5, 40(sp)
    ld      a0, 8(sp)
    addi    a1, sp, 40
    call    libp2p_score_invalid
    ld      a2, 24(sp)
    ld      a4, 32(sp)
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
    .option pop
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
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    ld      a3, 24(a1)
    add     a3, a0, a3
    ld      a4, SN_STATUS(a3)
    ld      a5, 0(a1)
    ld      a6, SN_TOPIC(a3)
    beqz    a4, 2f
    slli    a6, a6, 32
    srli    a6, a6, 32
    li      a7, SS_INVALID
    beq     a4, a7, 1f
    li      a7, SS_VALID
    bne     a4, a7, 9f
    li      a7, T_SIZE
    mul     a7, a6, a7
    ld      a4, ST_TOPIC_OFF(a0)
    add     a7, a7, a4
    add     a7, a0, a7
    ld      a7, (T_PARAMS + LIBP2P_TP_MESH_WINDOW_MS)(a7)
    ld      a4, 32(a1)
    ld      a3, SN_VALIDATED(a3)
    sub     a4, a4, a3
    bltu    a7, a4, 9f
    sd      a5, 40(sp)
    sd      a6, 48(sp)
    li      a4, 0
    sd      a4, 56(sp)
    addi    a1, sp, 40
    call    libp2p_score_delivery
    j       9f
1:  sd      a5, 40(sp)
    sd      a6, 48(sp)
    li      a4, 1
    sd      a4, 56(sp)
    addi    a1, sp, 40
    call    libp2p_score_invalid
    j       9f
2:  ld      a7, 16(a1)
    bnez    a7, 9f
    ld      a7, 8(a1)
    li      a4, LIBP2P_MAX_DELIVERERS
    bgeu    a7, a4, 9f
    slli    a7, a7, 1
    add     a7, a3, a7
    sb      a5, SN_PEERS(a7)
    srli    a5, a5, 8
    sb      a5, (SN_PEERS + 1)(a7)
    li      a4, 1
    slli    a4, a4, 32
    add     a6, a6, a4
    sd      a6, SN_TOPIC(a3)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_score_duplicate

/* libp2p_score_mesh_leave(cell, topic, now, scoring) -> status.
 * Binary64 with explicit integer significands and nearest-even rounding.
 * The two additions share the same block. t6 distinguishes the second pass.
 * Decay with a zero threshold computes the unmodified squared deficit. */
.macro EMIT_SCORE_MESH_LEAVE
.option push
.option norvc
LOCAL_FUNCTION libp2p_score_mesh_leave
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 40(sp)
    UNWIND_SAVE ra, 40
    UNWIND_END_PROLOGUE
    ld      t0, 0(a3)
    beqz    t0, .Lleave_done
    ld      t0, T_USED(a1)
    beqz    t0, .Lleave_done
    ld      t0, T_FLAGS(a1)
    andi    t0, t0, TF_PARAMS
    beqz    t0, .Lleave_done
    ld      t0, PT_FLAGS(a0)
    andi    t0, t0, PTF_MESH
    beqz    t0, .Lleave_done
    ld      t0, 0(a2)
    ld      t1, PT_GRAFT_TIME(a0)
    sub     t0, t0, t1
    ld      t1, (T_PARAMS + LIBP2P_TP_MESH_ACTIVATION_MS)(a1)
    bgeu    t1, t0, .Lleave_done

    ld      a4, PT_MESH_DEL(a0)
    ld      a3, (T_PARAMS + LIBP2P_TP_MESH_THRESHOLD)(a1)
    slli    t0, a4, 1
    slli    t1, a3, 1
    li      t2, 2047
    slli    t2, t2, 53
    bltu    t2, t0, .Lleave_unordered
    bltu    t2, t1, .Lleave_unordered
    or      t2, t0, t1
    beqz    t2, .Lleave_done
    xor     t3, a4, a3
    bltz    t3, .Lleave_signs
    bltz    a4, .Lleave_negative
    bgeu    a4, a3, .Lleave_done
    j       .Lleave_deficit
.Lleave_negative:
    bgeu    a3, a4, .Lleave_done
    j       .Lleave_deficit
.Lleave_signs:
    bgez    a4, .Lleave_done
.Lleave_deficit:
    sd      a0, 24(sp)
    li      t0, 1
    slli    t0, t0, 63
    xor     a4, a4, t0
    li      t6, 0

    /* a3 and a4 are the operands. Order by magnitude. */
.Lleave_sum:
    li      a2, 0
    slli    t0, a3, 1
    slli    t1, a4, 1
    bgeu    t0, t1, .Lleave_ordered
    mv      t0, a3
    mv      a3, a4
    mv      a4, t0
.Lleave_ordered:
    srli    t3, a3, 63
    xor     t2, a3, a4
    srli    t2, t2, 63
    slli    a5, a3, 1
    srli    a5, a5, 53
    slli    a6, a4, 1
    srli    a6, a6, 53
    slli    t1, a3, 12
    srli    t1, t1, 12
    slli    a7, a4, 12
    srli    a7, a7, 12
    li      t0, 2047
    beq     a5, t0, .Lleave_special
    li      t0, 1
    slli    t0, t0, 52
    beqz    a5, .Lleave_subnormal_hi
    or      t1, t1, t0
    j       .Lleave_unpack_lo
.Lleave_subnormal_hi:
    li      a5, 1
.Lleave_unpack_lo:
    beqz    a6, .Lleave_subnormal_lo
    or      a7, a7, t0
    j       .Lleave_align
.Lleave_subnormal_lo:
    li      a6, 1

    /* Three low bits retain guard, round and sticky information. */
.Lleave_align:
    slli    t1, t1, 3
    slli    a7, a7, 3
    sub     t0, a5, a6
    beqz    t0, .Lleave_combine
    li      t4, 64
    bgeu    t0, t4, .Lleave_far
    sub     t4, t4, t0
    sll     t4, a7, t4
    snez    t4, t4
    srl     a7, a7, t0
    or      a7, a7, t4
    j       .Lleave_combine
.Lleave_far:
    snez    a7, a7
.Lleave_combine:
    bnez    t2, .Lleave_subtract
    add     t1, t1, a7
    srli    t0, t1, 56
    beqz    t0, .Lleave_round
    andi    t0, t1, 1
    srli    t1, t1, 1
    or      t1, t1, t0
    addi    a5, a5, 1
    j       .Lleave_round
.Lleave_subtract:
    sub     t1, t1, a7
    beqz    t1, .Lleave_zero
    li      t4, 1
.Lleave_normalize:
    beq     a5, t4, .Lleave_round
    srli    t0, t1, 55
    bnez    t0, .Lleave_round
    slli    t1, t1, 1
    addi    a5, a5, -1
    j       .Lleave_normalize
.Lleave_zero:
    li      a3, 0
    j       .Lleave_accrue

.Lleave_round:
    andi    t0, t1, 7
    snez    a2, t0
    srli    t0, t1, 3
    andi    t0, t0, 1
    addi    t1, t1, 3
    add     t1, t1, t0
    srli    t1, t1, 3
    addi    a5, a5, -1
    slli    a5, a5, 52
    add     a3, a5, t1
    li      t0, 2047
    slli    t0, t0, 52
    bltu    a3, t0, .Lleave_pack
    mv      a3, t0
    li      a2, 5
.Lleave_pack:
    slli    t3, t3, 63
    or      a3, a3, t3
    j       .Lleave_accrue

.Lleave_special:
    /* A NaN sorts above infinity. Both signaling inputs raise NV. */
    bnez    t1, .Lleave_nan_hi
    bne     a6, t0, .Lleave_accrue
    beqz    t2, .Lleave_accrue
    li      a2, 16
    j       .Lleave_nan
.Lleave_nan_hi:
    srli    t4, t1, 51
    beqz    t4, .Lleave_signal
    bne     a6, t0, .Lleave_nan
    beqz    a7, .Lleave_nan
    srli    t4, a7, 51
    bnez    t4, .Lleave_nan
.Lleave_signal:
    li      a2, 16
.Lleave_nan:
    li      a3, 2047
    slli    a3, a3, 1
    ori     a3, a3, 1
    slli    a3, a3, 51
.Lleave_accrue:
    csrs    fflags, a2
    bnez    t6, .Lleave_commit
    sd      a3, 0(sp)
    sd      a3, 8(sp)
    sd      zero, 16(sp)
    mv      a0, sp
    addi    a1, sp, 8
    addi    a2, sp, 16
    call    libp2p_decay
    ld      a0, 24(sp)
    ld      a3, 0(sp)
    ld      a4, PT_MESH_FAIL(a0)
    li      t6, 1
    j       .Lleave_sum
.Lleave_commit:
    sd      a3, PT_MESH_FAIL(a0)
    j       .Lleave_done
.Lleave_unordered:
    li      a2, 16
    csrs    fflags, a2
.Lleave_done:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 40(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_score_mesh_leave
.option pop
.endm

.p2align 4
.space 176

/* libp2p_decay(counter, factor, threshold): update one binary64 counter. A leaf. */
LOCAL_FUNCTION libp2p_decay
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ld      t1, 0(a1)
    ld      a2, 0(a2)
    xor     a3, t0, t1
    srli    a3, a3, 63
    /* result sign */
    slli    a3, a3, 63
    slli    a4, t0, 1
    /* first biased exponent */
    srli    a4, a4, 53
    slli    a5, t1, 1
    /* second biased exponent */
    srli    a5, a5, 53
    slli    t0, t0, 12
    /* first fraction */
    srli    t0, t0, 12
    slli    t1, t1, 12
    /* second fraction */
    srli    t1, t1, 12
    li      a6, 2047
    /* accrued RISC-V exception bits */
    li      a7, 0
    beq     a4, a6, .Ldecay_special
    beq     a5, a6, .Ldecay_special
    li      a6, 1
    slli    t2, a6, 52
    bnez    a4, .Ldecay_normal_a
    mv      a4, a6
    j       .Ldecay_second
.Ldecay_normal_a:
    or      t0, t0, t2
.Ldecay_second:
    bnez    a5, .Ldecay_normal_b
    mv      a5, a6
    j       .Ldecay_multiply
.Ldecay_normal_b:
    or      t1, t1, t2
.Ldecay_multiply:
    beqz    t0, .Ldecay_signed_zero
    beqz    t1, .Ldecay_signed_zero
    add     t2, a4, a5
    addi    t2, t2, -1075
    /* power of the exact product */
    addi    t2, t2, -1075
    mulhu   t3, t0, t1
    /* The exact coefficient spans t3 and t0. */
    mul     t0, t0, t1
    mv      t4, t3
    li      t5, 64
    bnez    t3, .Ldecay_log2
    mv      t4, t0
    li      t5, 0
.Ldecay_log2:
    /* Binary search for the highest set bit in the nonzero half. */
    .irp    bit,32,16,8,4,2,1
    srli    t6, t4, \bit
    beqz    t6, 1f
    mv      t4, t6
    addi    t5, t5, \bit
1:
    .endr
    add     t5, t5, t2
    addi    t5, t5, -52
    li      t4, -1074
    bge     t5, t4, .Ldecay_quantum
    mv      t5, t4
.Ldecay_quantum:
    /* prospective biased exponent */
    addi    a4, t5, 1075
    /* right shift of exact coefficient */
    sub     t5, t5, t2
    beqz    t5, .Ldecay_encode
    li      t4, 64
    blt     t5, t4, .Ldecay_round_low
    beq     t5, t4, .Ldecay_round_64
    li      t6, 128
    bge     t5, t6, .Ldecay_tiny
    sub     t5, t5, t4
    sub     t6, t4, t5
    /* guard and sticky prefix in high half */
    sll     t1, t3, t6
    srli    t4, t1, 63
    slli    t1, t1, 1
    srli    t2, t1, 63
    li      t6, 1
    bne     t5, t6, 2f
    srli    t2, t0, 63
2:  or      t1, t1, t0
    srl     t0, t3, t5
    j       .Ldecay_round
.Ldecay_round_64:
    srli    t4, t0, 63
    slli    t1, t0, 1
    srli    t2, t1, 63
    mv      t0, t3
    j       .Ldecay_round
.Ldecay_round_low:
    sub     t6, t4, t5
    sll     t1, t0, t6
    srli    t4, t1, 63
    slli    t1, t1, 1
    srli    t2, t1, 63
    srl     t0, t0, t5
    sll     t3, t3, t6
    or      t0, t0, t3
.Ldecay_round:
    /* sticky below the guard bit */
    snez    t1, t1
    /* inexact */
    or      a7, t1, t4
    andi    t6, t0, 1
    or      t1, t1, t6
    /* ties to even */
    and     t1, t1, t4
    add     t0, t0, t1
    /* Tininess uses rounding to precision with an unbounded exponent.
     * A subnormal tie can carry to the minimum normal yet still be tiny.
     */
    li      t6, 1
    bne     a4, t6, .Ldecay_encode
    beqz    t1, .Ldecay_encode
    bnez    t2, .Ldecay_encode
    slli    t6, t6, 52
    bne     t0, t6, .Ldecay_encode
    ori     a7, a7, 2
    j       .Ldecay_encode
.Ldecay_tiny:
    /* a nonzero exact product rounded to zero */
    li      a7, 1
    li      t0, 0
.Ldecay_encode:
    srli    t1, t0, 52
    beqz    t1, .Ldecay_subnormal
    srli    t1, t1, 1
    add     a4, a4, t1
    srl     t0, t0, t1
    li      t1, 2047
    bge     a4, t1, .Ldecay_overflow
    slli    t0, t0, 12
    srli    t0, t0, 12
    slli    a4, a4, 52
    or      t0, t0, a4
    j       .Ldecay_sign
.Ldecay_subnormal:
    slli    t1, a7, 1
    /* underflow implies inexact here */
    or      a7, a7, t1
    j       .Ldecay_sign
.Ldecay_overflow:
    li      a7, 5
.Ldecay_infinity:
    li      t0, 2047
    slli    t0, t0, 52
    j       .Ldecay_sign
.Ldecay_signed_zero:
    li      t0, 0
.Ldecay_sign:
    or      t0, t0, a3
    j       .Ldecay_threshold
.Ldecay_special:
    beq     a4, a6, .Ldecay_special_a
    bnez    t1, .Ldecay_nan
    or      t0, t0, a4
    bnez    t0, .Ldecay_infinity
    j       .Ldecay_nan
.Ldecay_special_a:
    bnez    t0, .Ldecay_nan
    beq     a5, a6, .Ldecay_two_special
    or      t1, t1, a5
    bnez    t1, .Ldecay_infinity
    j       .Ldecay_nan
.Ldecay_two_special:
    beqz    t1, .Ldecay_infinity
.Ldecay_nan:
    /* FLT.D is signaling for every NaN, including a quiet product. */
    li      t0, 0x7ff8000000000000
    li      a7, 16
    j       .Ldecay_store
.Ldecay_threshold:
    slli    t1, a2, 1
    srli    t1, t1, 1
    li      t2, 0x7ff0000000000000
    bgtu    t1, t2, .Ldecay_unordered
    bltz    a2, .Ldecay_store
    slli    t2, t0, 1
    srli    t2, t2, 1
    /* equality retains the signed product */
    bgeu    t2, t1, .Ldecay_store
    li      t0, 0
    j       .Ldecay_store
.Ldecay_unordered:
    ori     a7, a7, 16
.Ldecay_store:
    csrs    fflags, a7
    sd      t0, 0(a0)
    li      a0, 0
    ret
END_FUNCTION libp2p_decay
.p2align 4
.space 256
