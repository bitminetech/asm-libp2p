/* Borrow list storage from this step. The transfer words are the peer
 * count, row stride in bytes, required flags, rejected flags, score floor
 * and current time. The first word receives the number of matches. */
.macro CANDIDATES slot
    stp     x1, x2, [sp, #(\slot + 16)]
    str     d0, [sp, #(\slot + 32)]
    ldr     x9, [x28, #SC_NOW]
    str     x9, [sp, #(\slot + 40)]
    ldr     x9, [x27, #ST_PEER_COUNT]
    ldr     x10, [x27, #ST_TOPIC_COUNT]
    lsl     x10, x10, #6
    stp     x9, x10, [sp, #\slot]
    TABLE   x1, ST_PT_OFF
    add     x1, x1, x0, lsl #6
    TABLE   x0, ST_PEER_OFF
    add     x2, sp, #\slot
    SCR     x3, SC_LIST
    bl      libp2p_candidates
    ldr     x0, [sp, #\slot]
.endm

/*
 * gossipsub of the ARM64 core (/meshsub/1.1.0 with StrictNoSign, the
 * IDONTWANT of /meshsub/1.2.0, the Extensions control message of
 * /meshsub/1.3.0 and the Partial Messages extension): topics, the seen
 * cache, the message cache, messages waiting for the application, IWANT
 * promises, RPCs in and out, and the events of the application. The
 * heartbeat and scores are in heartbeat.s and score.s. Included by
 * libp2p.s.
 */

/* ---------------------------------------------------------------- Tables */

/* Resolve a well-formed peer index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_peer_at
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x0, [x0, #ST_PEER_OFF]
    mov     x3, #P_SIZE
    madd    x0, x1, x3, x0
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_peer_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro PEER_AT slot
    str     x0, [sp, #\slot]
    str     x3, [sp, #(\slot + 16)]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_peer_at
    ldr     x0, [sp, #(\slot + 8)]
    ldr     x3, [sp, #(\slot + 16)]
    add     x0, x27, x0
.endm

/* Invert an existing peer's relative record offset.
 * 184 * 0x3a6f4de9c = 32 modulo 2^37; extract product bits 5 through 36. */
LOCAL_FUNCTION libp2p_peer_idx
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x0, [x0, #ST_PEER_OFF]
    sub     x0, x1, x0
    movz    x3, #0xde9c
    movk    x3, #0xa6f4, lsl #16
    movk    x3, #3, lsl #32
    mul     x0, x0, x3
    ubfx    x0, x0, #5, #32
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_peer_idx

/* Convert native addresses only in the caller, using two private aligned words. */
.macro PEER_IDX slot
    sub     x0, x0, x27
    str     x0, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_peer_idx
    ldr     x0, [sp, #(\slot + 8)]
.endm

/* Resolve a well-formed topic index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_topic_at
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x0, [x0, #ST_TOPIC_OFF]
    mov     x3, #T_SIZE
    madd    x0, x1, x3, x0
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_topic_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro TOPIC_AT slot
    str     x0, [sp, #\slot]
    str     x3, [sp, #(\slot + 16)]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_topic_at
    ldr     x0, [sp, #(\slot + 8)]
    ldr     x3, [sp, #(\slot + 16)]
    add     x0, x27, x0
.endm

.macro PARTIAL_PREDICATE callee, off
    str     x0, [sp, #\off]
    str     x1, [sp, #(\off + 8)]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 16)
    bl      \callee
    ldr     x0, [sp, #(\off + 16)]
.endm

.macro SENDS_PARTIAL off
    PARTIAL_PREDICATE libp2p_sends_partial, \off
.endm

/* Invert an existing topic's relative record offset.
 * 456 * 0x2e08fb824 = 32 modulo 2^37; extract product bits 5 through 36. */
LOCAL_FUNCTION libp2p_topic_idx
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    ldr     x0, [x0, #ST_TOPIC_OFF]
    sub     x0, x1, x0
    movz    x3, #0xb824
    movk    x3, #0xe08f, lsl #16
    movk    x3, #2, lsl #32
    mul     x0, x0, x3
    ubfx    x0, x0, #5, #32
    str     x0, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_topic_idx

/* Convert native addresses only in the caller, using two private aligned words. */
.macro TOPIC_IDX slot
    sub     x0, x0, x27
    str     x0, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_topic_idx
    ldr     x0, [sp, #(\slot + 8)]
.endm

/* Resolve the configured peer-by-topic slot to a state-relative byte offset. */
LOCAL_FUNCTION libp2p_pt
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #ST_TOPIC_COUNT]
    ldr     x4, [x1]
    ldr     x1, [x1, #8]
    madd    x1, x4, x3, x1
    ldr     x3, [x0, #ST_PT_OFF]
    add     x3, x3, x1, lsl #6
    str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_pt

/* Use private aligned words in the caller's fixed frame. */
.macro PEER_TOPIC_AT slot
    str     x0, [sp, #\slot]
    str     x1, [sp, #(\slot + 8)]
    str     x4, [sp, #(\slot + 24)]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 16)
    bl      libp2p_pt
    ldr     x0, [sp, #(\slot + 16)]
    ldr     x1, [sp, #(\slot + 8)]
    ldr     x4, [sp, #(\slot + 24)]
    add     x0, x27, x0
.endm

/* The caller established the raw slice length. Use the existing comparison
 * workspace until the hash returns, then reuse it for comparisons. */
.macro HASH_PACKED work
    str     x1, [sp, #\work]
    add     x2, sp, #(\work + 64)
    tst     x0, #7
    b.eq    9052f
    mov     x3, #0
9050:
    cmp     x3, x1
    b.hs    9051f
    ldrb    w4, [x0, x3]
    strb    w4, [x2, x3]
    add     x3, x3, #1
    b       9050b
9051:
    mov     x0, x2
9052:
    add     x1, sp, #\work
    add     x2, sp, #(\work + 8)
    bl      libp2p_hash
    ldr     x0, [sp, #(\work + 8)]
.endm

/* The entry base and byte field both have eight-byte alignment. */
.macro HASH_ENTRY base, count, bytes, result
    add     x1, \base, #\count
    add     x0, \base, #\bytes
    add     x2, sp, #\result
    bl      libp2p_hash
    ldr     x0, [sp, #\result]
.endm

/* libp2p_topic_find(state, key, index) -> status.
 * The key holds the byte count, cached hash and name. Inactive slots
 * have comparison width zero. Each live key includes its eight hash bytes. */
LOCAL_FUNCTION libp2p_topic_find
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
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_topic_find

/* Stage a possibly unaligned name in private storage, hash it, and
 * convert the returned table index to a transient slot pointer. */
.macro FIND_TOPIC work
    cmp     x1, #LIBP2P_MAX_TOPIC
    b.hi    9073f
    str     x1, [sp, #\work]
    add     x2, sp, #(\work + 16)
    mov     x3, #0
9070:
    cmp     x3, x1
    b.hs    9071f
    ldrb    w4, [x0, x3]
    strb    w4, [x2, x3]
    add     x3, x3, #1
    b       9070b
9071:
    mov     x0, x2
    add     x1, sp, #\work
    add     x2, x1, #8
    bl      libp2p_hash
    mov     x0, x27
    add     x1, sp, #\work
    add     x2, x1, #272
    bl      libp2p_topic_find
    ldr     x9, [sp, #(\work + 272)]
    cmn     x9, #1
    b.eq    9073f
    ldr     x10, [x27, #ST_TOPIC_OFF]
    add     x10, x27, x10
    mov     x11, #T_SIZE
    madd    x0, x9, x11, x10
    b       9074f
9073:
    mov     x0, #0
9074:
.endm

/* The input holds the length, hash, 256 name bytes and 168 zero bytes. */
LOCAL_FUNCTION libp2p_topic_get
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
    b.ne    7f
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
    str     xzr, [x3, #8]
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
END_FUNCTION libp2p_topic_get
.p2align 4
.space 320

.macro GET_TOPIC work
    cmp     x1, #LIBP2P_MAX_TOPIC
    b.hi    9073f
    add     x3, sp, #(\work + 16)
    mov     x4, #424
9069:
    sub     x4, x4, #8
    str     xzr, [x3, x4]
    cbnz    x4, 9069b
    str     x1, [sp, #\work]
    add     x2, sp, #(\work + 16)
    mov     x3, #0
9070:
    cmp     x3, x1
    b.hs    9071f
    ldrb    w4, [x0, x3]
    strb    w4, [x2, x3]
    add     x3, x3, #1
    b       9070b
9071:
    mov     x0, x2
    add     x1, sp, #\work
    add     x2, x1, #8
    bl      libp2p_hash
    mov     x0, x27
    add     x1, sp, #\work
    add     x2, x1, #440
    bl      libp2p_topic_get
    ldr     x9, [sp, #(\work + 440)]
    cmn     x9, #1
    b.eq    9073f
    ldr     x10, [x27, #ST_TOPIC_OFF]
    add     x10, x27, x10
    mov     x11, #T_SIZE
    madd    x0, x9, x11, x10
    b       9074f
9073:
    mov     x0, #0
9074:
.endm

/* Keep the reviewed relative calls to the table helpers in range at their pinned offsets. */
.p2align 4
.space 96

/* Clear used when all retaining topic fields are zero, then return status. */
LOCAL_FUNCTION libp2p_topic_tidy
    UNWIND_END_PROLOGUE
    ldr     x1, [x0, #T_FLAGS]
    ldr     x2, [x0, #T_PEERS]
    orr     x1, x1, x2
    ldr     x2, [x0, #T_MESH]
    orr     x1, x1, x2
    ldr     x2, [x0, #T_FANOUT]
    orr     x1, x1, x2
    cbnz    x1, 9f
    str     xzr, [x0, #T_USED]
9:
    mov     x0, #0
    ret
END_FUNCTION libp2p_topic_tidy

/* Read the readiness fields of a bounded peer slot and write one Boolean word. */
LOCAL_FUNCTION libp2p_gs_ready
    UNWIND_END_PROLOGUE
    ldr     w2, [x0, #P_STATE]
    cmp     w2, #PS_CONNECTED
    b.ne    8f
    ldr     x2, [x0, #P_FLAGS]
    tst     x2, #PF_GOSSIP
    b.eq    8f
    ldr     x2, [x0, #P_GS_OUT]
    cmn     x2, #1
    cset    x2, ne
    b       9f
8:  mov     x2, #0
9:  str     x2, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_gs_ready

/* ---------------------------------------------------------------- Hash indexes of message IDs */

/* libp2p_idx_find(state, request, result) -> status.
 * Probe from the FNV home until an ID matches or a slot is vacant.
 * The caller stages a bounded ID and the four cache geometry words. */
LOCAL_FUNCTION libp2p_idx_find
    UNWIND_END_PROLOGUE
    ldr     x4, [x1]
    add     x4, x0, x4
    ldr     x15, [x1, #8]
    ldr     x14, [x1, #16]
    add     x14, x0, x14
    ldr     x13, [x1, #24]
    ldr     x12, [x1, #32]
    ldr     x5, [x1, #40]
    add     x6, x1, #48
1:  add     x8, x4, x12, lsl #2
    ldr     w7, [x8]
    cbz     x7, 8f
    sub     x7, x7, #1
    madd    x3, x7, x13, x14
    ldr     x8, [x3]
    cmp     x8, x5
    b.ne    4f
    mov     x9, #0
2:  cmp     x9, x5
    b.eq    9f
    add     x10, x6, x9
    add     x11, x3, x9
    ldrb    w10, [x10]
    ldrb    w11, [x11, #8]
    cmp     x10, x11
    b.ne    4f
    add     x9, x9, #1
    b       2b
4:  add     x12, x12, #1
    cmp     x12, x15
    csel    x12, xzr, x12, eq
    b       1b
8:  mov     x7, #NONE
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_idx_find

/* libp2p_seen_find(state, request, offset) -> status.
 * Convert the first matching index to a state-relative offset. */
LOCAL_FUNCTION libp2p_seen_find
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x1, x2, [sp, #16]
    bl      libp2p_idx_find
    ldp     x1, x2, [sp, #16]
    ldr     x9, [x2]
    ldr     x10, [x1, #16]
    ldr     x11, [x1, #24]
    cmn     x9, #1
    madd    x9, x9, x11, x10
    csel    x9, xzr, x9, eq
    str     x9, [x2]
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_seen_find

/* libp2p_idx_add(index, request) -> status. The three u64 request words
 * are the slot count, full ID hash and zero-based entry number. */
LOCAL_FUNCTION libp2p_idx_add
    UNWIND_END_PROLOGUE
    ldr     x3, [x1, #8]
    ldr     x2, [x1, #16]
    ldr     x1, [x1]
    /* Reduce the hash one bit per round, avoiding variable-latency division. */
    mov     x4, #0
    mov     x5, #64
3:  lsr     x6, x3, #63
    add     x3, x3, x3
    add     x4, x6, x4, lsl #1
    subs    x6, x4, x1
    csel    x4, x6, x4, hs
    subs    x5, x5, #1
    b.ne    3b
    add     w2, w2, #1
1:  ldr     w5, [x0, x4, lsl #2]
    cbz     w5, 2f
    add     x4, x4, #1
    cmp     x4, x1
    csel    x4, xzr, x4, hs
    b       1b
2:  str     w2, [x0, x4, lsl #2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_idx_add

/* Shared code for index deletion. All operands use the core ABI. */
.macro IDX_DEL_BODY
    ldr     x3, [x1]
    ldr     x4, [x1, #8]
    ldr     x5, [x1, #16]
    mov     x6, x3                          /* no hole yet */
    mov     x8, x4
1:  madd    x9, x8, x5, x2
    ldr     x10, [x9]
    add     x9, x9, #8
    MOV64   x11, 0xCBF29CE484222325
    movz    x12, #0x1b3
    movk    x12, #0x100, lsl #32
2:  cbz     x10, 3f
    ldrb    w13, [x9]
    eor     x11, x11, x13
    mul     x11, x11, x12
    add     x9, x9, #1
    sub     x10, x10, #1
    b       2b
3:  mov     x9, #0
    mov     x10, #64
4:  lsr     x12, x11, #63
    add     x11, x11, x11
    add     x9, x12, x9, lsl #1
    subs    x12, x9, x3
    csel    x9, x12, x9, hs
    subs    x10, x10, #1
    b.ne    4b
    cmp     x6, x3
    b.ne    7f
    mov     x7, x9                          /* target home */
5:  ldr     w8, [x0, x7, lsl #2]
    cbz     x8, 10f
    sub     x8, x8, #1
    cmp     x6, x3
    b.ne    1b
    cmp     x8, x4
    b.ne    6f
    mov     x6, x7
6:  add     x7, x7, #1
    cmp     x7, x3
    csel    x7, xzr, x7, hs
    b       5b
7:  cmp     x6, x7                          /* home outside (hole, position] */
    b.hi    8f
    cmp     x9, x6
    b.ls    9f
    cmp     x9, x7
    b.hi    9f
    b       6b
8:  cmp     x9, x6
    b.hi    6b
    cmp     x9, x7
    b.ls    6b
9:  add     x8, x8, #1
    str     w8, [x0, x6, lsl #2]
    mov     x6, x7
    b       6b
10: cmp     x6, x3
    b.eq    11f
    str     wzr, [x0, x6, lsl #2]
11: mov     x0, #0
    ret
.endm

.macro EMIT_SEEN_DROP_TAIL
/* libp2p_seen_drop_tail(index, request, entries, used) -> status.
 * The caller supplies the oldest entry number. Deletion cannot fail. */
LOCAL_FUNCTION libp2p_seen_drop_tail
    UNWIND_END_PROLOGUE
    ldr     x4, [x3]
    cbnz    x4, 1f
    mov     x0, #0
    ret
1:  sub     x4, x4, #1
    str     x4, [x3]
    IDX_DEL_BODY
END_FUNCTION libp2p_seen_drop_tail
.endm

/* libp2p_idx_del(index, request, entries) -> status.
 * The request holds the slot count, entry number and stride. Probe
 * from the target home, then backshift through the first vacancy.
 * Compute each FNV home with the same 64 reduction rounds as idx_add. */
LOCAL_FUNCTION libp2p_idx_del
    UNWIND_END_PROLOGUE
    IDX_DEL_BODY
END_FUNCTION libp2p_idx_del

/* ---------------------------------------------------------------- Seen cache */

/* libp2p_seen_args(state, index_offset, slots, entries_offset, stride) -> status. */
LOCAL_FUNCTION libp2p_seen_args
    UNWIND_END_PROLOGUE
    ldr     x5, [x0, #ST_SEEN_INDEX_OFF]
    str     x5, [x1]
    ldr     x5, [x0, #ST_SEEN_COUNT]
    lsl     x5, x5, #1
    str     x5, [x2]
    ldr     x5, [x0, #ST_SEEN_OFF]
    str     x5, [x3]
    mov     x5, #SN_SIZE
    str     x5, [x4]
    mov     x0, #0
    ret
END_FUNCTION libp2p_seen_args

/* Keep the checked displacements past the relocated lookup. */
.p2align 4
.space 240

/* libp2p_seen_tail(state, entry_offset) -> status. Offset zero denotes an empty ring. */
LOCAL_FUNCTION libp2p_seen_tail
    UNWIND_END_PROLOGUE
    /* The signed displacement needs at most one capacity adjustment. */
    ldr     x2, [x0, #ST_SEEN_USED]
    ldr     x3, [x0, #ST_SEEN_HEAD]
    ldr     x4, [x0, #ST_SEEN_COUNT]
    sub     x3, x3, x2
    asr     x5, x3, #63
    and     x5, x5, x4
    add     x3, x3, x5
    ldr     x4, [x0, #ST_SEEN_OFF]
    mov     x5, #SN_SIZE
    madd    x3, x3, x5, x4
    neg     x2, x2
    and     x3, x3, x2, asr #63
    str     x3, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_seen_tail

/* libp2p_seen_add(state, request, entry) -> status.
 * The fixed request includes insertion and eviction descriptors and a
 * zero-padded ID. When full, the head is also the oldest occupied slot. */
LOCAL_FUNCTION libp2p_seen_add
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    ldr     x4, [x0, #ST_SEEN_USED]
    ldr     x5, [x0, #ST_SEEN_COUNT]
    cmp     x4, x5
    b.lo    1f
    add     x3, x0, #ST_SEEN_USED
    ldr     x2, [x0, #ST_SEEN_OFF]
    add     x2, x0, x2
    ldr     x4, [x1]
    add     x0, x0, x4
    add     x1, x1, #32
    bl      libp2p_seen_drop_tail
1:  ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x4, [x1]
    add     x0, x0, x4
    add     x1, x1, #8
    bl      libp2p_idx_add
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x2, [sp, #32]
    ldr     x3, [x1, #24]
    str     x3, [x2]
    ldr     x4, [x0, #ST_SEEN_OFF]
    mov     x5, #SN_SIZE
    madd    x4, x3, x5, x4
    add     x4, x0, x4
    ldr     x5, [x1, #56]
    str     x5, [x4, #0]
    ldr     x5, [x1, #64]
    str     x5, [x4, #8]
    ldr     x5, [x1, #72]
    str     x5, [x4, #16]
    ldr     x5, [x1, #80]
    str     x5, [x4, #24]
    ldr     x5, [x1, #88]
    str     x5, [x4, #32]
    ldr     x5, [x1, #96]
    str     x5, [x4, #40]
    ldr     x5, [x1, #104]
    str     x5, [x4, #48]
    ldr     x5, [x1, #112]
    str     x5, [x4, #64]
    str     xzr, [x4, #56]
    str     xzr, [x4, #72]
    str     xzr, [x4, #80]
    str     xzr, [x4, #88]
    ldr     x4, [x0, #ST_SEEN_COUNT]
    add     x3, x3, #1
    cmp     x3, x4
    b.lo    2f
    mov     x3, #0
2:  str     x3, [x0, #ST_SEEN_HEAD]
    ldr     x4, [x0, #ST_SEEN_USED]
    add     x4, x4, #1
    str     x4, [x0, #ST_SEEN_USED]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_seen_add
.p2align 4
.space 336

/* libp2p_seen_args_keep(layout, result): aligned two-word buffers.
   layout = {capacity, index offset}; result = {index offset, 2 * capacity}.
   Returns status zero. */
LOCAL_FUNCTION libp2p_seen_args_keep
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #8]
    ldr     x10, [x0]
    add     x10, x10, x10
    str     x9, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION libp2p_seen_args_keep

/* libp2p_seen_expire(index, request, entries, used) -> status.
 * Refresh the oldest row number for each eviction. The request contains
 * slots, target, stride, head, capacity, now and TTL, in that order. */
LOCAL_FUNCTION libp2p_seen_expire
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    str     x3, [sp, #40]
1:  ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x2, [sp, #32]
    ldr     x3, [sp, #40]
    ldr     x4, [x3]
    cbz     x4, 9f
    ldr     x5, [x1, #24]
    ldr     x6, [x1, #32]
    sub     x5, x5, x4
    asr     x7, x5, #63
    and     x7, x7, x6
    add     x5, x5, x7
    mov     x6, #SN_SIZE
    madd    x6, x5, x6, x2
    ldr     x6, [x6, #SN_TIME]
    ldr     x7, [x1, #48]
    add     x6, x6, x7
    ldr     x7, [x1, #40]
    cmp     x6, x7
    b.hi    9f
    str     x5, [x1, #8]
    bl      libp2p_seen_drop_tail
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_seen_expire

/* Retain the existing verified cache call displacements. */
.p2align 4
.space 64

/* ---------------------------------------------------------------- Message cache */

/* libp2p_mc_args(state, index_offset, slots, entries_offset, stride) -> status. */
LOCAL_FUNCTION libp2p_mc_args
    UNWIND_END_PROLOGUE
    ldr     x5, [x0, #ST_MC_INDEX_OFF]
    str     x5, [x1]
    ldr     x5, [x0, #ST_MC_COUNT]
    lsl     x5, x5, #1
    str     x5, [x2]
    ldr     x5, [x0, #ST_MC_OFF]
    str     x5, [x3]
    ldr     x5, [x0, #ST_MC_STRIDE]
    str     x5, [x4]
    mov     x0, #0
    ret
END_FUNCTION libp2p_mc_args

/* libp2p_mc_find(state, request, offset) -> status.
 * Convert the first matching index to a state-relative offset. */
LOCAL_FUNCTION libp2p_mc_find
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x1, x2, [sp, #16]
    bl      libp2p_idx_find
    ldp     x1, x2, [sp, #16]
    ldr     x9, [x2]
    ldr     x10, [x1, #16]
    ldr     x11, [x1, #24]
    cmn     x9, #1
    madd    x9, x9, x11, x10
    csel    x9, xzr, x9, eq
    str     x9, [x2]
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_find

/* Keep the checked distances to later cache helpers. */
.p2align 4
.space 144

/* libp2p_mc_tail(state, result): writes the oldest entry offset and index. */
LOCAL_FUNCTION libp2p_mc_tail
    UNWIND_END_PROLOGUE
    /* The signed displacement needs at most one capacity adjustment. */
    ldr     x2, [x0, #ST_MC_USED]
    ldr     x3, [x0, #ST_MC_HEAD]
    ldr     x4, [x0, #ST_MC_COUNT]
    sub     x3, x3, x2
    asr     x5, x3, #63
    and     x5, x5, x4
    add     x3, x3, x5
    ldr     x4, [x0, #ST_MC_OFF]
    ldr     x5, [x0, #ST_MC_STRIDE]
    madd    x4, x3, x5, x4
    neg     x2, x2
    asr     x2, x2, #63
    and     x4, x4, x2
    and     x3, x3, x2
    str     x4, [x1]
    str     x3, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION libp2p_mc_tail

/* libp2p_mc_drop_tail(state, request) -> status. The request holds the
 * payload offset, deletion triple (slots, victim, stride), and row offset. */
LOCAL_FUNCTION libp2p_mc_drop_tail
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #ST_MC_USED]
    cbnz    x2, 1f
    mov     x0, #0
    b       9f
1:  stp     x0, x1, [sp, #16]
    bl      libp2p_heap_free
    ldp     x0, x1, [sp, #16]
    ldr     x2, [x1, #32]
    add     x2, x0, x2
    str     xzr, [x2, #MC_USED]
    ldr     x2, [x0, #ST_MC_USED]
    sub     x2, x2, #1
    str     x2, [x0, #ST_MC_USED]
    ldr     x2, [x0, #ST_MC_OFF]
    add     x2, x0, x2
    ldr     x3, [x0, #ST_MC_INDEX_OFF]
    add     x0, x0, x3
    add     x1, x1, #8
    bl      libp2p_idx_del
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_drop_tail

/* The tail pair occupies words one and two until the caller packs the
 * deletion triple. Preserve its row offset in the last request word. */
.macro PACK_MC_DROP
    ldr     x9, [x0, #MC_DATA]
    str     x9, [sp, #96]
    ldr     x9, [sp, #104]
    str     x9, [sp, #128]
    ldr     x9, [x27, #ST_MC_COUNT]
    lsl     x9, x9, #1
    str     x9, [sp, #104]
    ldr     x9, [x27, #ST_MC_STRIDE]
    str     x9, [sp, #120]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_mc_drop_tail
.endm

.macro DROP_MC_TAIL
    mov     x0, x27
    add     x1, sp, #104
    bl      libp2p_mc_tail
    ldr     x0, [sp, #104]
    cbz     x0, 91f
    add     x0, x27, x0
    PACK_MC_DROP
91:
.endm

/* libp2p_mc_put(state, request) -> status. The request includes views for
 * index insertion at +8 and eviction at +32, followed by the new row. */
LOCAL_FUNCTION libp2p_mc_put
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x4, [x0, #ST_MC_USED]
    ldr     x5, [x0, #ST_MC_COUNT]
    cmp     x4, x5
    b.lo    1f
    add     x1, x1, #32
    bl      libp2p_mc_drop_tail
1:  ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x4, [x1]
    add     x0, x0, x4
    add     x1, x1, #8
    bl      libp2p_idx_add
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x3, [x1, #24]
    ldr     x4, [x1, #64]
    add     x4, x0, x4
    ldr     x5, [x1, #72]
    str     x5, [x4, #0]
    ldr     x5, [x1, #80]
    str     x5, [x4, #8]
    ldr     x5, [x1, #88]
    str     x5, [x4, #16]
    ldr     x5, [x1, #96]
    str     x5, [x4, #24]
    ldr     x5, [x1, #104]
    str     x5, [x4, #32]
    ldr     x5, [x1, #112]
    str     x5, [x4, #40]
    ldr     x5, [x1, #120]
    str     x5, [x4, #48]
    ldr     x5, [x1, #128]
    str     x5, [x4, #56]
    ldr     x5, [x1, #136]
    str     x5, [x4, #64]
    mov     x5, #1
    str     x5, [x4, #MC_USED]
    ldr     x5, [x1, #56]
    add     x5, x4, x5
    add     x4, x4, #MC_TX
3:  str     xzr, [x4]
    add     x4, x4, #8
    cmp     x4, x5
    b.ne    3b
    ldr     x4, [x0, #ST_MC_COUNT]
    add     x3, x3, #1
    cmp     x3, x4
    b.lo    2f
    mov     x3, #0
2:  str     x3, [x0, #ST_MC_HEAD]
    ldr     x4, [x0, #ST_MC_USED]
    add     x4, x4, #1
    str     x4, [x0, #ST_MC_USED]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_put

/* Preserve previously checked relative branches across the cache group. */
.p2align 4
.space 512

.macro EMIT_MC_SHIFT
/* libp2p_mc_shift(state) -> status. Drop each expired cache row in order.
 * The private request holds payload, slots, victim, stride and row offset. */
LOCAL_FUNCTION libp2p_mc_shift
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
1:  ldr     x0, [sp, #16]
    ldr     x4, [x0, #ST_MC_USED]
    cbz     x4, 9f
    ldr     x5, [x0, #ST_MC_HEAD]
    ldr     x6, [x0, #ST_MC_COUNT]
    sub     x5, x5, x4
    asr     x7, x5, #63
    and     x7, x7, x6
    add     x5, x5, x7
    ldr     x3, [x0, #ST_MC_STRIDE]
    ldr     x2, [x0, #ST_MC_OFF]
    madd    x2, x5, x3, x2
    add     x4, x0, x2
    ldr     x7, [x4, #MC_WINDOW]
    ldr     x1, [x0, #(ST_CONFIG + LIBP2P_CFG_MCACHE_LEN)]
    add     x7, x7, x1
    ldr     x1, [x0, #ST_HEARTBEATS]
    cmp     x7, x1
    b.hi    9f
    ldr     x7, [x4, #MC_DATA]
    add     x6, x6, x6
    str     x7, [sp, #24]
    str     x6, [sp, #32]
    str     x5, [sp, #40]
    str     x3, [sp, #48]
    str     x2, [sp, #56]
    add     x1, sp, #24
    bl      libp2p_mc_drop_tail
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_shift
.endm

/*
 * libp2p_mc_sent(entry, query, allowed) -> status.
 * Query holds the peer index and configured retransmission limit in two u64 words.
 * A leaf. Only the selected peer's two bits are incremented, up to the limit.
 */
LOCAL_FUNCTION libp2p_mc_sent
    UNWIND_END_PROLOGUE
    mov     x9, x2
    ldp     x1, x7, [x1]
    lsr     x2, x1, #5                      /* word */
    and     x3, x1, #31
    lsl     x3, x3, #1                      /* bit */
    add     x4, x0, #MC_TX
    ldr     x5, [x4, x2, lsl #3]
    lsr     x6, x5, x3
    and     x6, x6, #3
    cmp     x7, #3
    mov     x8, #3
    csel    x7, x7, x8, lo
    mov     x0, #0
    cmp     x6, x7
    b.hs    8f
    mov     x8, #1
    lsl     x8, x8, x3
    add     x5, x5, x8
    str     x5, [x4, x2, lsl #3]
    mov     x0, #1
8:  str     x0, [x9]
    mov     x0, #0
    ret
END_FUNCTION libp2p_mc_sent

/* ---------------------------------------------------------------- Messages waiting for the application */

/* libp2p_pend(state, handleIn, offsetOut) -> status. */
LOCAL_FUNCTION libp2p_pend
    SLOT_POINTER_BODY ST_PEND_OFF, ST_PEND_COUNT, PD_SIZE
END_FUNCTION libp2p_pend

/* libp2p_pend_free(state, request) -> status.
 * The request holds the slot's state offset. Detach
 * the slot before transferring its block to the infallible release helper. */
.macro EMIT_PEND_FREE
LOCAL_FUNCTION libp2p_pend_free
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x9, x0, x9
    ldr     x10, [x9, #PD_DATA]
    str     xzr, [x9, #PD_DATA]
    str     wzr, [x9, #PD_STATE]
    str     x10, [sp, #16]
    add     x1, sp, #16
    bl      libp2p_heap_free
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_pend_free
.endm
.p2align 4
.space 16

/* libp2p_pend_status(actions, request) -> status: MESSAGE_STATUS for the application. */
.macro EMIT_PEND_STATUS
LOCAL_FUNCTION libp2p_pend_status
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    mov     x5, #LIBP2P_ACT_STATUS_SIZE
    ldr     x6, [x1]
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    ldr     x2, [x1, #8]
    ldr     x1, [x1, #16]
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #LIBP2P_ACT_SIZE]
    str     x6, [x3, #LIBP2P_ACT_KIND]
    str     x2, [x3, #LIBP2P_ACT_HANDLE]
    str     x1, [x3, #LIBP2P_ACT_STATUS]
    mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_pend_status
.endm
.p2align 4
.space 144

/* ---------------------------------------------------------------- IWANT promises */

/* libp2p_promise_add(request, table) -> status. The request contains the
 * peer index, current time, ID length, 32 padded ID bytes and follow-up delay.
 * Leave a full table unchanged. Otherwise set the first free entry. */
LOCAL_FUNCTION libp2p_promise_add
    UNWIND_END_PROLOGUE
    mov     x3, #LIBP2P_PROMISES
    mov     x4, #NONE
1:  cmp     x3, xzr
    b.eq    9f
    ldr     x5, [x1]
    cmp     x5, x4
    b.eq    2f
    add     x1, x1, #PR_SIZE
    sub     x3, x3, #1
    b       1b
2:
    ldr     x5, [x0, #0]
    str     x5, [x1, #0]
    ldr     x5, [x0, #8]
    ldr     x6, [x0, #56]
    add     x5, x5, x6
    str     x5, [x1, #8]
    ldr     x5, [x0, #16]
    str     x5, [x1, #16]
    ldr     x5, [x0, #24]
    str     x5, [x1, #24]
    ldr     x5, [x0, #32]
    str     x5, [x1, #32]
    ldr     x5, [x0, #40]
    str     x5, [x1, #40]
    ldr     x5, [x0, #48]
    str     x5, [x1, #48]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_promise_add

/* libp2p_rpc_control(peer index, p, n): a ControlMessage: ihave (1), iwant (2), graft (3), prune (4), idontwant (5), extensions (6). */
.macro EMIT_RPC_CONTROL
LOCAL_FUNCTION libp2p_rpc_control
    ENTER   64
    mov     x19, x0
    mov     x20, x1
    add     x21, x1, x2
1:  mov     x0, x20
    mov     x1, x21
    PB_NEXT 96, x20
    cmp     x0, #1
    b.ne    9f
    mov     x20, x5
    cmp     x2, #2
    b.ne    1b
    mov     x0, x19
    mov     x9, x1
    mov     x1, x3
    mov     x2, x4
    cmp     x9, #1
    b.ne    2f
    bl      libp2p_ctl_ihave
    b       1b
2:  cmp     x9, #2
    b.ne    3f
    bl      libp2p_ctl_iwant
    b       1b
3:  cmp     x9, #3
    b.ne    4f
    bl      libp2p_ctl_graft
    b       1b
4:  cmp     x9, #4
    b.ne    5f
    and     x3, x1, #7
    and     x0, x1, #-8
    add     x1, sp, #96
    stp     x3, x2, [x1]
    ldr     x4, [x27, #ST_TOPIC_COUNT]
    CFG     x5, LIBP2P_CFG_PRUNE_BACKOFF_MS
    stp     x4, x5, [x1, #16]
    ldr     x5, [x28, #SC_NOW]
    CFG     x6, LIBP2P_CFG_SCORING
    stp     x5, x6, [x1, #32]
    TABLE   x2, ST_TOPIC_OFF
    TABLE   x3, ST_PT_OFF
    mul     x4, x19, x4
    add     x3, x3, x4, lsl #6
    bl      libp2p_ctl_prune
    b       1b
5:  cmp     x9, #5
    b.ne    6f
    mov     x23, x1
    mov     x24, x2
    PEER_AT 96
    mov     x22, x0
    mov     x0, x19
    DW_RING 96
    mov     x2, x0
    and     x0, x23, #-8
    and     x3, x23, #7
    add     x1, sp, #96
    stp     x3, x24, [x1]
    CFG     x3, LIBP2P_CFG_DONTWANT_SLOTS
    CFG     x4, LIBP2P_CFG_MAX_IDONTWANT_MESSAGES
    stp     x3, x4, [x1, #16]
    CFG     x3, LIBP2P_CFG_MAX_IDONTWANT_LENGTH
    ldr     x4, [x27, #ST_HEARTBEATS]
    stp     x3, x4, [x1, #32]
    ldr     x3, [x22, #P_DW_HEAD]
    ldr     x4, [x22, #P_DW_COUNT]
    stp     x3, x4, [x1, #48]
    bl      libp2p_ctl_idontwant
    ldp     x3, x4, [sp, #144]
    str     x3, [x22, #P_DW_HEAD]
    str     x4, [x22, #P_DW_COUNT]
    b       1b
6:  cmp     x9, #6
    b.ne    1b
    mov     x23, x1
    mov     x24, x2
    PEER_AT 96
    mov     x22, x0
    and     x0, x23, #-8
    and     x3, x23, #7
    add     x1, sp, #96
    stp     x3, x24, [x1]
    ldr     x4, [x22, #P_FLAGS]
    mov     x5, #1
    stp     x4, x5, [x1, #16]
    ldr     x4, [x22, #P_BEHAVIOUR]
    str     x4, [x1, #32]
    bl      libp2p_ctl_extensions
    ldr     x4, [sp, #112]
    ldr     x5, [sp, #128]
    str     x4, [x22, #P_FLAGS]
    str     x5, [x22, #P_BEHAVIOUR]
    b       1b
9:  LEAVE   64
END_FUNCTION libp2p_rpc_control
.endm

.p2align 4
.space 224

/* Keep the reviewed GossipInReady call displacements. */
.p2align 4
.space 64

/* libp2p_promise_keep(message, table) -> status.
 * Compare exactly the declared ID bytes, accumulating all differences.
 * Clear every matching peer field, leaving all other bytes intact. */
LOCAL_FUNCTION libp2p_promise_keep
    UNWIND_END_PROLOGUE
    mov     x3, #LIBP2P_PROMISES
    mov     x4, #NONE
    ldr     x2, [x0]
1:  cmp     x3, xzr
    b.eq    9f
    ldr     x5, [x1]
    cmp     x5, x4
    b.eq    5f
    ldr     x5, [x1, #PR_ID_LEN]
    cmp     x5, x2
    b.ne    5f
    mov     x6, #0
    mov     x7, #0
2:  cmp     x6, x2
    b.eq    4f
    add     x8, x0, x6
    add     x9, x1, x6
    ldrb    w8, [x8, #8]
    ldrb    w9, [x9, #PR_ID]
    eor     x8, x8, x9
    orr     x7, x7, x8
    add     x6, x6, #1
    b       2b
4:  cmp     x7, xzr
    b.ne    5f
    str     x4, [x1]
5:  add     x1, x1, #PR_SIZE
    sub     x3, x3, #1
    b       1b
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_promise_keep

/* Preserve reviewed call targets from GossipInReady. */
.p2align 4
.space 128

/** Clear the departed peer's promise records.
 * Arguments: writable aligned state; aligned read-only u64 peer index.
 * Return: status zero. Only matching PR_PEER fields are written.
 */
LOCAL_FUNCTION libp2p_promise_drop_peer
    UNWIND_END_PROLOGUE
    ldr     x5, [x1]
    ldr     x1, [x0, #ST_PROMISE_OFF]
    add     x1, x0, x1
    mov     x2, #LIBP2P_PROMISES
    mov     x3, #NONE
1:  cbz     x2, 9f
    ldr     x4, [x1, #PR_PEER]
    cmp     x4, x5
    b.ne    2f
    str     x3, [x1, #PR_PEER]
2:  add     x1, x1, #PR_SIZE
    sub     x2, x2, #1
    b       1b
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_promise_drop_peer

/* ---------------------------------------------------------------- IDONTWANT */

/* Pass the peer index and get a relative ring offset using two local words. */
.macro DW_RING slot
    str     x0, [sp, #\slot]
    mov     x0, x27
    add     x1, sp, #\slot
    add     x2, sp, #(\slot + 8)
    bl      libp2p_dw_ring
    ldr     x0, [sp, #(\slot + 8)]
    add     x0, x27, x0
.endm

/* libp2p_dw_ring(state, peerIndexIn, offsetOut) -> status. */
LOCAL_FUNCTION libp2p_dw_ring
    UNWIND_END_PROLOGUE
    ldr     x3, [x0, #(ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)]
    ldr     x4, [x1]
    mul     x1, x4, x3
    add     x1, x1, x1, lsl #1
    ldr     x3, [x0, #ST_DW_OFF]
    add     x3, x3, x1, lsl #4
    str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_dw_ring

/* libp2p_dontwant(state, id, request) -> status.
 * Replace the peer index in word 0 with membership. Word 1 holds ID length. */
LOCAL_FUNCTION libp2p_dontwant
    UNWIND_END_PROLOGUE
    ldr     x12, [x0, #(ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)]
    ldr     x4, [x2]
    mul     x4, x4, x12
    ldr     x3, [x0, #ST_DW_OFF]
    mov     x13, #DW_SIZE
    madd    x3, x4, x13, x3
    add     x3, x0, x3
    ldr     x5, [x2, #8]
    mov     x6, x1
    ldr     x14, [x0, #ST_HEARTBEATS]
    ldr     x15, [x0, #(ST_CONFIG + LIBP2P_CFG_DONTWANT_TTL)]
1:  cbz     x12, 8f
    ldr     x8, [x3, #DW_ID_LEN]
    cmp     x8, x5
    b.ne    4f
    ldr     x8, [x3, #DW_HB]
    sub     x8, x14, x8
    cmp     x8, x15
    b.hs    4f
    mov     x9, #0
2:  cmp     x9, x5
    b.eq    7f
    add     x10, x6, x9
    add     x11, x3, x9
    ldrb    w10, [x10]
    ldrb    w11, [x11, #DW_ID]
    cmp     x10, x11
    b.ne    4f
    add     x9, x9, #1
    b       2b
4:  add     x3, x3, #DW_SIZE
    sub     x12, x12, #1
    b       1b
8:  mov     x7, #0
    b       9f
7:  mov     x7, #1
9:  str     x7, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_dontwant

/* ---------------------------------------------------------------- RPCs out */

/* libp2p_gs_alloc(state, request) -> status. The request holds the
 * output chunk offset followed by the input byte count. */
.macro EMIT_GS_ALLOC
LOCAL_FUNCTION libp2p_gs_alloc
    UNWIND_END_PROLOGUE
    ALLOC_BODY 1
END_FUNCTION libp2p_gs_alloc
.endm
.p2align 4
.space 160

/* libp2p_gs_push(state, request) -> status. Consume the chunk once.
 * On a miss, the first request word is already HeapFree's argument. */
LOCAL_FUNCTION libp2p_gs_push
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x2, [x1, #8]
    add     x2, x0, x2
    ldr     x3, [x2]
    lsr     x3, x3, #32
    cmp     x3, #PS_CONNECTED
    b.ne    8f
    ldr     x3, [x2, #P_FLAGS]
    tst     x3, #PF_GOSSIP
    b.eq    8f
    ldr     x3, [x2, #P_GS_OUT]
    cmn     x3, #1
    b.eq    8f
    ldr     x4, [x0, #ST_STREAM_OFF]
    mov     x5, #S_SIZE
    madd    x4, x3, x5, x4
    add     x4, x0, x4
    ldr     x5, [x4, #S_Q_BYTES]
    ldr     x6, [x0, #(ST_CONFIG + LIBP2P_CFG_STREAM_QUEUE)]
    cmp     x5, x6
    b.hi    8f
    ldr     x6, [x1]
    add     x7, x0, x6
    ldr     x7, [x7, #(CH_LEN - HB_HEADER)]
    add     x5, x5, x7
    ldr     x8, [x4, #S_Q_TAIL]
    cmn     x8, #1
    b.eq    1f
    add     x8, x0, x8
    b       2f
1:  add     x8, x4, #S_Q_HEAD
2:  str     x6, [x8]
    str     x6, [x4, #S_Q_TAIL]
    str     x5, [x4, #S_Q_BYTES]
    mov     x2, #1
    str     x2, [x1, #8]
    mov     x0, #0
    b       9f
8:  str     xzr, [x1, #8]
    bl      libp2p_heap_free
9:
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_push

/* Convert the peer pointer to an offset and recover the queue flag. */
.macro PUSH_CHUNK
    sub     x0, x0, x27
    stp     x1, x0, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gs_push
    ldr     x0, [sp, #104]
.endm

/* Prepare the type-2 key and append the two counted prefixes. */
.macro PB_HEAD_CALL off
    lsl     x1, x1, #3
    add     x1, x1, #2
    PB_PAIR_CALL \off, libp2p_pb_head
.endm

/* libp2p_gs_rpc(state, request) -> status.
 * Input words 2 and 3 are the value size and protobuf field. Return the
 * chunk and value offsets in words 0 and 1 and the RPC size in word 4. */
.macro EMIT_GS_RPC
LOCAL_FUNCTION libp2p_gs_rpc
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x2, [x1, #16]
    add     x3, x2, #1
1:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 1b
    str     x3, [x1, #32]
    mov     x2, x3
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    str     x3, [x1, #8]
    bl      libp2p_gs_alloc
    ldr     x1, [sp, #24]
    ldr     x2, [x1]
    cbz     x2, 7f
    ldr     x3, [sp, #16]
    add     x2, x2, #24
    add     x2, x3, x2
    ldr     x4, [x1, #32]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #24]
    lsl     x4, x4, #3
    add     x4, x4, #2
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #16]
5:  cmp     x4, #128
    b.lo    6f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       5b
6:  strb    w4, [x2]
    add     x2, x2, #1
    sub     x2, x2, x3
7:  str     x2, [x1, #8]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_rpc
.endm

.p2align 4
.space 256
.macro RESERVE_RPC
    stp     x2, x3, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #96]
    ldr     x0, [sp, #104]
    cbz     x0, 9f
    add     x0, x27, x0
.endm

/* libp2p_gs_send_sub(state, request) -> status.
 * Words 0..4 are RPC workspace, 5..6 peer and topic offsets, 7 subscribe,
 * 8 requestsPartial and 9 supportsSendingPartial, each gated by subscribe. */
LOCAL_FUNCTION libp2p_gs_send_sub
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x2, [x1, #48]
    add     x2, x0, x2
    ldr     x2, [x2, #T_LEN]
    add     x3, x2, #1
1:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 1b
    ldr     x2, [x1, #64]
    add     x3, x3, x2
    add     x3, x3, x2
    ldr     x2, [x1, #72]
    add     x3, x3, x2
    add     x3, x3, x2
    ldr     x2, [x1, #56]
    add     x3, x3, #1
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    str     x3, [x1, #16]
    mov     x2, #1
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x3, [sp, #16]
    add     x2, x3, x2
    mov     x4, #8
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #56]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    mov     x4, #18
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x4, [x4, #T_LEN]
5:  cmp     x4, #128
    b.lo    6f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       5b
6:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x5, [x4, #T_LEN]
    add     x4, x4, #T_NAME
7:  cbz     x5, 8f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       7b
8:  ldr     x4, [x1, #64]
    cbz     x4, 10f
    mov     x5, #24
    strb    w5, [x2]
    add     x2, x2, #1
    strb    w4, [x2]
    add     x2, x2, #1
10: ldr     x4, [x1, #72]
    cbz     x4, 11f
    mov     x5, #32
    strb    w5, [x2]
    add     x2, x2, #1
    strb    w4, [x2]
    add     x2, x2, #1
11: mov     x0, x3
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_sub

/*
 * libp2p_gs_send_ext(state, request) -> status: with partial_messages on, an RPC whose control
 * holds our Extensions control message (field 6): partialMessages (field
 * 10) set.
 * request[5] is the peer offset. The first five words are RPC workspace.
 */
.macro EMIT_GS_SEND_EXT
LOCAL_FUNCTION libp2p_gs_send_ext
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x2, [x0, #(ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)]
    cbz     x2, 9f
    mov     x2, #4
    str     x2, [x1, #16]
    mov     x2, #3
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x0, [sp, #16]
    add     x2, x0, x2
    mov     x3, #0x32
    strb    w3, [x2]
    mov     x3, #2
    strb    w3, [x2, #1]
    mov     x3, #0x50
    strb    w3, [x2, #2]
    mov     x3, #1
    strb    w3, [x2, #3]
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_ext
.endm

/* libp2p_gs_send_partial(state, request, event) -> status.
 * Words 0..4 are RPC workspace and word 5 is the peer offset. Each
 * descriptor is a wire key, length and event offset. A zero key ends
 * the ordered topic, group, optional message and metadata descriptors. */
.macro EMIT_GS_SEND_PARTIAL
LOCAL_FUNCTION libp2p_gs_send_partial
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    mov     x3, #0
1:  ldr     x2, [x1, #48]
    cbz     x2, 12f
    ldr     x2, [x1, #56]
    add     x3, x3, x2
    add     x3, x3, #1
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    add     x1, x1, #24
    b       1b
12: ldr     x1, [sp, #24]
    str     x3, [x1, #16]
    mov     x2, #10
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x3, [sp, #16]
    add     x2, x3, x2
    ldr     x3, [sp, #32]
5:  ldr     x4, [x1, #48]
    cbz     x4, 8f
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #56]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #64]
    add     x4, x3, x4
    ldr     x5, [x1, #56]
10:  cbz     x5, 11f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       10b
11: add     x1, x1, #24
    b       5b
8:  ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_partial
.endm
.p2align 4
.space 176

/* libp2p_gs_send_msg(state, request) -> status.
 * Words 0..4 are RPC workspace, 5..6 peer and topic offsets, 7 data
 * length and 8 state-relative data offset. Word 1 receives acceptance. */
LOCAL_FUNCTION libp2p_gs_send_msg
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x2, [x1, #48]
    add     x2, x0, x2
    ldr     x2, [x2, #T_LEN]
    add     x3, x2, #1
1:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 1b
    ldr     x2, [x1, #56]
    add     x3, x3, x2
    add     x3, x3, #1
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    str     x3, [x1, #16]
    mov     x2, #2
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x3, [sp, #16]
    add     x2, x3, x2
    mov     x4, #18
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #56]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #64]
    add     x4, x3, x4
    ldr     x5, [x1, #56]
10:  cbz     x5, 11f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       10b
11: mov     x4, #34
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x4, [x4, #T_LEN]
5:  cmp     x4, #128
    b.lo    6f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       5b
6:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x5, [x4, #T_LEN]
    add     x4, x4, #T_NAME
7:  cbz     x5, 8f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       7b
8:  mov     x0, x3
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_msg
.p2align 4
.space 96


/* libp2p_gs_send_graft(state, request) -> status.
 * Words 5 and 6 hold peer and topic offsets. Word 7 saves the ControlGraft
 * length across the RPC allocation. Queueing consumes the filled chunk. */
LOCAL_FUNCTION libp2p_gs_send_graft
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x2, [x1, #48]
    add     x2, x0, x2
    ldr     x2, [x2, #T_LEN]
    add     x3, x2, #1
1:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 1b
    str     x3, [x1, #56]
    mov     x2, x3
    add     x3, x3, #1
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    str     x3, [x1, #16]
    mov     x2, #3
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x3, [sp, #16]
    add     x2, x3, x2
    mov     x4, #26
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #56]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    mov     x4, #10
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x4, [x4, #T_LEN]
5:  cmp     x4, #128
    b.lo    6f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       5b
6:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x5, [x4, #T_LEN]
    add     x4, x4, #T_NAME
7:  cbz     x5, 8f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       7b
8:  mov     x0, x3
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_graft
.p2align 4
.space 144

/* libp2p_gs_send_prune(state, request) -> status.
 * Words 5 and 6 hold peer and topic offsets. Word 7 saves the ControlPrune
 * length across the RPC allocation. Word 8 holds backoff seconds. */
LOCAL_FUNCTION libp2p_gs_send_prune
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    ldr     x2, [x1, #48]
    add     x2, x0, x2
    ldr     x2, [x2, #T_LEN]
    add     x3, x2, #1
1:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 1b
    ldr     x2, [x1, #64]
    add     x3, x3, #1
10:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 10b
    str     x3, [x1, #56]
    mov     x2, x3
    add     x3, x3, #1
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    str     x3, [x1, #16]
    mov     x2, #3
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x3, [sp, #16]
    add     x2, x3, x2
    mov     x4, #34
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #56]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    mov     x4, #10
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x4, [x4, #T_LEN]
5:  cmp     x4, #128
    b.lo    6f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       5b
6:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #48]
    add     x4, x3, x4
    ldr     x5, [x4, #T_LEN]
    add     x4, x4, #T_NAME
7:  cbz     x5, 8f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       7b
8:  mov     x4, #24
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #64]
11:  cmp     x4, #128
    b.lo    12f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       11b
12:  strb    w4, [x2]
    add     x2, x2, #1
    mov     x0, x3
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_prune
.p2align 4
.space 192

/* libp2p_gs_send_ids(state, request) returns status zero after an
 * IHAVE, IWANT or IDONTWANT send attempt. The control header names
 * the total encoded length of the following topic and ID fields.
 * A zero offset suppresses copying for the control header only. */
LOCAL_FUNCTION libp2p_gs_send_ids
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x0, [sp, #32]
    mov     x3, #0
    ldr     x2, [x1, #56]
    add     x3, x3, x2
    add     x3, x3, #1
2:  add     x3, x3, #1
    lsr     x2, x2, #7
    cbnz    x2, 2b
    str     x3, [x1, #16]
    mov     x2, #3
    str     x2, [x1, #24]
    bl      libp2p_gs_rpc
    ldr     x1, [sp, #24]
    ldr     x2, [x1, #8]
    cbz     x2, 9f
    ldr     x3, [sp, #16]
    add     x2, x3, x2
    ldr     x3, [sp, #32]
5:  ldr     x4, [x1, #48]
    cbz     x4, 8f
    strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #56]
3:  cmp     x4, #128
    b.lo    4f
    orr     x5, x4, #128
    strb    w5, [x2]
    add     x2, x2, #1
    lsr     x4, x4, #7
    b       3b
4:  strb    w4, [x2]
    add     x2, x2, #1
    ldr     x4, [x1, #64]
    cbz     x4, 11f
    add     x4, x3, x4
    ldr     x5, [x1, #56]
10:  cbz     x5, 11f
    ldrb    w6, [x4]
    strb    w6, [x2]
    add     x4, x4, #1
    add     x2, x2, #1
    sub     x5, x5, #1
    b       10b
11: add     x1, x1, #24
    b       5b
8:  ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x3, [x1, #40]
    str     x3, [x1, #8]
    bl      libp2p_gs_push
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_ids
.p2align 4
.space 336

/* Convert 1..8192 local pointer pairs to portable descriptors. The
 * inbound path borrows SC_LIST, leaving the current plaintext live.
 * The two top-level paths use the idle Noise staging area instead. */
.macro SEND_IDS kind, area
    sub     x0, x0, x27
.if \kind == 1
    mov     x8, x1
.endif
    SCR     x1, \area
    str     x0, [x1, #40]
    mov     x4, #(\kind * 8 + 2)
    str     x4, [x1, #48]
    str     xzr, [x1, #64]
    add     x5, x1, #72
.if \kind == 1
    mov     x4, #10
    ldr     x6, [x8, #T_LEN]
    add     x7, x8, #T_NAME
    sub     x7, x7, x27
    stp     x4, x6, [x5]
    str     x7, [x5, #16]
    add     x5, x5, #24
    add     x0, x6, #2
    cmp     x6, #128
    cinc    x0, x0, hs
    mov     x4, #18
.else
    mov     x0, #0
    mov     x4, #10
.endif
81: ldp     x7, x6, [x2], #16
    sub     x7, x7, x27
    stp     x4, x6, [x5]
    str     x7, [x5, #16]
    add     x5, x5, #24
    add     x0, x0, x6
    add     x0, x0, #2
    subs    x3, x3, #1
    b.ne    81b
    str     x0, [x1, #56]
    str     xzr, [x5]
    mov     x0, x27
    bl      libp2p_gs_send_ids
.endm


/* libp2p_gs_idontwant(state, request) -> status.
 * The request gives length, excluded peer offset, first subscription
 * offset, row stride and partial suppression mask, then a field list
 * at +48. Visit ready subscribed mesh peers in increasing index order. */
.macro EMIT_GS_IDONTWANT
LOCAL_FUNCTION libp2p_gs_idontwant
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    ldr     x5, [x0, #(ST_CONFIG + LIBP2P_CFG_IDONTWANT_THRESHOLD)]
    cbz     x5, 9f
    ldr     x6, [x1]
    cmp     x6, x5
    b.lo    9f
    ldr     x2, [x0, #ST_PEER_COUNT]
    ldr     x3, [x0, #ST_PEER_OFF]
    ldr     x4, [x1, #16]
1:  cbz     x2, 9f
    ldr     x5, [x1, #8]
    cmp     x3, x5
    b.eq    8f
    add     x6, x0, x3
    ldr     x5, [x6]
    lsr     x5, x5, #32
    cmp     x5, #1
    b.ne    8f
    ldr     x7, [x6, #P_FLAGS]
    mov     x8, #(PF_IDONTWANT + PF_GOSSIP)
    and     x5, x7, x8
    cmp     x5, #(PF_IDONTWANT + PF_GOSSIP)
    b.ne    8f
    ldr     x5, [x6, #P_GS_OUT]
    add     x5, x5, #1
    cbz     x5, 8f
    add     x6, x0, x4
    ldr     x6, [x6]
    and     x5, x6, #3
    cmp     x5, #3
    b.ne    8f
    lsr     x7, x7, #2
    and     x5, x6, x7
    ldr     x6, [x1, #32]
    and     x5, x5, x6
    cbnz    x5, 8f
    str     x2, [sp, #32]
    str     x3, [sp, #40]
    str     x4, [sp, #48]
    add     x1, x1, #48
    str     x3, [x1, #40]
    bl      libp2p_gs_send_ids
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x2, [sp, #32]
    ldr     x3, [sp, #40]
    ldr     x4, [sp, #48]
8:  ldr     x5, [x1, #24]
    add     x4, x4, x5
    add     x3, x3, #P_SIZE
    sub     x2, x2, #1
    b       1b
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_idontwant
.p2align 4
.space 272
.endm
.p2align 4
.space 432

.p2align 4
.space 64

.include "gossip_in.s"
.include "heartbeat.s"
.include "score.s"
