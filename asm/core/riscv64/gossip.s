/* Borrow list storage from this step. The transfer words are the peer
 * count, row stride in bytes, required flags, rejected flags, score floor
 * and current time. The first word receives the number of matches. */
.macro CANDIDATES slot
    sd      a1, (\slot + 16)(sp)
    sd      a2, (\slot + 24)(sp)
    fsd     fa0, (\slot + 32)(sp)
    ld      t0, SC_NOW(s10)
    sd      t0, (\slot + 40)(sp)
    ld      t0, ST_PEER_COUNT(s9)
    sd      t0, \slot(sp)
    ld      t0, ST_TOPIC_COUNT(s9)
    slli    t0, t0, 6
    sd      t0, (\slot + 8)(sp)
    TABLE   a1, ST_PT_OFF
    slli    a0, a0, 6
    add     a1, a1, a0
    TABLE   a0, ST_PEER_OFF
    addi    a2, sp, \slot
    SCR     a3, SC_LIST
    call    libp2p_candidates
    ld      a0, \slot(sp)
.endm

/*
 * gossipsub of the RISC-V core (/meshsub/1.1.0 with StrictNoSign, the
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
    ld      a1, 0(a1)
    ld      a0, ST_PEER_OFF(a0)
    li      a3, P_SIZE
    mul     a1, a1, a3
    add     a0, a0, a1
    sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_peer_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro PEER_AT slot
    sd      a0, \slot(sp)
    sd      a3, (\slot + 16)(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_peer_at
    ld      a0, (\slot + 8)(sp)
    ld      a3, (\slot + 16)(sp)
    add     a0, s9, a0
.endm

/* Invert an existing peer's relative record offset.
 * 184 * 0x3a6f4de9c = 32 modulo 2^37; extract product bits 5 through 36. */
LOCAL_FUNCTION libp2p_peer_idx
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a0, ST_PEER_OFF(a0)
    sub     a0, a1, a0
    li      a3, 0x3a6f4de9c
    mul     a0, a0, a3
    slli    a0, a0, 27
    srli    a0, a0, 32
    sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_peer_idx

/* Convert native addresses only in the caller, using two private aligned words. */
.macro PEER_IDX slot
    sub     a0, a0, s9
    sd      a0, \slot(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_peer_idx
    ld      a0, (\slot + 8)(sp)
.endm

/* Resolve a well-formed topic index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_topic_at
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a0, ST_TOPIC_OFF(a0)
    li      a3, T_SIZE
    mul     a1, a1, a3
    add     a0, a0, a1
    sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_topic_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro TOPIC_AT slot
    sd      a0, \slot(sp)
    sd      a3, (\slot + 16)(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_topic_at
    ld      a0, (\slot + 8)(sp)
    ld      a3, (\slot + 16)(sp)
    add     a0, s9, a0
.endm

.macro PARTIAL_PREDICATE callee, off
    sd      a0, \off(sp)
    sd      a1, (\off + 8)(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 16)
    call    \callee
    ld      a0, (\off + 16)(sp)
.endm

.macro SENDS_PARTIAL off
    PARTIAL_PREDICATE libp2p_sends_partial, \off
.endm

/* Invert an existing topic's relative record offset.
 * 456 * 0x2e08fb824 = 32 modulo 2^37; extract product bits 5 through 36. */
LOCAL_FUNCTION libp2p_topic_idx
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a0, ST_TOPIC_OFF(a0)
    sub     a0, a1, a0
    li      a3, 0x2e08fb824
    mul     a0, a0, a3
    slli    a0, a0, 27
    srli    a0, a0, 32
    sd      a0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_topic_idx

/* Convert native addresses only in the caller, using two private aligned words. */
.macro TOPIC_IDX slot
    sub     a0, a0, s9
    sd      a0, \slot(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_topic_idx
    ld      a0, (\slot + 8)(sp)
.endm

/* Resolve the configured peer-by-topic slot to a state-relative byte offset. */
LOCAL_FUNCTION libp2p_pt
    UNWIND_END_PROLOGUE
    ld      a3, ST_TOPIC_COUNT(a0)
    ld      a4, 0(a1)
    ld      a1, 8(a1)
    mul     a3, a4, a3
    add     a3, a3, a1
    slli    a3, a3, 6
    ld      a1, ST_PT_OFF(a0)
    add     a3, a3, a1
    sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_pt

/* Use private aligned words in the caller's fixed frame. */
.macro PEER_TOPIC_AT slot
    sd      a0, \slot(sp)
    sd      a1, (\slot + 8)(sp)
    sd      a4, (\slot + 24)(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 16)
    call    libp2p_pt
    ld      a0, (\slot + 16)(sp)
    ld      a1, (\slot + 8)(sp)
    ld      a4, (\slot + 24)(sp)
    add     a0, s9, a0
.endm

/* The caller established the raw slice length. Use the existing comparison
 * workspace until the hash returns, then reuse it for comparisons. */
.macro HASH_PACKED work
    sd      a1, \work(sp)
    addi    a2, sp, (\work + 64)
    andi    t0, a0, 7
    beqz    t0, 9052f
    li      t0, 0
9050:
    bgeu    t0, a1, 9051f
    add     t1, a0, t0
    lbu     t1, 0(t1)
    add     t2, a2, t0
    sb      t1, 0(t2)
    addi    t0, t0, 1
    j       9050b
9051:
    mv      a0, a2
9052:
    addi    a1, sp, \work
    addi    a2, sp, (\work + 8)
    call    libp2p_hash
    ld      a0, (\work + 8)(sp)
.endm

/* The entry base and byte field both have eight-byte alignment. */
.macro HASH_ENTRY base, count, bytes, result
    addi    a1, \base, \count
    addi    a0, \base, \bytes
    addi    a2, sp, \result
    call    libp2p_hash
    ld      a0, \result(sp)
.endm

/* libp2p_topic_find(state, key, index) -> status.
 * The key holds the byte count, cached hash and name. Inactive slots
 * have comparison width zero. Each live key includes its eight hash bytes. */
LOCAL_FUNCTION libp2p_topic_find
    UNWIND_END_PROLOGUE
    ld      a3, ST_TOPIC_OFF(a0)
    add     a3, a0, a3
    ld      a4, ST_TOPIC_COUNT(a0)
    ld      a5, 0(a1)
    addi    a5, a5, 8
    addi    a6, a1, 8
    li      a7, 0
1:  beq     a7, a4, 8f
    ld      t0, T_LEN(a3)
    ld      t1, T_USED(a3)
    addi    t0, t0, 8
    mul     t0, t0, t1
    bne     t0, a5, 3f
    li      t1, 0
2:  beq     t1, a5, 9f
    add     t2, a6, t1
    add     t3, a3, t1
    lbu     t2, 0(t2)
    lbu     t3, T_HASH(t3)
    bne     t2, t3, 3f
    addi    t1, t1, 1
    j       2b
3:  addi    a3, a3, T_SIZE
    addi    a7, a7, 1
    j       1b
8:  li      a7, NONE
9:  sd      a7, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_topic_find

/* Stage a possibly unaligned name in private storage, hash it, and
 * convert the returned table index to a transient slot pointer. */
.macro FIND_TOPIC work
    li      t0, LIBP2P_MAX_TOPIC
    bltu    t0, a1, 9073f
    sd      a1, \work(sp)
    addi    a2, sp, (\work + 16)
    li      t0, 0
9070:
    bgeu    t0, a1, 9071f
    add     t1, a0, t0
    lbu     t1, 0(t1)
    add     t2, a2, t0
    sb      t1, 0(t2)
    addi    t0, t0, 1
    j       9070b
9071:
    mv      a0, a2
    addi    a1, sp, \work
    addi    a2, a1, 8
    call    libp2p_hash
    mv      a0, s9
    addi    a1, sp, \work
    addi    a2, a1, 272
    call    libp2p_topic_find
    ld      t0, (\work + 272)(sp)
    li      t1, NONE
    beq     t0, t1, 9073f
    ld      t1, ST_TOPIC_OFF(s9)
    add     t1, s9, t1
    li      t2, T_SIZE
    mul     t0, t0, t2
    add     a0, t1, t0
    j       9074f
9073:
    li      a0, 0
9074:
.endm

/* The input holds the length, hash, 256 name bytes and 168 zero bytes. */
LOCAL_FUNCTION libp2p_topic_get
    UNWIND_END_PROLOGUE
    ld      a3, ST_TOPIC_OFF(a0)
    add     a3, a0, a3
    ld      a4, ST_TOPIC_COUNT(a0)
    ld      a5, 0(a1)
    addi    a5, a5, 8
    addi    a6, a1, 8
    li      a7, 0
1:  beq     a7, a4, 8f
    ld      t0, T_LEN(a3)
    ld      t1, T_USED(a3)
    addi    t0, t0, 8
    mul     t0, t0, t1
    bne     t0, a5, 3f
    li      t1, 0
2:  beq     t1, a5, 9f
    add     t2, a6, t1
    add     t3, a3, t1
    lbu     t2, 0(t2)
    lbu     t3, T_HASH(t3)
    bne     t2, t3, 3f
    addi    t1, t1, 1
    j       2b
3:  addi    a3, a3, T_SIZE
    addi    a7, a7, 1
    j       1b
8:  li      a7, NONE
    .option push
    .option norvc
9:  li      t0, NONE
    bne     a7, t0, 7f
    li      t0, T_SIZE
    mul     t0, a4, t0
    sub     a3, a3, t0
    li      a7, 0
4:  beq     a7, a4, 8f
    ld      t0, 0(a3)
    beqz    t0, 5f
    addi    a3, a3, T_SIZE
    addi    a7, a7, 1
    j       4b
8:  li      a7, NONE
    j       7f
5:  li      t0, 1
    sd      t0, 0(a3)
    sd      zero, 8(a3)
    addi    a3, a3, 16
    addi    a6, a6, -8
    li      t0, 0
    li      t1, 440
6:  add     t2, a6, t0
    ld      t2, 0(t2)
    add     t3, a3, t0
    sd      t2, 0(t3)
    addi    t0, t0, 8
    bne     t0, t1, 6b
7:  sd      a7, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_topic_get
.p2align 4
.space 192

.macro GET_TOPIC work
    li      t0, LIBP2P_MAX_TOPIC
    bltu    t0, a1, 9073f
    addi    t0, sp, (\work + 16)
    li      t1, 424
9069:
    sd      zero, 0(t0)
    addi    t0, t0, 8
    addi    t1, t1, -8
    bnez    t1, 9069b
    sd      a1, \work(sp)
    addi    a2, sp, (\work + 16)
    li      t0, 0
9070:
    bgeu    t0, a1, 9071f
    add     t1, a0, t0
    lbu     t1, 0(t1)
    add     t2, a2, t0
    sb      t1, 0(t2)
    addi    t0, t0, 1
    j       9070b
9071:
    mv      a0, a2
    addi    a1, sp, \work
    addi    a2, a1, 8
    call    libp2p_hash
    mv      a0, s9
    addi    a1, sp, \work
    addi    a2, a1, 440
    call    libp2p_topic_get
    ld      t0, (\work + 440)(sp)
    li      t1, NONE
    beq     t0, t1, 9073f
    ld      t1, ST_TOPIC_OFF(s9)
    add     t1, s9, t1
    li      t2, T_SIZE
    mul     t0, t0, t2
    add     a0, t1, t0
    j       9074f
9073:
    li      a0, 0
9074:
.endm

/* Keep the reviewed relative calls to the table helpers in range at their pinned offsets. */
.p2align 4
.space 96

/* Clear used when all retaining topic fields are zero, then return status. */
LOCAL_FUNCTION libp2p_topic_tidy
    UNWIND_END_PROLOGUE
    ld      a1, T_FLAGS(a0)
    ld      a2, T_PEERS(a0)
    or      a1, a1, a2
    ld      a2, T_MESH(a0)
    or      a1, a1, a2
    ld      a2, T_FANOUT(a0)
    or      a1, a1, a2
    bnez    a1, 9f
    sd      zero, T_USED(a0)
9:
    li      a0, 0
    ret
END_FUNCTION libp2p_topic_tidy

/* Read the readiness fields of a bounded peer slot and write one Boolean word. */
LOCAL_FUNCTION libp2p_gs_ready
    UNWIND_END_PROLOGUE
    lwu     a2, P_STATE(a0)
    li      a3, PS_CONNECTED
    bne     a2, a3, 8f
    ld      a2, P_FLAGS(a0)
    andi    a2, a2, PF_GOSSIP
    beqz    a2, 8f
    ld      a2, P_GS_OUT(a0)
    addi    a2, a2, 1
    snez    a2, a2
    j       9f
8:  li      a2, 0
9:  sd      a2, (a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_gs_ready

/* ---------------------------------------------------------------- Hash indexes of message IDs */

/* libp2p_idx_find(state, request, result) -> status.
 * Probe from the FNV home until an ID matches or a slot is vacant.
 * The caller stages a bounded ID and the four cache geometry words. */
LOCAL_FUNCTION libp2p_idx_find
    UNWIND_END_PROLOGUE
    ld      a4, 0(a1)
    add     a4, a4, a0
    ld      t6, 8(a1)
    ld      t5, 16(a1)
    add     t5, t5, a0
    ld      t4, 24(a1)
    ld      t3, 32(a1)
    ld      a5, 40(a1)
    addi    a6, a1, 48
1:  slli    t0, t3, 2
    add     t0, t0, a4
    lwu     a7, 0(t0)
    beqz    a7, 8f
    addi    a7, a7, -1
    mul     a3, a7, t4
    add     a3, a3, t5
    ld      t0, 0(a3)
    bne     t0, a5, 4f
    li      t1, 0
2:  beq     t1, a5, 9f
    add     t2, a6, t1
    add     a0, a3, t1
    lbu     t2, 0(t2)
    lbu     a0, 8(a0)
    bne     t2, a0, 4f
    addi    t1, t1, 1
    j       2b
4:  addi    t3, t3, 1
    sltu    t0, t3, t6
    mul     t3, t3, t0
    j       1b
8:  li      a7, NONE
9:  sd      a7, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_idx_find

/* libp2p_seen_find(state, request, offset) -> status.
 * Convert the first matching index to a state-relative offset. */
LOCAL_FUNCTION libp2p_seen_find
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    call    libp2p_idx_find
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      t0, 0(a2)
    ld      t1, 24(a1)
    mul     t1, t1, t0
    ld      t2, 16(a1)
    add     t1, t1, t2
    addi    t0, t0, 1
    snez    t0, t0
    mul     t1, t1, t0
    sd      t1, 0(a2)
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_seen_find

/* Preserve checked displacements across the cache helpers. */
.p2align 4
.space 16

/* libp2p_idx_add(index, request) -> status. The three u64 request words
 * are the slot count, full ID hash and zero-based entry number. */
LOCAL_FUNCTION libp2p_idx_add
    UNWIND_END_PROLOGUE
    ld      a3, 8(a1)
    ld      a2, 16(a1)
    ld      a1, 0(a1)
    /* Reduce the hash one bit per round, avoiding variable-latency division. */
    li      a4, 0
    li      a5, 64
3:  srli    a6, a3, 63
    add     a3, a3, a3
    add     a4, a4, a4
    add     a4, a4, a6
    sltu    a6, a4, a1
    addi    a6, a6, -1
    and     a6, a6, a1
    sub     a4, a4, a6
    addi    a5, a5, -1
    bnez    a5, 3b
    addi    a2, a2, 1
1:  slli    a6, a4, 2
    add     a6, a0, a6
    lwu     a5, 0(a6)
    beqz    a5, 2f
    addi    a4, a4, 1
    bltu    a4, a1, 1b
    li      a4, 0
    j       1b
2:  sw      a2, 0(a6)
    li      a0, 0
    ret
END_FUNCTION libp2p_idx_add

/* Shared code for index deletion. All operands use the core ABI. */
.macro IDX_DEL_BODY
    .option push
    .option norvc
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    ld      a5, 16(a1)
    mv      a6, a3                          # no hole yet
    mv      t0, a4
1:  mul     t1, t0, a5
    add     t1, t1, a2
    ld      t2, 0(t1)
    addi    t1, t1, 8
    li      t3, 0xCBF29CE484222325
    li      t4, 0x100000001B3
2:  beqz    t2, 3f
    lbu     t5, 0(t1)
    xor     t3, t3, t5
    mul     t3, t3, t4
    addi    t1, t1, 1
    addi    t2, t2, -1
    j       2b
3:  li      t1, 0
    li      t2, 64
4:  srli    t4, t3, 63
    add     t3, t3, t3
    add     t1, t1, t1
    add     t1, t1, t4
    sltu    t4, t1, a3
    addi    t4, t4, -1
    and     t4, t4, a3
    sub     t1, t1, t4
    addi    t2, t2, -1
    bnez    t2, 4b
    bne     a6, a3, 7f
    mv      a7, t1                          # target home
5:  slli    t2, a7, 2
    add     t2, a0, t2
    lwu     t0, 0(t2)
    beqz    t0, 10f
    addi    t0, t0, -1
    bne     a6, a3, 1b
    bne     t0, a4, 6f
    mv      a6, a7
6:  addi    a7, a7, 1
    bltu    a7, a3, 5b
    li      a7, 0
    j       5b
7:  bltu    a7, a6, 8f                      # home outside (hole, position]
    bgeu    a6, t1, 9f
    bltu    a7, t1, 9f
    j       6b
8:  bltu    a6, t1, 6b
    bgeu    a7, t1, 6b
9:  addi    t0, t0, 1
    slli    t2, a6, 2
    add     t2, a0, t2
    sw      t0, 0(t2)
    mv      a6, a7
    j       6b
10: beq     a6, a3, 11f
    slli    t2, a6, 2
    add     t2, a0, t2
    sw      zero, 0(t2)
11: li      a0, 0
    ret
    .option pop
.endm

.macro EMIT_SEEN_DROP_TAIL
/* libp2p_seen_drop_tail(index, request, entries, used) -> status.
 * The caller supplies the oldest entry number. Deletion cannot fail. */
LOCAL_FUNCTION libp2p_seen_drop_tail
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a3)
    bnez    t0, 1f
    li      a0, 0
    ret
1:  addi    t0, t0, -1
    sd      t0, 0(a3)
    IDX_DEL_BODY
    .option pop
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
    ld      a5, ST_SEEN_INDEX_OFF(a0)
    sd      a5, 0(a1)
    ld      a5, ST_SEEN_COUNT(a0)
    slli    a5, a5, 1
    sd      a5, 0(a2)
    ld      a5, ST_SEEN_OFF(a0)
    sd      a5, 0(a3)
    li      a5, SN_SIZE
    sd      a5, 0(a4)
    li      a0, 0
    ret
END_FUNCTION libp2p_seen_args

/* Keep the checked displacements past the relocated lookup. */
.p2align 4
.space 144

/* libp2p_seen_tail(state, entry_offset) -> status. Offset zero denotes an empty ring. */
LOCAL_FUNCTION libp2p_seen_tail
    UNWIND_END_PROLOGUE
    /* The signed displacement needs at most one capacity adjustment. */
    ld      a2, ST_SEEN_USED(a0)
    ld      a3, ST_SEEN_HEAD(a0)
    ld      a4, ST_SEEN_COUNT(a0)
    sub     a3, a3, a2
    srai    a5, a3, 63
    and     a5, a5, a4
    add     a3, a3, a5
    ld      a4, ST_SEEN_OFF(a0)
    li      a5, SN_SIZE
    mul     a3, a3, a5
    add     a3, a3, a4
    neg     a2, a2
    srai    a2, a2, 63
    and     a3, a3, a2
    sd      a3, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_seen_tail

/* libp2p_seen_add(state, request, entry) -> status.
 * The fixed request includes insertion and eviction descriptors and a
 * zero-padded ID. When full, the head is also the oldest occupied slot. */
LOCAL_FUNCTION libp2p_seen_add
    .option push
    .option norvc
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    ld      a4, ST_SEEN_USED(a0)
    ld      a5, ST_SEEN_COUNT(a0)
    bltu    a4, a5, 1f
    addi    a3, a0, ST_SEEN_USED
    ld      a2, ST_SEEN_OFF(a0)
    add     a2, a0, a2
    ld      a4, 0(a1)
    add     a0, a0, a4
    addi    a1, a1, 32
    call    libp2p_seen_drop_tail
1:  ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a4, 0(a1)
    add     a0, a0, a4
    addi    a1, a1, 8
    call    libp2p_idx_add
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a2, 24(sp)
    ld      a3, 24(a1)
    sd      a3, 0(a2)
    ld      a4, ST_SEEN_OFF(a0)
    li      a5, SN_SIZE
    mul     a5, a3, a5
    add     a4, a5, a4
    add     a4, a0, a4
    ld      a5, 56(a1)
    sd      a5, 0(a4)
    ld      a5, 64(a1)
    sd      a5, 8(a4)
    ld      a5, 72(a1)
    sd      a5, 16(a4)
    ld      a5, 80(a1)
    sd      a5, 24(a4)
    ld      a5, 88(a1)
    sd      a5, 32(a4)
    ld      a5, 96(a1)
    sd      a5, 40(a4)
    ld      a5, 104(a1)
    sd      a5, 48(a4)
    ld      a5, 112(a1)
    sd      a5, 64(a4)
    sd      zero, 56(a4)
    sd      zero, 72(a4)
    sd      zero, 80(a4)
    sd      zero, 88(a4)
    ld      a4, ST_SEEN_COUNT(a0)
    addi    a3, a3, 1
    bltu    a3, a4, 2f
    li      a3, 0
2:  sd      a3, ST_SEEN_HEAD(a0)
    ld      a4, ST_SEEN_USED(a0)
    addi    a4, a4, 1
    sd      a4, ST_SEEN_USED(a0)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_seen_add
.p2align 4
.space 160

/* libp2p_seen_args_keep(layout, result): aligned two-word buffers.
   layout = {capacity, index offset}; result = {index offset, 2 * capacity}.
   Returns status zero. */
LOCAL_FUNCTION libp2p_seen_args_keep
    UNWIND_END_PROLOGUE
    ld      t0, 8(a0)
    ld      t1, 0(a0)
    add     t1, t1, t1
    sd      t0, 0(a1)
    sd      t1, 8(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_seen_args_keep

/* libp2p_seen_expire(index, request, entries, used) -> status.
 * Refresh the oldest row number for each eviction. The request contains
 * slots, target, stride, head, capacity, now and TTL, in that order. */
LOCAL_FUNCTION libp2p_seen_expire
    .option push
    .option norvc
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    sd      a3, 32(sp)
1:  ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a2, 24(sp)
    ld      a3, 32(sp)
    ld      a4, 0(a3)
    beqz    a4, 9f
    ld      a5, 24(a1)
    ld      a6, 32(a1)
    sub     a5, a5, a4
    srai    a7, a5, 63
    and     a7, a7, a6
    add     a5, a5, a7
    li      a6, SN_SIZE
    mul     a6, a5, a6
    add     a6, a6, a2
    ld      a6, SN_TIME(a6)
    ld      a7, 48(a1)
    add     a6, a6, a7
    ld      a7, 40(a1)
    bltu    a7, a6, 9f
    sd      a5, 8(a1)
    call    libp2p_seen_drop_tail
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_seen_expire

/* Retain the existing verified cache call displacements. */
.p2align 4
.space 16

/* ---------------------------------------------------------------- Message cache */

/* libp2p_mc_args(state, index_offset, slots, entries_offset, stride) -> status. */
LOCAL_FUNCTION libp2p_mc_args
    UNWIND_END_PROLOGUE
    ld      a5, ST_MC_INDEX_OFF(a0)
    sd      a5, 0(a1)
    ld      a5, ST_MC_COUNT(a0)
    slli    a5, a5, 1
    sd      a5, 0(a2)
    ld      a5, ST_MC_OFF(a0)
    sd      a5, 0(a3)
    ld      a5, ST_MC_STRIDE(a0)
    sd      a5, 0(a4)
    li      a0, 0
    ret
END_FUNCTION libp2p_mc_args

/* libp2p_mc_find(state, request, offset) -> status.
 * Convert the first matching index to a state-relative offset. */
LOCAL_FUNCTION libp2p_mc_find
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    call    libp2p_idx_find
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      t0, 0(a2)
    ld      t1, 24(a1)
    mul     t1, t1, t0
    ld      t2, 16(a1)
    add     t1, t1, t2
    addi    t0, t0, 1
    snez    t0, t0
    mul     t1, t1, t0
    sd      t1, 0(a2)
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_find

/* Keep the checked distances to later cache helpers. */
.p2align 4
.space 96

/* libp2p_mc_tail(state, result): writes the oldest entry offset and index. */
LOCAL_FUNCTION libp2p_mc_tail
    UNWIND_END_PROLOGUE
    /* The signed displacement needs at most one capacity adjustment. */
    ld      a2, ST_MC_USED(a0)
    ld      a3, ST_MC_HEAD(a0)
    ld      a4, ST_MC_COUNT(a0)
    sub     a3, a3, a2
    srai    a5, a3, 63
    and     a5, a5, a4
    add     a3, a3, a5
    ld      a4, ST_MC_OFF(a0)
    ld      a5, ST_MC_STRIDE(a0)
    mul     a5, a3, a5
    add     a4, a4, a5
    neg     a2, a2
    srai    a2, a2, 63
    and     a4, a4, a2
    and     a3, a3, a2
    sd      a4, 0(a1)
    sd      a3, 8(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_mc_tail

/* libp2p_mc_drop_tail(state, request) -> status. The request holds the
 * payload offset, deletion triple (slots, victim, stride), and row offset. */
LOCAL_FUNCTION libp2p_mc_drop_tail
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    ld      t0, ST_MC_USED(a0)
    bnez    t0, 1f
    li      a0, 0
    j       9f
1:  sd      a0, 0(sp)
    sd      a1, 8(sp)
    call    libp2p_heap_free
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      t0, 32(a1)
    add     t0, a0, t0
    sd      zero, MC_USED(t0)
    ld      t0, ST_MC_USED(a0)
    addi    t0, t0, -1
    sd      t0, ST_MC_USED(a0)
    ld      a2, ST_MC_OFF(a0)
    add     a2, a0, a2
    ld      t0, ST_MC_INDEX_OFF(a0)
    add     a0, a0, t0
    addi    a1, a1, 8
    call    libp2p_idx_del
9:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_mc_drop_tail

/* The tail pair occupies words one and two until the caller packs the
 * deletion triple. Preserve its row offset in the last request word. */
.macro PACK_MC_DROP
    ld      t0, MC_DATA(a0)
    sd      t0, 112(sp)
    ld      t0, 120(sp)
    sd      t0, 144(sp)
    ld      t0, ST_MC_COUNT(s9)
    slli    t0, t0, 1
    sd      t0, 120(sp)
    ld      t0, ST_MC_STRIDE(s9)
    sd      t0, 136(sp)
    mv      a0, s9
    addi    a1, sp, 112
    call    libp2p_mc_drop_tail
.endm

.macro DROP_MC_TAIL
    mv      a0, s9
    addi    a1, sp, 120
    call    libp2p_mc_tail
    ld      a0, 120(sp)
    beqz    a0, 91f
    add     a0, s9, a0
    PACK_MC_DROP
91:
.endm

/* libp2p_mc_put(state, request) -> status. The request includes views for
 * index insertion at +8 and eviction at +32, followed by the new row. */
LOCAL_FUNCTION libp2p_mc_put
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a4, ST_MC_USED(a0)
    ld      a5, ST_MC_COUNT(a0)
    bltu    a4, a5, 1f
    addi    a1, a1, 32
    call    libp2p_mc_drop_tail
1:  ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a4, 0(a1)
    add     a0, a0, a4
    addi    a1, a1, 8
    call    libp2p_idx_add
    ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a3, 24(a1)
    ld      a4, 64(a1)
    add     a4, a0, a4
    ld      a5, 72(a1)
    sd      a5, 0(a4)
    ld      a5, 80(a1)
    sd      a5, 8(a4)
    ld      a5, 88(a1)
    sd      a5, 16(a4)
    ld      a5, 96(a1)
    sd      a5, 24(a4)
    ld      a5, 104(a1)
    sd      a5, 32(a4)
    ld      a5, 112(a1)
    sd      a5, 40(a4)
    ld      a5, 120(a1)
    sd      a5, 48(a4)
    ld      a5, 128(a1)
    sd      a5, 56(a4)
    ld      a5, 136(a1)
    sd      a5, 64(a4)
    li      a5, 1
    sd      a5, MC_USED(a4)
    ld      a5, 56(a1)
    add     a5, a4, a5
    addi    a4, a4, MC_TX
3:  sd      zero, 0(a4)
    addi    a4, a4, 8
    bne     a4, a5, 3b
    ld      a4, ST_MC_COUNT(a0)
    addi    a3, a3, 1
    bltu    a3, a4, 2f
    li      a3, 0
2:  sd      a3, ST_MC_HEAD(a0)
    ld      a4, ST_MC_USED(a0)
    addi    a4, a4, 1
    sd      a4, ST_MC_USED(a0)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_mc_put

/* Preserve previously checked relative branches across the cache group. */
.p2align 4
.space 272

.macro EMIT_MC_SHIFT
/* libp2p_mc_shift(state) -> status. Drop each expired cache row in order.
 * The private request holds payload, slots, victim, stride and row offset. */
LOCAL_FUNCTION libp2p_mc_shift
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
1:  ld      a0, 8(sp)
    ld      a4, ST_MC_USED(a0)
    beqz    a4, 9f
    ld      a5, ST_MC_HEAD(a0)
    ld      a6, ST_MC_COUNT(a0)
    sub     a5, a5, a4
    srai    a7, a5, 63
    and     a7, a7, a6
    add     a5, a5, a7
    ld      a3, ST_MC_STRIDE(a0)
    ld      a2, ST_MC_OFF(a0)
    mul     a4, a5, a3
    add     a2, a2, a4
    add     a4, a0, a2
    ld      a7, MC_WINDOW(a4)
    ld      a1, ST_CONFIG+LIBP2P_CFG_MCACHE_LEN(a0)
    add     a7, a7, a1
    ld      a1, ST_HEARTBEATS(a0)
    bltu    a1, a7, 9f
    ld      a7, MC_DATA(a4)
    add     a6, a6, a6
    sd      a7, 24(sp)
    sd      a6, 32(sp)
    sd      a5, 40(sp)
    sd      a3, 48(sp)
    sd      a2, 56(sp)
    addi    a1, sp, 24
    call    libp2p_mc_drop_tail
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
END_FUNCTION libp2p_mc_shift
.endm

/*
 * libp2p_mc_sent(entry, query, allowed) -> status.
 * Query holds the peer index and configured retransmission limit in two u64 words.
 * A leaf. Only the selected peer's two bits are incremented, up to the limit.
 */
LOCAL_FUNCTION libp2p_mc_sent
    UNWIND_END_PROLOGUE
    mv      t2, a2
    ld      a7, 8(a1)
    ld      a1, 0(a1)
    srli    a2, a1, 5                       # word
    andi    a3, a1, 31
    slli    a3, a3, 1                       # bit
    addi    a4, a0, MC_TX
    slli    a2, a2, 3
    add     a4, a4, a2
    ld      a5, 0(a4)
    srl     a6, a5, a3
    andi    a6, a6, 3
    li      t0, 3
    bltu    a7, t0, 1f
    mv      a7, t0
1:  li      a0, 0
    bgeu    a6, a7, 8f
    li      t0, 1
    sll     t0, t0, a3
    add     a5, a5, t0
    sd      a5, 0(a4)
    li      a0, 1
8:  sd      a0, 0(t2)
    li      a0, 0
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
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      t0, 0(a1)
    add     t0, a0, t0
    ld      t1, PD_DATA(t0)
    sd      zero, PD_DATA(t0)
    sw      zero, PD_STATE(t0)
    sd      t1, 8(sp)
    addi    a1, sp, 8
    call    libp2p_heap_free
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_pend_free
.endm
.p2align 4
.space 48

/* libp2p_pend_status(actions, request) -> status: MESSAGE_STATUS for the application. */
.macro EMIT_PEND_STATUS
LOCAL_FUNCTION libp2p_pend_status
    UNWIND_END_PROLOGUE
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    li      a5, LIBP2P_ACT_STATUS_SIZE
    ld      a6, 0(a1)
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    ld      a2, 8(a1)
    ld      a1, 16(a1)
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, LIBP2P_ACT_SIZE(a3)
    sd      a6, LIBP2P_ACT_KIND(a3)
    sd      a2, LIBP2P_ACT_HANDLE(a3)
    sd      a1, LIBP2P_ACT_STATUS(a3)
    li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_pend_status
.endm
.p2align 4
.space 128

/* ---------------------------------------------------------------- IWANT promises */

/* libp2p_promise_add(request, table) -> status. The request contains the
 * peer index, current time, ID length, 32 padded ID bytes and follow-up delay.
 * Leave a full table unchanged. Otherwise set the first free entry. */
LOCAL_FUNCTION libp2p_promise_add
    UNWIND_END_PROLOGUE
    li      a3, LIBP2P_PROMISES
    li      a4, NONE
1:  beq     a3, zero, 9f
    ld      a5, 0(a1)
    beq     a5, a4, 2f
    addi    a1, a1, PR_SIZE
    addi    a3, a3, -1
    j       1b
2:
    ld      a5, 0(a0)
    sd      a5, 0(a1)
    ld      a5, 8(a0)
    ld      a6, 56(a0)
    add     a5, a5, a6
    sd      a5, 8(a1)
    ld      a5, 16(a0)
    sd      a5, 16(a1)
    ld      a5, 24(a0)
    sd      a5, 24(a1)
    ld      a5, 32(a0)
    sd      a5, 32(a1)
    ld      a5, 40(a0)
    sd      a5, 40(a1)
    ld      a5, 48(a0)
    sd      a5, 48(a1)
9:  li      a0, 0
    ret
END_FUNCTION libp2p_promise_add

/* libp2p_rpc_control(peer index, p, n): a ControlMessage: ihave (1), iwant (2), graft (3), prune (4), idontwant (5), extensions (6). */
.macro EMIT_RPC_CONTROL
LOCAL_FUNCTION libp2p_rpc_control
    ENTER   64
    mv      s1, a0
    mv      s2, a1
    add     s3, a1, a2
1:  mv      a0, s2
    mv      a1, s3
    PB_NEXT 112, s2
    li      t0, 1
    bne     a0, t0, 9f
    mv      s2, a5
    li      t0, 2
    bne     a2, t0, 1b
    mv      a0, s1
    mv      t1, a1
    mv      a1, a3
    mv      a2, a4
    li      t0, 1
    bne     t1, t0, 2f
    call    libp2p_ctl_ihave
    j       1b
2:  li      t0, 2
    bne     t1, t0, 3f
    call    libp2p_ctl_iwant
    j       1b
3:  li      t0, 3
    bne     t1, t0, 4f
    call    libp2p_ctl_graft
    j       1b
4:  li      t0, 4
    bne     t1, t0, 5f
    andi    a3, a1, 7
    andi    a0, a1, -8
    addi    a1, sp, 112
    sd      a3, 0(a1)
    sd      a2, 8(a1)
    ld      a4, ST_TOPIC_COUNT(s9)
    sd      a4, 16(a1)
    CFG     a5, LIBP2P_CFG_PRUNE_BACKOFF_MS
    sd      a5, 24(a1)
    ld      a5, SC_NOW(s10)
    sd      a5, 32(a1)
    CFG     a5, LIBP2P_CFG_SCORING
    sd      a5, 40(a1)
    TABLE   a2, ST_TOPIC_OFF
    TABLE   a3, ST_PT_OFF
    mul     a4, s1, a4
    slli    a4, a4, 6
    add     a3, a3, a4
    call    libp2p_ctl_prune
    j       1b
5:  li      t0, 5
    bne     t1, t0, 6f
    mv      s5, a1
    mv      s6, a2
    PEER_AT 112
    mv      s4, a0
    mv      a0, s1
    DW_RING 112
    mv      a2, a0
    andi    a0, s5, -8
    andi    t0, s5, 7
    sd      t0, 112(sp)
    sd      s6, 120(sp)
    CFG     t0, LIBP2P_CFG_DONTWANT_SLOTS
    sd      t0, 128(sp)
    CFG     t0, LIBP2P_CFG_MAX_IDONTWANT_MESSAGES
    sd      t0, 136(sp)
    CFG     t0, LIBP2P_CFG_MAX_IDONTWANT_LENGTH
    sd      t0, 144(sp)
    ld      t0, ST_HEARTBEATS(s9)
    sd      t0, 152(sp)
    ld      t0, P_DW_HEAD(s4)
    sd      t0, 160(sp)
    ld      t0, P_DW_COUNT(s4)
    sd      t0, 168(sp)
    addi    a1, sp, 112
    call    libp2p_ctl_idontwant
    ld      t0, 160(sp)
    ld      t1, 168(sp)
    sd      t0, P_DW_HEAD(s4)
    sd      t1, P_DW_COUNT(s4)
    j       1b
6:  li      t0, 6
    bne     t1, t0, 1b
    mv      s5, a1
    mv      s6, a2
    PEER_AT 112
    mv      s4, a0
    andi    a0, s5, -8
    andi    t0, s5, 7
    sd      t0, 112(sp)
    sd      s6, 120(sp)
    ld      t0, P_FLAGS(s4)
    sd      t0, 128(sp)
    li      t0, 1
    sd      t0, 136(sp)
    ld      t0, P_BEHAVIOUR(s4)
    sd      t0, 144(sp)
    addi    a1, sp, 112
    call    libp2p_ctl_extensions
    ld      t0, 128(sp)
    sd      t0, P_FLAGS(s4)
    ld      t0, 144(sp)
    sd      t0, P_BEHAVIOUR(s4)
    j       1b
9:  LEAVE   64
END_FUNCTION libp2p_rpc_control
.endm

.p2align 4
.space 176

/* Keep the reviewed GossipInReady call displacements. */
.p2align 4
.space 32

/* libp2p_promise_keep(message, table) -> status.
 * Compare exactly the declared ID bytes, accumulating all differences.
 * Clear every matching peer field, leaving all other bytes intact. */
LOCAL_FUNCTION libp2p_promise_keep
    UNWIND_END_PROLOGUE
    li      a3, LIBP2P_PROMISES
    li      a4, NONE
    ld      a2, 0(a0)
1:  beq     a3, zero, 9f
    ld      a5, 0(a1)
    beq     a5, a4, 5f
    ld      a5, PR_ID_LEN(a1)
    bne     a5, a2, 5f
    li      a5, 0
    li      a6, 0
2:  beq     a5, a2, 4f
    add     a7, a0, a5
    add     t0, a1, a5
    lbu     a7, 8(a7)
    lbu     t0, PR_ID(t0)
    xor     a7, a7, t0
    or      a6, a6, a7
    addi    a5, a5, 1
    j       2b
4:  bne     a6, zero, 5f
    sd      a4, 0(a1)
5:  addi    a1, a1, PR_SIZE
    addi    a3, a3, -1
    j       1b
9:  li      a0, 0
    ret
END_FUNCTION libp2p_promise_keep

/* Preserve reviewed call targets from GossipInReady. */
.p2align 4
.space 144

/** Clear the departed peer's promise records.
 * Arguments: writable aligned state; aligned read-only u64 peer index.
 * Return: status zero. Only matching PR_PEER fields are written.
 */
LOCAL_FUNCTION libp2p_promise_drop_peer
    UNWIND_END_PROLOGUE
    ld      a5, 0(a1)
    ld      a1, ST_PROMISE_OFF(a0)
    add     a1, a0, a1
    # The fixed nonempty table permits a countdown ending in status zero.
    li      a0, LIBP2P_PROMISES
    li      a3, NONE
1:  ld      a4, PR_PEER(a1)
    bne     a4, a5, 2f
    sd      a3, PR_PEER(a1)
2:  addi    a1, a1, PR_SIZE
    addi    a0, a0, -1
    bnez    a0, 1b
    ret
END_FUNCTION libp2p_promise_drop_peer

/* ---------------------------------------------------------------- IDONTWANT */

/* Pass the peer index and get a relative ring offset using two local words. */
.macro DW_RING slot
    sd      a0, \slot(sp)
    mv      a0, s9
    addi    a1, sp, \slot
    addi    a2, sp, (\slot + 8)
    call    libp2p_dw_ring
    ld      a0, (\slot + 8)(sp)
    add     a0, s9, a0
.endm

/* libp2p_dw_ring(state, peerIndexIn, offsetOut) -> status. */
LOCAL_FUNCTION libp2p_dw_ring
    UNWIND_END_PROLOGUE
    ld      a3, (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(a0)
    ld      a4, 0(a1)
    li      a1, 3
    mul     a3, a4, a3
    mul     a3, a3, a1
    slli    a3, a3, 4
    ld      a1, ST_DW_OFF(a0)
    add     a3, a3, a1
    sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_dw_ring

/* libp2p_dontwant(state, id, request) -> status.
 * Replace the peer index in word 0 with membership. Word 1 holds ID length. */
LOCAL_FUNCTION libp2p_dontwant
    UNWIND_END_PROLOGUE
    ld      t3, (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(a0)
    ld      a4, 0(a2)
    mul     a4, a4, t3
    ld      a3, ST_DW_OFF(a0)
    li      t4, DW_SIZE
    mul     a4, a4, t4
    add     a3, a3, a4
    add     a3, a3, a0
    ld      a5, 8(a2)
    mv      a6, a1
    ld      t5, ST_HEARTBEATS(a0)
    ld      t6, (ST_CONFIG + LIBP2P_CFG_DONTWANT_TTL)(a0)
1:  beqz    t3, 8f
    ld      t0, DW_ID_LEN(a3)
    bne     t0, a5, 4f
    ld      t0, DW_HB(a3)
    sub     t0, t5, t0
    bgeu    t0, t6, 4f
    li      t1, 0
2:  beq     t1, a5, 7f
    add     t2, a6, t1
    add     a0, a3, t1
    lbu     t2, 0(t2)
    lbu     a0, DW_ID(a0)
    bne     t2, a0, 4f
    addi    t1, t1, 1
    j       2b
4:  addi    a3, a3, DW_SIZE
    addi    t3, t3, -1
    j       1b
8:  li      a7, 0
    j       9f
7:  li      a7, 1
9:  sd      a7, 0(a2)
    li      a0, 0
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
.space 128

/* libp2p_gs_push(state, request) -> status. Consume the chunk once.
 * On a miss, the first request word is already HeapFree's argument. */
LOCAL_FUNCTION libp2p_gs_push
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    ld      t0, 8(a1)
    add     t0, a0, t0
    ld      t1, 0(t0)
    srli    t1, t1, 32
    li      t2, PS_CONNECTED
    bne     t1, t2, 8f
    ld      t1, P_FLAGS(t0)
    andi    t1, t1, PF_GOSSIP
    beqz    t1, 8f
    ld      t1, P_GS_OUT(t0)
    li      t2, NONE
    beq     t1, t2, 8f
    ld      t3, ST_STREAM_OFF(a0)
    li      t4, S_SIZE
    mul     t1, t1, t4
    add     t3, t3, t1
    add     t3, a0, t3
    ld      t4, S_Q_BYTES(t3)
    ld      t5, (ST_CONFIG + LIBP2P_CFG_STREAM_QUEUE)(a0)
    bltu    t5, t4, 8f
    ld      t5, 0(a1)
    add     t6, a0, t5
    ld      t6, (CH_LEN - HB_HEADER)(t6)
    add     t4, t4, t6
    ld      t0, S_Q_TAIL(t3)
    beq     t0, t2, 1f
    add     t0, a0, t0
    j       2f
1:  addi    t0, t3, S_Q_HEAD
2:  sd      t5, 0(t0)
    sd      t5, S_Q_TAIL(t3)
    sd      t4, S_Q_BYTES(t3)
    li      t0, 1
    sd      t0, 8(a1)
    li      a0, 0
    j       9f
8:  sd      zero, 8(a1)
    call    libp2p_heap_free
9:
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_push

/* Convert the peer pointer to an offset and recover the queue flag. */
.macro PUSH_CHUNK
    sub     a0, a0, s9
    sd      a1, 112(sp)
    sd      a0, 120(sp)
    mv      a0, s9
    addi    a1, sp, 112
    call    libp2p_gs_push
    ld      a0, 120(sp)
.endm

/* Prepare the type-2 key and append the two counted prefixes. */
.macro PB_HEAD_CALL off
    slli    a1, a1, 3
    addi    a1, a1, 2
    PB_PAIR_CALL \off, libp2p_pb_head
.endm

/* libp2p_gs_rpc(state, request) -> status.
 * Input words 2 and 3 are the value size and protobuf field. Return the
 * chunk and value offsets in words 0 and 1 and the RPC size in word 4. */
.macro EMIT_GS_RPC
LOCAL_FUNCTION libp2p_gs_rpc
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, 16(a1)
    addi    a3, a2, 1
1:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 1b
    sd      a3, 32(a1)
    mv      a2, a3
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    sd      a3, 8(a1)
    call    libp2p_gs_alloc
    ld      a1, 16(sp)
    ld      a2, 0(a1)
    beqz    a2, 7f
    ld      a3, 8(sp)
    addi    a2, a2, 24
    add     a2, a3, a2
    ld      a4, 32(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 24(a1)
    slli    a4, a4, 3
    addi    a4, a4, 2
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 16(a1)
5:  bltu    a4, a6, 6f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       5b
6:  sb      a4, 0(a2)
    addi    a2, a2, 1
    sub     a2, a2, a3
7:  sd      a2, 8(a1)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_rpc
.endm

.p2align 4
.space 176
.macro RESERVE_RPC
    sd      a2, 128(sp)
    sd      a3, 136(sp)
    mv      a0, s9
    addi    a1, sp, 112
    call    libp2p_gs_rpc
    ld      a1, 112(sp)
    ld      a0, 120(sp)
    beqz    a0, 9f
    add     a0, s9, a0
.endm

/* libp2p_gs_send_sub(state, request) -> status.
 * Words 0..4 are RPC workspace, 5..6 peer and topic offsets, 7 subscribe,
 * 8 requestsPartial and 9 supportsSendingPartial, each gated by subscribe. */
LOCAL_FUNCTION libp2p_gs_send_sub
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, 48(a1)
    add     a2, a0, a2
    ld      a2, T_LEN(a2)
    addi    a3, a2, 1
1:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 1b
    ld      a2, 64(a1)
    add     a3, a3, a2
    add     a3, a3, a2
    ld      a2, 72(a1)
    add     a3, a3, a2
    add     a3, a3, a2
    ld      a2, 56(a1)
    addi    a3, a3, 1
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    sd      a3, 16(a1)
    li      a2, 1
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a3, 8(sp)
    add     a2, a3, a2
    li      a4, 8
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 56(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    li      a4, 18
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a4, T_LEN(a4)
5:  bltu    a4, a6, 6f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       5b
6:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a5, T_LEN(a4)
    addi    a4, a4, T_NAME
7:  beqz    a5, 8f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       7b
8:  ld      a4, 64(a1)
    beqz    a4, 10f
    li      a5, 24
    sb      a5, 0(a2)
    addi    a2, a2, 1
    sb      a4, 0(a2)
    addi    a2, a2, 1
10: ld      a4, 72(a1)
    beqz    a4, 11f
    li      a5, 32
    sb      a5, 0(a2)
    addi    a2, a2, 1
    sb      a4, 0(a2)
    addi    a2, a2, 1
11: mv      a0, a3
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_sub

/*
 * libp2p_gs_send_ext(state, request) -> status: with partial_messages on, an RPC whose control
 * holds our Extensions control message (field 6): partialMessages (field
 * 10) set.
 * request[5] is the peer offset. The first five words are RPC workspace.
 */
.macro EMIT_GS_SEND_EXT
LOCAL_FUNCTION libp2p_gs_send_ext
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(a0)
    beqz    a2, 9f
    li      a2, 4
    sd      a2, 16(a1)
    li      a2, 3
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a0, 8(sp)
    add     a2, a0, a2
    li      a3, 0x32
    sb      a3, 0(a2)
    li      a3, 2
    sb      a3, 1(a2)
    li      a3, 0x50
    sb      a3, 2(a2)
    li      a3, 1
    sb      a3, 3(a2)
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_ext
.endm

/* libp2p_gs_send_partial(state, request, event) -> status.
 * Words 0..4 are RPC workspace and word 5 is the peer offset. Each
 * descriptor is a wire key, length and event offset. A zero key ends
 * the ordered topic, group, optional message and metadata descriptors. */
.macro EMIT_GS_SEND_PARTIAL
LOCAL_FUNCTION libp2p_gs_send_partial
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a2, 24(sp)
    li      a3, 0
1:  ld      a2, 48(a1)
    beqz    a2, 12f
    ld      a2, 56(a1)
    add     a3, a3, a2
    addi    a3, a3, 1
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    addi    a1, a1, 24
    j       1b
12: ld      a1, 16(sp)
    sd      a3, 16(a1)
    li      a2, 10
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a3, 8(sp)
    add     a2, a3, a2
    ld      a3, 24(sp)
5:  ld      a4, 48(a1)
    beqz    a4, 8f
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 56(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 64(a1)
    add     a4, a3, a4
    ld      a5, 56(a1)
10:  beqz    a5, 11f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       10b
11: addi    a1, a1, 24
    j       5b
8:  ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_partial
.endm
.p2align 4
.space 64

/* libp2p_gs_send_msg(state, request) -> status.
 * Words 0..4 are RPC workspace, 5..6 peer and topic offsets, 7 data
 * length and 8 state-relative data offset. Word 1 receives acceptance. */
LOCAL_FUNCTION libp2p_gs_send_msg
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, 48(a1)
    add     a2, a0, a2
    ld      a2, T_LEN(a2)
    addi    a3, a2, 1
1:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 1b
    ld      a2, 56(a1)
    add     a3, a3, a2
    addi    a3, a3, 1
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    sd      a3, 16(a1)
    li      a2, 2
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a3, 8(sp)
    add     a2, a3, a2
    li      a4, 18
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 56(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 64(a1)
    add     a4, a3, a4
    ld      a5, 56(a1)
10:  beqz    a5, 11f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       10b
11: li      a4, 34
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a4, T_LEN(a4)
    li      a6, 128
5:  bltu    a4, a6, 6f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       5b
6:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a5, T_LEN(a4)
    addi    a4, a4, T_NAME
7:  beqz    a5, 8f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       7b
8:  mv      a0, a3
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_msg
.p2align 4


/* libp2p_gs_send_graft(state, request) -> status.
 * Words 5 and 6 hold peer and topic offsets. Word 7 saves the ControlGraft
 * length across the RPC allocation. Queueing consumes the filled chunk. */
LOCAL_FUNCTION libp2p_gs_send_graft
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, 48(a1)
    add     a2, a0, a2
    ld      a2, T_LEN(a2)
    addi    a3, a2, 1
1:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 1b
    sd      a3, 56(a1)
    mv      a2, a3
    addi    a3, a3, 1
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    sd      a3, 16(a1)
    li      a2, 3
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a3, 8(sp)
    add     a2, a3, a2
    li      a4, 26
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 56(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    li      a4, 10
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a4, T_LEN(a4)
5:  bltu    a4, a6, 6f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       5b
6:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a5, T_LEN(a4)
    addi    a4, a4, T_NAME
7:  beqz    a5, 8f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       7b
8:  mv      a0, a3
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_graft
.p2align 4
.space 32

/* libp2p_gs_send_prune(state, request) -> status.
 * Words 5 and 6 hold peer and topic offsets. Word 7 saves the ControlPrune
 * length across the RPC allocation. Word 8 holds backoff seconds. */
LOCAL_FUNCTION libp2p_gs_send_prune
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    ld      a2, 48(a1)
    add     a2, a0, a2
    ld      a2, T_LEN(a2)
    addi    a3, a2, 1
1:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 1b
    ld      a2, 64(a1)
    addi    a3, a3, 1
10:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 10b
    sd      a3, 56(a1)
    mv      a2, a3
    addi    a3, a3, 1
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    sd      a3, 16(a1)
    li      a2, 3
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a3, 8(sp)
    add     a2, a3, a2
    li      a4, 34
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 56(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    li      a4, 10
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a4, T_LEN(a4)
5:  bltu    a4, a6, 6f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       5b
6:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 48(a1)
    add     a4, a3, a4
    ld      a5, T_LEN(a4)
    addi    a4, a4, T_NAME
7:  beqz    a5, 8f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       7b
8:  li      a4, 24
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 64(a1)
    li      a6, 128
11:  bltu    a4, a6, 12f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       11b
12:  sb      a4, 0(a2)
    addi    a2, a2, 1
    mv      a0, a3
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_prune
.p2align 4
.space 32

/* libp2p_gs_send_ids(state, request) returns status zero after an
 * IHAVE, IWANT or IDONTWANT send attempt. The control header names
 * the total encoded length of the following topic and ID fields.
 * A zero offset suppresses copying for the control header only. */
LOCAL_FUNCTION libp2p_gs_send_ids
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
    sd      a1, 16(sp)
    sd      a0, 24(sp)
    li      a3, 0
    ld      a2, 56(a1)
    add     a3, a3, a2
    addi    a3, a3, 1
2:  addi    a3, a3, 1
    srli    a2, a2, 7
    bnez    a2, 2b
    sd      a3, 16(a1)
    li      a2, 3
    sd      a2, 24(a1)
    call    libp2p_gs_rpc
    ld      a1, 16(sp)
    ld      a2, 8(a1)
    beqz    a2, 9f
    ld      a3, 8(sp)
    add     a2, a3, a2
    ld      a3, 24(sp)
5:  ld      a4, 48(a1)
    beqz    a4, 8f
    sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 56(a1)
    li      a6, 128
3:  bltu    a4, a6, 4f
    ori     a5, a4, 128
    sb      a5, 0(a2)
    addi    a2, a2, 1
    srli    a4, a4, 7
    j       3b
4:  sb      a4, 0(a2)
    addi    a2, a2, 1
    ld      a4, 64(a1)
    beqz    a4, 11f
    add     a4, a3, a4
    ld      a5, 56(a1)
10:  beqz    a5, 11f
    lbu     a6, 0(a4)
    sb      a6, 0(a2)
    addi    a4, a4, 1
    addi    a2, a2, 1
    addi    a5, a5, -1
    j       10b
11: addi    a1, a1, 24
    j       5b
8:  ld      a0, 8(sp)
    ld      a1, 16(sp)
    ld      a3, 40(a1)
    sd      a3, 8(a1)
    call    libp2p_gs_push
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_send_ids
.p2align 4
.space 176

/* Convert 1..8192 local pointer pairs to portable descriptors. The
 * inbound path borrows SC_LIST, leaving the current plaintext live.
 * The two top-level paths use the idle Noise staging area instead. */
.macro SEND_IDS kind, area
    sub     a0, a0, s9
.if \kind == 1
    mv      t3, a1
.endif
    SCR     a1, \area
    sd      a0, 40(a1)
    li      a4, (\kind * 8 + 2)
    sd      a4, 48(a1)
    sd      zero, 64(a1)
    addi    a5, a1, 72
.if \kind == 1
    li      a4, 10
    ld      a6, T_LEN(t3)
    addi    a7, t3, T_NAME
    sub     a7, a7, s9
    sd      a4, 0(a5)
    sd      a6, 8(a5)
    sd      a7, 16(a5)
    addi    a5, a5, 24
    sltiu   t0, a6, 128
    addi    a0, a6, 3
    sub     a0, a0, t0
    li      a4, 18
.else
    li      a0, 0
    li      a4, 10
.endif
81: ld      a7, 0(a2)
    ld      a6, 8(a2)
    addi    a2, a2, 16
    sub     a7, a7, s9
    sd      a4, 0(a5)
    sd      a6, 8(a5)
    sd      a7, 16(a5)
    addi    a5, a5, 24
    add     a0, a0, a6
    addi    a0, a0, 2
    addi    a3, a3, -1
    bnez    a3, 81b
    sd      a0, 56(a1)
    sd      zero, 0(a5)
    mv      a0, s9
    call    libp2p_gs_send_ids
.endm


/* libp2p_gs_idontwant(state, request) -> status.
 * The request gives length, excluded peer offset, first subscription
 * offset, row stride and partial suppression mask, then a field list
 * at +48. Visit ready subscribed mesh peers in increasing index order. */
.macro EMIT_GS_IDONTWANT
LOCAL_FUNCTION libp2p_gs_idontwant
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      a1, 24(sp)
    ld      a5, (ST_CONFIG + LIBP2P_CFG_IDONTWANT_THRESHOLD)(a0)
    beqz    a5, 9f
    ld      a6, 0(a1)
    bltu    a6, a5, 9f
    ld      a2, ST_PEER_COUNT(a0)
    ld      a3, ST_PEER_OFF(a0)
    ld      a4, 16(a1)
1:  beqz    a2, 9f
    ld      a5, 8(a1)
    beq     a3, a5, 8f
    add     a6, a0, a3
    ld      a5, 0(a6)
    srli    a5, a5, 32
    li      t0, 1
    bne     a5, t0, 8f
    ld      a7, P_FLAGS(a6)
    andi    a5, a7, (PF_IDONTWANT + PF_GOSSIP)
    li      t0, (PF_IDONTWANT + PF_GOSSIP)
    bne     a5, t0, 8f
    ld      a5, P_GS_OUT(a6)
    addi    a5, a5, 1
    beqz    a5, 8f
    add     a6, a0, a4
    ld      a6, 0(a6)
    andi    a5, a6, 3
    li      t0, 3
    bne     a5, t0, 8f
    srli    a7, a7, 2
    and     a5, a6, a7
    ld      a6, 32(a1)
    and     a5, a5, a6
    bnez    a5, 8f
    sd      a2, 32(sp)
    sd      a3, 40(sp)
    sd      a4, 48(sp)
    addi    a1, a1, 48
    sd      a3, 40(a1)
    call    libp2p_gs_send_ids
    ld      a0, 16(sp)
    ld      a1, 24(sp)
    ld      a2, 32(sp)
    ld      a3, 40(sp)
    ld      a4, 48(sp)
8:  ld      a5, 24(a1)
    add     a4, a4, a5
    addi    a3, a3, P_SIZE
    addi    a2, a2, -1
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_gs_idontwant
.p2align 4
.space 160
.endm
.p2align 4
.space 320

.p2align 4
.space 16

.include "gossip_in.s"
.include "heartbeat.s"
.include "score.s"
