/*
 * asm-libp2p for RISC-V (RISC-V ELF psABI, LP64D): libp2p over TCP and QUIC
 * for an Ethereum consensus client: Noise, multistream-select, yamux, mplex,
 * the glue to asm-quic, streams and gossipsub.
 * Requirements: docs/reference/. Layouts: include/libp2p.inc, include/state.inc.
 *
 * One object: this file includes the other parts of the core. Hashes,
 * ciphers and keys go through asm-crypto; QUIC goes through asm-quic.
 * Baseline RV64GC instructions
 * only. The functions and their steps follow the ARM64 core one for one;
 * frame.inc maps its registers. 8-byte loads and stores only touch 8-byte
 * aligned addresses.
 */
.set ISA_RISCV64, 1
.include "crypto.inc"
.include "hmac.inc"
.include "chacha20.inc"
.include "secp256k1.inc"
.include "sha512.inc"
.include "ed25519.inc"
.include "libp2p.inc"
.include "quic.inc"
.include "state.inc"
.include "platform.inc"
.include "frame.inc"
.include "copy.inc"
.include "zero.inc"

/* ---------------------------------------------------------------- Byte helpers */

/* libp2p_copy(job, source, state) -> status. */
LOCAL_FUNCTION libp2p_copy
    UNWIND_END_PROLOGUE
    COPY_BODY
END_FUNCTION libp2p_copy

/* Clears the selected subrange of an aligned writable state buffer. */
LOCAL_FUNCTION libp2p_zero
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ld      t1, 8(a0)
    bltu    t0, t1, 5f
    sub     t0, t0, t1
    ld      t2, 16(a0)
    bltu    t0, t2, 5f
    add     a1, a1, t1
    andi    t1, t1, 7
    bnez    t1, 2f
    li      t0, 8
1:  bltu    t2, t0, 2f
    sd      zero, 0(a1)
    addi    a1, a1, 8
    addi    t2, t2, -8
    j       1b
2:  beqz    t2, 3f
    sb      zero, 0(a1)
    addi    a1, a1, 1
    addi    t2, t2, -1
    j       2b
3:  li      a0, 0
    ret
5:  li      a0, 1
    ret
END_FUNCTION libp2p_zero

/* libp2p_equal(job, left, right, result) -> status. */
LOCAL_FUNCTION libp2p_equal
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ld      t1, 8(a0)
    bltu    t0, t1, 5f
    sub     t0, t0, t1
    ld      t2, 32(a0)
    bltu    t0, t2, 5f
    add     a1, a1, t1
    ld      t0, 16(a0)
    ld      t1, 24(a0)
    bltu    t0, t1, 5f
    sub     t0, t0, t1
    bltu    t0, t2, 5f
    add     a2, a2, t1
    li      t0, 0
    li      t1, 0
    li      t3, 0
1:  beqz    t2, 2f
    lbu     t0, 0(a1)
    lbu     t1, 0(a2)
    xor     t0, t0, t1
    or      t3, t3, t0
    addi    a1, a1, 1
    addi    a2, a2, 1
    addi    t2, t2, -1
    j       1b
2:  seqz    t3, t3
    sd      t3, 0(a3)
    li      t0, 0
    li      t1, 0
    li      t3, 0
    li      a0, 0
    ret
5:  li      a0, 1
    ret
END_FUNCTION libp2p_equal

/* libp2p_compare(job, left, right, result) -> status.
 * The first five job words match libp2p_equal. The sixth is the right length.
 * Equal lengths use libp2p_equal with the same descriptor and buffers.
 */
LOCAL_FUNCTION libp2p_compare
    FRAME
    ld      t0, 32(a0)
    ld      t1, 40(a0)
    beq     t0, t1, 1f
    ld      t2, 0(a0)
    ld      t3, 8(a0)
    bltu    t2, t3, 5f
    sub     t2, t2, t3
    bltu    t2, t0, 5f
    ld      t2, 16(a0)
    ld      t3, 24(a0)
    bltu    t2, t3, 5f
    sub     t2, t2, t3
    bltu    t2, t1, 5f
    sd      zero, 0(a3)
    li      a0, 0
    j       9f
5:  li      a0, 1
    j       9f
1:  call    libp2p_equal
9:  UNFRAME
END_FUNCTION libp2p_compare

/* libp2p_hash(bytes, count, result) -> status. Count and result are u64 buffers. */
LOCAL_FUNCTION libp2p_hash
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    li      a3, 0xCBF29CE484222325
    li      a4, 0x100000001B3
1:  beqz    a1, 2f
    lbu     a5, 0(a0)
    xor     a3, a3, a5
    mul     a3, a3, a4
    addi    a0, a0, 1
    addi    a1, a1, -1
    j       1b
2:  sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_hash

/* ---------------------------------------------------------------- Heap: a buddy allocator over the heap part */

/* The caller supplies an aligned size word and receives a state-relative
 * offset or zero. Allocation scans upward, then splits downward through
 * orders whose free lists the scan proved empty. */
.macro HEAP_ALLOC
    sd      a0, FL(sp)
    mv      a0, s9
    addi    a1, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_heap_alloc
    ld      a0, (FL + 8)(sp)
.endm

.macro ALLOC_BODY chunk
    .option push
    .option norvc
    .if \chunk
    mv      a2, a1
    ld      a1, 8(a1)
    .else
    ld      a1, 0(a1)
    .endif
    li      a3, HEAP_MIN_ORDER
    li      a4, 64
    addi    a5, a0, (ST_HEAP_FREE + 8 * HEAP_MIN_ORDER)
    ld      a6, ST_HEAP_SIZE(a0)
1:  bltu    a6, a4, 8f
    .if \chunk
    addi    a7, a4, -CH_DATA
    .else
    addi    a7, a4, -HB_HEADER
    .endif
    bgeu    a7, a1, 2f
    addi    a3, a3, 1
    add     a4, a4, a4
    addi    a5, a5, 8
    j       1b
2:  mv      a1, a4
    li      t2, NONE
3:  ld      a7, 0(a5)
    bne     a7, t2, 4f
    beq     a4, a6, 8f
    addi    a3, a3, 1
    add     a4, a4, a4
    addi    a5, a5, 8
    j       3b
4:  ld      t0, ST_HEAP_OFF(a0)
    add     t0, t0, a7
    addi    t1, t0, HB_HEADER
    sd      t1, 0(a2)
    add     t0, a0, t0
    ld      t1, HB_NEXT(t0)
    sd      t1, 0(a5)
    beq     t1, t2, 5f
    sub     t1, t1, a7
    add     t1, t0, t1
    sd      t2, HB_PREV(t1)
5:
    .if \chunk
    ld      t1, 8(a2)
    sd      t2, CH_NEXT(t0)
    sd      t1, CH_LEN(t0)
    sd      zero, CH_DONE(t0)
    .endif
7:  beq     a4, a1, 6f
    addi    a3, a3, -1
    srli    a4, a4, 1
    addi    a5, a5, -8
    add     t1, a7, a4
    sd      t1, 0(a5)
    add     t1, t0, a4
    li      a2, 1
    slli    a2, a2, 32
    add     a2, a2, a3
    sd      a2, HB_ORDER(t1)
    sd      t2, HB_NEXT(t1)
    sd      t2, HB_PREV(t1)
    j       7b
6:  sd      a3, HB_ORDER(t0)
    ld      t1, ST_HEAP_USED(a0)
    add     t1, t1, a4
    sd      t1, ST_HEAP_USED(a0)
    li      a0, 0
    ret
8:  sd      zero, 0(a2)
    li      a0, 0
    ret
    .option pop
.endm

.macro EMIT_HEAP_ALLOC
LOCAL_FUNCTION libp2p_heap_alloc
    UNWIND_END_PROLOGUE
    ALLOC_BODY 0
END_FUNCTION libp2p_heap_alloc
.endm
.p2align 4
.space 208

/* libp2p_heap_free(state, offset) -> status.
 * The input word gives the state-relative payload offset. Zero is a no-op.
 * A free tag packs the order in the low word and 1 in the high word.
 * Unlink equal-size free buddies before inserting the joined block. */
LOCAL_FUNCTION libp2p_heap_free
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a3, 0(a1)
    beqz    a3, 9f
    ld      a2, ST_HEAP_OFF(a0)
    sub     a3, a3, a2
    addi    a3, a3, -HB_HEADER
    add     a2, a0, a2
    add     t1, a2, a3
    ld      a6, HB_ORDER(t1)
    .option rvc
    li      a4, 1
    .option norvc
    sll     a4, a4, a6
    ld      t2, ST_HEAP_USED(a0)
    sub     t2, t2, a4
    sd      t2, ST_HEAP_USED(a0)
    ld      a5, ST_HEAP_SIZE(a0)
    addi    a7, a0, ST_HEAP_FREE
    slli    t1, a6, 3
    add     a7, a7, t1
    .option rvc
    li      a1, 1
    .option norvc
    slli    a1, a1, 32
    li      t5, NONE
1:  add     t4, a1, a6
    beq     a4, a5, 3f
    xor     t0, a3, a4
    add     t1, a2, t0
    ld      t2, HB_ORDER(t1)
    bne     t2, t4, 3f
    ld      t2, HB_NEXT(t1)
    ld      t3, HB_PREV(t1)
    sd      a6, HB_ORDER(t1)
    beq     t3, t5, 11f
    add     t1, a2, t3
    sd      t2, HB_NEXT(t1)
    j       12f
11: sd      t2, 0(a7)
12: beq     t2, t5, 13f
    add     t1, a2, t2
    sd      t3, HB_PREV(t1)
13: bgeu    t0, a3, 14f
    mv      a3, t0
14: add     a4, a4, a4
    addi    a6, a6, 1
    addi    a7, a7, 8
    j       1b
3:  add     t1, a2, a3
    ld      t2, 0(a7)
    sd      t4, HB_ORDER(t1)
    sd      t2, HB_NEXT(t1)
    sd      t5, HB_PREV(t1)
    beq     t2, t5, 4f
    add     t1, a2, t2
    sd      a3, HB_PREV(t1)
4:  sd      a3, 0(a7)
    .option pop
9:  li      a0, 0
    ret
END_FUNCTION libp2p_heap_free

/* ---------------------------------------------------------------- Random bytes */

/* libp2p_random(drbg, block) -> status. Each caller consumes one block.
 * The hash sees the old counter. The next draw uses its successor. */
LOCAL_FUNCTION libp2p_random
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 72(sp)
    UNWIND_SAVE ra, 72
    UNWIND_END_PROLOGUE
    li      t0, 64
    sd      t0, 0(sp)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, 8(sp)
    li      t0, 40
    sd      t0, 16(sp)
    ld      t0, 0(a0)
    sd      t0, 24(sp)
    ld      t0, 8(a0)
    sd      t0, 32(sp)
    ld      t0, 16(a0)
    sd      t0, 40(sp)
    ld      t0, 24(a0)
    sd      t0, 48(sp)
    ld      t0, 32(a0)
    sd      t0, 56(sp)
    addi    t0, t0, 1
    sd      t0, 32(a0)
    mv      a0, sp
    CALL_GLOBAL crypto_sha256
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 72(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_random
.p2align 4
.space 208

/* libp2p_random_below(drbg, selection) -> status.
 * Replace a positive bound by the low draw word modulo that bound.
 * Consume exactly 64 bits from high to low, with no data-dependent division. */
LOCAL_FUNCTION libp2p_random_below
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 40(sp)
    UNWIND_SAVE ra, 40
    UNWIND_END_PROLOGUE
    sd      a1, 32(sp)
    mv      a1, sp
    call    libp2p_random
    ld      a1, 32(sp)
    ld      t0, 0(sp)
    ld      t1, 0(a1)
    li      t2, 0
    li      t3, 64
1:  srli    t4, t0, 63
    add     t0, t0, t0
    add     t2, t2, t2
    add     t2, t2, t4
    sltu    t4, t2, t1
    addi    t4, t4, -1
    and     t4, t4, t1
    sub     t2, t2, t4
    addi    t3, t3, -1
    bnez    t3, 1b
    sd      t2, 0(a1)
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 40(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    .option push
    .option norvc
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_random_below

/* libp2p_reseed(entropy, key) -> status.
 * Read the old key before SHA-256 replaces it. The 88-byte ByteList holds
 * the three header words followed by the old key and fresh entropy. */
LOCAL_FUNCTION libp2p_reseed
    addi    sp, sp, -96
    UNWIND_ALLOC 96
    sd      ra, 88(sp)
    UNWIND_SAVE ra, 88
    UNWIND_END_PROLOGUE
    li      t0, 88
    sd      t0, 0(sp)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, 8(sp)
    li      t0, 64
    sd      t0, 16(sp)
    ld      t0, 0(a1)
    sd      t0, 24(sp)
    ld      t0, 8(a1)
    sd      t0, 32(sp)
    ld      t0, 16(a1)
    sd      t0, 40(sp)
    ld      t0, 24(a1)
    sd      t0, 48(sp)
    ld      t0, 0(a0)
    sd      t0, 56(sp)
    ld      t0, 8(a0)
    sd      t0, 64(sp)
    ld      t0, 16(a0)
    sd      t0, 72(sp)
    ld      t0, 24(a0)
    sd      t0, 80(sp)
    mv      a0, sp
    CALL_GLOBAL crypto_sha256
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 88(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 96
    UNWIND_FREE 96
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_reseed
.p2align 4
.space 64

/* ---------------------------------------------------------------- Actions and time */

/*
 * libp2p_action(actions, request) -> status. Reserve an aligned record of
 * request.size bytes with request.kind and a zero body, or leave actions
 * unchanged when there is insufficient room.
 */
LOCAL_FUNCTION libp2p_action
    UNWIND_END_PROLOGUE
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    ld      a5, 0(a1)
    ld      a6, 8(a1)
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, LIBP2P_ACT_SIZE(a3)
    sd      a6, LIBP2P_ACT_KIND(a3)
    li      a2, 16
1:  beq     a2, a5, 2f
    add     a6, a3, a2
    sd      zero, 0(a6)
    addi    a2, a2, 8
    j       1b
2:  li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_action

/* Keep the earlier lookup and list helper placements stable. */
.p2align 4
.space 64

/* libp2p_room(actions, reserve, result) -> status. */
LOCAL_FUNCTION libp2p_room
    UNWIND_END_PROLOGUE
    ld      t0, LIBP2P_BL_SIZE(a0)
    ld      t1, LIBP2P_BL_COUNT(a0)
    ld      t2, 0(a1)
    sltiu   t3, t0, LIBP2P_BL_FIXED
    addi    t0, t0, -LIBP2P_BL_FIXED
    sltu    t4, t0, t1
    sub     t0, t0, t1
    or      t3, t3, t4
    sltu    t4, t0, t2
    sub     t0, t0, t2
    or      t3, t3, t4
    addi    t3, t3, -1
    and     t0, t0, t3
    sd      t0, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_room

/*
 * libp2p_action_shrink(requested size, action size, list byte count).
 * The three disjoint aligned words borrow the request and two fields from the
 * action list. The action is last and the requested size is zero or an
 * aligned valid size within the original entry. Updates both state words,
 * dropping the entry when the requested size is zero. Returns status zero.
 */
LOCAL_FUNCTION libp2p_action_shrink
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ld      t1, 0(a1)
    ld      t2, 0(a2)
    sub     t1, t1, t0
    sub     t2, t2, t1
    sd      t0, 0(a1)
    sd      t2, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_action_shrink

/* Requests an earlier wakeup using disjoint aligned u64 fields. */
LOCAL_FUNCTION libp2p_wake_at
    UNWIND_END_PROLOGUE
    ld      a2, 0(a1)
    ld      a3, 0(a0)
    bgeu    a2, a3, 1f
    sd      a2, 0(a0)
1:  li      a0, 0
    ret
END_FUNCTION libp2p_wake_at

/* A computed time uses a caller-owned u64 slot. */
.macro WAKE_AT slot
    sd      a0, \slot(sp)
    WAKE_AT_FIELD sp, \slot
.endm

.macro WAKE_AT_FIELD base, off
    addi    a1, \base, \off
    addi    a0, s10, SC_WAKE
    call    libp2p_wake_at
.endm


/* ---------------------------------------------------------------- Slots and handles */

/* Slot lookup on an explicit state, table descriptor, handle and result. */
LOCAL_FUNCTION libp2p_slot
    UNWIND_END_PROLOGUE
    ld      a4, 0(a2)
    slli    a5, a4, 32
    srli    a5, a5, 32
    ld      a6, 8(a1)
    li      a7, 0
    bgeu    a5, a6, 8f
    ld      a6, 16(a1)
    mul     a5, a5, a6
    ld      a6, 0(a1)
    add     a5, a5, a6
    add     t0, a0, a5
    ld      a6, 0(t0)
    slli    t0, a6, 32
    srli    t0, t0, 32
    srli    a4, a4, 32
    bne     t0, a4, 8f
    srli    a6, a6, 32
    beqz    a6, 8f
    mv      a7, a5
8:  sd      a7, 0(a3)
    li      a0, 0
    ret
END_FUNCTION libp2p_slot

/* Existing native callers borrow five words in their private frame. */
.macro SLOT_LOOKUP field, stride
    sd      a0, 136(sp)
    ld      t0, \field(s9)
    sd      t0, 112(sp)
    ld      t0, (\field + 8)(s9)
    sd      t0, 120(sp)
    li      t0, \stride
    sd      t0, 128(sp)
    mv      a0, s9
    addi    a1, sp, 112
    addi    a2, sp, 136
    addi    a3, sp, 144
    call    libp2p_slot
    ld      a0, 144(sp)
    beqz    a0, 991f
    add     a0, s9, a0
991:
.endm

/* libp2p_conn(state, handleIn, offsetOut) -> status. */
.macro SLOT_POINTER_BODY field, count, stride
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 24(sp)
    UNWIND_SAVE ra, 24
    UNWIND_END_PROLOGUE
    mv      a3, a2
    mv      a2, a1
    ld      t0, \field(a0)
    sd      t0, 0(sp)
    ld      t0, \count(a0)
    sd      t0, 8(sp)
    li      t0, \stride
    sd      t0, 16(sp)
    mv      a1, sp
    call    libp2p_slot
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 24(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
.endm

LOCAL_FUNCTION libp2p_conn
    SLOT_POINTER_BODY ST_CONN_OFF, ST_CONN_COUNT, C_SIZE
END_FUNCTION libp2p_conn

/* Resolve a scalar handle already loaded by an event consumer. */
.macro LIVE_SLOT_LOOKUP target, off
    sd      a0, \off(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 8)
    call    \target
    ld      a0, (\off + 8)(sp)
    beqz    a0, 991f
    add     a0, s9, a0
991:
.endm

.macro CONN_LOOKUP off
    LIVE_SLOT_LOOKUP libp2p_conn, \off
.endm

/* libp2p_stream(handle) -> the stream slot, or 0. */
LOCAL_FUNCTION libp2p_stream
    SLOT_POINTER_BODY ST_STREAM_OFF, ST_STREAM_COUNT, S_SIZE
END_FUNCTION libp2p_stream

/* libp2p_peer(state, handleIn, offsetOut) -> status. */
LOCAL_FUNCTION libp2p_peer
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 56(sp)
    UNWIND_SAVE ra, 56
    UNWIND_END_PROLOGUE
    sd      a0, 24(sp)
    sd      a2, 32(sp)
    mv      a2, a1
    ld      t0, ST_PEER_OFF(a0)
    sd      t0, 0(sp)
    ld      t0, ST_PEER_COUNT(a0)
    sd      t0, 8(sp)
    li      t0, P_SIZE
    sd      t0, 16(sp)
    mv      a1, sp
    addi    a3, sp, 40
    call    libp2p_slot
    ld      a0, 40(sp)
    beqz    a0, 9f
    ld      t0, 24(sp)
    add     t0, t0, a0
    lw      t0, P_STATE(t0)
    li      t1, PS_CONNECTED
    beq     t0, t1, 9f
    li      a0, 0
9:  ld      t0, 32(sp)
    sd      a0, 0(t0)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 56(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer

/* Build a handle from a checked input descriptor and borrowed state. */
LOCAL_FUNCTION libp2p_handle
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    sub     a4, a3, a4
    ld      a1, 16(a1)
    mul     a4, a4, a1
    slli    a4, a4, 27
    srli    a4, a4, 32
    add     a3, a0, a3
    .option push
    .option norvc
    ld      a3, 0(a3)
    .option pop
    slli    a3, a3, 32
    or      a4, a4, a3
    sd      a4, 0(a2)
    li      a0, LIBP2P_OK
    ret
END_FUNCTION libp2p_handle

/* Build the portable descriptor in this caller's reserved local frame. */
.macro HANDLE_LOOKUP field, scale, slot, off
    sub     t0, \slot, s9
    sd      t0, \off(sp)
    ld      t0, \field(s9)
    sd      t0, (\off + 8)(sp)
    li      t0, \scale
    sd      t0, (\off + 16)(sp)
    mv      a0, s9
    addi    a1, sp, \off
    addi    a2, sp, (\off + 24)
    call    libp2p_handle
    ld      a0, (\off + 24)(sp)
.endm

/* The request holds the table offset, slot count and stride. The result is
 * the first allocated state offset or zero. The low generation word wraps
 * independently of the in-use bit in the high word. */
LOCAL_FUNCTION libp2p_alloc_slot
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    ld      a5, 16(a0)
1:  beq     a4, zero, 8f
    add     a6, a1, a3
    ld      a7, 0(a6)
    srli    t0, a7, 32
    beq     t0, zero, 2f
    add     a3, a3, a5
    addi    a4, a4, -1
    j       1b
2:  addi    a7, a7, 1
    li      t0, 1
    slli    t0, t0, 32
    or      a7, a7, t0
    sd      a7, 0(a6)
3:  addi    a6, a6, 8
    addi    a5, a5, -8
    beq     a5, zero, 9f
    sd      zero, 0(a6)
    j       3b
8:  li      a3, 0
9:  sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION libp2p_alloc_slot

/* Keep existing offsets to the shared wire helpers. */
.p2align 4
.space 80

/* The first 32 local bytes hold the request and the result. */
.macro ALLOC_SLOT field, count, stride
    ld      t0, \field(s9)
    sd      t0, 112(sp)
    ld      t0, \count(s9)
    sd      t0, 120(sp)
    li      t0, \stride
    sd      t0, 128(sp)
    addi    a0, sp, 112
    mv      a1, s9
    addi    a2, sp, 136
    call    libp2p_alloc_slot
    ld      a0, 136(sp)
    beqz    a0, 9041f
    add     a0, a0, s9
9041:
.endm

.include "wire.s"
.include "noise.s"
.include "node.s"
.include "conn.s"
.include "stream.s"
.include "mux.s"
.include "gossip.s"
.include "quic.s"
.include "varint-get.s"

/* Protocol literals after the executable core preserve the verified distance
 * between the Mplex header and its direct varint writer calls. */
.Llibp2p_ms_meshsub_v13:
    .ascii  "/meshsub/1.3.0\n"
    .byte   0

/* libp2p_pb_size(field*, length*, size*) -> status.
 * The result buffer is written only when the byte count fits in a u64. */
LOCAL_FUNCTION libp2p_pb_size
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    ld      t1, 0(a1)
    slli    t0, t0, 3
    ori     t0, t0, 2
    mv      t2, t1
    li      t3, 2
    li      t4, 128
1:  bltu    t0, t4, 2f
    srli    t0, t0, 7
    addi    t3, t3, 1
    j       1b
2:  bltu    t2, t4, 3f
    srli    t2, t2, 7
    addi    t3, t3, 1
    j       2b
3:  add     t0, t1, t3
    bltu    t0, t1, 4f
    sd      t0, 0(a2)
    li      a0, LIBP2P_OK
    ret
4:  li      a0, LIBP2P_PB_SIZE_OVERFLOW
    ret
END_FUNCTION libp2p_pb_size

.p2align 4
/* Keep the reviewed control extension and partial RPC call distances unchanged. */
EMIT_RPC_MSG
.purgem EMIT_RPC_MSG
.p2align 4
.space 144

/* Place helpers after the verified relative calls in GossipSub and QUIC. */
EMIT_PEND_FREE
.purgem EMIT_PEND_FREE

/* Keep established direct-call encodings stable across the action ABI change. */
EMIT_FREE_KEPT
.purgem EMIT_FREE_KEPT
EMIT_ON_ACCEPTED
.purgem EMIT_ON_ACCEPTED
.p2align 4
.space 16
EMIT_STREAM_DATA
.purgem EMIT_STREAM_DATA
EMIT_PEND_STATUS
.purgem EMIT_PEND_STATUS
.p2align 4
.space 240
EMIT_SCORE_VALID
.purgem EMIT_SCORE_VALID
EMIT_DRAIN
.purgem EMIT_DRAIN
EMIT_SCORE_REJECTED
.purgem EMIT_SCORE_REJECTED

/* Keep the verified GossipSub and QUIC call displacements stable. */
/* Space formerly occupied by the subscription dispatcher. */
.p2align 4
.space 512
EMIT_ON_PARTIAL_SCORE
.purgem EMIT_ON_PARTIAL_SCORE
.p2align 4

/* Preserve the direct call encodings in the verified cache and scoring helpers. */
.p2align 4
.space 208
EMIT_ON_MESSAGE_ID
.purgem EMIT_ON_MESSAGE_ID

/* Preserve the relative calls in the QUIC event handlers. */
EMIT_Q_CLOSED
.purgem EMIT_Q_CLOSED
.p2align 4

/* Preserve relative calls in the QUIC dispatch group. */
EMIT_Q_FIN
.purgem EMIT_Q_FIN

EMIT_SCORE_INVALID
.purgem EMIT_SCORE_INVALID

.p2align 4
EMIT_SCORE_MESH_LEAVE
.purgem EMIT_SCORE_MESH_LEAVE
.p2align 4
.space 64
EMIT_ON_UNSUBSCRIBE
.purgem EMIT_ON_UNSUBSCRIBE
.p2align 4
.space 96
EMIT_ADD_FROM_LIST
.purgem EMIT_ADD_FROM_LIST
.p2align 4
.p2align 4
.space 576
.p2align 4
.space 64
.p2align 4
.space 464
EMIT_TOPIC_EVENT
.purgem EMIT_TOPIC_EVENT
EMIT_ON_TOPIC_PARAMS
.purgem EMIT_ON_TOPIC_PARAMS

/* Keep earlier verified call displacements fixed. */
EMIT_SEEN_DROP_TAIL
.purgem EMIT_SEEN_DROP_TAIL

EMIT_MC_SHIFT
.purgem EMIT_MC_SHIFT

/* Keep the checked displacements of surrounding leaves fixed. */
.p2align 4
.p2align 4
.space 304
.p2align 4
.space 464
EMIT_GS_SEND_EXT
.purgem EMIT_GS_SEND_EXT
EMIT_GS_SEND_PARTIAL
.purgem EMIT_GS_SEND_PARTIAL
.p2align 4
.space 304

/* Emit the allocation family together to retain existing relative call sites. */
EMIT_HEAP_ALLOC
.purgem EMIT_HEAP_ALLOC
EMIT_CONN_NEW
.purgem EMIT_CONN_NEW
.p2align 4
.space 48
EMIT_ON_OPEN_STREAM
.purgem EMIT_ON_OPEN_STREAM
.p2align 4
.space 80
EMIT_GOSSIP_RX
.purgem EMIT_GOSSIP_RX
/* Reserve both QUIC call ranges without moving verified neighbours. */
.p2align 4
EMIT_QUIC_GATHER
.purgem EMIT_QUIC_GATHER
.p2align 4
EMIT_MUX_GATHER
.purgem EMIT_MUX_GATHER
.p2align 4
.space 96

EMIT_GS_ALLOC
.purgem EMIT_GS_ALLOC
EMIT_STREAM_QUEUE
.purgem EMIT_STREAM_QUEUE
EMIT_IDENTIFY
.purgem EMIT_IDENTIFY
EMIT_GS_RPC
.purgem EMIT_GS_RPC

/* Keep the checked calls in the existing stream and mux layout fixed. */
EMIT_STREAM_FREE
.purgem EMIT_STREAM_FREE
EMIT_STREAM_KILL
.purgem EMIT_STREAM_KILL
.p2align 4
.space 400
EMIT_STREAM_OPEN
.purgem EMIT_STREAM_OPEN
.p2align 4
EMIT_PEER_DOWN
.purgem EMIT_PEER_DOWN
.p2align 4
.space 688
.option push
.option norvc
EMIT_QUIC_STREAM
.option pop
.purgem EMIT_QUIC_STREAM
.p2align 4
.space 48
.purgem RELEASE_STREAM
.purgem STREAM_MS_OUT
EMIT_CONN_TEARDOWN
.purgem EMIT_CONN_TEARDOWN
EMIT_MUX_END_FRAME
.purgem EMIT_MUX_END_FRAME
/* Reuse the reserved space without shifting checked call spans. */
EMIT_SORT_SCORE
.purgem EMIT_SORT_SCORE
.p2align 4
.space 80
EMIT_Q_RESET
.purgem EMIT_Q_RESET
/* The QUIC dispatcher now shares the reserved region before the pump. */
.space 608
.purgem KILL_STREAM

EMIT_MS_TAKE
.purgem EMIT_MS_TAKE

/* Keep the checked call displacements outside the expanded reader frames. */
EMIT_NOISE_PAYLOAD
.purgem EMIT_NOISE_PAYLOAD
.p2align 4
.space 160
EMIT_RPC_HANDLE
.purgem EMIT_RPC_HANDLE
.include "field-bytes.s"
EMIT_RPC_SUB
.purgem EMIT_RPC_SUB
.p2align 4
.space 960
.include "ctl-extensions.s"
EMIT_RPC_PARTIAL
.purgem EMIT_RPC_PARTIAL
.p2align 4
.space 400
EMIT_CTL_IHAVE
.purgem EMIT_CTL_IHAVE
EMIT_CTL_IWANT
.purgem EMIT_CTL_IWANT
.include "ctl-idontwant.s"

/* Emit the expanded frame callers outside the pinned relative-call spans. */
EMIT_YAMUX_FRAME
.purgem EMIT_YAMUX_FRAME
.p2align 4
.space 160
EMIT_MPLEX_FRAME
.purgem EMIT_MPLEX_FRAME

/* Keep the expanded candidate scans outside checked call displacements. */
EMIT_GS_IDONTWANT
.purgem EMIT_GS_IDONTWANT
EMIT_CANDIDATES
.purgem EMIT_CANDIDATES
EMIT_SUBSCRIBE
.purgem EMIT_SUBSCRIBE
EMIT_ON_PUBLISH
.purgem EMIT_ON_PUBLISH
EMIT_FANOUT_LIST
.purgem EMIT_FANOUT_LIST
EMIT_ON_VALIDATION
.purgem EMIT_ON_VALIDATION
EMIT_ON_PARTIAL_PEERS
.purgem EMIT_ON_PARTIAL_PEERS
.purgem FANOUT_LIST
EMIT_MESH_MAINTAIN
.purgem EMIT_MESH_MAINTAIN
EMIT_FANOUT_MAINTAIN
.purgem EMIT_FANOUT_MAINTAIN
EMIT_EMIT_GOSSIP
.purgem EMIT_EMIT_GOSSIP
EMIT_HEARTBEAT
.purgem EMIT_HEARTBEAT
EMIT_RPC_CONTROL
.purgem EMIT_RPC_CONTROL
EMIT_CTL_PRUNE
.purgem EMIT_CTL_PRUNE

/* Keep late callers outside the pinned relative-call spans. */
EMIT_PEER_BIND
.purgem EMIT_PEER_BIND
EMIT_MUX_DATA
.purgem EMIT_MUX_DATA
.p2align 4
.space 224
.purgem CALL_MUX_ERROR
.purgem END_MUX_FRAME
.purgem PACK_KILL
.purgem PACK_STREAM

.purgem CANDIDATES
.purgem ADD_LIST
.purgem JOIN_MESH
.purgem GS_ANNOUNCE
.purgem PRUNE_TO
.purgem IDX_DEL_BODY
.purgem ALLOC_BODY
.purgem PB_BYTES_CALL
.purgem RESERVE_RPC
.purgem GET_TOPIC
.purgem HEAP_ALLOC
.purgem SEND_IDS
.purgem PB_NEXT
.purgem ADD_TO_COUNTER
