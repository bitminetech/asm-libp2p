/*
 * asm-libp2p for ARM64 (AAPCS64): libp2p over TCP and QUIC for an Ethereum
 * consensus client: Noise, multistream-select, yamux, mplex, the glue to
 * asm-quic, streams and gossipsub.
 * Requirements: docs/reference/. Layouts: include/libp2p.inc, include/state.inc.
 *
 * One object: this file includes the other parts of the core. Hashes,
 * ciphers and keys go through asm-crypto; QUIC goes through asm-quic.
 */
.set ISA_ARM64, 1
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
    ldr     x2, [x0]
    ldr     x3, [x0, #8]
    cmp     x2, x3
    b.lo    5f
    sub     x2, x2, x3
    ldr     x4, [x0, #16]
    cmp     x2, x4
    b.lo    5f
    add     x1, x1, x3
    tst     x3, #7
    b.ne    2f
1:  cmp     x4, #8
    b.lo    2f
    str     xzr, [x1]
    add     x1, x1, #8
    sub     x4, x4, #8
    b       1b
2:  cbz     x4, 3f
    strb    wzr, [x1]
    add     x1, x1, #1
    sub     x4, x4, #1
    b       2b
3:  mov     x0, #0
    ret
5:  mov     x0, #1
    ret
END_FUNCTION libp2p_zero

/* libp2p_equal(job, left, right, result) -> status. */
LOCAL_FUNCTION libp2p_equal
    UNWIND_END_PROLOGUE
    ldp     x4, x5, [x0]
    cmp     x4, x5
    b.lo    5f
    sub     x4, x4, x5
    ldr     x6, [x0, #32]
    cmp     x4, x6
    b.lo    5f
    add     x1, x1, x5
    ldp     x4, x5, [x0, #16]
    cmp     x4, x5
    b.lo    5f
    sub     x4, x4, x5
    cmp     x4, x6
    b.lo    5f
    add     x2, x2, x5
    mov     x7, xzr
    mov     x8, xzr
    mov     x9, xzr
1:  cbz     x6, 2f
    ldrb    w8, [x1], #1
    ldrb    w9, [x2], #1
    eor     w8, w8, w9
    orr     w7, w7, w8
    sub     x6, x6, #1
    b       1b
2:  cmp     x7, #0
    cset    x7, eq
    str     x7, [x3]
    mov     x7, xzr
    mov     x8, xzr
    mov     x9, xzr
    cmp     xzr, xzr
    mov     x0, xzr
    ret
5:  mov     x0, #1
    ret
END_FUNCTION libp2p_equal

/* libp2p_compare(job, left, right, result) -> status.
 * The first five job words match libp2p_equal. The sixth is the right length.
 * Equal lengths use libp2p_equal with the same descriptor and buffers.
 */
LOCAL_FUNCTION libp2p_compare
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldp     x4, x5, [x0, #32]
    cmp     x4, x5
    b.eq    1f
    ldp     x6, x7, [x0]
    subs    x6, x6, x7
    b.lo    5f
    cmp     x6, x4
    b.lo    5f
    ldp     x6, x7, [x0, #16]
    subs    x6, x6, x7
    b.lo    5f
    cmp     x6, x5
    b.lo    5f
    str     xzr, [x3]
    mov     x0, xzr
    b       9f
5:  mov     x0, #1
    b       9f
1:  bl      libp2p_equal
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_compare

/* libp2p_hash(bytes, count, result) -> status. Count and result are u64 buffers. */
LOCAL_FUNCTION libp2p_hash
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    MOV64   x3, 0xCBF29CE484222325
    movz    x4, #0x1b3
    movk    x4, #0x100, lsl #32
1:  cbz     x1, 2f
    ldrb    w5, [x0], #1
    eor     x3, x3, x5
    mul     x3, x3, x4
    sub     x1, x1, #1
    b       1b
2:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_hash

/* ---------------------------------------------------------------- Heap: a buddy allocator over the heap part */

/* The caller supplies an aligned size word and receives a state-relative
 * offset or zero. Allocation scans upward, then splits downward through
 * orders whose free lists the scan proved empty. */
.macro HEAP_ALLOC
    str     x0, [sp, #96]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #104
    bl      libp2p_heap_alloc
    ldr     x0, [sp, #104]
.endm

.macro ALLOC_BODY chunk
    .if \chunk
    mov     x2, x1
    ldr     x1, [x1, #8]
    .else
    ldr     x1, [x1]
    .endif
    mov     x3, #HEAP_MIN_ORDER
    mov     x4, #64
    add     x5, x0, #(ST_HEAP_FREE + 8 * HEAP_MIN_ORDER)
    ldr     x6, [x0, #ST_HEAP_SIZE]
1:  cmp     x4, x6
    b.hi    8f
    .if \chunk
    sub     x7, x4, #CH_DATA
    .else
    sub     x7, x4, #HB_HEADER
    .endif
    cmp     x7, x1
    b.hs    2f
    add     x3, x3, #1
    add     x4, x4, x4
    add     x5, x5, #8
    b       1b
2:  mov     x1, x4
3:  ldr     x7, [x5]
    cmn     x7, #1
    b.ne    4f
    cmp     x4, x6
    b.eq    8f
    add     x3, x3, #1
    add     x4, x4, x4
    add     x5, x5, #8
    b       3b
4:  ldr     x8, [x0, #ST_HEAP_OFF]
    add     x8, x8, x7
    add     x9, x8, #HB_HEADER
    str     x9, [x2]
    add     x8, x0, x8
    ldr     x9, [x8, #HB_NEXT]
    str     x9, [x5]
    cmn     x9, #1
    b.eq    5f
    sub     x9, x9, x7
    add     x9, x8, x9
    mov     x10, #NONE
    str     x10, [x9, #HB_PREV]
5:
    .if \chunk
    ldr     x9, [x2, #8]
    mov     x10, #NONE
    str     x10, [x8, #CH_NEXT]
    str     x9, [x8, #CH_LEN]
    str     xzr, [x8, #CH_DONE]
    .endif
7:  cmp     x4, x1
    b.eq    6f
    sub     x3, x3, #1
    lsr     x4, x4, #1
    sub     x5, x5, #8
    add     x9, x7, x4
    str     x9, [x5]
    add     x9, x8, x4
    mov     x10, #0x100000000
    add     x10, x10, x3
    str     x10, [x9, #HB_ORDER]
    mov     x10, #NONE
    str     x10, [x9, #HB_NEXT]
    str     x10, [x9, #HB_PREV]
    b       7b
6:  str     x3, [x8, #HB_ORDER]
    ldr     x9, [x0, #ST_HEAP_USED]
    add     x9, x9, x4
    str     x9, [x0, #ST_HEAP_USED]
    mov     x0, #0
    ret
8:  str     xzr, [x2]
    mov     x0, #0
    ret
.endm

.macro EMIT_HEAP_ALLOC
LOCAL_FUNCTION libp2p_heap_alloc
    UNWIND_END_PROLOGUE
    ALLOC_BODY 0
END_FUNCTION libp2p_heap_alloc
.endm
.p2align 4
.space 256

/* libp2p_heap_free(state, offset) -> status.
 * The input word gives the state-relative payload offset. Zero is a no-op.
 * A free tag packs the order in the low word and 1 in the high word.
 * Unlink equal-size free buddies before inserting the joined block. */
LOCAL_FUNCTION libp2p_heap_free
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    cbz     x3, 9f
    ldr     x2, [x0, #ST_HEAP_OFF]
    sub     x3, x3, x2
    sub     x3, x3, #HB_HEADER
    add     x2, x0, x2
    add     x9, x2, x3
    ldr     x6, [x9, #HB_ORDER]
    mov     x4, #1
    lsl     x4, x4, x6
    ldr     x10, [x0, #ST_HEAP_USED]
    sub     x10, x10, x4
    str     x10, [x0, #ST_HEAP_USED]
    ldr     x5, [x0, #ST_HEAP_SIZE]
    add     x7, x0, #ST_HEAP_FREE
    add     x7, x7, x6, lsl #3
    mov     x12, #0x100000000
1:  add     x13, x12, x6
    cmp     x4, x5
    b.eq    3f
    eor     x8, x3, x4
    add     x9, x2, x8
    ldr     x10, [x9, #HB_ORDER]
    cmp     x10, x13
    b.ne    3f
    ldr     x10, [x9, #HB_NEXT]
    ldr     x11, [x9, #HB_PREV]
    str     x6, [x9, #HB_ORDER]
    cmn     x11, #1
    b.eq    11f
    add     x9, x2, x11
    str     x10, [x9, #HB_NEXT]
    b       12f
11: str     x10, [x7]
12: cmn     x10, #1
    b.eq    13f
    add     x9, x2, x10
    str     x11, [x9, #HB_PREV]
13: cmp     x8, x3
    csel    x3, x8, x3, lo
    add     x4, x4, x4
    add     x6, x6, #1
    add     x7, x7, #8
    b       1b
3:  add     x9, x2, x3
    ldr     x10, [x7]
    str     x13, [x9, #HB_ORDER]
    str     x10, [x9, #HB_NEXT]
    mov     x11, #NONE
    str     x11, [x9, #HB_PREV]
    cmn     x10, #1
    b.eq    4f
    add     x9, x2, x10
    str     x3, [x9, #HB_PREV]
4:  str     x3, [x7]
9:  mov     x0, #0
    ret
END_FUNCTION libp2p_heap_free

/* ---------------------------------------------------------------- Random bytes */

/* libp2p_random(drbg, block) -> status. Each caller consumes one block.
 * The hash sees the old counter. The next draw uses its successor. */
LOCAL_FUNCTION libp2p_random
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #64
    UNWIND_ALLOC 64
    UNWIND_END_PROLOGUE
    mov     x9, #64
    mov     x10, #LIBP2P_BL_FIXED
    stp     x9, x10, [sp]
    mov     x9, #40
    str     x9, [sp, #16]
    ldp     x9, x10, [x0]
    stp     x9, x10, [sp, #24]
    ldp     x9, x10, [x0, #16]
    stp     x9, x10, [sp, #40]
    ldr     x9, [x0, #32]
    str     x9, [sp, #56]
    add     x9, x9, #1
    str     x9, [x0, #32]
    mov     x0, sp
    CALL_GLOBAL crypto_sha256
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #64
    UNWIND_FREE 64
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_random
.p2align 4
.space 336

/* libp2p_random_below(drbg, selection) -> status.
 * Replace a positive bound by the low draw word modulo that bound.
 * Consume exactly 64 bits from high to low, with no data-dependent division. */
LOCAL_FUNCTION libp2p_random_below
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #48
    UNWIND_ALLOC 48
    UNWIND_END_PROLOGUE
    str     x1, [sp, #32]
    mov     x1, sp
    bl      libp2p_random
    ldr     x1, [sp, #32]
    ldr     x2, [sp]
    ldr     x3, [x1]
    mov     x4, #0
    mov     x5, #64
1:  lsr     x6, x2, #63
    add     x2, x2, x2
    add     x4, x4, x4
    add     x4, x4, x6
    subs    x6, x4, x3
    csel    x4, x4, x6, lo
    subs    x5, x5, #1
    b.ne    1b
    str     x4, [x1]
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #48
    UNWIND_FREE 48
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_random_below

/* libp2p_reseed(entropy, key) -> status.
 * Read the old key before SHA-256 replaces it. The 88-byte ByteList holds
 * the three header words followed by the old key and fresh entropy. */
LOCAL_FUNCTION libp2p_reseed
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #96
    UNWIND_ALLOC 96
    UNWIND_END_PROLOGUE
    mov     x9, #88
    mov     x10, #LIBP2P_BL_FIXED
    stp     x9, x10, [sp]
    mov     x9, #64
    str     x9, [sp, #16]
    ldp     x9, x10, [x1]
    stp     x9, x10, [sp, #24]
    ldp     x9, x10, [x1, #16]
    stp     x9, x10, [sp, #40]
    ldp     x9, x10, [x0]
    stp     x9, x10, [sp, #56]
    ldp     x9, x10, [x0, #16]
    stp     x9, x10, [sp, #72]
    mov     x0, sp
    CALL_GLOBAL crypto_sha256
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #96
    UNWIND_FREE 96
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_reseed
.p2align 4
.space 48

/* ---------------------------------------------------------------- Actions and time */

/*
 * libp2p_action(actions, request) -> status. Reserve an aligned record of
 * request.size bytes with request.kind and a zero body, or leave actions
 * unchanged when there is insufficient room.
 */
LOCAL_FUNCTION libp2p_action
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    ldr     x5, [x1]
    ldr     x6, [x1, #8]
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #LIBP2P_ACT_SIZE]
    str     x6, [x3, #LIBP2P_ACT_KIND]
    mov     x2, #16
1:  cmp     x2, x5
    b.eq    2f
    str     xzr, [x3, x2]
    add     x2, x2, #8
    b       1b
2:  mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_action

/* Keep the earlier lookup and list helper placements stable. */
.p2align 4
.space 64

/* libp2p_room(actions, reserve, result) -> status. */
LOCAL_FUNCTION libp2p_room
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #LIBP2P_BL_SIZE]
    ldr     x10, [x0, #LIBP2P_BL_COUNT]
    ldr     x11, [x1]
    subs    x9, x9, #LIBP2P_BL_FIXED
    csel    x9, xzr, x9, lo
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    subs    x9, x9, x11
    csel    x9, xzr, x9, lo
    str     x9, [x2]
    mov     x0, #0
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
    ldr     x9, [x0]
    ldr     x10, [x1]
    ldr     x11, [x2]
    sub     x10, x10, x9
    sub     x11, x11, x10
    str     x9, [x1]
    str     x11, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_action_shrink

/* Requests an earlier wakeup using disjoint aligned u64 fields. */
LOCAL_FUNCTION libp2p_wake_at
    UNWIND_END_PROLOGUE
    ldr     x2, [x1]
    ldr     x3, [x0]
    cmp     x2, x3
    b.hs    1f
    str     x2, [x0]
1:  mov     x0, #0
    ret
END_FUNCTION libp2p_wake_at

/* A computed time uses a caller-owned u64 slot. */
.macro WAKE_AT slot
    str     x0, [sp, #\slot]
    WAKE_AT_FIELD sp, \slot
.endm

.macro WAKE_AT_FIELD base, off
    add     x1, \base, #\off
    add     x0, x28, #SC_WAKE
    bl      libp2p_wake_at
.endm


/* ---------------------------------------------------------------- Slots and handles */

/* Slot lookup on an explicit state, table descriptor, handle and result. */
LOCAL_FUNCTION libp2p_slot
    UNWIND_END_PROLOGUE
    ldr     x4, [x2]
    mov     w5, w4
    ldr     x6, [x1, #8]
    mov     x7, #0
    cmp     x5, x6
    b.hs    8f
    ldr     x6, [x1, #16]
    ldr     x8, [x1]
    madd    x5, x5, x6, x8
    ldr     x6, [x0, x5]
    lsr     x4, x4, #32
    cmp     w6, w4
    b.ne    8f
    lsr     x6, x6, #32
    cbz     x6, 8f
    mov     x7, x5
8:  str     x7, [x3]
    mov     x0, #0
    ret
END_FUNCTION libp2p_slot

/* Existing native callers borrow five words in their private frame. */
.macro SLOT_LOOKUP field, stride
    str     x0, [sp, #120]
    ldr     x4, [x27, #\field]
    ldr     x5, [x27, #(\field + 8)]
    stp     x4, x5, [sp, #96]
    mov     x4, #\stride
    str     x4, [sp, #112]
    mov     x0, x27
    add     x1, sp, #96
    add     x2, sp, #120
    add     x3, sp, #128
    bl      libp2p_slot
    ldr     x0, [sp, #128]
    add     x4, x27, x0
    cmp     x0, #0
    csel    x0, x4, xzr, ne
.endm

/* libp2p_conn(state, handleIn, offsetOut) -> status. */
.macro SLOT_POINTER_BODY field, count, stride
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    mov     x3, x2
    mov     x2, x1
    ldr     x4, [x0, #\field]
    ldr     x5, [x0, #\count]
    stp     x4, x5, [sp, #16]
    mov     x4, #\stride
    str     x4, [sp, #32]
    add     x1, sp, #16
    bl      libp2p_slot
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
.endm

LOCAL_FUNCTION libp2p_conn
    SLOT_POINTER_BODY ST_CONN_OFF, ST_CONN_COUNT, C_SIZE
END_FUNCTION libp2p_conn

/* Resolve a scalar handle already loaded by an event consumer. */
.macro LIVE_SLOT_LOOKUP target, off
    str     x0, [sp, #\off]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 8)
    bl      \target
    ldr     x0, [sp, #(\off + 8)]
    add     x4, x27, x0
    cmp     x0, #0
    csel    x0, x4, xzr, ne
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
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x2, [sp, #40]
    mov     x2, x1
    ldr     x4, [x0, #ST_PEER_OFF]
    ldr     x5, [x0, #ST_PEER_COUNT]
    stp     x4, x5, [sp, #16]
    mov     x4, #P_SIZE
    str     x4, [sp, #32]
    add     x1, sp, #16
    add     x3, sp, #56
    bl      libp2p_slot
    ldr     x0, [sp, #56]
    cbz     x0, 9f
    ldr     x9, [sp, #40]
    add     x9, x9, x0
    ldr     w9, [x9, #P_STATE]
    cmp     w9, #PS_CONNECTED
    csel    x0, x0, xzr, eq
9:  ldr     x9, [sp, #48]
    str     x0, [x9]
    mov     x0, xzr
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer

/* Build a handle from a checked input descriptor and borrowed state. */
LOCAL_FUNCTION libp2p_handle
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    ldr     x4, [x1, #8]
    sub     x4, x3, x4
    ldr     x1, [x1, #16]
    mul     x4, x4, x1
    ubfx    x4, x4, #5, #32
    ldr     x3, [x0, x3]
    orr     x4, x4, x3, lsl #32
    str     x4, [x2]
    mov     x0, #LIBP2P_OK
    ret
END_FUNCTION libp2p_handle

/* Build the portable descriptor in this caller's reserved local frame. */
.macro HANDLE_LOOKUP field, scale, slot, off
    sub     x3, \slot, x27
    str     x3, [sp, #\off]
    ldr     x3, [x27, #\field]
    str     x3, [sp, #(\off + 8)]
    movz    x3, #(\scale & 0xffff)
    movk    x3, #((\scale >> 16) & 0xffff), lsl #16
    .if \scale >> 32
    movk    x3, #(\scale >> 32), lsl #32
    .endif
    str     x3, [sp, #(\off + 16)]
    mov     x0, x27
    add     x1, sp, #\off
    add     x2, sp, #(\off + 24)
    bl      libp2p_handle
    ldr     x0, [sp, #(\off + 24)]
.endm

/* The request holds the table offset, slot count and stride. The result is
 * the first allocated state offset or zero. The low generation word wraps
 * independently of the in-use bit in the high word. */
LOCAL_FUNCTION libp2p_alloc_slot
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    ldr     x4, [x0, #8]
    ldr     x5, [x0, #16]
1:  cmp     x4, xzr
    b.eq    8f
    add     x6, x1, x3
    ldr     x7, [x6]
    lsr     x8, x7, #32
    cmp     x8, xzr
    b.eq    2f
    add     x3, x3, x5
    sub     x4, x4, #1
    b       1b
2:  add     x7, x7, #1
    movz    x8, #1, lsl #32
    orr     x7, x7, x8
    str     x7, [x6]
3:  add     x6, x6, #8
    sub     x5, x5, #8
    cmp     x5, xzr
    b.eq    9f
    str     xzr, [x6]
    b       3b
8:  mov     x3, #0
9:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION libp2p_alloc_slot

/* Keep existing offsets to the shared wire helpers. */
.p2align 4
.space 64

/* The first 32 local bytes hold the request and the result. */
.macro ALLOC_SLOT field, count, stride
    ldr     x9, [x27, #\field]
    ldr     x10, [x27, #\count]
    stp     x9, x10, [sp, #96]
    mov     x9, #\stride
    str     x9, [sp, #112]
    add     x0, sp, #96
    mov     x1, x27
    add     x2, sp, #120
    bl      libp2p_alloc_slot
    ldr     x0, [sp, #120]
    cbz     x0, 9041f
    add     x0, x27, x0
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
    .p2align 2

/* libp2p_pb_size(field*, length*, size*) -> status.
 * The result buffer is written only when the byte count fits in a u64. */
LOCAL_FUNCTION libp2p_pb_size
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    ldr     x4, [x1]
    lsl     x3, x3, #3
    orr     x3, x3, #2
    mov     x5, x4
    mov     x6, #2
1:  cmp     x3, #128
    b.lo    2f
    lsr     x3, x3, #7
    add     x6, x6, #1
    b       1b
2:  cmp     x5, #128
    b.lo    3f
    lsr     x5, x5, #7
    add     x6, x6, #1
    b       2b
3:  adds    x4, x4, x6
    b.cs    4f
    str     x4, [x2]
    mov     x0, #LIBP2P_OK
    ret
4:  mov     x0, #LIBP2P_PB_SIZE_OVERFLOW
    ret
END_FUNCTION libp2p_pb_size

.p2align 4
.space 1616

/* Place helpers after the verified relative calls in GossipSub and QUIC. */
EMIT_PEND_FREE
.purgem EMIT_PEND_FREE

/* Keep established direct-call encodings stable across the action ABI change. */
EMIT_FREE_KEPT
.purgem EMIT_FREE_KEPT
EMIT_ON_ACCEPTED
.purgem EMIT_ON_ACCEPTED
.p2align 4
.space 224
EMIT_STREAM_DATA
.purgem EMIT_STREAM_DATA
EMIT_PEND_STATUS
.purgem EMIT_PEND_STATUS
.p2align 4
.space 304
EMIT_SCORE_VALID
.purgem EMIT_SCORE_VALID
.p2align 4
.space 16
EMIT_DRAIN
.purgem EMIT_DRAIN
EMIT_SCORE_REJECTED
.purgem EMIT_SCORE_REJECTED

/* Keep the verified GossipSub and QUIC call displacements stable. */
/* Space formerly occupied by the subscription dispatcher. */
.p2align 4
.space 720
EMIT_ON_PARTIAL_SCORE
.purgem EMIT_ON_PARTIAL_SCORE
.p2align 4
.space 48

/* Preserve the direct call encodings in the verified cache and scoring helpers. */
.p2align 4
.space 336
EMIT_ON_MESSAGE_ID
.purgem EMIT_ON_MESSAGE_ID

/* Preserve the relative calls in the QUIC event handlers. */
EMIT_Q_CLOSED
.purgem EMIT_Q_CLOSED
.p2align 4
.space 32

/* Preserve relative calls in the QUIC dispatch group. */
EMIT_Q_FIN
.purgem EMIT_Q_FIN

EMIT_SCORE_INVALID
.purgem EMIT_SCORE_INVALID

.p2align 4
EMIT_PEER_DOWN
.purgem EMIT_PEER_DOWN
.p2align 4
.space 672
EMIT_ON_UNSUBSCRIBE
.purgem EMIT_ON_UNSUBSCRIBE
.p2align 4
.space 272
EMIT_ADD_FROM_LIST
.purgem EMIT_ADD_FROM_LIST
.p2align 4
.p2align 4
.space 720
.p2align 4
.space 320
.p2align 4
.space 672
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
.space 432
.p2align 4
.space 720
EMIT_GS_SEND_EXT
.purgem EMIT_GS_SEND_EXT
EMIT_GS_SEND_PARTIAL
.purgem EMIT_GS_SEND_PARTIAL
.p2align 4
.space 512

/* Emit the allocation family together to retain existing relative call sites. */
EMIT_HEAP_ALLOC
.purgem EMIT_HEAP_ALLOC
EMIT_CONN_NEW
.purgem EMIT_CONN_NEW
.p2align 4
.space 176
EMIT_ON_OPEN_STREAM
.purgem EMIT_ON_OPEN_STREAM
.p2align 4
.space 240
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
.space 816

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
.space 448
EMIT_STREAM_OPEN
.purgem EMIT_STREAM_OPEN
.p2align 4
.space 944
EMIT_QUIC_STREAM
.purgem EMIT_QUIC_STREAM
.p2align 4
.space 448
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
.space 160
EMIT_Q_RESET
.purgem EMIT_Q_RESET
/* The QUIC dispatcher now shares the reserved region before the pump. */
.space 640
.purgem KILL_STREAM

EMIT_MS_TAKE
.purgem EMIT_MS_TAKE

/* Keep the checked call displacements outside the expanded reader frames. */
EMIT_NOISE_PAYLOAD
.purgem EMIT_NOISE_PAYLOAD
.p2align 4
.space 528
EMIT_RPC_HANDLE
.purgem EMIT_RPC_HANDLE
.include "field-bytes.s"
EMIT_RPC_SUB
.purgem EMIT_RPC_SUB
EMIT_RPC_MSG
.purgem EMIT_RPC_MSG
.include "ctl-extensions.s"
EMIT_RPC_PARTIAL
.purgem EMIT_RPC_PARTIAL
.p2align 4
.space 512
EMIT_CTL_IHAVE
.purgem EMIT_CTL_IHAVE
EMIT_CTL_IWANT
.purgem EMIT_CTL_IWANT
.include "ctl-idontwant.s"

/* Emit the expanded frame callers outside the pinned relative-call spans. */
EMIT_YAMUX_FRAME
.purgem EMIT_YAMUX_FRAME
.p2align 4
.space 208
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
.space 192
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
.purgem NOTIFY_PEER_TOPIC
.purgem GET_TOPIC
.purgem HEAP_ALLOC
.purgem COUNT_INVALID
.purgem SEND_IDS
.purgem PB_NEXT
.purgem ADD_TO_COUNTER
