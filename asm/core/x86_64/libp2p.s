/*
 * asm-libp2p for x86-64 (System V AMD64 psABI), AT&T syntax: libp2p over
 * TCP and QUIC for an Ethereum consensus client: Noise, multistream-select,
 * yamux, mplex, the glue to asm-quic, streams and gossipsub.
 * Requirements: docs/reference/. Layouts: include/libp2p.inc, include/state.inc.
 *
 * One object: this file includes the other parts of the core. Hashes,
 * ciphers and keys go through asm-crypto; QUIC goes through asm-quic. Baseline x86-64 instructions only.
 * The functions and their steps follow the ARM64 core one for one; frame.inc
 * maps its registers. Every call may change rax, rcx, rdx, rsi, rdi, r8-r11
 * and the xmm registers.
 */
.set ISA_X86_64, 1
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
    mov     0(%rdi), %rcx
    mov     8(%rdi), %rdx
    cmp     %rdx, %rcx
    jb      5f
    sub     %rdx, %rcx
    mov     16(%rdi), %r8
    cmp     %r8, %rcx
    jb      5f
    add     %rdx, %rsi
    xor     %eax, %eax
    testb   $7, %dl
    jne     2f
1:  cmp     $8, %r8
    jb      2f
    mov     %rax, (%rsi)
    add     $8, %rsi
    sub     $8, %r8
    jmp     1b
2:  test    %r8, %r8
    je      3f
    mov     %al, (%rsi)
    inc     %rsi
    dec     %r8
    jmp     2b
3:  ret
5:  mov     $1, %eax
    ret
END_FUNCTION libp2p_zero

/* libp2p_equal(job, left, right, result) -> status. */
LOCAL_FUNCTION libp2p_equal
    UNWIND_END_PROLOGUE
    mov     0(%rdi), %r8
    mov     8(%rdi), %r9
    cmp     %r9, %r8
    jb      5f
    sub     %r9, %r8
    mov     32(%rdi), %r10
    cmp     %r10, %r8
    jb      5f
    add     %r9, %rsi
    mov     16(%rdi), %r8
    mov     24(%rdi), %r9
    cmp     %r9, %r8
    jb      5f
    sub     %r9, %r8
    cmp     %r10, %r8
    jb      5f
    add     %r9, %rdx
    xor     %r8d, %r8d
    xor     %r9d, %r9d
1:  test    %r10, %r10
    jz      2f
    movzbl  (%rsi), %r9d
    xorb    (%rdx), %r9b
    or      %r9d, %r8d
    inc     %rsi
    inc     %rdx
    dec     %r10
    jmp     1b
2:  xor     %eax, %eax
    test    %r8d, %r8d
    sete    %al
    mov     %rax, (%rcx)
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    xor     %eax, %eax
    ret
5:  mov     $1, %eax
    ret
END_FUNCTION libp2p_equal

/* libp2p_compare(job, left, right, result) -> status.
 * The first five job words match libp2p_equal. The sixth is the right length.
 * Equal lengths use libp2p_equal with the same descriptor and buffers.
 */
LOCAL_FUNCTION libp2p_compare
    FRAME
    mov     32(%rdi), %r8
    mov     40(%rdi), %r9
    cmp     %r8, %r9
    je      1f
    mov     0(%rdi), %r10
    sub     8(%rdi), %r10
    jb      5f
    cmp     %r8, %r10
    jb      5f
    mov     16(%rdi), %r10
    sub     24(%rdi), %r10
    jb      5f
    cmp     %r9, %r10
    jb      5f
    xor     %eax, %eax
    mov     %rax, (%rcx)
    jmp     9f
5:  mov     $1, %eax
    jmp     9f
1:  call    libp2p_equal
9:  UNFRAME
END_FUNCTION libp2p_compare

/* libp2p_hash(bytes, count, result) -> status. Count and result are u64 buffers. */
LOCAL_FUNCTION libp2p_hash
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    movabs  $0xCBF29CE484222325, %rax
    movabs  $0x100000001B3, %r8
1:  test    %rsi, %rsi
    jz      2f
    movzbl  (%rdi), %ecx
    xor     %rcx, %rax
    imul    %r8, %rax
    inc     %rdi
    dec     %rsi
    jmp     1b
2:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_hash

/* ---------------------------------------------------------------- Heap: a buddy allocator over the heap part */

/* The caller supplies an aligned size word and receives a state-relative
 * offset or zero. Allocation scans upward, then splits downward through
 * orders whose free lists the scan proved empty. */
.macro HEAP_ALLOC
    mov     %rdi, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_heap_alloc
    mov     40(%rsp), %rax
.endm

.macro ALLOC_BODY chunk
    .if \chunk
    mov     %rsi, %rdx
    mov     8(%rsi), %rsi
    .else
    mov     (%rsi), %rsi
    .endif
    mov     $HEAP_MIN_ORDER, %ecx
    mov     $(64), %r8d
    lea     (ST_HEAP_FREE + 8 * HEAP_MIN_ORDER)(%rdi), %r9
1:  cmp     ST_HEAP_SIZE(%rdi), %r8
    ja      8f
    mov     %r8, %rax
    .if \chunk
    sub     $CH_DATA, %rax
    .else
    sub     $HB_HEADER, %rax
    .endif
    cmp     %rsi, %rax
    jae     2f
    inc     %rcx
    add     %r8, %r8
    add     $(8), %r9
    jmp     1b
2:  mov     %r8, %rsi
3:  mov     (%r9), %r10
    cmp     $NONE, %r10
    jne     4f
    cmp     ST_HEAP_SIZE(%rdi), %r8
    je      8f
    inc     %rcx
    add     %r8, %r8
    add     $(8), %r9
    jmp     3b
4:  mov     ST_HEAP_OFF(%rdi), %r11
    add     %r10, %r11
    mov     %r11, %rax
    add     $HB_HEADER, %rax
    mov     %rax, (%rdx)
    add     %rdi, %r11
    mov     HB_NEXT(%r11), %rax
    mov     %rax, (%r9)
    cmp     $NONE, %rax
    je      5f
    sub     %r10, %rax
    add     %r11, %rax
    movq    $NONE, HB_PREV(%rax)
5:
    .if \chunk
    mov     8(%rdx), %rax
    movq    $NONE, CH_NEXT(%r11)
    mov     %rax, CH_LEN(%r11)
    movq    $(0), CH_DONE(%r11)
    .endif
7:  cmp     %rsi, %r8
    je      6f
    dec     %rcx
    shr     $(1), %r8
    sub     $(8), %r9
    mov     %r10, %rax
    add     %r8, %rax
    mov     %rax, (%r9)
    mov     %r11, %rax
    add     %r8, %rax
    movabs  $(0x100000000), %rdx
    add     %rcx, %rdx
    mov     %rdx, HB_ORDER(%rax)
    movq    $NONE, HB_NEXT(%rax)
    movq    $NONE, HB_PREV(%rax)
    jmp     7b
6:  mov     %rcx, HB_ORDER(%r11)
    mov     ST_HEAP_USED(%rdi), %rax
    add     %r8, %rax
    mov     %rax, ST_HEAP_USED(%rdi)
    xor     %eax, %eax
    ret
8:  movq    $(0), (%rdx)
    xor     %eax, %eax
    ret
.endm

.macro EMIT_HEAP_ALLOC
LOCAL_FUNCTION libp2p_heap_alloc
    UNWIND_END_PROLOGUE
    ALLOC_BODY 0
END_FUNCTION libp2p_heap_alloc
.endm
.p2align 4
.space 224

/* libp2p_heap_free(state, offset) -> status.
 * The input word gives the state-relative payload offset. Zero is a no-op.
 * A free tag packs the order in the low word and 1 in the high word.
 * Unlink equal-size free buddies before inserting the joined block. */
LOCAL_FUNCTION libp2p_heap_free
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     ST_HEAP_OFF(%rdi), %rsi
    sub     %rsi, %rdx
    sub     $HB_HEADER, %rdx
    add     %rdi, %rsi
    mov     HB_ORDER(%rsi,%rdx), %rcx
    mov     $1, %r10d
    shl     %cl, %r10
    sub     %r10, ST_HEAP_USED(%rdi)
    lea     ST_HEAP_FREE(%rdi,%rcx,8), %r8
    movabs  $0x100000000, %r9
    add     %rcx, %r9
    mov     ST_HEAP_SIZE(%rdi), %rdi
1:  cmp     %rdi, %r10
    je      3f
    mov     %rdx, %r11
    xor     %r10, %r11
    mov     HB_ORDER(%rsi,%r11), %rax
    cmp     %r9, %rax
    jne     3f
    mov     %r9d, %eax
    mov     %rax, HB_ORDER(%rsi,%r11)
    mov     HB_NEXT(%rsi,%r11), %rax
    mov     HB_PREV(%rsi,%r11), %rcx
    cmp     $NONE, %rcx
    je      11f
    mov     %rax, HB_NEXT(%rsi,%rcx)
    jmp     12f
11: mov     %rax, (%r8)
12: cmp     $NONE, %rax
    je      13f
    mov     %rcx, HB_PREV(%rsi,%rax)
13: cmp     %rdx, %r11
    cmovb   %r11, %rdx
    add     %r10, %r10
    add     $1, %r9
    add     $8, %r8
    jmp     1b
3:  mov     (%r8), %rax
    mov     %r9, HB_ORDER(%rsi,%rdx)
    mov     %rax, HB_NEXT(%rsi,%rdx)
    mov     $NONE, %rcx
    mov     %rcx, HB_PREV(%rsi,%rdx)
    cmp     %rcx, %rax
    je      4f
    mov     %rdx, HB_PREV(%rsi,%rax)
4:  mov     %rdx, (%r8)
9:  mov     $0, %eax
    ret
END_FUNCTION libp2p_heap_free

/* ---------------------------------------------------------------- Random bytes */

/* libp2p_random(drbg, block) -> status. Each caller consumes one block.
 * The hash sees the old counter. The next draw uses its successor. */
LOCAL_FUNCTION libp2p_random
    sub     $72, %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    movq    $64, (%rsp)
    movq    $LIBP2P_BL_FIXED, 8(%rsp)
    movq    $40, 16(%rsp)
    mov     (%rdi), %rax
    mov     %rax, 24(%rsp)
    mov     8(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, 40(%rsp)
    mov     24(%rdi), %rax
    mov     %rax, 48(%rsp)
    mov     32(%rdi), %rax
    mov     %rax, 56(%rsp)
    add     $1, %rax
    mov     %rax, 32(%rdi)
    mov     %rsp, %rdi
    CALL_GLOBAL crypto_sha256
    UNWIND_BEGIN_EPILOGUE
    add     $72, %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_random
.p2align 4
.space 384

/* libp2p_random_below(drbg, selection) -> status.
 * Replace a positive bound by the low draw word modulo that bound.
 * Consume exactly 64 bits from high to low, with no data-dependent division. */
LOCAL_FUNCTION libp2p_random_below
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rsi, 32(%rsp)
    mov     %rsp, %rsi
    call    libp2p_random
    mov     32(%rsp), %rsi
    mov     (%rsp), %rdx
    mov     (%rsi), %rcx
    mov     $0, %r8
    mov     $64, %r9
1:  mov     %rdx, %r10
    shr     $63, %r10
    add     %rdx, %rdx
    add     %r8, %r8
    add     %r10, %r8
    mov     %r8, %r10
    sub     %rcx, %r10
    cmovae  %r10, %r8
    sub     $1, %r9
    jne     1b
    mov     %r8, (%rsi)
    UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_random_below

/* libp2p_reseed(entropy, key) -> status.
 * Read the old key before SHA-256 replaces it. The 88-byte ByteList holds
 * the three header words followed by the old key and fresh entropy. */
LOCAL_FUNCTION libp2p_reseed
    sub     $88, %rsp
    UNWIND_ALLOC 88
    UNWIND_END_PROLOGUE
    movq    $88, (%rsp)
    movq    $LIBP2P_BL_FIXED, 8(%rsp)
    movq    $64, 16(%rsp)
    mov     (%rsi), %rax
    mov     %rax, 24(%rsp)
    mov     8(%rsi), %rax
    mov     %rax, 32(%rsp)
    mov     16(%rsi), %rax
    mov     %rax, 40(%rsp)
    mov     24(%rsi), %rax
    mov     %rax, 48(%rsp)
    mov     (%rdi), %rax
    mov     %rax, 56(%rsp)
    mov     8(%rdi), %rax
    mov     %rax, 64(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, 72(%rsp)
    mov     24(%rdi), %rax
    mov     %rax, 80(%rsp)
    mov     %rsp, %rdi
    CALL_GLOBAL crypto_sha256
    UNWIND_BEGIN_EPILOGUE
    add     $88, %rsp
    UNWIND_FREE 88
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_reseed
.p2align 4
.space 32

/* ---------------------------------------------------------------- Actions and time */

/*
 * libp2p_action(actions, request) -> status. Reserve an aligned record of
 * request.size bytes with request.kind and a zero body, or leave actions
 * unchanged when there is insufficient room.
 */
LOCAL_FUNCTION libp2p_action
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     (%rsi), %rcx
    mov     8(%rsi), %r9
    add     %rdx, %r8
    sub     %r8, %rax
    cmp     %rcx, %rax
    jb      8f
    add     %rdi, %r8
    add     %rcx, %rdx
    mov     %rdx, LIBP2P_BL_COUNT(%rdi)
    mov     %rcx, LIBP2P_ACT_SIZE(%r8)
    mov     %r9, LIBP2P_ACT_KIND(%r8)
    mov     $16, %eax
1:  cmp     %rcx, %rax
    je      2f
    movq    $0, (%r8,%rax)
    add     $8, %rax
    jmp     1b
2:  xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_action

/* Keep the earlier lookup and list helper placements stable. */
.p2align 4
.space 48

/* libp2p_room(actions, reserve, result) -> status. */
LOCAL_FUNCTION libp2p_room
    UNWIND_END_PROLOGUE
    xor     %ecx, %ecx
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    sub     $LIBP2P_BL_FIXED, %rax
    cmovb   %rcx, %rax
    sub     LIBP2P_BL_COUNT(%rdi), %rax
    cmovb   %rcx, %rax
    sub     (%rsi), %rax
    cmovb   %rcx, %rax
    mov     %rax, (%rdx)
    mov     %rcx, %rax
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
    mov     (%rdi), %r8
    mov     (%rsi), %rax
    mov     (%rdx), %rcx
    sub     %r8, %rax
    sub     %rax, %rcx
    mov     %r8, (%rsi)
    mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_action_shrink

/* Requests an earlier wakeup using disjoint aligned u64 fields. */
LOCAL_FUNCTION libp2p_wake_at
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    cmp     (%rdi), %rcx
    jae     1f
    mov     %rcx, (%rdi)
1:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_wake_at

/* A computed time uses a caller-owned u64 slot. */
.macro WAKE_AT slot
    mov     %rdi, \slot(%rsp)
    WAKE_AT_FIELD %rsp, \slot
.endm

.macro WAKE_AT_FIELD base, off
    lea     \off(\base), %rsi
    lea     SC_WAKE(%r14), %rdi
    call    libp2p_wake_at
.endm


/* ---------------------------------------------------------------- Slots and handles */

/* Slot lookup on an explicit state, table descriptor, handle and result. */
LOCAL_FUNCTION libp2p_slot
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r8
    mov     %r8d, %r9d
    xor     %eax, %eax
    cmp     8(%rsi), %r9
    jae     8f
    imul    16(%rsi), %r9
    add     (%rsi), %r9
    mov     (%rdi,%r9), %r10
    shr     $32, %r8
    cmp     %r8d, %r10d
    jne     8f
    shr     $32, %r10
    jz      8f
    mov     %r9, %rax
8:  mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_slot

/* Existing native callers borrow five words in their private frame. */
.macro SLOT_LOOKUP field, stride
    mov     %rdi, 56(%rsp)
    mov     \field(%r15), %rax
    mov     %rax, 32(%rsp)
    mov     (\field + 8)(%r15), %rax
    mov     %rax, 40(%rsp)
    movq    $\stride, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     56(%rsp), %rdx
    lea     64(%rsp), %rcx
    call    libp2p_slot
    mov     64(%rsp), %rax
    lea     (%r15,%rax), %r8
    test    %rax, %rax
    cmovne  %r8, %rax
.endm

/* libp2p_conn(state, handleIn, offsetOut) -> status. */
.macro SLOT_POINTER_BODY field, count, stride
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdx, %rcx
    mov     %rsi, %rdx
    mov     \field(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     \count(%rdi), %rax
    mov     %rax, 40(%rsp)
    movq    $\stride, 48(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_slot
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
.endm

LOCAL_FUNCTION libp2p_conn
    SLOT_POINTER_BODY ST_CONN_OFF, ST_CONN_COUNT, C_SIZE
END_FUNCTION libp2p_conn

/* Resolve a scalar handle already loaded by an event consumer. */
.macro LIVE_SLOT_LOOKUP target, off
    mov     %rdi, \off(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 8)(%rsp), %rdx
    call    \target
    mov     (\off + 8)(%rsp), %rax
    lea     (%r15,%rax), %r8
    test    %rax, %rax
    cmovne  %r8, %rax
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
    sub     $(88), %rsp
    UNWIND_ALLOC 88
    UNWIND_END_PROLOGUE
    mov     %rdi, 56(%rsp)
    mov     %rdx, 64(%rsp)
    mov     %rsi, %rdx
    mov     ST_PEER_OFF(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     ST_PEER_COUNT(%rdi), %rax
    mov     %rax, 40(%rsp)
    movq    $P_SIZE, 48(%rsp)
    lea     32(%rsp), %rsi
    lea     72(%rsp), %rcx
    call    libp2p_slot
    mov     72(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     56(%rsp), %rcx
    add     %rax, %rcx
    xor     %edx, %edx
    cmpl    $PS_CONNECTED, P_STATE(%rcx)
    cmovne  %rdx, %rax
9:  mov     64(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(88), %rsp
    UNWIND_FREE 88
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer

/* Build a handle from a checked input descriptor and borrowed state. */
LOCAL_FUNCTION libp2p_handle
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     %rcx, %rax
    sub     8(%rsi), %rax
    imul    16(%rsi), %rax
    shr     $5, %rax
    mov     %eax, %eax
    movl    (%rdi,%rcx), %ecx
    shl     $32, %rcx
    or      %rcx, %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_handle

/* Build the portable descriptor in this caller's reserved local frame. */
.macro HANDLE_LOOKUP field, scale, slot, off
    mov     \slot, %rdx
    sub     %r15, %rdx
    mov     %rdx, \off(%rsp)
    mov     \field(%r15), %rax
    mov     %rax, (\off + 8)(%rsp)
    movabs  $\scale, %rax
    mov     %rax, (\off + 16)(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 24)(%rsp), %rdx
    call    libp2p_handle
    mov     (\off + 24)(%rsp), %rax
.endm

/* The request holds the table offset, slot count and stride. The result is
 * the first allocated state offset or zero. The low generation word wraps
 * independently of the in-use bit in the high word. */
LOCAL_FUNCTION libp2p_alloc_slot
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     8(%rdi), %r8
    mov     16(%rdi), %r9
1:  cmp     $0, %r8
    je      8f
    lea     (%rsi,%rcx), %r10
    mov     (%r10), %rax
    mov     %rax, %r11
    shr     $32, %r11
    cmp     $0, %r11
    je      2f
    add     %r9, %rcx
    sub     $1, %r8
    jmp     1b
2:  add     $1, %rax
    movabs  $0x100000000, %r11
    or      %r11, %rax
    mov     %rax, (%r10)
3:  add     $8, %r10
    sub     $8, %r9
    cmp     $0, %r9
    je      9f
    movq    $0, (%r10)
    jmp     3b
8:  mov     $0, %ecx
9:  mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_alloc_slot

/* Keep existing offsets to the shared wire helpers. */
.p2align 4
.space 16

/* The first 32 local bytes hold the request and the result. */
.macro ALLOC_SLOT field, count, stride
    mov     \field(%r15), %rax
    mov     %rax, 32(%rsp)
    mov     \count(%r15), %rax
    mov     %rax, 40(%rsp)
    movq    $(\stride), 48(%rsp)
    lea     32(%rsp), %rdi
    mov     %r15, %rsi
    lea     56(%rsp), %rdx
    call    libp2p_alloc_slot
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      9041f
    add     %r15, %rax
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
.Llibp2p_ms_meshsub_v12:
    .ascii  "/meshsub/1.2.0\n"
.Llibp2p_ms_meshsub_v13:
    .ascii  "/meshsub/1.3.0\n"
    .p2align 2

/* libp2p_pb_size(field*, length*, size*) -> status.
 * The result buffer is written only when the byte count fits in a u64. */
LOCAL_FUNCTION libp2p_pb_size
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     (%rsi), %r9
    shl     $3, %r8
    or      $2, %r8
    mov     %r9, %r10
    mov     $2, %ecx
1:  cmp     $128, %r8
    jb      2f
    shr     $7, %r8
    inc     %rcx
    jmp     1b
2:  cmp     $128, %r10
    jb      3f
    shr     $7, %r10
    inc     %rcx
    jmp     2b
3:  add     %rcx, %r9
    jc      4f
    mov     %r9, (%rdx)
    xor     %eax, %eax
    ret
4:  mov     $LIBP2P_PB_SIZE_OVERFLOW, %eax
    ret
END_FUNCTION libp2p_pb_size

.p2align 4
.space 2048

/* Place helpers after the verified relative calls in GossipSub and QUIC. */
EMIT_PEND_FREE
.purgem EMIT_PEND_FREE
EMIT_SCORE_ALL
.purgem EMIT_SCORE_ALL

/* Keep established direct-call encodings stable across the action ABI change. */
EMIT_FREE_KEPT
.purgem EMIT_FREE_KEPT
EMIT_ON_ACCEPTED
.purgem EMIT_ON_ACCEPTED
.p2align 4
.space 192
EMIT_STREAM_DATA
.purgem EMIT_STREAM_DATA
EMIT_PEND_STATUS
.purgem EMIT_PEND_STATUS
.p2align 4
.space 288
EMIT_SCORE_VALID
.purgem EMIT_SCORE_VALID
EMIT_DRAIN
.purgem EMIT_DRAIN
EMIT_SCORE_REJECTED
.purgem EMIT_SCORE_REJECTED

/* Keep the verified GossipSub and QUIC call displacements stable. */
/* Space formerly occupied by the subscription dispatcher. */
.p2align 4
.p2align 4
.space 544
.p2align 4
.space 208
EMIT_ON_PARTIAL_SCORE
.purgem EMIT_ON_PARTIAL_SCORE
.p2align 4
.space 336

/* Preserve the direct call encodings in the verified cache and scoring helpers. */
EMIT_ON_MESSAGE_ID
.purgem EMIT_ON_MESSAGE_ID

/* Preserve the relative calls in the QUIC event handlers. */
EMIT_Q_CLOSED
.purgem EMIT_Q_CLOSED

/* Preserve relative calls in the QUIC dispatch group. */
EMIT_Q_FIN
.purgem EMIT_Q_FIN

EMIT_SCORE_INVALID
.purgem EMIT_SCORE_INVALID

.p2align 4
EMIT_PEER_DOWN
.purgem EMIT_PEER_DOWN
.p2align 4
.space 640
EMIT_ON_UNSUBSCRIBE
.purgem EMIT_ON_UNSUBSCRIBE
.p2align 4
.space 256
EMIT_ADD_FROM_LIST
.purgem EMIT_ADD_FROM_LIST
.p2align 4
.p2align 4
.space 752
EMIT_SORT_SCORE
.purgem EMIT_SORT_SCORE
.p2align 4
.space 192
.p2align 4
.space 832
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
.space 464
.p2align 4
.space 1264
EMIT_GS_SEND_EXT
.purgem EMIT_GS_SEND_EXT
EMIT_GS_SEND_PARTIAL
.purgem EMIT_GS_SEND_PARTIAL
.p2align 4
EMIT_ON_OPEN_STREAM
.purgem EMIT_ON_OPEN_STREAM
.p2align 4
.space 160

/* Emit the allocation family together to retain existing relative call sites. */
EMIT_HEAP_ALLOC
.purgem EMIT_HEAP_ALLOC
EMIT_CONN_NEW
.purgem EMIT_CONN_NEW
.p2align 4
.space 592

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
.space 1024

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
.space 464
EMIT_STREAM_OPEN
.purgem EMIT_STREAM_OPEN
.p2align 4
.space 1104
EMIT_QUIC_STREAM
.purgem EMIT_QUIC_STREAM
.p2align 4
.space 512
.purgem RELEASE_STREAM
.purgem STREAM_MS_OUT
EMIT_CONN_TEARDOWN
.purgem EMIT_CONN_TEARDOWN
EMIT_MUX_END_FRAME
.purgem EMIT_MUX_END_FRAME
.p2align 4
.space 464
EMIT_Q_RESET
.purgem EMIT_Q_RESET
/* The QUIC dispatcher now shares the reserved region before the pump. */
.space 720
.purgem KILL_STREAM

EMIT_MS_TAKE
.purgem EMIT_MS_TAKE

/* Keep the checked call displacements outside the expanded reader frames. */
EMIT_NOISE_PAYLOAD
.purgem EMIT_NOISE_PAYLOAD
.p2align 4
.space 576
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
.space 1008
EMIT_CTL_IHAVE
.purgem EMIT_CTL_IHAVE
EMIT_CTL_IWANT
.purgem EMIT_CTL_IWANT
.include "ctl-idontwant.s"

/* Emit the expanded frame callers outside the pinned relative-call spans. */
EMIT_YAMUX_FRAME
.purgem EMIT_YAMUX_FRAME
.p2align 4
.space 192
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
.space 272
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
