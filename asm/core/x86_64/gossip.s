/* Borrow list storage from this step. The transfer words are the peer
 * count, row stride in bytes, required flags, rejected flags, score floor
 * and current time. The first word receives the number of matches. */
.macro CANDIDATES slot
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    movsd   %xmm0, (\slot + 32)(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, (\slot + 40)(%rsp)
    mov     ST_PEER_COUNT(%r15), %rax
    mov     %rax, \slot(%rsp)
    mov     ST_TOPIC_COUNT(%r15), %rax
    shl     $(6), %rax
    mov     %rax, (\slot + 8)(%rsp)
    TABLE   %rsi, ST_PT_OFF
    shl     $(6), %rdi
    add     %rdi, %rsi
    TABLE   %rdi, ST_PEER_OFF
    lea     \slot(%rsp), %rdx
    SCR     %rcx, SC_LIST
    call    libp2p_candidates
    mov     \slot(%rsp), %rax
.endm

/*
 * gossipsub of the x86-64 core (/meshsub/1.1.0 with StrictNoSign, the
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
    imul    $P_SIZE, (%rsi), %rax
    add     ST_PEER_OFF(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_peer_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro PEER_AT slot
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_peer_at
    mov     (\slot + 8)(%rsp), %rax
    mov     \slot(%rsp), %rdi
    mov     (\slot + 16)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %rdx
    add     %r15, %rax
.endm

/* Invert an existing peer's relative record offset.
 * 184 * 0x3a6f4de9c = 32 modulo 2^37; extract product bits 5 through 36. */
LOCAL_FUNCTION libp2p_peer_idx
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    sub     ST_PEER_OFF(%rdi), %rax
    movabs  $0x3a6f4de9c, %rcx
    imul    %rcx, %rax
    shr     $5, %rax
    mov     %eax, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_peer_idx

/* Convert native addresses only in the caller, using two private aligned words. */
.macro PEER_IDX slot
    sub     %r15, %rdi
    mov     %rdi, \slot(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_peer_idx
    mov     (\slot + 8)(%rsp), %rax
.endm

/* Resolve a well-formed topic index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_topic_at
    UNWIND_END_PROLOGUE
    imul    $T_SIZE, (%rsi), %rax
    add     ST_TOPIC_OFF(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_topic_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro TOPIC_AT slot
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_topic_at
    mov     (\slot + 8)(%rsp), %rax
    mov     \slot(%rsp), %rdi
    mov     (\slot + 16)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %rdx
    add     %r15, %rax
.endm

.macro PARTIAL_PREDICATE callee, off
    mov     %rdi, \off(%rsp)
    mov     %rsi, (\off + 8)(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 16)(%rsp), %rdx
    call    \callee
    mov     (\off + 16)(%rsp), %rax
.endm

.macro SENDS_PARTIAL off
    PARTIAL_PREDICATE libp2p_sends_partial, \off
.endm

/* Invert an existing topic's relative record offset.
 * 456 * 0x2e08fb824 = 32 modulo 2^37; extract product bits 5 through 36. */
LOCAL_FUNCTION libp2p_topic_idx
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    sub     ST_TOPIC_OFF(%rdi), %rax
    movabs  $0x2e08fb824, %rcx
    imul    %rcx, %rax
    shr     $5, %rax
    mov     %eax, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_topic_idx

/* Convert native addresses only in the caller, using two private aligned words. */
.macro TOPIC_IDX slot
    sub     %r15, %rdi
    mov     %rdi, \slot(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_topic_idx
    mov     (\slot + 8)(%rsp), %rax
.endm

/* Resolve the configured peer-by-topic slot to a state-relative byte offset. */
LOCAL_FUNCTION libp2p_pt
    UNWIND_END_PROLOGUE
    mov     ST_TOPIC_COUNT(%rdi), %rax
    imul    (%rsi), %rax
    add     8(%rsi), %rax
    shl     $6, %rax
    add     ST_PT_OFF(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_pt

/* Use private aligned words in the caller's fixed frame. */
.macro PEER_TOPIC_AT slot
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 8)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 16)(%rsp), %rdx
    call    libp2p_pt
    mov     (\slot + 16)(%rsp), %rax
    mov     \slot(%rsp), %rdi
    mov     (\slot + 8)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %rdx
    add     %r15, %rax
.endm

/* The caller established the raw slice length. Use the existing comparison
 * workspace until the hash returns, then reuse it for comparisons. */
.macro HASH_PACKED work
    mov     %rsi, \work(%rsp)
    lea     (\work + 64)(%rsp), %rdx
    test    $(7), %rdi
    jz      9052f
    xor     %ecx, %ecx
9050:
    cmp     %rsi, %rcx
    jae     9051f
    movb    (%rdi,%rcx), %al
    movb    %al, (%rdx,%rcx)
    inc     %rcx
    jmp     9050b
9051:
    mov     %rdx, %rdi
9052:
    lea     \work(%rsp), %rsi
    lea     (\work + 8)(%rsp), %rdx
    call    libp2p_hash
    mov     (\work + 8)(%rsp), %rax
.endm

/* The entry base and byte field both have eight-byte alignment. */
.macro HASH_ENTRY base, count, bytes, result
    lea     \count(\base), %rsi
    lea     \bytes(\base), %rdi
    lea     \result(%rsp), %rdx
    call    libp2p_hash
    mov     \result(%rsp), %rax
.endm

/* libp2p_topic_find(state, key, index) -> status.
 * The key holds the byte count, cached hash and name. Inactive slots
 * have comparison width zero. Each live key includes its eight hash bytes. */
LOCAL_FUNCTION libp2p_topic_find
    UNWIND_END_PROLOGUE
    mov     ST_TOPIC_OFF(%rdi), %r8
    add     %rdi, %r8
    mov     ST_TOPIC_COUNT(%rdi), %r9
    mov     (%rsi), %r10
    add     $8, %r10
    xor     %edi, %edi
1:  cmp     %r9, %rdi
    je      8f
    mov     T_LEN(%r8), %rax
    add     $8, %rax
    imul    T_USED(%r8), %rax
    cmp     %r10, %rax
    jne     3f
    xor     %ecx, %ecx
2:  cmp     %r10, %rcx
    je      9f
    movzbl  8(%rsi,%rcx), %eax
    movzbl  T_HASH(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     3f
    inc     %rcx
    jmp     2b
3:  add     $T_SIZE, %r8
    inc     %rdi
    jmp     1b
8:  mov     $NONE, %rdi
9:  mov     %rdi, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_topic_find

/* Stage a possibly unaligned name in private storage, hash it, and
 * convert the returned table index to a transient slot pointer. */
.macro FIND_TOPIC work
    cmp     $LIBP2P_MAX_TOPIC, %rsi
    ja      9073f
    mov     %rsi, \work(%rsp)
    lea     (\work + 16)(%rsp), %rdx
    xor     %ecx, %ecx
9070:
    cmp     %rsi, %rcx
    jae     9071f
    movb    (%rdi,%rcx), %al
    movb    %al, (%rdx,%rcx)
    inc     %rcx
    jmp     9070b
9071:
    mov     %rdx, %rdi
    lea     \work(%rsp), %rsi
    lea     8(%rsi), %rdx
    call    libp2p_hash
    mov     %r15, %rdi
    lea     \work(%rsp), %rsi
    lea     272(%rsi), %rdx
    call    libp2p_topic_find
    mov     (\work + 272)(%rsp), %rax
    cmp     $NONE, %rax
    je      9073f
    imul    $T_SIZE, %rax, %rax
    add     ST_TOPIC_OFF(%r15), %rax
    add     %r15, %rax
    jmp     9074f
9073:
    xor     %eax, %eax
9074:
.endm

/* The input holds the length, hash, 256 name bytes and 168 zero bytes. */
LOCAL_FUNCTION libp2p_topic_get
    UNWIND_END_PROLOGUE
    mov     ST_TOPIC_OFF(%rdi), %r8
    add     %rdi, %r8
    mov     ST_TOPIC_COUNT(%rdi), %r9
    mov     (%rsi), %r10
    add     $8, %r10
    xor     %edi, %edi
1:  cmp     %r9, %rdi
    je      8f
    mov     T_LEN(%r8), %rax
    add     $8, %rax
    imul    T_USED(%r8), %rax
    cmp     %r10, %rax
    jne     3f
    xor     %ecx, %ecx
2:  cmp     %r10, %rcx
    je      9f
    movzbl  8(%rsi,%rcx), %eax
    movzbl  T_HASH(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     3f
    inc     %rcx
    jmp     2b
3:  add     $T_SIZE, %r8
    inc     %rdi
    jmp     1b
8:  mov     $NONE, %rdi
9:  cmp     $NONE, %rdi
    jne     7f
    imul    $T_SIZE, %r9, %rax
    sub     %rax, %r8
    xor     %edi, %edi
4:  cmp     %r9, %rdi
    je      8f
    mov     (%r8), %rax
    test    %rax, %rax
    je      5f
    add     $T_SIZE, %r8
    inc     %rdi
    jmp     4b
8:  mov     $NONE, %rdi
    jmp     7f
5:  mov     $1, %eax
    mov     %rax, (%r8)
    xor     %eax, %eax
    mov     %rax, 8(%r8)
    add     $16, %r8
    xor     %ecx, %ecx
6:  mov     (%rsi,%rcx), %rax
    mov     %rax, (%r8,%rcx)
    add     $8, %rcx
    cmp     $440, %rcx
    jne     6b
7:  mov     %rdi, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_topic_get
.p2align 4
.space 368

.macro GET_TOPIC work
    cmp     $LIBP2P_MAX_TOPIC, %rsi
    ja      9073f
    lea     (\work + 16)(%rsp), %rdx
    mov     $(424), %ecx
    xor     %eax, %eax
9069:
    sub     $(8), %rcx
    mov     %rax, (%rdx,%rcx)
    jne     9069b
    mov     %rsi, \work(%rsp)
    lea     (\work + 16)(%rsp), %rdx
    xor     %ecx, %ecx
9070:
    cmp     %rsi, %rcx
    jae     9071f
    movb    (%rdi,%rcx), %al
    movb    %al, (%rdx,%rcx)
    inc     %rcx
    jmp     9070b
9071:
    mov     %rdx, %rdi
    lea     \work(%rsp), %rsi
    lea     8(%rsi), %rdx
    call    libp2p_hash
    mov     %r15, %rdi
    lea     \work(%rsp), %rsi
    lea     440(%rsi), %rdx
    call    libp2p_topic_get
    mov     (\work + 440)(%rsp), %rax
    cmp     $NONE, %rax
    je      9073f
    imul    $T_SIZE, %rax, %rax
    add     ST_TOPIC_OFF(%r15), %rax
    add     %r15, %rax
    jmp     9074f
9073:
    xor     %eax, %eax
9074:
.endm

/* Keep the reviewed relative calls to the table helpers in range at their pinned offsets. */
.p2align 4
.space 144

/* Clear used when all retaining topic fields are zero, then return status. */
LOCAL_FUNCTION libp2p_topic_tidy
    UNWIND_END_PROLOGUE
    mov     T_FLAGS(%rdi), %rax
    or      T_PEERS(%rdi), %rax
    or      T_MESH(%rdi), %rax
    or      T_FANOUT(%rdi), %rax
    jnz     9f
    movq    $0, T_USED(%rdi)
9:
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_topic_tidy

/* Read the readiness fields of a bounded peer slot and write one Boolean word. */
LOCAL_FUNCTION libp2p_gs_ready
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    cmpl    $PS_CONNECTED, P_STATE(%rdi)
    jne     9f
    testq   $PF_GOSSIP, P_FLAGS(%rdi)
    jz      9f
    cmpq    $NONE, P_GS_OUT(%rdi)
    setne   %al
9:  mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_gs_ready

/* ---------------------------------------------------------------- Hash indexes of message IDs */

/* libp2p_idx_find(state, request, result) -> status.
 * Probe from the FNV home until an ID matches or a slot is vacant.
 * The caller stages a bounded ID and the four cache geometry words. */
LOCAL_FUNCTION libp2p_idx_find
    UNWIND_END_PROLOGUE
    mov     32(%rsi), %r9
1:  mov     (%rsi), %r8
    add     %rdi, %r8
    mov     (%r8,%r9,4), %r10d
    test    %r10, %r10
    jz      8f
    dec     %r10
    mov     24(%rsi), %r8
    imul    %r10, %r8
    add     16(%rsi), %r8
    add     %rdi, %r8
    mov     (%r8), %rax
    cmp     40(%rsi), %rax
    jne     4f
    xor     %ecx, %ecx
2:  cmp     40(%rsi), %rcx
    je      9f
    movzbl  48(%rsi,%rcx), %eax
    movzbl  8(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     4f
    inc     %rcx
    jmp     2b
4:  inc     %r9
    xor     %eax, %eax
    cmp     8(%rsi), %r9
    cmove   %rax, %r9
    jmp     1b
8:  mov     $NONE, %r10
9:  mov     %r10, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_idx_find

/* libp2p_seen_find(state, request, offset) -> status.
 * Convert the first matching index to a state-relative offset. */
LOCAL_FUNCTION libp2p_seen_find
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rsi, (%rsp)
    mov     %rdx, 8(%rsp)
    call    libp2p_idx_find
    mov     (%rsp), %rsi
    mov     8(%rsp), %rdx
    mov     (%rdx), %rcx
    mov     24(%rsi), %r8
    imul    %rcx, %r8
    add     16(%rsi), %r8
    cmp     $NONE, %rcx
    cmove   %rax, %r8
    mov     %r8, (%rdx)
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_seen_find

/* Preserve checked displacements across the cache helpers. */
.p2align 4
.space 96

/* libp2p_idx_add(index, request) -> status. The three u64 request words
 * are the slot count, full ID hash and zero-based entry number. */
LOCAL_FUNCTION libp2p_idx_add
    UNWIND_END_PROLOGUE
    mov     16(%rsi), %r8
    mov     8(%rsi), %rax
    mov     (%rsi), %rsi
    /* Reduce the hash one bit per round, avoiding variable-latency division. */
    xor     %edx, %edx
    mov     $64, %ecx
3:  mov     %rax, %r9
    shr     $63, %r9
    add     %rax, %rax
    lea     (%r9,%rdx,2), %rdx
    mov     %rdx, %r9
    sub     %rsi, %r9
    cmovae  %r9, %rdx
    dec     %rcx
    jne     3b
    inc     %r8d
1:  cmpl    $0, (%rdi,%rdx,4)
    je      2f
    inc     %rdx
    cmp     %rsi, %rdx
    jb      1b
    xor     %edx, %edx
    jmp     1b
2:  movl    %r8d, (%rdi,%rdx,4)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_idx_add

/* Shared code for index deletion. All operands use the core ABI. */
.macro IDX_DEL_BODY
    mov     (%rsi), %r8                     /* no hole yet */
    mov     8(%rsi), %r9
1:  imul    16(%rsi), %r9
    add     %rdx, %r9
    mov     (%r9), %r10
    add     $(8), %r9
    movabs  $(0xCBF29CE484222325), %rax
2:  test    %r10, %r10
    jz      3f
    movzbl  (%r9), %r11d
    xor     %r11, %rax
    movabs  $(0x100000001B3), %r11
    imul    %r11, %rax
    inc     %r9
    dec     %r10
    jmp     2b
3:  xor     %r9d, %r9d
    mov     $(64), %r10d
4:  mov     %rax, %r11
    shr     $(63), %r11
    add     %rax, %rax
    lea     (%r11,%r9,2), %r9
    mov     %r9, %r11
    sub     (%rsi), %r11
    cmovae  %r11, %r9
    dec     %r10
    jne     4b
    cmp     (%rsi), %r8
    jne     7f
    mov     %r9, %rcx                       /* target home */
5:  mov     (%rdi,%rcx,4), %r9d
    test    %r9, %r9
    jz      10f
    dec     %r9
    cmp     (%rsi), %r8
    jne     1b
    cmp     8(%rsi), %r9
    jne     6f
    mov     %rcx, %r8
6:  inc     %rcx
    cmp     (%rsi), %rcx
    jb      5b
    xor     %ecx, %ecx
    jmp     5b
7:  cmp     %rcx, %r8                       /* home outside (hole, position] */
    ja      8f
    cmp     %r8, %r9
    jbe     9f
    cmp     %rcx, %r9
    ja      9f
    jmp     6b
8:  cmp     %r8, %r9
    ja      6b
    cmp     %rcx, %r9
    jbe     6b
9:  mov     (%rdi,%rcx,4), %eax
    mov     %eax, (%rdi,%r8,4)
    mov     %rcx, %r8
    jmp     6b
10: cmp     (%rsi), %r8
    je      11f
    movl    $(0), (%rdi,%r8,4)
11: xor     %eax, %eax
    ret
.endm

.macro EMIT_SEEN_DROP_TAIL
/* libp2p_seen_drop_tail(index, request, entries, used) -> status.
 * The caller supplies the oldest entry number. Deletion cannot fail. */
LOCAL_FUNCTION libp2p_seen_drop_tail
    UNWIND_END_PROLOGUE
    mov     (%rcx), %rax
    test    %rax, %rax
    jnz     1f
    ret
1:  dec     %rax
    mov     %rax, (%rcx)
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

/* Preserve downstream checked call displacements. */
.p2align 4
.space 80

/* ---------------------------------------------------------------- Seen cache */

/* libp2p_seen_args(state, index_offset, slots, entries_offset, stride) -> status. */
LOCAL_FUNCTION libp2p_seen_args
    UNWIND_END_PROLOGUE
    mov     ST_SEEN_INDEX_OFF(%rdi), %rax
    mov     %rax, (%rsi)
    mov     ST_SEEN_COUNT(%rdi), %rax
    shl     $1, %rax
    mov     %rax, (%rdx)
    mov     ST_SEEN_OFF(%rdi), %rax
    mov     %rax, (%rcx)
    movq    $SN_SIZE, (%r8)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_seen_args

/* Keep the checked displacements past the relocated lookup. */
.p2align 4
.space 144

/* libp2p_seen_tail(state, entry_offset) -> status. Offset zero denotes an empty ring. */
LOCAL_FUNCTION libp2p_seen_tail
    UNWIND_END_PROLOGUE
    /* The signed displacement needs at most one capacity adjustment. */
    mov     ST_SEEN_USED(%rdi), %rcx
    mov     ST_SEEN_HEAD(%rdi), %rdx
    mov     ST_SEEN_COUNT(%rdi), %r8
    sub     %rcx, %rdx
    mov     %rdx, %rax
    sar     $63, %rax
    and     %r8, %rax
    add     %rax, %rdx
    imul    $SN_SIZE, %rdx, %rdx
    add     ST_SEEN_OFF(%rdi), %rdx
    neg     %rcx
    sar     $63, %rcx
    and     %rcx, %rdx
    mov     %rdx, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_seen_tail

/* libp2p_seen_add(state, request, entry) -> status.
 * The fixed request includes insertion and eviction descriptors and a
 * zero-padded ID. When full, the head is also the oldest occupied slot. */
LOCAL_FUNCTION libp2p_seen_add
    sub     $(40), %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     ST_SEEN_USED(%rdi), %rax
    cmp     ST_SEEN_COUNT(%rdi), %rax
    jb      1f
    lea     ST_SEEN_USED(%rdi), %rcx
    mov     ST_SEEN_OFF(%rdi), %rdx
    add     %rdi, %rdx
    add     (%rsi), %rdi
    add     $(32), %rsi
    call    libp2p_seen_drop_tail
1:  mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     (%rsi), %rdi
    add     $(8), %rsi
    call    libp2p_idx_add
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     24(%rsi), %rcx
    mov     %rcx, (%rdx)
    imul    $SN_SIZE, %rcx, %r8
    add     ST_SEEN_OFF(%rdi), %r8
    add     %rdi, %r8
    mov     56(%rsi), %rax
    mov     %rax, 0(%r8)
    mov     64(%rsi), %rax
    mov     %rax, 8(%r8)
    mov     72(%rsi), %rax
    mov     %rax, 16(%r8)
    mov     80(%rsi), %rax
    mov     %rax, 24(%r8)
    mov     88(%rsi), %rax
    mov     %rax, 32(%r8)
    mov     96(%rsi), %rax
    mov     %rax, 40(%r8)
    mov     104(%rsi), %rax
    mov     %rax, 48(%r8)
    mov     112(%rsi), %rax
    mov     %rax, 64(%r8)
    xor     %eax, %eax
    mov     %rax, 56(%r8)
    mov     %rax, 72(%r8)
    mov     %rax, 80(%r8)
    mov     %rax, 88(%r8)
    add     $(1), %rcx
    cmp     ST_SEEN_COUNT(%rdi), %rcx
    jb      2f
    xor     %ecx, %ecx
2:  mov     %rcx, ST_SEEN_HEAD(%rdi)
    mov     ST_SEEN_USED(%rdi), %rax
    add     $(1), %rax
    mov     %rax, ST_SEEN_USED(%rdi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(40), %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_seen_add
.p2align 4
.space 400

/* libp2p_seen_args_keep(layout, result): aligned two-word buffers.
   layout = {capacity, index offset}; result = {index offset, 2 * capacity}.
   Returns status zero. */
LOCAL_FUNCTION libp2p_seen_args_keep
    UNWIND_END_PROLOGUE
    mov     8(%rdi), %rax
    mov     (%rdi), %r8
    add     %r8, %r8
    mov     %rax, (%rsi)
    mov     %r8, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_seen_args_keep

/* libp2p_seen_expire(index, request, entries, used) -> status.
 * Refresh the oldest row number for each eviction. The request contains
 * slots, target, stride, head, capacity, now and TTL, in that order. */
LOCAL_FUNCTION libp2p_seen_expire
    sub     $(40), %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
1:  mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     24(%rsp), %rcx
    mov     (%rcx), %rax
    test    %rax, %rax
    jz      9f
    mov     24(%rsi), %r8
    mov     32(%rsi), %r9
    sub     %rax, %r8
    mov     %r8, %rax
    sar     $(63), %rax
    and     %r9, %rax
    add     %rax, %r8
    imul    $SN_SIZE, %r8, %rax
    add     %rdx, %rax
    mov     SN_TIME(%rax), %rax
    mov     48(%rsi), %r9
    add     %r9, %rax
    mov     40(%rsi), %r9
    cmp     %r9, %rax
    ja      9f
    mov     %r8, 8(%rsi)
    call    libp2p_seen_drop_tail
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(40), %rsp
    UNWIND_FREE 40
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
    mov     ST_MC_INDEX_OFF(%rdi), %rax
    mov     %rax, (%rsi)
    mov     ST_MC_COUNT(%rdi), %rax
    shl     $1, %rax
    mov     %rax, (%rdx)
    mov     ST_MC_OFF(%rdi), %rax
    mov     %rax, (%rcx)
    mov     ST_MC_STRIDE(%rdi), %rax
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_mc_args

/* libp2p_mc_find(state, request, offset) -> status.
 * Convert the first matching index to a state-relative offset. */
LOCAL_FUNCTION libp2p_mc_find
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rsi, (%rsp)
    mov     %rdx, 8(%rsp)
    call    libp2p_idx_find
    mov     (%rsp), %rsi
    mov     8(%rsp), %rdx
    mov     (%rdx), %rcx
    mov     24(%rsi), %r8
    imul    %rcx, %r8
    add     16(%rsi), %r8
    cmp     $NONE, %rcx
    cmove   %rax, %r8
    mov     %r8, (%rdx)
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_find

/* Keep the checked distances to later cache helpers. */
.p2align 4
.space 128

/* libp2p_mc_tail(state, result): writes the oldest entry offset and index. */
LOCAL_FUNCTION libp2p_mc_tail
    UNWIND_END_PROLOGUE
    /* The signed displacement needs at most one capacity adjustment. */
    mov     ST_MC_USED(%rdi), %rcx
    mov     ST_MC_HEAD(%rdi), %rdx
    mov     ST_MC_COUNT(%rdi), %r8
    sub     %rcx, %rdx
    mov     %rdx, %rax
    sar     $63, %rax
    and     %r8, %rax
    add     %rax, %rdx
    mov     ST_MC_STRIDE(%rdi), %rax
    imul    %rdx, %rax
    add     ST_MC_OFF(%rdi), %rax
    neg     %rcx
    sar     $63, %rcx
    and     %rcx, %rax
    and     %rcx, %rdx
    mov     %rax, (%rsi)
    mov     %rdx, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_mc_tail

/* libp2p_mc_drop_tail(state, request) -> status. The request holds the
 * payload offset, deletion triple (slots, victim, stride), and row offset. */
LOCAL_FUNCTION libp2p_mc_drop_tail
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     ST_MC_USED(%rdi), %rax
    test    %rax, %rax
    jz      9f
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    call    libp2p_heap_free
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rsi
    mov     32(%rsi), %rdx
    movq    $0, MC_USED(%rdi,%rdx)
    mov     ST_MC_USED(%rdi), %rax
    dec     %rax
    mov     %rax, ST_MC_USED(%rdi)
    mov     ST_MC_OFF(%rdi), %rdx
    add     %rdi, %rdx
    add     ST_MC_INDEX_OFF(%rdi), %rdi
    add     $8, %rsi
    call    libp2p_idx_del
9:  UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_drop_tail

/* The tail pair occupies words one and two until the caller packs the
 * deletion triple. Preserve its row offset in the last request word. */
.macro PACK_MC_DROP
    mov     MC_DATA(%rax), %rcx
    mov     %rcx, 32(%rsp)
    mov     40(%rsp), %rcx
    mov     %rcx, 64(%rsp)
    mov     ST_MC_COUNT(%r15), %rcx
    add     %rcx, %rcx
    mov     %rcx, 40(%rsp)
    mov     ST_MC_STRIDE(%r15), %rcx
    mov     %rcx, 56(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_mc_drop_tail
.endm

.macro DROP_MC_TAIL
    mov     %r15, %rdi
    lea     40(%rsp), %rsi
    call    libp2p_mc_tail
    mov     40(%rsp), %rax
    test    %rax, %rax
    jz      91f
    add     %r15, %rax
    PACK_MC_DROP
91:
.endm

/* libp2p_mc_put(state, request) -> status. The request includes views for
 * index insertion at +8 and eviction at +32, followed by the new row. */
LOCAL_FUNCTION libp2p_mc_put
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     ST_MC_USED(%rdi), %rax
    cmp     ST_MC_COUNT(%rdi), %rax
    jb      1f
    add     $(32), %rsi
    call    libp2p_mc_drop_tail
1:  mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     (%rsi), %rdi
    add     $(8), %rsi
    call    libp2p_idx_add
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     24(%rsi), %rcx
    mov     64(%rsi), %r8
    add     %rdi, %r8
    mov     72(%rsi), %rax
    mov     %rax, 0(%r8)
    mov     80(%rsi), %rax
    mov     %rax, 8(%r8)
    mov     88(%rsi), %rax
    mov     %rax, 16(%r8)
    mov     96(%rsi), %rax
    mov     %rax, 24(%r8)
    mov     104(%rsi), %rax
    mov     %rax, 32(%r8)
    mov     112(%rsi), %rax
    mov     %rax, 40(%r8)
    mov     120(%rsi), %rax
    mov     %rax, 48(%r8)
    mov     128(%rsi), %rax
    mov     %rax, 56(%r8)
    mov     136(%rsi), %rax
    mov     %rax, 64(%r8)
    mov     $1, %eax
    mov     %rax, MC_USED(%r8)
    mov     56(%rsi), %r9
    add     %r8, %r9
    add     $MC_TX, %r8
    xor     %eax, %eax
3:  mov     %rax, (%r8)
    add     $8, %r8
    cmp     %r9, %r8
    jne     3b
    add     $(1), %rcx
    cmp     ST_MC_COUNT(%rdi), %rcx
    jb      2f
    xor     %ecx, %ecx
2:  mov     %rcx, ST_MC_HEAD(%rdi)
    mov     ST_MC_USED(%rdi), %rax
    add     $(1), %rax
    mov     %rax, ST_MC_USED(%rdi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mc_put

/* Preserve previously checked relative branches across the cache group. */
.p2align 4
.space 544

.macro EMIT_MC_SHIFT
/* libp2p_mc_shift(state) -> status. Drop each expired cache row in order.
 * The private request holds payload, slots, victim, stride and row offset. */
LOCAL_FUNCTION libp2p_mc_shift
    sub     $(56), %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
1:  mov     (%rsp), %rdi
    mov     ST_MC_USED(%rdi), %rax
    test    %rax, %rax
    jz      9f
    mov     ST_MC_HEAD(%rdi), %r8
    mov     ST_MC_COUNT(%rdi), %r9
    sub     %rax, %r8
    mov     %r8, %rax
    sar     $(63), %rax
    and     %r9, %rax
    add     %rax, %r8
    mov     ST_MC_STRIDE(%rdi), %rcx
    mov     %r8, %rdx
    imul    %rcx, %rdx
    add     ST_MC_OFF(%rdi), %rdx
    lea     (%rdi,%rdx), %rsi
    mov     MC_WINDOW(%rsi), %rax
    add     ST_CONFIG+LIBP2P_CFG_MCACHE_LEN(%rdi), %rax
    cmp     ST_HEARTBEATS(%rdi), %rax
    ja      9f
    mov     MC_DATA(%rsi), %rax
    add     %r9, %r9
    mov     %rax, 8(%rsp)
    mov     %r9, 16(%rsp)
    mov     %r8, 24(%rsp)
    mov     %rcx, 32(%rsp)
    mov     %rdx, 40(%rsp)
    lea     8(%rsp), %rsi
    call    libp2p_mc_drop_tail
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(56), %rsp
    UNWIND_FREE 56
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
    mov     (%rsi), %rcx
    mov     8(%rsi), %r10
    mov     %rdx, %rsi
    mov     %rcx, %rdx
    shr     $5, %rdx                        /* word */
    and     $31, %rcx
    shl     $1, %rcx                        /* bit */
    mov     MC_TX(%rdi,%rdx,8), %r8
    mov     %r8, %r9
    shr     %cl, %r9
    and     $3, %r9
    mov     $3, %r11d
    cmp     %r11, %r10
    cmovae  %r11, %r10
    xor     %eax, %eax
    cmp     %r10, %r9
    jae     8f
    mov     $1, %eax
    shl     %cl, %rax
    add     %rax, %r8
    mov     %r8, MC_TX(%rdi,%rdx,8)
    mov     $1, %eax
8:  mov     %rax, (%rsi)
    xor     %eax, %eax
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
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rdx
    add     %rdi, %rdx
    mov     PD_DATA(%rdx), %rax
    movq    $(0), PD_DATA(%rdx)
    movl    $(0), PD_STATE(%rdx)
    mov     %rax, (%rsp)
    mov     %rsp, %rsi
    call    libp2p_heap_free
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_pend_free
.endm

/* libp2p_pend_status(actions, request) -> status: MESSAGE_STATUS for the application. */
.macro EMIT_PEND_STATUS
LOCAL_FUNCTION libp2p_pend_status
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     $LIBP2P_ACT_STATUS_SIZE, %ecx
    mov     (%rsi), %r9
    add     %rdx, %r8
    sub     %r8, %rax
    cmp     %rcx, %rax
    jb      8f
    mov     8(%rsi), %rax
    mov     16(%rsi), %rsi
    add     %rdi, %r8
    add     %rcx, %rdx
    mov     %rdx, LIBP2P_BL_COUNT(%rdi)
    mov     %rcx, LIBP2P_ACT_SIZE(%r8)
    mov     %r9, LIBP2P_ACT_KIND(%r8)
    mov     %rax, LIBP2P_ACT_HANDLE(%r8)
    mov     %rsi, LIBP2P_ACT_STATUS(%r8)
    xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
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
    mov     $LIBP2P_PROMISES, %ecx
    mov     $NONE, %r8
1:  cmp     $0, %rcx
    je      9f
    mov     (%rsi), %rax
    cmp     %r8, %rax
    je      2f
    add     $PR_SIZE, %rsi
    sub     $1, %rcx
    jmp     1b
2:
    mov     0(%rdi), %rax
    mov     %rax, 0(%rsi)
    mov     8(%rdi), %rax
    mov     56(%rdi), %r9
    add     %r9, %rax
    mov     %rax, 8(%rsi)
    mov     16(%rdi), %rax
    mov     %rax, 16(%rsi)
    mov     24(%rdi), %rax
    mov     %rax, 24(%rsi)
    mov     32(%rdi), %rax
    mov     %rax, 32(%rsi)
    mov     40(%rdi), %rax
    mov     %rax, 40(%rsi)
    mov     48(%rdi), %rax
    mov     %rax, 48(%rsi)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_promise_add

/* libp2p_rpc_control(peer index, p, n): a ControlMessage: ihave (1), iwant (2), graft (3), prune (4), idontwant (5), extensions (6). */
.macro EMIT_RPC_CONTROL
LOCAL_FUNCTION libp2p_rpc_control
    ENTER   64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
1:  mov     %rbp, %rdi
    mov     %r12, %rsi
    PB_NEXT 32, %rbp
    cmp     $(1), %rax
    jne     9f
    mov     %r8, %rbp
    cmp     $(2), %rcx
    jne     1b
    mov     %rdx, %r9
    mov     %rdi, %rdx
    mov     %rbx, %rdi
    cmp     $(1), %r9
    jne     2f
    call    libp2p_ctl_ihave
    jmp     1b
2:  cmp     $(2), %r9
    jne     3f
    call    libp2p_ctl_iwant
    jmp     1b
3:  cmp     $(3), %r9
    jne     4f
    call    libp2p_ctl_graft
    jmp     1b
4:  cmp     $(4), %r9
    jne     5f
    mov     %rsi, %rdi
    and     $(7), %rsi
    and     $(-8), %rdi
    mov     %rsi, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     ST_TOPIC_COUNT(%r15), %r8
    mov     %r8, 48(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_PRUNE_BACKOFF_MS)(%r15), %r9
    mov     %r9, 56(%rsp)
    mov     SC_NOW(%r14), %r9
    mov     %r9, 64(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_SCORING)(%r15), %r9
    mov     %r9, 72(%rsp)
    lea     32(%rsp), %rsi
    TABLE   %rdx, ST_TOPIC_OFF
    TABLE   %rcx, ST_PT_OFF
    imul    %rbx, %r8
    shl     $(6), %r8
    add     %r8, %rcx
    call    libp2p_ctl_prune
    jmp     1b
5:  cmp     $(5), %r9
    jne     6f
    PEER_AT 32
    mov     %rax, %r13
    DW_RING 32
    mov     %rax, %rdx
    mov     48(%rsp), %rdi
    mov     %rdi, %rcx
    and     $(-8), %rdi
    and     $(7), %rcx
    mov     %rcx, 32(%rsp)
    mov     56(%rsp), %rcx
    mov     %rcx, 40(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(%r15), %rcx
    mov     %rcx, 48(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_MAX_IDONTWANT_MESSAGES)(%r15), %rcx
    mov     %rcx, 56(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_MAX_IDONTWANT_LENGTH)(%r15), %rcx
    mov     %rcx, 64(%rsp)
    mov     ST_HEARTBEATS(%r15), %rcx
    mov     %rcx, 72(%rsp)
    mov     P_DW_HEAD(%r13), %rcx
    mov     %rcx, 80(%rsp)
    mov     P_DW_COUNT(%r13), %rcx
    mov     %rcx, 88(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_ctl_idontwant
    mov     80(%rsp), %rcx
    mov     %rcx, P_DW_HEAD(%r13)
    mov     88(%rsp), %rcx
    mov     %rcx, P_DW_COUNT(%r13)
    jmp     1b
6:  cmp     $(6), %r9
    jne     1b
    PEER_AT 32
    mov     %rax, %r13
    mov     %rsi, %rdi
    and     $(-8), %rdi
    and     $(7), %rsi
    mov     %rsi, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     P_FLAGS(%r13), %rax
    mov     %rax, 48(%rsp)
    movq    $(1), 56(%rsp)
    mov     P_BEHAVIOUR(%r13), %rax
    mov     %rax, 64(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_ctl_extensions
    mov     48(%rsp), %rax
    mov     %rax, P_FLAGS(%r13)
    mov     64(%rsp), %rax
    mov     %rax, P_BEHAVIOUR(%r13)
    jmp     1b
9:  LEAVE   64
END_FUNCTION libp2p_rpc_control
.endm

.p2align 4
.space 160

/* Keep the reviewed GossipInReady call displacements. */
.p2align 4
.space 112

/* libp2p_promise_keep(message, table) -> status.
 * Compare exactly the declared ID bytes, accumulating all differences.
 * Clear every matching peer field, leaving all other bytes intact. */
LOCAL_FUNCTION libp2p_promise_keep
    UNWIND_END_PROLOGUE
    mov     $LIBP2P_PROMISES, %ecx
    mov     $NONE, %r8
    mov     (%rdi), %rdx
1:  cmp     $0, %rcx
    je      9f
    mov     (%rsi), %rax
    cmp     %r8, %rax
    je      5f
    mov     PR_ID_LEN(%rsi), %rax
    cmp     %rdx, %rax
    jne     5f
    mov     $0, %r9d
    mov     $0, %r10d
2:  cmp     %rdx, %r9
    je      4f
    movzbl  8(%rdi,%r9), %eax
    movzbl  PR_ID(%rsi,%r9), %r11d
    xor     %r11, %rax
    or      %rax, %r10
    add     $1, %r9
    jmp     2b
4:  cmp     $0, %r10
    jne     5f
    mov     %r8, (%rsi)
5:  add     $PR_SIZE, %rsi
    sub     $1, %rcx
    jmp     1b
9:  xor     %eax, %eax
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
    mov     (%rsi), %rsi
    mov     ST_PROMISE_OFF(%rdi), %rax
    add     %rdi, %rax
    mov     $LIBP2P_PROMISES, %ecx
1:  test    %rcx, %rcx
    jz      9f
    cmp     PR_PEER(%rax), %rsi
    jne     2f
    movq    $NONE, PR_PEER(%rax)
2:  add     $PR_SIZE, %rax
    dec     %rcx
    jmp     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_promise_drop_peer

/* ---------------------------------------------------------------- IDONTWANT */

/* Pass the peer index and get a relative ring offset using two local words. */
.macro DW_RING slot
    mov     %rdi, \slot(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_dw_ring
    mov     (\slot + 8)(%rsp), %rax
    add     %r15, %rax
.endm

/* libp2p_dw_ring(state, peerIndexIn, offsetOut) -> status. */
LOCAL_FUNCTION libp2p_dw_ring
    UNWIND_END_PROLOGUE
    mov     (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(%rdi), %rax
    imul    (%rsi), %rax
    lea     (%rax,%rax,2), %rax
    shl     $4, %rax
    add     ST_DW_OFF(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_dw_ring

/* libp2p_dontwant(state, id, request) -> status.
 * Replace the peer index in word 0 with membership. Word 1 holds ID length. */
LOCAL_FUNCTION libp2p_dontwant
    UNWIND_END_PROLOGUE
    mov     (ST_CONFIG + LIBP2P_CFG_DONTWANT_SLOTS)(%rdi), %r9
    mov     (%rdx), %r8
    imul    %r9, %r8
    mov     $DW_SIZE, %eax
    imul    %rax, %r8
    add     ST_DW_OFF(%rdi), %r8
    add     %rdi, %r8
1:  test    %r9, %r9
    jz      8f
    mov     DW_ID_LEN(%r8), %rax
    cmp     8(%rdx), %rax
    jne     4f
    mov     ST_HEARTBEATS(%rdi), %rax
    sub     DW_HB(%r8), %rax
    cmp     (ST_CONFIG + LIBP2P_CFG_DONTWANT_TTL)(%rdi), %rax
    jae     4f
    xor     %ecx, %ecx
2:  cmp     8(%rdx), %rcx
    je      7f
    movzbl  (%rsi,%rcx), %eax
    movzbl  DW_ID(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     4f
    inc     %rcx
    jmp     2b
4:  add     $DW_SIZE, %r8
    dec     %r9
    jmp     1b
8:  xor     %r10d, %r10d
    jmp     9f
7:  mov     $1, %r10d
9:  mov     %r10, (%rdx)
    xor     %eax, %eax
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
.space 144

/* libp2p_gs_push(state, request) -> status. Consume the chunk once.
 * On a miss, the first request word is already HeapFree's argument. */
LOCAL_FUNCTION libp2p_gs_push
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    add     %rdi, %rax
    mov     (%rax), %rcx
    shr     $32, %rcx
    cmp     $PS_CONNECTED, %rcx
    jne     8f
    mov     P_FLAGS(%rax), %rcx
    test    $PF_GOSSIP, %rcx
    jz      8f
    mov     P_GS_OUT(%rax), %rcx
    cmp     $NONE, %rcx
    je      8f
    mov     ST_STREAM_OFF(%rdi), %rax
    imul    $S_SIZE, %rcx, %rcx
    add     %rcx, %rax
    add     %rdi, %rax
    mov     S_Q_BYTES(%rax), %rcx
    mov     (ST_CONFIG + LIBP2P_CFG_STREAM_QUEUE)(%rdi), %rdx
    cmp     %rdx, %rcx
    ja      8f
    mov     (%rsi), %rdx
    lea     (%rdi,%rdx), %r8
    mov     (CH_LEN - HB_HEADER)(%r8), %r8
    add     %r8, %rcx
    mov     S_Q_TAIL(%rax), %r9
    cmp     $NONE, %r9
    je      1f
    add     %rdi, %r9
    jmp     2f
1:  lea     S_Q_HEAD(%rax), %r9
2:  mov     %rdx, (%r9)
    mov     %rdx, S_Q_TAIL(%rax)
    mov     %rcx, S_Q_BYTES(%rax)
    movq    $1, 8(%rsi)
    xor     %eax, %eax
    jmp     9f
8:  movq    $0, 8(%rsi)
    call    libp2p_heap_free
9:
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_push

/* Convert the peer pointer to an offset and recover the queue flag. */
.macro PUSH_CHUNK
    sub     %r15, %rdi
    mov     %rsi, 32(%rsp)
    mov     %rdi, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gs_push
    mov     40(%rsp), %rax
.endm

/* Prepare the type-2 key and append the two counted prefixes. */
.macro PB_HEAD_CALL off
    shl     $3, %rsi
    add     $2, %rsi
    PB_PAIR_CALL \off, libp2p_pb_head
.endm

/* libp2p_gs_rpc(state, request) -> status.
 * Input words 2 and 3 are the value size and protobuf field. Return the
 * chunk and value offsets in words 0 and 1 and the RPC size in word 4. */
.macro EMIT_GS_RPC
LOCAL_FUNCTION libp2p_gs_rpc
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     16(%rsi), %rdx
    mov     %rdx, %rcx
    add     $(1), %rcx
1:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     1b
    mov     %rcx, 32(%rsi)
    mov     %rcx, %rdx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_alloc
    mov     8(%rsp), %rsi
    mov     (%rsi), %rdx
    test    %rdx, %rdx
    jz      7f
    mov     (%rsp), %rdi
    add     $(24), %rdx
    add     %rdi, %rdx
    mov     32(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     24(%rsi), %rcx
    shl     $(3), %rcx
    add     $(2), %rcx
    mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     16(%rsi), %rcx
5:  cmp     $(128), %rcx
    jb      6f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     5b
6:  mov     %cl, (%rdx)
    add     $(1), %rdx
    sub     %rdi, %rdx
7:  mov     %rdx, 8(%rsi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_rpc
.endm

.p2align 4
.space 208
.macro RESERVE_RPC
    mov     %rdx, 48(%rsp)
    mov     %rcx, 56(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gs_rpc
    mov     32(%rsp), %rdx
    mov     40(%rsp), %rax
    test    %rax, %rax
    jz      9f
    add     %r15, %rax
.endm

/* libp2p_gs_send_sub(state, request) -> status.
 * Words 0..4 are RPC workspace, 5..6 peer and topic offsets, 7 subscribe,
 * 8 requestsPartial and 9 supportsSendingPartial, each gated by subscribe. */
LOCAL_FUNCTION libp2p_gs_send_sub
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     48(%rsi), %rdx
    add     %rdi, %rdx
    mov     T_LEN(%rdx), %rdx
    mov     %rdx, %rcx
    add     $(1), %rcx
1:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     1b
    mov     64(%rsi), %rdx
    add     %rdx, %rcx
    add     %rdx, %rcx
    mov     72(%rsi), %rdx
    add     %rdx, %rcx
    add     %rdx, %rcx
    mov     56(%rsi), %rdx
    add     $(1), %rcx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    mov     %rcx, 16(%rsi)
    mov     $(1), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    movb    $(8), (%rdx)
    add     $(1), %rdx
    mov     56(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    movb    $(18), (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rcx
5:  cmp     $(128), %rcx
    jb      6f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     5b
6:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rax
    add     $(T_NAME), %rcx
7:  test    %rax, %rax
    jz      8f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     7b
8:  mov     64(%rsi), %rcx
    test    %rcx, %rcx
    jz      10f
    movb    $(24), (%rdx)
    add     $(1), %rdx
    mov     %cl, (%rdx)
    add     $(1), %rdx
10: mov     72(%rsi), %rcx
    test    %rcx, %rcx
    jz      11f
    movb    $(32), (%rdx)
    add     $(1), %rdx
    mov     %cl, (%rdx)
    add     $(1), %rdx
11: mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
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
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_PARTIAL_MESSAGES)(%rdi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     $(4), %edx
    mov     %rdx, 16(%rsi)
    mov     $(3), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    movb    $(0x32), (%rdx)
    movb    $(2), 1(%rdx)
    movb    $(0x50), 2(%rdx)
    movb    $(1), 3(%rdx)
    mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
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
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     $(0), %ecx
1:  mov     48(%rsi), %rdx
    test    %rdx, %rdx
    jz      12f
    mov     56(%rsi), %rdx
    add     %rdx, %rcx
    add     $(1), %rcx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    add     $(24), %rsi
    jmp     1b
12: mov     8(%rsp), %rsi
    mov     %rcx, 16(%rsi)
    mov     $(10), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    mov     16(%rsp), %rdi
5:  mov     48(%rsi), %rcx
    test    %rcx, %rcx
    jz      8f
    mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     56(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     64(%rsi), %rcx
    add     %rdi, %rcx
    mov     56(%rsi), %rax
10:  test    %rax, %rax
    jz      11f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     10b
11: add     $(24), %rsi
    jmp     5b
8:  mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_partial
.endm
.p2align 4
.space 112

/* libp2p_gs_send_msg(state, request) -> status.
 * Words 0..4 are RPC workspace, 5..6 peer and topic offsets, 7 data
 * length and 8 state-relative data offset. Word 1 receives acceptance. */
LOCAL_FUNCTION libp2p_gs_send_msg
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     48(%rsi), %rdx
    add     %rdi, %rdx
    mov     T_LEN(%rdx), %rdx
    mov     %rdx, %rcx
    add     $(1), %rcx
1:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     1b
    mov     56(%rsi), %rdx
    add     %rdx, %rcx
    add     $(1), %rcx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    mov     %rcx, 16(%rsi)
    mov     $(2), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    movb    $(18), (%rdx)
    add     $(1), %rdx
    mov     56(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     64(%rsi), %rcx
    add     %rdi, %rcx
    mov     56(%rsi), %rax
10:  test    %rax, %rax
    jz      11f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     10b
11: movb    $(34), (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rcx
5:  cmp     $(128), %rcx
    jb      6f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     5b
6:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rax
    add     $(T_NAME), %rcx
7:  test    %rax, %rax
    jz      8f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     7b
8:  mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_msg
.p2align 4
.space 144


/* libp2p_gs_send_graft(state, request) -> status.
 * Words 5 and 6 hold peer and topic offsets. Word 7 saves the ControlGraft
 * length across the RPC allocation. Queueing consumes the filled chunk. */
LOCAL_FUNCTION libp2p_gs_send_graft
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     48(%rsi), %rdx
    add     %rdi, %rdx
    mov     T_LEN(%rdx), %rdx
    mov     %rdx, %rcx
    add     $(1), %rcx
1:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     1b
    mov     %rcx, 56(%rsi)
    mov     %rcx, %rdx
    add     $(1), %rcx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    mov     %rcx, 16(%rsi)
    mov     $(3), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    movb    $(26), (%rdx)
    add     $(1), %rdx
    mov     56(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    movb    $(10), (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rcx
5:  cmp     $(128), %rcx
    jb      6f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     5b
6:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rax
    add     $(T_NAME), %rcx
7:  test    %rax, %rax
    jz      8f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     7b
8:  mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_graft
.p2align 4
.space 192

/* libp2p_gs_send_prune(state, request) -> status.
 * Words 5 and 6 hold peer and topic offsets. Word 7 saves the ControlPrune
 * length across the RPC allocation. Word 8 holds backoff seconds. */
LOCAL_FUNCTION libp2p_gs_send_prune
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     48(%rsi), %rdx
    add     %rdi, %rdx
    mov     T_LEN(%rdx), %rdx
    mov     %rdx, %rcx
    add     $(1), %rcx
1:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     1b
    mov     64(%rsi), %rdx
    add     $(1), %rcx
10:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     10b
    mov     %rcx, 56(%rsi)
    mov     %rcx, %rdx
    add     $(1), %rcx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    mov     %rcx, 16(%rsi)
    mov     $(3), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    movb    $(34), (%rdx)
    add     $(1), %rdx
    mov     56(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    movb    $(10), (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rcx
5:  cmp     $(128), %rcx
    jb      6f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     5b
6:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     48(%rsi), %rcx
    add     %rdi, %rcx
    mov     T_LEN(%rcx), %rax
    add     $(T_NAME), %rcx
7:  test    %rax, %rax
    jz      8f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     7b
8:  movb    $(24), (%rdx)
    add     $(1), %rdx
    mov     64(%rsi), %rcx
11:  cmp     $(128), %rcx
    jb      12f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     11b
12:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_prune
.p2align 4
.space 272

/* libp2p_gs_send_ids(state, request) returns status zero after an
 * IHAVE, IWANT or IDONTWANT send attempt. The control header names
 * the total encoded length of the following topic and ID fields.
 * A zero offset suppresses copying for the control header only. */
LOCAL_FUNCTION libp2p_gs_send_ids
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdi, 16(%rsp)
    mov     $(0), %ecx
    mov     56(%rsi), %rdx
    add     %rdx, %rcx
    add     $(1), %rcx
2:  add     $(1), %rcx
    shr     $(7), %rdx
    test    %rdx, %rdx
    jnz     2b
    mov     %rcx, 16(%rsi)
    mov     $(3), %edx
    mov     %rdx, 24(%rsi)
    call    libp2p_gs_rpc
    mov     8(%rsp), %rsi
    mov     8(%rsi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (%rsp), %rdi
    add     %rdi, %rdx
    mov     16(%rsp), %rdi
5:  mov     48(%rsi), %rcx
    test    %rcx, %rcx
    jz      8f
    mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     56(%rsi), %rcx
3:  cmp     $(128), %rcx
    jb      4f
    mov     %rcx, %rax
    or      $(128), %rax
    mov     %al, (%rdx)
    add     $(1), %rdx
    shr     $(7), %rcx
    jmp     3b
4:  mov     %cl, (%rdx)
    add     $(1), %rdx
    mov     64(%rsi), %rcx
    test    %rcx, %rcx
    jz      11f
    add     %rdi, %rcx
    mov     56(%rsi), %rax
10:  test    %rax, %rax
    jz      11f
    movzbl  (%rcx), %r8d
    mov     %r8b, (%rdx)
    add     $(1), %rcx
    add     $(1), %rdx
    sub     $(1), %rax
    jmp     10b
11: add     $(24), %rsi
    jmp     5b
8:  mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     40(%rsi), %rcx
    mov     %rcx, 8(%rsi)
    call    libp2p_gs_push
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_send_ids
.p2align 4
.space 432

/* Convert 1..8192 local pointer pairs to portable descriptors. The
 * inbound path borrows SC_LIST, leaving the current plaintext live.
 * The two top-level paths use the idle Noise staging area instead. */
.macro SEND_IDS kind, area
    sub     %r15, %rdi
.if \kind == 1
    mov     %rsi, %r11
.endif
    SCR     %rsi, \area
    mov     %rdi, 40(%rsi)
    movq    $(\kind * 8 + 2), 48(%rsi)
    movq    $0, 64(%rsi)
    lea     72(%rsi), %r8
.if \kind == 1
    movq    $10, (%r8)
    mov     T_LEN(%r11), %r9
    lea     T_NAME(%r11), %rax
    sub     %r15, %rax
    mov     %r9, 8(%r8)
    mov     %rax, 16(%r8)
    add     $24, %r8
    lea     3(%r9), %rdi
    cmp     $128, %r9
    sbb     $0, %rdi
    mov     $18, %r10d
.else
    xor     %edi, %edi
    mov     $10, %r10d
.endif
81: mov     (%rdx), %rax
    mov     8(%rdx), %r9
    add     $16, %rdx
    sub     %r15, %rax
    mov     %r10, (%r8)
    mov     %r9, 8(%r8)
    mov     %rax, 16(%r8)
    add     $24, %r8
    lea     2(%rdi,%r9), %rdi
    dec     %rcx
    jnz     81b
    mov     %rdi, 56(%rsi)
    movq    $0, (%r8)
    mov     %r15, %rdi
    call    libp2p_gs_send_ids
.endm


/* libp2p_gs_idontwant(state, request) -> status.
 * The request gives length, excluded peer offset, first subscription
 * offset, row stride and partial suppression mask, then a field list
 * at +48. Visit ready subscribed mesh peers in increasing index order. */
.macro EMIT_GS_IDONTWANT
LOCAL_FUNCTION libp2p_gs_idontwant
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     (ST_CONFIG + LIBP2P_CFG_IDONTWANT_THRESHOLD)(%rdi), %rax
    test    %rax, %rax
    je      9f
    cmp     %rax, (%rsi)
    jb      9f
    mov     ST_PEER_COUNT(%rdi), %rdx
    mov     ST_PEER_OFF(%rdi), %rcx
    mov     16(%rsi), %r8
1:  test    %rdx, %rdx
    je      9f
    cmp     8(%rsi), %rcx
    je      8f
    lea     (%rdi,%rcx), %r9
    mov     (%r9), %rax
    shr     $(32), %rax
    cmp     $(1), %rax
    jne     8f
    mov     P_FLAGS(%r9), %r10
    mov     %r10, %rax
    and     $(PF_IDONTWANT + PF_GOSSIP), %rax
    cmp     $(PF_IDONTWANT + PF_GOSSIP), %rax
    jne     8f
    cmpq    $-1, P_GS_OUT(%r9)
    je      8f
    mov     (%rdi,%r8), %r11
    mov     %r11, %rax
    and     $(3), %rax
    cmp     $(3), %rax
    jne     8f
    shr     $(2), %r10
    and     %r11, %r10
    and     32(%rsi), %r10
    jne     8f
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
    mov     %r8, 32(%rsp)
    add     $(48), %rsi
    mov     %rcx, 40(%rsi)
    call    libp2p_gs_send_ids
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     24(%rsp), %rcx
    mov     32(%rsp), %r8
8:  add     24(%rsi), %r8
    add     $P_SIZE, %rcx
    sub     $(1), %rdx
    jmp     1b
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_gs_idontwant
.p2align 4
.space 272
.endm
.p2align 4
.space 368

.p2align 4

.include "gossip_in.s"
.include "heartbeat.s"
.include "score.s"
