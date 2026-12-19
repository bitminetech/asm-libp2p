/*
 * The node of the x86-64 core: the state layout, libp2p_state_size,
 * libp2p_init, libp2p_step, event checks and timers. Included by libp2p.s.
 */

/* ---------------------------------------------------------------- Layout */

/* Branch to fail unless lo <= reg <= hi. Uses r11; reg is not r11. */
.macro RANGE reg, lo, hi, fail
    movabs  $\lo, %r11
    cmp     %r11, \reg
    jb      \fail
    movabs  $\hi, %r11
    cmp     %r11, \reg
    ja      \fail
.endm

/* reg = reg aligned up to a multiple of 8. */
.macro ALIGN8 reg
    add     $7, \reg
    and     $-8, \reg
.endm

/*
 * libp2p_layout(config, tables) -> rax status, rdx the state size. Checks the
 * config and writes the table offsets and counts at tables (the ST_TABLES
 * fields), in this order: connections, streams, peers, topics, peer x
 * topic, seen, seen index, message cache, its index, pending, promises,
 * protocols, IDONTWANT rings, heap; with QUIC on, then the asm-quic stream
 * and connection maps, the asm-quic event and action lists, and the
 * asm-quic state, whose config quic_state_size checks.
 * rbx config, rbp tables, r12 offset, r13 connections then other counts;
 * X23 streams, X24 peers, X25 topics, X26 protocols. The asm-quic Config at
 * 32(%rsp), its state size at 32 + QUIC_CFG_SIZE.
 */
LOCAL_FUNCTION libp2p_layout
    ENTER   0, (QUIC_CFG_SIZE + 16)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    cmpq    $LIBP2P_CFG_FIXED, LIBP2P_CFG_SIZE(%rbx)
    jb      80f
    mov     LIBP2P_CFG_KEY_TYPE(%rbx), %rax
    RANGE   %rax, 1, 2, 80f
    mov     LIBP2P_CFG_MUXERS(%rbx), %rax
    RANGE   %rax, 1, 3, 80f
    mov     LIBP2P_CFG_MAX_CONNECTIONS(%rbx), %r13
    RANGE   %r13, 1, 65536, 80f
    mov     LIBP2P_CFG_MAX_STREAMS(%rbx), %rax
    RANGE   %rax, 1, 1048576, 80f
    mov     %rax, X23(%rsp)
    mov     LIBP2P_CFG_MAX_PEERS(%rbx), %rax
    cmp     %r13, %rax
    jb      80f
    RANGE   %rax, 1, 65535, 80f
    mov     %rax, X24(%rsp)
    mov     LIBP2P_CFG_MAX_TOPICS(%rbx), %rax
    RANGE   %rax, 1, 4096, 80f
    mov     %rax, X25(%rsp)
    mov     LIBP2P_CFG_HEAP_SIZE(%rbx), %rax
    RANGE   %rax, 65536, 0x10000000000, 80f
    lea     -1(%rax), %rcx
    test    %rcx, %rax
    jnz     80f
    mov     LIBP2P_CFG_SEEN_CAPACITY(%rbx), %rax
    RANGE   %rax, 1, 16777216, 80f
    mov     LIBP2P_CFG_MCACHE_CAPACITY(%rbx), %rax
    RANGE   %rax, 1, 1048576, 80f
    mov     LIBP2P_CFG_PENDING_CAPACITY(%rbx), %rax
    RANGE   %rax, 1, 1048576, 80f
    mov     LIBP2P_CFG_SEND_WINDOW(%rbx), %rax
    RANGE   %rax, 131072, 0x40000000, 80f
    mov     LIBP2P_CFG_MAX_RPC(%rbx), %rax
    RANGE   %rax, 1024, 0x40000000, 80f
    mov     LIBP2P_CFG_MAX_DATA(%rbx), %rcx
    cmp     %rax, %rcx
    ja      80f
    mov     LIBP2P_CFG_STREAM_QUEUE(%rbx), %rax
    RANGE   %rax, 65536, 0x40000000, 80f
    cmpq    $0, LIBP2P_CFG_HANDSHAKE_MS(%rbx)
    je      80f
    cmpq    $0, LIBP2P_CFG_VALIDATION_MS(%rbx)
    je      80f
    mov     LIBP2P_CFG_D(%rbx), %rax        /* gossipsub degrees */
    RANGE   %rax, 1, 64, 80f
    mov     LIBP2P_CFG_D_LOW(%rbx), %rcx
    cmp     %rax, %rcx
    ja      80f
    mov     LIBP2P_CFG_D_HIGH(%rbx), %rdx
    cmp     %rax, %rdx
    jb      80f
    RANGE   %rdx, 1, 64, 80f
    mov     LIBP2P_CFG_D_LAZY(%rbx), %r8
    RANGE   %r8, 0, 64, 80f
    mov     LIBP2P_CFG_D_SCORE(%rbx), %r8
    cmp     %rdx, %r8
    ja      80f
    mov     LIBP2P_CFG_D_OUT(%rbx), %r8
    cmp     %rcx, %r8
    ja      80f
    cmpq    $0, LIBP2P_CFG_HEARTBEAT_MS(%rbx)
    je      80f
    mov     LIBP2P_CFG_MCACHE_LEN(%rbx), %rax
    RANGE   %rax, 1, 64, 80f
    mov     LIBP2P_CFG_MCACHE_GOSSIP(%rbx), %rcx
    cmp     %rax, %rcx
    ja      80f
    cmpq    $0, LIBP2P_CFG_SEEN_TTL_MS(%rbx)
    je      80f
    mov     LIBP2P_CFG_MAX_IHAVE_LENGTH(%rbx), %rax
    RANGE   %rax, 0, 8192, 80f
    mov     LIBP2P_CFG_AGENT_LEN(%rbx), %rax
    RANGE   %rax, 0, 64, 80f
    mov     LIBP2P_CFG_PV_LEN(%rbx), %rax
    RANGE   %rax, 0, 32, 80f
    mov     LIBP2P_CFG_SCORING(%rbx), %rax
    RANGE   %rax, 0, 1, 80f
    test    %rax, %rax
    jz      1f
    cmpq    $0, LIBP2P_CFG_DECAY_INTERVAL_MS(%rbx)
    je      80f
1:  mov     LIBP2P_CFG_GOSSIPSUB_V12(%rbx), %rax    /* gossipsub v1.2 */
    RANGE   %rax, 0, 1, 80f
    mov     LIBP2P_CFG_DONTWANT_SLOTS(%rbx), %rax
    RANGE   %rax, 0, 4096, 80f
    test    %rax, %rax
    jz      11f
    cmpq    $0, LIBP2P_CFG_DONTWANT_TTL(%rbx)
    je      80f
11: mov     LIBP2P_CFG_GOSSIPSUB_V13(%rbx), %rax    /* gossipsub v1.3: needs v1.2 */
    RANGE   %rax, 0, 1, 80f
    test    %rax, %rax
    jz      12f
    cmpq    $0, LIBP2P_CFG_GOSSIPSUB_V12(%rbx)
    je      80f
12: mov     LIBP2P_CFG_PARTIAL_MESSAGES(%rbx), %rcx /* partial messages: need v1.3 */
    RANGE   %rcx, 0, 1, 80f
    cmp     %rax, %rcx
    ja      80f
    mov     LIBP2P_CFG_QUIC(%rbx), %rax     /* QUIC: off, on, or on and accepting */
    cmp     $(LIBP2P_QUIC_ON | LIBP2P_QUIC_ACCEPT), %rax
    ja      80f
    cmp     $LIBP2P_QUIC_ACCEPT, %rax
    je      80f
    test    %rax, %rax
    jz      13f
    mov     LIBP2P_CFG_QUIC_WINDOW(%rbx), %rax
    RANGE   %rax, 65536, 0x40000000, 80f
13:

    /* The protocols part. */
    mov     LIBP2P_CFG_PROTOCOLS_COUNT(%rbx), %r9
    RANGE   %r9, 0, 64, 80f
    mov     %r9, X26(%rsp)
    test    %r9, %r9
    jz      3f
    mov     LIBP2P_CFG_PROTOCOLS(%rbx), %rax
    test    $7, %rax
    jnz     80f
    cmp     $LIBP2P_CFG_FIXED, %rax
    jb      80f
    imul    $LIBP2P_PROTO_SIZE, %r9, %rcx
    add     %rax, %rcx
    cmp     LIBP2P_CFG_SIZE(%rbx), %rcx
    ja      80f
    add     %rbx, %rax
2:  mov     LIBP2P_PROTO_LEN(%rax), %rcx
    RANGE   %rcx, 1, LIBP2P_MAX_PROTOCOL, 80f
    lea     LIBP2P_PROTO_BYTES(%rax), %rdx
21: movzbl  (%rdx), %r8d
    inc     %rdx
    cmp     $10, %r8d
    je      80f
    dec     %rcx
    jnz     21b
    add     $LIBP2P_PROTO_SIZE, %rax
    dec     %r9
    jnz     2b

    /* The tables. */
3:  mov     $ST_FIXED, %r12d
    ALIGN8  %r12
    mov     %r12, (ST_CONN_OFF - ST_TABLES)(%rbp)
    mov     %r13, (ST_CONN_COUNT - ST_TABLES)(%rbp)
    imul    $C_SIZE, %r13, %rax
    add     %rax, %r12
    mov     %r12, (ST_STREAM_OFF - ST_TABLES)(%rbp)
    mov     X23(%rsp), %rax
    mov     %rax, (ST_STREAM_COUNT - ST_TABLES)(%rbp)
    imul    $S_SIZE, %rax, %rax
    add     %rax, %r12
    mov     %r12, (ST_PEER_OFF - ST_TABLES)(%rbp)
    mov     X24(%rsp), %rax
    mov     %rax, (ST_PEER_COUNT - ST_TABLES)(%rbp)
    imul    $P_SIZE, %rax, %rax
    add     %rax, %r12
    mov     %r12, (ST_TOPIC_OFF - ST_TABLES)(%rbp)
    mov     X25(%rsp), %rax
    mov     %rax, (ST_TOPIC_COUNT - ST_TABLES)(%rbp)
    imul    $T_SIZE, %rax, %rax
    add     %rax, %r12
    mov     %r12, (ST_PT_OFF - ST_TABLES)(%rbp)
    mov     X24(%rsp), %rax
    imul    X25(%rsp), %rax
    imul    $PT_SIZE, %rax, %rax
    add     %rax, %r12
    mov     LIBP2P_CFG_SEEN_CAPACITY(%rbx), %r13
    mov     %r12, (ST_SEEN_OFF - ST_TABLES)(%rbp)
    mov     %r13, (ST_SEEN_COUNT - ST_TABLES)(%rbp)
    imul    $SN_SIZE, %r13, %rax
    add     %rax, %r12
    mov     %r12, (ST_SEEN_INDEX_OFF - ST_TABLES)(%rbp)
    lea     (%r12,%r13,8), %r12             /* 2 x capacity u32 */
    mov     LIBP2P_CFG_MCACHE_CAPACITY(%rbx), %r13
    mov     %r12, (ST_MC_OFF - ST_TABLES)(%rbp)
    mov     %r13, (ST_MC_COUNT - ST_TABLES)(%rbp)
    mov     X24(%rsp), %rax                 /* 2 bits for each peer, in u64 words */
    add     $31, %rax
    shr     $5, %rax
    shl     $3, %rax
    add     $MC_TX, %rax
    mov     %rax, (ST_MC_STRIDE - ST_TABLES)(%rbp)
    imul    %r13, %rax
    add     %rax, %r12
    mov     %r12, (ST_MC_INDEX_OFF - ST_TABLES)(%rbp)
    lea     (%r12,%r13,8), %r12
    mov     LIBP2P_CFG_PENDING_CAPACITY(%rbx), %r13
    mov     %r12, (ST_PEND_OFF - ST_TABLES)(%rbp)
    mov     %r13, (ST_PEND_COUNT - ST_TABLES)(%rbp)
    imul    $PD_SIZE, %r13, %rax
    add     %rax, %r12
    mov     %r12, (ST_PROMISE_OFF - ST_TABLES)(%rbp)
    add     $(LIBP2P_PROMISES * PR_SIZE), %r12
    mov     %r12, (ST_PROTO_OFF - ST_TABLES)(%rbp)
    mov     X26(%rsp), %rax
    mov     %rax, (ST_PROTO_COUNT - ST_TABLES)(%rbp)
    imul    $LIBP2P_PROTO_SIZE, %rax, %rax
    add     %rax, %r12
    mov     %r12, (ST_DW_OFF - ST_TABLES)(%rbp)
    mov     LIBP2P_CFG_DONTWANT_SLOTS(%rbx), %rax
    imul    X24(%rsp), %rax
    imul    $DW_SIZE, %rax, %rax
    add     %rax, %r12
    add     $63, %r12                       /* the heap, at a multiple of 64 */
    and     $-64, %r12
    mov     LIBP2P_CFG_HEAP_SIZE(%rbx), %rax
    mov     %r12, (ST_HEAP_OFF - ST_TABLES)(%rbp)
    mov     %rax, (ST_HEAP_SIZE - ST_TABLES)(%rbp)
    add     %rax, %r12
    mov     %r12, (ST_QMAP_OFF - ST_TABLES)(%rbp)
    cmpq    $0, LIBP2P_CFG_QUIC(%rbx)
    jne     4f
    mov     %r12, (ST_QCMAP_OFF - ST_TABLES)(%rbp)  /* QUIC off: the parts are empty */
    mov     %r12, (ST_QEV_OFF - ST_TABLES)(%rbp)
    mov     %r12, (ST_QACT_OFF - ST_TABLES)(%rbp)
    movq    $0, (ST_QUIC_OFF - ST_TABLES)(%rbp)
    mov     %r12, %rdx
    jmp     5f
4:  mov     LIBP2P_CFG_MAX_STREAMS(%rbx), %rax  /* the asm-quic stream map: u32 each */
    lea     (%r12,%rax,4), %r12
    ALIGN8  %r12
    mov     %r12, (ST_QCMAP_OFF - ST_TABLES)(%rbp)
    mov     LIBP2P_CFG_MAX_CONNECTIONS(%rbx), %rax
    lea     (%r12,%rax,4), %r12
    ALIGN8  %r12
    mov     %r12, (ST_QEV_OFF - ST_TABLES)(%rbp)
    add     $(LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS), %r12
    mov     %r12, (ST_QACT_OFF - ST_TABLES)(%rbp)
    add     $(LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS), %r12
    add     $63, %r12                       /* the asm-quic state, at a multiple of 64 */
    and     $-64, %r12
    mov     %r12, (ST_QUIC_OFF - ST_TABLES)(%rbp)
    mov     %rbx, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_quic_config
    lea     32(%rsp), %rdi
    lea     (32 + QUIC_CFG_SIZE)(%rsp), %rsi
    CALL_GLOBAL quic_state_size
    test    %rax, %rax
    jnz     80f
    mov     (32 + QUIC_CFG_SIZE)(%rsp), %rdx
    add     %r12, %rdx
5:  mov     $LIBP2P_OK, %eax
    jmp     99f
80: mov     $LIBP2P_INVALID_CONFIG, %eax
    xor     %edx, %edx
99: LEAVE   0, (QUIC_CFG_SIZE + 16)
END_FUNCTION libp2p_layout

/* ---------------------------------------------------------------- libp2p_state_size */

/* libp2p_state_size(config, size) -> status: the bytes of the state for the config. */
FUNCTION libp2p_state_size
    ENTER   0, TABLES_ROOM
    mov     %rsi, %rbx
    lea     32(%rsp), %rsi
    call    libp2p_layout
    test    %rax, %rax
    jnz     9f
    mov     %rdx, (%rbx)
9:  LEAVE   0, TABLES_ROOM
END_FUNCTION libp2p_state_size

/* ---------------------------------------------------------------- libp2p_init */

/*
 * libp2p_init(config, state) -> status. Checks the config, the state size
 * and the private key; then builds the state: keys, peer ID, the static
 * Noise key and its signature, empty tables, one free heap block, timers;
 * with QUIC on, the asm-quic maps and lists, and the asm-quic state with a
 * seed from the DRBG.
 * rbx config, rbp state, r12 the state size needed, r13 the public key
 * length, X23 the heap offset. Extra: 32(%rsp) the tables (then the
 * asm-quic Config), 32 + IN_KEY the public key, 32 + IN_BL the entropy
 * ByteList.
 */
.set IN_KEY, TABLES_ROOM
.set IN_BL, IN_KEY + 48
.set IN_FRAME, IN_BL + 64
FUNCTION libp2p_init
    ENTER   160, IN_FRAME
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rsi, %r15
    lea     32(%rsp), %rsi
    call    libp2p_layout
    test    %rax, %rax
    jnz     99f
    mov     %rdx, %r12
    mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    cmp     %r12, ST_SIZE(%rbp)
    jb      99f
    cmpq    $LIBP2P_KEY_SECP256K1, LIBP2P_CFG_KEY_TYPE(%rbx)    /* the public key, on the stack first */
    jne     1f
    lea     LIBP2P_CFG_PRIVATE_KEY(%rbx), %rdi
    lea     (32 + IN_KEY)(%rsp), %rsi
    CALL_GLOBAL crypto_secp256k1_public_key
    mov     %rax, %rcx
    mov     $LIBP2P_INVALID_KEY, %eax
    test    %rcx, %rcx
    jnz     99f
    mov     $33, %r13d
    jmp     2f
1:  lea     LIBP2P_CFG_PRIVATE_KEY(%rbx), %rdi
    lea     (32 + IN_KEY)(%rsp), %rsi
    CALL_GLOBAL crypto_ed25519_public_key
    mov     $32, %r13d

    /* Commit: zero all but the heap, then fill in. */
2:  mov     (32 + ST_HEAP_OFF - ST_TABLES)(%rsp), %rax
    mov     %rax, X23(%rsp)
    lea     8(%rbp), %rdi
    lea     -8(%rax), %rsi
    ZERO_RANGE (40 + IN_FRAME), %rbp, ST_SIZE(%rbp)
    movq    $LIBP2P_STATE_VERSION, ST_VERSION(%rbp)
    lea     ST_TABLES(%rbp), %rdi
    lea     32(%rsp), %rsi
    mov     $(ST_TABLES_END - ST_TABLES), %edx
    COPY_PACKED (40 + IN_FRAME)
    lea     ST_CONFIG(%rbp), %rdi
    mov     %rbx, %rsi
    mov     $LIBP2P_CFG_FIXED, %edx
    COPY_DIRECT (40 + IN_FRAME), %rbp, %rbx, ST_TABLES_END, LIBP2P_CFG_FIXED
    mov     LIBP2P_CFG_NOW(%rbx), %rax
    mov     %rax, ST_NOW(%rbp)
    mov     ST_PROTO_COUNT(%rbp), %rdx          /* the protocols */
    imul    $LIBP2P_PROTO_SIZE, %rdx, %rdx
    mov     ST_PROTO_OFF(%rbp), %rdi
    add     %rbp, %rdi
    mov     LIBP2P_CFG_PROTOCOLS(%rbx), %rsi
    add     %rbx, %rsi
    COPY_PACKED (40 + IN_FRAME)
    movq    $56, (32 + IN_BL)(%rsp)             /* DRBG key = SHA-256(entropy) */
    movq    $LIBP2P_BL_FIXED, (32 + IN_BL + 8)(%rsp)
    movq    $32, (32 + IN_BL + 16)(%rsp)
    lea     (32 + IN_BL + 24)(%rsp), %rdi
    lea     LIBP2P_CFG_ENTROPY(%rbx), %rsi
    mov     $32, %edx
    COPY_PACKED (40 + IN_FRAME)
    lea     (32 + IN_BL)(%rsp), %rdi
    lea     ST_DRBG_KEY(%rbp), %rsi
    CALL_GLOBAL crypto_sha256
    mov     LIBP2P_CFG_KEY_TYPE(%rbx), %rax
    mov     %rax, ST_KEY_TYPE(%rbp)
    lea     ST_PRIVATE_KEY(%rbp), %rdi
    lea     LIBP2P_CFG_PRIVATE_KEY(%rbx), %rsi
    mov     $32, %edx
    COPY_DIRECT (40 + IN_FRAME), %rbp, %rbx, ST_TABLES_END, LIBP2P_CFG_FIXED
    lea     ST_PUBLIC_KEY(%rbp), %rdi
    lea     (32 + IN_KEY)(%rsp), %rsi
    mov     %r13, %rdx
    COPY_PACKED (40 + IN_FRAME)
    mov     %r13, ST_PUBLIC_LEN(%rbp)
    lea     32(%rsp), %rdi                     /* copied table scratch now holds the slice */
    mov     %r13, (%rdi)
    movq    $0, 8(%rdi)
    lea     ST_PUBLIC_KEY(%rbp), %rsi
    lea     ST_PEER_ID_LEN(%rbp), %rdx
    call    libp2p_peer_id
    lea     ST_NOISE_PRIV(%rbp), %rsi           /* the static Noise key */
    nop                                     /* retain the following linked call offsets */
    lea     ST_DRBG_KEY(%r15), %rdi
    call    libp2p_random
    lea     ST_NOISE_PRIV(%rbp), %rdi
    lea     421b(%rip), %rsi
    lea     ST_NOISE_PUB(%rbp), %rdx
    CALL_GLOBAL crypto_x25519
    call    libp2p_sign_static
    mov     ST_PROMISE_OFF(%rbp), %rax          /* promises: no peer */
    add     %rbp, %rax
    mov     $LIBP2P_PROMISES, %ecx
3:  movq    $NONE, PR_PEER(%rax)
    add     $PR_SIZE, %rax
    dec     %rcx
    jnz     3b
    lea     ST_HEAP_FREE(%rbp), %rax            /* the heap: one free block */
    mov     $ST_HEAP_ORDERS, %ecx
4:  movq    $NONE, (%rax)
    add     $8, %rax
    dec     %rcx
    jnz     4b
    bsf     ST_HEAP_SIZE(%rbp), %rcx
    mov     X23(%rsp), %rdx
    add     %rbp, %rdx
    movl    %ecx, HB_ORDER(%rdx)
    movl    $1, HB_FREE(%rdx)
    movq    $NONE, HB_NEXT(%rdx)
    movq    $NONE, HB_PREV(%rdx)
    movq    $0, ST_HEAP_FREE(%rbp,%rcx,8)
    mov     ST_NOW(%rbp), %rax                  /* timers */
    mov     (ST_CONFIG + LIBP2P_CFG_HEARTBEAT_MS)(%rbp), %rcx
    add     %rax, %rcx
    mov     %rcx, ST_HEARTBEAT_AT(%rbp)
    mov     (ST_CONFIG + LIBP2P_CFG_DECAY_INTERVAL_MS)(%rbp), %rcx
    add     %rax, %rcx
    mov     %rcx, ST_DECAY_AT(%rbp)
    cmpq    $0, ST_QUIC_OFF(%rbp)               /* QUIC: maps, lists, the asm-quic state */
    je      6f
    mov     ST_QMAP_OFF(%rbp), %rax
    add     %rbp, %rax
    mov     ST_QEV_OFF(%rbp), %rcx
    add     %rbp, %rcx
5:  cmp     %rcx, %rax
    jae     51f
    movq    $NONE, (%rax)
    add     $8, %rax
    jmp     5b
51: mov     ST_QEV_OFF(%rbp), %rax
    add     %rbp, %rax
    movq    $(LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS), LIBP2P_BL_SIZE(%rax)
    movq    $LIBP2P_BL_FIXED, LIBP2P_BL_OFFSET(%rax)
    movq    $0, LIBP2P_BL_COUNT(%rax)
    mov     ST_QACT_OFF(%rbp), %rax
    add     %rbp, %rax
    movq    $(LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS), LIBP2P_BL_SIZE(%rax)
    movq    $LIBP2P_BL_FIXED, LIBP2P_BL_OFFSET(%rax)
    movq    $0, LIBP2P_BL_COUNT(%rax)
    mov     ST_QUIC_OFF(%rbp), %rax
    mov     %r12, %rcx
    sub     %rax, %rcx
    mov     %rcx, (%rbp,%rax)                   /* the size of the asm-quic state */
    mov     %rbx, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_quic_config
    lea     (32 + QUIC_CFG_SEED)(%rsp), %rsi
    nop                                     /* retain the following linked call offsets */
    lea     ST_DRBG_KEY(%r15), %rdi
    call    libp2p_random
    lea     32(%rsp), %rdi
    mov     ST_QUIC_OFF(%rbp), %rsi
    add     %rbp, %rsi
    CALL_GLOBAL quic_init
6:  mov     $LIBP2P_OK, %eax
99: LEAVE   160, IN_FRAME
END_FUNCTION libp2p_init

/* ---------------------------------------------------------------- Event checks */

/* libp2p_check_event(event, extent, state) -> 0 if valid, 2 otherwise.
 * extent is the number of accessible event bytes. Check the record size
 * before loading the kind and check each kind's minimum before its fields.
 * The remaining byte budget rounds down after each variable part.
 * The three address-bearing events use the shared address check. */
LOCAL_FUNCTION libp2p_check_event
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     0(%rsi), %rax
    cmp     $16, %rax
    jb      1520f
    mov     0(%rdi), %rcx
    cmp     %rcx, %rax
    jb      1520f
    cmp     $24, %rcx
    jb      1520f
    mov     %rcx, %rax
    and     $7, %rax
    cmp     $0, %rax
    jne     1520f
    mov     8(%rdi), %r8
1308:  /* ACCEPTED */
    cmp     $1, %r8
    jne     1312f
    cmp     $56, %rcx
    jb      1520f
    jmp     1526f
1312:  /* CONNECTED */
    cmp     $2, %r8
    jne     1315f
    jmp     1523f
1315:  /* DIAL_FAILED */
    cmp     $3, %r8
    jne     1319f
    cmp     $32, %rcx
    jb      1520f
    jmp     1523f
1319:  /* RECEIVED */
    cmp     $4, %r8
    jne     1327f
    cmp     $32, %rcx
    jb      1520f
    mov     24(%rdi), %rax
    cmp     $65537, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $32, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1327:  /* SENT */
    cmp     $5, %r8
    jne     1331f
    cmp     $32, %rcx
    jb      1520f
    jmp     1523f
1331:  /* CLOSED */
    cmp     $6, %r8
    jne     1335f
    cmp     $32, %rcx
    jb      1520f
    jmp     1523f
1335:  /* DIAL */
    cmp     $7, %r8
    jne     1347f
    cmp     $128, %rcx
    jb      1520f
    mov     56(%rdi), %rax
    cmp     $49, %rax
    jae     1520f
    mov     112(%rdi), %rax
    cmp     $2, %rax
    jae     1520f
    cmp     $0, %rax
    je      1345f
    mov     1520(%rdx), %rax
    cmp     $0, %rax
    je      1520f
1345:  /* dialAddr */
    jmp     1526f
1347:  /* DISCONNECT */
    cmp     $8, %r8
    jne     1350f
    jmp     1523f
1350:  /* OPEN_STREAM */
    cmp     $9, %r8
    jne     1375f
    cmp     $40, %rcx
    jb      1520f
    mov     32(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $5, %rax
    jae     1520f
    mov     %rdi, %r10
    add     $40, %r10
    mov     %rcx, %r9
    sub     $40, %r9
1358:  /* protocol */
    cmp     $136, %r9
    jb      1520f
    mov     0(%r10), %r8
    cmp     $1, %r8
    jb      1520f
    cmp     $129, %r8
    jae     1520f
    mov     %r10, %rsi
    add     $8, %rsi
1364:  /* letter */
    movzbl  0(%rsi), %edx
    cmp     $10, %rdx
    je      1520f
    add     $1, %rsi
    sub     $1, %r8
    cmp     $0, %r8
    jne     1364b
    add     $136, %r10
    sub     $136, %r9
    sub     $1, %rax
    cmp     $0, %rax
    jne     1358b
    jmp     1523f
1375:  /* STREAM_WRITE */
    cmp     $10, %r8
    jne     1382f
    cmp     $32, %rcx
    jb      1520f
    mov     24(%rdi), %rax
    mov     %rcx, %r9
    sub     $32, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1382:  /* STREAM_CLOSE */
    cmp     $11, %r8
    jne     1385f
    jmp     1523f
1385:  /* STREAM_RESET */
    cmp     $12, %r8
    jne     1388f
    jmp     1523f
1388:  /* SUBSCRIBE */
    cmp     $13, %r8
    jne     1396f
    mov     16(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $24, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1396:  /* UNSUBSCRIBE */
    cmp     $14, %r8
    jne     1404f
    mov     16(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $24, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1404:  /* PUBLISH */
    cmp     $15, %r8
    jne     1422f
    cmp     $72, %rcx
    jb      1520f
    mov     16(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $33, %rax
    jae     1520f
    mov     56(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $72, %r9
    cmp     %rax, %r9
    jb      1520f
    sub     %rax, %r9
    and     $-8, %r9
    mov     696(%rdx), %r10
    mov     64(%rdi), %rax
    cmp     %rax, %r10
    jb      1520f
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1422:  /* MESSAGE_ID */
    cmp     $16, %r8
    jne     1429f
    cmp     $64, %rcx
    jb      1520f
    mov     24(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $33, %rax
    jae     1520f
    jmp     1523f
1429:  /* VALIDATION */
    cmp     $17, %r8
    jne     1436f
    cmp     $32, %rcx
    jb      1520f
    mov     24(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $4, %rax
    jae     1520f
    jmp     1523f
1436:  /* APP_SCORE */
    cmp     $18, %r8
    jne     1440f
    cmp     $32, %rcx
    jb      1520f
    jmp     1523f
1440:  /* TOPIC_PARAMS */
    cmp     $19, %r8
    jne     1449f
    cmp     $160, %rcx
    jb      1520f
    mov     16(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $160, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1449:  /* PARTIAL_SUBSCRIBE */
    cmp     $20, %r8
    jne     1464f
    cmp     $32, %rcx
    jb      1520f
    mov     16(%rdi), %rax
    cmp     $4, %rax
    jae     1520f
    cmp     $0, %rax
    je      1457f
    mov     1216(%rdx), %rax
    cmp     $0, %rax
    je      1520f
1457:  /* partialName */
    mov     24(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $32, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1464:  /* PARTIAL_PEERS */
    cmp     $21, %r8
    jne     1472f
    mov     16(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $24, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1472:  /* PARTIAL_SEND */
    cmp     $22, %r8
    jne     1497f
    cmp     $56, %rcx
    jb      1520f
    mov     24(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $56, %r9
    cmp     %rax, %r9
    jb      1520f
    mov     688(%rdx), %r10
    sub     %rax, %r9
    and     $-8, %r9
    mov     32(%rdi), %rax
    cmp     %rax, %r10
    jb      1520f
    cmp     %rax, %r9
    jb      1520f
    sub     %rax, %r9
    and     $-8, %r9
    mov     40(%rdi), %rax
    cmp     %rax, %r10
    jb      1520f
    cmp     %rax, %r9
    jb      1520f
    sub     %rax, %r9
    and     $-8, %r9
    mov     48(%rdi), %rax
    cmp     %rax, %r10
    jb      1520f
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1497:  /* PARTIAL_SCORE */
    cmp     $23, %r8
    jne     1509f
    cmp     $40, %rcx
    jb      1520f
    mov     24(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $3, %rax
    jae     1520f
    mov     32(%rdi), %rax
    cmp     $1, %rax
    jb      1520f
    cmp     $257, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $40, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1523f
1509:  /* DATAGRAM */
    cmp     $24, %r8
    jne     1520f
    cmp     $64, %rcx
    jb      1520f
    mov     1520(%rdx), %rax
    cmp     $0, %rax
    je      1520f
    cmp     $65601, %rcx
    jae     1520f
    mov     56(%rdi), %rax
    cmp     $65536, %rax
    jae     1520f
    mov     %rcx, %r9
    sub     $64, %r9
    cmp     %rax, %r9
    jb      1520f
    jmp     1526f
1520:  /* bad */
    mov     $2, %eax
    jmp     1529f
1523:  /* ok */
    mov     $0, %eax
    jmp     1529f
1526:  /* address */
    add     $24, %rdi
    call    libp2p_check_addr
1529:  /* done */
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_check_event

/* libp2p_check_addr(addr) -> 0 for IPv4/IPv6 and a 16-bit port, 2 otherwise. */
LOCAL_FUNCTION libp2p_check_addr
    UNWIND_END_PROLOGUE
    mov     LIBP2P_ADDR_FAMILY(%rdi), %rcx
    mov     LIBP2P_ADDR_PORT(%rdi), %rdx
    and     $-3, %rcx
    xor     $4, %rcx
    shr     $16, %rdx
    xor     %eax, %eax
    or      %rdx, %rcx
    setne   %al
    add     %eax, %eax
    ret
END_FUNCTION libp2p_check_addr

/*
 * libp2p_event_room(state, event, result) -> status.
 * Write the maximum action bytes handling the event may need. DATAGRAM
 * writes 0 when the QUIC event list fits the record, or all ones to defer.
 * The fixed one-word output always fits under the call contract.
 */
LOCAL_FUNCTION libp2p_event_room
    UNWIND_END_PROLOGUE
    mov     LIBP2P_EV_KIND(%rsi), %rcx
    cmp     $LIBP2P_EVENT_DATAGRAM, %rcx
    jne     7f
    mov     ST_QEV_OFF(%rdi), %r9
    add     %rdi, %r9
    mov     LIBP2P_BL_SIZE(%r9), %r10
    sub     $LIBP2P_BL_FIXED, %r10
    sub     LIBP2P_BL_COUNT(%r9), %r10
    xor     %r8d, %r8d
    mov     $-1, %rcx
    cmp     LIBP2P_EV_SIZE(%rsi), %r10
    cmovb   %rcx, %r8
    jmp     3f
7:  cmp     $LIBP2P_EVENT_RECEIVED, %rcx
    jne     1f
    mov     LIBP2P_EV_COUNT(%rsi), %r8
    shl     $4, %r8
    add     $64, %r8
    jmp     3f
1:  cmp     $LIBP2P_EVENT_PARTIAL_PEERS, %rcx
    jne     11f
    mov     ST_PEER_COUNT(%rdi), %r8
    shl     $4, %r8
    add     $(LIBP2P_ACT_PL_TOPIC + LIBP2P_MAX_TOPIC), %r8
    jmp     3f
11: cmp     $LIBP2P_EVENT_CLOSED, %rcx
    je      2f
    cmp     $LIBP2P_EVENT_DIAL_FAILED, %rcx
    je      2f
    cmp     $LIBP2P_EVENT_DISCONNECT, %rcx
    je      2f
    mov     $1024, %r8d
    jmp     3f
2:  mov     $16384, %r8d
3:  mov     %r8, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_event_room

/* ---------------------------------------------------------------- libp2p_step */

/*
 * libp2p_step(state, tick, events, scratch, actions, result) -> status.
 * Checks the scratch size, the action room and every event first; on error
 * nothing changes. Then takes the time (never below the last), reseeds the
 * DRBG, frees the RPC blocks of the last step's PARTIAL actions, and
 * handles events in order while the room for their actions lasts;
 * result gets the count handled. Then the timers, the drain of queued
 * bytes into SEND actions, and WAKEUP last.
 * r15 state, r14 scratch, rbx tick, rbp events, r12 actions, r13 result,
 * X23 event position, X24 events end, X25 events handled, X26 room needed.
 */
FUNCTION libp2p_step
    ENTER   16
    mov     %rdi, %r15
    mov     %rsi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r14
    mov     %r8, %r12
    mov     %r9, %r13
    mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    movabs  $SC_TOTAL, %rcx
    cmp     %rcx, SC_SIZE(%r14)
    jb      99f
    movabs  $(LIBP2P_ACTIONS_MIN + LIBP2P_BL_FIXED), %rcx
    cmp     %rcx, LIBP2P_BL_SIZE(%r12)
    jb      99f
    mov     LIBP2P_BL_OFFSET(%rbp), %rax
    add     %rbp, %rax
    mov     %rax, X23(%rsp)
    add     LIBP2P_BL_COUNT(%rbp), %rax
    mov     %rax, X24(%rsp)
1:  mov     X23(%rsp), %rdi
    cmp     X24(%rsp), %rdi
    jae     2f
    jmp     910f
911: call   libp2p_check_event
    mov     %rax, %rcx
    mov     $LIBP2P_INVALID_EVENT, %eax
    test    %rcx, %rcx
    jnz     99f
    mov     X23(%rsp), %rax
    add     LIBP2P_EV_SIZE(%rax), %rax
    mov     %rax, X23(%rsp)
    jmp     1b

    /* Commit. */
2:  mov     LIBP2P_TICK_NOW(%rbx), %rax
    mov     ST_NOW(%r15), %rcx
    cmp     %rcx, %rax
    cmovb   %rcx, %rax
    mov     %rax, ST_NOW(%r15)
    mov     %rax, SC_NOW(%r14)
    add     $60000, %rax
    mov     %rax, SC_WAKE(%r14)
    mov     %r12, SC_ACTIONS(%r14)
    movq    $ACTIONS_RESERVE, SC_RESERVE(%r14)
    xor     %rax, %rax
    mov     %rax, LIBP2P_BL_COUNT(%r12)
    mov     $LIBP2P_BL_FIXED, %al
    mov     %rax, LIBP2P_BL_OFFSET(%r12)
    lea     LIBP2P_TICK_ENTROPY(%rbx), %rdi
    lea     ST_DRBG_KEY(%r15), %rsi
    call    libp2p_reseed
    mov     %r15, %rdi
    call    libp2p_free_kept
    cmpq    $0, ST_QUIC_OFF(%r15)           /* QUIC: the tick of asm-quic, then the actions it gave */
    je      21f
    SCR     %rdi, SC_QTICK
    mov     LIBP2P_TICK_US(%rbx), %rax
    mov     %rax, QUIC_TICK_NOW(%rdi)
    mov     LIBP2P_TICK_UNIX(%rbx), %rax
    mov     %rax, QUIC_TICK_UNIX(%rdi)
    lea     QUIC_TICK_ENTROPY(%rdi), %rsi
    nop                                     /* retain the following linked call offsets */
    lea     ST_DRBG_KEY(%r15), %rdi
    call    libp2p_random
    call    libp2p_quic_actions
21:

    /* The events, while their room lasts. */
    mov     LIBP2P_BL_OFFSET(%rbp), %rax
    add     %rbp, %rax
    mov     %rax, X23(%rsp)
    movq    $0, X25(%rsp)
3:  mov     X23(%rsp), %rdi
    cmp     X24(%rsp), %rdi
    jae     5f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    lea     X26(%rsp), %rdx
    call    libp2p_event_room
    ACTION_ROOM 32
    cmp     X26(%rsp), %rax
    jb      4f
    mov     X23(%rsp), %rdi
    call    libp2p_event
    mov     X23(%rsp), %rax
    add     LIBP2P_EV_SIZE(%rax), %rax
    mov     %rax, X23(%rsp)
    incq    X25(%rsp)
    jmp     3b
4:  WAKE_AT_FIELD %r14, SC_NOW              /* events left: the next step is due now */

    /* Timers, the drain, WAKEUP. */
5:  mov     X25(%rsp), %rax
    mov     %rax, LIBP2P_RESULT_ACCEPTED(%r13)
    call    libp2p_timers
    cmpq    $0, ST_QUIC_OFF(%r15)
    je      51f
    call    libp2p_quic_pump
51: call    libp2p_drain
    movq    $0, SC_RESERVE(%r14)
    mov     $LIBP2P_ACTION_WAKEUP, %edi
    mov     $LIBP2P_ACT_WAKEUP_SIZE, %esi
    APPEND_ACTION 32
    mov     SC_WAKE(%r14), %rcx
    mov     %rcx, LIBP2P_ACT_TIME(%rax)
    mov     $LIBP2P_OK, %eax
99: LEAVE   16

/* The event and configuration are borrowed. Pass the accessible length
 * in the same private slot that the action sizing path uses later. */
910: mov    X24(%rsp), %rax
    sub     %rdi, %rax
    mov     %rax, 32(%rsp)
    lea     32(%rsp), %rsi
    mov     %r15, %rdx
    jmp     911b
END_FUNCTION libp2p_step

/* libp2p_event(event): handles one checked event: a direct call for each kind. */
.macro EMIT_TOPIC_EVENT
LOCAL_FUNCTION libp2p_event
    FRAME
    mov     LIBP2P_EV_KIND(%rdi), %rax
    cmp     $(1), %rax
    jne     1f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_on_accepted
    jmp     90f
1:  cmp     $(2), %rax
    jne     2f
    mov     %rdi, %rdx
    mov     %r15, %rdi
    lea     445b(%rip), %rsi
    call    libp2p_on_connected
    jmp     90f
2:  cmp     $(3), %rax
    jne     3f
    lea     LIBP2P_EV_CONN(%rdi), %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_on_dial_failed
    jmp     90f
3:  cmp     $(4), %rax
    jne     4f
    call    libp2p_on_received
    jmp     90f
4:  cmp     $(5), %rax
    jne     5f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    call    libp2p_on_sent
    /* Share a nearby exit so the first four arms use short jumps. */
90: jmp     99f
5:  cmp     $(6), %rax
    jne     6f
    lea     LIBP2P_EV_CONN(%rdi), %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_on_closed
    jmp     90b
6:  cmp     $(7), %rax
    jne     7f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_on_dial
    jmp     90b
7:  cmp     $(8), %rax
    jne     8f
    lea     LIBP2P_EV_PEER(%rdi), %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_on_disconnect
    jmp     90b
8:  cmp     $(9), %rax
    jne     9f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_on_open_stream
    jmp     90b
9:  cmp     $(10), %rax
    jne     10f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_on_stream_write
    jmp     90b
10: cmp     $(11), %rax
    jne     11f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    call    libp2p_on_stream_close
    jmp     99f
11: cmp     $(12), %rax
    jne     12f
    mov     %rdi, %rsi
    mov     %r15, %rdi
    call    libp2p_on_stream_reset
    jmp     99f
12: cmp     $(13), %rax
    jne     13f
    call    libp2p_on_subscribe
    jmp     99f
13: cmp     $(14), %rax
    jne     14f
    mov     %r15, %rsi
    jmp     914f
    .space 2
14: cmp     $(15), %rax
    jne     15f
    call    libp2p_on_publish
    jmp     99f
15: cmp     $(16), %rax
    jne     16f
    call    libp2p_on_message_id
    jmp     99f
16: cmp     $(17), %rax
    jne     17f
    call    libp2p_on_validation
    jmp     99f
17: cmp     $(18), %rax
    jne     18f
    lea     LIBP2P_EV_PEER(%rdi), %rsi
    mov     %r15, %rdi
    call    libp2p_on_app_score
    jmp     99f
18: cmp     $(19), %rax
    jne     19f
    nop
    nop
    nop
    jmp     991f
    jmp     99f
19: cmp     $(20), %rax
    jne     20f
    call    libp2p_on_partial_subscribe
    jmp     99f
20: cmp     $(21), %rax
    jne     21f
    call    libp2p_on_partial_peers
    jmp     99f
21: cmp     $(22), %rax
    jne     22f
    jmp     999f
    jmp     99f
22: cmp     $(23), %rax
    jne     23f
    jmp     996f
    jmp     99f
23: cmp     $(24), %rax
    jne     99f
    mov     %rdi, %rsi
    TABLE   %rdi, ST_QEV_OFF
    call    libp2p_on_datagram
99: UNFRAME
/* Pack a parameter template in the private work area of this step. */
991:
    mov     LIBP2P_EV_TP_TOPIC_LEN(%rdi), %rsi
    cmp     $LIBP2P_MAX_TOPIC, %rsi
    ja      99b
    lea     SC_WORK(%r14), %r8
    mov     %rsi, (%r8)
    mov     $(16), %ecx
    xor     %eax, %eax
992:
    mov     %rax, (%r8,%rcx)
    add     $(8), %rcx
    cmp     $(304), %rcx
    jne     992b
    xor     %ecx, %ecx
993:
    mov     LIBP2P_EV_TP_PARAMS(%rdi,%rcx), %rax
    mov     %rax, 304(%r8,%rcx)
    add     $(8), %rcx
    cmp     $(136), %rcx
    jne     993b
    xor     %ecx, %ecx
994:
    cmp     %rsi, %rcx
    jae     995f
    movb    LIBP2P_EV_TP_TOPIC(%rdi,%rcx), %al
    movb    %al, 16(%r8,%rcx)
    inc     %rcx
    jmp     994b
995:
    lea     16(%r8), %rdi
    mov     %r8, %rsi
    lea     8(%r8), %rdx
    call    libp2p_hash
    mov     %r15, %rdi
    lea     SC_WORK(%r14), %rsi
    lea     440(%rsi), %rdx
    call    libp2p_on_topic_params
    jmp     99b
/* Marshal the checked PARTIAL_SCORE event into the private step workspace. */
996:
    mov     LIBP2P_EV_PSCORE_TOPIC_LEN(%rdi), %rsi
    cmp     $LIBP2P_MAX_TOPIC, %rsi
    ja      99b
    lea     SC_WORK(%r14), %r8
    mov     %rsi, (%r8)
    mov     LIBP2P_EV_PSCORE_PEER(%rdi), %rax
    mov     %rax, 272(%r8)
    mov     LIBP2P_EV_PSCORE_RESULT(%rdi), %rax
    mov     %rax, 280(%r8)
    xor     %ecx, %ecx
997:
    cmp     %rsi, %rcx
    jae     998f
    movb    LIBP2P_EV_PSCORE_TOPIC(%rdi,%rcx), %al
    movb    %al, 16(%r8,%rcx)
    inc     %rcx
    jmp     997b
998:
    lea     16(%r8), %rdi
    mov     %r8, %rsi
    lea     8(%r8), %rdx
    call    libp2p_hash
    mov     %r15, %rdi
    lea     SC_WORK(%r14), %rsi
    call    libp2p_on_partial_score
    jmp     99b
/* Pack the two field lists and the hashed topic from PARTIAL_SEND. */
999:
    mov     LIBP2P_EV_PSEND_TOPIC_LEN(%rdi), %rsi
    cmp     $LIBP2P_MAX_TOPIC, %rsi
    ja      99b
    lea     SC_WORK(%r14), %r8
    mov     %rsi, (%r8)
    mov     %rdi, (%rsp)
    mov     LIBP2P_EV_PSEND_PEER(%rdi), %rax
    mov     %rax, 272(%r8)
    mov     LIBP2P_EV_PSEND_MSG_LEN(%rdi), %rax
    mov     %rax, 280(%r8)
    xor     %ecx, %ecx
910:
    cmp     %rsi, %rcx
    jae     911f
    movb    LIBP2P_EV_PSEND_BYTES(%rdi,%rcx), %al
    movb    %al, 16(%r8,%rcx)
    inc     %rcx
    jmp     910b
911:
    lea     16(%r8), %rdi
    mov     %r8, %rsi
    lea     8(%r8), %rdx
    call    libp2p_hash
    mov     %r15, %rdi
    lea     SC_WORK(%r14), %rsi
    mov     (%rsp), %rdx
    mov     $(56), %r8
    mov     24(%rdx), %rax
    mov     $(10), %rcx
    mov     %rcx, 344(%rsi)
    mov     %rax, 352(%rsi)
    mov     %r8, 360(%rsi)
    mov     %rcx, 496(%rsi)
    mov     %rax, 504(%rsi)
    mov     %r8, 512(%rsi)
    lea     7(%r8,%rax), %r8
    and     $-8, %r8
    mov     32(%rdx), %rax
    mov     $(18), %rcx
    mov     %rcx, 368(%rsi)
    mov     %rax, 376(%rsi)
    mov     %r8, 384(%rsi)
    mov     %rcx, 520(%rsi)
    mov     %rax, 528(%rsi)
    mov     %r8, 536(%rsi)
    lea     7(%r8,%rax), %r8
    and     $-8, %r8
    mov     40(%rdx), %r9
    mov     %r9, 288(%rsi)
    mov     $(0), %rcx
    mov     %rcx, 416(%rsi)
    mov     %rcx, 568(%rsi)
    mov     %rcx, 592(%rsi)
    test    %r9, %r9
    je      912f
    mov     $(34), %rcx
    mov     %rcx, 392(%rsi)
    mov     %r9, 400(%rsi)
    mov     %r8, 408(%rsi)
    mov     %rcx, 568(%rsi)
    mov     %r9, 576(%rsi)
    mov     %r8, 584(%rsi)
912:
    lea     7(%r8,%r9), %r8
    and     $-8, %r8
    mov     48(%rdx), %rax
    mov     $(26), %rcx
    mov     %rcx, 544(%rsi)
    mov     %rax, 552(%rsi)
    mov     %r8, 560(%rsi)
    call    libp2p_on_partial_send
    jmp     99b
914: lea    SC_NOW(%r14), %rdx
    call    libp2p_on_unsubscribe
    jmp     99b
END_FUNCTION libp2p_event
.endm
.p2align 4
.space 448

/* libp2p_free_kept(state) -> status. Detach the head before releasing
 * its storage. Each next offset lives in the allocation header. */
.set FREE_KEPT_FRAME, 24
.macro EMIT_FREE_KEPT
LOCAL_FUNCTION libp2p_free_kept
    sub     $FREE_KEPT_FRAME, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, 8(%rsp)
1:  mov     ST_KEPT_RPC(%rdi), %rdx
    test    %rdx, %rdx
    jz      9f
    mov     (HB_NEXT - HB_HEADER)(%rdi,%rdx), %rax
    mov     %rax, ST_KEPT_RPC(%rdi)
    mov     %rdx, (%rsp)
    mov     %rsp, %rsi
    call    libp2p_heap_free
    mov     8(%rsp), %rdi
    jmp     1b
9:  mov     $LIBP2P_OK, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $FREE_KEPT_FRAME, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_free_kept
.endm
.p2align 4

/* ---------------------------------------------------------------- Timers */

/*
 * libp2p_timers(): ends TCP connections whose upgrade ran out of time, runs the
 * gossipsub heartbeat and score decay when due, and asks for a wakeup at
 * the next deadline.
 * rbx connection, rbp connections left, r12 now.
 */
LOCAL_FUNCTION libp2p_timers
    ENTER   16
    mov     SC_NOW(%r14), %r12
    TABLE   %rbx, ST_CONN_OFF
    mov     ST_CONN_COUNT(%r15), %rbp
1:  test    %rbp, %rbp
    jz      3f
    testq   $CF_QUIC, C_FLAGS(%rbx)         /* asm-quic times QUIC handshakes */
    jnz     2f
    movl    C_PHASE(%rbx), %eax
    cmp     $PH_DIALING, %eax
    jb      2f
    cmp     $PH_OPEN, %eax
    jae     2f
    mov     C_DEADLINE(%rbx), %rdi
    cmp     %rdi, %r12
    jb      11f
    mov     $LIBP2P_REASON_HANDSHAKE, %esi  /* no TCP connection yet: CONNECT */
    mov     $LIBP2P_REASON_CONNECT, %ecx
    cmp     $PH_DIALING, %eax
    cmove   %rcx, %rsi
    mov     %rbx, %rdi
    CALL_CONN_CLOSE 32
    jmp     2f
11: WAKE_AT 32
2:  add     $C_SIZE, %rbx
    dec     %rbp
    jmp     1b
3:  call    libp2p_gossip_timers
    LEAVE   16
END_FUNCTION libp2p_timers
