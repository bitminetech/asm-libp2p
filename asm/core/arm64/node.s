/*
 * The node of the ARM64 core: the state layout, libp2p_state_size,
 * libp2p_init, libp2p_step, event checks and timers. Included by libp2p.s.
 */

/* ---------------------------------------------------------------- Layout */

/* Branch to fail unless lo <= reg <= hi. Uses x17; reg is not x17. */
.macro RANGE reg, lo, hi, fail
    MOV64   x17, \lo
    cmp     \reg, x17
    b.lo    \fail
    MOV64   x17, \hi
    cmp     \reg, x17
    b.hi    \fail
.endm

/* x0 = align up of x0 to a multiple of 8. */
.macro ALIGN8 reg
    add     \reg, \reg, #7
    and     \reg, \reg, #~7
.endm

/*
 * libp2p_layout(config, tables) -> x0 status, x1 the state size. Checks the
 * config and writes the table offsets and counts at tables (the ST_TABLES
 * fields), in this order: connections, streams, peers, topics, peer x
 * topic, seen, seen index, message cache, its index, pending, promises,
 * protocols, IDONTWANT rings, heap; with QUIC on, then the asm-quic stream
 * and connection maps, the asm-quic event and action lists, and the
 * asm-quic state, whose config quic_state_size checks.
 * x19 config, x20 tables, x21 offset, x22 to x26 counts. The asm-quic
 * Config at sp, its state size at sp + QUIC_CFG_SIZE.
 */
LOCAL_FUNCTION libp2p_layout
    ENTER   0, (QUIC_CFG_SIZE + 16)
    mov     x19, x0
    mov     x20, x1
    ldr     x9, [x19, #LIBP2P_CFG_SIZE]
    cmp     x9, #LIBP2P_CFG_FIXED
    b.lo    80f
    ldr     x10, [x19, #LIBP2P_CFG_KEY_TYPE]
    RANGE   x10, 1, 2, 80f
    ldr     x10, [x19, #LIBP2P_CFG_MUXERS]
    RANGE   x10, 1, 3, 80f
    ldr     x22, [x19, #LIBP2P_CFG_MAX_CONNECTIONS]
    RANGE   x22, 1, 65536, 80f
    ldr     x23, [x19, #LIBP2P_CFG_MAX_STREAMS]
    RANGE   x23, 1, 1048576, 80f
    ldr     x24, [x19, #LIBP2P_CFG_MAX_PEERS]
    cmp     x24, x22
    b.lo    80f
    RANGE   x24, 1, 65535, 80f
    ldr     x25, [x19, #LIBP2P_CFG_MAX_TOPICS]
    RANGE   x25, 1, 4096, 80f
    ldr     x10, [x19, #LIBP2P_CFG_HEAP_SIZE]
    RANGE   x10, 65536, 0x10000000000, 80f
    sub     x11, x10, #1
    tst     x10, x11
    b.ne    80f
    ldr     x10, [x19, #LIBP2P_CFG_SEEN_CAPACITY]
    RANGE   x10, 1, 16777216, 80f
    ldr     x10, [x19, #LIBP2P_CFG_MCACHE_CAPACITY]
    RANGE   x10, 1, 1048576, 80f
    ldr     x10, [x19, #LIBP2P_CFG_PENDING_CAPACITY]
    RANGE   x10, 1, 1048576, 80f
    ldr     x10, [x19, #LIBP2P_CFG_SEND_WINDOW]
    RANGE   x10, 131072, 0x40000000, 80f
    ldr     x10, [x19, #LIBP2P_CFG_MAX_RPC]
    RANGE   x10, 1024, 0x40000000, 80f
    ldr     x11, [x19, #LIBP2P_CFG_MAX_DATA]
    cmp     x11, x10
    b.hi    80f
    ldr     x10, [x19, #LIBP2P_CFG_STREAM_QUEUE]
    RANGE   x10, 65536, 0x40000000, 80f
    ldr     x10, [x19, #LIBP2P_CFG_HANDSHAKE_MS]
    cbz     x10, 80f
    ldr     x10, [x19, #LIBP2P_CFG_VALIDATION_MS]
    cbz     x10, 80f
    ldr     x10, [x19, #LIBP2P_CFG_D]           /* gossipsub degrees */
    RANGE   x10, 1, 64, 80f
    ldr     x11, [x19, #LIBP2P_CFG_D_LOW]
    cmp     x11, x10
    b.hi    80f
    ldr     x12, [x19, #LIBP2P_CFG_D_HIGH]
    cmp     x12, x10
    b.lo    80f
    RANGE   x12, 1, 64, 80f
    ldr     x13, [x19, #LIBP2P_CFG_D_LAZY]
    RANGE   x13, 0, 64, 80f
    ldr     x13, [x19, #LIBP2P_CFG_D_SCORE]
    cmp     x13, x12
    b.hi    80f
    ldr     x13, [x19, #LIBP2P_CFG_D_OUT]
    cmp     x13, x11
    b.hi    80f
    ldr     x10, [x19, #LIBP2P_CFG_HEARTBEAT_MS]
    cbz     x10, 80f
    ldr     x10, [x19, #LIBP2P_CFG_MCACHE_LEN]
    RANGE   x10, 1, 64, 80f
    ldr     x11, [x19, #LIBP2P_CFG_MCACHE_GOSSIP]
    cmp     x11, x10
    b.hi    80f
    ldr     x10, [x19, #LIBP2P_CFG_SEEN_TTL_MS]
    cbz     x10, 80f
    ldr     x10, [x19, #LIBP2P_CFG_MAX_IHAVE_LENGTH]
    RANGE   x10, 0, 8192, 80f
    ldr     x10, [x19, #LIBP2P_CFG_AGENT_LEN]
    RANGE   x10, 0, 64, 80f
    ldr     x10, [x19, #LIBP2P_CFG_PV_LEN]
    RANGE   x10, 0, 32, 80f
    ldr     x10, [x19, #LIBP2P_CFG_SCORING]
    RANGE   x10, 0, 1, 80f
    cbz     x10, 1f
    ldr     x10, [x19, #LIBP2P_CFG_DECAY_INTERVAL_MS]
    cbz     x10, 80f
1:  ldr     x10, [x19, #LIBP2P_CFG_GOSSIPSUB_V12]   /* gossipsub v1.2 */
    RANGE   x10, 0, 1, 80f
    ldr     x10, [x19, #LIBP2P_CFG_DONTWANT_SLOTS]
    RANGE   x10, 0, 4096, 80f
    cbz     x10, 11f
    ldr     x10, [x19, #LIBP2P_CFG_DONTWANT_TTL]
    cbz     x10, 80f
11: ldr     x10, [x19, #LIBP2P_CFG_GOSSIPSUB_V13]   /* gossipsub v1.3: needs v1.2 */
    RANGE   x10, 0, 1, 80f
    cbz     x10, 12f
    ldr     x11, [x19, #LIBP2P_CFG_GOSSIPSUB_V12]
    cbz     x11, 80f
12: ldr     x11, [x19, #LIBP2P_CFG_PARTIAL_MESSAGES] /* partial messages: need v1.3 */
    RANGE   x11, 0, 1, 80f
    cmp     x11, x10
    b.hi    80f
    ldr     x10, [x19, #LIBP2P_CFG_QUIC]           /* QUIC: off, on, or on and accepting */
    cmp     x10, #(LIBP2P_QUIC_ON | LIBP2P_QUIC_ACCEPT)
    b.hi    80f
    cmp     x10, #LIBP2P_QUIC_ACCEPT
    b.eq    80f
    cbz     x10, 13f
    ldr     x10, [x19, #LIBP2P_CFG_QUIC_WINDOW]
    RANGE   x10, 65536, 0x40000000, 80f
13:

    /* The protocols part. */
    ldr     x26, [x19, #LIBP2P_CFG_PROTOCOLS_COUNT]
    RANGE   x26, 0, 64, 80f
    cbz     x26, 3f
    ldr     x10, [x19, #LIBP2P_CFG_PROTOCOLS]
    tst     x10, #7
    b.ne    80f
    cmp     x10, #LIBP2P_CFG_FIXED
    b.lo    80f
    mov     x11, #LIBP2P_PROTO_SIZE
    madd    x11, x26, x11, x10
    ldr     x12, [x19, #LIBP2P_CFG_SIZE]
    cmp     x11, x12
    b.hi    80f
    add     x10, x19, x10
    mov     x11, x26
2:  ldr     x12, [x10, #LIBP2P_PROTO_LEN]
    RANGE   x12, 1, LIBP2P_MAX_PROTOCOL, 80f
    add     x13, x10, #LIBP2P_PROTO_BYTES
21: ldrb    w14, [x13], #1
    cmp     w14, #10
    b.eq    80f
    subs    x12, x12, #1
    b.ne    21b
    add     x10, x10, #LIBP2P_PROTO_SIZE
    subs    x11, x11, #1
    b.ne    2b

    /* The tables. */
3:  mov     x21, #ST_FIXED
    ALIGN8  x21
    str     x21, [x20, #(ST_CONN_OFF - ST_TABLES)]
    str     x22, [x20, #(ST_CONN_COUNT - ST_TABLES)]
    mov     x9, #C_SIZE
    madd    x21, x22, x9, x21
    str     x21, [x20, #(ST_STREAM_OFF - ST_TABLES)]
    str     x23, [x20, #(ST_STREAM_COUNT - ST_TABLES)]
    mov     x9, #S_SIZE
    madd    x21, x23, x9, x21
    str     x21, [x20, #(ST_PEER_OFF - ST_TABLES)]
    str     x24, [x20, #(ST_PEER_COUNT - ST_TABLES)]
    mov     x9, #P_SIZE
    madd    x21, x24, x9, x21
    str     x21, [x20, #(ST_TOPIC_OFF - ST_TABLES)]
    str     x25, [x20, #(ST_TOPIC_COUNT - ST_TABLES)]
    mov     x9, #T_SIZE
    madd    x21, x25, x9, x21
    str     x21, [x20, #(ST_PT_OFF - ST_TABLES)]
    mul     x9, x24, x25
    mov     x10, #PT_SIZE
    madd    x21, x9, x10, x21
    ldr     x22, [x19, #LIBP2P_CFG_SEEN_CAPACITY]
    str     x21, [x20, #(ST_SEEN_OFF - ST_TABLES)]
    str     x22, [x20, #(ST_SEEN_COUNT - ST_TABLES)]
    mov     x9, #SN_SIZE
    madd    x21, x22, x9, x21
    str     x21, [x20, #(ST_SEEN_INDEX_OFF - ST_TABLES)]
    add     x21, x21, x22, lsl #3           /* 2 x capacity u32 */
    ldr     x22, [x19, #LIBP2P_CFG_MCACHE_CAPACITY]
    str     x21, [x20, #(ST_MC_OFF - ST_TABLES)]
    str     x22, [x20, #(ST_MC_COUNT - ST_TABLES)]
    add     x9, x24, #31                    /* 2 bits for each peer, in u64 words */
    lsr     x9, x9, #5
    lsl     x9, x9, #3
    add     x9, x9, #MC_TX
    str     x9, [x20, #(ST_MC_STRIDE - ST_TABLES)]
    madd    x21, x22, x9, x21
    str     x21, [x20, #(ST_MC_INDEX_OFF - ST_TABLES)]
    add     x21, x21, x22, lsl #3
    ldr     x22, [x19, #LIBP2P_CFG_PENDING_CAPACITY]
    str     x21, [x20, #(ST_PEND_OFF - ST_TABLES)]
    str     x22, [x20, #(ST_PEND_COUNT - ST_TABLES)]
    mov     x9, #PD_SIZE
    madd    x21, x22, x9, x21
    str     x21, [x20, #(ST_PROMISE_OFF - ST_TABLES)]
    MOV64   x9, (LIBP2P_PROMISES * PR_SIZE)
    add     x21, x21, x9
    str     x21, [x20, #(ST_PROTO_OFF - ST_TABLES)]
    str     x26, [x20, #(ST_PROTO_COUNT - ST_TABLES)]
    mov     x9, #LIBP2P_PROTO_SIZE
    madd    x21, x26, x9, x21
    str     x21, [x20, #(ST_DW_OFF - ST_TABLES)]
    ldr     x9, [x19, #LIBP2P_CFG_DONTWANT_SLOTS]
    mul     x9, x9, x24
    mov     x10, #DW_SIZE
    madd    x21, x9, x10, x21
    add     x21, x21, #63                   /* the heap, at a multiple of 64 */
    and     x21, x21, #~63
    ldr     x9, [x19, #LIBP2P_CFG_HEAP_SIZE]
    str     x21, [x20, #(ST_HEAP_OFF - ST_TABLES)]
    str     x9, [x20, #(ST_HEAP_SIZE - ST_TABLES)]
    add     x21, x21, x9
    str     x21, [x20, #(ST_QMAP_OFF - ST_TABLES)]
    ldr     x9, [x19, #LIBP2P_CFG_QUIC]
    cbnz    x9, 4f
    str     x21, [x20, #(ST_QCMAP_OFF - ST_TABLES)]     /* QUIC off: the parts are empty */
    str     x21, [x20, #(ST_QEV_OFF - ST_TABLES)]
    str     x21, [x20, #(ST_QACT_OFF - ST_TABLES)]
    str     xzr, [x20, #(ST_QUIC_OFF - ST_TABLES)]
    mov     x1, x21
    b       5f
4:  ldr     x9, [x19, #LIBP2P_CFG_MAX_STREAMS]  /* the asm-quic stream map: u32 each */
    add     x21, x21, x9, lsl #2
    ALIGN8  x21
    str     x21, [x20, #(ST_QCMAP_OFF - ST_TABLES)]
    ldr     x9, [x19, #LIBP2P_CFG_MAX_CONNECTIONS]
    add     x21, x21, x9, lsl #2
    ALIGN8  x21
    str     x21, [x20, #(ST_QEV_OFF - ST_TABLES)]
    MOV64   x9, (LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS)
    add     x21, x21, x9
    str     x21, [x20, #(ST_QACT_OFF - ST_TABLES)]
    MOV64   x9, (LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS)
    add     x21, x21, x9
    add     x21, x21, #63                   /* the asm-quic state, at a multiple of 64 */
    and     x21, x21, #~63
    str     x21, [x20, #(ST_QUIC_OFF - ST_TABLES)]
    mov     x0, x19
    mov     x1, sp
    bl      libp2p_quic_config
    mov     x0, sp
    add     x1, sp, #QUIC_CFG_SIZE
    CALL_GLOBAL quic_state_size
    cbnz    x0, 80f
    ldr     x9, [sp, #QUIC_CFG_SIZE]
    add     x1, x21, x9
5:  mov     x0, #LIBP2P_OK
    b       99f
80: mov     x0, #LIBP2P_INVALID_CONFIG
    mov     x1, #0
99: LEAVE   0, (QUIC_CFG_SIZE + 16)
END_FUNCTION libp2p_layout

/* ---------------------------------------------------------------- libp2p_state_size */

/* libp2p_state_size(config, size) -> status: the bytes of the state for the config. */
FUNCTION libp2p_state_size
    ENTER   0, TABLES_ROOM
    mov     x19, x1
    mov     x1, sp
    bl      libp2p_layout
    cbnz    x0, 9f
    str     x1, [x19]
9:  LEAVE   0, TABLES_ROOM
END_FUNCTION libp2p_state_size

/* ---------------------------------------------------------------- libp2p_init */

/*
 * libp2p_init(config, state) -> status. Checks the config, the state size
 * and the private key; then builds the state: keys, peer ID, the static
 * Noise key and its signature, empty tables, one free heap block, timers;
 * with QUIC on, the asm-quic maps and lists, and the asm-quic state with a
 * seed from the DRBG.
 * x19 config, x20 state, x21 the state size needed. The table fields at
 * sp (then the asm-quic Config), the public key at sp + IN_KEY, a ByteList
 * at sp + IN_BL.
 */
.set IN_KEY, TABLES_ROOM
.set IN_BL, IN_KEY + 48
.set IN_FRAME, IN_BL + 64
FUNCTION libp2p_init
    ENTER   160, IN_FRAME
    mov     x19, x0
    mov     x20, x1
    mov     x27, x1
    mov     x1, sp
    bl      libp2p_layout
    cbnz    x0, 99f
    mov     x21, x1
    mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ldr     x9, [x20, #ST_SIZE]
    cmp     x9, x21
    b.lo    99f
    ldr     x9, [x19, #LIBP2P_CFG_KEY_TYPE]     /* the public key, on the stack first */
    cmp     x9, #LIBP2P_KEY_SECP256K1
    b.ne    1f
    add     x0, x19, #LIBP2P_CFG_PRIVATE_KEY
    add     x1, sp, #IN_KEY
    CALL_GLOBAL crypto_secp256k1_public_key
    mov     x9, x0
    mov     x0, #LIBP2P_INVALID_KEY
    cbnz    x9, 99f
    mov     x22, #33
    b       2f
1:  add     x0, x19, #LIBP2P_CFG_PRIVATE_KEY
    add     x1, sp, #IN_KEY
    CALL_GLOBAL crypto_ed25519_public_key
    mov     x22, #32

    /* Commit: zero all but the heap, then fill in. */
2:  ldr     x23, [sp, #(ST_HEAP_OFF - ST_TABLES)]
    add     x0, x20, #8
    sub     x1, x23, #8
    ldr     x9, [x20, #ST_SIZE]
    ZERO_RANGE (96 + IN_FRAME), x20, x9
    mov     x9, #LIBP2P_STATE_VERSION
    str     x9, [x20, #ST_VERSION]
    add     x0, x20, #ST_TABLES
    mov     x1, sp
    mov     x2, #(ST_TABLES_END - ST_TABLES)
    COPY_PACKED (96 + IN_FRAME)
    add     x0, x20, #ST_CONFIG
    mov     x1, x19
    mov     x2, #LIBP2P_CFG_FIXED
    COPY_DIRECT (96 + IN_FRAME), x20, x19, ST_TABLES_END, LIBP2P_CFG_FIXED
    ldr     x9, [x19, #LIBP2P_CFG_NOW]
    str     x9, [x20, #ST_NOW]
    ldr     x2, [x20, #ST_PROTO_COUNT]          /* the protocols */
    mov     x9, #LIBP2P_PROTO_SIZE
    mul     x2, x2, x9
    ldr     x0, [x20, #ST_PROTO_OFF]
    add     x0, x20, x0
    ldr     x1, [x19, #LIBP2P_CFG_PROTOCOLS]
    add     x1, x19, x1
    COPY_PACKED (96 + IN_FRAME)
    mov     x9, #56                             /* DRBG key = SHA-256(entropy) */
    str     x9, [sp, #IN_BL]
    mov     x9, #LIBP2P_BL_FIXED
    str     x9, [sp, #(IN_BL + 8)]
    mov     x9, #32
    str     x9, [sp, #(IN_BL + 16)]
    add     x0, sp, #(IN_BL + 24)
    add     x1, x19, #LIBP2P_CFG_ENTROPY
    mov     x2, #32
    COPY_PACKED (96 + IN_FRAME)
    add     x0, sp, #IN_BL
    add     x1, x20, #ST_DRBG_KEY
    CALL_GLOBAL crypto_sha256
    ldr     x9, [x19, #LIBP2P_CFG_KEY_TYPE]
    str     x9, [x20, #ST_KEY_TYPE]
    add     x0, x20, #ST_PRIVATE_KEY
    add     x1, x19, #LIBP2P_CFG_PRIVATE_KEY
    mov     x2, #32
    COPY_DIRECT (96 + IN_FRAME), x20, x19, ST_TABLES_END, LIBP2P_CFG_FIXED
    add     x0, x20, #ST_PUBLIC_KEY
    add     x1, sp, #IN_KEY
    mov     x2, x22
    COPY_PACKED (96 + IN_FRAME)
    str     x22, [x20, #ST_PUBLIC_LEN]
    stp     x22, xzr, [sp]                     /* copied table scratch now holds the slice */
    mov     x0, sp
    add     x1, x20, #ST_PUBLIC_KEY
    add     x2, x20, #ST_PEER_ID_LEN
    bl      libp2p_peer_id
    add     x1, x20, #ST_NOISE_PRIV             /* the static Noise key */
    add     x0, x27, #ST_DRBG_KEY
    bl      libp2p_random
    add     x0, x20, #ST_NOISE_PRIV
    adr     x1, 421b
    add     x2, x20, #ST_NOISE_PUB
    CALL_GLOBAL crypto_x25519
    bl      libp2p_sign_static
    ldr     x9, [x20, #ST_PROMISE_OFF]          /* promises: no peer */
    add     x9, x20, x9
    mov     x10, #LIBP2P_PROMISES
    mov     x11, #NONE
3:  str     x11, [x9, #PR_PEER]
    add     x9, x9, #PR_SIZE
    subs    x10, x10, #1
    b.ne    3b
    add     x9, x20, #ST_HEAP_FREE              /* the heap: one free block */
    mov     x10, #ST_HEAP_ORDERS
4:  str     x11, [x9], #8
    subs    x10, x10, #1
    b.ne    4b
    ldr     x9, [x20, #ST_HEAP_SIZE]
    rbit    x10, x9
    clz     x10, x10
    add     x12, x20, x23
    str     w10, [x12, #HB_ORDER]
    mov     w13, #1
    str     w13, [x12, #HB_FREE]
    str     x11, [x12, #HB_NEXT]
    str     x11, [x12, #HB_PREV]
    add     x9, x20, #ST_HEAP_FREE
    str     xzr, [x9, x10, lsl #3]
    ldr     x9, [x20, #ST_NOW]                  /* timers */
    ldr     x10, [x20, #(ST_CONFIG + LIBP2P_CFG_HEARTBEAT_MS)]
    add     x10, x9, x10
    str     x10, [x20, #ST_HEARTBEAT_AT]
    ldr     x10, [x20, #(ST_CONFIG + LIBP2P_CFG_DECAY_INTERVAL_MS)]
    add     x10, x9, x10
    str     x10, [x20, #ST_DECAY_AT]
    ldr     x9, [x20, #ST_QUIC_OFF]             /* QUIC: maps, lists, the asm-quic state */
    cbz     x9, 6f
    ldr     x0, [x20, #ST_QMAP_OFF]
    add     x0, x20, x0
    ldr     x1, [x20, #ST_QEV_OFF]
    add     x1, x20, x1
    mov     x9, #NONE
5:  cmp     x0, x1
    b.hs    51f
    str     x9, [x0], #8
    b       5b
51: ldr     x0, [x20, #ST_QEV_OFF]
    add     x0, x20, x0
    MOV64   x9, (LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS)
    str     x9, [x0, #LIBP2P_BL_SIZE]
    mov     x9, #LIBP2P_BL_FIXED
    str     x9, [x0, #LIBP2P_BL_OFFSET]
    str     xzr, [x0, #LIBP2P_BL_COUNT]
    ldr     x0, [x20, #ST_QACT_OFF]
    add     x0, x20, x0
    MOV64   x9, (LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS)
    str     x9, [x0, #LIBP2P_BL_SIZE]
    mov     x9, #LIBP2P_BL_FIXED
    str     x9, [x0, #LIBP2P_BL_OFFSET]
    str     xzr, [x0, #LIBP2P_BL_COUNT]
    ldr     x9, [x20, #ST_QUIC_OFF]
    sub     x10, x21, x9
    str     x10, [x20, x9]                      /* the size of the asm-quic state */
    mov     x0, x19
    mov     x1, sp
    bl      libp2p_quic_config
    add     x1, sp, #QUIC_CFG_SEED
    add     x0, x27, #ST_DRBG_KEY
    bl      libp2p_random
    mov     x0, sp
    ldr     x1, [x20, #ST_QUIC_OFF]
    add     x1, x20, x1
    CALL_GLOBAL quic_init
6:  mov     x0, #LIBP2P_OK
99: LEAVE   160, IN_FRAME
END_FUNCTION libp2p_init

/* ---------------------------------------------------------------- Event checks */

/* libp2p_check_event(event, extent, state) -> 0 if valid, 2 otherwise.
 * extent is the number of accessible event bytes. Check the record size
 * before loading the kind and check each kind's minimum before its fields.
 * The remaining byte budget rounds down after each variable part.
 * The three address-bearing events use the shared address check. */
LOCAL_FUNCTION libp2p_check_event
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x5, [x1]
    cmp     x5, #16
    b.lo    1520f
    ldr     x3, [x0]
    cmp     x5, x3
    b.lo    1520f
    cmp     x3, #24
    b.lo    1520f
    and     x5, x3, #7
    cmp     x5, #0
    b.ne    1520f
    ldr     x4, [x0, #8]
1308:  /* ACCEPTED */
    cmp     x4, #1
    b.ne    1312f
    cmp     x3, #56
    b.lo    1520f
    b       1526f
1312:  /* CONNECTED */
    cmp     x4, #2
    b.ne    1315f
    b       1523f
1315:  /* DIAL_FAILED */
    cmp     x4, #3
    b.ne    1319f
    cmp     x3, #32
    b.lo    1520f
    b       1523f
1319:  /* RECEIVED */
    cmp     x4, #4
    b.ne    1327f
    cmp     x3, #32
    b.lo    1520f
    ldr     x5, [x0, #24]
    mov     x9, #65536
    add     x9, x9, #1
    cmp     x5, x9
    b.hs    1520f
    sub     x6, x3, #32
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1327:  /* SENT */
    cmp     x4, #5
    b.ne    1331f
    cmp     x3, #32
    b.lo    1520f
    b       1523f
1331:  /* CLOSED */
    cmp     x4, #6
    b.ne    1335f
    cmp     x3, #32
    b.lo    1520f
    b       1523f
1335:  /* DIAL */
    cmp     x4, #7
    b.ne    1347f
    cmp     x3, #128
    b.lo    1520f
    ldr     x5, [x0, #56]
    cmp     x5, #49
    b.hs    1520f
    ldr     x5, [x0, #112]
    cmp     x5, #2
    b.hs    1520f
    cmp     x5, #0
    b.eq    1345f
    ldr     x5, [x2, #1520]
    cmp     x5, #0
    b.eq    1520f
1345:  /* dialAddr */
    b       1526f
1347:  /* DISCONNECT */
    cmp     x4, #8
    b.ne    1350f
    b       1523f
1350:  /* OPEN_STREAM */
    cmp     x4, #9
    b.ne    1375f
    cmp     x3, #40
    b.lo    1520f
    ldr     x5, [x0, #32]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #5
    b.hs    1520f
    add     x7, x0, #40
    sub     x6, x3, #40
1358:  /* protocol */
    cmp     x6, #136
    b.lo    1520f
    ldr     x4, [x7]
    cmp     x4, #1
    b.lo    1520f
    cmp     x4, #129
    b.hs    1520f
    add     x1, x7, #8
1364:  /* letter */
    ldrb    w2, [x1]
    cmp     x2, #10
    b.eq    1520f
    add     x1, x1, #1
    sub     x4, x4, #1
    cmp     x4, #0
    b.ne    1364b
    add     x7, x7, #136
    sub     x6, x6, #136
    sub     x5, x5, #1
    cmp     x5, #0
    b.ne    1358b
    b       1523f
1375:  /* STREAM_WRITE */
    cmp     x4, #10
    b.ne    1382f
    cmp     x3, #32
    b.lo    1520f
    ldr     x5, [x0, #24]
    sub     x6, x3, #32
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1382:  /* STREAM_CLOSE */
    cmp     x4, #11
    b.ne    1385f
    b       1523f
1385:  /* STREAM_RESET */
    cmp     x4, #12
    b.ne    1388f
    b       1523f
1388:  /* SUBSCRIBE */
    cmp     x4, #13
    b.ne    1396f
    ldr     x5, [x0, #16]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #24
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1396:  /* UNSUBSCRIBE */
    cmp     x4, #14
    b.ne    1404f
    ldr     x5, [x0, #16]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #24
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1404:  /* PUBLISH */
    cmp     x4, #15
    b.ne    1422f
    cmp     x3, #72
    b.lo    1520f
    ldr     x5, [x0, #16]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #33
    b.hs    1520f
    ldr     x5, [x0, #56]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #72
    cmp     x6, x5
    b.lo    1520f
    sub     x6, x6, x5
    and     x6, x6, #-8
    ldr     x7, [x2, #696]
    ldr     x5, [x0, #64]
    cmp     x7, x5
    b.lo    1520f
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1422:  /* MESSAGE_ID */
    cmp     x4, #16
    b.ne    1429f
    cmp     x3, #64
    b.lo    1520f
    ldr     x5, [x0, #24]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #33
    b.hs    1520f
    b       1523f
1429:  /* VALIDATION */
    cmp     x4, #17
    b.ne    1436f
    cmp     x3, #32
    b.lo    1520f
    ldr     x5, [x0, #24]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #4
    b.hs    1520f
    b       1523f
1436:  /* APP_SCORE */
    cmp     x4, #18
    b.ne    1440f
    cmp     x3, #32
    b.lo    1520f
    b       1523f
1440:  /* TOPIC_PARAMS */
    cmp     x4, #19
    b.ne    1449f
    cmp     x3, #160
    b.lo    1520f
    ldr     x5, [x0, #16]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #160
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1449:  /* PARTIAL_SUBSCRIBE */
    cmp     x4, #20
    b.ne    1464f
    cmp     x3, #32
    b.lo    1520f
    ldr     x5, [x0, #16]
    cmp     x5, #4
    b.hs    1520f
    cmp     x5, #0
    b.eq    1457f
    ldr     x5, [x2, #1216]
    cmp     x5, #0
    b.eq    1520f
1457:  /* partialName */
    ldr     x5, [x0, #24]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #32
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1464:  /* PARTIAL_PEERS */
    cmp     x4, #21
    b.ne    1472f
    ldr     x5, [x0, #16]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #24
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1472:  /* PARTIAL_SEND */
    cmp     x4, #22
    b.ne    1497f
    cmp     x3, #56
    b.lo    1520f
    ldr     x5, [x0, #24]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #56
    cmp     x6, x5
    b.lo    1520f
    ldr     x7, [x2, #688]
    sub     x6, x6, x5
    and     x6, x6, #-8
    ldr     x5, [x0, #32]
    cmp     x7, x5
    b.lo    1520f
    cmp     x6, x5
    b.lo    1520f
    sub     x6, x6, x5
    and     x6, x6, #-8
    ldr     x5, [x0, #40]
    cmp     x7, x5
    b.lo    1520f
    cmp     x6, x5
    b.lo    1520f
    sub     x6, x6, x5
    and     x6, x6, #-8
    ldr     x5, [x0, #48]
    cmp     x7, x5
    b.lo    1520f
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1497:  /* PARTIAL_SCORE */
    cmp     x4, #23
    b.ne    1509f
    cmp     x3, #40
    b.lo    1520f
    ldr     x5, [x0, #24]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #3
    b.hs    1520f
    ldr     x5, [x0, #32]
    cmp     x5, #1
    b.lo    1520f
    cmp     x5, #257
    b.hs    1520f
    sub     x6, x3, #40
    cmp     x6, x5
    b.lo    1520f
    b       1523f
1509:  /* DATAGRAM */
    cmp     x4, #24
    b.ne    1520f
    cmp     x3, #64
    b.lo    1520f
    ldr     x5, [x2, #1520]
    cmp     x5, #0
    b.eq    1520f
    mov     x9, #65536
    add     x9, x9, #65
    cmp     x3, x9
    b.hs    1520f
    ldr     x5, [x0, #56]
    mov     x9, #65536
    cmp     x5, x9
    b.hs    1520f
    sub     x6, x3, #64
    cmp     x6, x5
    b.lo    1520f
    b       1526f
1520:  /* bad */
    mov     x0, #2
    b       1529f
1523:  /* ok */
    mov     x0, #0
    b       1529f
1526:  /* address */
    add     x0, x0, #24
    bl      libp2p_check_addr
1529:  /* done */
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_check_event

/* libp2p_check_addr(addr) -> 0 for IPv4/IPv6 and a 16-bit port, 2 otherwise. */
LOCAL_FUNCTION libp2p_check_addr
    UNWIND_END_PROLOGUE
    ldr     x1, [x0, #LIBP2P_ADDR_FAMILY]
    ldr     x2, [x0, #LIBP2P_ADDR_PORT]
    bic     x1, x1, #2
    eor     x1, x1, #4
    lsr     x2, x2, #16
    orr     x1, x1, x2
    cmp     x1, #0
    cset    x0, ne
    lsl     x0, x0, #1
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
    ldr     x3, [x1, #LIBP2P_EV_KIND]
    cmp     x3, #LIBP2P_EVENT_DATAGRAM
    b.ne    7f
    ldr     x4, [x1, #LIBP2P_EV_SIZE]
    ldr     x5, [x0, #ST_QEV_OFF]
    add     x5, x0, x5
    ldr     x6, [x5, #LIBP2P_BL_SIZE]
    sub     x6, x6, #LIBP2P_BL_FIXED
    ldr     x7, [x5, #LIBP2P_BL_COUNT]
    sub     x6, x6, x7
    cmp     x6, x4
    csinv   x6, xzr, xzr, hs
    b       3f
7:  cmp     x3, #LIBP2P_EVENT_RECEIVED
    b.ne    1f
    ldr     x6, [x1, #LIBP2P_EV_COUNT]
    lsl     x6, x6, #4
    add     x6, x6, #64
    b       3f
1:  cmp     x3, #LIBP2P_EVENT_PARTIAL_PEERS
    b.ne    11f
    ldr     x6, [x0, #ST_PEER_COUNT]
    lsl     x6, x6, #4
    add     x6, x6, #(LIBP2P_ACT_PL_TOPIC + LIBP2P_MAX_TOPIC)
    b       3f
11: cmp     x3, #LIBP2P_EVENT_CLOSED
    b.eq    2f
    cmp     x3, #LIBP2P_EVENT_DIAL_FAILED
    b.eq    2f
    cmp     x3, #LIBP2P_EVENT_DISCONNECT
    b.eq    2f
    mov     x6, #1024
    b       3f
2:  mov     x6, #16384
3:  str     x6, [x2]
    mov     x0, #0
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
 * x27 state, x28 scratch, x19 tick, x20 events, x21 actions, x22 result,
 * x23 event position, x24 events end, x25 events handled.
 */
FUNCTION libp2p_step
    ENTER   16
    mov     x27, x0
    mov     x19, x1
    mov     x20, x2
    mov     x28, x3
    mov     x21, x4
    mov     x22, x5
    mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ldr     x9, [x28, #SC_SIZE]
    MOV64   x10, SC_TOTAL
    cmp     x9, x10
    b.lo    99f
    ldr     x9, [x21, #LIBP2P_BL_SIZE]
    MOV64   x10, (LIBP2P_ACTIONS_MIN + LIBP2P_BL_FIXED)
    cmp     x9, x10
    b.lo    99f
    ldr     x9, [x20, #LIBP2P_BL_OFFSET]
    add     x23, x20, x9
    ldr     x9, [x20, #LIBP2P_BL_COUNT]
    add     x24, x23, x9
1:  cmp     x23, x24
    b.hs    2f
    b       910f
911: mov    x2, x27
    bl      libp2p_check_event
    mov     x9, x0
    mov     x0, #LIBP2P_INVALID_EVENT
    cbnz    x9, 99f
    ldr     x9, [x23, #LIBP2P_EV_SIZE]
    add     x23, x23, x9
    b       1b

    /* Commit. */
2:  ldr     x9, [x19, #LIBP2P_TICK_NOW]
    ldr     x10, [x27, #ST_NOW]
    cmp     x9, x10
    csel    x9, x9, x10, hs
    str     x9, [x27, #ST_NOW]
    str     x9, [x28, #SC_NOW]
    MOV64   x10, 60000
    add     x10, x9, x10
    str     x10, [x28, #SC_WAKE]
    str     x21, [x28, #SC_ACTIONS]
    mov     x9, #ACTIONS_RESERVE
    str     x9, [x28, #SC_RESERVE]
    mov     x9, #LIBP2P_BL_FIXED
    stp     x9, xzr, [x21, #LIBP2P_BL_OFFSET]
    add     x0, x19, #LIBP2P_TICK_ENTROPY
    add     x1, x27, #ST_DRBG_KEY
    bl      libp2p_reseed
    mov     x0, x27
    bl      libp2p_free_kept
    ldr     x9, [x27, #ST_QUIC_OFF]         /* QUIC: the tick of asm-quic, then the actions it gave */
    cbz     x9, 21f
    SCR     x26, SC_QTICK
    ldr     x9, [x19, #LIBP2P_TICK_US]
    str     x9, [x26, #QUIC_TICK_NOW]
    ldr     x9, [x19, #LIBP2P_TICK_UNIX]
    str     x9, [x26, #QUIC_TICK_UNIX]
    add     x1, x26, #QUIC_TICK_ENTROPY
    add     x0, x27, #ST_DRBG_KEY
    bl      libp2p_random
    bl      libp2p_quic_actions
21:

    /* The events, while their room lasts. */
    ldr     x9, [x20, #LIBP2P_BL_OFFSET]
    add     x23, x20, x9
    mov     x25, #0
3:  cmp     x23, x24
    b.hs    5f
    mov     x0, x27
    mov     x1, x23
    add     x2, sp, #96
    bl      libp2p_event_room
    ldr     x26, [sp, #96]
    ACTION_ROOM 96
    cmp     x0, x26
    b.lo    4f
    mov     x0, x23
    bl      libp2p_event
    ldr     x9, [x23, #LIBP2P_EV_SIZE]
    add     x23, x23, x9
    add     x25, x25, #1
    b       3b
4:  WAKE_AT_FIELD x28, SC_NOW              /* events left: the next step is due now */

    /* Timers, the drain, WAKEUP. */
5:  str     x25, [x22, #LIBP2P_RESULT_ACCEPTED]
    bl      libp2p_timers
    ldr     x9, [x27, #ST_QUIC_OFF]
    cbz     x9, 51f
    bl      libp2p_quic_pump
51: bl      libp2p_drain
    str     xzr, [x28, #SC_RESERVE]
    mov     x0, #LIBP2P_ACTION_WAKEUP
    mov     x1, #LIBP2P_ACT_WAKEUP_SIZE
    APPEND_ACTION 96
    ldr     x9, [x28, #SC_WAKE]
    str     x9, [x0, #LIBP2P_ACT_TIME]
    mov     x0, #LIBP2P_OK
99: LEAVE   16

/* The event and configuration are borrowed. Pass the accessible length
 * in the same private slot that the action sizing path uses later. */
910: sub    x9, x24, x23
    str     x9, [sp, #96]
    mov     x0, x23
    add     x1, sp, #96
    b       911b
END_FUNCTION libp2p_step

/* libp2p_event(event): handles one checked event: a direct call for each kind. */
.macro EMIT_TOPIC_EVENT
LOCAL_FUNCTION libp2p_event
    ENTER   0
    ldr     x9, [x0, #LIBP2P_EV_KIND]
    cmp     x9, #1
    b.ne    1f
    mov     x1, x0
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_on_accepted
    b       99f
1:
    cmp     x9, #2
    b.ne    2f
    mov     x2, x0
    mov     x0, x27
    adr     x1, 445b
    bl      libp2p_on_connected
    b       99f
2:
    cmp     x9, #3
    b.ne    3f
    add     x1, x0, #LIBP2P_EV_CONN
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_on_dial_failed
    b       99f
3:
    cmp     x9, #4
    b.ne    4f
    bl      libp2p_on_received
    b       99f
4:
    cmp     x9, #5
    b.ne    5f
    mov     x1, x0
    mov     x0, x27
    bl      libp2p_on_sent
    b       99f
5:
    cmp     x9, #6
    b.ne    6f
    add     x1, x0, #LIBP2P_EV_CONN
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_on_closed
    b       99f
6:
    cmp     x9, #7
    b.ne    7f
    mov     x1, x0
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_on_dial
    b       99f
7:
    cmp     x9, #8
    b.ne    8f
    add     x1, x0, #LIBP2P_EV_PEER
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    add     x3, x28, #SC_NOW
    bl      libp2p_on_disconnect
    b       99f
8:
    cmp     x9, #9
    b.ne    9f
    mov     x1, x0
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_on_open_stream
    b       99f
9:
    cmp     x9, #10
    b.ne    10f
    mov     x1, x0
    mov     x0, x27
    ldr     x2, [x28, #SC_ACTIONS]
    bl      libp2p_on_stream_write
    b       99f
10:
    cmp     x9, #11
    b.ne    11f
    mov     x1, x0
    mov     x0, x27
    bl      libp2p_on_stream_close
    b       99f
11:
    cmp     x9, #12
    b.ne    12f
    mov     x1, x0
    mov     x0, x27
    bl      libp2p_on_stream_reset
    b       99f
12:
    cmp     x9, #13
    b.ne    13f
    bl      libp2p_on_subscribe
    b       99f
13:
    cmp     x9, #14
    b.ne    14f
    mov     x1, x27
    b       914f
14:
    cmp     x9, #15
    b.ne    15f
    bl      libp2p_on_publish
    b       99f
15:
    cmp     x9, #16
    b.ne    16f
    bl      libp2p_on_message_id
    b       99f
16:
    cmp     x9, #17
    b.ne    17f
    bl      libp2p_on_validation
    b       99f
17:
    cmp     x9, #18
    b.ne    18f
    add     x1, x0, #LIBP2P_EV_PEER
    mov     x0, x27
    bl      libp2p_on_app_score
    b       99f
18:
    cmp     x9, #19
    b.eq    991f
19:
    cmp     x9, #20
    b.ne    20f
    bl      libp2p_on_partial_subscribe
    b       99f
20:
    cmp     x9, #21
    b.ne    21f
    bl      libp2p_on_partial_peers
    b       99f
21:
    cmp     x9, #22
    b.ne    22f
    b       999f
    b       99f
22:
    cmp     x9, #23
    b.ne    23f
    b       996f
    b       99f
23:
    cmp     x9, #24
    b.ne    24f
    mov     x1, x0
    TABLE   x0, ST_QEV_OFF
    bl      libp2p_on_datagram
24:
99: LEAVE   0
/* Pack a parameter template in the private work area of this step. */
991:
    ldr     x1, [x0, #LIBP2P_EV_TP_TOPIC_LEN]
    cmp     x1, #LIBP2P_MAX_TOPIC
    b.hi    99b
    add     x5, x28, #SC_WORK
    str     x1, [x5]
    mov     x3, #16
992:
    str     xzr, [x5, x3]
    add     x3, x3, #8
    cmp     x3, #304
    b.ne    992b
    add     x6, x0, #LIBP2P_EV_TP_PARAMS
    add     x7, x5, #304
    mov     x3, #0
993:
    ldr     x4, [x6, x3]
    str     x4, [x7, x3]
    add     x3, x3, #8
    cmp     x3, #136
    b.ne    993b
    add     x6, x0, #LIBP2P_EV_TP_TOPIC
    add     x0, x5, #16
    mov     x3, #0
994:
    cmp     x3, x1
    b.hs    995f
    ldrb    w4, [x6, x3]
    strb    w4, [x0, x3]
    add     x3, x3, #1
    b       994b
995:
    mov     x1, x5
    add     x2, x5, #8
    bl      libp2p_hash
    mov     x0, x27
    add     x1, x28, #SC_WORK
    add     x2, x1, #440
    bl      libp2p_on_topic_params
    b       99b
/* Marshal the checked PARTIAL_SCORE event into the private step workspace. */
996:
    ldr     x1, [x0, #LIBP2P_EV_PSCORE_TOPIC_LEN]
    cmp     x1, #LIBP2P_MAX_TOPIC
    b.hi    99b
    add     x5, x28, #SC_WORK
    str     x1, [x5]
    ldp     x3, x4, [x0, #LIBP2P_EV_PSCORE_PEER]
    stp     x3, x4, [x5, #272]
    add     x6, x0, #LIBP2P_EV_PSCORE_TOPIC
    add     x0, x5, #16
    mov     x3, #0
997:
    cmp     x3, x1
    b.hs    998f
    ldrb    w4, [x6, x3]
    strb    w4, [x0, x3]
    add     x3, x3, #1
    b       997b
998:
    mov     x1, x5
    add     x2, x5, #8
    bl      libp2p_hash
    mov     x0, x27
    add     x1, x28, #SC_WORK
    bl      libp2p_on_partial_score
    b       99b
/* Pack the two field lists and the hashed topic from PARTIAL_SEND. */
999:
    ldr     x1, [x0, #LIBP2P_EV_PSEND_TOPIC_LEN]
    cmp     x1, #LIBP2P_MAX_TOPIC
    b.hi    99b
    add     x5, x28, #SC_WORK
    str     x1, [x5]
    mov     x19, x0
    ldr     x3, [x0, #LIBP2P_EV_PSEND_PEER]
    ldr     x4, [x0, #LIBP2P_EV_PSEND_MSG_LEN]
    stp     x3, x4, [x5, #272]
    add     x6, x0, #LIBP2P_EV_PSEND_BYTES
    add     x0, x5, #16
    mov     x3, #0
910:
    cmp     x3, x1
    b.hs    911f
    ldrb    w4, [x6, x3]
    strb    w4, [x0, x3]
    add     x3, x3, #1
    b       910b
911:
    mov     x1, x5
    add     x2, x5, #8
    bl      libp2p_hash
    mov     x0, x27
    add     x1, x28, #SC_WORK
    mov     x2, x19
    mov     x5, #56
    ldr     x3, [x2, #24]
    mov     x4, #10
    str     x4, [x1, #344]
    str     x3, [x1, #352]
    str     x5, [x1, #360]
    str     x4, [x1, #496]
    str     x3, [x1, #504]
    str     x5, [x1, #512]
    add     x5, x5, x3
    add     x5, x5, #7
    and     x5, x5, #~7
    ldr     x3, [x2, #32]
    mov     x4, #18
    str     x4, [x1, #368]
    str     x3, [x1, #376]
    str     x5, [x1, #384]
    str     x4, [x1, #520]
    str     x3, [x1, #528]
    str     x5, [x1, #536]
    add     x5, x5, x3
    add     x5, x5, #7
    and     x5, x5, #~7
    ldr     x6, [x2, #40]
    str     x6, [x1, #288]
    mov     x4, #0
    str     x4, [x1, #416]
    str     x4, [x1, #568]
    str     x4, [x1, #592]
    cbz     x6, 912f
    mov     x4, #34
    str     x4, [x1, #392]
    str     x6, [x1, #400]
    str     x5, [x1, #408]
    str     x4, [x1, #568]
    str     x6, [x1, #576]
    str     x5, [x1, #584]
912:
    add     x5, x5, x6
    add     x5, x5, #7
    and     x5, x5, #~7
    ldr     x3, [x2, #48]
    mov     x4, #26
    str     x4, [x1, #544]
    str     x3, [x1, #552]
    str     x5, [x1, #560]
    bl      libp2p_on_partial_send
    b       99b
914: add    x2, x28, #SC_NOW
    bl      libp2p_on_unsubscribe
    b       99b
END_FUNCTION libp2p_event
.endm
.p2align 4
.space 896

/* libp2p_free_kept(state) -> status. Detach the head before releasing
 * its storage. Each next offset lives in the allocation header. */
.macro EMIT_FREE_KEPT
LOCAL_FUNCTION libp2p_free_kept
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
1:  ldr     x9, [x0, #ST_KEPT_RPC]
    cbz     x9, 9f
    add     x10, x0, x9
    ldur    x11, [x10, #(HB_NEXT - HB_HEADER)]
    str     x11, [x0, #ST_KEPT_RPC]
    str     x9, [sp, #24]
    add     x1, sp, #24
    bl      libp2p_heap_free
    ldr     x0, [sp, #16]
    b       1b
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_free_kept
.endm

/* Preserve the reviewed ms_is call displacements after trimming the save set. */
.p2align 4

/* ---------------------------------------------------------------- Timers */

/*
 * libp2p_timers(): ends TCP connections whose upgrade ran out of time, runs the
 * gossipsub heartbeat and score decay when due, and asks for a wakeup at
 * the next deadline.
 * x19 connection, x20 connections left, x21 now.
 */
LOCAL_FUNCTION libp2p_timers
    ENTER   16
    ldr     x21, [x28, #SC_NOW]
    TABLE   x19, ST_CONN_OFF
    ldr     x20, [x27, #ST_CONN_COUNT]
1:  cbz     x20, 3f
    ldr     x9, [x19, #C_FLAGS]             /* asm-quic times QUIC handshakes */
    tst     x9, #CF_QUIC
    b.ne    2f
    ldr     w9, [x19, #C_PHASE]
    cmp     w9, #PH_DIALING
    b.lo    2f
    cmp     w9, #PH_OPEN
    b.hs    2f
    ldr     x0, [x19, #C_DEADLINE]
    cmp     x21, x0
    b.lo    11f
    cmp     w9, #PH_DIALING                 /* no TCP connection yet: CONNECT */
    mov     x1, #LIBP2P_REASON_HANDSHAKE
    mov     x10, #LIBP2P_REASON_CONNECT
    csel    x1, x10, x1, eq
    mov     x0, x19
    CALL_CONN_CLOSE 96
    b       2f
11: WAKE_AT 96
2:  add     x19, x19, #C_SIZE
    sub     x20, x20, #1
    b       1b
3:  bl      libp2p_gossip_timers
    LEAVE   16
END_FUNCTION libp2p_timers
