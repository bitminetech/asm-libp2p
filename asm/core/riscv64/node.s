/*
 * The node of the RISC-V core: the state layout, libp2p_state_size,
 * libp2p_init, libp2p_step, event checks and timers. Included by libp2p.s.
 */

/* ---------------------------------------------------------------- Layout */

/* Branch to fail unless lo <= reg <= hi (unsigned). Uses t6; reg is not t6. */
.macro RANGE reg, lo, hi, fail
    li      t6, \lo
    bltu    \reg, t6, \fail
    li      t6, \hi
    bltu    t6, \reg, \fail
.endm

/* reg = align up of reg to a multiple of 8. */
.macro ALIGN8 reg
    addi    \reg, \reg, 7
    andi    \reg, \reg, -8
.endm

/*
 * libp2p_layout(config, tables) -> a0 status, a1 the state size. Checks the
 * config and writes the table offsets and counts at tables (the ST_TABLES
 * fields), in this order: connections, streams, peers, topics, peer x
 * topic, seen, seen index, message cache, its index, pending, promises,
 * protocols, IDONTWANT rings, heap; with QUIC on, then the asm-quic stream
 * and connection maps, the asm-quic event and action lists, and the
 * asm-quic state, whose config quic_state_size checks.
 * s1 config, s2 tables, s3 offset, s4 to s8 counts. The asm-quic Config at
 * sp + FL, its state size at sp + FL + QUIC_CFG_SIZE.
 */
LOCAL_FUNCTION libp2p_layout
    ENTER   0, (QUIC_CFG_SIZE + 16)
    mv      s1, a0
    mv      s2, a1
    ld      t0, LIBP2P_CFG_SIZE(s1)
    li      t1, LIBP2P_CFG_FIXED
    bltu    t0, t1, 80f
    ld      t1, LIBP2P_CFG_KEY_TYPE(s1)
    RANGE   t1, 1, 2, 80f
    ld      t1, LIBP2P_CFG_MUXERS(s1)
    RANGE   t1, 1, 3, 80f
    ld      s4, LIBP2P_CFG_MAX_CONNECTIONS(s1)
    RANGE   s4, 1, 65536, 80f
    ld      s5, LIBP2P_CFG_MAX_STREAMS(s1)
    RANGE   s5, 1, 1048576, 80f
    ld      s6, LIBP2P_CFG_MAX_PEERS(s1)
    bltu    s6, s4, 80f
    RANGE   s6, 1, 65535, 80f
    ld      s7, LIBP2P_CFG_MAX_TOPICS(s1)
    RANGE   s7, 1, 4096, 80f
    ld      t1, LIBP2P_CFG_HEAP_SIZE(s1)
    RANGE   t1, 65536, 0x10000000000, 80f
    addi    t2, t1, -1
    and     t2, t1, t2
    bnez    t2, 80f
    ld      t1, LIBP2P_CFG_SEEN_CAPACITY(s1)
    RANGE   t1, 1, 16777216, 80f
    ld      t1, LIBP2P_CFG_MCACHE_CAPACITY(s1)
    RANGE   t1, 1, 1048576, 80f
    ld      t1, LIBP2P_CFG_PENDING_CAPACITY(s1)
    RANGE   t1, 1, 1048576, 80f
    ld      t1, LIBP2P_CFG_SEND_WINDOW(s1)
    RANGE   t1, 131072, 0x40000000, 80f
    ld      t1, LIBP2P_CFG_MAX_RPC(s1)
    RANGE   t1, 1024, 0x40000000, 80f
    ld      t2, LIBP2P_CFG_MAX_DATA(s1)
    bltu    t1, t2, 80f
    ld      t1, LIBP2P_CFG_STREAM_QUEUE(s1)
    RANGE   t1, 65536, 0x40000000, 80f
    ld      t1, LIBP2P_CFG_HANDSHAKE_MS(s1)
    beqz    t1, 80f
    ld      t1, LIBP2P_CFG_VALIDATION_MS(s1)
    beqz    t1, 80f
    ld      t1, LIBP2P_CFG_D(s1)            # gossipsub degrees
    RANGE   t1, 1, 64, 80f
    ld      t2, LIBP2P_CFG_D_LOW(s1)
    bltu    t1, t2, 80f
    ld      t3, LIBP2P_CFG_D_HIGH(s1)
    bltu    t3, t1, 80f
    RANGE   t3, 1, 64, 80f
    ld      t4, LIBP2P_CFG_D_LAZY(s1)
    RANGE   t4, 0, 64, 80f
    ld      t4, LIBP2P_CFG_D_SCORE(s1)
    bltu    t3, t4, 80f
    ld      t4, LIBP2P_CFG_D_OUT(s1)
    bltu    t2, t4, 80f
    ld      t1, LIBP2P_CFG_HEARTBEAT_MS(s1)
    beqz    t1, 80f
    ld      t1, LIBP2P_CFG_MCACHE_LEN(s1)
    RANGE   t1, 1, 64, 80f
    ld      t2, LIBP2P_CFG_MCACHE_GOSSIP(s1)
    bltu    t1, t2, 80f
    ld      t1, LIBP2P_CFG_SEEN_TTL_MS(s1)
    beqz    t1, 80f
    ld      t1, LIBP2P_CFG_MAX_IHAVE_LENGTH(s1)
    RANGE   t1, 0, 8192, 80f
    ld      t1, LIBP2P_CFG_AGENT_LEN(s1)
    RANGE   t1, 0, 64, 80f
    ld      t1, LIBP2P_CFG_PV_LEN(s1)
    RANGE   t1, 0, 32, 80f
    ld      t1, LIBP2P_CFG_SCORING(s1)
    RANGE   t1, 0, 1, 80f
    beqz    t1, 1f
    ld      t1, LIBP2P_CFG_DECAY_INTERVAL_MS(s1)
    beqz    t1, 80f
1:  ld      t1, LIBP2P_CFG_GOSSIPSUB_V12(s1)   # gossipsub v1.2
    RANGE   t1, 0, 1, 80f
    ld      t1, LIBP2P_CFG_DONTWANT_SLOTS(s1)
    RANGE   t1, 0, 4096, 80f
    beqz    t1, 11f
    ld      t1, LIBP2P_CFG_DONTWANT_TTL(s1)
    beqz    t1, 80f
11: ld      t1, LIBP2P_CFG_GOSSIPSUB_V13(s1)   # gossipsub v1.3: needs v1.2
    RANGE   t1, 0, 1, 80f
    beqz    t1, 12f
    ld      t2, LIBP2P_CFG_GOSSIPSUB_V12(s1)
    beqz    t2, 80f
12: ld      t2, LIBP2P_CFG_PARTIAL_MESSAGES(s1) # partial messages: need v1.3
    RANGE   t2, 0, 1, 80f
    bltu    t1, t2, 80f
    ld      t1, LIBP2P_CFG_QUIC(s1)            # QUIC: off, on, or on and accepting
    RANGE   t1, 0, (LIBP2P_QUIC_ON | LIBP2P_QUIC_ACCEPT), 80f
    li      t2, LIBP2P_QUIC_ACCEPT
    beq     t1, t2, 80f
    beqz    t1, 13f
    ld      t1, LIBP2P_CFG_QUIC_WINDOW(s1)
    RANGE   t1, 65536, 0x40000000, 80f
13:

    /* The protocols part. */
    ld      s8, LIBP2P_CFG_PROTOCOLS_COUNT(s1)
    RANGE   s8, 0, 64, 80f
    beqz    s8, 3f
    ld      t1, LIBP2P_CFG_PROTOCOLS(s1)
    andi    t2, t1, 7
    bnez    t2, 80f
    li      t2, LIBP2P_CFG_FIXED
    bltu    t1, t2, 80f
    li      t2, LIBP2P_PROTO_SIZE
    mul     t2, s8, t2
    add     t2, t2, t1
    ld      t3, LIBP2P_CFG_SIZE(s1)
    bltu    t3, t2, 80f
    add     t1, s1, t1
    mv      t2, s8
2:  ld      t3, LIBP2P_PROTO_LEN(t1)
    RANGE   t3, 1, LIBP2P_MAX_PROTOCOL, 80f
    addi    t4, t1, LIBP2P_PROTO_BYTES
    li      t0, 10
21: lbu     t5, 0(t4)
    addi    t4, t4, 1
    beq     t5, t0, 80f
    addi    t3, t3, -1
    bnez    t3, 21b
    addi    t1, t1, LIBP2P_PROTO_SIZE
    addi    t2, t2, -1
    bnez    t2, 2b

    /* The tables. */
3:  li      s3, ST_FIXED
    ALIGN8  s3
    sd      s3, (ST_CONN_OFF - ST_TABLES)(s2)
    sd      s4, (ST_CONN_COUNT - ST_TABLES)(s2)
    li      t0, C_SIZE
    mul     t0, s4, t0
    add     s3, s3, t0
    sd      s3, (ST_STREAM_OFF - ST_TABLES)(s2)
    sd      s5, (ST_STREAM_COUNT - ST_TABLES)(s2)
    li      t0, S_SIZE
    mul     t0, s5, t0
    add     s3, s3, t0
    sd      s3, (ST_PEER_OFF - ST_TABLES)(s2)
    sd      s6, (ST_PEER_COUNT - ST_TABLES)(s2)
    li      t0, P_SIZE
    mul     t0, s6, t0
    add     s3, s3, t0
    sd      s3, (ST_TOPIC_OFF - ST_TABLES)(s2)
    sd      s7, (ST_TOPIC_COUNT - ST_TABLES)(s2)
    li      t0, T_SIZE
    mul     t0, s7, t0
    add     s3, s3, t0
    sd      s3, (ST_PT_OFF - ST_TABLES)(s2)
    mul     t0, s6, s7
    li      t1, PT_SIZE
    mul     t0, t0, t1
    add     s3, s3, t0
    ld      s4, LIBP2P_CFG_SEEN_CAPACITY(s1)
    sd      s3, (ST_SEEN_OFF - ST_TABLES)(s2)
    sd      s4, (ST_SEEN_COUNT - ST_TABLES)(s2)
    li      t0, SN_SIZE
    mul     t0, s4, t0
    add     s3, s3, t0
    sd      s3, (ST_SEEN_INDEX_OFF - ST_TABLES)(s2)
    slli    t0, s4, 3                       # 2 x capacity u32
    add     s3, s3, t0
    ld      s4, LIBP2P_CFG_MCACHE_CAPACITY(s1)
    sd      s3, (ST_MC_OFF - ST_TABLES)(s2)
    sd      s4, (ST_MC_COUNT - ST_TABLES)(s2)
    addi    t0, s6, 31                      # 2 bits for each peer, in u64 words
    srli    t0, t0, 5
    slli    t0, t0, 3
    addi    t0, t0, MC_TX
    sd      t0, (ST_MC_STRIDE - ST_TABLES)(s2)
    mul     t0, s4, t0
    add     s3, s3, t0
    sd      s3, (ST_MC_INDEX_OFF - ST_TABLES)(s2)
    slli    t0, s4, 3
    add     s3, s3, t0
    ld      s4, LIBP2P_CFG_PENDING_CAPACITY(s1)
    sd      s3, (ST_PEND_OFF - ST_TABLES)(s2)
    sd      s4, (ST_PEND_COUNT - ST_TABLES)(s2)
    li      t0, PD_SIZE
    mul     t0, s4, t0
    add     s3, s3, t0
    sd      s3, (ST_PROMISE_OFF - ST_TABLES)(s2)
    li      t0, (LIBP2P_PROMISES * PR_SIZE)
    add     s3, s3, t0
    sd      s3, (ST_PROTO_OFF - ST_TABLES)(s2)
    sd      s8, (ST_PROTO_COUNT - ST_TABLES)(s2)
    li      t0, LIBP2P_PROTO_SIZE
    mul     t0, s8, t0
    add     s3, s3, t0
    sd      s3, (ST_DW_OFF - ST_TABLES)(s2)
    ld      t0, LIBP2P_CFG_DONTWANT_SLOTS(s1)
    mul     t0, t0, s6
    li      t1, DW_SIZE
    mul     t0, t0, t1
    add     s3, s3, t0
    addi    s3, s3, 63                      # the heap, at a multiple of 64
    andi    s3, s3, -64
    ld      t0, LIBP2P_CFG_HEAP_SIZE(s1)
    sd      s3, (ST_HEAP_OFF - ST_TABLES)(s2)
    sd      t0, (ST_HEAP_SIZE - ST_TABLES)(s2)
    add     s3, s3, t0
    sd      s3, (ST_QMAP_OFF - ST_TABLES)(s2)
    ld      t0, LIBP2P_CFG_QUIC(s1)
    bnez    t0, 4f
    sd      s3, (ST_QCMAP_OFF - ST_TABLES)(s2)  # QUIC off: the parts are empty
    sd      s3, (ST_QEV_OFF - ST_TABLES)(s2)
    sd      s3, (ST_QACT_OFF - ST_TABLES)(s2)
    sd      zero, (ST_QUIC_OFF - ST_TABLES)(s2)
    mv      a1, s3
    j       5f
4:  ld      t0, LIBP2P_CFG_MAX_STREAMS(s1)  # the asm-quic stream map: u32 each
    slli    t0, t0, 2
    add     s3, s3, t0
    ALIGN8  s3
    sd      s3, (ST_QCMAP_OFF - ST_TABLES)(s2)
    ld      t0, LIBP2P_CFG_MAX_CONNECTIONS(s1)
    slli    t0, t0, 2
    add     s3, s3, t0
    ALIGN8  s3
    sd      s3, (ST_QEV_OFF - ST_TABLES)(s2)
    li      t0, (LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS)
    add     s3, s3, t0
    sd      s3, (ST_QACT_OFF - ST_TABLES)(s2)
    li      t0, (LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS)
    add     s3, s3, t0
    addi    s3, s3, 63                      # the asm-quic state, at a multiple of 64
    andi    s3, s3, -64
    sd      s3, (ST_QUIC_OFF - ST_TABLES)(s2)
    mv      a0, s1
    addi    a1, sp, FL
    call    libp2p_quic_config
    addi    a0, sp, FL
    addi    a1, sp, (FL + QUIC_CFG_SIZE)
    CALL_GLOBAL quic_state_size
    bnez    a0, 80f
    ld      t0, (FL + QUIC_CFG_SIZE)(sp)
    add     a1, s3, t0
5:  li      a0, LIBP2P_OK
    j       99f
80: li      a0, LIBP2P_INVALID_CONFIG
    li      a1, 0
99: LEAVE   0, (QUIC_CFG_SIZE + 16)
END_FUNCTION libp2p_layout

/* ---------------------------------------------------------------- libp2p_state_size */

/* libp2p_state_size(config, size) -> status: the bytes of the state for the config. */
FUNCTION libp2p_state_size
    ENTER   0, TABLES_ROOM
    mv      s1, a1
    addi    a1, sp, FL
    call    libp2p_layout
    bnez    a0, 9f
    sd      a1, 0(s1)
9:  LEAVE   0, TABLES_ROOM
END_FUNCTION libp2p_state_size

/* ---------------------------------------------------------------- libp2p_init */

/*
 * libp2p_init(config, state) -> status. Checks the config, the state size
 * and the private key; then builds the state: keys, peer ID, the static
 * Noise key and its signature, empty tables, one free heap block, timers;
 * with QUIC on, the asm-quic maps and lists, and the asm-quic state with a
 * seed from the DRBG.
 * s1 config, s2 state, s3 the state size needed. Extra: the tables at
 * sp + FL (then the asm-quic Config), the public key at sp + FL + IN_KEY,
 * the entropy ByteList at sp + FL + IN_BL.
 */
.set IN_KEY, TABLES_ROOM
.set IN_BL, IN_KEY + 48
.set IN_FRAME, IN_BL + 64
FUNCTION libp2p_init
    ENTER   160, IN_FRAME
    mv      s1, a0
    mv      s2, a1
    mv      s9, a1
    addi    a1, sp, FL
    call    libp2p_layout
    bnez    a0, 99f
    mv      s3, a1
    li      a0, LIBP2P_BUFFER_TOO_SMALL
    ld      t0, ST_SIZE(s2)
    bltu    t0, s3, 99f
    ld      t0, LIBP2P_CFG_KEY_TYPE(s1)     # the public key, on the stack first
    li      t1, LIBP2P_KEY_SECP256K1
    bne     t0, t1, 1f
    addi    a0, s1, LIBP2P_CFG_PRIVATE_KEY
    addi    a1, sp, (FL + IN_KEY)
    CALL_GLOBAL crypto_secp256k1_public_key
    mv      t0, a0
    li      a0, LIBP2P_INVALID_KEY
    bnez    t0, 99f
    li      s4, 33
    j       2f
1:  addi    a0, s1, LIBP2P_CFG_PRIVATE_KEY
    addi    a1, sp, (FL + IN_KEY)
    CALL_GLOBAL crypto_ed25519_public_key
    li      s4, 32

    /* Commit: zero all but the heap, then fill in. */
2:  ld      s5, (FL + ST_HEAP_OFF - ST_TABLES)(sp)
    addi    a0, s2, 8
    addi    a1, s5, -8
    ld      t0, ST_SIZE(s2)
    ZERO_RANGE (FL + IN_FRAME), s2, t0
    li      t0, LIBP2P_STATE_VERSION
    sd      t0, ST_VERSION(s2)
    addi    a0, s2, ST_TABLES
    addi    a1, sp, FL
    li      a2, (ST_TABLES_END - ST_TABLES)
    COPY_PACKED (FL + IN_FRAME)
    addi    a0, s2, ST_CONFIG
    mv      a1, s1
    li      a2, LIBP2P_CFG_FIXED
    COPY_DIRECT (FL + IN_FRAME), s2, s1, ST_TABLES_END, LIBP2P_CFG_FIXED
    ld      t0, LIBP2P_CFG_NOW(s1)
    sd      t0, ST_NOW(s2)
    ld      a2, ST_PROTO_COUNT(s2)          # the protocols
    li      t0, LIBP2P_PROTO_SIZE
    mul     a2, a2, t0
    ld      a0, ST_PROTO_OFF(s2)
    add     a0, s2, a0
    ld      a1, LIBP2P_CFG_PROTOCOLS(s1)
    add     a1, s1, a1
    COPY_PACKED (FL + IN_FRAME)
    li      t0, 56                          # DRBG key = SHA-256(entropy)
    sd      t0, (FL + IN_BL)(sp)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, (FL + IN_BL + 8)(sp)
    li      t0, 32
    sd      t0, (FL + IN_BL + 16)(sp)
    addi    a0, sp, (FL + IN_BL + 24)
    addi    a1, s1, LIBP2P_CFG_ENTROPY
    li      a2, 32
    COPY_PACKED (FL + IN_FRAME)
    addi    a0, sp, (FL + IN_BL)
    addi    a1, s2, ST_DRBG_KEY
    CALL_GLOBAL crypto_sha256
    ld      t0, LIBP2P_CFG_KEY_TYPE(s1)
    sd      t0, ST_KEY_TYPE(s2)
    addi    a0, s2, ST_PRIVATE_KEY
    addi    a1, s1, LIBP2P_CFG_PRIVATE_KEY
    li      a2, 32
    COPY_DIRECT (FL + IN_FRAME), s2, s1, ST_TABLES_END, LIBP2P_CFG_FIXED
    addi    a0, s2, ST_PUBLIC_KEY
    addi    a1, sp, (FL + IN_KEY)
    mv      a2, s4
    COPY_PACKED (FL + IN_FRAME)
    sd      s4, ST_PUBLIC_LEN(s2)
    addi    a0, sp, FL                       # copied table scratch now holds the slice
    sd      s4, 0(a0)
    sd      zero, 8(a0)
    addi    a1, s2, ST_PUBLIC_KEY
    addi    a2, s2, ST_PEER_ID_LEN
    call    libp2p_peer_id
    addi    a1, s2, ST_NOISE_PRIV           # the static Noise key
    addi    a0, s9, ST_DRBG_KEY
    call    libp2p_random
    addi    a0, s2, ST_NOISE_PRIV
    lla     a1, 421b
    addi    a2, s2, ST_NOISE_PUB
    CALL_GLOBAL crypto_x25519
    call    libp2p_sign_static
    ld      t0, ST_PROMISE_OFF(s2)          # promises: no peer
    add     t0, s2, t0
    li      t1, LIBP2P_PROMISES
    li      t2, NONE
3:  sd      t2, PR_PEER(t0)
    addi    t0, t0, PR_SIZE
    addi    t1, t1, -1
    bnez    t1, 3b
    addi    t0, s2, ST_HEAP_FREE            # the heap: one free block
    li      t1, ST_HEAP_ORDERS
4:  sd      t2, 0(t0)
    addi    t0, t0, 8
    addi    t1, t1, -1
    bnez    t1, 4b
    ld      t0, ST_HEAP_SIZE(s2)            # its order: the size is a power of 2
    li      t1, 0
5:  andi    t3, t0, 1
    bnez    t3, 6f
    srli    t0, t0, 1
    addi    t1, t1, 1
    j       5b
6:  add     t3, s2, s5
    sw      t1, HB_ORDER(t3)
    li      t4, 1
    sw      t4, HB_FREE(t3)
    sd      t2, HB_NEXT(t3)
    sd      t2, HB_PREV(t3)
    addi    t0, s2, ST_HEAP_FREE
    slli    t1, t1, 3
    add     t0, t0, t1
    sd      zero, 0(t0)
    ld      t0, ST_NOW(s2)                  # timers
    ld      t1, (ST_CONFIG + LIBP2P_CFG_HEARTBEAT_MS)(s2)
    add     t1, t0, t1
    sd      t1, ST_HEARTBEAT_AT(s2)
    ld      t1, (ST_CONFIG + LIBP2P_CFG_DECAY_INTERVAL_MS)(s2)
    add     t1, t0, t1
    sd      t1, ST_DECAY_AT(s2)
    ld      t0, ST_QUIC_OFF(s2)             # QUIC: maps, lists, the asm-quic state
    beqz    t0, 8f
    ld      t0, ST_QMAP_OFF(s2)
    add     t0, s2, t0
    ld      t1, ST_QEV_OFF(s2)
    add     t1, s2, t1
    li      t2, NONE
7:  bgeu    t0, t1, 71f
    sd      t2, 0(t0)
    addi    t0, t0, 8
    j       7b
71: ld      t0, ST_QEV_OFF(s2)
    add     t0, s2, t0
    li      t1, (LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS)
    sd      t1, LIBP2P_BL_SIZE(t0)
    li      t1, LIBP2P_BL_FIXED
    sd      t1, LIBP2P_BL_OFFSET(t0)
    sd      zero, LIBP2P_BL_COUNT(t0)
    ld      t0, ST_QACT_OFF(s2)
    add     t0, s2, t0
    li      t1, (LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS)
    sd      t1, LIBP2P_BL_SIZE(t0)
    li      t1, LIBP2P_BL_FIXED
    sd      t1, LIBP2P_BL_OFFSET(t0)
    sd      zero, LIBP2P_BL_COUNT(t0)
    ld      t0, ST_QUIC_OFF(s2)
    sub     t1, s3, t0
    add     t0, s2, t0
    sd      t1, 0(t0)                       # the size of the asm-quic state
    mv      a0, s1
    addi    a1, sp, FL
    call    libp2p_quic_config
    addi    a1, sp, (FL + QUIC_CFG_SEED)
    addi    a0, s9, ST_DRBG_KEY
    call    libp2p_random
    addi    a0, sp, FL
    ld      a1, ST_QUIC_OFF(s2)
    add     a1, s2, a1
    CALL_GLOBAL quic_init
8:  li      a0, LIBP2P_OK
99: LEAVE   160, IN_FRAME
END_FUNCTION libp2p_init

/* ---------------------------------------------------------------- Event checks */

/* libp2p_check_event(event, extent, state) -> 0 if valid, 2 otherwise.
 * extent is the number of accessible event bytes. Check the record size
 * before loading the kind and check each kind's minimum before its fields.
 * The remaining byte budget rounds down after each variable part.
 * The three address-bearing events use the shared address check. */
LOCAL_FUNCTION libp2p_check_event
    .option push
    .option norvc
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      a5, 0(a1)
    li      t0, 16
    bltu    a5, t0, 1520f
    ld      a3, 0(a0)
    bltu    a5, a3, 1520f
    li      t0, 24
    bltu    a3, t0, 1520f
    andi    a5, a3, 7
    bne     a5, zero, 1520f
    ld      a4, 8(a0)
1308:  /* ACCEPTED */
    li      t0, 1
    bne     a4, t0, 1312f
    li      t0, 56
    bltu    a3, t0, 1520f
    j       1526f
1312:  /* CONNECTED */
    li      t0, 2
    bne     a4, t0, 1315f
    j       1523f
1315:  /* DIAL_FAILED */
    li      t0, 3
    bne     a4, t0, 1319f
    li      t0, 32
    bltu    a3, t0, 1520f
    j       1523f
1319:  /* RECEIVED */
    li      t0, 4
    bne     a4, t0, 1327f
    li      t0, 32
    bltu    a3, t0, 1520f
    ld      a5, 24(a0)
    li      t0, 1
    slli    t0, t0, 16
    addi    t0, t0, 1
    bgeu    a5, t0, 1520f
    addi    a6, a3, -32
    bltu    a6, a5, 1520f
    j       1523f
1327:  /* SENT */
    li      t0, 5
    bne     a4, t0, 1331f
    li      t0, 32
    bltu    a3, t0, 1520f
    j       1523f
1331:  /* CLOSED */
    li      t0, 6
    bne     a4, t0, 1335f
    li      t0, 32
    bltu    a3, t0, 1520f
    j       1523f
1335:  /* DIAL */
    li      t0, 7
    bne     a4, t0, 1347f
    li      t0, 128
    bltu    a3, t0, 1520f
    ld      a5, 56(a0)
    li      t0, 49
    bgeu    a5, t0, 1520f
    ld      a5, 112(a0)
    li      t0, 2
    bgeu    a5, t0, 1520f
    beq     a5, zero, 1345f
    ld      a5, 1520(a2)
    beq     a5, zero, 1520f
1345:  /* dialAddr */
    j       1526f
1347:  /* DISCONNECT */
    li      t0, 8
    bne     a4, t0, 1350f
    j       1523f
1350:  /* OPEN_STREAM */
    li      t0, 9
    bne     a4, t0, 1375f
    li      t0, 40
    bltu    a3, t0, 1520f
    ld      a5, 32(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 5
    bgeu    a5, t0, 1520f
    addi    a7, a0, 40
    addi    a6, a3, -40
1358:  /* protocol */
    li      t0, 136
    bltu    a6, t0, 1520f
    ld      a4, 0(a7)
    li      t0, 1
    bltu    a4, t0, 1520f
    li      t0, 129
    bgeu    a4, t0, 1520f
    addi    a1, a7, 8
1364:  /* letter */
    lbu     a2, 0(a1)
    li      t0, 10
    beq     a2, t0, 1520f
    addi    a1, a1, 1
    addi    a4, a4, -1
    bne     a4, zero, 1364b
    addi    a7, a7, 136
    addi    a6, a6, -136
    addi    a5, a5, -1
    bne     a5, zero, 1358b
    j       1523f
1375:  /* STREAM_WRITE */
    li      t0, 10
    bne     a4, t0, 1382f
    li      t0, 32
    bltu    a3, t0, 1520f
    ld      a5, 24(a0)
    addi    a6, a3, -32
    bltu    a6, a5, 1520f
    j       1523f
1382:  /* STREAM_CLOSE */
    li      t0, 11
    bne     a4, t0, 1385f
    j       1523f
1385:  /* STREAM_RESET */
    li      t0, 12
    bne     a4, t0, 1388f
    j       1523f
1388:  /* SUBSCRIBE */
    li      t0, 13
    bne     a4, t0, 1396f
    ld      a5, 16(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -24
    bltu    a6, a5, 1520f
    j       1523f
1396:  /* UNSUBSCRIBE */
    li      t0, 14
    bne     a4, t0, 1404f
    ld      a5, 16(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -24
    bltu    a6, a5, 1520f
    j       1523f
1404:  /* PUBLISH */
    li      t0, 15
    bne     a4, t0, 1422f
    li      t0, 72
    bltu    a3, t0, 1520f
    ld      a5, 16(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 33
    bgeu    a5, t0, 1520f
    ld      a5, 56(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -72
    bltu    a6, a5, 1520f
    sub     a6, a6, a5
    andi    a6, a6, -8
    ld      a7, 696(a2)
    ld      a5, 64(a0)
    bltu    a7, a5, 1520f
    bltu    a6, a5, 1520f
    j       1523f
1422:  /* MESSAGE_ID */
    li      t0, 16
    bne     a4, t0, 1429f
    li      t0, 64
    bltu    a3, t0, 1520f
    ld      a5, 24(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 33
    bgeu    a5, t0, 1520f
    j       1523f
1429:  /* VALIDATION */
    li      t0, 17
    bne     a4, t0, 1436f
    li      t0, 32
    bltu    a3, t0, 1520f
    ld      a5, 24(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 4
    bgeu    a5, t0, 1520f
    j       1523f
1436:  /* APP_SCORE */
    li      t0, 18
    bne     a4, t0, 1440f
    li      t0, 32
    bltu    a3, t0, 1520f
    j       1523f
1440:  /* TOPIC_PARAMS */
    li      t0, 19
    bne     a4, t0, 1449f
    li      t0, 160
    bltu    a3, t0, 1520f
    ld      a5, 16(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -160
    bltu    a6, a5, 1520f
    j       1523f
1449:  /* PARTIAL_SUBSCRIBE */
    li      t0, 20
    bne     a4, t0, 1464f
    li      t0, 32
    bltu    a3, t0, 1520f
    ld      a5, 16(a0)
    li      t0, 4
    bgeu    a5, t0, 1520f
    beq     a5, zero, 1457f
    ld      a5, 1216(a2)
    beq     a5, zero, 1520f
1457:  /* partialName */
    ld      a5, 24(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -32
    bltu    a6, a5, 1520f
    j       1523f
1464:  /* PARTIAL_PEERS */
    li      t0, 21
    bne     a4, t0, 1472f
    ld      a5, 16(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -24
    bltu    a6, a5, 1520f
    j       1523f
1472:  /* PARTIAL_SEND */
    li      t0, 22
    bne     a4, t0, 1497f
    li      t0, 56
    bltu    a3, t0, 1520f
    ld      a5, 24(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -56
    bltu    a6, a5, 1520f
    ld      a7, 688(a2)
    sub     a6, a6, a5
    andi    a6, a6, -8
    ld      a5, 32(a0)
    bltu    a7, a5, 1520f
    bltu    a6, a5, 1520f
    sub     a6, a6, a5
    andi    a6, a6, -8
    ld      a5, 40(a0)
    bltu    a7, a5, 1520f
    bltu    a6, a5, 1520f
    sub     a6, a6, a5
    andi    a6, a6, -8
    ld      a5, 48(a0)
    bltu    a7, a5, 1520f
    bltu    a6, a5, 1520f
    j       1523f
1497:  /* PARTIAL_SCORE */
    li      t0, 23
    bne     a4, t0, 1509f
    li      t0, 40
    bltu    a3, t0, 1520f
    ld      a5, 24(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 3
    bgeu    a5, t0, 1520f
    ld      a5, 32(a0)
    li      t0, 1
    bltu    a5, t0, 1520f
    li      t0, 257
    bgeu    a5, t0, 1520f
    addi    a6, a3, -40
    bltu    a6, a5, 1520f
    j       1523f
1509:  /* DATAGRAM */
    li      t0, 24
    bne     a4, t0, 1520f
    li      t0, 64
    bltu    a3, t0, 1520f
    ld      a5, 1520(a2)
    beq     a5, zero, 1520f
    li      t0, 1
    slli    t0, t0, 16
    addi    t0, t0, 65
    bgeu    a3, t0, 1520f
    ld      a5, 56(a0)
    li      t0, 1
    slli    t0, t0, 16
    bgeu    a5, t0, 1520f
    addi    a6, a3, -64
    bltu    a6, a5, 1520f
    j       1526f
1520:  /* bad */
    li      a0, 2
    j       1529f
1523:  /* ok */
    li      a0, 0
    j       1529f
1526:  /* address */
    addi    a0, a0, 24
    call    libp2p_check_addr
1529:  /* done */
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_check_event

/* libp2p_check_addr(addr) -> 0 for IPv4/IPv6 and a 16-bit port, 2 otherwise. */
LOCAL_FUNCTION libp2p_check_addr
    UNWIND_END_PROLOGUE
    ld      a1, LIBP2P_ADDR_FAMILY(a0)
    ld      a2, LIBP2P_ADDR_PORT(a0)
    andi    a1, a1, -3
    xori    a1, a1, 4
    srli    a2, a2, 16
    or      a1, a1, a2
    snez    a0, a1
    slli    a0, a0, 1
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
    ld      a3, LIBP2P_EV_KIND(a1)
    li      a4, LIBP2P_EVENT_DATAGRAM
    bne     a3, a4, 7f
    ld      a4, LIBP2P_EV_SIZE(a1)
    ld      a5, ST_QEV_OFF(a0)
    add     a5, a0, a5
    ld      a6, LIBP2P_BL_SIZE(a5)
    addi    a6, a6, -LIBP2P_BL_FIXED
    ld      a7, LIBP2P_BL_COUNT(a5)
    sub     a6, a6, a7
    bgeu    a6, a4, 71f
    li      a6, -1
    j       3f
71: li      a6, 0
    j       3f
7:  li      a4, LIBP2P_EVENT_RECEIVED
    bne     a3, a4, 1f
    ld      a6, LIBP2P_EV_COUNT(a1)
    slli    a6, a6, 4
    addi    a6, a6, 64
    j       3f
1:  li      a4, LIBP2P_EVENT_PARTIAL_PEERS
    bne     a3, a4, 11f
    ld      a6, ST_PEER_COUNT(a0)
    slli    a6, a6, 4
    addi    a6, a6, (LIBP2P_ACT_PL_TOPIC + LIBP2P_MAX_TOPIC)
    j       3f
11: li      a4, LIBP2P_EVENT_CLOSED
    beq     a3, a4, 2f
    li      a4, LIBP2P_EVENT_DIAL_FAILED
    beq     a3, a4, 2f
    li      a4, LIBP2P_EVENT_DISCONNECT
    beq     a3, a4, 2f
    li      a6, 1024
    j       3f
2:  li      a6, 16384
3:  sd      a6, 0(a2)
    li      a0, 0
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
 * s9 state, s10 scratch, s1 tick, s2 events, s3 actions, s4 result,
 * s5 event position, s6 events end, s7 events handled.
 */
FUNCTION libp2p_step
    ENTER   16
    mv      s9, a0
    mv      s1, a1
    mv      s2, a2
    mv      s10, a3
    mv      s3, a4
    mv      s4, a5
    li      a0, LIBP2P_BUFFER_TOO_SMALL
    ld      t0, SC_SIZE(s10)
    li      t1, SC_TOTAL
    bltu    t0, t1, 99f
    ld      t0, LIBP2P_BL_SIZE(s3)
    li      t1, (LIBP2P_ACTIONS_MIN + LIBP2P_BL_FIXED)
    bltu    t0, t1, 99f
    ld      t0, LIBP2P_BL_OFFSET(s2)
    add     s5, s2, t0
    ld      t0, LIBP2P_BL_COUNT(s2)
    add     s6, s5, t0
1:  bgeu    s5, s6, 2f
    mv      a0, s5
    j       910f
911: call   libp2p_check_event
    mv      t0, a0
    li      a0, LIBP2P_INVALID_EVENT
    bnez    t0, 99f
    ld      t0, LIBP2P_EV_SIZE(s5)
    add     s5, s5, t0
    j       1b

    /* Commit. */
2:  ld      t0, LIBP2P_TICK_NOW(s1)
    ld      t1, ST_NOW(s9)
    bgeu    t0, t1, 21f
    mv      t0, t1
21: sd      t0, ST_NOW(s9)
    mv      a0, s10
    mv      a1, t0
    sd      a1, SC_NOW(a0)
    li      a2, 60000
    add     a2, a2, a1
    sd      a2, SC_WAKE(a0)
    sd      s3, SC_ACTIONS(a0)
    li      a1, ACTIONS_RESERVE
    sd      a1, SC_RESERVE(a0)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, LIBP2P_BL_OFFSET(s3)
    sd      zero, LIBP2P_BL_COUNT(s3)
    addi    a0, s1, LIBP2P_TICK_ENTROPY
    addi    a1, s9, ST_DRBG_KEY
    call    libp2p_reseed
    mv      a0, s9
    call    libp2p_free_kept
    ld      t0, ST_QUIC_OFF(s9)             # QUIC: the tick of asm-quic, then the actions it gave
    beqz    t0, 22f
    SCR     s8, SC_QTICK
    ld      t0, LIBP2P_TICK_US(s1)
    sd      t0, QUIC_TICK_NOW(s8)
    ld      t0, LIBP2P_TICK_UNIX(s1)
    sd      t0, QUIC_TICK_UNIX(s8)
    addi    a1, s8, QUIC_TICK_ENTROPY
    addi    a0, s9, ST_DRBG_KEY
    call    libp2p_random
    call    libp2p_quic_actions
22:

    /* The events, while their room lasts. */
    ld      t0, LIBP2P_BL_OFFSET(s2)
    add     s5, s2, t0
    li      s7, 0
3:  bgeu    s5, s6, 5f
    mv      a0, s9
    mv      a1, s5
    addi    a2, sp, 112
    call    libp2p_event_room
    ld      s8, 112(sp)
    ACTION_ROOM 112
    bltu    a0, s8, 4f
    mv      a0, s5
    call    libp2p_event
    ld      t0, LIBP2P_EV_SIZE(s5)
    add     s5, s5, t0
    addi    s7, s7, 1
    j       3b
4:  WAKE_AT_FIELD s10, SC_NOW                 # events left: the next step is due now

    /* Timers, the drain, WAKEUP. */
5:  sd      s7, LIBP2P_RESULT_ACCEPTED(s4)
    call    libp2p_timers
    ld      t0, ST_QUIC_OFF(s9)
    beqz    t0, 51f
    call    libp2p_quic_pump
51: call    libp2p_drain
    sd      zero, SC_RESERVE(s10)
    li      a0, LIBP2P_ACTION_WAKEUP
    li      a1, LIBP2P_ACT_WAKEUP_SIZE
    APPEND_ACTION 112
    ld      t0, SC_WAKE(s10)
    sd      t0, LIBP2P_ACT_TIME(a0)
    li      a0, LIBP2P_OK
99: LEAVE   16

/* The event and configuration are borrowed. Pass the accessible length
 * in the same private slot that the action sizing path uses later. */
910: sub    t0, s6, s5
    sd      t0, 112(sp)
    addi    a1, sp, 112
    mv      a2, s9
    j       911b
END_FUNCTION libp2p_step

/* libp2p_event(event): handles one checked event: a direct call for each kind. */
.macro EMIT_TOPIC_EVENT
LOCAL_FUNCTION libp2p_event
    ENTER   0
    /* Use a compressed load. The APP_SCORE arm reuses a1 after its last comparison. */
    ld      a1, LIBP2P_EV_KIND(a0)
    li      t1, 1
    bne     a1, t1, 1f
    mv      a1, a0
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_on_accepted
    j       99f
1:  li      t1, 2
    bne     a1, t1, 2f
    mv      a2, a0
    mv      a0, s9
    lla     a1, 445b
    call    libp2p_on_connected
    j       99f
2:  li      t1, 3
    bne     a1, t1, 3f
    addi    a1, a0, LIBP2P_EV_CONN
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_on_dial_failed
    j       99f
3:  li      t1, 4
    bne     a1, t1, 4f
    call    libp2p_on_received
    j       99f
4:  li      t1, 5
    bne     a1, t1, 5f
    mv      a1, a0
    mv      a0, s9
    call    libp2p_on_sent
    j       99f
5:  li      t1, 6
    bne     a1, t1, 6f
    addi    a1, a0, LIBP2P_EV_CONN
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_on_closed
    j       99f
6:  li      t1, 7
    bne     a1, t1, 7f
    mv      a1, a0
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_on_dial
    j       99f
7:  li      t1, 8
    bne     a1, t1, 8f
    addi    a1, a0, LIBP2P_EV_PEER
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    addi    a3, s10, SC_NOW
    call    libp2p_on_disconnect
    j       99f
8:  li      t1, 9
    bne     a1, t1, 9f
    mv      a1, a0
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_on_open_stream
    j       99f
9:  li      t1, 10
    bne     a1, t1, 10f
    mv      a1, a0
    mv      a0, s9
    ld      a2, SC_ACTIONS(s10)
    call    libp2p_on_stream_write
    j       99f
10: li      t1, 11
    bne     a1, t1, 11f
    mv      a1, a0
    mv      a0, s9
    call    libp2p_on_stream_close
    j       99f
11: li      t1, 12
    bne     a1, t1, 12f
    mv      a1, a0
    mv      a0, s9
    call    libp2p_on_stream_reset
    j       99f
12: li      t1, 13
    bne     a1, t1, 13f
    call    libp2p_on_subscribe
    j       99f
13: li      t1, 14
    bne     a1, t1, 14f
    mv      a1, s9
    .option push
    .option norvc
    j       914f
    .option pop
14: li      t1, 15
    bne     a1, t1, 15f
    call    libp2p_on_publish
    j       99f
15: li      t1, 16
    bne     a1, t1, 16f
    call    libp2p_on_message_id
    j       99f
16: li      t1, 17
    bne     a1, t1, 17f
    call    libp2p_on_validation
    j       99f
17: li      t1, 18
    bne     a1, t1, 18f
    addi    a1, a0, LIBP2P_EV_PEER
    mv      a0, s9
    call    libp2p_on_app_score
    j       99f
18: li      t1, 19
    bne     a1, t1, 19f
    nop
    j       991f
    j       99f
19: li      t1, 20
    bne     a1, t1, 20f
    call    libp2p_on_partial_subscribe
    j       99f
20: li      t1, 21
    bne     a1, t1, 21f
    call    libp2p_on_partial_peers
    j       99f
21: li      t1, 22
    bne     a1, t1, 22f
    j       999f
    nop
    j       99f
22: li      t1, 23
    bne     a1, t1, 23f
    nop                         # retain the checked event dispatch offsets
    j       996f
    j       99f
23: li      t1, 24
    bne     a1, t1, 99f
    mv      a1, a0
    TABLE   a0, ST_QEV_OFF
    call    libp2p_on_datagram
99: LEAVE   0
/* Pack a parameter template in the private work area of this step. */
991:
    ld      a1, LIBP2P_EV_TP_TOPIC_LEN(a0)
    li      t0, LIBP2P_MAX_TOPIC
    bltu    t0, a1, 99b
    addi    a5, s10, SC_WORK
    sd      a1, 0(a5)
    addi    t0, a5, 16
    addi    t1, a5, 304
992:
    sd      zero, 0(t0)
    addi    t0, t0, 8
    bne     t0, t1, 992b
    addi    t0, a0, LIBP2P_EV_TP_PARAMS
    addi    t2, a0, LIBP2P_EV_TP_TOPIC
993:
    ld      t3, 0(t0)
    sd      t3, 0(t1)
    addi    t0, t0, 8
    addi    t1, t1, 8
    bne     t0, t2, 993b
    addi    a0, a5, 16
    li      t0, 0
994:
    bgeu    t0, a1, 995f
    add     t1, t2, t0
    lbu     t3, 0(t1)
    add     t1, a0, t0
    sb      t3, 0(t1)
    addi    t0, t0, 1
    j       994b
995:
    mv      a1, a5
    addi    a2, a5, 8
    call    libp2p_hash
    mv      a0, s9
    addi    a1, s10, SC_WORK
    addi    a2, a1, 440
    call    libp2p_on_topic_params
    j       99b
/* Marshal the checked PARTIAL_SCORE event into the private step workspace. */
996:
    ld      a1, LIBP2P_EV_PSCORE_TOPIC_LEN(a0)
    li      t0, LIBP2P_MAX_TOPIC
    bltu    t0, a1, 99b
    addi    a5, s10, SC_WORK
    sd      a1, 0(a5)
    ld      t0, LIBP2P_EV_PSCORE_PEER(a0)
    sd      t0, 272(a5)
    ld      t0, LIBP2P_EV_PSCORE_RESULT(a0)
    sd      t0, 280(a5)
    addi    t0, a0, LIBP2P_EV_PSCORE_TOPIC
    addi    a0, a5, 16
    mv      t1, a0
997:
    beqz    a1, 998f
    lbu     t2, 0(t0)
    sb      t2, 0(t1)
    addi    t0, t0, 1
    addi    t1, t1, 1
    addi    a1, a1, -1
    j       997b
998:
    mv      a1, a5
    addi    a2, a5, 8
    call    libp2p_hash
    mv      a0, s9
    addi    a1, s10, SC_WORK
    call    libp2p_on_partial_score
    j       99b
/* Pack the two field lists and the hashed topic from PARTIAL_SEND. */
999:
    ld      a1, LIBP2P_EV_PSEND_TOPIC_LEN(a0)
    li      t0, LIBP2P_MAX_TOPIC
    bltu    t0, a1, 99b
    addi    a5, s10, SC_WORK
    sd      a1, 0(a5)
    mv      s1, a0
    ld      t0, LIBP2P_EV_PSEND_PEER(a0)
    sd      t0, 272(a5)
    ld      t0, LIBP2P_EV_PSEND_MSG_LEN(a0)
    sd      t0, 280(a5)
    addi    t0, a0, LIBP2P_EV_PSEND_BYTES
    addi    a0, a5, 16
    mv      t1, a0
910:
    beqz    a1, 911f
    lbu     t2, 0(t0)
    sb      t2, 0(t1)
    addi    t0, t0, 1
    addi    t1, t1, 1
    addi    a1, a1, -1
    j       910b
911:
    mv      a1, a5
    addi    a2, a5, 8
    call    libp2p_hash
    mv      a0, s9
    addi    a1, s10, SC_WORK
    mv      a2, s1
    li      a5, 56
    ld      a3, 24(a2)
    li      a4, 10
    sd      a4, 344(a1)
    sd      a3, 352(a1)
    sd      a5, 360(a1)
    sd      a4, 496(a1)
    sd      a3, 504(a1)
    sd      a5, 512(a1)
    add     a5, a5, a3
    addi    a5, a5, 7
    andi    a5, a5, -8
    ld      a3, 32(a2)
    li      a4, 18
    sd      a4, 368(a1)
    sd      a3, 376(a1)
    sd      a5, 384(a1)
    sd      a4, 520(a1)
    sd      a3, 528(a1)
    sd      a5, 536(a1)
    add     a5, a5, a3
    addi    a5, a5, 7
    andi    a5, a5, -8
    ld      a6, 40(a2)
    sd      a6, 288(a1)
    li      a4, 0
    sd      a4, 416(a1)
    sd      a4, 568(a1)
    sd      a4, 592(a1)
    beqz    a6, 912f
    li      a4, 34
    sd      a4, 392(a1)
    sd      a6, 400(a1)
    sd      a5, 408(a1)
    sd      a4, 568(a1)
    sd      a6, 576(a1)
    sd      a5, 584(a1)
912:
    add     a5, a5, a6
    addi    a5, a5, 7
    andi    a5, a5, -8
    ld      a3, 48(a2)
    li      a4, 26
    sd      a4, 544(a1)
    sd      a3, 552(a1)
    sd      a5, 560(a1)
    call    libp2p_on_partial_send
    j       99b
914: addi   a2, s10, SC_NOW
    call    libp2p_on_unsubscribe
    j       99b
END_FUNCTION libp2p_event
.endm
.p2align 4
.space 112

/* libp2p_free_kept(state) -> status. Detach the head before releasing
 * its storage. Each next offset lives in the allocation header. */
.macro EMIT_FREE_KEPT
LOCAL_FUNCTION libp2p_free_kept
    .option push
    .option norvc
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    UNWIND_END_PROLOGUE
    sd      a0, 8(sp)
1:  ld      t0, ST_KEPT_RPC(a0)
    beqz    t0, 9f
    add     t1, a0, t0
    ld      t2, (HB_NEXT - HB_HEADER)(t1)
    sd      t2, ST_KEPT_RPC(a0)
    sd      t0, 16(sp)
    addi    a1, sp, 16
    call    libp2p_heap_free
    ld      a0, 8(sp)
    j       1b
9:  li      a0, LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_free_kept
.endm

/* Preserve the reviewed ms_is call displacements after trimming the save set. */
.p2align 4
.space 16

/* ---------------------------------------------------------------- Timers */

/*
 * libp2p_timers(): ends TCP connections whose upgrade ran out of time, runs the
 * gossipsub heartbeat and score decay when due, and asks for a wakeup at
 * the next deadline.
 * s1 connection, s2 connections left, s3 now.
 */
LOCAL_FUNCTION libp2p_timers
    ENTER   16
    ld      s3, SC_NOW(s10)
    TABLE   s1, ST_CONN_OFF
    ld      s2, ST_CONN_COUNT(s9)
1:  beqz    s2, 3f
    ld      t0, C_FLAGS(s1)                 # asm-quic times QUIC handshakes
    andi    t0, t0, CF_QUIC
    bnez    t0, 2f
    lwu     t0, C_PHASE(s1)
    li      t1, PH_DIALING
    bltu    t0, t1, 2f
    li      t1, PH_OPEN
    bgeu    t0, t1, 2f
    ld      a0, C_DEADLINE(s1)
    bltu    s3, a0, 11f
    li      a1, LIBP2P_REASON_HANDSHAKE
    li      t1, PH_DIALING                  # no TCP connection yet: CONNECT
    bne     t0, t1, 12f
    li      a1, LIBP2P_REASON_CONNECT
12: mv      a0, s1
    CALL_CONN_CLOSE 112
    j       2f
11: WAKE_AT 112
2:  addi    s1, s1, C_SIZE
    addi    s2, s2, -1
    j       1b
3:  call    libp2p_gossip_timers
    LEAVE   16
END_FUNCTION libp2p_timers
