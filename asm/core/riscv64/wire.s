/*
 * Wire helpers of the RISC-V core: unsigned varints (multiformats
 * unsigned-varint), protobuf fields, public keys and peer IDs (libp2p
 * peer-ids), DER signatures, identity signatures. Included by libp2p.s.
 */

/* rd = the 8 bytes at base + off, big endian. Uses tmp. */
.macro BE64 rd, base, off, tmp
    li      \rd, 0
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7
    lbu     \tmp, (\off + \i)(\base)
    slli    \rd, \rd, 8
    or      \rd, \rd, \tmp
    .endr
.endm

/* The 8 bytes at base + off = rs, big endian. Uses tmp. */
.macro STBE rs, base, off, tmp
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7
    srli    \tmp, \rs, (56 - 8 * \i)
    sb      \tmp, (\off + \i)(\base)
    .endr
.endm

/* rd = the n (1 to 8) bytes at base, little endian. Uses tmp and idx. */
.macro LE64 rd, base, n, tmp, idx
    li      \rd, 0
    li      \idx, (\n - 1)
1000:
    add     \tmp, \base, \idx
    lbu     \tmp, 0(\tmp)
    slli    \rd, \rd, 8
    or      \rd, \rd, \tmp
    addi    \idx, \idx, -1
    bgez    \idx, 1000b
.endm

/* ---------------------------------------------------------------- Varints */

/* libp2p_varint_put(value, out) -> status; out: length then 16 bytes. */
LOCAL_FUNCTION libp2p_varint_put
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    sd      zero, 8(a1)
    sd      zero, 16(a1)
    addi    a3, a1, 8
    li      a4, 0x80
1:  bltu    a2, a4, 2f
    ori     a0, a2, 0x80
    sb      a0, 0(a3)
    addi    a3, a3, 1
    srli    a2, a2, 7
    j       1b
2:  sb      a2, 0(a3)
    addi    a3, a3, 1
    sub     a3, a3, a1
    addi    a3, a3, -8
    sd      a3, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_varint_put

/* libp2p_varint_len(value*, bytes*) -> status. A leaf. */
LOCAL_FUNCTION libp2p_varint_len
    UNWIND_END_PROLOGUE
    ld      t0, 0(a0)
    li      t1, 1
    li      t2, 0x80
1:  bltu    t0, t2, 2f
    srli    t0, t0, 7
    addi    t1, t1, 1
    j       1b
2:  sd      t1, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_varint_len

/* Convert a bounded cursor pair and recover the portable result words. */
.macro VARINT_GET
    sub     a1, a1, a0
    sd      a1, 120(sp)
    addi    a2, sp, 144
    li      a3, 0
    li      a4, 10
970:
    bgeu    a3, a1, 971f
    beq     a3, a4, 971f
    add     t0, a0, a3
    lbu     t0, 0(t0)
    add     t1, a2, a3
    sb      t0, 0(t1)
    addi    a3, a3, 1
    j       970b
971:
    sd      a3, 112(sp)
    mv      a0, a2
    addi    a1, sp, 112
    addi    a2, sp, 128
    call    libp2p_varint_get
    ld      a0, 128(sp)
    ld      a1, 136(sp)
.endm

/* ---------------------------------------------------------------- Protobuf */

/* Encode one unsigned word at the wire cursor. */
.macro PUT_WIRE_WORD
1:  bltu    a5, a7, 2f
    ori     a6, a5, 128
    sb      a6, 0(a4)
    addi    a4, a4, 1
    srli    a5, a5, 7
    j       1b
2:  sb      a5, 0(a4)
    addi    a4, a4, 1
.endm

/* libp2p_pb_bytes(request, source, destination, written) -> status.
 * Four request words describe the field, byte count and two slice offsets. */
LOCAL_FUNCTION libp2p_pb_bytes
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a4, 16(a0)
    add     a1, a1, a4
    ld      a4, 24(a0)
    add     a2, a2, a4
    mv      a4, a2
    ld      a5, 0(a0)
    slli    a5, a5, 3
    addi    a5, a5, 2
    li      a7, 128
    PUT_WIRE_WORD
    ld      a5, 8(a0)
    PUT_WIRE_WORD
    ld      a5, 8(a0)
1:  beqz    a5, 2f
    lbu     a6, 0(a1)
    sb      a6, 0(a4)
    addi    a1, a1, 1
    addi    a4, a4, 1
    addi    a5, a5, -1
    j       1b
2:  sub     a4, a4, a2
    sd      a4, 0(a3)
    li      a0, 0
    ret
    .option pop
END_FUNCTION libp2p_pb_bytes
.purgem PUT_WIRE_WORD
.p2align 4
.space 48

/* The caller owns the cursor. Keep it outside the four portable words
 * and append only the returned count to the existing wire position. */
.macro PB_BYTES_CALL off
    sd      a0, (\off + 40)(sp)
    sd      a1, (\off)(sp)
    sd      a3, (\off + 8)(sp)
    andi    a4, a2, 7
    sd      a4, (\off + 16)(sp)
    andi    a4, a0, 7
    sd      a4, (\off + 24)(sp)
    andi    a1, a2, -8
    andi    a2, a0, -8
    addi    a0, sp, (\off)
    addi    a3, a0, 32
    call    libp2p_pb_bytes
    ld      a0, (\off + 40)(sp)
    ld      a1, (\off + 32)(sp)
    add     a0, a0, a1
.endm

/* Declare this sibling before the owning function so COFF names the
 * typed Mplex owner when unwinding the shared entry. */
.set libp2p_pb_head, libp2p_pb_varint

/* Append only the used byte prefixes of the two fixed-size records. */
.macro PB_PAIR_CALL off, callee
    sd      a1, (\off)(sp)
    sd      a2, (\off + 8)(sp)
    sd      a0, (\off + 64)(sp)
    addi    a0, sp, (\off)
    addi    a1, sp, (\off + 16)
    call    \callee
    ld      a0, (\off + 64)(sp)
    ld      a1, (\off + 16)(sp)
    addi    a2, sp, (\off + 24)
91: lbu     a3, 0(a2)
    sb      a3, 0(a0)
    addi    a2, a2, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    bnez    a1, 91b
    ld      a1, (\off + 40)(sp)
    addi    a2, sp, (\off + 48)
92: lbu     a3, 0(a2)
    sb      a3, 0(a0)
    addi    a2, a2, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    bnez    a1, 92b
.endm

.macro PB_VARINT_CALL off
    slli    a1, a1, 3
    PB_PAIR_CALL \off, libp2p_pb_varint
.endm

/* Store the scalar operands in aligned caller slots and pass their addresses.
 * GossipSub uses modular length arithmetic. Subtract 128 when n > UINT64_MAX-20:
 * the varint width stays 10, the checked call succeeds, and adding back 128 gives
 * the original modular result. Identify sends FIN without data on size failure. */
.macro PB_SIZE_CALL off, out, wrap, failure=0
    .if \wrap
    li      t0, -21
    sltu    t0, t0, a1
    slli    t0, t0, 7
    sub     a1, a1, t0
    sd      t0, (\out + 8)(sp)
    .endif
    sd      a0, \off(sp)
    sd      a1, (\off + 8)(sp)
    addi    a0, sp, \off
    addi    a1, sp, (\off + 8)
    addi    a2, sp, \out
    call    libp2p_pb_size
    .if !\wrap
    bnez    a0, \failure
    .endif
    ld      a0, \out(sp)
    .if \wrap
    ld      t0, (\out + 8)(sp)
    add     a0, a0, t0
    .endif
.endm

/* ---------------------------------------------------------------- Keys and peer IDs */

/* libp2p_key_proto(slice, source, encoded) -> status.
 * Encode the validated key type and bytes in protobuf field order. */
LOCAL_FUNCTION libp2p_key_proto
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    add     a1, a1, a4
    li      a6, 8
    sb      a6, 8(a2)
    addi    a4, a3, -31
    sb      a4, 9(a2)
    li      a6, 18
    sb      a6, 10(a2)
    sb      a3, 11(a2)
    addi    a4, a3, 4
    sd      a4, 0(a2)
    addi    a5, a2, 12
    li      a2, 0
2:  beq     a2, a3, 3f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       2b
3:  li      a0, 0
    ret
END_FUNCTION libp2p_key_proto

/* Preserve the reviewed Mplex writer call displacements. */
.space 348

/* libp2p_peer_id(slice, source, encoded) -> status.
 * A verified key has 32 Ed25519 bytes or 33 compressed secp256k1 bytes.
 * Encode the identity multihash and its two PublicKey protobuf fields. */
LOCAL_FUNCTION libp2p_peer_id
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    add     a1, a1, a4
    sb      zero, 8(a2)
    addi    a4, a3, 4
    sb      a4, 9(a2)
    li      a6, 8
    sb      a6, 10(a2)
    addi    a4, a3, -31
    sb      a4, 11(a2)
    li      a6, 18
    sb      a6, 12(a2)
    sb      a3, 13(a2)
    addi    a4, a3, 6
    sd      a4, 0(a2)
    addi    a5, a2, 14
    li      a2, 0
2:  beq     a2, a3, 3f
    add     a7, a1, a2
    lbu     a7, 0(a7)
    add     a6, a5, a2
    sb      a7, 0(a6)
    addi    a2, a2, 1
    j       2b
3:  li      a0, 0
    ret
END_FUNCTION libp2p_peer_id

/* ---------------------------------------------------------------- DER signatures (secp256k1) */

/* libp2p_der_int(src, dst, written) -> status. Write one unsigned 32-byte scalar. */
LOCAL_FUNCTION libp2p_der_int
    UNWIND_END_PROLOGUE
    li      a3, 32
    li      a6, 1
1:  lbu     a4, 0(a0)
    beq     a3, a6, 2f
    bnez    a4, 2f
    addi    a0, a0, 1
    addi    a3, a3, -1
    j       1b
2:  li      a5, 2
    sb      a5, 0(a1)
    mv      a5, a3
    li      a6, 128
    bltu    a4, a6, 3f
    sb      zero, 2(a1)
    addi    a5, a5, 1
    sb      a5, 1(a1)
    addi    a1, a1, 3
    j       4f
3:  sb      a5, 1(a1)
    addi    a1, a1, 2
4:  addi    a5, a5, 2
    sd      a5, 0(a2)
5:  lbu     a4, 0(a0)
    sb      a4, 0(a1)
    addi    a0, a0, 1
    addi    a1, a1, 1
    addi    a3, a3, -1
    bnez    a3, 5b
    li      a0, 0
    ret
END_FUNCTION libp2p_der_int

/* libp2p_der_encode(src, dst, written) -> status. Encode both scalars and write the byte count. */
LOCAL_FUNCTION libp2p_der_encode
    addi    sp, sp, -48
    UNWIND_ALLOC 48
    sd      ra, 40(sp)
    UNWIND_SAVE ra, 40
    UNWIND_END_PROLOGUE
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    addi    a1, a1, 2
    addi    a2, sp, 24
    call    libp2p_der_int
    ld      a0, 0(sp)
    addi    a0, a0, 32
    ld      a1, 8(sp)
    ld      a3, 24(sp)
    addi    a1, a1, 2
    add     a1, a1, a3
    addi    a2, sp, 32
    call    libp2p_der_int
    ld      a0, 24(sp)
    ld      a3, 32(sp)
    add     a0, a0, a3
    ld      a1, 8(sp)
    li      a3, 0x30
    sb      a3, 0(a1)
    sb      a0, 1(a1)
    addi    a0, a0, 2
    ld      a2, 16(sp)
    sd      a0, 0(a2)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 40(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 48
    UNWIND_FREE 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_der_encode

/* Keep the reviewed cross-section call displacements stable. */
.p2align 4
.space 112

/* libp2p_der_get(input, bounds, next, magnitude) -> status. */
LOCAL_FUNCTION libp2p_der_get
    .option push
    .option norvc
    ld      t0, 16(a1)
    li      t1, 8
    bltu    t0, t1, 9f
    ld      t0, 24(a1)
    li      t1, 32
    bltu    t0, t1, 9f
    ld      a4, 8(a1)
    ld      a5, 0(a1)
    bltu    a5, a4, 8f
    sub     a5, a5, a4
    li      t0, 3
    bltu    a5, t0, 8f
    add     a0, a0, a4
    lbu     t0, 0(a0)
    li      t1, 2
    bne     t0, t1, 8f
    lbu     a6, 1(a0)
    beqz    a6, 8f
    li      t0, 33
    bltu    t0, a6, 8f
    addi    a5, a5, -2
    bltu    a5, a6, 8f
    addi    a0, a0, 2
    lbu     t0, 0(a0)
    li      t1, 128
    bgeu    t0, t1, 8f
    bnez    t0, 1f
    li      t2, 1
    beq     a6, t2, 8f
    lbu     t0, 1(a0)
    bltu    t0, t1, 8f
    j       2f
1:  li      t0, 32
    bltu    t0, a6, 8f
2:  add     a4, a4, a6
    addi    a4, a4, 2
    sd      a4, 0(a2)
    li      t0, 33
    bne     a6, t0, 3f
    addi    a0, a0, 1
    addi    a6, a6, -1
3:  li      a5, 32
    sub     a5, a5, a6
    beqz    a5, 5f
4:  sb      zero, 0(a3)
    addi    a3, a3, 1
    addi    a5, a5, -1
    bnez    a5, 4b
5:  lbu     t0, 0(a0)
    sb      t0, 0(a3)
    addi    a0, a0, 1
    addi    a3, a3, 1
    addi    a6, a6, -1
    bnez    a6, 5b
    li      a0, 0
    ret
8:  sd      zero, 0(a2)
    li      a0, 0
    ret
9:  li      a0, 1
    ret
    .option pop
END_FUNCTION libp2p_der_get

/* libp2p_der_decode(input, bounds, found, signature) -> status. */
LOCAL_FUNCTION libp2p_der_decode
    .option push
    .option norvc
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      ra, 64(sp)
    UNWIND_SAVE ra, 64
    UNWIND_END_PROLOGUE
    ld      t0, 8(a1)
    li      t1, 8
    bltu    t0, t1, 7f
    ld      t0, 16(a1)
    li      t1, 64
    bltu    t0, t1, 7f
    sd      a0, 40(sp)
    sd      a2, 48(sp)
    sd      a3, 56(sp)
    ld      t0, 0(a1)
    li      t1, 8
    bltu    t0, t1, 8f
    li      t1, 72
    bltu    t1, t0, 8f
    lbu     t1, 0(a0)
    li      t2, 0x30
    bne     t1, t2, 8f
    lbu     t1, 1(a0)
    addi    t2, t0, -2
    bne     t1, t2, 8f
    sd      t0, 0(sp)
    li      t0, 2
    sd      t0, 8(sp)
    li      t0, 8
    sd      t0, 16(sp)
    li      t0, 32
    sd      t0, 24(sp)
    mv      a1, sp
    addi    a2, sp, 32
    call    libp2p_der_get
    ld      t0, 32(sp)
    beqz    t0, 8f
    sd      t0, 8(sp)
    ld      a0, 40(sp)
    mv      a1, sp
    addi    a2, sp, 32
    ld      a3, 56(sp)
    addi    a3, a3, 32
    call    libp2p_der_get
    ld      t0, 32(sp)
    ld      t1, 0(sp)
    bne     t0, t1, 8f
    li      t0, 1
    j       9f
7:  li      a0, 1
    j       6f
8:  li      t0, 0
9:  ld      a2, 48(sp)
    sd      t0, 0(a2)
    li      a0, 0
6:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 64(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_der_decode

/* ---------------------------------------------------------------- Identity signatures */

/* "noise-libp2p-static-key:": the prefix of the message an identity key signs in Noise. */
    .p2align 3
400:
    .ascii  "noise-libp2p-static-key:"
.set NOISE_SIG_PREFIX, 24

/*
 * libp2p_sign_static(): signs "noise-libp2p-static-key:" || the static X25519
 * key with the identity key, and stores the signature and the handshake
 * payload in the state: an Ed25519 signature, or the DER form of a
 * low-s ECDSA secp256k1 signature of the SHA-256 of the message.
 * Work: the extra area at s1.
 */
.set SS_MSG, 0                          /* ByteList: 24 + 56 bytes */
.set SS_HASH, 80                        /* 32 bytes */
.set SS_SIG, 112                        /* 64 bytes */
LOCAL_FUNCTION libp2p_sign_static
    ENTER   160, 192
    addi    s1, sp, FL
    li      t0, 80
    sd      t0, SS_MSG(s1)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, (SS_MSG + 8)(s1)
    li      t0, 56
    sd      t0, (SS_MSG + 16)(s1)
    addi    a0, s1, (SS_MSG + 24)
    lla     a1, 400b
    li      a2, NOISE_SIG_PREFIX
    COPY_PACKED (FL + 192)
    addi    a1, s9, ST_NOISE_PUB
    li      a2, 32
    COPY_PACKED (FL + 192)
    ld      t0, ST_KEY_TYPE(s9)
    li      t1, LIBP2P_KEY_ED25519
    bne     t0, t1, 1f
    addi    a0, s9, ST_PRIVATE_KEY
    addi    a1, s1, SS_MSG
    addi    a2, s9, ST_NOISE_SIG
    CALL_GLOBAL crypto_ed25519_sign
    li      t0, 64
    sd      t0, ST_NOISE_SIG_LEN(s9)
    j       2f
1:  addi    a0, s1, SS_MSG
    addi    a1, s1, SS_HASH
    CALL_GLOBAL crypto_sha256
    addi    a0, s9, ST_PRIVATE_KEY
    addi    a1, s1, SS_HASH
    addi    a2, s1, SS_SIG
    CALL_GLOBAL crypto_secp256k1_sign
    addi    a0, s1, SS_SIG
    addi    a1, s9, ST_NOISE_SIG
    addi    a2, s9, ST_NOISE_SIG_LEN
    call    libp2p_der_encode
2:  addi    s2, s9, ST_PAYLOAD
    ld      t0, ST_PUBLIC_LEN(s9)
    sd      t0, 48(s1)
    sd      zero, 56(s1)
    addi    a0, s1, 48
    addi    a1, s9, ST_PUBLIC_KEY
    mv      a2, s1
    call    libp2p_key_proto
    mv      a0, s2
    li      a1, 1
    addi    a2, s1, 8
    ld      a3, 0(s1)
    PB_BYTES_CALL 304
    li      a1, 2
    addi    a2, s9, ST_NOISE_SIG
    ld      a3, ST_NOISE_SIG_LEN(s9)
    PB_BYTES_CALL 304
    sub     a0, a0, s2
    sd      a0, ST_PAYLOAD_LEN(s9)
    LEAVE   160, 192
END_FUNCTION libp2p_sign_static

/*
 * libp2p_verify_static(type, key, key length, sig, sig length, static key)
 * -> 1 when sig is a valid identity signature of
 * "noise-libp2p-static-key:" || the 32-byte static key, by the key of the
 * type; else 0. A secp256k1 s above n / 2 is taken as n - s.
 * s1-s6 the arguments. Work: the extra area at sp + FL, VS offsets.
 */
.set VS_MSG, 0                          /* ByteList: 24 + 56 bytes */
.set VS_HASH, 80
.set VS_SIG, 112                        /* 64 bytes */
.set VS_VALID, 176
.set VS_KEY, 184                        /* 40 bytes */
LOCAL_FUNCTION libp2p_verify_static
    ENTER   160, 224
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    li      t0, 80
    sd      t0, (FL + VS_MSG)(sp)
    li      t0, LIBP2P_BL_FIXED
    sd      t0, (FL + VS_MSG + 8)(sp)
    li      t0, 56
    sd      t0, (FL + VS_MSG + 16)(sp)
    addi    a0, sp, (FL + VS_MSG + 24)
    lla     a1, 400b
    li      a2, NOISE_SIG_PREFIX
    COPY_PACKED (FL + 224)
    mv      a1, s6
    li      a2, 32
    COPY_PACKED (FL + 224)
    addi    a0, sp, (FL + VS_KEY)           # the key, aligned
    mv      a1, s2
    mv      a2, s3
    COPY_PACKED (FL + 224)
    li      t0, LIBP2P_KEY_ED25519
    bne     s1, t0, 1f
    li      t0, 32
    bne     s3, t0, 8f
    li      t0, 64
    bne     s5, t0, 8f
    addi    a0, sp, (FL + VS_SIG)
    mv      a1, s4
    li      a2, 64
    COPY_PACKED (FL + 224)
    addi    a0, sp, (FL + VS_KEY)
    addi    a1, sp, (FL + VS_MSG)
    addi    a2, sp, (FL + VS_SIG)
    addi    a3, sp, (FL + VS_VALID)
    CALL_GLOBAL crypto_ed25519_verify
    bnez    a0, 8f
    ld      a0, (FL + VS_VALID)(sp)
    j       9f
1:  li      t0, LIBP2P_KEY_SECP256K1
    bne     s1, t0, 8f
    li      t0, 33
    bne     s3, t0, 8f
    # Stage the wire input in the aligned, no longer live copy workspace.
    li      t0, 72
    bgtu    s5, t0, 8f
    addi    a0, sp, (FL + 224)
    li      t0, 0
4:  bgeu    t0, s5, 5f
    add     t1, s4, t0
    lbu     t2, 0(t1)
    add     t1, a0, t0
    sb      t2, 0(t1)
    addi    t0, t0, 1
    j       4b
5:  addi    a1, sp, (FL + VS_HASH)
    sd      s5, 0(a1)
    li      t0, 8
    sd      t0, 8(a1)
    li      t0, 64
    sd      t0, 16(a1)
    addi    a2, sp, (FL + VS_VALID)
    addi    a3, sp, (FL + VS_SIG)
    call    libp2p_der_decode
    bnez    a0, 8f
    ld      a0, (FL + VS_VALID)(sp)
    beqz    a0, 8f
    addi    a0, sp, (FL + VS_SIG + 32)
    call    libp2p_low_s
    bnez    a0, 8f
    addi    a0, sp, (FL + VS_MSG)
    addi    a1, sp, (FL + VS_HASH)
    CALL_GLOBAL crypto_sha256
    addi    a0, sp, (FL + VS_KEY)
    addi    a1, sp, (FL + VS_HASH)
    addi    a2, sp, (FL + VS_SIG)
    addi    a3, sp, (FL + VS_VALID)
    CALL_GLOBAL crypto_secp256k1_verify
    bnez    a0, 8f
    ld      a0, (FL + VS_VALID)(sp)
    j       9f
8:  li      a0, 0
9:  LEAVE   160, 224
END_FUNCTION libp2p_verify_static

/* libp2p_low_s(s) -> status. Reject invalid scalars before storing. */
LOCAL_FUNCTION libp2p_low_s
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    .option norelax
    ld      a1, 0(a0)
    ld      a2, 8(a0)
    ld      a3, 16(a0)
    ld      a4, 24(a0)
    or      a1, a1, a2
    or      a1, a1, a3
    or      a1, a1, a4
    beqz    a1, 8f
    lla     a1, 420f                        # n / 2
    li      a2, 0
1:  li      t0, 32
    bgeu    a2, t0, 9f                      # equal: not above
    add     a6, a0, a2
    lbu     a3, 0(a6)
    add     a6, a1, a2
    lbu     a4, 0(a6)
    bltu    a4, a3, 2f                      # above
    bltu    a3, a4, 9f                      # below
    addi    a2, a2, 1
    j       1b
2:  lla     a1, 421f                        # reject s >= n before storing
    li      a2, 0
4:  bgeu    a2, t0, 8f
    add     a6, a0, a2
    lbu     a3, 0(a6)
    add     a6, a1, a2
    lbu     a4, 0(a6)
    bltu    a4, a3, 8f
    bltu    a3, a4, 5f
    addi    a2, a2, 1
    j       4b
5:                                          # s = n - s, from the last byte
    li      a2, 31
    li      a5, 0                           # borrow
3:  add     a6, a0, a2
    lbu     a3, 0(a6)
    add     a7, a1, a2
    lbu     a4, 0(a7)
    sub     a4, a4, a3
    sub     a4, a4, a5
    sltz    a5, a4
    sb      a4, 0(a6)
    addi    a2, a2, -1
    bgez    a2, 3b
9:  li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_INVALID_SCALAR
    ret
    .option pop
END_FUNCTION libp2p_low_s

/* Half order and order, network byte order. */
420:
    .byte   0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    .byte   0x5D, 0x57, 0x6E, 0x73, 0x57, 0xA4, 0x50, 0x1D, 0xDF, 0xE9, 0x2F, 0x46, 0x68, 0x1B, 0x20, 0xA0
421:
    .byte   0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE
    .byte   0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41

/* Preserve previously checked calls across the wire section. */
.space 512

/* Pass the trusted extent and start offset. Rebase only byte slices. */
.macro PB_NEXT slot, cursor
    sltu    t0, a1, a0
    addi    t0, t0, -1
    sub     a1, a1, a0
    and     a1, a1, t0
    andi    a2, a0, 7
    andi    a0, a0, -8
    sd      a2, \slot(sp)
    sd      a1, \slot+8(sp)
    addi    a1, sp, \slot
    call    libp2p_pb_next
    ld      a0, \slot(sp)
    ld      a1, \slot+8(sp)
    ld      a2, \slot+16(sp)
    ld      a3, \slot+24(sp)
    ld      a4, \slot+32(sp)
    ld      a5, \slot+40(sp)
    add     a5, a5, \cursor
    li      t0, 2
    bne     a2, t0, 91f
    add     a3, a3, \cursor
91:
.endm
