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

/* libp2p_pb_bytes(dst, field, src, n) -> dst after: the key of field with type 2, the length, the bytes. */
LOCAL_FUNCTION libp2p_pb_bytes
    ENTER   208
    mv      s1, a2
    mv      s2, a3
    slli    a1, a1, 3
    ori     a1, a1, 2
    VARINT_PUT 112
    mv      a1, s2
    VARINT_PUT 112
    mv      a1, s1
    mv      a2, s2
    COPY_PACKED (FL + 48)
    LEAVE   208
END_FUNCTION libp2p_pb_bytes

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
.space 208

/*
 * libp2p_der_get(dst, p, end) -> the position after a DER INTEGER at p, its
 * value written as 32 bytes big endian at dst; 0 when it is not a positive
 * INTEGER of at most 32 bytes of value.
 */
LOCAL_FUNCTION libp2p_der_get
    ENTER   160
    mv      s1, a0
    sub     t0, a2, a1
    li      t1, 2
    bltu    t0, t1, 8f
    lbu     t1, 0(a1)
    li      t2, 2
    bne     t1, t2, 8f
    lbu     t3, 1(a1)
    addi    s2, a1, 2
    addi    t0, t0, -2
    bltu    t0, t3, 8f
    beqz    t3, 8f
    lbu     t4, 0(s2)
    andi    t4, t4, 0x80
    bnez    t4, 8f                          # negative
    add     s3, s2, t3                      # the end of the integer
1:  li      t4, 32                          # leading zero bytes beyond 32
    bgeu    t4, t3, 2f
    lbu     t4, 0(s2)
    bnez    t4, 8f
    addi    s2, s2, 1
    addi    t3, t3, -1
    j       1b
2:  mv      s4, t3
    mv      a0, s1
    li      a1, 32
    ZERO_FULL FL
    li      t0, 32
    sub     t0, t0, s4
    add     a0, s1, t0
    mv      a1, s2
    mv      a2, s4
    COPY_PACKED FL
    mv      a0, s3
    j       9f
8:  li      a0, 0
9:  LEAVE   160
END_FUNCTION libp2p_der_get

/*
 * libp2p_der_decode(sig, p, n) -> 1 when the n bytes at p are a DER SEQUENCE of
 * two positive INTEGERs r and s, written as 64 bytes big endian at sig;
 * else 0.
 */
LOCAL_FUNCTION libp2p_der_decode
    ENTER   0
    mv      s1, a0
    add     s2, a1, a2                      # end
    li      t0, 8
    bltu    a2, t0, 8f
    lbu     t0, 0(a1)
    li      t1, 0x30
    bne     t0, t1, 8f
    lbu     t0, 1(a1)
    addi    t1, a2, -2
    bne     t0, t1, 8f
    addi    a1, a1, 2
    mv      a0, s1
    mv      a2, s2
    call    libp2p_der_get
    beqz    a0, 8f
    mv      a1, a0
    addi    a0, s1, 32
    mv      a2, s2
    call    libp2p_der_get
    bne     a0, s2, 8f
    li      a0, 1
    j       9f
8:  li      a0, 0
9:  LEAVE   0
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
    call    libp2p_pb_bytes
    li      a1, 2
    addi    a2, s9, ST_NOISE_SIG
    ld      a3, ST_NOISE_SIG_LEN(s9)
    call    libp2p_pb_bytes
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
    addi    a0, sp, (FL + VS_SIG)
    mv      a1, s4
    mv      a2, s5
    call    libp2p_der_decode
    beqz    a0, 8f
    addi    a0, sp, (FL + VS_SIG + 32)
    call    libp2p_low_s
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

/*
 * libp2p_low_s(s): when the 32-byte big-endian s is above n / 2 of secp256k1,
 * replaces it with n - s. A leaf. a2 to a5 s as big-endian limbs, most
 * significant first.
 */
LOCAL_FUNCTION libp2p_low_s
    UNWIND_END_PROLOGUE
    BE64    a2, a0, 0, t0
    BE64    a3, a0, 8, t0
    BE64    a4, a0, 16, t0
    BE64    a5, a0, 24, t0
    lla     a6, 410f                        # n / 2
    ld      a7, 0(a6)                       # s > n / 2, most significant limb first
    bltu    a7, a2, 1f
    bltu    a2, a7, 9f
    ld      a7, 8(a6)
    bltu    a7, a3, 1f
    bltu    a3, a7, 9f
    ld      a7, 16(a6)
    bltu    a7, a4, 1f
    bltu    a4, a7, 9f
    ld      a7, 24(a6)
    bgeu    a7, a5, 9f
1:  ld      t1, 56(a6)                      # n - s, least significant limb first
    sltu    t5, t1, a5
    sub     t1, t1, a5
    ld      t2, 48(a6)
    sltu    t6, t2, a4
    sub     t2, t2, a4
    sltu    a7, t2, t5
    sub     t2, t2, t5
    or      t6, t6, a7
    ld      t3, 40(a6)
    sltu    t5, t3, a3
    sub     t3, t3, a3
    sltu    a7, t3, t6
    sub     t3, t3, t6
    or      t5, t5, a7
    ld      t4, 32(a6)
    sub     t4, t4, a2
    sub     t4, t4, t5
    STBE    t4, a0, 0, a7
    STBE    t3, a0, 8, a7
    STBE    t2, a0, 16, a7
    STBE    t1, a0, 24, a7
9:  ret
END_FUNCTION libp2p_low_s

    .p2align 3
/* n / 2, then n, of secp256k1: big-endian limbs, most significant first. */
410:
    .quad   0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x5D576E7357A4501D, 0xDFE92F46681B20A0
    .quad   0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE, 0xBAAEDCE6AF48A03B, 0xBFD25E8CD0364141
