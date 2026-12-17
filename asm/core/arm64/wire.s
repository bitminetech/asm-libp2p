/*
 * Wire helpers of the ARM64 core: unsigned varints (multiformats
 * unsigned-varint), protobuf fields, public keys and peer IDs (libp2p
 * peer-ids), DER signatures, identity signatures. Included by libp2p.s.
 */

/* ---------------------------------------------------------------- Varints */

/* libp2p_varint_put(value, out) -> status; out: length then 16 bytes. */
LOCAL_FUNCTION libp2p_varint_put
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    stp     xzr, xzr, [x1, #8]
    add     x3, x1, #8
1:  cmp     x2, #0x80
    b.lo    2f
    orr     x0, x2, #0x80
    strb    w0, [x3], #1
    lsr     x2, x2, #7
    b       1b
2:  strb    w2, [x3], #1
    sub     x3, x3, x1
    sub     x3, x3, #8
    str     x3, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_varint_put

/* libp2p_varint_len(value*, bytes*) -> status. A leaf. */
LOCAL_FUNCTION libp2p_varint_len
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    mov     x3, #1
1:  cmp     x2, #0x80
    b.lo    2f
    lsr     x2, x2, #7
    add     x3, x3, #1
    b       1b
2:  str     x3, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_varint_len

/* Convert a bounded cursor pair and recover the portable result words. */
.macro VARINT_GET
    sub     x1, x1, x0
    str     x1, [sp, #104]
    add     x2, sp, #128
    mov     x3, #0
970:
    cmp     x3, x1
    b.hs    971f
    cmp     x3, #10
    b.eq    971f
    ldrb    w4, [x0, x3]
    strb    w4, [x2, x3]
    add     x3, x3, #1
    b       970b
971:
    str     x3, [sp, #96]
    mov     x0, x2
    add     x1, sp, #96
    add     x2, sp, #112
    bl      libp2p_varint_get
    ldp     x0, x1, [sp, #112]
.endm

/* ---------------------------------------------------------------- Protobuf */

/* Encode one unsigned word at the wire cursor. */
.macro PUT_WIRE_WORD
1:  cmp     x5, #128
    b.lo    2f
    orr     x6, x5, #128
    strb    w6, [x4]
    add     x4, x4, #1
    lsr     x5, x5, #7
    b       1b
2:  strb    w5, [x4]
    add     x4, x4, #1
.endm

/* libp2p_pb_bytes(request, source, destination, written) -> status.
 * Four request words describe the field, byte count and two slice offsets. */
LOCAL_FUNCTION libp2p_pb_bytes
    UNWIND_END_PROLOGUE
    ldr     x4, [x0, #16]
    add     x1, x1, x4
    ldr     x4, [x0, #24]
    add     x2, x2, x4
    mov     x4, x2
    ldr     x5, [x0]
    lsl     x5, x5, #3
    add     x5, x5, #2
    PUT_WIRE_WORD
    ldr     x5, [x0, #8]
    PUT_WIRE_WORD
    ldr     x5, [x0, #8]
1:  cbz     x5, 2f
    ldrb    w6, [x1]
    strb    w6, [x4]
    add     x1, x1, #1
    add     x4, x4, #1
    sub     x5, x5, #1
    b       1b
2:  sub     x4, x4, x2
    str     x4, [x3]
    mov     x0, #0
    ret
END_FUNCTION libp2p_pb_bytes
.purgem PUT_WIRE_WORD
.p2align 4
.space 176

/* The caller owns the cursor. Keep it outside the four portable words
 * and append only the returned count to the existing wire position. */
.macro PB_BYTES_CALL off
    str     x0, [sp, #(\off + 40)]
    str     x1, [sp, #(\off)]
    str     x3, [sp, #(\off + 8)]
    and     x4, x2, #7
    str     x4, [sp, #(\off + 16)]
    and     x4, x0, #7
    str     x4, [sp, #(\off + 24)]
    and     x1, x2, #-8
    and     x2, x0, #-8
    add     x0, sp, #(\off)
    add     x3, x0, #32
    bl      libp2p_pb_bytes
    ldr     x0, [sp, #(\off + 40)]
    ldr     x1, [sp, #(\off + 32)]
    add     x0, x0, x1
.endm

/* Declare this sibling before the owning function so COFF names the
 * typed Mplex owner when unwinding the shared entry. */
.set libp2p_pb_head, libp2p_pb_varint

/* Append only the used byte prefixes of the two fixed-size records. */
.macro PB_PAIR_CALL off, callee
    stp     x1, x2, [sp, #(\off)]
    str     x0, [sp, #(\off + 64)]
    add     x0, sp, #(\off)
    add     x1, sp, #(\off + 16)
    bl      \callee
    ldr     x0, [sp, #(\off + 64)]
    ldr     x1, [sp, #(\off + 16)]
    add     x3, sp, #(\off + 24)
91: ldrb    w2, [x3], #1
    strb    w2, [x0], #1
    subs    x1, x1, #1
    b.ne    91b
    ldr     x1, [sp, #(\off + 40)]
    add     x3, sp, #(\off + 48)
92: ldrb    w2, [x3], #1
    strb    w2, [x0], #1
    subs    x1, x1, #1
    b.ne    92b
.endm

.macro PB_VARINT_CALL off
    lsl     x1, x1, #3
    PB_PAIR_CALL \off, libp2p_pb_varint
.endm

/* Store the scalar operands in aligned caller slots and pass their addresses.
 * GossipSub uses modular length arithmetic. Subtract 128 when n > UINT64_MAX-20:
 * the varint width stays 10, the checked call succeeds, and adding back 128 gives
 * the original modular result. Identify sends FIN without data on size failure. */
.macro PB_SIZE_CALL off, out, wrap, failure=0
    .if \wrap
    cmn     x1, #20
    cset    x3, cs
    lsl     x3, x3, #7
    sub     x1, x1, x3
    str     x3, [sp, #(\out + 8)]
    .endif
    stp     x0, x1, [sp, #\off]
    add     x0, sp, #\off
    add     x1, sp, #(\off + 8)
    add     x2, sp, #\out
    bl      libp2p_pb_size
    .if !\wrap
    cbnz    x0, \failure
    .endif
    ldr     x0, [sp, #\out]
    .if \wrap
    ldr     x3, [sp, #(\out + 8)]
    add     x0, x0, x3
    .endif
.endm

/* ---------------------------------------------------------------- Keys and peer IDs */

/* libp2p_key_proto(slice, source, encoded) -> status.
 * Encode the validated key type and bytes in protobuf field order. */
LOCAL_FUNCTION libp2p_key_proto
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    ldr     x4, [x0, #8]
    add     x1, x1, x4
    mov     x6, #8
    strb    w6, [x2, #8]
    sub     x4, x3, #31
    strb    w4, [x2, #9]
    mov     x6, #18
    strb    w6, [x2, #10]
    strb    w3, [x2, #11]
    add     x4, x3, #4
    str     x4, [x2]
    add     x5, x2, #12
    mov     x2, #0
2:  cmp     x2, x3
    b.eq    3f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       2b
3:  mov     x0, #0
    ret
END_FUNCTION libp2p_key_proto

/* libp2p_peer_id(slice, source, encoded) -> status.
 * A verified key has 32 Ed25519 bytes or 33 compressed secp256k1 bytes.
 * Encode the identity multihash and its two PublicKey protobuf fields. */
LOCAL_FUNCTION libp2p_peer_id
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    ldr     x4, [x0, #8]
    add     x1, x1, x4
    strb    wzr, [x2, #8]
    add     x4, x3, #4
    strb    w4, [x2, #9]
    mov     x6, #8
    strb    w6, [x2, #10]
    sub     x4, x3, #31
    strb    w4, [x2, #11]
    mov     x6, #18
    strb    w6, [x2, #12]
    strb    w3, [x2, #13]
    add     x4, x3, #6
    str     x4, [x2]
    add     x5, x2, #14
    mov     x2, #0
2:  cmp     x2, x3
    b.eq    3f
    ldrb    w6, [x1, x2]
    strb    w6, [x5, x2]
    add     x2, x2, #1
    b       2b
3:  mov     x0, #0
    ret
END_FUNCTION libp2p_peer_id

/* Preserve the reviewed Mplex writer call displacements. */
.space 384

/* ---------------------------------------------------------------- DER signatures (secp256k1) */

/* libp2p_der_int(src, dst, written) -> status. Write one unsigned 32-byte scalar. */
LOCAL_FUNCTION libp2p_der_int
    UNWIND_END_PROLOGUE
    mov     x3, #32
1:  ldrb    w4, [x0]
    cmp     x3, #1
    b.eq    2f
    cbnz    w4, 2f
    add     x0, x0, #1
    sub     x3, x3, #1
    b       1b
2:  mov     w5, #2
    strb    w5, [x1]
    mov     x5, x3
    cmp     w4, #128
    b.lo    3f
    strb    wzr, [x1, #2]
    add     x5, x5, #1
    strb    w5, [x1, #1]
    add     x1, x1, #3
    b       4f
3:  strb    w5, [x1, #1]
    add     x1, x1, #2
4:  add     x5, x5, #2
    str     x5, [x2]
5:  ldrb    w4, [x0]
    strb    w4, [x1]
    add     x0, x0, #1
    add     x1, x1, #1
    sub     x3, x3, #1
    cbnz    x3, 5b
    mov     x0, #0
    ret
END_FUNCTION libp2p_der_int

/* libp2p_der_encode(src, dst, written) -> status. Encode both scalars and write the byte count. */
LOCAL_FUNCTION libp2p_der_encode
    stp     x29, x30, [sp, #-64]!
    UNWIND_SAVE_FPLR_X 64
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    add     x1, x1, #2
    add     x2, sp, #40
    bl      libp2p_der_int
    ldr     x0, [sp, #16]
    add     x0, x0, #32
    ldr     x1, [sp, #24]
    ldr     x3, [sp, #40]
    add     x1, x1, #2
    add     x1, x1, x3
    add     x2, sp, #48
    bl      libp2p_der_int
    ldr     x0, [sp, #40]
    ldr     x3, [sp, #48]
    add     x0, x0, x3
    ldr     x1, [sp, #24]
    mov     w3, #0x30
    strb    w3, [x1, #0]
    strb    w0, [x1, #1]
    add     x0, x0, #2
    ldr     x2, [sp, #32]
    str     x0, [x2]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #64
    UNWIND_RESTORE_FPLR_X 64
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_der_encode

/* Keep the reviewed cross-section call displacements stable. */
.p2align 4
.space 256

/* libp2p_der_get(input, bounds, next, magnitude) -> status. */
LOCAL_FUNCTION libp2p_der_get
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #16]
    cmp     x9, #8
    b.lo    9f
    ldr     x9, [x1, #24]
    cmp     x9, #32
    b.lo    9f
    ldr     x8, [x1, #8]
    ldr     x9, [x1]
    cmp     x8, x9
    b.hi    8f
    sub     x9, x9, x8
    cmp     x9, #3
    b.lo    8f
    add     x0, x0, x8
    ldrb    w10, [x0]
    cmp     x10, #2
    b.ne    8f
    ldrb    w10, [x0, #1]
    cbz     x10, 8f
    cmp     x10, #33
    b.hi    8f
    sub     x9, x9, #2
    cmp     x10, x9
    b.hi    8f
    add     x0, x0, #2
    ldrb    w11, [x0]
    cmp     x11, #128
    b.hs    8f
    cbnz    x11, 1f
    cmp     x10, #1
    b.eq    8f
    ldrb    w11, [x0, #1]
    cmp     x11, #128
    b.lo    8f
    b       2f
1:  cmp     x10, #32
    b.hi    8f
2:  add     x8, x8, x10
    add     x8, x8, #2
    str     x8, [x2]
    cmp     x10, #33
    b.ne    3f
    add     x0, x0, #1
    sub     x10, x10, #1
3:  mov     x9, #32
    sub     x9, x9, x10
    cbz     x9, 5f
4:  strb    wzr, [x3]
    add     x3, x3, #1
    sub     x9, x9, #1
    cbnz    x9, 4b
5:  ldrb    w11, [x0]
    strb    w11, [x3]
    add     x0, x0, #1
    add     x3, x3, #1
    sub     x10, x10, #1
    cbnz    x10, 5b
    mov     x0, #0
    ret
8:  str     xzr, [x2]
    mov     x0, #0
    ret
9:  mov     x0, #1
    ret
END_FUNCTION libp2p_der_get

/* libp2p_der_decode(input, bounds, found, signature) -> status. */
LOCAL_FUNCTION libp2p_der_decode
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    cmp     x9, #8
    b.lo    7f
    ldr     x9, [x1, #16]
    cmp     x9, #64
    b.lo    7f
    stp     x0, x2, [sp, #56]
    str     x3, [sp, #72]
    ldr     x9, [x1]
    cmp     x9, #8
    b.lo    8f
    cmp     x9, #72
    b.hi    8f
    ldrb    w10, [x0]
    cmp     w10, #0x30
    b.ne    8f
    ldrb    w10, [x0, #1]
    sub     x11, x9, #2
    cmp     x10, x11
    b.ne    8f
    mov     x10, #2
    stp     x9, x10, [sp, #16]
    mov     x9, #8
    mov     x10, #32
    stp     x9, x10, [sp, #32]
    add     x1, sp, #16
    add     x2, sp, #48
    bl      libp2p_der_get
    ldr     x9, [sp, #48]
    cbz     x9, 8f
    str     x9, [sp, #24]
    ldr     x0, [sp, #56]
    add     x1, sp, #16
    add     x2, sp, #48
    ldr     x3, [sp, #72]
    add     x3, x3, #32
    bl      libp2p_der_get
    ldr     x9, [sp, #48]
    ldr     x10, [sp, #16]
    cmp     x9, x10
    b.ne    8f
    mov     x9, #1
    b       9f
7:  mov     x0, #1
    b       6f
8:  mov     x9, #0
9:  ldr     x2, [sp, #64]
    str     x9, [x2]
    mov     x0, #0
6:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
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
 * Work: the scratch work area at x19.
 */
.set SS_MSG, 0                          /* ByteList: 24 + 56 bytes */
.set SS_HASH, 80                        /* 32 bytes */
.set SS_SIG, 112                        /* 64 bytes */
LOCAL_FUNCTION libp2p_sign_static
    ENTER   160, 192
    mov     x19, sp
    mov     x9, #80
    mov     x10, #56
    str     x9, [x19, #SS_MSG]
    mov     x9, #LIBP2P_BL_FIXED
    str     x9, [x19, #SS_MSG + 8]
    str     x10, [x19, #SS_MSG + 16]
    add     x0, x19, #SS_MSG + 24
    adr     x1, 400b
    mov     x2, #NOISE_SIG_PREFIX
    COPY_PACKED (96 + 192)
    add     x1, x27, #ST_NOISE_PUB
    mov     x2, #32
    COPY_PACKED (96 + 192)
    ldr     x9, [x27, #ST_KEY_TYPE]
    cmp     x9, #LIBP2P_KEY_ED25519
    b.ne    1f
    add     x0, x27, #ST_PRIVATE_KEY
    add     x1, x19, #SS_MSG
    add     x2, x27, #ST_NOISE_SIG
    CALL_GLOBAL crypto_ed25519_sign
    mov     x9, #64
    str     x9, [x27, #ST_NOISE_SIG_LEN]
    b       2f
1:  add     x0, x19, #SS_MSG
    add     x1, x19, #SS_HASH
    CALL_GLOBAL crypto_sha256
    add     x0, x27, #ST_PRIVATE_KEY
    add     x1, x19, #SS_HASH
    add     x2, x19, #SS_SIG
    CALL_GLOBAL crypto_secp256k1_sign
    add     x0, x19, #SS_SIG
    add     x1, x27, #ST_NOISE_SIG
    add     x2, x27, #ST_NOISE_SIG_LEN
    bl      libp2p_der_encode
2:  add     x20, x27, #ST_PAYLOAD
    ldr     x9, [x27, #ST_PUBLIC_LEN]
    stp     x9, xzr, [x19, #48]
    add     x0, x19, #48
    add     x1, x27, #ST_PUBLIC_KEY
    mov     x2, x19
    bl      libp2p_key_proto
    mov     x0, x20
    mov     x1, #1
    add     x2, x19, #8
    ldr     x3, [x19]
    PB_BYTES_CALL 288
    mov     x1, #2
    add     x2, x27, #ST_NOISE_SIG
    ldr     x3, [x27, #ST_NOISE_SIG_LEN]
    PB_BYTES_CALL 288
    sub     x0, x0, x20
    str     x0, [x27, #ST_PAYLOAD_LEN]
    LEAVE   160, 192
END_FUNCTION libp2p_sign_static

/*
 * libp2p_verify_static(type, key, key length, sig, sig length, static key)
 * -> 1 when sig is a valid identity signature of
 * "noise-libp2p-static-key:" || the 32-byte static key, by the key of the
 * type; else 0. A secp256k1 s above n / 2 is taken as n - s.
 */
.set VS_MSG, 0                          /* ByteList: 24 + 56 bytes */
.set VS_HASH, 80
.set VS_SIG, 112                        /* 64 bytes */
.set VS_VALID, 176
.set VS_KEY, 184                        /* 40 bytes */
LOCAL_FUNCTION libp2p_verify_static
    ENTER   160, 224
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    mov     x9, #80
    str     x9, [sp, #VS_MSG]
    mov     x9, #LIBP2P_BL_FIXED
    str     x9, [sp, #VS_MSG + 8]
    mov     x9, #56
    str     x9, [sp, #VS_MSG + 16]
    add     x0, sp, #VS_MSG + 24
    adr     x1, 400b
    mov     x2, #NOISE_SIG_PREFIX
    COPY_PACKED (96 + 224)
    mov     x1, x24
    mov     x2, #32
    COPY_PACKED (96 + 224)
    add     x0, sp, #VS_KEY                 /* the key, aligned */
    mov     x1, x20
    mov     x2, x21
    COPY_PACKED (96 + 224)
    cmp     x19, #LIBP2P_KEY_ED25519
    b.ne    1f
    cmp     x21, #32
    b.ne    8f
    cmp     x23, #64
    b.ne    8f
    add     x0, sp, #VS_SIG
    mov     x1, x22
    mov     x2, #64
    COPY_PACKED (96 + 224)
    add     x0, sp, #VS_KEY
    add     x1, sp, #VS_MSG
    add     x2, sp, #VS_SIG
    add     x3, sp, #VS_VALID
    CALL_GLOBAL crypto_ed25519_verify
    cbnz    x0, 8f
    ldr     x0, [sp, #VS_VALID]
    b       9f
1:  cmp     x19, #LIBP2P_KEY_SECP256K1
    b.ne    8f
    cmp     x21, #33
    b.ne    8f
    /* Reuse the expired copy workspace for the aligned public DER bytes.
     * The hash slot holds the three bounds until decoding is complete. */
    cmp     x23, #72
    b.hi    8f
    add     x0, sp, #(96 + 224)
    mov     x9, #0
4:  cmp     x9, x23
    b.hs    5f
    ldrb    w10, [x22, x9]
    strb    w10, [x0, x9]
    add     x9, x9, #1
    b       4b
5:  add     x1, sp, #VS_HASH
    mov     x9, #8
    stp     x23, x9, [x1]
    mov     x9, #64
    str     x9, [x1, #16]
    add     x2, sp, #VS_VALID
    add     x3, sp, #VS_SIG
    bl      libp2p_der_decode
    cbnz    x0, 8f
    ldr     x0, [sp, #VS_VALID]
    cbz     x0, 8f
    add     x0, sp, #VS_SIG + 32
    bl      libp2p_low_s
    cbnz    x0, 8f
    add     x0, sp, #VS_MSG
    add     x1, sp, #VS_HASH
    CALL_GLOBAL crypto_sha256
    add     x0, sp, #VS_KEY
    add     x1, sp, #VS_HASH
    add     x2, sp, #VS_SIG
    add     x3, sp, #VS_VALID
    CALL_GLOBAL crypto_secp256k1_verify
    cbnz    x0, 8f
    ldr     x0, [sp, #VS_VALID]
    b       9f
8:  mov     x0, #0
9:  LEAVE   160, 224
END_FUNCTION libp2p_verify_static

/* Preserve previously checked calls across the wire section. */
.p2align 4
.space 32

/* libp2p_low_s(s) -> status. Reject invalid scalars before storing. */
LOCAL_FUNCTION libp2p_low_s
    UNWIND_END_PROLOGUE
    ldp     x2, x3, [x0]
    ldp     x4, x5, [x0, #16]
    rev     x2, x2
    rev     x3, x3
    rev     x4, x4
    rev     x5, x5
    orr     x6, x2, x3
    orr     x6, x6, x4
    orr     x6, x6, x5
    cbz     x6, 8f
    /* n / 2 = 7FFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF 5D576E73 57A4501D DFE92F46 681B20A0 */
    MOV64   x6, 0x7FFFFFFFFFFFFFFF
    mov     x7, #-1
    MOV64   x8, 0x5D576E7357A4501D
    MOV64   x9, 0xDFE92F46681B20A0
    cmp     x2, x6
    b.hi    1f
    b.lo    9f
    cmp     x3, x7
    b.hi    1f
    b.lo    9f
    cmp     x4, x8
    b.hi    1f
    b.lo    9f
    cmp     x5, x9
    b.ls    9f
1:  /* s = n - s, with n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE BAAEDCE6 AF48A03B BFD25E8C D0364141 */
    MOV64   x9, 0xBFD25E8CD0364141
    MOV64   x8, 0xBAAEDCE6AF48A03B
    mov     x7, #-2
    mov     x6, #-1
    subs    x5, x9, x5
    sbcs    x4, x8, x4
    sbcs    x3, x7, x3
    sbcs    x2, x6, x2
    b.lo    8f
    orr     x6, x2, x3
    orr     x6, x6, x4
    orr     x6, x6, x5
    cbz     x6, 8f
    rev     x2, x2
    rev     x3, x3
    rev     x4, x4
    rev     x5, x5
    stp     x2, x3, [x0]
    stp     x4, x5, [x0, #16]
9:  mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_INVALID_SCALAR
    ret
END_FUNCTION libp2p_low_s

/* Pass the trusted extent and start offset. Rebase only byte slices. */
.macro PB_NEXT slot, cursor
    subs    x2, x1, x0
    csel    x2, x2, xzr, hs
    and     x3, x0, #7
    and     x0, x0, #-8
    add     x1, sp, #\slot
    stp     x3, x2, [x1]
    bl      libp2p_pb_next
    add     x6, sp, #\slot
    ldp     x0, x1, [x6]
    ldp     x2, x3, [x6, #16]
    ldp     x4, x5, [x6, #32]
    add     x5, x5, \cursor
    cmp     x2, #2
    add     x6, x3, \cursor
    csel    x3, x6, x3, eq
.endm
