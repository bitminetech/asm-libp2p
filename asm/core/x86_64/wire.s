/*
 * Wire helpers of the x86-64 core: unsigned varints (multiformats
 * unsigned-varint), protobuf fields, public keys and peer IDs (libp2p
 * peer-ids), DER signatures, identity signatures. Included by libp2p.s.
 */

/* ---------------------------------------------------------------- Varints */

/* libp2p_varint_put(value, out) -> status; out: length then 16 bytes. */
LOCAL_FUNCTION libp2p_varint_put
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdx
    movq    $0, 8(%rsi)
    movq    $0, 16(%rsi)
    lea     8(%rsi), %rcx
1:  cmp     $0x80, %rdx
    jb      2f
    mov     %edx, %eax
    or      $0x80, %eax
    movb    %al, (%rcx)
    inc     %rcx
    shr     $7, %rdx
    jmp     1b
2:  movb    %dl, (%rcx)
    inc     %rcx
    sub     %rsi, %rcx
    sub     $8, %rcx
    mov     %rcx, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_varint_put

/* libp2p_varint_len(value*, bytes*) -> status. A leaf. */
LOCAL_FUNCTION libp2p_varint_len
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdx
    mov     $1, %eax
1:  cmp     $0x80, %rdx
    jb      2f
    shr     $7, %rdx
    inc     %rax
    jmp     1b
2:  mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_varint_len

/* Convert a bounded cursor pair and recover the portable result words. */
.macro VARINT_GET
    sub     %rdi, %rsi
    mov     %rsi, 40(%rsp)
    xor     %ecx, %ecx
970:
    cmp     %rsi, %rcx
    jae     971f
    cmp     $(10), %ecx
    je      971f
    mov     (%rdi,%rcx), %al
    mov     %al, 64(%rsp,%rcx)
    inc     %ecx
    jmp     970b
971:
    mov     %rcx, 32(%rsp)
    lea     64(%rsp), %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_varint_get
    mov     48(%rsp), %rax
    mov     56(%rsp), %rdx
.endm

/* ---------------------------------------------------------------- Protobuf */

/* Encode one unsigned word at the wire cursor. */
.macro PUT_WIRE_WORD
1:  cmp     $(128), %rax
    jb      2f
    mov     %rax, %r9
    or      $(128), %r9
    mov     %r9b, (%r8)
    inc     %r8
    shr     $(7), %rax
    jmp     1b
2:  mov     %al, (%r8)
    inc     %r8
.endm

/* libp2p_pb_bytes(request, source, destination, written) -> status.
 * Four request words describe the field, byte count and two slice offsets. */
LOCAL_FUNCTION libp2p_pb_bytes
    UNWIND_END_PROLOGUE
    add     16(%rdi), %rsi
    add     24(%rdi), %rdx
    mov     %rdx, %r8
    mov     (%rdi), %rax
    shl     $3, %rax
    add     $2, %rax
    PUT_WIRE_WORD
    mov     8(%rdi), %rax
    PUT_WIRE_WORD
    mov     8(%rdi), %rax
1:  test    %rax, %rax
    jz      2f
    movzbl  (%rsi), %r9d
    mov     %r9b, (%r8)
    inc     %rsi
    inc     %r8
    dec     %rax
    jmp     1b
2:  sub     %rdx, %r8
    mov     %r8, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_pb_bytes
.purgem PUT_WIRE_WORD
.p2align 4
.space 176

/* The caller owns the cursor. Keep it outside the four portable words
 * and append only the returned count to the existing wire position. */
.macro PB_BYTES_CALL off
    mov     %rdi, (\off + 40)(%rsp)
    mov     %rsi, (\off)(%rsp)
    mov     %rcx, (\off + 8)(%rsp)
    mov     %rdx, %rsi
    and     $(7), %rdx
    mov     %rdx, (\off + 16)(%rsp)
    mov     %rdi, %rdx
    and     $(7), %rdi
    mov     %rdi, (\off + 24)(%rsp)
    and     $(-8), %rsi
    and     $(-8), %rdx
    lea     (\off)(%rsp), %rdi
    lea     (\off + 32)(%rsp), %rcx
    call    libp2p_pb_bytes
    mov     (\off + 40)(%rsp), %rax
    add     (\off + 32)(%rsp), %rax
.endm

/* Declare this sibling before the owning function so COFF names the
 * typed Mplex owner when unwinding the shared entry. */
.set libp2p_pb_head, libp2p_pb_varint

/* Append only the used byte prefixes of the two fixed-size records. */
.macro PB_PAIR_CALL off, callee
    mov     %rsi, (\off)(%rsp)
    mov     %rdx, (\off + 8)(%rsp)
    mov     %rdi, (\off + 64)(%rsp)
    lea     (\off)(%rsp), %rdi
    lea     (\off + 16)(%rsp), %rsi
    call    \callee
    mov     (\off + 64)(%rsp), %rdi
    mov     (\off + 16)(%rsp), %rcx
    lea     (\off + 24)(%rsp), %rsi
    rep movsb
    mov     (\off + 40)(%rsp), %rcx
    lea     (\off + 48)(%rsp), %rsi
    rep movsb
    mov     %rdi, %rax
.endm

.macro PB_VARINT_CALL off
    shl     $3, %rsi
    PB_PAIR_CALL \off, libp2p_pb_varint
.endm

/* Store the scalar operands in aligned caller slots and pass their addresses.
 * GossipSub uses modular length arithmetic. Subtract 128 when n > UINT64_MAX-20:
 * the varint width stays 10, the checked call succeeds, and adding back 128 gives
 * the original modular result. Identify sends FIN without data on size failure. */
.macro PB_SIZE_CALL off, out, wrap, failure=0
    .if \wrap
    xor     %ecx, %ecx
    cmp     $(-21), %rsi
    seta    %cl
    shl     $(7), %rcx
    sub     %rcx, %rsi
    mov     %rcx, (\out + 8)(%rsp)
    .endif
    mov     %rdi, \off(%rsp)
    mov     %rsi, (\off + 8)(%rsp)
    lea     \off(%rsp), %rdi
    lea     (\off + 8)(%rsp), %rsi
    lea     \out(%rsp), %rdx
    call    libp2p_pb_size
    .if !\wrap
    test    %eax, %eax
    jnz     \failure
    .endif
    mov     \out(%rsp), %rax
    .if \wrap
    add     (\out + 8)(%rsp), %rax
    .endif
.endm

/* ---------------------------------------------------------------- Keys and peer IDs */

/* libp2p_key_proto(slice, source, encoded) -> status.
 * Encode the validated key type and bytes in protobuf field order. */
LOCAL_FUNCTION libp2p_key_proto
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     8(%rdi), %r8
    add     %r8, %rsi
    movb    $8, 8(%rdx)
    lea     -31(%rcx), %r8
    mov     %r8b, 9(%rdx)
    movb    $18, 10(%rdx)
    mov     %cl, 11(%rdx)
    lea     4(%rcx), %r8
    mov     %r8, (%rdx)
    lea     12(%rdx), %r9
    mov     $0, %eax
2:  cmp     %rcx, %rax
    je      3f
    movzbq  (%rsi,%rax), %r8
    mov     %r8b, (%r9,%rax)
    add     $1, %rax
    jmp     2b
3:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_key_proto

/* Preserve the reviewed Mplex writer call displacements. */
.space 164

/* libp2p_peer_id(slice, source, encoded) -> status.
 * A verified key has 32 Ed25519 bytes or 33 compressed secp256k1 bytes.
 * Encode the identity multihash and its two PublicKey protobuf fields. */
LOCAL_FUNCTION libp2p_peer_id
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     8(%rdi), %r8
    add     %r8, %rsi
    movb    $0, 8(%rdx)
    lea     4(%rcx), %r8
    mov     %r8b, 9(%rdx)
    movb    $8, 10(%rdx)
    lea     -31(%rcx), %r8
    mov     %r8b, 11(%rdx)
    movb    $18, 12(%rdx)
    mov     %cl, 13(%rdx)
    lea     6(%rcx), %r8
    mov     %r8, (%rdx)
    lea     14(%rdx), %r9
    mov     $0, %eax
2:  cmp     %rcx, %rax
    je      3f
    movzbq  (%rsi,%rax), %r8
    mov     %r8b, (%r9,%rax)
    add     $1, %rax
    jmp     2b
3:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_peer_id

/* ---------------------------------------------------------------- DER signatures (secp256k1) */

/* libp2p_der_int(src, dst, written) -> status. Write one unsigned 32-byte scalar. */
LOCAL_FUNCTION libp2p_der_int
    UNWIND_END_PROLOGUE
    mov     $32, %ecx
1:  movzbl  (%rdi), %eax
    cmp     $1, %ecx
    je      2f
    test    %eax, %eax
    jne     2f
    add     $1, %rdi
    sub     $1, %ecx
    jmp     1b
2:  mov     $2, %r8d
    mov     %r8b, (%rsi)
    mov     %ecx, %r8d
    mov     %rsi, %r9
    add     $2, %rsi
    cmp     $128, %eax
    jb      3f
    movb    $0, (%rsi)
    add     $1, %rsi
    add     $1, %r8d
3:  mov     %r8b, 1(%r9)
    add     $2, %r8
    mov     %r8, (%rdx)
4:  movzbl  (%rdi), %eax
    mov     %al, (%rsi)
    add     $1, %rdi
    add     $1, %rsi
    sub     $1, %ecx
    jne     4b
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_der_int

/* libp2p_der_encode(src, dst, written) -> status. Encode both scalars and write the byte count. */
LOCAL_FUNCTION libp2p_der_encode
    sub     $(40), %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    add     $2, %rsi
    lea     24(%rsp), %rdx
    call    libp2p_der_int
    mov     0(%rsp), %rdi
    add     $32, %rdi
    mov     8(%rsp), %rsi
    mov     24(%rsp), %rax
    lea     2(%rsi,%rax), %rsi
    lea     32(%rsp), %rdx
    call    libp2p_der_int
    mov     24(%rsp), %rax
    add     32(%rsp), %rax
    mov     8(%rsp), %rsi
    movb    $0x30, 0(%rsi)
    movb    %al, 1(%rsi)
    add     $2, %rax
    mov     16(%rsp), %rdx
    mov     %rax, 0(%rdx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(40), %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_der_encode

/* Keep the reviewed cross-section call displacements stable. */
.p2align 4
.space 240

/* libp2p_der_get(input, bounds, next, magnitude) -> status. */
LOCAL_FUNCTION libp2p_der_get
    cmpq    $8, 16(%rsi)
    jb      9f
    cmpq    $32, 24(%rsi)
    jb      9f
    mov     8(%rsi), %r8
    mov     (%rsi), %r9
    cmp     %r9, %r8
    ja      8f
    sub     %r8, %r9
    cmp     $3, %r9
    jb      8f
    add     %r8, %rdi
    cmpb    $2, (%rdi)
    jne     8f
    movzbl  1(%rdi), %r10d
    test    %r10, %r10
    jz      8f
    cmp     $33, %r10
    ja      8f
    sub     $2, %r9
    cmp     %r9, %r10
    ja      8f
    add     $2, %rdi
    movzbl  (%rdi), %r11d
    cmp     $128, %r11
    jae     8f
    test    %r11, %r11
    jnz     1f
    cmp     $1, %r10
    je      8f
    movzbl  1(%rdi), %r11d
    cmp     $128, %r11
    jb      8f
    jmp     2f
1:  cmp     $32, %r10
    ja      8f
2:  lea     2(%r8,%r10), %rax
    mov     %rax, (%rdx)
    cmp     $33, %r10
    jne     3f
    inc     %rdi
    dec     %r10
3:  mov     $32, %r9d
    sub     %r10, %r9
    jz      5f
4:  movb    $0, (%rcx)
    inc     %rcx
    dec     %r9
    jnz     4b
5:  movzbl  (%rdi), %eax
    movb    %al, (%rcx)
    inc     %rdi
    inc     %rcx
    dec     %r10
    jnz     5b
    xor     %eax, %eax
    ret
8:  movq    $0, (%rdx)
    xor     %eax, %eax
    ret
9:  mov     $1, %eax
    ret
END_FUNCTION libp2p_der_get

/* libp2p_der_decode(input, bounds, found, signature) -> status. */
LOCAL_FUNCTION libp2p_der_decode
    sub     $72, %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    cmpq    $8, 8(%rsi)
    jb      7f
    cmpq    $64, 16(%rsi)
    jb      7f
    mov     %rdi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     %rcx, 56(%rsp)
    mov     (%rsi), %r8
    cmp     $8, %r8
    jb      8f
    cmp     $72, %r8
    ja      8f
    cmpb    $0x30, (%rdi)
    jne     8f
    movzbl  1(%rdi), %eax
    lea     -2(%r8), %r9
    cmp     %r9, %rax
    jne     8f
    mov     %r8, (%rsp)
    movq    $2, 8(%rsp)
    movq    $8, 16(%rsp)
    movq    $32, 24(%rsp)
    mov     %rsp, %rsi
    lea     32(%rsp), %rdx
    call    libp2p_der_get
    mov     32(%rsp), %rax
    test    %rax, %rax
    jz      8f
    mov     %rax, 8(%rsp)
    mov     40(%rsp), %rdi
    mov     %rsp, %rsi
    lea     32(%rsp), %rdx
    mov     56(%rsp), %rcx
    add     $32, %rcx
    call    libp2p_der_get
    mov     32(%rsp), %rax
    cmp     (%rsp), %rax
    jne     8f
    mov     $1, %eax
    jmp     9f
7:  mov     $1, %eax
    jmp     6f
8:  xor     %eax, %eax
9:  mov     48(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
6:  UNWIND_BEGIN_EPILOGUE
    add     $72, %rsp
    UNWIND_FREE 72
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
 * Work: the extra area at rbx.
 */
.set SS_MSG, 0                          /* ByteList: 24 + 56 bytes */
.set SS_HASH, 80                        /* 32 bytes */
.set SS_SIG, 112                        /* 64 bytes */
LOCAL_FUNCTION libp2p_sign_static
    ENTER   160, 192
    lea     32(%rsp), %rbx
    movq    $80, SS_MSG(%rbx)
    movq    $LIBP2P_BL_FIXED, (SS_MSG + 8)(%rbx)
    movq    $56, (SS_MSG + 16)(%rbx)
    lea     (SS_MSG + 24)(%rbx), %rdi
    lea     400b(%rip), %rsi
    mov     $NOISE_SIG_PREFIX, %edx
    COPY_PACKED (40 + 192)
    mov     %rax, %rdi
    lea     ST_NOISE_PUB(%r15), %rsi
    mov     $32, %edx
    COPY_PACKED (40 + 192)
    cmpq    $LIBP2P_KEY_ED25519, ST_KEY_TYPE(%r15)
    jne     1f
    lea     ST_PRIVATE_KEY(%r15), %rdi
    lea     SS_MSG(%rbx), %rsi
    lea     ST_NOISE_SIG(%r15), %rdx
    CALL_GLOBAL crypto_ed25519_sign
    movq    $64, ST_NOISE_SIG_LEN(%r15)
    jmp     2f
1:  lea     SS_MSG(%rbx), %rdi
    lea     SS_HASH(%rbx), %rsi
    CALL_GLOBAL crypto_sha256
    lea     ST_PRIVATE_KEY(%r15), %rdi
    lea     SS_HASH(%rbx), %rsi
    lea     SS_SIG(%rbx), %rdx
    CALL_GLOBAL crypto_secp256k1_sign
    lea     SS_SIG(%rbx), %rdi
    lea     ST_NOISE_SIG(%r15), %rsi
    lea     ST_NOISE_SIG_LEN(%r15), %rdx
    call    libp2p_der_encode
2:  lea     ST_PAYLOAD(%r15), %rbp
    mov     ST_PUBLIC_LEN(%r15), %rax
    mov     %rax, 48(%rbx)
    movq    $0, 56(%rbx)
    lea     48(%rbx), %rdi
    lea     ST_PUBLIC_KEY(%r15), %rsi
    mov     %rbx, %rdx
    call    libp2p_key_proto
    mov     %rbp, %rdi
    mov     $1, %esi
    lea     8(%rbx), %rdx
    mov     (%rbx), %rcx
    PB_BYTES_CALL 224
    mov     %rax, %rdi
    mov     $2, %esi
    lea     ST_NOISE_SIG(%r15), %rdx
    mov     ST_NOISE_SIG_LEN(%r15), %rcx
    PB_BYTES_CALL 224
    sub     %rbp, %rax
    mov     %rax, ST_PAYLOAD_LEN(%r15)
    LEAVE   160, 192
END_FUNCTION libp2p_sign_static

/*
 * libp2p_verify_static(type, key, key length, sig, sig length, static key)
 * -> 1 when sig is a valid identity signature of
 * "noise-libp2p-static-key:" || the 32-byte static key, by the key of the
 * type; else 0. A secp256k1 s above n / 2 is taken as n - s.
 * rbx type, rbp key, r12 key length, r13 sig; X23 sig length, X24 static key.
 * Work: the extra area at 32(%rsp), VS offsets.
 */
.set VS_MSG, 0                          /* ByteList: 24 + 56 bytes */
.set VS_HASH, 80
.set VS_SIG, 112                        /* 64 bytes */
.set VS_VALID, 176
.set VS_KEY, 184                        /* 40 bytes */
LOCAL_FUNCTION libp2p_verify_static
    ENTER   160, 224
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, X23(%rsp)
    mov     %r9, X24(%rsp)
    movq    $80, (32 + VS_MSG)(%rsp)
    movq    $LIBP2P_BL_FIXED, (32 + VS_MSG + 8)(%rsp)
    movq    $56, (32 + VS_MSG + 16)(%rsp)
    lea     (32 + VS_MSG + 24)(%rsp), %rdi
    lea     400b(%rip), %rsi
    mov     $NOISE_SIG_PREFIX, %edx
    COPY_PACKED (40 + 224)
    mov     %rax, %rdi
    mov     X24(%rsp), %rsi
    mov     $32, %edx
    COPY_PACKED (40 + 224)
    lea     (32 + VS_KEY)(%rsp), %rdi       /* the key, aligned */
    mov     %rbp, %rsi
    mov     %r12, %rdx
    COPY_PACKED (40 + 224)
    cmp     $LIBP2P_KEY_ED25519, %rbx
    jne     1f
    cmp     $32, %r12
    jne     8f
    cmpq    $64, X23(%rsp)
    jne     8f
    lea     (32 + VS_SIG)(%rsp), %rdi
    mov     %r13, %rsi
    mov     $64, %edx
    COPY_PACKED (40 + 224)
    lea     (32 + VS_KEY)(%rsp), %rdi
    lea     (32 + VS_MSG)(%rsp), %rsi
    lea     (32 + VS_SIG)(%rsp), %rdx
    lea     (32 + VS_VALID)(%rsp), %rcx
    CALL_GLOBAL crypto_ed25519_verify
    test    %rax, %rax
    jnz     8f
    mov     (32 + VS_VALID)(%rsp), %rax
    jmp     9f
1:  cmp     $LIBP2P_KEY_SECP256K1, %rbx
    jne     8f
    cmp     $33, %r12
    jne     8f
    /* The last copy has released its workspace. Stage the unaligned input there. */
    mov     X23(%rsp), %r8
    cmp     $72, %r8
    ja      8f
    lea     (40 + 224)(%rsp), %rdi
    xor     %ecx, %ecx
4:  cmp     %r8, %rcx
    jae     5f
    mov     (%r13,%rcx), %al
    mov     %al, (%rdi,%rcx)
    inc     %rcx
    jmp     4b
5:  lea     (32 + VS_HASH)(%rsp), %rsi
    mov     %r8, (%rsi)
    movq    $8, 8(%rsi)
    movq    $64, 16(%rsi)
    lea     (32 + VS_VALID)(%rsp), %rdx
    lea     (32 + VS_SIG)(%rsp), %rcx
    call    libp2p_der_decode
    test    %rax, %rax
    jnz     8f
    cmpq    $0, (32 + VS_VALID)(%rsp)
    je      8f
    lea     (32 + VS_SIG + 32)(%rsp), %rdi
    call    libp2p_low_s
    test    %rax, %rax
    jnz     8f
    lea     (32 + VS_MSG)(%rsp), %rdi
    lea     (32 + VS_HASH)(%rsp), %rsi
    CALL_GLOBAL crypto_sha256
    lea     (32 + VS_KEY)(%rsp), %rdi
    lea     (32 + VS_HASH)(%rsp), %rsi
    lea     (32 + VS_SIG)(%rsp), %rdx
    lea     (32 + VS_VALID)(%rsp), %rcx
    CALL_GLOBAL crypto_secp256k1_verify
    test    %rax, %rax
    jnz     8f
    mov     (32 + VS_VALID)(%rsp), %rax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   160, 224
END_FUNCTION libp2p_verify_static

/* Preserve previously checked calls across the wire section. */
.p2align 4
.space 32

/* libp2p_low_s(s) -> status. Reject invalid scalars before storing. */
LOCAL_FUNCTION libp2p_low_s
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     16(%rdi), %rdx
    mov     24(%rdi), %rsi
    bswap   %rax
    bswap   %rcx
    bswap   %rdx
    bswap   %rsi
    mov     %rax, %r8
    or      %rcx, %r8
    or      %rdx, %r8
    or      %rsi, %r8
    jz      8f
    /* n / 2 = 7FFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF 5D576E73 57A4501D DFE92F46 681B20A0 */
    movabs  $0x7FFFFFFFFFFFFFFF, %r8
    cmp     %r8, %rax
    ja      1f
    jb      9f
    cmp     $-1, %rcx
    jb      9f
    movabs  $0x5D576E7357A4501D, %r8
    cmp     %r8, %rdx
    ja      1f
    jb      9f
    movabs  $0xDFE92F46681B20A0, %r8
    cmp     %r8, %rsi
    jbe     9f
1:  /* s = n - s, with n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE BAAEDCE6 AF48A03B BFD25E8C D0364141 */
    movabs  $0xBFD25E8CD0364141, %r8
    movabs  $0xBAAEDCE6AF48A03B, %r9
    mov     $-2, %r10
    mov     $-1, %r11
    sub     %rsi, %r8
    sbb     %rdx, %r9
    sbb     %rcx, %r10
    sbb     %rax, %r11
    jb      8f
    mov     %r11, %rax
    or      %r10, %rax
    or      %r9, %rax
    or      %r8, %rax
    jz      8f
    bswap   %r11
    bswap   %r10
    bswap   %r9
    bswap   %r8
    mov     %r11, (%rdi)
    mov     %r10, 8(%rdi)
    mov     %r9, 16(%rdi)
    mov     %r8, 24(%rdi)
9:  xor     %eax, %eax
    ret
8:  mov     $LIBP2P_INVALID_SCALAR, %eax
    ret
END_FUNCTION libp2p_low_s

/* Pass the trusted extent and start offset. Rebase only byte slices. */
.macro PB_NEXT slot, cursor
    xor     %eax, %eax
    sub     %rdi, %rsi
    cmovb   %rax, %rsi
    mov     %rdi, %rdx
    and     $(7), %rdx
    and     $(-8), %rdi
    mov     %rdx, \slot(%rsp)
    mov     %rsi, \slot+8(%rsp)
    lea     \slot(%rsp), %rsi
    call    libp2p_pb_next
    mov     \slot(%rsp), %rax
    mov     \slot+8(%rsp), %rdx
    mov     \slot+16(%rsp), %rcx
    mov     \slot+24(%rsp), %rsi
    mov     \slot+32(%rsp), %rdi
    mov     \slot+40(%rsp), %r8
    add     \cursor, %r8
    cmp     $(2), %rcx
    lea     (%rsi,\cursor), %r9
    cmove   %r9, %rsi
.endm
