/*
 * Connections of the x86-64 core: the shell events of a TCP connection,
 * multistream-select 1.0, the upgrade (multistream for /noise, Noise,
 * multistream for the muxer), QUIC dials, and the binding of a connection
 * to a peer. Included by libp2p.s.
 */

/* Set up the portable search arguments; leave the relative result in the caller's result register. */
.macro PEER_OTHER peer, excluded, slot
    mov     \excluded, %rax
    sub     %r15, %rax
    mov     \peer, \slot(%rsp)
    mov     %rax, (\slot + 8)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 16)(%rsp), %rdx
    call    libp2p_peer_other
    mov     (\slot + 16)(%rsp), %rax
.endm

/* ---------------------------------------------------------------- multistream-select 1.0 */

    .p2align 3
430:
    .ascii  "/multistream/1.0.0\n"
.set MS_HEADER_LEN, 19
    .p2align 3
431:
    .ascii  "na\n"
    .p2align 3
432:
    .ascii  "/noise\n"
    .p2align 3
433:
    .ascii  "/yamux/1.0.0\n"
    .p2align 3
434:
    .ascii  "/mplex/6.7.0\n"
    .p2align 3
435:
    .ascii  "/meshsub/1.1.0\n"
    .p2align 3
436:
    .ascii  "/ipfs/id/1.0.0\n"
    .p2align 2

/* libp2p_ms_put(slice, source, encoded) -> status. Slice holds length and start.
 * The fixed output holds a u64 wire length and 136 private byte slots. */
LOCAL_FUNCTION libp2p_ms_put
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     8(%rdi), %r8
    add     %r8, %rsi
    mov     %rcx, %r8
    mov     %r8b, 8(%rdx)
    mov     %rdx, %r9
    add     $9, %r9
    cmp     $128, %r8
    jb      1f
    mov     $1, %eax
    mov     %al, (%r9)
    add     $1, %r9
    add     $1, %r8
1:  add     $1, %r8
    mov     %r8, (%rdx)
    mov     $0, %eax
2:  cmp     %rcx, %rax
    je      3f
    movzbq  (%rsi,%rax), %r8
    mov     %r8b, (%r9,%rax)
    add     $1, %rax
    jmp     2b
3:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_ms_put

/* Preserve the checked downstream offsets to the shared wire helpers. */
.p2align 4
.space 336

/* libp2p_ms_put_proto(slice, source, encoded) -> status. Slice excludes the final LF.
 * The fixed output holds a u64 wire length and 136 private byte slots. */
LOCAL_FUNCTION libp2p_ms_put_proto
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     8(%rdi), %r8
    add     %r8, %rsi
    lea     1(%rcx), %r8
    mov     %r8b, 8(%rdx)
    mov     %rdx, %r9
    add     $9, %r9
    cmp     $128, %r8
    jb      1f
    mov     $1, %eax
    mov     %al, (%r9)
    add     $1, %r9
    add     $1, %r8
1:  add     $1, %r8
    mov     %r8, (%rdx)
    mov     $0, %eax
2:  cmp     %rcx, %rax
    je      3f
    movzbq  (%rsi,%rax), %r8
    mov     %r8b, (%r9,%rax)
    add     $1, %rax
    jmp     2b
3:  movb    $10, (%r9,%rax)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_ms_put_proto

/* Retain the downstream checked call displacements. */
.p2align 4
/* Aligned, read-only (length, start) pairs for negotiation literals. */
440: .quad MS_HEADER_LEN, 0
441: .quad 7, 0
442: .quad 13, 0
443: .quad 3, 0
/* Preframed multistream header and muxer proposals, 40-byte stride. */
444:
    .byte 19
    .ascii "/multistream/1.0.0\n"
    .byte 13
    .ascii "/yamux/1.0.0\n"
    .space 6
    .byte 19
    .ascii "/multistream/1.0.0\n"
    .byte 13
    .ascii "/mplex/6.7.0\n"
    .space 6
/* CONNECTED starts with two complete multistream frames. */
445:
    .byte 19
    .ascii "/multistream/1.0.0\n"
    .byte 7
    .ascii "/noise\n"
    .space 4
.space 176

.set MS_STATE, 0
.set MS_LEN, 8
.set MS_NEED, 16
.set MS_BUF, 24

.macro EMIT_MS_TAKE
/* libp2p_ms_take(ms, source, transfer) -> status.
 * Transfer holds capacity, source offset, available bytes, bytes taken
 * and outcome. Scan only the accumulated prefix, stopping at the first
 * complete multistream message or malformed length. */
LOCAL_FUNCTION libp2p_ms_take
    UNWIND_END_PROLOGUE
    mov     8(%rdx), %rax
    add     %rax, %rsi
    mov     MS_LEN(%rdi), %r9
    xor     %r8d, %r8d
1:  cmp     16(%rdx), %r8
    jae     7f
    cmp     (%rdx), %r9
    jae     8f
    movzbl  (%rsi,%r8), %eax
    mov     %al, MS_BUF(%rdi,%r9)
    add     $(1), %r8
    add     $(1), %r9
    mov     %r9, MS_LEN(%rdi)
    xor     %r10d, %r10d
    xor     %ecx, %ecx
    xor     %r11d, %r11d
2:  cmp     %r9, %r10
    jae     1b
    movzbl  MS_BUF(%rdi,%r10), %eax
    add     $(1), %r10
    cmp     $(10), %r10
    je      3f
    cmp     $(128), %rax
    jb      5f
    and     $(127), %rax
    shl     %cl, %rax
    add     %rax, %r11
    add     $(7), %rcx
    jmp     2b
5:  shl     %cl, %rax
    add     %rax, %r11
    jmp     4f
3:  test    %rax, %rax
    jz      4f
    and     $(254), %rax
    cmp     $(128), %rax
    jne     8f
    cmp     $(10), %r9
    je      1b
    jmp     8f
4:  test    %r11, %r11
    jz      8f
    mov     (%rdx), %rax
    sub     %r10, %rax
    cmp     %r11, %rax
    jb      8f
    add     %r10, %r11
    cmp     %r11, %r9
    jb      1b
    mov     %r10, MS_NEED(%rdi)
    movzbl  23(%rdi,%r9), %eax
    cmp     $(10), %rax
    jne     8f
    mov     $(1), %eax
    jmp     9f
7:  xor     %eax, %eax
    jmp     9f
8:  mov     $(2), %eax
9:  mov     %r8, 24(%rdx)
    mov     %rax, 32(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_ms_take
.endm

/*
 * libp2p_conn_plain(conn, p, n): plaintext of a transport message: multistream
 * messages for the muxer first, then muxer frames.
 */
LOCAL_FUNCTION libp2p_conn_plain
    ENTER   48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
1:  test    %r12, %r12
    jz      9f
    movl    C_PHASE(%rbx), %eax
    cmp     $PH_MUXER, %eax
    jne     2f
    lea     C_MS_STATE(%rbx), %rdi
    lea     32(%rsp), %rdx
    movq    $C_MS_CAP, (%rdx)
    mov     %r12, 16(%rdx)
    mov     %rbp, %rsi
    and     $(-8), %rsi
    mov     %rbp, %rax
    and     $(7), %rax
    mov     %rax, 8(%rdx)
    call    libp2p_ms_take
    mov     56(%rsp), %rax
    mov     64(%rsp), %rdx
    add     %rax, %rbp
    sub     %rax, %r12
    cmp     $2, %rdx
    je      8f
    test    %rdx, %rdx
    jz      9f
    mov     %rbx, %rdi
    call    libp2p_conn_ms
    jmp     1b
2:  cmp     $PH_OPEN, %eax
    jne     9f
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    libp2p_mux_feed
    add     %rax, %rbp
    sub     %rax, %r12
    jmp     1b
8:  mov     %rbx, %rdi
    mov     $LIBP2P_REASON_HANDSHAKE, %esi
    CALL_CONN_CLOSE 32
9:  LEAVE   48
END_FUNCTION libp2p_conn_plain
.p2align 4
.space 64


/* libp2p_ms_is(ms, bytes, length, result) -> status. */
LOCAL_FUNCTION libp2p_ms_is
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r8
    movq    $0, (%rcx)
    cmp     $128, %r8
    ja      1f
    mov     MS_NEED(%rdi), %r9
    mov     MS_LEN(%rdi), %r10
    sub     %r9, %r10
    movq    $136, 0(%rsp)
    mov     %r9, 8(%rsp)
    mov     %r8, 16(%rsp)
    movq    $0, 24(%rsp)
    mov     %r10, 32(%rsp)
    mov     %r8, 40(%rsp)
    mov     %rsi, %rdx
    lea     MS_BUF(%rdi), %rsi
    lea     0(%rsp), %rdi
    call    libp2p_compare
1:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_ms_is

/* ---------------------------------------------------------------- Connection slots */

/*
 * libp2p_conn_new(state, request, out) writes a state-relative offset, or
 * zero if the slot table or receive heap is full. The request contains
 * CF_OUTBOUND and CF_QUIC flags followed by the current time. AllocSlot
 * installs PH_DIALING in the upper header word and clears the payload.
 */
.macro CONN_NEW
    mov     %rdi, 32(%rsp)
    mov     SC_NOW(%r14), %rax
    mov     %rax, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_conn_new
    mov     48(%rsp), %rax
    test    %rax, %rax
    jz      9042f
    add     %r15, %rax
9042:
.endm

.macro EMIT_CONN_NEW
LOCAL_FUNCTION libp2p_conn_new
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rdi, %rsi
    mov     ST_CONN_OFF(%rsi), %rax
    mov     %rax, 24(%rsp)
    mov     ST_CONN_COUNT(%rsi), %rax
    mov     %rax, 32(%rsp)
    movq    $C_SIZE, 40(%rsp)
    lea     24(%rsp), %rdi
    call    libp2p_alloc_slot
    mov     16(%rsp), %rdx
    mov     (%rdx), %rax
    test    %rax, %rax
    jz      9f
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    testq   $CF_QUIC, (%rsi)
    jnz     1f
    movq    $LIBP2P_RX_SIZE, 48(%rsp)
    lea     48(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    libp2p_heap_alloc
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     (%rdx), %rax
    mov     56(%rsp), %rcx
    test    %rcx, %rcx
    jnz     2f
    add     %rdi, %rax
    mov     (%rax), %rcx
    mov     %ecx, %ecx
    mov     %rcx, (%rax)
    movq    $(0), (%rdx)
    jmp     9f
2:  mov     %rax, %rdx
    add     %rdi, %rdx
    mov     %rcx, C_RX(%rdx)
1:  add     %rdi, %rax
    mov     (%rsi), %rcx
    mov     %rcx, C_FLAGS(%rax)
    movq    $NONE, C_PEER(%rax)
    movq    $NONE, C_STREAM_HEAD(%rax)
    movq    $NONE, C_MX_STREAM(%rax)
    movq    $NONE, C_CURSOR(%rax)
    mov     8(%rsi), %rcx
    add     (ST_CONFIG + LIBP2P_CFG_HANDSHAKE_MS)(%rdi), %rcx
    mov     %rcx, C_DEADLINE(%rax)
    mov     ST_CONN_LIVE(%rdi), %rcx
    add     $(1), %rcx
    mov     %rcx, ST_CONN_LIVE(%rdi)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_new
.endm
.p2align 4

/*
 * libp2p_conn_opened(conn): the muxer is chosen: phase PH_OPEN, the first
 * stream ID of this side (yamux: odd for the dialer, even for the
 * listener), then the peer.
 */
LOCAL_FUNCTION libp2p_conn_opened
    ENTER   0
    mov     %rdi, %rbx
    movl    $PH_OPEN, C_PHASE(%rbx)
    mov     C_FLAGS(%rbx), %rax
    xor     %ecx, %ecx
    test    $CF_YAMUX, %al
    jz      1f
    mov     $2, %ecx
    mov     $1, %edx
    test    $CF_OUTBOUND, %al
    cmovnz  %rdx, %rcx
1:  mov     %rcx, C_MX_NEXT_ID(%rbx)
    xor     %eax, %eax
    mov     %rax, C_MX_HLEN(%rbx)
    mov     %rax, C_MX_REMAIN(%rbx)
    mov     %rbx, %rdi
    call    libp2p_peer_bind
    LEAVE   0
END_FUNCTION libp2p_conn_opened
.p2align 4
.space 160

/* Pack the handle for an existing State-relative connection record. */
LOCAL_FUNCTION libp2p_conn_handle
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     %rax, 32(%rsp)
    mov     ST_CONN_OFF(%rdi), %rax
    mov     %rax, 40(%rsp)
    movabs  $HANDLE_CONN_SCALE, %rax
    mov     %rax, 48(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_handle
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_handle

/* The caller reserves its aligned relative-offset input in its frame. */
.macro CONN_HANDLE slot, output, field, off
    mov     \slot, %rax
    sub     %r15, %rax
    mov     %rax, \off(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 8)(%rsp), %rdx
    call    libp2p_conn_handle
    mov     (\off + 8)(%rsp), %rax
    mov     %rax, \field(\output)
.endm

/* libp2p_conn_free(state, request) -> status. Clear a live slot by state offset,
 * update the live count and release the old receive allocation. */
LOCAL_FUNCTION libp2p_conn_free
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rdx
    add     %rdi, %rdx
    mov     C_RX(%rdx), %rax
    movq    $(0), C_RX(%rdx)
    movl    $(0), C_PHASE(%rdx)
    mov     ST_CONN_LIVE(%rdi), %rcx
    sub     $(1), %rcx
    mov     %rcx, ST_CONN_LIVE(%rdi)
    mov     %rax, (%rsp)
    mov     %rsp, %rsi
    call    libp2p_heap_free
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_free

/* libp2p_conn_out(conn, source, slice) -> status.
 * Stage the complete frame on the stack. Reserve before changing any payload
 * bytes and return the reservation status on insufficient space. */
LOCAL_FUNCTION libp2p_conn_out
    sub     $168, %rsp
    UNWIND_ALLOC 168
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rdx, %rdi
    lea     16(%rsp), %rdx
    call    libp2p_ms_put
    mov     (%rsp), %rdi
    lea     16(%rsp), %rsi
    lea     8(%rsp), %rdx
    call    libp2p_noise_out
    test    %rax, %rax
    jnz     9f
    mov     (%rsp), %r9
    mov     8(%rsp), %r8
    add     $C_OUT, %r9
    add     %r8, %r9
    lea     24(%rsp), %rsi
    mov     16(%rsp), %rcx
    mov     $0, %edx
1:  cmp     %rcx, %rdx
    je      9f
    movzbq  (%rsi,%rdx), %r8
    mov     %r8b, (%r9,%rdx)
    add     $1, %rdx
    jmp     1b
9:  UNWIND_BEGIN_EPILOGUE
    add     $168, %rsp
    UNWIND_FREE 168
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_out

/* Keep existing checked downstream call displacements. */
.p2align 4
.space 16

.macro EMIT_CONN_TEARDOWN
/* libp2p_conn_teardown(state, request, actions, now) -> status.
 * The two request words are the reason and the connection offset.
 * Frame slots 16..63 retain inputs across calls. The remaining 176
 * bytes hold one StreamKill request or a shorter nested request. */
LOCAL_FUNCTION libp2p_conn_teardown
    sub     $(248), %rsp
    UNWIND_ALLOC 248
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     0(%rcx), %rcx
    mov     %rcx, 32(%rsp)
    mov     0(%rsi), %r8
    mov     %r8, 40(%rsp)
    mov     8(%rsi), %r8
    mov     %r8, 48(%rsp)

/* Unlink the head stream, preserving its generation and pending notifications. */
830:
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     1520(%r8), %rcx
    cmp     $(-1), %rcx
    je      833f
    mov     %rcx, 88(%rsp)
    mov     1312(%rdi), %r9
    mov     $(368), %r10
    imul    %r10, %rcx
    add     %r9, %rcx
    mov     %rcx, 64(%rsp)
    add     %rdi, %rcx
    mov     312(%rcx), %r10
    mov     %r10, 72(%rsp)
    mov     288(%rcx), %r10
    mov     %r10, 80(%rsp)
    mov     48(%rsp), %r10
    mov     %r10, 96(%rsp)
    add     $(1520), %r10
    mov     %r10, 104(%rsp)
    mov     1528(%r8), %r10
    mov     %r10, 176(%rsp)
    mov     1544(%r8), %r10
    mov     %r10, 184(%rsp)
    mov     1464(%r8), %r10
    mov     %r10, 192(%rsp)
    mov     24(%rcx), %r10
    mov     %r10, 128(%rsp)
    mov     96(%rcx), %r10
    mov     %r10, 136(%rsp)
    mov     104(%rcx), %r10
    mov     %r10, 144(%rsp)
    mov     0(%rcx), %r10
    shl     $(32), %r10
    mov     88(%rsp), %r11
    or      %r10, %r11
    mov     %r11, 224(%rsp)
    shr     $(32), %r10
    mov     %r10, 152(%rsp)
    mov     $(7), %r10
    mov     %r10, 232(%rsp)
    mov     $(-1), %r10
    mov     %r10, 168(%rsp)
    mov     112(%rcx), %r11
    mov     %r11, 160(%rsp)
    mov     $(0), %r10
    mov     %r10, 112(%rsp)
    cmp     $(-1), %r11
    je      831f
    mov     $(368), %r10
    imul    %r10, %r11
    add     %r9, %r11
    add     $(120), %r11
    mov     %r11, 112(%rsp)

/* Save the owning peer row for GossipSub streams only. */
831:
    mov     $(0), %r10
    mov     %r10, 120(%rsp)
    mov     32(%rcx), %r10
    sub     $(1), %r10
    cmp     $(2), %r10
    jae     832f
    mov     56(%rcx), %r10
    cmp     $(-1), %r10
    je      832f
    mov     $(184), %r11
    imul    %r11, %r10
    mov     1328(%rdi), %r11
    add     %r11, %r10
    mov     %r10, 120(%rsp)
    add     %rdi, %r10
    mov     80(%r10), %r11
    mov     %r11, 200(%rsp)
    mov     88(%r10), %r11
    mov     %r11, 208(%rsp)
    mov     72(%r10), %r11
    mov     %r11, 216(%rsp)

/* Report the stream closure and release its storage. */
832:
    lea     64(%rsp), %rsi
    mov     24(%rsp), %rdx
    call    libp2p_stream_kill
    jmp     830b

/* Detach the peer and check whether this was its primary connection. */
833:
    mov     16(%r8), %rcx
    cmp     $(-1), %rcx
    je      836f
    mov     $(-1), %r9
    mov     %r9, 16(%r8)
    mov     %rcx, 64(%rsp)
    mov     48(%rsp), %r10
    mov     %r10, 72(%rsp)
    mov     $(184), %r9
    imul    %r9, %rcx
    mov     1328(%rdi), %r9
    add     %r9, %rcx
    add     %rdi, %rcx
    mov     %rcx, 56(%rsp)
    mov     8(%rcx), %r9
    mov     $(1680), %r11
    imul    %r11, %r9
    mov     1296(%rdi), %r11
    add     %r11, %r9
    cmp     %r10, %r9
    jne     838f
    lea     64(%rsp), %rsi
    lea     80(%rsp), %rdx
    call    libp2p_peer_other
    mov     80(%rsp), %rcx
    cmp     $(0), %rcx
    je      835f

/* Move the peer to the surviving connection and reopen its outbound stream. */
834:
    mov     16(%rsp), %rdi
    mov     56(%rsp), %r8
    mov     1296(%rdi), %r9
    mov     %rcx, %r10
    sub     %r9, %r10
    movabs  $HANDLE_CONN_SCALE, %r9
    imul    %r9, %r10
    shl     $(27), %r10
    shr     $(32), %r10
    mov     %r10, 8(%r8)
    add     %rdi, %rcx
    mov     8(%rcx), %r9
    and     $(1), %r9
    mov     72(%r8), %r10
    and     $(-2), %r10
    or      %r9, %r10
    mov     %r10, 72(%r8)
    mov     48(%rcx), %r9
    mov     %r9, 96(%r8)
    mov     56(%rcx), %r9
    mov     %r9, 104(%r8)
    mov     32(%rcx), %r9
    mov     %r9, 112(%r8)
    lea     64(%rsp), %rsi
    call    libp2p_gossip_peer_up
    jmp     838f

/* No connection remains. Supply the topic row and node time for departure. */
835:
    mov     16(%rsp), %rdi
    mov     32(%rsp), %rcx
    mov     %rcx, 72(%rsp)
    mov     1352(%rdi), %rcx
    mov     %rcx, 80(%rsp)
    mov     64(%rsp), %r8
    imul    %r8, %rcx
    shl     $(6), %rcx
    mov     1360(%rdi), %r8
    add     %r8, %rcx
    mov     %rcx, 88(%rsp)
    mov     1344(%rdi), %r8
    mov     %r8, 96(%rsp)
    mov     56(%rsp), %r8
    sub     %rdi, %r8
    mov     %r8, 104(%rsp)
    lea     64(%rsp), %rsi
    mov     24(%rsp), %rdx
    call    libp2p_peer_down
    jmp     838f

/* An unreported outbound dial needs a failure notification. */
836:
    mov     8(%r8), %rcx
    mov     %rcx, %r9
    and     $(1), %r9
    cmp     $(0), %r9
    je      838f
    mov     %rcx, %r9
    and     $(256), %r9
    cmp     $(0), %r9
    jne     838f
    or      $(256), %rcx
    mov     %rcx, 8(%r8)
    mov     $(32), %r9
    mov     %r9, 64(%rsp)
    mov     $(9), %r9
    mov     %r9, 72(%rsp)
    mov     24(%rsp), %rdi
    lea     64(%rsp), %rsi
    call    libp2p_action
    cmp     $(0), %rax
    jne     838f

/* Fill the record only when the reservation succeeded. */
837:
    mov     24(%rsp), %rcx
    mov     8(%rcx), %r9
    mov     16(%rcx), %r10
    add     %r9, %rcx
    add     %r10, %rcx
    sub     $(32), %rcx
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     24(%r8), %r9
    mov     %r9, 16(%rcx)
    mov     40(%rsp), %r9
    mov     %r9, 24(%rcx)

/* Release the receive allocation and discard the output queue. */
838:
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     128(%r8), %r9
    mov     %r9, 64(%rsp)
    lea     64(%rsp), %rsi
    call    libp2p_heap_free
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     $(0), %r9
    mov     %r9, 128(%r8)
    mov     %r9, 136(%r8)
    mov     %r9, 152(%r8)
    mov     %r9, 1624(%r8)
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(248), %rsp
    UNWIND_FREE 248
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_teardown
.endm
.p2align 4

/* libp2p_on_disconnect(state, handle, actions, now) -> status.
 * Drain secondary connections before closing the primary. */
LOCAL_FUNCTION libp2p_on_disconnect
    sub     $(104), %rsp
    UNWIND_ALLOC 104
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    mov     %rsi, 56(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_peer
    mov     48(%rsp), %r8
    cmp     $(0), %r8
    je      832f
    mov     16(%rsp), %rdi
    add     %rdi, %r8
    mov     8(%r8), %r8
    mov     $(1680), %r9
    imul    %r9, %r8
    mov     1296(%rdi), %r9
    add     %r9, %r8
    mov     %r8, 72(%rsp)
    mov     56(%rsp), %rsi
    mov     0(%rsi), %r9
    shl     $(32), %r9
    shr     $(32), %r9
    mov     %r9, 64(%rsp)
    mov     $(7), %r9
    mov     %r9, 40(%rsp)

/* Search for another active connection, excluding the primary. */
830:
    mov     16(%rsp), %rdi
    lea     64(%rsp), %rsi
    lea     80(%rsp), %rdx
    call    libp2p_peer_other
    mov     80(%rsp), %r8
    cmp     $(0), %r8
    jne     831f
    mov     72(%rsp), %r8

/* Close the secondary if present, else close the primary last. */
831:
    mov     %r8, 48(%rsp)
    mov     16(%rsp), %rdi
    lea     40(%rsp), %rsi
    mov     24(%rsp), %rdx
    mov     32(%rsp), %rcx
    call    libp2p_conn_close
    mov     80(%rsp), %r8
    cmp     $(0), %r8
    jne     830b

/* A stale handle is a successful no-op. */
832:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(104), %rsp
    UNWIND_FREE 104
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_disconnect
.p2align 4
.space 208

/* libp2p_conn_close(state, request, actions, now) -> status.
 * The request holds the reason and connection offset. A live connection
 * enters CLOSING and retains the close obligation if the action cannot fit. */
LOCAL_FUNCTION libp2p_conn_close
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    mov     %rsi, 56(%rsp)
    mov     8(%rsi), %r8
    add     %rdi, %r8
    mov     0(%r8), %r9
    shr     $(32), %r9
    sub     $(1), %r9
    cmp     $(6), %r9
    jae     830f
    call    libp2p_conn_teardown
    mov     16(%rsp), %rdi
    mov     56(%rsp), %rsi
    add     $(8), %rsi
    mov     0(%rsi), %r8
    add     %rdi, %r8
    mov     0(%r8), %r9
    shl     $(32), %r9
    shr     $(32), %r9
    mov     $(7), %r10
    shl     $(32), %r10
    add     %r10, %r9
    mov     %r9, 0(%r8)
    lea     48(%rsp), %rdx
    call    libp2p_conn_handle
    mov     16(%rsp), %rdi
    mov     56(%rsp), %rsi
    mov     8(%rsi), %r8
    add     %r8, %rdi
    mov     24(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_conn_send_close

/* Return success, including a released or already closing slot. */
830:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_conn_close
.p2align 4

/* libp2p_conn_send_close(conn, actions, handle) -> status.
 * Queue a TCP CLOSE if it fits. Otherwise retain the obligation in the
 * connection, as for a QUIC close handed to the gather pass. */
LOCAL_FUNCTION libp2p_conn_send_close
    UNWIND_END_PROLOGUE
    mov     C_FLAGS(%rdi), %rax
    test    $CF_QUIC, %rax
    jnz     7f
    mov     LIBP2P_BL_SIZE(%rsi), %r8
    mov     LIBP2P_BL_OFFSET(%rsi), %r9
    mov     LIBP2P_BL_COUNT(%rsi), %rcx
    add     %rcx, %r9
    sub     %r9, %r8
    cmp     $LIBP2P_ACT_CLOSE_SIZE, %r8
    jb      7f
    add     %rsi, %r9
    add     $LIBP2P_ACT_CLOSE_SIZE, %rcx
    mov     (%rdx), %rdx
    mov     %rcx, LIBP2P_BL_COUNT(%rsi)
    movq    $LIBP2P_ACT_CLOSE_SIZE, LIBP2P_ACT_SIZE(%r9)
    movq    $LIBP2P_ACTION_CLOSE, LIBP2P_ACT_KIND(%r9)
    mov     %rdx, LIBP2P_ACT_CONN(%r9)
    and     $~CF_NEED_CLOSE, %rax
    jmp     8f
7:  or      $CF_NEED_CLOSE, %rax
8:  mov     %rax, C_FLAGS(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_conn_send_close

/* ---------------------------------------------------------------- Shell events */

/* libp2p_on_accepted(state, event, actions, clock) -> status.
 * ConnNew sets DIALING in the high word. Advance it to SECURITY, preserving
 * the low generation word. Publish each fixed record only once complete.
 * Release an allocated connection if its ADOPT record does not fit. */
.macro EMIT_ON_ACCEPTED
LOCAL_FUNCTION libp2p_on_accepted
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     (%rcx), %rax
    movq    $(0), 32(%rsp)
    mov     %rax, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_conn_new
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     48(%rsp), %rcx
    mov     LIBP2P_BL_COUNT(%rdx), %r8
    lea     LIBP2P_BL_FIXED(%r8), %r9
    mov     LIBP2P_BL_SIZE(%rdx), %r10
    sub     %r9, %r10
    add     %rdx, %r9
    mov     LIBP2P_EV_TOKEN(%rsi), %r11
    test    %rcx, %rcx
    jnz     1f
    cmp     $LIBP2P_ACT_REFUSE_SIZE, %r10
    jb      9f
    movq    $LIBP2P_ACT_REFUSE_SIZE, (%r9)
    movq    $LIBP2P_ACTION_REFUSE, 8(%r9)
    mov     %r11, LIBP2P_ACT_TOKEN(%r9)
    add     $LIBP2P_ACT_REFUSE_SIZE, %r8
    mov     %r8, LIBP2P_BL_COUNT(%rdx)
    jmp     9f
1:  add     %rdi, %rcx
    mov     LIBP2P_EV_ACCEPTED_ADDR(%rsi), %rax
    mov     %rax, C_ADDR(%rcx)
    mov     (LIBP2P_EV_ACCEPTED_ADDR + 8)(%rsi), %rax
    mov     %rax, (C_ADDR + 8)(%rcx)
    mov     (LIBP2P_EV_ACCEPTED_ADDR + 16)(%rsi), %rax
    mov     %rax, (C_ADDR + 16)(%rcx)
    mov     (LIBP2P_EV_ACCEPTED_ADDR + 24)(%rsi), %rax
    mov     %rax, (C_ADDR + 24)(%rcx)
    mov     (%rcx), %rsi
    movabs  $(0x200000000), %rax
    add     %rsi, %rax
    mov     %rax, (%rcx)
    cmp     $LIBP2P_ACT_ADOPT_SIZE, %r10
    jb      8f
    mov     48(%rsp), %rcx
    sub     ST_CONN_OFF(%rdi), %rcx
    movabs  $HANDLE_CONN_SCALE, %rax
    imul    %rax, %rcx
    shl     $(27), %rcx
    shr     $(32), %rcx
    shl     $(32), %rsi
    or      %rsi, %rcx
    movq    $LIBP2P_ACT_ADOPT_SIZE, (%r9)
    movq    $LIBP2P_ACTION_ADOPT, 8(%r9)
    mov     %r11, LIBP2P_ACT_TOKEN(%r9)
    mov     %rcx, LIBP2P_ACT_ADOPT_CONN(%r9)
    add     $LIBP2P_ACT_ADOPT_SIZE, %r8
    mov     %r8, LIBP2P_BL_COUNT(%rdx)
    jmp     9f
8:  lea     48(%rsp), %rsi
    call    libp2p_conn_free
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_accepted
.endm
.p2align 4
.space 32

/*
 * libp2p_on_dial(state, event, actions, clock): the application asks for a connection: a DIAL
 * action for TCP, the asm-quic DIAL (written by the next round of asm-quic)
 * for QUIC, or DIAL_FAILED when no slot is free.
 */
LOCAL_FUNCTION libp2p_on_dial
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     (%rcx), %rax
    mov     LIBP2P_EV_DIAL_TRANSPORT(%rsi), %r8
    shl     $(10), %r8
    add     $(1), %r8
    mov     %r8, 32(%rsp)
    mov     %rax, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_conn_new
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rdx
    mov     48(%rsp), %rcx
    mov     LIBP2P_BL_COUNT(%rdx), %r8
    lea     LIBP2P_BL_FIXED(%r8), %r9
    mov     LIBP2P_BL_SIZE(%rdx), %r10
    sub     %r9, %r10
    add     %rdx, %r9
    mov     LIBP2P_EV_TAG(%rsi), %r11
    test    %rcx, %rcx
    jnz     1f
    cmp     $LIBP2P_ACT_FAILED_SIZE, %r10
    jb      9f
    movq    $LIBP2P_ACT_FAILED_SIZE, (%r9)
    movq    $LIBP2P_ACTION_DIAL_FAILED, 8(%r9)
    mov     %r11, LIBP2P_ACT_TAG(%r9)
    movq    $LIBP2P_REASON_LIMIT, LIBP2P_ACT_REASON(%r9)
    add     $LIBP2P_ACT_FAILED_SIZE, %r8
    mov     %r8, LIBP2P_BL_COUNT(%rdx)
    jmp     9f
1:  add     %rdi, %rcx
    mov     %r11, C_TAG(%rcx)
    mov     LIBP2P_EV_DIAL_ADDR(%rsi), %rax
    mov     %rax, C_ADDR(%rcx)
    mov     (LIBP2P_EV_DIAL_ADDR + 8)(%rsi), %rax
    mov     %rax, (C_ADDR + 8)(%rcx)
    mov     (LIBP2P_EV_DIAL_ADDR + 16)(%rsi), %rax
    mov     %rax, (C_ADDR + 16)(%rcx)
    mov     (LIBP2P_EV_DIAL_ADDR + 24)(%rsi), %rax
    mov     %rax, (C_ADDR + 24)(%rcx)
    mov     LIBP2P_EV_DIAL_ID_LEN(%rsi), %rax
    mov     %rax, C_EXP_ID_LEN(%rcx)
3:  test    %rax, %rax
    jz      4f
    sub     $(1), %rax
    movzbl  LIBP2P_EV_DIAL_ID(%rsi,%rax), %r11d
    mov     %r11b, C_EXP_ID(%rcx,%rax)
    jmp     3b
4:  mov     LIBP2P_EV_DIAL_TRANSPORT(%rsi), %rax
    test    %rax, %rax
    jz      2f
    movq    $(1 + CF_QUIC + CF_QDIAL), C_FLAGS(%rcx)
    mov     LIBP2P_EV_DIAL_SOCKET(%rsi), %rax
    mov     %rax, C_QSOCK(%rcx)
    jmp     9f
2:  mov     (%rcx), %rsi
    cmp     $LIBP2P_ACT_DIAL_SIZE, %r10
    jb      8f
    mov     48(%rsp), %rcx
    sub     ST_CONN_OFF(%rdi), %rcx
    movabs  $HANDLE_CONN_SCALE, %rax
    imul    %rax, %rcx
    shl     $(27), %rcx
    shr     $(32), %rcx
    shl     $(32), %rsi
    or      %rsi, %rcx
    movq    $LIBP2P_ACT_DIAL_SIZE, (%r9)
    movq    $LIBP2P_ACTION_DIAL, 8(%r9)
    mov     %rcx, LIBP2P_ACT_CONN(%r9)
    mov     8(%rsp), %rsi
    mov     LIBP2P_EV_DIAL_ADDR(%rsi), %rax
    mov     %rax, LIBP2P_ACT_DIAL_ADDR(%r9)
    mov     (LIBP2P_EV_DIAL_ADDR + 8)(%rsi), %rax
    mov     %rax, (LIBP2P_ACT_DIAL_ADDR + 8)(%r9)
    mov     (LIBP2P_EV_DIAL_ADDR + 16)(%rsi), %rax
    mov     %rax, (LIBP2P_ACT_DIAL_ADDR + 16)(%r9)
    mov     (LIBP2P_EV_DIAL_ADDR + 24)(%rsi), %rax
    mov     %rax, (LIBP2P_ACT_DIAL_ADDR + 24)(%r9)
    add     $LIBP2P_ACT_DIAL_SIZE, %r8
    mov     %r8, LIBP2P_BL_COUNT(%rdx)
    jmp     9f
8:  lea     48(%rsp), %rsi
    call    libp2p_conn_free
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_dial
.p2align 4
.space 560

/* libp2p_on_connected(state, proposal, event) -> status.
 * The packed header must match both generation and DIALING phase. */
LOCAL_FUNCTION libp2p_on_connected
    UNWIND_END_PROLOGUE
    mov     LIBP2P_EV_CONN(%rdx), %r8
    mov     %r8d, %r9d
    cmp     ST_CONN_COUNT(%rdi), %r9
    jae     9f
    imul    $C_SIZE, %r9, %r9
    add     ST_CONN_OFF(%rdi), %r9
    add     %r9, %rdi
    mov     (%rdi), %r10
    shr     $32, %r8
    mov     $PH_DIALING, %ecx
    shl     $32, %rcx
    or      %rcx, %r8
    cmp     %r8, %r10
    jne     9f
    mov     C_FLAGS(%rdi), %rax
    test    $CF_QUIC, %rax
    jnz     9f
    mov     C_OUT_LEN(%rdi), %r8
    cmp     $(C_OUT_CAP - 28), %r8
    ja      8f
    add     %rcx, %rcx
    or      %rcx, %r10
    mov     %r10, (%rdi)
    or      $CF_SENT_HEADER, %rax
    mov     %rax, C_FLAGS(%rdi)
    lea     28(%r8), %rcx
    mov     %rcx, C_OUT_LEN(%rdi)
    mov     %rcx, C_OUT_RAW(%rdi)
    lea     C_OUT(%rdi,%r8), %r9
    mov     $28, %ecx
    xor     %edx, %edx
1:  cmp     %rcx, %rdx
    je      9f
    movzbq  (%rsi,%rdx), %r8
    mov     %r8b, (%r9,%rdx)
    add     $1, %rdx
    jmp     1b
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_on_connected

/* libp2p_on_dial_failed(state, handle, actions, now) -> status.
 * The input points to the connection handle in the DIAL_FAILED event.
 * Only a dialing TCP slot needs teardown. A closing slot needs only release. */
LOCAL_FUNCTION libp2p_on_dial_failed
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_conn
    mov     48(%rsp), %r8
    cmp     $(0), %r8
    je      831f
    mov     16(%rsp), %rdi
    add     %rdi, %r8
    mov     8(%r8), %r10
    and     $(1024), %r10
    cmp     $(0), %r10
    jne     831f
    mov     0(%r8), %r9
    shr     $(32), %r9
    cmp     $(7), %r9
    je      830f
    cmp     $(1), %r9
    jne     831f
    mov     $(1), %r8
    mov     %r8, 40(%rsp)
    lea     40(%rsp), %rsi
    mov     24(%rsp), %rdx
    mov     32(%rsp), %rcx
    call    libp2p_conn_teardown

/* Invalidate the slot even if an earlier close already drained it. */
830:
    mov     16(%rsp), %rdi
    lea     48(%rsp), %rsi
    call    libp2p_conn_free

/* Return success, including a stale handle. */
831:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_dial_failed

/* libp2p_on_closed(state, handle, actions, now) -> status.
 * The input points to the connection handle in the CLOSED event.
 * Ignore stale handles and QUIC rows. A closing slot needs only its final release. */
LOCAL_FUNCTION libp2p_on_closed
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_conn
    mov     48(%rsp), %r8
    cmp     $(0), %r8
    je      831f
    mov     16(%rsp), %rdi
    add     %rdi, %r8
    mov     8(%r8), %r10
    and     $(1024), %r10
    cmp     $(0), %r10
    jne     831f
    mov     0(%r8), %r9
    shr     $(32), %r9
    cmp     $(7), %r9
    je      830f
    mov     $(7), %r8
    mov     %r8, 40(%rsp)
    lea     40(%rsp), %rsi
    mov     24(%rsp), %rdx
    mov     32(%rsp), %rcx
    call    libp2p_conn_teardown

/* Invalidate the slot even if an earlier close already drained it. */
830:
    mov     16(%rsp), %rdi
    lea     48(%rsp), %rsi
    call    libp2p_conn_free

/* Return success, including a stale handle. */
831:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_closed

/* libp2p_on_sent(state, event) -> status. */
LOCAL_FUNCTION libp2p_on_sent
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    lea     LIBP2P_EV_CONN(%rsi), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_conn
    mov     48(%rsp), %rax
    test    %rax, %rax
    jz      8f
    add     32(%rsp), %rax
    mov     40(%rsp), %rsi
    mov     C_INFLIGHT(%rax), %rcx
    mov     LIBP2P_EV_COUNT(%rsi), %rdx
    cmp     %rcx, %rdx
    cmova   %rcx, %rdx
    sub     %rdx, %rcx
    mov     %rcx, C_INFLIGHT(%rax)
    xor     %eax, %eax
    jmp     9f
8:  mov     $2, %eax
9:  UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_sent

/* Keep the checked conn_ms and peer_find call displacements after the smaller SENT frame. */
.p2align 4

.p2align 4
.space 192

/* ---------------------------------------------------------------- Receiving */

/*
 * libp2p_on_received(event): bytes of a TCP connection: into its receive buffer,
 * which is handled each time it fills or the bytes end.
 * rbx conn, rbp data, r12 bytes left, r13 the bytes of this round.
 */
LOCAL_FUNCTION libp2p_on_received
    ENTER   160
    mov     %rdi, %rbx
    lea     LIBP2P_EV_DATA(%rbx), %rbp
    mov     LIBP2P_EV_COUNT(%rbx), %r12
    mov     LIBP2P_EV_CONN(%rbx), %rdi
    CONN_LOOKUP 40
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbx
    testq   $CF_QUIC, C_FLAGS(%rbx)
    jnz     9f
1:  test    %r12, %r12
    jz      9f
    movl    C_PHASE(%rbx), %eax
    cmp     $PH_SECURITY, %eax
    jb      9f
    cmp     $PH_OPEN, %eax
    ja      9f
    mov     C_RX_LEN(%rbx), %rcx
    mov     $LIBP2P_RX_SIZE, %eax
    sub     %rcx, %rax
    jz      8f                              /* full, and nothing could be taken */
    mov     %r12, %r13
    cmp     %rax, %r13
    cmovae  %rax, %r13
    mov     C_RX(%rbx), %rdi
    add     %r15, %rdi
    add     %rcx, %rdi
    mov     %rbp, %rsi
    mov     %r13, %rdx
    COPY_PACKED 40
    add     %r13, C_RX_LEN(%rbx)
    add     %r13, %rbp
    sub     %r13, %r12
    mov     %rbx, %rdi
    call    libp2p_conn_process
    jmp     1b
8:  mov     %rbx, %rdi
    mov     $LIBP2P_REASON_CLOSED, %esi
    CALL_CONN_CLOSE 32
9:  LEAVE   160
END_FUNCTION libp2p_on_received

/* Read one phase word and write the live Boolean. */
LOCAL_FUNCTION libp2p_conn_live
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdx
    sub     $PH_SECURITY, %rdx
    xor     %eax, %eax
    mov     $1, %ecx
    cmp     $(PH_OPEN - PH_SECURITY + 1), %rdx
    cmovb   %rcx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_conn_live

/*
 * libp2p_conn_process(conn): handles what the receive buffer holds: multistream
 * messages before Noise, Noise handshake messages, then transport messages,
 * whose plaintext goes on to the muxer. Moves what is left to the front.
 * rbx conn, rbp position, r12 the buffer, r13 bytes in it; rax bytes
 * available and rcx their start until the next call.
 */
LOCAL_FUNCTION libp2p_conn_process
    ENTER   160
    mov     %rdi, %rbx
    xor     %ebp, %ebp
1:  CONN_LIVE %rbx, 32
    test    %rax, %rax
    jz      99f
    mov     C_RX(%rbx), %r12
    add     %r15, %r12
    mov     C_RX_LEN(%rbx), %r13
    mov     %r13, %rax
    sub     %rbp, %rax                      /* bytes available */
    lea     (%r12,%rbp), %rcx               /* their start */
    cmpl    $PH_SECURITY, C_PHASE(%rbx)
    jne     2f
    test    %rax, %rax
    jz      80f
    lea     C_MS_STATE(%rbx), %rdi
    lea     32(%rsp), %rdx
    movq    $C_MS_CAP, (%rdx)
    mov     %rax, 16(%rdx)
    mov     %rcx, %rsi
    and     $(-8), %rsi
    mov     %rcx, %rax
    and     $(7), %rax
    mov     %rax, 8(%rdx)
    call    libp2p_ms_take
    mov     56(%rsp), %rax
    mov     64(%rsp), %rdx
    add     %rax, %rbp
    cmp     $2, %rdx
    je      90f
    test    %rdx, %rdx
    jz      80f
    mov     %rbx, %rdi
    call    libp2p_conn_ms
    jmp     1b
2:  cmp     $2, %rax                        /* a Noise message: 2-byte length first */
    jb      80f
    movzbl  (%rcx), %edx
    shl     $8, %edx
    movzbl  1(%rcx), %r8d
    or      %r8d, %edx
    lea     2(%rdx), %r8
    cmp     %r8, %rax
    jb      80f
    add     %r8, %rbp
    cmpl    $PH_NOISE, C_PHASE(%rbx)
    jne     3f
    mov     %rbx, %rdi
    lea     2(%rcx), %rsi
    call    libp2p_noise_message
    cmp     $2, %rax
    je      91f
    test    %rax, %rax
    jnz     90f
    cmpq    $2, C_NS_STEP(%rbx)
    jne     1b
    movl    $PH_MUXER, C_PHASE(%rbx)        /* the transport keys are ready */
    movq    $0, C_MS_LEN(%rbx)
    mov     C_FLAGS(%rbx), %rax
    and     $~(CF_SENT_HEADER | CF_GOT_HEADER), %rax
    mov     %rax, C_FLAGS(%rbx)
    test    $CF_OUTBOUND, %rax
    jz      1b
    mov     %rbx, %rdi
    lea     444b(%rip), %rsi
    lea     (ST_CONFIG + LIBP2P_CFG_MUXERS)(%r15), %rdx
    call    libp2p_conn_propose_muxer
    test    %rax, %rax
    jnz     90f
    jmp     1b
3:  mov     %rbx, %rdi
    lea     2(%rcx), %rsi
    call    libp2p_noise_open
    test    %rax, %rax
    jnz     90f
    mov     %rbx, %rdi
    lea     (SC_PLAIN + LIBP2P_BL_FIXED)(%r14), %rsi
    mov     (SC_PLAIN + LIBP2P_BL_COUNT)(%r14), %rdx
    call    libp2p_conn_plain
    jmp     1b
80:  CONN_LIVE %rbx, 32
    test    %rax, %rax
    jz      99f
    mov     C_RX(%rbx), %rdi
    add     %r15, %rdi
    mov     C_RX_LEN(%rbx), %rdx
    lea     (%rdi,%rbp), %rsi
    sub     %rbp, %rdx
    mov     %rdx, C_RX_LEN(%rbx)
    COPY_PACKED 40
    jmp     99f
90: mov     %rbx, %rdi
    mov     $LIBP2P_REASON_HANDSHAKE, %esi
    mov     $LIBP2P_REASON_CLOSED, %ecx
    cmpl    $PH_OPEN, C_PHASE(%rbx)
    cmove   %rcx, %rsi
    jmp     92f
91: mov     %rbx, %rdi
    mov     $LIBP2P_REASON_PEER_ID, %esi
92: CALL_CONN_CLOSE 32
99: LEAVE   160
END_FUNCTION libp2p_conn_process

/* Keep the adjacent muxer proposal image fixed. */
.p2align 4
.space 80

/* libp2p_conn_propose_muxer(conn, proposals, muxers) -> status.
 * Reserve the whole pair before publishing either transport frame. */
LOCAL_FUNCTION libp2p_conn_propose_muxer
    UNWIND_END_PROLOGUE
    mov     C_OUT_LEN(%rdi), %r8
    cmp     $(C_OUT_CAP - 34), %r8
    ja      8f
    mov     C_FLAGS(%rdi), %rax
    or      $CF_SENT_HEADER, %rax
    mov     (%rdx), %rcx
    test    $1, %ecx
    jnz     2f
    or      $CF_MPLEX_TRIED, %rax
2:  test    $CF_MPLEX_TRIED, %rax
    jz      3f
    add     $40, %rsi
3:  mov     %rax, C_FLAGS(%rdi)
    lea     34(%r8), %rcx
    mov     %rcx, C_OUT_LEN(%rdi)
    lea     C_OUT(%rdi,%r8), %r9
    mov     $34, %ecx
    xor     %edx, %edx
1:  cmp     %rcx, %rdx
    je      9f
    movzbq  (%rsi,%rdx), %r8
    mov     %r8b, (%r9,%rdx)
    add     $1, %rdx
    jmp     1b
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_conn_propose_muxer

/*
 * libp2p_conn_ms(conn): one multistream message of the connection, before Noise
 * (for /noise) or after it (for the muxer). The header comes first; then
 * the listener answers proposals and the dialer reads answers.
 * rbx conn, rbp flags, r12 phase, r13 the muxers of the config, X23 the
 * muxer chosen.
 */
LOCAL_FUNCTION libp2p_conn_ms
    ENTER   0
    mov     %rdi, %rbx
    mov     C_FLAGS(%rbx), %rbp
    movl    C_PHASE(%rbx), %r12d
    test    $CF_GOT_HEADER, %rbp
    jnz     2f
    lea     C_MS_STATE(%rbx), %rdi          /* the header */
    lea     430b(%rip), %rsi
    movq    $MS_HEADER_LEN, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      80f
    or      $CF_GOT_HEADER, %rbp
    mov     %rbp, C_FLAGS(%rbx)
    test    $CF_SENT_HEADER, %rbp
    jnz     70f
    or      $CF_SENT_HEADER, %rbp
    mov     %rbp, C_FLAGS(%rbx)
    mov     %rbx, %rdi
    lea     430b(%rip), %rsi
    lea     440b(%rip), %rdx
    call    libp2p_conn_out
    jmp     70f
2:  test    $CF_OUTBOUND, %rbp
    jnz     40f
    cmp     $PH_SECURITY, %r12d             /* listener */
    jne     20f
    lea     C_MS_STATE(%rbx), %rdi
    lea     432b(%rip), %rsi
    movq    $7, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      60f
    mov     %rbx, %rdi
    lea     432b(%rip), %rsi
    lea     441b(%rip), %rdx
    call    libp2p_conn_out
    jmp     30f
20: mov     (ST_CONFIG + LIBP2P_CFG_MUXERS)(%r15), %r13
    test    $1, %r13
    jz      21f
    lea     C_MS_STATE(%rbx), %rdi
    lea     433b(%rip), %rsi
    movq    $13, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      21f
    or      $CF_YAMUX, %rbp
    lea     433b(%rip), %rax
    mov     %rax, X23(%rsp)
    jmp     22f
21: test    $2, %r13
    jz      60f
    lea     C_MS_STATE(%rbx), %rdi
    lea     434b(%rip), %rsi
    movq    $13, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      60f
    or      $CF_MPLEX, %rbp
    lea     434b(%rip), %rax
    mov     %rax, X23(%rsp)
22: mov     %rbp, C_FLAGS(%rbx)
    mov     %rbx, %rdi
    mov     X23(%rsp), %rsi
    lea     442b(%rip), %rdx
    call    libp2p_conn_out
    movq    $0, C_MS_LEN(%rbx)
    mov     %rbx, %rdi
    call    libp2p_conn_opened
    jmp     99f
30: movq    $0, C_MS_LEN(%rbx)              /* /noise selected */
    movl    $PH_NOISE, C_PHASE(%rbx)
    mov     %rbx, %rdi
    call    libp2p_noise_begin
    jmp     99f
40: cmp     $PH_SECURITY, %r12d             /* dialer */
    jne     41f
    lea     C_MS_STATE(%rbx), %rdi
    lea     432b(%rip), %rsi
    movq    $7, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      80f
    jmp     30b
41: lea     433b(%rip), %rsi
    lea     434b(%rip), %rax
    test    $CF_MPLEX_TRIED, %rbp
    cmovnz  %rax, %rsi
    lea     C_MS_STATE(%rbx), %rdi
    movq    $13, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      42f
    mov     $CF_YAMUX, %eax
    mov     $CF_MPLEX, %ecx
    test    $CF_MPLEX_TRIED, %rbp
    cmovnz  %rcx, %rax
    or      %rax, %rbp
    mov     %rbp, C_FLAGS(%rbx)
    movq    $0, C_MS_LEN(%rbx)
    mov     %rbx, %rdi
    call    libp2p_conn_opened
    jmp     99f
42: lea     C_MS_STATE(%rbx), %rdi          /* na: mplex next, when yamux was refused and mplex is on */
    lea     431b(%rip), %rsi
    movq    $3, 16(%rsp)
    lea     16(%rsp), %rdx
    lea     24(%rsp), %rcx
    call    libp2p_ms_is
    mov     24(%rsp), %rax
    test    %rax, %rax
    jz      80f
    test    $CF_MPLEX_TRIED, %rbp
    jnz     80f
    testq   $2, (ST_CONFIG + LIBP2P_CFG_MUXERS)(%r15)
    jz      80f
    or      $CF_MPLEX_TRIED, %rbp
    mov     %rbp, C_FLAGS(%rbx)
    mov     %rbx, %rdi
    lea     434b(%rip), %rsi
    lea     442b(%rip), %rdx
    call    libp2p_conn_out
    jmp     70f
60: mov     %rbx, %rdi                      /* not supported */
    lea     431b(%rip), %rsi
    lea     443b(%rip), %rdx
    call    libp2p_conn_out
70: movq    $0, C_MS_LEN(%rbx)
    jmp     99f
80: mov     %rbx, %rdi
    mov     $LIBP2P_REASON_HANDSHAKE, %esi
    CALL_CONN_CLOSE 0
99: LEAVE   0
END_FUNCTION libp2p_conn_ms

/* ---------------------------------------------------------------- Peers */

.p2align 4
.space 64

/* Find the first occupied peer slot with the ID and write its state-relative offset. */
LOCAL_FUNCTION libp2p_peer_find
    ENTER   64
    mov     %rdi, %r15
    mov     %rsi, %rbx
    mov     (%rdx), %rbp
    mov     %rcx, %r14
    TABLE   %r12, ST_PEER_OFF
    mov     ST_PEER_COUNT(%r15), %r13
1:  test    %r13, %r13
    jz      8f
    cmpl    $0, P_STATE(%r12)
    je      2f
    lea     P_ID(%r12), %rdi
    mov     P_ID_LEN(%r12), %rsi
    mov     %rbx, %rdx
    mov     %rbp, %rcx
    COMPARE_BYTES 32, 48, 48, 0, 0
    test    %rax, %rax
    jz      2f
    mov     %r12, %rax
    sub     %r15, %rax
    jmp     9f
2:  add     $P_SIZE, %r12
    dec     %r13
    jmp     1b
8:  xor     %eax, %eax
9:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE   64
END_FUNCTION libp2p_peer_find

/* libp2p_id_less(a, alen, b, blen, result) -> status. Lengths and result are u64 buffers. */
LOCAL_FUNCTION libp2p_id_less
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     (%rcx), %rcx
    mov     %r8, %r10
    mov     %rsi, %r8
    cmp     %rcx, %r8
    cmova   %rcx, %r8
1:  test    %r8, %r8
    jz      2f
    movzbl  (%rdi), %eax
    movzbl  (%rdx), %r9d
    inc     %rdi
    inc     %rdx
    cmp     %r9d, %eax
    jb      7f
    ja      8f
    dec     %r8
    jmp     1b
2:  cmp     %rcx, %rsi
    jb      7f
8:  xor     %eax, %eax
    jmp     9f
7:  mov     $1, %eax
9:  mov     %rax, (%r10)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_id_less

/* Count matching open records in the bounded connection table. */
LOCAL_FUNCTION libp2p_peer_conns
    UNWIND_END_PROLOGUE
    mov     ST_CONN_OFF(%rdi), %rax
    mov     ST_CONN_COUNT(%rdi), %rcx
    mov     (%rsi), %r8
    xor     %r9d, %r9d
1:  test    %rcx, %rcx
    jz      9f
    cmpl    $PH_OPEN, C_PHASE(%rdi,%rax)
    jne     2f
    cmp     C_PEER(%rdi,%rax), %r8
    jne     2f
    inc     %r9
2:  add     $C_SIZE, %rax
    dec     %rcx
    jmp     1b
9:  mov     %r9, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_peer_conns

/* Search a bounded connection table for the first matching state-relative offset. */
LOCAL_FUNCTION libp2p_peer_other
    UNWIND_END_PROLOGUE
    mov     ST_CONN_OFF(%rdi), %rax
    mov     ST_CONN_COUNT(%rdi), %rcx
    mov     (%rsi), %r8
    mov     8(%rsi), %r9
1:  test    %rcx, %rcx
    jz      8f
    cmp     %r9, %rax
    je      2f
    cmpl    $PH_OPEN, C_PHASE(%rdi,%rax)
    jne     2f
    cmp     C_PEER(%rdi,%rax), %r8
    jne     2f
    jmp     9f
2:  add     $C_SIZE, %rax
    dec     %rcx
    jmp     1b
8:  xor     %eax, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_peer_other

.macro EMIT_PEER_BIND
/*
 * libp2p_peer_bind(conn): binds the open connection to its peer. A dial that
 * reached another peer, or ourselves, ends. With an open connection to the
 * peer already: when each side dialled one, the one dialled by the peer
 * with the smaller ID stays; when the peer dialled again, the new one is a
 * secondary connection (up to LIBP2P_PEER_CONNS), which takes over if the
 * first ends; when we dialled again, the new one ends. A retained score
 * comes back. Then PEER_CONNECTED, and gossipsub learns of the peer.
 * rbx conn, rbp peer, r12 other conn, then the action, r13 peer index.
 */
LOCAL_FUNCTION libp2p_peer_bind
    ENTER   192
    mov     %rdi, %rbx
    mov     C_EXP_ID_LEN(%rbx), %rsi
    test    %rsi, %rsi
    jz      1f
    lea     C_EXP_ID(%rbx), %rdi
    lea     C_RID(%rbx), %rdx
    mov     C_RID_LEN(%rbx), %rcx
    /* These local slots become live only after both comparisons. */
    COMPARE_BYTES 32, 48, 48, 0, 0
    test    %rax, %rax
    jz      81f
1:  lea     ST_PEER_ID(%r15), %rdi
    mov     ST_PEER_ID_LEN(%r15), %rsi
    lea     C_RID(%rbx), %rdx
    mov     C_RID_LEN(%rbx), %rcx
    COMPARE_BYTES 32, 48, 48, 0, 0
    test    %rax, %rax
    jnz     81f
    mov     %r15, %rdi
    lea     C_RID(%rbx), %rsi
    lea     C_RID_LEN(%rbx), %rdx
    lea     32(%rsp), %rcx
    call    libp2p_peer_find
    mov     32(%rsp), %rbp
    test    %rbp, %rbp
    jz      4f
    add     %r15, %rbp
    cmpl    $PS_CONNECTED, P_STATE(%rbp)
    jne     3f
    imul    $C_SIZE, P_CONN(%rbp), %r12     /* a second connection to the peer */
    add     ST_CONN_OFF(%r15), %r12
    add     %r15, %r12
    mov     C_FLAGS(%rbx), %rax
    xor     C_FLAGS(%r12), %rax
    test    $CF_OUTBOUND, %rax
    jz      84f                             /* same dialer */
    lea     ST_PEER_ID(%r15), %rdi          /* is our ID the smaller? */
    lea     ST_PEER_ID_LEN(%r15), %rsi
    lea     C_RID(%rbx), %rdx
    lea     C_RID_LEN(%rbx), %rcx
    lea     32(%rsp), %r8
    call    libp2p_id_less
    mov     32(%rsp), %rax
    mov     C_FLAGS(%rbx), %rcx
    and     $CF_OUTBOUND, %rcx              /* 1 when we dialled the new one */
    cmp     %rcx, %rax
    jne     82f                             /* the old one has the smaller dialer */
    mov     %rbp, %rax                      /* the new one stays: the old one ends, with any secondary connections */
    sub     ST_PEER_OFF(%r15), %rax
    sub     %r15, %rax
    xor     %edx, %edx
    mov     $P_SIZE, %ecx
    div     %rcx
    mov     %rax, %r13
85: PEER_OTHER %r13, %r12, 32
    test    %rax, %rax
    jz      86f
    add     %r15, %rax
    mov     %rax, %rdi
    mov     $LIBP2P_REASON_DUPLICATE, %esi
    CALL_CONN_CLOSE 32
    jmp     85b
86: mov     %r12, %rdi
    mov     $LIBP2P_REASON_DUPLICATE, %esi
    CALL_CONN_CLOSE 32
    mov     %r15, %rdi
    lea     C_RID(%rbx), %rsi
    lea     C_RID_LEN(%rbx), %rdx
    lea     32(%rsp), %rcx
    call    libp2p_peer_find
    mov     32(%rsp), %rbp
    test    %rbp, %rbp
    jz      4f
    add     %r15, %rbp
3:  incl    P_GEN(%rbp)                     /* a retained peer comes back */
    movl    $PS_CONNECTED, P_STATE(%rbp)
    jmp     5f
4:  ALLOC_SLOT ST_PEER_OFF, ST_PEER_COUNT, P_SIZE
    mov     %rax, %rbp
    test    %rbp, %rbp
    jnz     41f
    mov     ST_TOPIC_COUNT(%r15), %rax
    shl     $(3), %rax
    mov     %rax, 32(%rsp)
    mov     ST_PEER_COUNT(%r15), %rax
    mov     %rax, 40(%rsp)
    lea     32(%rsp), %rdi
    TABLE   %rsi, ST_PT_OFF
    TABLE   %rdx, ST_PEER_OFF
    lea     48(%rsp), %rcx
    call    libp2p_peer_evict
    mov     48(%rsp), %rax
    test    %rax, %rax
    jz      83f
    ALLOC_SLOT ST_PEER_OFF, ST_PEER_COUNT, P_SIZE
    mov     %rax, %rbp
    test    %rbp, %rbp
    jz      83f
41: lea     P_ID(%rbp), %rdi
    lea     C_RID(%rbx), %rsi
    mov     C_RID_LEN(%rbx), %rdx
    mov     %rdx, P_ID_LEN(%rbp)
    COPY_DIRECT (40 + 32), %rbp, %rbx, P_SIZE, C_SIZE
5:  mov     %rbx, %rax                      /* fill in the peer */
    sub     ST_CONN_OFF(%r15), %rax
    sub     %r15, %rax
    xor     %edx, %edx
    mov     $C_SIZE, %ecx
    div     %rcx
    mov     %rax, P_CONN(%rbp)
    mov     C_FLAGS(%rbx), %rax
    and     $CF_OUTBOUND, %rax
    mov     %rax, P_FLAGS(%rbp)
    movq    $NONE, P_GS_OUT(%rbp)
    movq    $NONE, P_GS_IN(%rbp)
    lea     P_IP(%rbp), %rdi
    lea     (C_ADDR + LIBP2P_ADDR_IP)(%rbx), %rsi
    mov     $(16), %edx
    COPY_DIRECT (40 + 32), %rbp, %rbx, P_SIZE, C_SIZE
    mov     (C_ADDR + LIBP2P_ADDR_FAMILY)(%rbx), %rax
    mov     %rax, P_IP_FAMILY(%rbp)
    mov     %rbp, %rax
    sub     ST_PEER_OFF(%r15), %rax
    sub     %r15, %rax
    xor     %edx, %edx
    mov     $P_SIZE, %ecx
    div     %rcx
    mov     %rax, C_PEER(%rbx)
    orq     $CF_REPORTED, C_FLAGS(%rbx)
    mov     $LIBP2P_ACTION_PEER_CONNECTED, %edi
    mov     $LIBP2P_ACT_PC_SIZE, %esi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      6f
    mov     %rax, %r12
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, %rbp, 32
    mov     %rax, LIBP2P_ACT_PEER(%r12)
    mov     C_TAG(%rbx), %rax
    mov     %rax, LIBP2P_ACT_PC_TAG(%r12)
    mov     C_FLAGS(%rbx), %rax
    and     $CF_OUTBOUND, %rax
    mov     %rax, LIBP2P_ACT_PC_DIRECTION(%r12)
    lea     LIBP2P_ACT_PC_ADDR(%r12), %rdi
    lea     C_ADDR(%rbx), %rsi
    mov     $LIBP2P_ADDR_SIZE, %edx
    COPY_DIRECT (40 + 32), %r12, %rbx, LIBP2P_ACT_PC_SIZE, C_SIZE
    mov     P_ID_LEN(%rbp), %rdx
    mov     %rdx, LIBP2P_ACT_PC_ID_LEN(%r12)
    lea     LIBP2P_ACT_PC_ID(%r12), %rdi
    lea     P_ID(%rbp), %rsi
    COPY_DIRECT (40 + 32), %r12, %rbp, LIBP2P_ACT_PC_SIZE, P_SIZE
    mov     C_FLAGS(%rbx), %rax             /* LIBP2P_QUIC for a QUIC connection */
    shr     $(10), %rax
    and     $(1), %eax
    mov     %rax, LIBP2P_ACT_PC_TRANSPORT(%r12)
6:  mov     C_PEER(%rbx), %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gossip_peer_up
    jmp     99f
84: testq   $CF_OUTBOUND, C_FLAGS(%rbx)     /* we dialled the peer again: the new one ends */
    jnz     82f
    mov     %rbp, %rax                      /* the peer dialled us again: a secondary connection */
    sub     ST_PEER_OFF(%r15), %rax
    sub     %r15, %rax
    xor     %edx, %edx
    mov     $P_SIZE, %ecx
    div     %rcx
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_peer_conns
    cmpq    $LIBP2P_PEER_CONNS, 40(%rsp)
    jae     82f
    mov     32(%rsp), %rax
    mov     %rax, C_PEER(%rbx)
    orq     $CF_REPORTED, C_FLAGS(%rbx)
    jmp     99f
81: mov     %rbx, %rdi
    mov     $LIBP2P_REASON_PEER_ID, %esi
    CALL_CONN_CLOSE 32
    jmp     99f
82: mov     %rbx, %rdi
    mov     $LIBP2P_REASON_DUPLICATE, %esi
    CALL_CONN_CLOSE 32
    jmp     99f
83: mov     %rbx, %rdi
    mov     $LIBP2P_REASON_LIMIT, %esi
    CALL_CONN_CLOSE 32
99: LEAVE   192
END_FUNCTION libp2p_peer_bind
.endm

/* Preserve the independently verified Mplex jump displacement. */
.p2align 4
.space 0x180

/* A released peer owns one contiguous row of 64-byte topic entries.
 * Marshal the row length in u64 words in the caller's first local slot. */
.macro RELEASE_PEER peer
    mov     \peer, %rax
    sub     ST_PEER_OFF(%r15), %rax
    sub     %r15, %rax
    xor     %edx, %edx
    mov     $P_SIZE, %ecx
    div     %rcx
    mov     ST_TOPIC_COUNT(%r15), %rcx
    shl     $3, %rcx
    imul    %rcx, %rax
    TABLE   %rsi, ST_PT_OFF
    lea     (%rsi,%rax,8), %rsi
    mov     %rcx, 32(%rsp)
    lea     32(%rsp), %rdi
    mov     \peer, %rdx
    call    libp2p_peer_release
.endm

/* libp2p_peer_evict(shape, rows, peers, released) -> status.
 * Search backwards, replacing ties so the first retained minimum wins.
 * The output is the one-based slot, or zero. Pass the selected peer and
 * its topic row to peer_release for clearing. */
LOCAL_FUNCTION libp2p_peer_evict
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     8(%rdi), %r8
    mov     $0, %r9d
    mov     $-1, %r10
1:  cmp     $0, %r8
    je      3f
    sub     $1, %r8
    imul    $P_SIZE, %r8, %r11
    add     %rdx, %r11
    cmpl    $PS_RETAINED, P_STATE(%r11)
    jne     1b
    mov     P_EXPIRE(%r11), %rax
    cmp     %r10, %rax
    ja      1b
    mov     %rax, %r10
    lea     1(%r8), %r9
    jmp     1b
3:  mov     %r9, (%rcx)
    cmp     $0, %r9
    je      4f
    sub     $1, %r9
    imul    $P_SIZE, %r9, %rax
    add     %rax, %rdx
    imul    (%rdi), %r9
    lea     (%rsi,%r9,8), %rsi
    call    libp2p_peer_release
4:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer_evict

/* Preserve the layout of the following helpers. */
.p2align 4
.space 80

/* libp2p_peer_release(words, row, peer) -> status.
 * Clear the peer state field and every word of this peer's topic row. */
LOCAL_FUNCTION libp2p_peer_release
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    movl    $0, P_STATE(%rdx)
    mov     $0, %eax
1:  cmp     %rcx, %rax
    je      2f
    movq    $0, (%rsi)
    add     $8, %rsi
    add     $1, %rax
    jmp     1b
2:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_peer_release

/* libp2p_peer_down(state, request, actions) -> status.
 * Borrow the first five request words for GossipPeerDown. The last gives
 * the state-relative peer offset. Publish its old generation before reuse. */
.macro EMIT_PEER_DOWN
LOCAL_FUNCTION libp2p_peer_down
    sub     $(88), %rsp
    UNWIND_ALLOC 88
    UNWIND_END_PROLOGUE
    mov     %rdi, 48(%rsp)
    mov     %rsi, 56(%rsp)
    mov     %rdx, 64(%rsp)
    mov     40(%rsi), %rax
    add     %rdi, %rax
    mov     %rax, 72(%rsp)
    call    libp2p_gossip_peer_down
    movq    $(LIBP2P_ACT_PD_SIZE), (%rsp)
    movq    $(LIBP2P_ACTION_PEER_DISCONNECTED), 8(%rsp)
    mov     64(%rsp), %rdi
    mov     %rsp, %rsi
    call    libp2p_action
    test    %rax, %rax
    jne     1f
    mov     64(%rsp), %rdx
    mov     72(%rsp), %rsi
    add     LIBP2P_BL_COUNT(%rdx), %rdx
    sub     $(LIBP2P_ACT_PD_SIZE - LIBP2P_BL_FIXED), %rdx
    mov     56(%rsp), %rcx
    mov     P_GEN(%rsi), %rax
    shl     $(32), %rax
    add     (%rcx), %rax
    mov     %rax, LIBP2P_ACT_PEER(%rdx)
    mov     P_ID_LEN(%rsi), %rax
    mov     %rax, LIBP2P_ACT_PD_ID_LEN(%rdx)
    movq    $(0), (%rsp)
    movq    $(48), 8(%rsp)
    movq    $(48), 16(%rsp)
    movq    $(0), 24(%rsp)
    movq    $(0), 32(%rsp)
    mov     %rax, 40(%rsp)
    mov     %rsp, %rdi
    add     $(P_ID), %rsi
    add     $(LIBP2P_ACT_PD_ID), %rdx
    call    libp2p_copy
1:  mov     48(%rsp), %rdi
    mov     56(%rsp), %rsi
    mov     72(%rsp), %rdx
    movq    $(NONE), P_CONN(%rdx)
    movq    $(NONE), P_GS_OUT(%rdx)
    movq    $(NONE), P_GS_IN(%rdx)
    mov     (ST_CONFIG + LIBP2P_CFG_SCORING)(%rdi), %rax
    mov     (ST_CONFIG + LIBP2P_CFG_RETAIN_SCORE_MS)(%rdi), %rcx
    test    %rax, %rax
    je      2f
    test    %rcx, %rcx
    je      2f
    add     8(%rsi), %rcx
    mov     %rcx, P_EXPIRE(%rdx)
    mov     P_GEN(%rdx), %rax
    add     $(1), %rax
    shl     $(32), %rax
    shr     $(32), %rax
    mov     $(PS_RETAINED), %rcx
    shl     $(32), %rcx
    add     %rcx, %rax
    mov     %rax, P_GEN(%rdx)
    jmp     9f
2:  mov     16(%rsi), %rax
    shl     $(3), %rax
    mov     %rax, (%rsp)
    mov     24(%rsi), %rsi
    add     %rdi, %rsi
    mov     %rsp, %rdi
    call    libp2p_peer_release
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(88), %rsp
    UNWIND_FREE 88
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer_down
.endm
.p2align 4
.space 528
