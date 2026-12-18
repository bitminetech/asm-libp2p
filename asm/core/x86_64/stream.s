/*
 * Streams of the x86-64 core: stream slots and queues, multistream-select
 * on each stream, and the stream events of the application. Included by
 * libp2p.s.
 */

/* ---------------------------------------------------------------- Stream slots */

/* Invert the stream table geometry using the stream stride's modular reciprocal. */
LOCAL_FUNCTION libp2p_stream_index
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    sub     ST_STREAM_OFF(%rdi), %rax
    movabs  $HANDLE_STREAM_SCALE, %rcx
    imul    %rcx, %rax
    shr     $5, %rax
    mov     %eax, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_stream_index

/* Translate the existing caller's native address at the portable boundary. */
.macro STREAM_INDEX slot
    sub     %r15, %rdi
    mov     %rdi, \slot(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_stream_index
    mov     (\slot + 8)(%rsp), %rax
.endm

/* Resolve a well-formed stream index to its state-relative byte offset. */
LOCAL_FUNCTION libp2p_stream_at
    UNWIND_END_PROLOGUE
    imul    $S_SIZE, (%rsi), %rax
    add     ST_STREAM_OFF(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_stream_at

/* Convert only at the caller, using aligned private slots in its fixed frame. */
.macro STREAM_AT slot
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_stream_at
    mov     (\slot + 8)(%rsp), %rax
    mov     \slot(%rsp), %rdi
    mov     (\slot + 16)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %rdx
    add     %r15, %rax
.endm

/* Resolve an initialized stream's owning connection to a State-relative offset. */
LOCAL_FUNCTION libp2p_stream_conn
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    lea     (%rdi, %rax), %rax
    imul    $C_SIZE, S_CONN(%rax), %rax
    add     ST_CONN_OFF(%rdi), %rax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_stream_conn

/* Marshal relative positions in the caller's aligned frame. */
.macro STREAM_CONNECTION slot
    sub     %r15, %rdi
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdx, (\slot + 24)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    lea     (\slot + 8)(%rsp), %rdx
    call    libp2p_stream_conn
    mov     (\slot + 8)(%rsp), %rax
    mov     \slot(%rsp), %rdi
    lea     (%rdi, %r15), %rdi
    mov     (\slot + 16)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %rdx
    add     %r15, %rax
.endm

/* Pack the handle for an existing State-relative stream record. */
LOCAL_FUNCTION libp2p_stream_handle
    sub     $(56), %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     %rax, 32(%rsp)
    mov     ST_STREAM_OFF(%rdi), %rax
    mov     %rax, 40(%rsp)
    movabs  $HANDLE_STREAM_SCALE, %rax
    mov     %rax, 48(%rsp)
    lea     32(%rsp), %rsi
    call    libp2p_handle
    UNWIND_BEGIN_EPILOGUE
    add     $(56), %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_handle

/* The caller reserves its aligned relative-offset input in its frame. */
.macro STREAM_HANDLE slot, output, field, off
    mov     \slot, %rax
    sub     %r15, %rax
    mov     %rax, \off(%rsp)
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    lea     (\off + 8)(%rsp), %rdx
    call    libp2p_stream_handle
    mov     (\off + 8)(%rsp), %rax
    mov     %rax, \field(\output)
.endm

/* Build an abort request from the stream's offset, handle and reason. */
.macro ABORT_STREAM slot, reason
    mov     \slot, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_stream_handle
    movq    $\reason, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_stream_abort
.endm

/*
 * libp2p_stream_new(state, request, out) takes a connection offset, mux ID
 * and local bit. The output is a state-relative stream offset, or zero.
 * For a full connection (256 streams), expose an empty table to AllocSlot.
 */
.macro STREAM_NEW
    sub     %r15, %rdi
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    libp2p_stream_new
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      9043f
    add     %r15, %rax
9043:
.endm

LOCAL_FUNCTION libp2p_stream_new
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     C_STREAMS(%rcx), %rcx
    shr     $(8), %rcx
    sub     $(1), %rcx
    mov     %rdi, %rsi
    mov     ST_STREAM_OFF(%rsi), %rax
    mov     %rax, 24(%rsp)
    mov     ST_STREAM_COUNT(%rsi), %rax
    and     %rcx, %rax
    mov     %rax, 32(%rsp)
    movq    $S_SIZE, 40(%rsp)
    lea     24(%rsp), %rdi
    call    libp2p_alloc_slot
    mov     16(%rsp), %rdx
    mov     (%rdx), %rax
    test    %rax, %rax
    jz      9f
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     %rax, %rdx
    add     %rdi, %rdx
    mov     (%rsi), %rcx
    mov     %rcx, %r8
    add     %rdi, %r8
    sub     ST_CONN_OFF(%rdi), %rcx
    movabs  $HANDLE_CONN_SCALE, %r9
    imul    %r9, %rcx
    shr     $(5), %rcx
    mov     %ecx, %ecx
    mov     %rcx, S_CONN(%rdx)
    mov     8(%rsi), %rcx
    mov     %rcx, S_ID(%rdx)
    mov     16(%rsi), %rcx
    mov     %rcx, S_FLAGS(%rdx)
    mov     C_PEER(%r8), %rcx
    mov     %rcx, S_PEER(%rdx)
    movq    $LIBP2P_YAMUX_WINDOW, S_SEND_WIN(%rdx)
    movq    $LIBP2P_YAMUX_WINDOW, S_RECV_WIN(%rdx)
    movq    $NONE, S_Q_HEAD(%rdx)
    movq    $NONE, S_Q_TAIL(%rdx)
    movq    $NONE, S_PREV(%rdx)
    mov     C_STREAM_HEAD(%r8), %rcx
    mov     %rcx, S_NEXT(%rdx)
    mov     24(%rsp), %rsi
    sub     %rsi, %rax
    movabs  $HANDLE_STREAM_SCALE, %rdx
    imul    %rdx, %rax
    shr     $(5), %rax
    mov     %eax, %eax
    mov     %rax, C_STREAM_HEAD(%r8)
    mov     C_STREAMS(%r8), %rdx
    add     $(1), %rdx
    mov     %rdx, C_STREAMS(%r8)
    add     $(1), %rcx
    jz      9f
    sub     $(1), %rcx
    mov     $S_SIZE, %rdx
    imul    %rdx, %rcx
    add     %rsi, %rcx
    add     %rdi, %rcx
    mov     %rax, S_PREV(%rcx)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_new
.p2align 4
.space 48

/* Supply state-relative links and snapshots before freeing owned blocks.
 * A zero successor link or peer row suppresses that update. */
.macro PACK_STREAM off
    lea     \off(%rsp), %rsi
    mov     %rdi, %rax
    sub     %r15, %rax
    mov     %rax, (%rsi)
    mov     S_RPC_BUF(%rdi), %rcx
    mov     %rcx, 8(%rsi)
    mov     S_PROPOSALS(%rdi), %rcx
    mov     %rcx, 16(%rsi)
    mov     ST_STREAM_OFF(%r15), %r8
    sub     %r8, %rax
    movabs  $HANDLE_STREAM_SCALE, %rcx
    imul    %rcx, %rax
    shr     $(5), %rax
    mov     %eax, %eax
    mov     %rax, 24(%rsi)
    imul    $C_SIZE, S_CONN(%rdi), %rax
    add     ST_CONN_OFF(%r15), %rax
    mov     %rax, 32(%rsi)
    mov     C_STREAMS(%r15,%rax), %rcx
    mov     %rcx, 112(%rsi)
    mov     C_CURSOR(%r15,%rax), %rcx
    mov     %rcx, 120(%rsi)
    mov     C_MX_STREAM(%r15,%rax), %rcx
    mov     %rcx, 128(%rsi)
    add     $C_STREAM_HEAD, %rax
    mov     S_PREV(%rdi), %rcx
    mov     %rcx, 104(%rsi)
    imul    $S_SIZE, %rcx, %rdx
    lea     S_NEXT(%r8,%rdx), %rdx
    cmp     $NONE, %rcx
    cmove   %rax, %rdx
    mov     %rdx, 40(%rsi)
    xor     %eax, %eax
    mov     S_NEXT(%rdi), %rcx
    mov     %rcx, 96(%rsi)
    imul    $S_SIZE, %rcx, %rdx
    lea     S_PREV(%r8,%rdx), %rdx
    cmp     $NONE, %rcx
    cmove   %rax, %rdx
    mov     %rdx, 48(%rsi)
    mov     %rax, 56(%rsi)
    mov     S_FLAGS(%rdi), %rax
    mov     %rax, 64(%rsi)
    mov     S_Q_TAIL(%rdi), %rax
    mov     %rax, 72(%rsi)
    mov     S_Q_BYTES(%rdi), %rax
    mov     %rax, 80(%rsi)
    mov     S_GEN(%rdi), %eax
    mov     %rax, 88(%rsi)
    mov     S_KIND(%rdi), %rax
    sub     $SK_GOSSIP_IN, %rax
    cmp     $(SK_GOSSIP_OUT - SK_GOSSIP_IN), %rax
    ja      84f
    mov     S_PEER(%rdi), %rax
    cmp     $NONE, %rax
    je      84f
    imul    $P_SIZE, %rax, %rax
    add     ST_PEER_OFF(%r15), %rax
    mov     %rax, 56(%rsi)
    mov     P_GS_OUT(%r15,%rax), %rcx
    mov     %rcx, 136(%rsi)
    mov     P_GS_IN(%r15,%rax), %rcx
    mov     %rcx, 144(%rsi)
    mov     P_FLAGS(%r15,%rax), %rcx
    mov     %rcx, 152(%rsi)
84: mov     %r15, %rdi
.endm

.macro RELEASE_STREAM off
    PACK_STREAM \off
    call    libp2p_stream_free
.endm

.macro PACK_KILL
    PACK_STREAM 32
    mov     88(%rsi), %rax
    shl     $(32), %rax
    or      24(%rsi), %rax
    mov     %rax, 160(%rsi)
    movq    $LIBP2P_REASON_CLOSED, 168(%rsi)
.endm

.macro KILL_STREAM
    PACK_KILL
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_stream_kill
.endm

/* libp2p_stream_free(state, request) -> status. Release the queue and the
 * two optional allocations. Restore inactive slot data before unlinking. */
.macro EMIT_STREAM_FREE
LOCAL_FUNCTION libp2p_stream_free
    sub     $(24), %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    call    libp2p_stream_reset
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     $(8), %rsi
    call    libp2p_heap_free
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     $(16), %rsi
    call    libp2p_heap_free
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     (%rsi), %rdx
    add     %rdi, %rdx
    mov     64(%rsi), %rcx
    mov     %rcx, S_FLAGS(%rdx)
    mov     72(%rsi), %rcx
    mov     %rcx, S_Q_TAIL(%rdx)
    mov     80(%rsi), %rcx
    mov     %rcx, S_Q_BYTES(%rdx)
    mov     88(%rsi), %rcx
    mov     %rcx, (%rdx)
    mov     40(%rsi), %rdx
    add     %rdi, %rdx
    mov     96(%rsi), %rcx
    mov     %rcx, (%rdx)
    mov     48(%rsi), %rdx
    test    %rdx, %rdx
    jz      1f
    add     %rdi, %rdx
    mov     104(%rsi), %rcx
    mov     %rcx, (%rdx)
1:  mov     32(%rsi), %rdx
    add     %rdi, %rdx
    mov     112(%rsi), %rcx
    sub     $(1), %rcx
    mov     %rcx, C_STREAMS(%rdx)
    mov     24(%rsi), %r8
    mov     $NONE, %r9
    mov     120(%rsi), %rcx
    cmp     %r8, %rcx
    cmove   %r9, %rcx
    mov     %rcx, C_CURSOR(%rdx)
    mov     128(%rsi), %rcx
    cmp     %r8, %rcx
    cmove   %r9, %rcx
    mov     %rcx, C_MX_STREAM(%rdx)
    mov     56(%rsi), %rdx
    test    %rdx, %rdx
    jz      2f
    add     %rdi, %rdx
    mov     136(%rsi), %rcx
    mov     152(%rsi), %rax
    mov     %rax, %r10
    and     $(~(PF_GOSSIP | PF_HELLO | PF_IDONTWANT)), %r10
    cmp     %r8, %rcx
    cmove   %r9, %rcx
    cmove   %r10, %rax
    mov     %rcx, P_GS_OUT(%rdx)
    mov     %rax, P_FLAGS(%rdx)
    mov     144(%rsi), %rcx
    cmp     %r8, %rcx
    cmove   %r9, %rcx
    mov     %rcx, P_GS_IN(%rdx)
2:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(24), %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_free
.endm

/* libp2p_stream_kill(state, request, actions) -> status.
 * Append a reset unless both directions finished, or a failed open for
 * a local application negotiation. Release the stream on every path. */
.macro EMIT_STREAM_KILL
LOCAL_FUNCTION libp2p_stream_kill
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     S_FLAGS(%rcx), %rax
    mov     S_KIND(%rcx), %r11
    mov     LIBP2P_BL_SIZE(%rdx), %r8
    mov     LIBP2P_BL_OFFSET(%rdx), %r9
    mov     LIBP2P_BL_COUNT(%rdx), %r10
    add     %r10, %r9
    sub     %r9, %r8
    add     %rdx, %r9
    cmp     $SK_APP, %r11
    jne     1f
    test    $SF_REPORTED, %rax
    jz      9f
    and     $(SF_FIN_SENT | SF_REMOTE_FIN), %rax
    cmp     $(SF_FIN_SENT | SF_REMOTE_FIN), %rax
    je      9f
    cmp     $LIBP2P_ACT_STREAM_SIZE, %r8
    jb      9f
    mov     160(%rsi), %rcx
    mov     $LIBP2P_ACT_STREAM_SIZE, %eax
    mov     $LIBP2P_ACTION_STREAM_RESET, %r11d
    jmp     2f
1:  test    %r11, %r11
    jnz     9f
    test    $SF_LOCAL, %rax
    jz      9f
    mov     S_TARGET(%rcx), %r11
    cmp     $SK_APP, %r11
    jne     9f
    cmp     $LIBP2P_ACT_FAILED_SIZE, %r8
    jb      9f
    mov     168(%rsi), %rax
    mov     S_TAG(%rcx), %rcx
    mov     %rax, LIBP2P_ACT_REASON(%r9)
    mov     $LIBP2P_ACT_FAILED_SIZE, %eax
    mov     $LIBP2P_ACTION_STREAM_FAILED, %r11d
2:  add     %rax, %r10
    mov     %r10, LIBP2P_BL_COUNT(%rdx)
    mov     %rax, LIBP2P_ACT_SIZE(%r9)
    mov     %r11, LIBP2P_ACT_KIND(%r9)
    mov     %rcx, LIBP2P_ACT_STREAM(%r9)
9:  call    libp2p_stream_free
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_kill
.endm
.p2align 4
.space 800

/* libp2p_stream_failed(actions, request) -> status: STREAM_FAILED with the tag of an outbound application stream. */
LOCAL_FUNCTION libp2p_stream_failed
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     $LIBP2P_ACT_FAILED_SIZE, %ecx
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
    mov     %rax, LIBP2P_ACT_TAG(%r8)
    mov     %rsi, LIBP2P_ACT_REASON(%r8)
    xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_stream_failed

/* libp2p_stream_queue(state, request, source) appends one chunk.
 * Request words are the initially zero result, byte count and stream offset. */
.macro EMIT_STREAM_QUEUE
LOCAL_FUNCTION libp2p_stream_queue
    sub     $(56), %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    test    %rax, %rax
    jz      7f
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    call    libp2p_gs_alloc
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rsi
    mov     48(%rsp), %rdx
    mov     (%rsi), %r8
    test    %r8, %r8
    jz      8f
    mov     16(%rsi), %r9
    add     %rdi, %r9
    mov     8(%rsi), %r10
    mov     S_Q_TAIL(%r9), %r11
    mov     S_Q_BYTES(%r9), %rax
    cmp     $(-1), %r11
    jne     1f
    mov     %r8, S_Q_HEAD(%r9)
    jmp     2f
1:  add     %rdi, %r11
    mov     %r8, (%r11)
2:  mov     %r8, S_Q_TAIL(%r9)
    add     %r10, %rax
    mov     %rax, S_Q_BYTES(%r9)
    add     %rdi, %r8
    add     $(CH_DATA - HB_HEADER), %r8
3:  movzbl  (%rdx), %eax
    mov     %al, (%r8)
    add     $(1), %rdx
    add     $(1), %r8
    sub     $(1), %r10
    jne     3b
7:  mov     $(0), %eax
    jmp     9f
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
9:  UNWIND_BEGIN_EPILOGUE
    add     $(56), %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_queue
.endm
.p2align 4
.macro STREAM_MS_OUT slot
    sub     %r15, %rdi
    mov     %rdi, \slot(%rsp)
    mov     %rdx, (\slot+8)(%rsp)
    mov     %rsi, %rdx
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    call    libp2p_stream_ms_out
.endm

/*
 * libp2p_gs_proposal(config, index, output) -> status.
 * The validated flags count newer proposals. Saturated subtraction chooses
 * the literal index, and the output contains 15 message bytes plus zero padding.
 */
LOCAL_FUNCTION libp2p_gs_proposal
    UNWIND_END_PROLOGUE
    mov     LIBP2P_CFG_GOSSIPSUB_V12(%rdi), %rax
    add     LIBP2P_CFG_GOSSIPSUB_V13(%rdi), %rax
    xor     %ecx, %ecx
    sub     (%rsi), %rax
    cmovb   %rcx, %rax
    shl     $(4), %rax
    lea     .Lgs_proposal_literals(%rip), %rcx
    mov     (%rcx,%rax), %r8
    mov     8(%rcx,%rax), %r9
    mov     %r8, (%rdx)
    mov     %r9, 8(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_gs_proposal

    .p2align 3
.Lgs_proposal_literals:
    .ascii  "/meshsub/1.1.0\n\0"
    .ascii  "/meshsub/1.2.0\n\0"
    .ascii  "/meshsub/1.3.0\n\0"


.p2align 4
.space 240

/* libp2p_stream_ms_out(state, request, source) queues the framed message.
 * The private request contains a stream offset and a byte count. */
LOCAL_FUNCTION libp2p_stream_ms_out
    sub     $(216), %rsp
    UNWIND_ALLOC 216
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     %rdi, 32(%rsp)
    mov     %rax, 40(%rsp)
    mov     8(%rsi), %rax
    mov     %rax, 48(%rsp)
    movq    $(0), 56(%rsp)
    mov     %rdx, %rsi
    lea     48(%rsp), %rdi
    lea     64(%rsp), %rdx
    call    libp2p_ms_put
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rax
    mov     64(%rsp), %rcx
    movq    $(0), 48(%rsp)
    mov     %rcx, 56(%rsp)
    mov     %rax, 64(%rsp)
    lea     48(%rsp), %rsi
    lea     72(%rsp), %rdx
    call    libp2p_stream_queue
    UNWIND_BEGIN_EPILOGUE
    add     $(216), %rsp
    UNWIND_FREE 216
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_ms_out
.p2align 4

/* libp2p_stream_ms_proto(state, request) queues a protocol ID and LF.
 * Request contains the stream and protocol entry offsets into state. */
LOCAL_FUNCTION libp2p_stream_ms_proto
    sub     $(216), %rsp
    UNWIND_ALLOC 216
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     %rdi, 32(%rsp)
    mov     %rax, 40(%rsp)
    mov     8(%rsi), %rsi
    add     %rdi, %rsi
    mov     LIBP2P_PROTO_LEN(%rsi), %rax
    mov     %rax, 48(%rsp)
    movq    $(0), 56(%rsp)
    add     $LIBP2P_PROTO_BYTES, %rsi
    lea     48(%rsp), %rdi
    lea     64(%rsp), %rdx
    call    libp2p_ms_put_proto
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rax
    mov     64(%rsp), %rcx
    movq    $(0), 48(%rsp)
    mov     %rcx, 56(%rsp)
    mov     %rax, 64(%rsp)
    lea     48(%rsp), %rsi
    lea     72(%rsp), %rdx
    call    libp2p_stream_queue
    UNWIND_BEGIN_EPILOGUE
    add     $(216), %rsp
    UNWIND_FREE 216
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_ms_proto

.p2align 4
.space 272

/* libp2p_stream_propose(state, request) queues the current outbound proposal. */
LOCAL_FUNCTION libp2p_stream_propose
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     %rdi, 32(%rsp)
    mov     %rax, 40(%rsp)
    add     %rdi, %rax
    mov     S_PROPOSALS(%rax), %rcx
    test    %rcx, %rcx
    jnz     1f
    lea     S_PROP_INDEX(%rax), %rsi
    lea     ST_CONFIG(%rdi), %rdi
    lea     56(%rsp), %rdx
    call    libp2p_gs_proposal
    mov     32(%rsp), %rdi
    movq    $(15), 48(%rsp)
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    libp2p_stream_ms_out
    jmp     9f
1:  mov     S_PROP_INDEX(%rax), %rdx
    imul    $LIBP2P_PROTO_SIZE, %rdx, %rdx
    add     %rdx, %rcx
    mov     %rcx, 48(%rsp)
    lea     40(%rsp), %rsi
    call    libp2p_stream_ms_proto
9:
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_propose

.p2align 4
.space 80

/* libp2p_stream_is_proposal(expected, message, result) -> status.
 * Compare the current ID with the complete message, excluding its framing. */
LOCAL_FUNCTION libp2p_stream_is_proposal
    UNWIND_END_PROLOGUE
    mov     %rdi, %r8
    mov     (%rsi), %r10
    mov     8(%rsi), %rdi
    sub     %rdi, %r10
    dec     %r10
    lea     16(%rsi,%rdi), %rsi
    mov     $1, %edi
    cmp     %r10, LIBP2P_PROTO_LEN(%r8)
    jne     8f
    xor     %ecx, %ecx
2:  cmp     %r10, %rcx
    je      9f
    movzbl  (%rsi,%rcx), %eax
    movzbl  LIBP2P_PROTO_BYTES(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     8f
    inc     %rcx
    jmp     2b
8:  xor     %edi, %edi
9:  mov     %rdi, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_stream_is_proposal

/* libp2p_stream_find_proto(state, message, result) -> status.
 * Search configured IDs in order. Skip the length prefix and final newline. */
LOCAL_FUNCTION libp2p_stream_find_proto
    UNWIND_END_PROLOGUE
    mov     ST_PROTO_OFF(%rdi), %r8
    add     %rdi, %r8
    mov     ST_PROTO_COUNT(%rdi), %r9
    mov     (%rsi), %r10
    mov     8(%rsi), %rdi
    sub     %rdi, %r10
    dec     %r10
    lea     16(%rsi,%rdi), %rsi
    xor     %edi, %edi
1:  cmp     %r9, %rdi
    je      8f
    cmp     %r10, LIBP2P_PROTO_LEN(%r8)
    jne     3f
    xor     %ecx, %ecx
2:  cmp     %r10, %rcx
    je      9f
    movzbl  (%rsi,%rcx), %eax
    movzbl  LIBP2P_PROTO_BYTES(%r8,%rcx), %r11d
    cmp     %r11, %rax
    jne     3f
    inc     %rcx
    jmp     2b
3:  add     $LIBP2P_PROTO_SIZE, %r8
    inc     %rdi
    jmp     1b
8:  mov     $NONE, %rdi
9:  mov     %rdi, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_stream_find_proto

/* Retain downstream placement for the reviewed stream call sites. */
.p2align 4

/* ---------------------------------------------------------------- Stream input */

/*
 * libp2p_stream_data(stream, p, n): bytes of the stream from the muxer:
 * multistream messages while it negotiates, then the bytes of its kind:
 * STREAM_DATA for the application, RPCs for gossipsub.
 * rbx stream, rbp p, r12 n, r13 the action.
 */
.macro EMIT_STREAM_DATA
LOCAL_FUNCTION libp2p_stream_data
    ENTER   160
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
1:  test    %r12, %r12
    jz      9f
    cmpl    $(0), S_USED(%rbx)
    je      9f
    testq   $(SF_RST | SF_DEAD), S_FLAGS(%rbx)
    jnz     9f
    mov     S_KIND(%rbx), %rax
    cmp     $SK_NEGOTIATING, %rax
    jne     2f
    lea     S_MS_STATE(%rbx), %rdi
    lea     32(%rsp), %rdx
    movq    $S_MS_CAP, (%rdx)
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
    cmp     $(2), %rdx
    je      8f
    test    %rdx, %rdx
    jz      9f
    mov     %rbx, %rdi
    call    libp2p_stream_ms
    jmp     1b
2:  cmp     $SK_APP, %rax
    jne     3f
    lea     (LIBP2P_ACT_SD_DATA + 7)(%r12), %rsi
    and     $-8, %rsi
    mov     $LIBP2P_ACTION_STREAM_DATA, %edi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      9f
    mov     %rax, %r13
    STREAM_HANDLE %rbx, %r13, LIBP2P_ACT_STREAM, 40
    mov     %r12, LIBP2P_ACT_SD_COUNT(%r13)
    lea     LIBP2P_ACT_SD_DATA(%r13), %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    COPY_PACKED 40
    jmp     9f
3:  cmp     $SK_GOSSIP_IN, %rax
    jne     9f
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    libp2p_gossip_rx
    jmp     9f
8:  ABORT_STREAM %rbx, LIBP2P_REASON_PROTOCOL
9:  LEAVE   160
END_FUNCTION libp2p_stream_data
.endm
.p2align 4

/* libp2p_on_stream_close(state, event) sets FIN on a live, reported
 * application stream. Ignore stale handles and unreported streams. */
LOCAL_FUNCTION libp2p_on_stream_close
    UNWIND_END_PROLOGUE
    mov     LIBP2P_EV_STREAM(%rsi), %r8
    mov     %r8d, %r9d
    cmp     ST_STREAM_COUNT(%rdi), %r9
    jae     9f
    imul    $S_SIZE, %r9, %r9
    add     ST_STREAM_OFF(%rdi), %r9
    mov     (%rdi,%r9), %r10
    shr     $32, %r8
    cmp     %r8d, %r10d
    jne     9f
    shr     $32, %r10
    jz      9f
    cmpq    $SK_APP, S_KIND(%rdi,%r9)
    jne     9f
    mov     S_FLAGS(%rdi,%r9), %rcx
    test    $SF_REPORTED, %rcx
    jz      9f
    or      $SF_FIN, %rcx
    mov     %rcx, S_FLAGS(%rdi,%r9)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_on_stream_close
.p2align 4
/* libp2p_on_stream_reset(state, event) -> status.
 * Ignore stale and hidden streams. Hand off the offset of a reported
 * application stream through a stack word. */
LOCAL_FUNCTION libp2p_on_stream_reset
    FRAME
    mov     LIBP2P_EV_STREAM(%rsi), %r8
    mov     %r8d, %r9d
    cmp     ST_STREAM_COUNT(%rdi), %r9
    jae     9f
    imul    $S_SIZE, %r9, %r9
    add     ST_STREAM_OFF(%rdi), %r9
    mov     (%rdi,%r9), %r10
    shr     $32, %r8
    cmp     %r8d, %r10d
    jne     9f
    shr     $32, %r10
    jz      9f
    cmpq    $SK_APP, S_KIND(%rdi,%r9)
    jne     9f
    mov     S_FLAGS(%rdi,%r9), %rcx
    test    $SF_REPORTED, %rcx
    jz      9f
    mov     %r9, (%rsp)
    mov     %rsp, %rsi
    call    libp2p_stream_reset
9:  xor     %eax, %eax
    UNFRAME
END_FUNCTION libp2p_on_stream_reset
.p2align 4
.space 144

/* libp2p_stream_abort(state, request, actions) -> status.
 * Emit a reset or a failed open if the corresponding action fits.
 * The first request word is also the input to stream_reset. */
LOCAL_FUNCTION libp2p_stream_abort
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     S_FLAGS(%rcx), %rax
    mov     S_KIND(%rcx), %r11
    mov     LIBP2P_BL_SIZE(%rdx), %r8
    mov     LIBP2P_BL_OFFSET(%rdx), %r9
    mov     LIBP2P_BL_COUNT(%rdx), %r10
    add     %r10, %r9
    sub     %r9, %r8
    add     %rdx, %r9
    cmp     $SK_APP, %r11
    jne     1f
    test    $SF_REPORTED, %rax
    jz      9f
    cmp     $LIBP2P_ACT_STREAM_SIZE, %r8
    jb      9f
    mov     8(%rsi), %rcx
    mov     $LIBP2P_ACT_STREAM_SIZE, %eax
    mov     $LIBP2P_ACTION_STREAM_RESET, %r11d
    jmp     2f
1:  test    %r11, %r11
    jnz     9f
    test    $SF_LOCAL, %rax
    jz      9f
    mov     S_TARGET(%rcx), %r11
    cmp     $SK_APP, %r11
    jne     9f
    cmp     $LIBP2P_ACT_FAILED_SIZE, %r8
    jb      9f
    mov     16(%rsi), %rax
    mov     S_TAG(%rcx), %rcx
    mov     %rax, LIBP2P_ACT_REASON(%r9)
    mov     $LIBP2P_ACT_FAILED_SIZE, %eax
    mov     $LIBP2P_ACTION_STREAM_FAILED, %r11d
2:  add     %rax, %r10
    mov     %r10, LIBP2P_BL_COUNT(%rdx)
    mov     %rax, LIBP2P_ACT_SIZE(%r9)
    mov     %r11, LIBP2P_ACT_KIND(%r9)
    mov     %rcx, LIBP2P_ACT_STREAM(%r9)
9:  call    libp2p_stream_reset
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_abort

/* libp2p_stream_reset(state, request) -> status. The request holds the
 * state-relative stream offset. Detach chunks before releasing them. */
LOCAL_FUNCTION libp2p_stream_reset
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, 8(%rsp)
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     %rcx, 16(%rsp)
1:  mov     S_Q_HEAD(%rcx), %rdx
    cmp     $NONE, %rdx
    je      2f
    mov     (CH_NEXT - HB_HEADER)(%rdi,%rdx), %rax
    mov     %rax, S_Q_HEAD(%rcx)
    mov     %rdx, (%rsp)
    mov     %rsp, %rsi
    call    libp2p_heap_free
    mov     8(%rsp), %rdi
    mov     16(%rsp), %rcx
    jmp     1b
2:  mov     %rdx, S_Q_TAIL(%rcx)
    xor     %eax, %eax
    mov     %rax, S_Q_BYTES(%rcx)
    mov     S_FLAGS(%rcx), %rdx
    or      $SF_RST, %rdx
    and     $~SF_REPORTED, %rdx
    mov     %rdx, S_FLAGS(%rcx)
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_reset

/*
 * libp2p_stream_ms(stream): one multistream message of a stream. The header
 * comes first (a remote stream answers it with ours). Our stream then reads
 * the answer to its proposal: the same protocol selects it, na moves to the
 * next proposal or fails. A remote stream answers proposals: gossipsub or
 * an application protocol is selected, anything else gets na.
 * rbx stream, rbp flags, r12 the protocol index or the gossipsub message,
 * r13 the action.
 */
LOCAL_FUNCTION libp2p_stream_ms
    ENTER   192
    mov     %rdi, %rbx
    mov     S_FLAGS(%rbx), %rbp
    test    $SF_GOT_HEADER, %rbp
    jnz     2f
    lea     S_MS_STATE(%rbx), %rdi
    lea     430b(%rip), %rsi
    movq    $MS_HEADER_LEN, 48(%rsp)
    lea     48(%rsp), %rdx
    lea     56(%rsp), %rcx
    call    libp2p_ms_is
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      80f
    or      $SF_GOT_HEADER, %rbp
    mov     %rbp, S_FLAGS(%rbx)
    test    $SF_LOCAL, %rbp
    jnz     70f
    mov     %rbx, %rdi
    lea     430b(%rip), %rsi
    mov     $MS_HEADER_LEN, %edx
    STREAM_MS_OUT 32
    jmp     70f
2:  test    $SF_LOCAL, %rbp
    jz      40f
    /* Select the current ID. The compact record omits the framing newline from its length. */
    mov     S_PROPOSALS(%rbx), %rax
    test    %rax, %rax
    jnz     21f
    lea     ST_CONFIG(%r15), %rdi
    lea     S_PROP_INDEX(%rbx), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_gs_proposal
    movq    $14, 40(%rsp)
    lea     40(%rsp), %rdi
    jmp     22f
21: imul    $LIBP2P_PROTO_SIZE, S_PROP_INDEX(%rbx), %rcx
    add     %rcx, %rax
    lea     (%r15,%rax), %rdi
22: lea     S_MS_LEN(%rbx), %rsi
    lea     64(%rsp), %rdx
    call    libp2p_stream_is_proposal
    mov     64(%rsp), %rax
    test    %rax, %rax
    jz      30f
    movq    $0, S_MS_LEN(%rbx)
    mov     S_TARGET(%rbx), %rax
    mov     %rax, S_KIND(%rbx)
    mov     S_PROP_INDEX(%rbx), %rcx
    mov     %rcx, S_PROTO(%rbx)
    cmp     $SK_APP, %rax
    jne     20f
    or      $SF_REPORTED, %rbp
    mov     %rbp, S_FLAGS(%rbx)
    mov     $LIBP2P_ACTION_STREAM_OPENED, %edi
    mov     $LIBP2P_ACT_SO_SIZE, %esi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      99f
    mov     %rax, %r13
    STREAM_HANDLE %rbx, %r13, LIBP2P_ACT_STREAM, 72
    mov     S_TAG(%rbx), %rax
    mov     %rax, LIBP2P_ACT_SO_TAG(%r13)
    mov     S_PROTO(%rbx), %rax
    mov     %rax, LIBP2P_ACT_SO_INDEX(%r13)
    jmp     99f
20: mov     ST_TOPIC_OFF(%r15), %rax
    mov     %rax, 48(%rsp)
    mov     ST_TOPIC_COUNT(%r15), %rax
    mov     %rax, 56(%rsp)
    imul    $P_SIZE, S_PEER(%rbx), %rax
    add     ST_PEER_OFF(%r15), %rax
    mov     %rax, 64(%rsp)
    mov     S_PROTO(%rbx), %rcx
    mov     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(%r15), %rdx
    mov     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(%r15), %rax
    add     %rdx, %rax
    cmp     %rax, %rcx
    mov     $(PF_GOSSIP | PF_HELLO), %eax
    mov     $(PF_GOSSIP | PF_HELLO | PF_IDONTWANT), %r8d
    cmovb   %r8, %rax
    mov     %rax, 72(%rsp)
    xor     %eax, %eax
    test    %rcx, %rcx
    cmovz   %rdx, %rax
    mov     %rax, 80(%rsp)
    mov     %r15, %rdi
    lea     48(%rsp), %rsi
    call    libp2p_gossip_out_ready
    jmp     99f
30: lea     S_MS_STATE(%rbx), %rdi          /* na: the next proposal */
    lea     431b(%rip), %rsi
    movq    $3, 48(%rsp)
    lea     48(%rsp), %rdx
    lea     56(%rsp), %rcx
    call    libp2p_ms_is
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      80f
    mov     S_PROP_INDEX(%rbx), %rax
    inc     %rax
    cmp     S_PROP_COUNT(%rbx), %rax
    jae     80f
    mov     %rax, S_PROP_INDEX(%rbx)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_stream_propose
    jmp     70f
40: lea     S_MS_STATE(%rbx), %rdi          /* a remote stream: a proposal */
    lea     435b(%rip), %rsi
    movq    $15, 48(%rsp)
    lea     48(%rsp), %rdx
    lea     56(%rsp), %rcx
    call    libp2p_ms_is
    mov     56(%rsp), %rax
    lea     435b(%rip), %r12
    test    %rax, %rax
    jnz     41f
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(%r15)
    je      50f
    lea     S_MS_STATE(%rbx), %rdi
    lea     .Lgs_proposal_literals+16(%rip), %rsi
    movq    $15, 48(%rsp)
    lea     48(%rsp), %rdx
    lea     56(%rsp), %rcx
    call    libp2p_ms_is
    mov     56(%rsp), %rax
    lea     .Lgs_proposal_literals+16(%rip), %r12
    test    %rax, %rax
    jnz     41f
    cmpq    $0, (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(%r15)
    je      50f
    lea     S_MS_STATE(%rbx), %rdi
    lea     .Lgs_proposal_literals+32(%rip), %rsi
    movq    $15, 48(%rsp)
    lea     48(%rsp), %rdx
    lea     56(%rsp), %rcx
    call    libp2p_ms_is
    mov     56(%rsp), %rax
    lea     .Lgs_proposal_literals+32(%rip), %r12
    test    %rax, %rax
    jz      50f
41: mov     %rbx, %rdi                      /* gossipsub: echo the version */
    mov     %r12, %rsi
    mov     $15, %edx
    STREAM_MS_OUT 32
    movq    $0, S_MS_LEN(%rbx)
    movq    $SK_GOSSIP_IN, S_KIND(%rbx)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_gossip_in_ready
    jmp     99f
50: lea     S_MS_STATE(%rbx), %rdi          /* identify */
    lea     436b(%rip), %rsi
    movq    $15, 48(%rsp)
    lea     48(%rsp), %rdx
    lea     56(%rsp), %rcx
    call    libp2p_ms_is
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      51f
    mov     %rbx, %rdi
    lea     436b(%rip), %rsi
    mov     $15, %edx
    STREAM_MS_OUT 32
    movq    $0, S_MS_LEN(%rbx)
    movq    $SK_IDENTIFY, S_KIND(%rbx)
    mov     %rbx, %rdi
    call    libp2p_identify
    jmp     99f
51: mov     %r15, %rdi
    lea     S_MS_LEN(%rbx), %r13
    mov     %r13, %rsi
    mov     %rsp, %rdx
    call    libp2p_stream_find_proto
    mov     (%rsp), %r12
    cmp     $NONE, %r12
    je      60f
    mov     8(%r13), %rax           /* echo the message */
    lea     16(%r13,%rax), %rsi
    mov     (%r13), %rdx
    sub     %eax, %edx
    /* Borrow the echo through a separate, aligned private buffer. */
    lea     80(%rsp), %r8
    xor     %ecx, %ecx
61: cmp     %rdx, %rcx
    je      62f
    movzbl  (%rsi,%rcx), %eax
    mov     %al, (%r8,%rcx)
    inc     %rcx
    jmp     61b
62: mov     %r8, %rsi
    mov     %rbx, %rdi
    STREAM_MS_OUT 32
    xor     %eax, %eax
    mov     %rax, S_MS_LEN(%rbx)
    mov     $SK_APP, %al
    mov     %rax, S_KIND(%rbx)
    mov     %r12, S_PROTO(%rbx)
    or      $SF_REPORTED, %rbp
    mov     %rbp, S_FLAGS(%rbx)
    mov     $LIBP2P_ACTION_STREAM_INBOUND, %edi
    mov     $LIBP2P_ACT_SI_SIZE, %esi
    APPEND_ACTION 32
    test    %rax, %rax
    jz      99f
    mov     %rax, %r13
    STREAM_HANDLE %rbx, %r13, LIBP2P_ACT_STREAM, 72
    imul    $P_SIZE, S_PEER(%rbx), %rdx
    add     ST_PEER_OFF(%r15), %rdx
    add     %r15, %rdx
    HANDLE_LOOKUP ST_PEER_OFF, HANDLE_PEER_SCALE, %rdx, 32
    mov     %rax, LIBP2P_ACT_SI_PEER(%r13)
    mov     %r12, LIBP2P_ACT_SI_PROTOCOL(%r13)
    jmp     99f
60: mov     %rbx, %rdi                      /* na */
    lea     431b(%rip), %rsi
    mov     $3, %edx
    STREAM_MS_OUT 32
70: movq    $0, S_MS_LEN(%rbx)
    jmp     99f
80: movq    $0, S_MS_LEN(%rbx)
    ABORT_STREAM %rbx, LIBP2P_REASON_PROTOCOL
99: LEAVE   192
END_FUNCTION libp2p_stream_ms

/* libp2p_stream_remote_fin(stream, actions, handle) -> status.
 * Reserve the EOF record before changing either buffer. Duplicate FINs
 * leave both buffers untouched. */
LOCAL_FUNCTION libp2p_stream_remote_fin
    UNWIND_END_PROLOGUE
    mov     S_FLAGS(%rdi), %rax
    test    $SF_REMOTE_FIN, %rax
    jnz     9f
    or      $SF_REMOTE_FIN, %rax
    test    $SF_FIN_SENT, %rax
    jz      1f
    or      $SF_DEAD, %rax
1:  mov     S_KIND(%rdi), %rcx
    cmp     $SK_APP, %rcx
    je      2f
    cmp     $SK_GOSSIP_IN, %rcx
    ja      8f
    or      $SF_FIN, %rax
    jmp     8f
2:  test    $SF_REPORTED, %rax
    jz      8f
    mov     LIBP2P_BL_SIZE(%rsi), %r8
    mov     LIBP2P_BL_OFFSET(%rsi), %r9
    mov     LIBP2P_BL_COUNT(%rsi), %rcx
    add     %rcx, %r9
    sub     %r9, %r8
    cmp     $LIBP2P_ACT_STREAM_SIZE, %r8
    jb      7f
    add     %rsi, %r9
    add     $LIBP2P_ACT_STREAM_SIZE, %rcx
    mov     (%rdx), %rdx
    mov     %rcx, LIBP2P_BL_COUNT(%rsi)
    movq    $LIBP2P_ACT_STREAM_SIZE, LIBP2P_ACT_SIZE(%r9)
    movq    $LIBP2P_ACTION_STREAM_EOF, LIBP2P_ACT_KIND(%r9)
    mov     %rdx, LIBP2P_ACT_STREAM(%r9)
8:  mov     %rax, S_FLAGS(%rdi)
9:  xor     %eax, %eax
    ret
7:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_stream_remote_fin
.p2align 4


/* ---------------------------------------------------------------- Application stream events */

/*
 * libp2p_on_open_stream(state, event, actions) -> status: an outbound application stream to a connected
 * peer, proposing the protocols in order; STREAM_FAILED when the peer is
 * not connected or no slot or heap block is free.
 */
.macro EMIT_ON_OPEN_STREAM
LOCAL_FUNCTION libp2p_on_open_stream
    sub     $(152), %rsp
    UNWIND_ALLOC 152
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     $(LIBP2P_REASON_NO_PEER), %rcx
    mov     %rcx, 56(%rsp)
    add     $(LIBP2P_EV_PEER), %rsi
    lea     88(%rsp), %rdx
    call    libp2p_peer
    mov     88(%rsp), %r8
    test    %r8, %r8
    jz      8f
    mov     32(%rsp), %rdi
    add     %rdi, %r8
    mov     P_CONN(%r8), %r9
    mov     $(C_SIZE), %r10
    imul    %r10, %r9
    mov     ST_CONN_OFF(%rdi), %r8
    add     %r9, %r8
    mov     %r8, 64(%rsp)
    add     %rdi, %r8
    mov     0(%r8), %r9
    shr     $(32), %r9
    cmp     $(PH_OPEN), %r9
    jne     8f
    mov     $(LIBP2P_REASON_LIMIT), %rcx
    mov     %rcx, 56(%rsp)
    mov     40(%rsp), %rsi
    mov     LIBP2P_EV_OPEN_COUNT(%rsi), %r9
    mov     %r9, 80(%rsp)
    mov     $(LIBP2P_PROTO_SIZE), %r10
    imul    %r10, %r9
    mov     %r9, 96(%rsp)
    lea     96(%rsp), %rsi
    lea     72(%rsp), %rdx
    call    libp2p_heap_alloc
    mov     72(%rsp), %rdx
    test    %rdx, %rdx
    jz      8f
    mov     32(%rsp), %rdi
    add     %rdi, %rdx
    mov     40(%rsp), %rsi
    add     $(LIBP2P_EV_OPEN_PROTOCOLS), %rsi
    mov     96(%rsp), %r9
    mov     %r9, 104(%rsp)
    mov     %r9, 128(%rsp)
    mov     $(0), %rcx
    mov     %rcx, 88(%rsp)
    mov     %rcx, 112(%rsp)
    mov     %rcx, 120(%rsp)
    lea     88(%rsp), %rdi
    call    libp2p_copy
    mov     64(%rsp), %r8
    mov     %r8, 88(%rsp)
    mov     $(SK_APP), %rcx
    mov     %rcx, 96(%rsp)
    mov     40(%rsp), %rsi
    mov     LIBP2P_EV_OPEN_TAG(%rsi), %rcx
    mov     %rcx, 104(%rsp)
    mov     72(%rsp), %r8
    mov     %r8, 112(%rsp)
    mov     80(%rsp), %r8
    mov     %r8, 120(%rsp)
    mov     32(%rsp), %rdi
    lea     88(%rsp), %rsi
    lea     128(%rsp), %rdx
    call    libp2p_stream_open
    mov     128(%rsp), %rcx
    test    %rcx, %rcx
    jnz     9f
8:
    mov     $(LIBP2P_ACT_FAILED_SIZE), %rcx
    mov     %rcx, 88(%rsp)
    mov     $(LIBP2P_ACTION_STREAM_FAILED), %rcx
    mov     %rcx, 96(%rsp)
    mov     48(%rsp), %rdi
    lea     88(%rsp), %rsi
    call    libp2p_action
    test    %rax, %rax
    jnz     9f
    mov     48(%rsp), %r8
    mov     LIBP2P_BL_OFFSET(%r8), %r9
    mov     LIBP2P_BL_COUNT(%r8), %r10
    add     %r9, %r8
    add     %r10, %r8
    sub     $(LIBP2P_ACT_FAILED_SIZE), %r8
    mov     40(%rsp), %rsi
    mov     LIBP2P_EV_OPEN_TAG(%rsi), %rcx
    mov     %rcx, LIBP2P_ACT_TAG(%r8)
    mov     56(%rsp), %rcx
    mov     %rcx, LIBP2P_ACT_REASON(%r8)
9:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(152), %rsp
    UNWIND_FREE 152
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_open_stream
.endm
.p2align 4
.space 112

/* libp2p_on_stream_write(state, event, actions) -> status.
 * The lookup result doubles as the slot in the queue and abort requests.
 * Only a live, reported application stream can reach either call. */
LOCAL_FUNCTION libp2p_on_stream_write
    sub     $72, %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    lea     LIBP2P_EV_STREAM(%rsi), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_app_stream
    mov     40(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     %rdi, %rax
    testq   $(SF_FIN | SF_RST), S_FLAGS(%rax)
    jnz     9f
    mov     LIBP2P_EV_STREAM(%rsi), %rcx
    mov     %rcx, 48(%rsp)
    mov     LIBP2P_EV_STREAM_COUNT(%rsi), %rcx
    mov     S_Q_BYTES(%rax), %rax
    add     %rcx, %rax
    cmp     (ST_CONFIG + LIBP2P_CFG_STREAM_QUEUE)(%rdi), %rax
    ja      8f
    movq    $0, 24(%rsp)
    mov     %rcx, 32(%rsp)
    lea     LIBP2P_EV_STREAM_DATA(%rsi), %rdx
    lea     24(%rsp), %rsi
    call    libp2p_stream_queue
    test    %rax, %rax
    jz      9f
8:  movq    $LIBP2P_REASON_LIMIT, 56(%rsp)
    mov     (%rsp), %rdi
    lea     40(%rsp), %rsi
    mov     16(%rsp), %rdx
    call    libp2p_stream_abort
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $72, %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_on_stream_write
.p2align 4
.space 32

.p2align 4

/* libp2p_app_stream(state, handleIn, offsetOut) -> status 0. */
LOCAL_FUNCTION libp2p_app_stream
    sub     $(56), %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    mov     %rdx, 40(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_stream
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rdx
    mov     48(%rsp), %rax
    test    %rax, %rax
    jz      9f
    cmpq    $SK_APP, S_KIND(%rdi,%rax)
    jne     8f
    testq   $SF_REPORTED, S_FLAGS(%rdi,%rax)
    jnz     9f
8:  xor     %eax, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(56), %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_app_stream

.space 160
.p2align 4

/* ---------------------------------------------------------------- identify (/ipfs/id/1.0.0) */

/* libp2p_stream_append(state, input): append a prepared state-relative chunk. */
LOCAL_FUNCTION libp2p_stream_append
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rdx
    mov     8(%rsi), %rsi
    add     %rdi, %rdx
    mov     S_Q_TAIL(%rdx), %rcx
    mov     S_Q_BYTES(%rdx), %r8
    mov     (CH_LEN - HB_HEADER)(%rdi,%rsi), %rax
    cmp     $NONE, %rcx
    jne     1f
    mov     %rsi, S_Q_HEAD(%rdx)
    jmp     2f
1:  mov     %rsi, (%rdi,%rcx)
2:  mov     %rsi, S_Q_TAIL(%rdx)
    add     %rax, %r8
    mov     %r8, S_Q_BYTES(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_stream_append

/*
 * libp2p_observed(addr*, quic*, encoded*) -> status 0.
 * The output holds the u64 length and 24 bytes of storage. The first length
 * bytes encode the IP and port, followed by /quic-v1 on QUIC.
 */
LOCAL_FUNCTION libp2p_observed
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r8
    mov     LIBP2P_ADDR_FAMILY(%rdi), %r9
    mov     LIBP2P_ADDR_PORT(%rdi), %r10
    mov     LIBP2P_ADDR_IP(%rdi), %rax
    mov     (LIBP2P_ADDR_IP + 8)(%rdi), %r11
    mov     %rdx, %rdi
    movq    $0, 8(%rdi)
    movq    $0, 16(%rdi)
    movq    $0, 24(%rdi)
    add     $8, %rdx
    cmp     $6, %r9
    je      1f
    movb    $4, (%rdx)
    movl    %eax, 1(%rdx)
    add     $5, %rdx
    jmp     2f
1:  movb    $41, (%rdx)
    mov     %rax, 1(%rdx)
    mov     %r11, 9(%rdx)
    add     $17, %rdx
2:  test    %r8, %r8
    jnz     3f
    movb    $6, (%rdx)
    inc     %rdx
    jmp     4f
3:  movb    $0x91, (%rdx)                   /* 273 as a varint */
    movb    $0x02, 1(%rdx)
    add     $2, %rdx
4:  mov     %r10, %rax
    mov     %eax, %ecx
    shr     $8, %ecx
    movb    %cl, (%rdx)
    movb    %al, 1(%rdx)
    add     $2, %rdx
    test    %r8, %r8
    jz      5f
    movb    $0xcd, (%rdx)                   /* 461 (/quic-v1) as a varint */
    movb    $0x03, 1(%rdx)
    add     $2, %rdx
5:  sub     %rdi, %rdx
    sub     $8, %rdx
    mov     %rdx, (%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_observed

/*
 * libp2p_identify(stream): the Identify message on a stream the peer opened
 * with /ipfs/id/1.0.0, varint-length prefixed, then FIN: publicKey (1),
 * observedAddr (4), protocols (3): identify, gossipsub (/meshsub/1.3.0 and
 * /meshsub/1.2.0 too when they are on) and the application protocols, then
 * protocolVersion (5) and agentVersion (6) when the config has them.
 * rbx stream, rbp size, r12 key length, r13 observed length, X23 position,
 * X24 chunk, X25 protocol, X26 protocols left. Key at 32(%rsp), observed
 * at 80(%rsp).
 */
.macro EMIT_IDENTIFY
LOCAL_FUNCTION libp2p_identify
    ENTER   96, 80
    mov     %rdi, %rbx
    mov     ST_PUBLIC_LEN(%r15), %rax
    lea     80(%rsp), %rdi
    mov     %rax, (%rdi)
    movq    $(0), 8(%rdi)
    lea     ST_PUBLIC_KEY(%r15), %rsi
    lea     32(%rsp), %rdx
    call    libp2p_key_proto
    mov     32(%rsp), %r12
    mov     %rbx, %rdi
    STREAM_CONNECTION 176
    mov     C_FLAGS(%rax), %rdx
    and     $CF_QUIC, %edx
    mov     %rdx, 112(%rsp)
    lea     C_ADDR(%rax), %rdi
    lea     112(%rsp), %rsi
    lea     80(%rsp), %rdx
    call    libp2p_observed
    mov     80(%rsp), %r13
    mov     $(1), %edi                        /* the size */
    mov     %r12, %rsi
    /* Reuse the varint scratch and X23 before encoding the payload. */
    PB_SIZE_CALL 112, X23, 0, 9f
    mov     %rax, %rbp
    mov     $(4), %edi
    mov     %r13, %rsi
    PB_SIZE_CALL 112, X23, 0, 9f
    add     %rax, %rbp
    mov     $(3), %edi
    mov     $(14), %esi
    PB_SIZE_CALL 112, X23, 0, 9f
    lea     (%rbp,%rax,2), %rbp             /* identify and gossipsub: 14 bytes each */
    mov     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(%r15), %rcx    /* and /meshsub/1.2.0 */
    add     (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(%r15), %rcx    /* and /meshsub/1.3.0 */
    imul    %rcx, %rax
    add     %rax, %rbp
    TABLE   %rax, ST_PROTO_OFF
    mov     %rax, X25(%rsp)
    mov     ST_PROTO_COUNT(%r15), %rax
    mov     %rax, X26(%rsp)
1:  cmpq    $(0), X26(%rsp)
    je      2f
    mov     $(3), %edi
    mov     X25(%rsp), %rax
    mov     LIBP2P_PROTO_LEN(%rax), %rsi
    PB_SIZE_CALL 112, X23, 0, 9f
    add     %rax, %rbp
    addq    $LIBP2P_PROTO_SIZE, X25(%rsp)
    decq    X26(%rsp)
    jmp     1b
2:  mov     (ST_CONFIG + LIBP2P_CFG_PV_LEN)(%r15), %rsi
    test    %rsi, %rsi
    jz      3f
    mov     $(5), %edi
    PB_SIZE_CALL 112, X23, 0, 9f
    add     %rax, %rbp
3:  mov     (ST_CONFIG + LIBP2P_CFG_AGENT_LEN)(%r15), %rsi
    test    %rsi, %rsi
    jz      4f
    mov     $(6), %edi
    PB_SIZE_CALL 112, X23, 0, 9f
    add     %rax, %rbp
4:  mov     %rbp, %rdi
    mov     %rdi, 112(%rsp)
    lea     112(%rsp), %rdi
    lea     120(%rsp), %rsi
    call    libp2p_varint_len
    mov     120(%rsp), %rax
    lea     (%rax,%rbp), %rdi
    mov     %rdi, 120(%rsp)
    mov     %r15, %rdi
    lea     112(%rsp), %rsi
    call    libp2p_gs_alloc
    mov     112(%rsp), %rdx
    test    %rdx, %rdx
    jz      9f
    lea     (CH_DATA - HB_HEADER)(%r15,%rdx), %rax
    mov     %rdx, X24(%rsp)
    mov     %rax, %rdi
    mov     %rbp, %rsi
    VARINT_PUT 128
    mov     %rax, %rdi
    mov     $(1), %esi
    lea     40(%rsp), %rdx
    mov     %r12, %rcx
    PB_BYTES_CALL 112
    mov     %rax, %rdi
    mov     $(4), %esi
    lea     88(%rsp), %rdx
    mov     %r13, %rcx
    PB_BYTES_CALL 112
    mov     %rax, %rdi
    mov     $(3), %esi
    lea     436b(%rip), %rdx
    mov     $(14), %ecx
    PB_BYTES_CALL 112
    mov     %rax, %rdi
    cmpq    $(0), (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V13)(%r15)
    je      40f
    mov     $(3), %esi
    lea     .Llibp2p_ms_meshsub_v13(%rip), %rdx
    mov     $(14), %ecx
    PB_BYTES_CALL 112
    mov     %rax, %rdi
40: cmpq    $(0), (ST_CONFIG + LIBP2P_CFG_GOSSIPSUB_V12)(%r15)
    je      41f
    mov     $(3), %esi
    lea     .Llibp2p_ms_meshsub_v12(%rip), %rdx
    mov     $(14), %ecx
    PB_BYTES_CALL 112
    mov     %rax, %rdi
41: mov     $(3), %esi
    lea     435b(%rip), %rdx
    mov     $(14), %ecx
    PB_BYTES_CALL 112
    mov     %rax, X23(%rsp)
    TABLE   %rax, ST_PROTO_OFF
    mov     %rax, X25(%rsp)
    mov     ST_PROTO_COUNT(%r15), %rax
    mov     %rax, X26(%rsp)
5:  cmpq    $(0), X26(%rsp)
    je      6f
    mov     X23(%rsp), %rdi
    mov     $(3), %esi
    mov     X25(%rsp), %rax
    lea     LIBP2P_PROTO_BYTES(%rax), %rdx
    mov     LIBP2P_PROTO_LEN(%rax), %rcx
    PB_BYTES_CALL 112
    mov     %rax, X23(%rsp)
    addq    $LIBP2P_PROTO_SIZE, X25(%rsp)
    decq    X26(%rsp)
    jmp     5b
6:  mov     (ST_CONFIG + LIBP2P_CFG_PV_LEN)(%r15), %rcx
    test    %rcx, %rcx
    jz      7f
    mov     X23(%rsp), %rdi
    mov     $(5), %esi
    lea     (ST_CONFIG + LIBP2P_CFG_PV)(%r15), %rdx
    PB_BYTES_CALL 112
    mov     %rax, X23(%rsp)
7:  mov     (ST_CONFIG + LIBP2P_CFG_AGENT_LEN)(%r15), %rcx
    test    %rcx, %rcx
    jz      8f
    mov     X23(%rsp), %rdi
    mov     $(6), %esi
    lea     (ST_CONFIG + LIBP2P_CFG_AGENT)(%r15), %rdx
    PB_BYTES_CALL 112
8:  mov     %rbx, %rax
    sub     %r15, %rax
    mov     X24(%rsp), %rcx
    mov     %rax, 32(%rsp)
    mov     %rcx, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_stream_append
9:  orq     $SF_FIN, S_FLAGS(%rbx)          /* then FIN */
    LEAVE   96, 80
END_FUNCTION libp2p_identify
.endm
.p2align 4
/*
 * libp2p_stream_open(state, request, out) reserves the next outbound ID,
 * allocates a local stream and queues the multistream header and proposal.
 * Request words are connection offset, target, tag, proposal block and count.
 * The result is a state-relative stream offset, zero on resource exhaustion.
 * This operation consumes the proposal block even on exhaustion.
 */
.macro EMIT_STREAM_OPEN
LOCAL_FUNCTION libp2p_stream_open
    sub     $(232), %rsp
    UNWIND_ALLOC 232
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     0(%rsi), %rcx
    mov     %rcx, 64(%rsp)
    add     %rdi, %rcx
    mov     C_FLAGS(%rcx), %r8
    mov     $(0), %r9
    test    $CF_QUIC, %r8
    jnz     2f
    mov     C_MX_NEXT_ID(%rcx), %r9
    mov     $(1), %r10
    test    $CF_YAMUX, %r8
    jz      1f
    mov     $(2), %r10
1:
    add     %r9, %r10
    mov     %r10, C_MX_NEXT_ID(%rcx)
2:
    mov     %r9, 72(%rsp)
    mov     $(1), %r8
    mov     %r8, 80(%rsp)
    lea     64(%rsp), %rsi
    lea     88(%rsp), %rdx
    call    libp2p_stream_new
    mov     88(%rsp), %rcx
    test    %rcx, %rcx
    jz      8f
    mov     32(%rsp), %rdi
    mov     40(%rsp), %r8
    mov     %rcx, 64(%rsp)
    add     %rdi, %rcx
    mov     $(3), %r9
    mov     %r9, S_FLAGS(%rcx)
    mov     8(%r8), %r9
    mov     %r9, S_TARGET(%rcx)
    mov     16(%r8), %r9
    mov     %r9, S_TAG(%rcx)
    mov     24(%r8), %r9
    mov     %r9, S_PROPOSALS(%rcx)
    mov     32(%r8), %r9
    mov     %r9, S_PROP_COUNT(%rcx)
    mov     $(MS_HEADER_LEN), %r9
    mov     %r9, 72(%rsp)
    lea     64(%rsp), %rsi
    lea     430b(%rip), %rdx
    call    libp2p_stream_ms_out
    test    %rax, %rax
    jnz     7f
    mov     32(%rsp), %rdi
    lea     64(%rsp), %rsi
    call    libp2p_stream_propose
    test    %rax, %rax
    jnz     7f
    mov     64(%rsp), %rcx
    jmp     9f
7:
    /* A negotiating stream is still the head and has no RPC or gossip link. */
    mov     32(%rsp), %rdi
    mov     64(%rsp), %rcx
    add     %rdi, %rcx
    mov     40(%rsp), %r8
    mov     0(%r8), %r8
    mov     %r8, 96(%rsp)
    mov     $(0), %r9
    mov     %r9, 72(%rsp)
    mov     %r9, 120(%rsp)
    mov     S_PROPOSALS(%rcx), %r9
    mov     %r9, 80(%rsp)
    lea     C_STREAM_HEAD(%r8), %r9
    mov     %r9, 104(%rsp)
    add     %rdi, %r8
    mov     C_STREAM_HEAD(%r8), %r9
    mov     %r9, 88(%rsp)
    mov     C_STREAMS(%r8), %r9
    mov     %r9, 176(%rsp)
    mov     C_CURSOR(%r8), %r9
    mov     %r9, 184(%rsp)
    mov     C_MX_STREAM(%r8), %r9
    mov     %r9, 192(%rsp)
    mov     S_FLAGS(%rcx), %r9
    mov     %r9, 128(%rsp)
    mov     S_Q_TAIL(%rcx), %r9
    mov     %r9, 136(%rsp)
    mov     S_Q_BYTES(%rcx), %r9
    mov     %r9, 144(%rsp)
    mov     S_GEN(%rcx), %r9
    shl     $(32), %r9
    shr     $(32), %r9
    mov     %r9, 152(%rsp)
    mov     S_NEXT(%rcx), %r9
    mov     %r9, 160(%rsp)
    mov     $(-1), %r10
    mov     %r10, 168(%rsp)
    mov     $(0), %r11
    cmp     %r10, %r9
    je      71f
    mov     ST_STREAM_OFF(%rdi), %r11
    mov     $(S_SIZE), %r10
    imul    %r10, %r9
    add     %r9, %r11
    add     $S_PREV, %r11
71:
    mov     %r11, 112(%rsp)
    lea     64(%rsp), %rsi
    call    libp2p_stream_free
    jmp     81f
8:
    mov     32(%rsp), %rdi
    mov     40(%rsp), %rsi
    add     $(24), %rsi
    call    libp2p_heap_free
81:
    mov     $(0), %rcx
9:
    mov     48(%rsp), %rdx
    mov     %rcx, 0(%rdx)
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(232), %rsp
    UNWIND_FREE 232
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_stream_open
.endm
.p2align 4
.space 320
.p2align 4
.space 816
