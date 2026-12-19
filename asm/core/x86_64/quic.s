/*
 * QUIC of the x86-64 core: the glue between libp2p and asm-quic. asm-quic does
 * QUIC v1 and TLS 1.3 with the libp2p certificate, and gives connections and
 * streams; multistream-select, identify and gossipsub run on those streams
 * as they run on yamux. Included by libp2p.s.
 *
 * The state holds the asm-quic state, a list of events for it and the list
 * of actions its last quic_step gave. Each step hands the actions on while
 * the action room lasts, writes events from the connections and streams,
 * and runs quic_step again until nothing is left to do or due.
 */

.include "qack.inc"

/* ---------------------------------------------------------------- Setup */

/* libp2p_quic_config(config, dst) -> status.
 * Assign every word, including the seed and key-update defaults.
 * One extra write fits while asm-quic still holds a full window. */
LOCAL_FUNCTION libp2p_quic_config
    UNWIND_END_PROLOGUE
    movq    $QUIC_CFG_SIZE, QUIC_CFG_SIZE_FIELD(%rsi)
    movq    $QUIC_VERSION, QUIC_CFG_VERSION(%rsi)
    mov     LIBP2P_CFG_KEY_TYPE(%rdi), %rax
    movq    %rax, QUIC_CFG_KEY_TYPE(%rsi)
    mov     (LIBP2P_CFG_PRIVATE_KEY + 0)(%rdi), %rax
    movq    %rax, (QUIC_CFG_KEY + 0)(%rsi)
    mov     (LIBP2P_CFG_PRIVATE_KEY + 8)(%rdi), %rax
    movq    %rax, (QUIC_CFG_KEY + 8)(%rsi)
    mov     (LIBP2P_CFG_PRIVATE_KEY + 16)(%rdi), %rax
    movq    %rax, (QUIC_CFG_KEY + 16)(%rsi)
    mov     (LIBP2P_CFG_PRIVATE_KEY + 24)(%rdi), %rax
    movq    %rax, (QUIC_CFG_KEY + 24)(%rsi)
    mov     LIBP2P_CFG_MAX_CONNECTIONS(%rdi), %rax
    movq    %rax, QUIC_CFG_CONNS(%rsi)
    mov     LIBP2P_CFG_MAX_STREAMS(%rdi), %rax
    movq    %rax, QUIC_CFG_STREAMS(%rsi)
    mov     LIBP2P_CFG_QUIC_HEAP(%rdi), %rax
    movq    %rax, QUIC_CFG_HEAP(%rsi)
    mov     LIBP2P_CFG_QUIC_IDLE_MS(%rdi), %rax
    movq    %rax, QUIC_CFG_IDLE(%rsi)
    mov     LIBP2P_CFG_HANDSHAKE_MS(%rdi), %rax
    movq    %rax, QUIC_CFG_HANDSHAKE(%rsi)
    mov     LIBP2P_CFG_QUIC_KEEP_ALIVE_MS(%rdi), %rax
    movq    %rax, QUIC_CFG_KEEP_ALIVE(%rsi)
    mov     LIBP2P_CFG_QUIC_MAX_DATA(%rdi), %rax
    movq    %rax, QUIC_CFG_MAX_DATA(%rsi)
    mov     LIBP2P_CFG_QUIC_STREAM_DATA(%rdi), %rax
    movq    %rax, QUIC_CFG_STREAM_DATA(%rsi)
    mov     LIBP2P_CFG_QUIC_MAX_STREAMS(%rdi), %rax
    movq    %rax, QUIC_CFG_MAX_STREAMS(%rsi)
    mov     LIBP2P_CFG_QUIC_WINDOW(%rdi), %rax
    add     $LIBP2P_QUIC_WRITE, %rax
    movq    %rax, QUIC_CFG_STREAM_QUEUE(%rsi)
    mov     LIBP2P_CFG_QUIC(%rdi), %rax
    shr     $1, %rax
    and     $1, %rax
    movq    %rax, QUIC_CFG_FLAGS(%rsi)
    mov     LIBP2P_CFG_QUIC_SENT(%rdi), %rax
    movq    %rax, QUIC_CFG_SENT(%rsi)
    movq    $0, (QUIC_CFG_SEED + 0)(%rsi)
    movq    $0, (QUIC_CFG_SEED + 8)(%rsi)
    movq    $0, (QUIC_CFG_SEED + 16)(%rsi)
    movq    $0, (QUIC_CFG_SEED + 24)(%rsi)
    movq    $0, QUIC_CFG_KEY_UPDATE(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_quic_config
.p2align 4
.space 176

/* libp2p_peer_id_proto(key, id) -> status.
 * The public key is a 152-byte ByteList with payload at 24. The result
 * holds six leading zero bytes, a two-byte multihash prefix and a
 * 48-byte field. Only the declared body bytes are part of the peer ID. */
LOCAL_FUNCTION libp2p_peer_id_proto
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_COUNT(%rdi), %rax
    cmp     $42, %rax
    ja      1f
    shl     $56, %rax
    mov     %rax, (%rsi)
    mov     24(%rdi), %rax
    mov     %rax, 8(%rsi)
    mov     32(%rdi), %rax
    mov     %rax, 16(%rsi)
    mov     40(%rdi), %rax
    mov     %rax, 24(%rsi)
    mov     48(%rdi), %rax
    mov     %rax, 32(%rsi)
    mov     56(%rdi), %rax
    mov     %rax, 40(%rsi)
    mov     64(%rdi), %rax
    mov     %rax, 48(%rsi)
    xor     %eax, %eax
    jmp     2f
1:  movabs  $0x2012000000000000, %rax
    mov     %rax, (%rsi)
    add     $8, %rsi
    CALL_GLOBAL crypto_sha256
2:
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_peer_id_proto
.p2align 4
.space 704

/* ---------------------------------------------------------------- Events for asm-quic */

/* libp2p_qroom(events, room): write the remaining ByteList capacity. */
LOCAL_FUNCTION libp2p_qroom
    UNWIND_END_PROLOGUE
    xor     %ecx, %ecx
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    sub     LIBP2P_BL_OFFSET(%rdi), %rax
    cmovb   %rcx, %rax
    sub     LIBP2P_BL_COUNT(%rdi), %rax
    cmovb   %rcx, %rax
    mov     %rax, (%rsi)
    mov     %rcx, %rax
    ret
END_FUNCTION libp2p_qroom

/* libp2p_qevent(events, request, offset): reserve an aligned event or return 1.
 * request contains kind and size. A successful offset is relative to events.
 */
LOCAL_FUNCTION libp2p_qevent
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r10
    mov     8(%rsi), %rsi
    mov     LIBP2P_BL_SIZE(%rdi), %rcx
    mov     LIBP2P_BL_COUNT(%rdi), %r8
    sub     $LIBP2P_BL_FIXED, %rcx
    sub     %r8, %rcx
    cmp     %rsi, %rcx
    jb      8f
    lea     LIBP2P_BL_FIXED(%r8), %r9
    lea     (%rdi,%r9), %rax
    add     %rsi, %r8
    mov     %r8, LIBP2P_BL_COUNT(%rdi)
    movq    $0, -8(%rax,%rsi)
    mov     %rsi, QUIC_EV_SIZE(%rax)
    mov     %r10, QUIC_EV_KIND(%rax)
    mov     %r9, (%rdx)
    xor     %eax, %eax
    ret
8:  mov     $1, %eax
    ret
END_FUNCTION libp2p_qevent

/* Reserve through the explicit interface and reconstruct a caller-local pointer. */
.macro QEVENT slot
    mov     %rdi, \slot(%rsp)
    mov     %rsi, (\slot + 8)(%rsp)
    TABLE   %rdi, ST_QEV_OFF
    lea     \slot(%rsp), %rsi
    lea     (\slot + 16)(%rsp), %rdx
    call    libp2p_qevent
    test    %rax, %rax
    jnz     6191f
    TABLE   %rax, ST_QEV_OFF
    add     (\slot + 16)(%rsp), %rax
    jmp     6192f
6191:
    xor     %eax, %eax
6192:
.endm

/* Append an asm-quic CLOSE with code zero to the supplied ByteList.
 * The connection handle is an aligned u64 input. Status 1 means no room.
 */
LOCAL_FUNCTION libp2p_qclose
    sub     $40, %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     %rdi, 24(%rsp)
    mov     %rcx, 32(%rsp)
    movq    $QUIC_EVENT_CLOSE, (%rsp)
    movq    $QUIC_EV_CLOSE_SIZE, 8(%rsp)
    mov     %rsp, %rsi
    lea     16(%rsp), %rdx
    call    libp2p_qevent
    test    %rax, %rax
    jnz     9f
    mov     16(%rsp), %rdx
    mov     24(%rsp), %rcx
    mov     32(%rsp), %r8
    mov     %r8, QUIC_EV_CONN(%rcx,%rdx)
9:  UNWIND_BEGIN_EPILOGUE
    add     $40, %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qclose

/* libp2p_qreset(events, streamIn) -> status.
 * Append an asm-quic STREAM_RESET with application code zero, or return 1.
 * QEvent initializes the final word (QUIC_EV_CODE) of this 32-byte record.
 */
LOCAL_FUNCTION libp2p_qreset
    sub     $72, %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     %rdi, 56(%rsp)
    mov     %rsi, 64(%rsp)
    movq    $QUIC_EVENT_STREAM_RESET, 32(%rsp)
    movq    $QUIC_EV_RESET_SIZE, 40(%rsp)
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_qevent
    test    %rax, %rax
    jnz     9f
    mov     56(%rsp), %rcx
    add     48(%rsp), %rcx
    mov     64(%rsp), %rdx
    mov     %rdx, QUIC_EV_STREAM(%rcx)
9:  UNWIND_BEGIN_EPILOGUE
    add     $72, %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_qreset

/*
 * libp2p_qev_drop(events, accepted): remove the accepted prefix and move
 * the remaining encoded events to the front of the existing byte part.
 */
LOCAL_FUNCTION libp2p_qev_drop
    sub     $72, %rsp
    mov     (%rsi), %rsi
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    xor     %ecx, %ecx
1:  test    %rsi, %rsi
    jz      2f
    cmp     %rdx, %rcx
    jae     2f
    add     LIBP2P_BL_FIXED(%rdi,%rcx), %rcx
    dec     %rsi
    jmp     1b
2:  sub     %rcx, %rdx
    mov     %rdx, LIBP2P_BL_COUNT(%rdi)
    add     $LIBP2P_BL_FIXED, %rcx
    movq    $1, 0(%rsp)
    movq    $0, 8(%rsp)
    movq    $(LIBP2P_BL_FIXED + LIBP2P_QUIC_EVENTS), 16(%rsp)
    mov     %rcx, 24(%rsp)
    movq    $LIBP2P_BL_FIXED, 32(%rsp)
    mov     %rdx, 40(%rsp)
    mov     %rdi, %rdx
    mov     %rsp, %rdi
    lea     48(%rsp), %rsi
    call    libp2p_copy
    add     $72, %rsp
    ret
END_FUNCTION libp2p_qev_drop

/*
 * libp2p_on_datagram(events, event) -> status: a UDP datagram: it joins the event list for
 * asm-quic as a DATAGRAM event of the same fields.
 */
LOCAL_FUNCTION libp2p_on_datagram
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     (%rsi), %rcx
    mov     $QUIC_EVENT_DATAGRAM, %r9d
    add     %rdx, %r8
    sub     %r8, %rax
    cmp     %rcx, %rax
    jb      8f
    add     %rdi, %r8
    add     %rcx, %rdx
    mov     %rdx, LIBP2P_BL_COUNT(%rdi)
    mov     %rcx, QUIC_EV_SIZE(%r8)
    mov     %r9, QUIC_EV_KIND(%r8)
    mov     $16, %eax
1:  cmp     %rcx, %rax
    je      2f
    mov     (%rsi,%rax), %r9
    mov     %r9, (%r8,%rax)
    add     $8, %rax
    jmp     1b
2:  xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_on_datagram

/* ---------------------------------------------------------------- Handles of asm-quic */

/* libp2p_qconn_of(state, handle, result): store the live QUIC slot offset or zero. */
LOCAL_FUNCTION libp2p_qconn_of
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     %esi, %r8d
    mov     ST_CONN_COUNT(%rdi), %r9
    cmp     %r9, %r8
    jae     8f
    mov     ST_QCMAP_OFF(%rdi), %rcx
    add     %rdi, %rcx
    mov     (%rcx,%r8,4), %eax
    cmp     %r9, %rax
    jae     8f
    imul    $C_SIZE, %rax, %rax
    add     ST_CONN_OFF(%rdi), %rax
    lea     (%rdi,%rax), %r10
    cmpl    $0, C_PHASE(%r10)
    je      8f
    testq   $CF_QUIC, C_FLAGS(%r10)
    jz      8f
    cmp     C_QUIC(%r10), %rsi
    je      9f
8:  xor     %eax, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_qconn_of

/*
 * libp2p_qconn_bind(state, binding) -> 0. The input holds the full handle
 * and the state-relative offset of a connection slot.
 * For an initialized slot, delta = index * 1680. After shifting by four,
 * multiplication by the inverse of 105 modulo 2^32 yields the u32 index.
 */
LOCAL_FUNCTION libp2p_qconn_bind
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     8(%rsi), %rax
    mov     %rcx, C_QUIC(%rdi,%rax)
    mov     %ecx, %ecx
    cmp     ST_CONN_COUNT(%rdi), %rcx
    jae     9f
    sub     ST_CONN_OFF(%rdi), %rax
    shr     $4, %rax
    imul    $0xd8fd8fd9, %eax, %eax
    mov     ST_QCMAP_OFF(%rdi), %rdx
    add     %rdi, %rdx
    movl    %eax, (%rdx,%rcx,4)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_qconn_bind

/* libp2p_qstream_of(state, handle, offset): write the live stream offset or zero. */
LOCAL_FUNCTION libp2p_qstream_of
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r8
    mov     %r8d, %ecx
    mov     ST_STREAM_COUNT(%rdi), %r9
    cmp     %r9, %rcx
    jae     8f
    mov     ST_QMAP_OFF(%rdi), %rsi
    add     %rdi, %rsi
    movl    (%rsi,%rcx,4), %eax
    cmp     %r9, %rax
    jae     8f
    imul    $S_SIZE, %rax, %rax
    add     ST_STREAM_OFF(%rdi), %rax
    cmpl    $0, S_USED(%rdi,%rax)
    je      8f
    cmp     S_ID(%rdi,%rax), %r8
    je      9f
8:  xor     %eax, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_qstream_of

/* libp2p_qstream_bind(state, input): store the full handle and, if in range, the stream index.
 * Stream strides are 16 * 23 bytes. After shifting out the factor of 16,
 * multiply by the inverse of 23 modulo 2^32 to get the 32-bit index. */
LOCAL_FUNCTION libp2p_qstream_bind
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     8(%rsi), %rax
    mov     %rcx, S_ID(%rdi,%rax)
    mov     %ecx, %ecx
    cmp     ST_STREAM_COUNT(%rdi), %rcx
    jae     9f
    sub     ST_STREAM_OFF(%rdi), %rax
    shr     $4, %rax
    imul    $0xe9bd37a7, %eax, %eax
    mov     ST_QMAP_OFF(%rdi), %rdx
    add     %rdi, %rdx
    movl    %eax, (%rdx,%rcx,4)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_qstream_bind

/* libp2p_qreason(input, output): maps the pointed-to QUIC error word. */
LOCAL_FUNCTION libp2p_qreason
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdi
    mov     $LIBP2P_REASON_HANDSHAKE, %eax
    mov     $LIBP2P_REASON_PEER_ID, %edx
    cmp     $QUIC_ERR_PEER_ID, %rdi
    cmove   %rdx, %rax
    mov     $LIBP2P_REASON_LIMIT, %edx
    cmp     $QUIC_ERR_LIMIT, %rdi
    cmove   %rdx, %rax
    mov     $LIBP2P_REASON_CONNECT, %edx
    cmp     $QUIC_ERR_HANDSHAKE_TIMEOUT, %rdi
    cmove   %rdx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_qreason

/* ---------------------------------------------------------------- Actions of asm-quic */

/*
 * libp2p_quic_need(action, room_out) -> status 0. Writes the room an action
 * may need: its size for SEND, 64 + 16 for each byte of STREAM_DATA, 16384
 * for CONNECTED, DIAL_FAILED and CLOSED, 0 for WAKEUP, else 1024. A leaf.
 */
LOCAL_FUNCTION libp2p_quic_need
    UNWIND_END_PROLOGUE
    mov     QUIC_ACT_KIND(%rdi), %rcx
    cmp     $QUIC_ACTION_SEND, %rcx
    jne     1f
    mov     QUIC_ACT_SIZE(%rdi), %rax
    jmp     5f
1:  cmp     $QUIC_ACTION_STREAM_DATA, %rcx
    jne     2f
    mov     QUIC_ACT_S_COUNT(%rdi), %rax
    shl     $4, %rax
    add     $64, %rax
    jmp     5f
2:  cmp     $QUIC_ACTION_WAKEUP, %rcx
    jne     3f
    xor     %eax, %eax
    jmp     5f
3:  cmp     $QUIC_ACTION_CONNECTED, %rcx
    je      4f
    cmp     $QUIC_ACTION_DIAL_FAILED, %rcx
    je      4f
    cmp     $QUIC_ACTION_CLOSED, %rcx
    je      4f
    mov     $1024, %eax
    jmp     5f
4:  mov     $16384, %eax
5:  mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_quic_need

/*
 * libp2p_quic_actions() -> 1 when every action of the last quic_step is
 * handled, 0 when the action room ran out first (the next step is then due
 * now, and starts with the rest).
 * rbx the action list, rbp bytes handled, r12 action, r13 room it needs.
 */
LOCAL_FUNCTION libp2p_quic_actions
    ENTER   16
    mov     ST_QACT_OFF(%r15), %rbx
    add     %r15, %rbx
    mov     ST_QACT_DONE(%r15), %rbp
1:  cmp     LIBP2P_BL_COUNT(%rbx), %rbp
    jae     7f
    mov     LIBP2P_BL_OFFSET(%rbx), %r12
    add     %rbx, %r12
    add     %rbp, %r12
    mov     %r12, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_quic_need
    mov     32(%rsp), %r13
    ACTION_ROOM 32
    cmp     %r13, %rax
    jb      8f
    mov     %r12, %rdi
    call    libp2p_quic_action
    add     QUIC_ACT_SIZE(%r12), %rbp
    mov     %rbp, ST_QACT_DONE(%r15)
    jmp     1b
7:  movq    $0, LIBP2P_BL_COUNT(%rbx)
    movq    $0, ST_QACT_DONE(%r15)
    mov     $1, %eax
    jmp     9f
8:  WAKE_AT_FIELD %r14, SC_NOW
    xor     %eax, %eax
9:  LEAVE   16
END_FUNCTION libp2p_quic_actions

/* libp2p_quic_action(action): one action of asm-quic: a direct call for each kind. */
.macro EMIT_QUIC_ACTION
LOCAL_FUNCTION libp2p_quic_action
    ENTER   224
    mov     QUIC_ACT_KIND(%rdi), %rax
    cmp     $QUIC_ACTION_SEND, %rax
    jne     1f
    mov     %rdi, %rsi
    mov     SC_ACTIONS(%r14), %rdi
    call    libp2p_q_send
    jmp     9f
1:  cmp     $QUIC_ACTION_WAKEUP, %rax
    jne     2f
    mov     QUIC_ACT_TIME(%rdi), %rax
    mov     %rax, ST_QUIC_WAKE(%r15)
    jmp     9f
2:  cmp     $QUIC_ACTION_CONNECTED, %rax
    jne     3f
    call    libp2p_q_connected
    jmp     9f
3:  cmp     $QUIC_ACTION_DIAL_FAILED, %rax
    jne     4f
    /* Copy the tag and reason out of the state-owned QUIC action. */
    mov     QUIC_ACT_TAG(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     QUIC_ACT_REASON(%rdi), %rax
    mov     %rax, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_q_dial_failed
    jmp     9f
4:  cmp     $QUIC_ACTION_CLOSED, %rax
    jne     5f
    /* Copy the handle out of the state-owned QUIC action. */
    mov     QUIC_ACT_CONN(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_q_closed
    jmp     9f
5:  cmp     $QUIC_ACTION_STREAM_OPENED, %rax
    jne     6f
    /* The incoming record lies inside state. Borrow a private copy. */
    mov     0(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     8(%rdi), %rax
    mov     %rax, 40(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, 48(%rsp)
    mov     24(%rdi), %rax
    mov     %rax, 56(%rsp)
    mov     32(%rdi), %rax
    mov     %rax, 64(%rsp)
    lea     32(%rsp), %rdi
    mov     %r15, %rsi
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_q_opened
    jmp     9f
6:  cmp     $QUIC_ACTION_STREAM_DATA, %rax
    jne     7f
    call    libp2p_q_data
    jmp     9f
7:  cmp     $QUIC_ACTION_STREAM_FIN, %rax
    jne     8f
    /* The incoming record lies inside state. Borrow a private copy. */
    mov     0(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     8(%rdi), %rax
    mov     %rax, 40(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, 48(%rsp)
    lea     32(%rsp), %rdx
    mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rsi
    call    libp2p_q_fin
    jmp     9f
8:  cmp     $QUIC_ACTION_STREAM_RESET, %rax
    jne     10f
    lea     32(%rsp), %rsi
    mov     QUIC_ACT_STREAM(%rdi), %rax
    mov     %rax, 176(%rsi)
    mov     %eax, %ecx
    mov     %rcx, 184(%rsi)
    mov     ST_STREAM_COUNT(%r15), %r8
    cmp     %r8, %rcx
    jae     85f
    mov     ST_QMAP_OFF(%r15), %rax
    add     %r15, %rax
    mov     (%rax,%rcx,4), %ecx
    mov     %rcx, 192(%rsi)
    cmp     %r8, %rcx
    jae     85f
    imul    $S_SIZE, %rcx, %rdi
    add     ST_STREAM_OFF(%r15), %rdi
    add     %r15, %rdi
    mov     S_USED(%rdi), %eax
    mov     %rax, 200(%rsi)
    test    %rax, %rax
    jz      85f
    mov     S_ID(%rdi), %rax
    mov     %rax, 208(%rsi)
    PACK_KILL
85: mov     %r15, %rdi
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_q_reset
    jmp     9f
10: cmp     $QUIC_ACTION_STREAM_ACKED, %rax
    jne     9f
    mov     QUIC_ACT_STREAM(%rdi), %rax
    mov     QUIC_ACT_S_COUNT(%rdi), %rcx
    mov     %rax, 32(%rsp)
    mov     %rcx, 40(%rsp)
    lea     32(%rsp), %rdi
    mov     %r15, %rsi
    call    libp2p_q_acked
9:  LEAVE   224
END_FUNCTION libp2p_quic_action
.endm
.p2align 4
.space 112

/* libp2p_q_send(actions, action) -> status: an asm-quic SEND becomes a SEND_DATAGRAM action of the same fields. */
LOCAL_FUNCTION libp2p_q_send
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     (%rsi), %rcx
    mov     $LIBP2P_ACTION_SEND_DATAGRAM, %r9d
    add     %rdx, %r8
    sub     %r8, %rax
    cmp     %rcx, %rax
    jb      8f
    add     %rdi, %r8
    add     %rcx, %rdx
    mov     %rdx, LIBP2P_BL_COUNT(%rdi)
    mov     %rcx, LIBP2P_ACT_SIZE(%r8)
    mov     %r9, LIBP2P_ACT_KIND(%r8)
    mov     $16, %eax
1:  cmp     %rcx, %rax
    je      2f
    mov     (%rsi,%rax), %r9
    mov     %r9, (%r8,%rax)
    add     $8, %rax
    jmp     1b
2:  xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_q_send

/*
 * libp2p_q_connected(action): a QUIC connection is up: our dial (the tag is
 * the connection handle) or a peer's (tag 0, a new slot). The peer ID comes
 * from the host key; then the connection is open and bound to its peer. A
 * connection nobody waits for, or with no slot, is closed.
 * rbx action, rbp conn.
 */
LOCAL_FUNCTION libp2p_q_connected
    ENTER   208
    mov     %rdi, %rbx
    mov     QUIC_ACT_TAG(%rbx), %rdi
    test    %rdi, %rdi
    jz      1f
    CONN_LOOKUP 40
    mov     %rax, %rbp
    test    %rbp, %rbp
    jz      8f
    testq   $CF_QUIC, C_FLAGS(%rbp)
    jz      8f
    cmpl    $PH_DIALING, C_PHASE(%rbp)
    jne     8f
    jmp     2f
1:  mov     $CF_QUIC, %edi                        /* a peer's: QUIC, inbound */
    CONN_NEW
    mov     %rax, %rbp
    test    %rbp, %rbp
    jz      8f
    lea     C_ADDR(%rbp), %rdi
    lea     QUIC_ACT_C_ADDR(%rbx), %rsi
    mov     $LIBP2P_ADDR_SIZE, %edx
    COPY_PACKED 40
    mov     QUIC_ACT_C_SOCKET(%rbx), %rax
    mov     %rax, C_QSOCK(%rbp)
2:  mov     QUIC_ACT_CONN(%rbx), %rax
    mov     %rbp, %rcx
    sub     %r15, %rcx
    mov     %rax, 40(%rsp)
    mov     %rcx, 48(%rsp)
    mov     %r15, %rdi
    lea     40(%rsp), %rsi
    call    libp2p_qconn_bind
    lea     32(%rsp), %rdi
    mov     QUIC_ACT_KEY_LEN(%rbx), %rdx
    BYTELIST %rdi, 0, 152, %rdx
    xor     %ecx, %ecx
    mov     %rcx, 24(%rdi)
    mov     %rcx, 32(%rdi)
    mov     %rcx, 40(%rdi)
    mov     %rcx, 48(%rdi)
    mov     %rcx, 56(%rdi)
    mov     %rcx, 64(%rdi)
    test    %rdx, %rdx
    je      4f
3:  mov     QUIC_ACT_KEY(%rbx,%rcx), %al
    mov     %al, 24(%rdi,%rcx)
    inc     %rcx
    cmp     %rdx, %rcx
    jb      3b
4:  lea     184(%rsp), %rsi
    call    libp2p_peer_id_proto
    movzbl  191(%rsp), %edx
    add     $2, %rdx
    mov     %rdx, C_RID_LEN(%rbp)
    xor     %ecx, %ecx
5:  mov     190(%rsp,%rcx), %al
    mov     %al, C_RID(%rbp,%rcx)
    inc     %rcx
    cmp     %rdx, %rcx
    jb      5b
    mov     %rbp, %rdi
    call    libp2p_conn_opened
    jmp     9f
8:  mov     QUIC_ACT_CONN(%rbx), %rdi
    mov     %rdi, 32(%rsp)
    TABLE   %rdi, ST_QEV_OFF
    lea     32(%rsp), %rsi
    call    libp2p_qclose
9:  LEAVE   208
END_FUNCTION libp2p_q_connected

/* libp2p_q_dial_failed(state, request, actions, now) -> status.
 * The input holds the connection tag and raw QUIC failure reason.
 * Only a dialing QUIC slot needs teardown and release. */
LOCAL_FUNCTION libp2p_q_dial_failed
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    mov     %rsi, 56(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_conn
    mov     48(%rsp), %r8
    cmp     $(0), %r8
    je      830f
    mov     16(%rsp), %rdi
    add     %rdi, %r8
    mov     8(%r8), %r10
    and     $(1024), %r10
    cmp     $(0), %r10
    je      830f
    mov     0(%r8), %r9
    shr     $(32), %r9
    cmp     $(1), %r9
    jne     830f
    mov     56(%rsp), %rdi
    add     $(8), %rdi
    lea     40(%rsp), %rsi
    call    libp2p_qreason
    mov     16(%rsp), %rdi
    lea     40(%rsp), %rsi
    mov     24(%rsp), %rdx
    mov     32(%rsp), %rcx
    call    libp2p_conn_teardown
    mov     16(%rsp), %rdi
    lea     48(%rsp), %rsi
    call    libp2p_conn_free

/* Return success, including a stale handle. */
830:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_dial_failed

.macro EMIT_Q_CLOSED
/* libp2p_q_closed(state, handle, actions, now) -> status.
 * The caller copies the handle from the QUIC action into an input word.
 * A stale handle is harmless. A closing slot needs only its final release. */
LOCAL_FUNCTION libp2p_q_closed
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    lea     48(%rsp), %rdx
    call    libp2p_qconn_of
    mov     48(%rsp), %r8
    cmp     $(0), %r8
    je      831f
    mov     16(%rsp), %rdi
    add     %rdi, %r8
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
END_FUNCTION libp2p_q_closed
.endm
.p2align 4


/*
 * libp2p_q_opened(action, state, actions) -> status.
 * A local request carries the live stream handle as its tag. The successful
 * lookup already checked that handle, so the abort request reuses it.
 * The binding pair and the abort request share the stream offset at byte
 * eight of the pair. Peer opens obtain the same offset from stream_new.
 */
LOCAL_FUNCTION libp2p_q_opened
    sub     $(152), %rsp
    UNWIND_ALLOC 152
    UNWIND_END_PROLOGUE
    mov     %rdi, %rcx
    mov     %rsi, %rdi
    mov     %rcx, %rsi
    mov     %rdi, 32(%rsp)
    mov     %rsi, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     QUIC_ACT_STREAM(%rsi), %r8
    mov     %r8, 56(%rsp)
    mov     QUIC_ACT_S_TAG(%rsi), %rcx
    test    %rcx, %rcx
    jz      1f
    mov     %rcx, 72(%rsp)
    lea     72(%rsp), %rsi
    lea     64(%rsp), %rdx
    call    libp2p_stream
    mov     64(%rsp), %r8
    test    %r8, %r8
    jz      7f
    mov     32(%rsp), %rdi
    add     %rdi, %r8
    mov     S_ID(%r8), %rcx
    test    %rcx, %rcx
    jnz     7f
    mov     S_CONN(%r8), %r9
    mov     $(C_SIZE), %r10
    imul    %r10, %r9
    mov     ST_CONN_OFF(%rdi), %r8
    add     %r9, %r8
    add     %rdi, %r8
    mov     C_FLAGS(%r8), %r9
    and     $(CF_QUIC), %r9
    test    %r9, %r9
    jz      7f
    mov     C_QUIC(%r8), %r9
    mov     40(%rsp), %rsi
    mov     QUIC_ACT_S_CONN(%rsi), %r10
    cmp     %r10, %r9
    jne     7f
    mov     56(%rsp), %r8
    test    %r8, %r8
    jnz     8f
    mov     $(LIBP2P_REASON_LIMIT), %rcx
    mov     %rcx, 80(%rsp)
    lea     64(%rsp), %rsi
    mov     48(%rsp), %rdx
    call    libp2p_stream_abort
    jmp     9f
1:
    add     $(QUIC_ACT_S_CONN), %rsi
    lea     88(%rsp), %rdx
    call    libp2p_qconn_of
    mov     88(%rsp), %r8
    test    %r8, %r8
    jz      7f
    mov     32(%rsp), %rdi
    add     %rdi, %r8
    mov     0(%r8), %r9
    shr     $(32), %r9
    cmp     $(PH_OPEN), %r9
    jne     7f
    mov     56(%rsp), %r8
    test    %r8, %r8
    jz      9f
    mov     %r8, 96(%rsp)
    mov     $(0), %rcx
    mov     %rcx, 104(%rsp)
    lea     88(%rsp), %rsi
    lea     64(%rsp), %rdx
    call    libp2p_stream_new
    mov     64(%rsp), %r8
    test    %r8, %r8
    jz      7f
    jmp     8f
7:
    mov     56(%rsp), %r8
    test    %r8, %r8
    jz      9f
    mov     32(%rsp), %rdi
    mov     ST_QEV_OFF(%rdi), %r8
    add     %r8, %rdi
    lea     56(%rsp), %rsi
    call    libp2p_qreset
    jmp     9f
8:
    mov     32(%rsp), %rdi
    lea     56(%rsp), %rsi
    call    libp2p_qstream_bind
9:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(152), %rsp
    UNWIND_FREE 152
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_opened
.p2align 4
.space 80

/* libp2p_q_data(action): bytes of an asm-quic stream go to its stream. */
LOCAL_FUNCTION libp2p_q_data
    ENTER   16
    mov     %rdi, %rbx
    mov     QUIC_ACT_STREAM(%rbx), %rdi
    mov     %rdi, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_qstream_of
    mov     40(%rsp), %rax
    test    %rax, %rax
    jz      9f
    add     %r15, %rax
    mov     %rax, %rdi
    lea     QUIC_ACT_S_DATA(%rbx), %rsi
    mov     QUIC_ACT_S_COUNT(%rbx), %rdx
    call    libp2p_stream_data
9:  LEAVE   16
END_FUNCTION libp2p_q_data

/* libp2p_q_fin(state, actions, action) -> status.
 * Match the complete QUIC stream id before using the mapped slot.
 * Keep the local generation and slot index together for the EOF record. */
.macro EMIT_Q_FIN
LOCAL_FUNCTION libp2p_q_fin
    UNWIND_END_PROLOGUE
    mov     QUIC_ACT_STREAM(%rdx), %rdx
    mov     %edx, %ecx
    mov     ST_STREAM_COUNT(%rdi), %r9
    cmp     %r9, %rcx
    jae     5f
    mov     ST_QMAP_OFF(%rdi), %rax
    add     %rdi, %rax
    mov     (%rax,%rcx,4), %ecx
    cmp     %r9, %rcx
    jae     5f
    imul    $S_SIZE, %rcx, %r8
    add     ST_STREAM_OFF(%rdi), %r8
    add     %r8, %rdi
    mov     (%rdi), %r10
    mov     %r10, %rax
    shr     $(32), %rax
    jz      5f
    cmp     S_ID(%rdi), %rdx
    je      6f
5:  xor     %eax, %eax
    ret
6:  shl     $(32), %r10
    or      %rcx, %r10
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
    mov     %r10, %rdx
    mov     %rcx, LIBP2P_BL_COUNT(%rsi)
    movq    $LIBP2P_ACT_STREAM_SIZE, LIBP2P_ACT_SIZE(%r9)
    movq    $LIBP2P_ACTION_STREAM_EOF, LIBP2P_ACT_KIND(%r9)
    mov     %rdx, LIBP2P_ACT_STREAM(%r9)
8:  mov     %rax, S_FLAGS(%rdi)
9:  xor     %eax, %eax
    ret
7:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_q_fin
.endm
.p2align 4

/* libp2p_q_reset(state, request, actions) -> status.
 * Reject stale mappings before enqueueing a reset and releasing the slot. */
.macro EMIT_Q_RESET
LOCAL_FUNCTION libp2p_q_reset
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     ST_STREAM_COUNT(%rdi), %r8
    mov     184(%rsi), %r9
    cmp     %r8, %r9
    jae     9f
    mov     192(%rsi), %r9
    cmp     %r8, %r9
    jae     9f
    mov     200(%rsi), %r9
    test    %r9, %r9
    jz      9f
    mov     208(%rsi), %r9
    mov     176(%rsi), %r10
    cmp     %r10, %r9
    jne     9f
    mov     ST_QEV_OFF(%rdi), %r9
    add     %rdi, %r9
    mov     (%r9), %r11
    mov     LIBP2P_BL_COUNT(%r9), %rcx
    sub     %rcx, %r11
    cmp     $(LIBP2P_BL_FIXED + QUIC_EV_RESET_SIZE), %r11
    jb      8f
    mov     %r9, %r8
    add     %rcx, %r8
    add     $LIBP2P_BL_FIXED, %r8
    add     $QUIC_EV_RESET_SIZE, %rcx
    mov     %rcx, LIBP2P_BL_COUNT(%r9)
    mov     $QUIC_EV_RESET_SIZE, %eax
    mov     %rax, QUIC_EV_SIZE(%r8)
    mov     $QUIC_EVENT_STREAM_RESET, %eax
    mov     %rax, QUIC_EV_KIND(%r8)
    mov     %r10, QUIC_EV_STREAM(%r8)
    xor     %eax, %eax
    mov     %rax, 24(%r8)
8:  call    libp2p_stream_kill
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_q_reset
.endm
.p2align 4
.space 112

/* libp2p_q_acked(ack, state): apply acknowledged bytes to the selected stream. */
LOCAL_FUNCTION libp2p_q_acked
    ENTER   16
    mov     %rdi, %rbx
    mov     %rsi, %r12
    mov     QACK_HANDLE(%rbx), %rdi
    mov     %rdi, 32(%rsp)
    mov     %r12, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_qstream_of
    mov     40(%rsp), %rax
    test    %rax, %rax
    jz      9f
    add     %r12, %rax
    mov     S_QFLIGHT(%rax), %rcx
    mov     QACK_COUNT(%rbx), %rdx
    cmp     %rcx, %rdx
    cmova   %rcx, %rdx
    sub     %rdx, %rcx
    mov     %rcx, S_QFLIGHT(%rax)
9:  xor     %eax, %eax
    LEAVE   16
END_FUNCTION libp2p_q_acked

/* ---------------------------------------------------------------- From libp2p to asm-quic */

/*
 * libp2p_quic_emit(state, request, fullOut) -> status.
 * The request holds the connection handle and the stream offset. Store
 * one for a full list or zero otherwise, including after partial progress.
 * Emit events for one QUIC stream. STREAM_RESET for RST (the
 * stream is then dead); OPEN_STREAM for SYN; once asm-quic gave its handle,
 * STREAM_WRITE of queued bytes while the bytes in flight stay within
 * quic_window, then STREAM_CLOSE after the queue. A stream closed both ways
 * is dead.
 * rbx connection handle, rbp stream, r12 event, r13 fullOut, X23 flags, X24 ID, X25 bytes.
 */
.macro EMIT_QUIC_STREAM
LOCAL_FUNCTION libp2p_quic_emit
    ENTER   32
    mov     %rdi, %r15
    mov     %rdx, %r13
    mov     (%rsi), %rbx
    mov     8(%rsi), %rbp
    add     %r15, %rbp
    mov     S_FLAGS(%rbp), %rax
    mov     %rax, X23(%rsp)
    mov     S_ID(%rbp), %rax
    mov     %rax, X24(%rsp)
    testq   $SF_RST, X23(%rsp)
    jz      1f
    cmpq    $(0), X24(%rsp)                   /* asm-quic never had it */
    je      11f
    TABLE   %rdi, ST_QEV_OFF
    lea     X24(%rsp), %rsi
    call    libp2p_qreset
    test    %rax, %rax
    jnz     80f
11: orq     $SF_DEAD, X23(%rsp)
    jmp     90f
1:  testq   $SF_SYN, X23(%rsp)
    jz      2f
    mov     $QUIC_EVENT_OPEN_STREAM, %edi
    mov     $QUIC_EV_OPEN_SIZE, %esi
    QEVENT  32
    test    %rax, %rax
    jz      80f
    mov     %rax, %r12
    mov     %rbx, QUIC_EV_CONN(%r12)
    STREAM_HANDLE %rbp, %r12, QUIC_EV_OPEN_TAG, 40
    andq    $~SF_SYN, X23(%rsp)
2:  cmpq    $(0), X24(%rsp)                   /* waiting for STREAM_OPENED */
    je      90f
3:  mov     S_Q_HEAD(%rbp), %rcx            /* data, within the window */
    cmp     $-1, %rcx
    je      4f
    CFG     %rax, LIBP2P_CFG_QUIC_WINDOW
    sub     S_QFLIGHT(%rbp), %rax
    jbe     90f
    mov     (CH_LEN - HB_HEADER)(%r15,%rcx), %rdx
    sub     (CH_DONE - HB_HEADER)(%r15,%rcx), %rdx
    cmp     %rdx, %rax
    cmova   %rdx, %rax
    mov     $LIBP2P_QUIC_WRITE, %edx
    cmp     %rdx, %rax
    cmova   %rdx, %rax
    mov     %rax, X25(%rsp)
    TABLE   %rdi, ST_QEV_OFF
    lea     32(%rsp), %rsi
    call    libp2p_qroom
    mov     32(%rsp), %rax
    cmp     $(QUIC_EV_WRITE_DATA + 8), %rax
    jbe     80f
    sub     $(QUIC_EV_WRITE_DATA + 8), %rax
    mov     X25(%rsp), %rcx
    cmp     %rax, %rcx
    cmova   %rax, %rcx
    mov     %rcx, X25(%rsp)
    lea     (QUIC_EV_WRITE_DATA + 7)(%rcx), %rsi
    and     $-8, %rsi
    mov     $QUIC_EVENT_STREAM_WRITE, %edi
    QEVENT  32
    test    %rax, %rax
    jz      80f
    mov     %rax, %r12
    mov     X24(%rsp), %rax
    mov     %rax, QUIC_EV_STREAM(%r12)
    mov     X25(%rsp), %rax
    mov     %rax, QUIC_EV_WRITE_COUNT(%r12)
    mov     %rbp, %rdi
    lea     QUIC_EV_WRITE_DATA(%r12), %rsi
    mov     X25(%rsp), %rdx
    TAKE_CHUNK 32
    mov     X25(%rsp), %rax
    add     %rax, S_QFLIGHT(%rbp)
    jmp     3b
4:  testq   $SF_FIN, X23(%rsp)              /* FIN after the queue */
    jz      5f
    testq   $SF_FIN_SENT, X23(%rsp)
    jnz     5f
    mov     $QUIC_EVENT_STREAM_CLOSE, %edi
    mov     $QUIC_EV_STREAM_SIZE, %esi
    QEVENT  32
    test    %rax, %rax
    jz      80f
    mov     X24(%rsp), %rcx
    mov     %rcx, QUIC_EV_STREAM(%rax)
    orq     $SF_FIN_SENT, X23(%rsp)
5:  mov     X23(%rsp), %rax
    and     $(SF_FIN_SENT | SF_REMOTE_FIN), %eax
    cmp     $(SF_FIN_SENT | SF_REMOTE_FIN), %eax
    jne     90f
    orq     $SF_DEAD, X23(%rsp)
90: xor     %eax, %eax
    jmp     99f
80: mov     $(1), %eax
99: mov     %rax, (%r13)
    mov     X23(%rsp), %rax
    mov     %rax, S_FLAGS(%rbp)
    xor     %eax, %eax
    LEAVE   32
END_FUNCTION libp2p_quic_emit
.endm
.p2align 4
.space 752

/*
 * libp2p_quic_gather() -> 0, or 1 when the event list is full: the events
 * of each QUIC connection for asm-quic: DIAL for a new dial, CLOSE for a
 * connection that ends, then the events of each stream of an open one;
 * dead streams are freed.
 * rbx conn, rbp connections left, r12 stream index, r13 stream, X23 result.
 */
.macro EMIT_QUIC_GATHER
LOCAL_FUNCTION libp2p_quic_gather
    ENTER   192
    TABLE   %rbx, ST_CONN_OFF
    mov     ST_CONN_COUNT(%r15), %rbp
1:  test    %rbp, %rbp
    jz      8f
    cmpl    $(0), C_PHASE(%rbx)
    je      5f
    testq   $CF_QUIC, C_FLAGS(%rbx)
    jz      5f
    testq   $CF_QDIAL, C_FLAGS(%rbx)
    jz      2f
    mov     $QUIC_EVENT_DIAL, %edi
    mov     $QUIC_EV_DIAL_SIZE, %esi
    QEVENT  32
    test    %rax, %rax
    jz      7f
    mov     %rax, %r12
    CONN_HANDLE %rbx, %r12, QUIC_EV_TAG, 72
    mov     C_QSOCK(%rbx), %rax
    mov     %rax, QUIC_EV_DIAL_SOCKET(%r12)
    lea     QUIC_EV_DIAL_ADDR(%r12), %rdi
    lea     C_ADDR(%rbx), %rsi
    mov     $LIBP2P_ADDR_SIZE, %edx
    COPY_PACKED (40 + 32)
    lea     QUIC_EV_PEER(%r12), %rdi
    mov     $QUIC_PEER_MAX, %esi
    ZERO_RANGE (40 + 32), %r12, $QUIC_EV_DIAL_SIZE
    mov     C_EXP_ID_LEN(%rbx), %rdx
    mov     %rdx, QUIC_EV_PEER_LEN(%r12)
    lea     QUIC_EV_PEER(%r12), %rdi
    lea     C_EXP_ID(%rbx), %rsi
    COPY_PACKED (40 + 32)
    andq    $~CF_QDIAL, C_FLAGS(%rbx)
2:  testq   $CF_NEED_CLOSE, C_FLAGS(%rbx)
    jz      3f
    mov     C_QUIC(%rbx), %rdi
    test    %rdi, %rdi
    jz      3f
    mov     %rdi, 32(%rsp)
    TABLE   %rdi, ST_QEV_OFF
    lea     32(%rsp), %rsi
    call    libp2p_qclose
    test    %rax, %rax
    jnz     7f
    andq    $~CF_NEED_CLOSE, C_FLAGS(%rbx)
3:  cmpl    $PH_OPEN, C_PHASE(%rbx)
    jne     5f
    mov     C_STREAM_HEAD(%rbx), %r12
4:  cmp     $-1, %r12
    je      5f
    mov     %r12, %rdi
    STREAM_AT 32
    mov     %rax, %r13
    mov     S_NEXT(%r13), %r12
    /* STREAM_AT left the state-relative stream offset in the second word. */
    mov     C_QUIC(%rbx), %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     48(%rsp), %rdx
    call    libp2p_quic_emit
    mov     48(%rsp), %rax
    mov     %rax, X23(%rsp)
    testq   $SF_DEAD, S_FLAGS(%r13)
    jz      41f
    mov     %r13, %rdi
    RELEASE_STREAM 32
41: cmpq    $(0), X23(%rsp)
    jne     7f
    jmp     4b
5:  add     $C_SIZE, %rbx
    dec     %rbp
    jmp     1b
7:  mov     $(1), %eax
    jmp     9f
8:  xor     %eax, %eax
9:  LEAVE   192
END_FUNCTION libp2p_quic_gather
.endm
.p2align 4
EMIT_QUIC_ACTION
.purgem EMIT_QUIC_ACTION
.p2align 4
.space 288

/*
 * libp2p_quic_pump(): runs asm-quic for the step. Each round hands on the
 * actions of the last quic_step, writes the events of the connections and
 * streams, and runs quic_step when it has events or a deadline is due; at
 * most 16 rounds. Then the next step is due at the deadline of asm-quic,
 * rounded up to a millisecond, or now while events or actions wait.
 * rbx rounds left, rbp the event list.
 */
LOCAL_FUNCTION libp2p_quic_pump
    ENTER   16
    mov     ST_QEV_OFF(%r15), %rbp
    add     %r15, %rbp
    mov     $16, %ebx
1:  call    libp2p_quic_actions
    test    %rax, %rax
    jz      9f                              /* the action room ran out: the rest waits */
    call    libp2p_quic_gather
    cmpq    $0, LIBP2P_BL_COUNT(%rbp)
    jne     2f
    mov     (SC_QTICK + QUIC_TICK_NOW)(%r14), %rax
    cmp     ST_QUIC_WAKE(%r15), %rax
    jb      7f                              /* nothing to do or due */
2:  test    %rbx, %rbx
    jz      6f
    dec     %rbx
    mov     ST_QUIC_OFF(%r15), %rdi
    add     %r15, %rdi
    SCR     %rsi, SC_QTICK
    mov     %rbp, %rdx
    SCR     %rcx, SC_QSCRATCH
    movq    $QUIC_SCRATCH_SIZE, (%rcx)
    mov     ST_QACT_OFF(%r15), %r8
    add     %r15, %r8
    movq    $(LIBP2P_BL_FIXED + LIBP2P_QUIC_ACTIONS), LIBP2P_BL_SIZE(%r8)
    SCR     %r9, SC_QRESULT
    movq    $0, (%r9)
    CALL_GLOBAL quic_step
    movq    $0, ST_QACT_DONE(%r15)
    mov     %rbp, %rdi
    SCR     %rsi, SC_QRESULT
    call    libp2p_qev_drop
    jmp     1b
6:  WAKE_AT_FIELD %r14, SC_NOW              /* rounds used up */
7:  cmpq    $0, LIBP2P_BL_COUNT(%rbp)
    je      71f
    WAKE_AT_FIELD %r14, SC_NOW
    jmp     9f
71: mov     ST_QUIC_WAKE(%r15), %rax
    add     $999, %rax
    xor     %edx, %edx
    mov     $1000, %ecx
    div     %rcx
    mov     %rax, %rdi
    WAKE_AT 32
9:  LEAVE   16
END_FUNCTION libp2p_quic_pump
