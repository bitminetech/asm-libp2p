/*
 * Muxers of the x86-64 core: yamux (/yamux/1.0.0) and mplex (/mplex/6.7.0)
 * frame parsing, frame output, and the drain of queued bytes into SEND
 * actions. Included by libp2p.s.
 */

/* yamux frame types and flags. */
.set YT_DATA, 0
.set YT_WINDOW, 1
.set YT_PING, 2
.set YT_GOAWAY, 3
.set YF_SYN, 1
.set YF_ACK, 2
.set YF_FIN, 4
.set YF_RST, 8

/* mplex flags. */
.set MP_NEW, 0
.set MP_MSG_RECEIVER, 1
.set MP_MSG_INITIATOR, 2
.set MP_CLOSE_RECEIVER, 3
.set MP_CLOSE_INITIATOR, 4
.set MP_RESET_RECEIVER, 5
.set MP_RESET_INITIATOR, 6

/* libp2p_mux_feed(conn, p, n) -> the bytes the muxer of the connection took. */
LOCAL_FUNCTION libp2p_mux_feed
    FRAME
    testq   $CF_YAMUX, C_FLAGS(%rdi)
    jz      1f
    call    libp2p_yamux_feed
    jmp     9f
1:  call    libp2p_mplex_feed
9:  UNFRAME
END_FUNCTION libp2p_mux_feed

/*
 * libp2p_mux_data(conn, p, n) -> the bytes taken: data bytes of the current
 * frame go to its stream (with the yamux window counted); when the frame
 * ends, its flags act. rbx conn, rbp p, r12 taken, r13 stream.
 */
.macro END_MUX_FRAME
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 208(%rsp)
    movq    $(0), 216(%rsp)
    mov     C_MX_STREAM(%rbx), %rax
    cmp     $NONE, %rax
    je      85f
    imul    $S_SIZE, %rax, %rax
    add     ST_STREAM_OFF(%r15), %rax
    lea     (%r15,%rax), %rdi
    mov     S_USED(%rdi), %ecx
    test    %ecx, %ecx
    je      85f
    mov     %rcx, 216(%rsp)
    PACK_KILL
    movq    $NONE, 128(%rsi)
85: mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    call    libp2p_mux_end_frame
.endm

.macro EMIT_MUX_DATA
LOCAL_FUNCTION libp2p_mux_data
    ENTER   192
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     C_MX_REMAIN(%rbx), %rax
    mov     %rdx, %r12
    cmp     %rax, %r12
    cmova   %rax, %r12
    sub     %r12, %rax
    mov     %rax, C_MX_REMAIN(%rbx)
    mov     C_MX_STREAM(%rbx), %rdi
    cmp     $NONE, %rdi
    je      2f
    STREAM_AT 32
    mov     %rax, %r13
    testq   $CF_YAMUX, C_FLAGS(%rbx)
    jz      1f
    sub     %r12, S_RECV_WIN(%r13)
    add     %r12, S_RECV_PEND(%r13)
1:  mov     %r13, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    libp2p_stream_data
2:  cmpq    $(0), C_MX_REMAIN(%rbx)
    jne     9f
    END_MUX_FRAME
9:  mov     %r12, %rax
    LEAVE   192
END_FUNCTION libp2p_mux_data
.endm
.p2align 4
.space 192

/* Finish a frame using the explicit state, packed stream snapshot and
 * action list. Release observes the already cleared current-stream field. */
.macro EMIT_MUX_END_FRAME
LOCAL_FUNCTION libp2p_mux_end_frame
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     176(%rsi), %r8
    add     %rdi, %r8
    mov     $NONE, %r9
    mov     %r9, C_MX_STREAM(%r8)
    mov     184(%rsi), %r9
    cmp     $(0), %r9
    je      9f
    mov     C_MX_FLAGS(%r8), %r9
    test    $YF_RST, %r9
    jne     8f
    test    $YF_FIN, %r9
    je      9f
    mov     0(%rsi), %r8
    add     %r8, %rdi
    mov     %rsi, %r8
    add     $(160), %r8
    mov     %rdx, %rsi
    mov     %r8, %rdx
    call    libp2p_stream_remote_fin
    jmp     9f
8:  call    libp2p_stream_kill
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mux_end_frame
.endm
.p2align 4
.space 224

/* libp2p_mux_find(state, query, result) -> status.
 * Query contains the connection head, stream ID and opening side.
 * The result is a state offset, zero for a miss. */
LOCAL_FUNCTION libp2p_mux_find
    UNWIND_END_PROLOGUE
    mov     ST_STREAM_OFF(%rdi), %r10
    mov     (%rsi), %rcx
    mov     8(%rsi), %r8
    mov     16(%rsi), %r9
1:  cmp     $NONE, %rcx
    je      8f
    imul    $S_SIZE, %rcx, %rax
    add     %r10, %rax
    mov     S_ID(%rdi,%rax), %r11
    cmp     %r8, %r11
    jne     2f
    mov     S_FLAGS(%rdi,%rax), %r11
    and     $SF_LOCAL, %r11
    cmp     %r9, %r11
    je      9f
2:  mov     S_NEXT(%rdi,%rax), %rcx
    jmp     1b
8:  mov     $0, %eax
9:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_mux_find

/* The frame holds the query and separate result in 32 local bytes. */
.macro MUX_FIND
    mov     C_STREAM_HEAD(%rbx), %rax
    mov     %rax, 32(%rsp)
    mov     %rbp, 40(%rsp)
    mov     %rdx, 48(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    libp2p_mux_find
    mov     56(%rsp), %rax
    test    %rax, %rax
    jz      98f
    add     %r15, %rax
98:
.endm

/* libp2p_mux_rst(queue, input): append the u32 reset word if the queue has room. */
LOCAL_FUNCTION libp2p_mux_rst
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdx
    cmp     $6, %rdx
    jae     9f
    movl    (%rsi), %esi
    movl    %esi, (C_RST_IDS - C_RSTS)(%rdi,%rdx,4)
    inc     %rdx
    mov     %rdx, (%rdi)
9:  xor     %eax, %eax
    ret
END_FUNCTION libp2p_mux_rst

/* libp2p_mux_error(state, selection, actions, now) -> status.
 * Load the connection offset and close with LIBP2P_REASON_CLOSED. */
LOCAL_FUNCTION libp2p_mux_error
    sub     $(40), %rsp
    UNWIND_ALLOC 40
    UNWIND_END_PROLOGUE
    mov     0(%rsi), %r8
    mov     $(7), %r9
    mov     %r9, 16(%rsp)
    mov     %r8, 24(%rsp)
    lea     16(%rsp), %rsi
    call    libp2p_conn_close
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(40), %rsp
    UNWIND_FREE 40
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mux_error
.p2align 4
.space 32

.macro CALL_MUX_ERROR
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_mux_error
.endm

/* ---------------------------------------------------------------- yamux input */

/*
 * libp2p_yamux_feed(conn, p, n) -> bytes taken: frame data, or header bytes; a
 * whole header is handled. rbx conn, rbp p, r12 n, r13 header bytes held,
 * X23 taken.
 */
LOCAL_FUNCTION libp2p_yamux_feed
    ENTER   160
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    cmpq    $0, C_MX_REMAIN(%rbx)
    je      1f
    call    libp2p_mux_data
    jmp     9f
1:  mov     C_MX_HLEN(%rbx), %r13
    mov     $12, %eax
    sub     %r13, %rax
    mov     %r12, %rcx
    cmp     %rax, %rcx
    cmova   %rax, %rcx
    mov     %rcx, X23(%rsp)
    lea     C_MX_HDR(%rbx,%r13), %rdi
    mov     %rbp, %rsi
    mov     %rcx, %rdx
    COPY_PACKED 40
    add     X23(%rsp), %r13
    mov     %r13, C_MX_HLEN(%rbx)
    cmp     $12, %r13
    jb      8f
    movq    $0, C_MX_HLEN(%rbx)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 40(%rsp)
    mov     %r15, %rdi
    lea     40(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_yamux_frame
8:  mov     X23(%rsp), %rax
9:  LEAVE   160
END_FUNCTION libp2p_yamux_feed

.macro EMIT_YAMUX_FRAME
/* libp2p_yamux_frame(state, request, actions, now) -> status.
 * The selection holds the connection offset. Read 12 big-endian header bytes. */
LOCAL_FUNCTION libp2p_yamux_frame
    sub     $(264), %rsp
    UNWIND_ALLOC 264
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    mov     %rsi, 56(%rsp)
    mov     0(%rsi), %r8
    mov     %r8, 48(%rsp)
    add     %rdi, %r8
    mov     1432(%r8), %r11
    mov     %r11, %r9
    and     $(255), %r9
    cmp     $(0), %r9
    jne     842f
    mov     %r11, %r9
    shr     $(8), %r9
    and     $(255), %r9
    mov     %r9, 104(%rsp)
    mov     %r11, %r9
    shr     $(16), %r9
    and     $(255), %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(24), %r10
    and     $(255), %r10
    or      %r10, %r9
    mov     %r9, 112(%rsp)
    mov     %r11, %r9
    shr     $(32), %r9
    and     $(255), %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(40), %r10
    and     $(255), %r10
    or      %r10, %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(48), %r10
    and     $(255), %r10
    or      %r10, %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(56), %r10
    or      %r10, %r9
    mov     %r9, 72(%rsp)
    mov     1440(%r8), %r11
    mov     %r11, %r9
    and     $(255), %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(8), %r10
    and     $(255), %r10
    or      %r10, %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(16), %r10
    and     $(255), %r10
    or      %r10, %r9
    shl     $(8), %r9
    mov     %r11, %r10
    shr     $(24), %r10
    and     $(255), %r10
    or      %r10, %r9
    mov     %r9, 40(%rsp)
    mov     104(%rsp), %r10
    cmp     $(2), %r10
    je      837f
    cmp     $(2), %r10
    jae     842f
    mov     72(%rsp), %r9
    cmp     $(0), %r9
    je      842f
    mov     48(%rsp), %r10
    mov     %r10, 64(%rsp)
    mov     112(%rsp), %r9
    and     $(1), %r9
    mov     $(1), %r10
    sub     %r9, %r10
    mov     %r10, 80(%rsp)
    lea     64(%rsp), %rsi
    lea     88(%rsp), %rdx
    call    libp2p_yamux_stream
    mov     88(%rsp), %r9
    cmp     $(-1), %r9
    je      842f
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     112(%rsp), %r10
    mov     %r10, 1480(%r8)
    cmp     $(0), %r9
    je      836f
    lea     88(%rsp), %rsi
    lea     96(%rsp), %rdx
    call    libp2p_stream_index
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     96(%rsp), %rcx
    mov     %rcx, 1464(%r8)
    mov     88(%rsp), %r9
    add     %rdi, %r9
    mov     40(%rsp), %r10
    mov     104(%rsp), %r11
    cmp     $(0), %r11
    jne     831f
    mov     72(%r9), %r11
    cmp     %r10, %r11
    jae     830f
    jmp     842f

/* Accept data inside the receive window. */
830:
    mov     %r10, 1472(%r8)
    cmp     $(0), %r10
    jne     843f
    jmp     832f

/* Add credit to the send window. */
831:
    mov     64(%r9), %r11
    add     %r10, %r11
    mov     %r11, 64(%r9)

/* Handle FIN or RST when no payload remains. */
832:
    mov     88(%rsp), %r9
    mov     %r9, 64(%rsp)
    add     %rdi, %r9
    mov     48(%rsp), %r10
    mov     %r10, 240(%rsp)
    mov     $(1), %r10
    mov     %r10, 248(%rsp)
    mov     0(%r9), %r10
    shl     $(32), %r10
    or      %rcx, %r10
    mov     %r10, 224(%rsp)
    mov     $(7), %r10
    mov     %r10, 232(%rsp)
    mov     1480(%r8), %r10
    and     $(8), %r10
    cmp     $(0), %r10
    je      835f
    mov     %rcx, 88(%rsp)
    mov     %r9, %rcx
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
    mov     24(%rcx), %r10
    mov     %r10, 128(%rsp)
    mov     96(%rcx), %r10
    mov     %r10, 136(%rsp)
    mov     104(%rcx), %r10
    mov     %r10, 144(%rsp)
    mov     0(%rcx), %r10
    shl     $(32), %r10
    shr     $(32), %r10
    mov     %r10, 152(%rsp)
    mov     $(-1), %r10
    mov     %r10, 192(%rsp)
    mov     120(%rcx), %r11
    mov     %r11, 168(%rsp)
    mov     1312(%rdi), %r9
    cmp     $(-1), %r11
    je      833f
    mov     $(368), %r10
    imul    %r10, %r11
    add     %r9, %r11
    add     $(112), %r11
    mov     %r11, 104(%rsp)

/* The next link points back through this slot. */
833:
    mov     112(%rcx), %r11
    mov     %r11, 160(%rsp)
    mov     $(0), %r10
    mov     %r10, 112(%rsp)
    cmp     $(-1), %r11
    je      834f
    mov     $(368), %r10
    imul    %r10, %r11
    add     %r9, %r11
    add     $(120), %r11
    mov     %r11, 112(%rsp)

/* Only GossipSub streams carry peer links. */
834:
    mov     $(0), %r10
    mov     %r10, 120(%rsp)
    mov     32(%rcx), %r10
    sub     $(1), %r10
    cmp     $(2), %r10
    jae     835f
    mov     56(%rcx), %r10
    cmp     $(-1), %r10
    je      835f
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

/* Detach the slot and apply the frame flags. */
835:
    lea     64(%rsp), %rsi
    mov     24(%rsp), %rdx
    call    libp2p_mux_end_frame
    jmp     843f

/* Discard unclaimed data and clear the current index. */
836:
    mov     $(-1), %r9
    mov     %r9, 1464(%r8)
    mov     104(%rsp), %r10
    cmp     $(0), %r10
    jne     843f
    mov     40(%rsp), %r10
    mov     %r10, 1472(%r8)
    jmp     843f

/* Queue the opaque ping value only for SYN with capacity. */
837:
    mov     112(%rsp), %r10
    and     $(1), %r10
    cmp     $(0), %r10
    je      843f
    mov     1496(%r8), %r10
    cmp     $(4), %r10
    jae     843f
    cmp     $(2), %r10
    jae     839f
    cmp     $(0), %r10
    jne     838f
    mov     1504(%r8), %r11
    shr     $(32), %r11
    shl     $(32), %r11
    or      %r9, %r11
    mov     %r11, 1504(%r8)
    jmp     841f

/* Write ping 1 and preserve ping 0. */
838:
    mov     1504(%r8), %r11
    shl     $(32), %r11
    shr     $(32), %r11
    shl     $(32), %r9
    or      %r9, %r11
    mov     %r11, 1504(%r8)
    jmp     841f

/* Use the second pair of ping slots. */
839:
    cmp     $(2), %r10
    jne     840f
    mov     1512(%r8), %r11
    shr     $(32), %r11
    shl     $(32), %r11
    or      %r9, %r11
    mov     %r11, 1512(%r8)
    jmp     841f

/* Write ping 3 and preserve ping 2. */
840:
    mov     1512(%r8), %r11
    shl     $(32), %r11
    shr     $(32), %r11
    shl     $(32), %r9
    or      %r9, %r11
    mov     %r11, 1512(%r8)

/* Publish the new count. */
841:
    add     $(1), %r10
    mov     %r10, 1496(%r8)
    jmp     843f

/* End the connection for GO_AWAY or protocol error. */
842:
    mov     16(%rsp), %rdi
    mov     56(%rsp), %rsi
    mov     24(%rsp), %rdx
    mov     32(%rsp), %rcx
    call    libp2p_mux_error

/* Return success after recording any required action. */
843:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(264), %rsp
    UNWIND_FREE 264
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_yamux_frame
.endm
.p2align 4
.space 352

/*
 * libp2p_yamux_stream(state, request, out) returns status zero.
 * Request words are connection offset, stream ID, and first side (0 for SYN,
 * 1 otherwise). Return a stream offset, zero to drop or NONE for an error.
 * The query starts with the list head. Replacing it with the connection
 * offset converts the peer-side query into the stream allocation request.
 */
LOCAL_FUNCTION libp2p_yamux_stream
    sub     $(72), %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     %rcx, 48(%rsp)
    mov     C_STREAM_HEAD(%rcx), %rax
    mov     %rax, 24(%rsp)
    mov     8(%rsi), %rax
    mov     %rax, 32(%rsp)
    mov     16(%rsi), %rax
    mov     %rax, 40(%rsp)
    lea     24(%rsp), %rsi
    call    libp2p_mux_find
    mov     16(%rsp), %rdx
    mov     (%rdx), %rax
    mov     40(%rsp), %rcx
    test    %rcx, %rcx
    jz      1f
    test    %rax, %rax
    jnz     9f
    movq    $0, 40(%rsp)
    mov     (%rsp), %rdi
    lea     24(%rsp), %rsi
    call    libp2p_mux_find
    jmp     9f
1:  test    %rax, %rax
    jnz     8f
    mov     48(%rsp), %rcx
    mov     C_FLAGS(%rcx), %rax
    xor     32(%rsp), %rax
    test    $1, %rax
    jz      8f
    mov     C_BACKLOG(%rcx), %rax
    cmp     $LIBP2P_YAMUX_BACKLOG, %rax
    jae     7f
    add     $1, %rax
    mov     %rax, 56(%rsp)
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     (%rsi), %rax
    mov     %rax, 24(%rsp)
    lea     24(%rsp), %rsi
    call    libp2p_stream_new
    mov     16(%rsp), %rdx
    mov     (%rdx), %rax
    test    %rax, %rax
    jz      7f
    mov     (%rsp), %rdi
    add     %rdi, %rax
    movq    $SF_ACK, S_FLAGS(%rax)
    mov     48(%rsp), %rcx
    mov     56(%rsp), %rax
    mov     %rax, C_BACKLOG(%rcx)
    jmp     9f
7:  mov     48(%rsp), %rdi
    add     $C_RSTS, %rdi
    lea     32(%rsp), %rsi
    call    libp2p_mux_rst
    jmp     9f
8:  movq    $NONE, (%rdx)
9:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $(72), %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_yamux_stream
.p2align 4
.space 32

/* ---------------------------------------------------------------- mplex input */

/*
 * libp2p_mplex_feed(conn, p, n) -> bytes taken: message data, or header bytes
 * one at a time until both varints of the header are whole.
 * rbx conn, rbp p, r12 n, r13 header bytes held, X23 taken, X24 the first
 * varint.
 */
LOCAL_FUNCTION libp2p_mplex_feed
    ENTER   48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    cmpq    $0, C_MX_REMAIN(%rbx)
    je      1f
    call    libp2p_mux_data
    jmp     9f
1:  mov     C_MX_HLEN(%rbx), %r13
    movq    $0, X23(%rsp)
2:  mov     X23(%rsp), %rax
    cmp     %r12, %rax
    jae     8f
    cmp     $20, %r13
    jae     80f
    movzbl  (%rbp,%rax), %ecx
    movb    %cl, C_MX_HDR(%rbx,%r13)
    inc     %r13
    inc     %rax
    mov     %rax, X23(%rsp)
    mov     %r13, C_MX_HLEN(%rbx)
    lea     C_MX_HDR(%rbx), %rdi
    lea     (%rdi,%r13), %rsi
    VARINT_GET
    cmp     $NONE, %rdx
    je      80f
    test    %rdx, %rdx
    jz      2b
    mov     %rax, X24(%rsp)
    lea     C_MX_HDR(%rbx,%rdx), %rdi
    lea     C_MX_HDR(%rbx,%r13), %rsi
    VARINT_GET
    cmp     $NONE, %rdx
    je      80f
    test    %rdx, %rdx
    jz      2b
    movq    $0, C_MX_HLEN(%rbx)
    mov     %rax, 48(%rsp)
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     X24(%rsp), %rax
    mov     %rax, 40(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_mplex_frame
    jmp     8f
80: CALL_MUX_ERROR
8:  mov     X23(%rsp), %rax
9:  LEAVE   48
END_FUNCTION libp2p_mplex_feed

.macro EMIT_MPLEX_FRAME
/* libp2p_mplex_frame(state, request, actions, now) -> status.
 * The request holds the connection offset, header and payload length. */
LOCAL_FUNCTION libp2p_mplex_frame
    sub     $(264), %rsp
    UNWIND_ALLOC 264
    UNWIND_END_PROLOGUE
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     %rcx, 32(%rsp)
    mov     %rsi, 56(%rsp)
    mov     0(%rsi), %r8
    mov     %r8, 48(%rsp)
    mov     16(%rsi), %r9
    mov     $(1), %r10
    shl     $(20), %r10
    add     $(1), %r10
    cmp     %r10, %r9
    jae     837f
    mov     8(%rsi), %r10
    shr     $(31), %r10
    cmp     $(0), %r10
    jne     837f
    mov     8(%rsi), %r10
    and     $(7), %r10
    cmp     $(7), %r10
    je      837f
    add     %rdi, %r8
    mov     %r9, 1472(%r8)
    mov     $(-1), %r11
    mov     %r11, 1464(%r8)
    mov     $(0), %r11
    mov     %r11, 1480(%r8)
    mov     1520(%r8), %r9
    mov     %r9, 64(%rsp)
    mov     8(%rsi), %r9
    shr     $(3), %r9
    mov     %r9, 72(%rsp)
    and     $(1), %r10
    mov     %r10, 80(%rsp)
    lea     64(%rsp), %rsi
    lea     88(%rsp), %rdx
    call    libp2p_mux_find
    mov     56(%rsp), %rsi
    mov     8(%rsi), %r9
    and     $(7), %r9
    mov     88(%rsp), %r8
    cmp     $(0), %r9
    jne     830f
    cmp     $(0), %r8
    jne     837f
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    mov     %r8, 64(%rsp)
    lea     64(%rsp), %rsi
    lea     88(%rsp), %rdx
    call    libp2p_stream_new
    mov     88(%rsp), %r8
    cmp     $(0), %r8
    jne     838f
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     56(%rsp), %rsi
    mov     8(%rsi), %r9
    add     $(5), %r9
    mov     %r9, 64(%rsp)
    add     $(1632), %r8
    mov     %r8, 72(%rsp)
    mov     72(%rsp), %rdi
    lea     64(%rsp), %rsi
    call    libp2p_mux_rst
    jmp     838f

/* Message, close or reset. Ignore a missing stream. */
830:
    cmp     $(0), %r8
    je      838f
    mov     16(%rsp), %rdi
    lea     88(%rsp), %rsi
    lea     96(%rsp), %rdx
    call    libp2p_stream_index
    mov     16(%rsp), %rdi
    mov     48(%rsp), %r8
    add     %rdi, %r8
    mov     96(%rsp), %rcx
    mov     %rcx, 1464(%r8)
    mov     56(%rsp), %rsi
    mov     8(%rsi), %r9
    and     $(7), %r9
    cmp     $(3), %r9
    jae     831f
    mov     16(%rsi), %r10
    cmp     $(0), %r10
    jne     838f
    mov     $(-1), %r10
    mov     %r10, 1464(%r8)
    jmp     838f

/* Store FIN for Close or RST for Reset. Defer until the data is consumed. */
831:
    cmp     $(5), %r9
    jae     832f
    mov     $(4), %r10
    jmp     833f

/* Reset on either side. */
832:
    mov     $(8), %r10

/* For an empty signal, finish the stream now. */
833:
    mov     %r10, 1480(%r8)
    mov     16(%rsi), %r10
    cmp     $(0), %r10
    jne     838f
    mov     88(%rsp), %r9
    mov     %r9, 64(%rsp)
    add     %rdi, %r9
    mov     48(%rsp), %r10
    mov     %r10, 240(%rsp)
    mov     $(1), %r10
    mov     %r10, 248(%rsp)
    mov     0(%r9), %r10
    shl     $(32), %r10
    or      %rcx, %r10
    mov     %r10, 224(%rsp)
    mov     $(7), %r10
    mov     %r10, 232(%rsp)
    mov     1480(%r8), %r10
    cmp     $(4), %r10
    je      836f
    mov     %rcx, 88(%rsp)
    mov     %r9, %rcx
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
    mov     24(%rcx), %r10
    mov     %r10, 128(%rsp)
    mov     96(%rcx), %r10
    mov     %r10, 136(%rsp)
    mov     104(%rcx), %r10
    mov     %r10, 144(%rsp)
    mov     0(%rcx), %r10
    shl     $(32), %r10
    shr     $(32), %r10
    mov     %r10, 152(%rsp)
    mov     $(-1), %r10
    mov     %r10, 192(%rsp)
    mov     120(%rcx), %r11
    mov     %r11, 168(%rsp)
    mov     1312(%rdi), %r9
    cmp     $(-1), %r11
    je      834f
    mov     $(368), %r10
    imul    %r10, %r11
    add     %r9, %r11
    add     $(112), %r11
    mov     %r11, 104(%rsp)

/* The next link points back through this slot. */
834:
    mov     112(%rcx), %r11
    mov     %r11, 160(%rsp)
    mov     $(0), %r10
    mov     %r10, 112(%rsp)
    cmp     $(-1), %r11
    je      835f
    mov     $(368), %r10
    imul    %r10, %r11
    add     %r9, %r11
    add     $(120), %r11
    mov     %r11, 112(%rsp)

/* Only GossipSub streams carry peer links. */
835:
    mov     $(0), %r10
    mov     %r10, 120(%rsp)
    mov     32(%rcx), %r10
    sub     $(1), %r10
    cmp     $(2), %r10
    jae     836f
    mov     56(%rcx), %r10
    cmp     $(-1), %r10
    je      836f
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

/* Consume FIN or RST after detaching the current slot. */
836:
    lea     64(%rsp), %rsi
    mov     24(%rsp), %rdx
    call    libp2p_mux_end_frame
    jmp     838f

/* End the connection on malformed input or a duplicate NewStream. */
837:
    mov     16(%rsp), %rdi
    mov     56(%rsp), %rsi
    mov     24(%rsp), %rdx
    mov     32(%rsp), %rcx
    call    libp2p_mux_error

/* Return success after recording any required protocol action. */
838:
    mov     $(0), %rax
    UNWIND_BEGIN_EPILOGUE
    add     $(264), %rsp
    UNWIND_FREE 264
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mplex_frame
.endm
.p2align 4
.space 320

/* ---------------------------------------------------------------- Frame output */

/* Marshal aligned u64 inputs and a fixed-size output in the caller's frame. */
.macro YAMUX_HEADER_CALL off
    mov     %rsi, (\off)(%rsp)
    mov     %rdx, (\off + 8)(%rsp)
    mov     %rcx, (\off + 16)(%rsp)
    mov     %r8, (\off + 24)(%rsp)
    mov     %rdi, (\off + 48)(%rsp)
    lea     (\off)(%rsp), %rdi
    lea     (\off + 8)(%rsp), %rsi
    lea     (\off + 16)(%rsp), %rdx
    lea     (\off + 24)(%rsp), %rcx
    lea     (\off + 32)(%rsp), %r8
    call    libp2p_yamux_header
    mov     (\off + 48)(%rsp), %rax
    mov     (\off + 32)(%rsp), %r10
    mov     %r10, (%rax)
    mov     (\off + 40)(%rsp), %r10d
    mov     %r10d, 8(%rax)
    add     $12, %rax
.endm

/* Aligned u64 inputs; writes a fixed 12-byte header and returns status zero. */
LOCAL_FUNCTION libp2p_yamux_header
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r9
    mov     (%rsi), %r10
    mov     (%rdx), %r11
    mov     (%rcx), %rcx
    movb    $0, (%r8)
    movb    %r9b, 1(%r8)
    rolw    $8, %r10w
    movw    %r10w, 2(%r8)
    bswap   %r11d
    movl    %r11d, 4(%r8)
    bswap   %ecx
    movl    %ecx, 8(%r8)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_yamux_header

/* Copy the two used byte prefixes from the aligned result to the wire. */
.macro MPLEX_HEADER_CALL off
    mov     %rsi, (\off)(%rsp)
    mov     %rdx, (\off + 8)(%rsp)
    mov     %rdi, (\off + 64)(%rsp)
    lea     (\off)(%rsp), %rdi
    lea     (\off + 16)(%rsp), %rsi
    call    libp2p_mplex_header
    mov     (\off + 64)(%rsp), %rdi
    mov     (\off + 16)(%rsp), %rcx
    lea     (\off + 24)(%rsp), %rsi
    rep movsb
    mov     (\off + 40)(%rsp), %rcx
    lea     (\off + 48)(%rsp), %rsi
    rep movsb
    mov     %rdi, %rax
.endm

/* Input: two u64 words. Output: two aligned 24-byte varint records. */
LOCAL_FUNCTION libp2p_mplex_header
    sub     $24, %rsp
    UNWIND_ALLOC 24
    UNWIND_END_PROLOGUE
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    call    libp2p_varint_put
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    add     $8, %rdi
    add     $24, %rsi
    call    libp2p_varint_put
    UNWIND_BEGIN_EPILOGUE
    add     $24, %rsp
    UNWIND_FREE 24
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_mplex_header
/* The protobuf caller supplies its type-0 key as the first word. */
.set libp2p_pb_varint, libp2p_mplex_header

/* libp2p_chunk_take(state, request, destination) -> status.
 * The request holds the head, limit, stream offset and destination shift.
 * Replace the limit with the byte count and release a completed head. */
LOCAL_FUNCTION libp2p_chunk_take
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    add     %rdi, %rcx
    mov     (CH_LEN - HB_HEADER)(%rcx), %r11
    mov     (CH_DONE - HB_HEADER)(%rcx), %r10
    sub     %r10, %r11
    mov     8(%rsi), %rax
    cmp     %rax, %r11
    jb      1f
    mov     %rax, %r11
1:  mov     24(%rsi), %rax
    add     %rax, %rdx
    lea     (CH_DATA - HB_HEADER)(%rcx), %r8
    add     %r10, %r8
    mov     %r11, %rax
2:  test    %rax, %rax
    jz      3f
    movzbl  (%r8), %r9d
    mov     %r9b, (%rdx)
    inc     %r8
    inc     %rdx
    dec     %rax
    jmp     2b
3:  mov     16(%rsi), %r8
    add     %rdi, %r8
    mov     S_Q_BYTES(%r8), %r9
    sub     %r11, %r9
    add     %r11, %r10
    mov     (CH_LEN - HB_HEADER)(%rcx), %rax
    mov     %r11, 8(%rsi)
    mov     %r10, (CH_DONE - HB_HEADER)(%rcx)
    mov     %r9, S_Q_BYTES(%r8)
    cmp     %rax, %r10
    je      4f
    xor     %eax, %eax
    jmp     9f
4:  mov     (CH_NEXT - HB_HEADER)(%rcx), %rax
    mov     %rax, S_Q_HEAD(%r8)
    cmp     $NONE, %rax
    jne     5f
    mov     %rax, S_Q_TAIL(%r8)
5:  call    libp2p_heap_free
9:
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_chunk_take

/* Borrow a byte range in the aligned transport buffer. */
.macro TAKE_CHUNK off
    mov     S_Q_HEAD(%rdi), %rax
    sub     %r15, %rdi
    mov     %rax, \off(%rsp)
    mov     %rdx, (\off + 8)(%rsp)
    mov     %rdi, (\off + 16)(%rsp)
    mov     %rsi, %rdx
    and     $(7), %rsi
    mov     %rsi, (\off + 24)(%rsp)
    and     $(-8), %rdx
    mov     %r15, %rdi
    lea     \off(%rsp), %rsi
    call    libp2p_chunk_take
    mov     (\off + 8)(%rsp), %rax
.endm

/*
 * libp2p_yamux_emit(state, request, destination, written) -> status.
 * The request gives the connection and stream offsets within state, the
 * first byte in the aligned destination and the remaining byte budget.
 * Return the appended count separately, including when no frame fits.
 */
LOCAL_FUNCTION libp2p_yamux_emit
    ENTER   64
    mov     %rdi, %r15
    mov     %rcx, %r14
    mov     (%rsi), %rbx
    mov     8(%rsi), %rbp
    add     %r15, %rbx
    add     %r15, %rbp
    mov     16(%rsi), %r12
    add     %rdx, %r12
    mov     %r12, X26(%rsp)
    mov     24(%rsi), %r13
    add     %r12, %r13
    mov     S_FLAGS(%rbp), %rax
    mov     %rax, X23(%rsp)
    mov     S_ID(%rbp), %rax
    mov     %rax, X24(%rsp)
    testq   $SF_RST, X23(%rsp)
    jz      1f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $12, %rax
    jb      90f
    mov     %r12, %rdi
    mov     $YT_WINDOW, %esi
    mov     $YF_RST, %edx
    mov     X24(%rsp), %rcx
    xor     %r8d, %r8d
    YAMUX_HEADER_CALL 32
    mov     %rax, %r12
    orq     $SF_DEAD, X23(%rsp)
    jmp     90f
1:  testq   $(SF_SYN | SF_ACK), X23(%rsp)
    jz      2f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $12, %rax
    jb      90f
    mov     X23(%rsp), %rax
    mov     %rax, %rdx
    and     $SF_SYN, %rdx                   /* SF_SYN is 2: YF_ACK; SF_ACK is 4 */
    shr     $1, %rdx                        /* YF_SYN */
    mov     $YF_ACK, %ecx
    test    $SF_ACK, %rax
    cmovnz  %rcx, %rdx
    mov     %r12, %rdi
    mov     $YT_WINDOW, %esi
    mov     X24(%rsp), %rcx
    xor     %r8d, %r8d
    YAMUX_HEADER_CALL 32
    mov     %rax, %r12
    testq   $SF_ACK, X23(%rsp)
    jz      11f
    decq    C_BACKLOG(%rbx)
11: andq    $~(SF_SYN | SF_ACK), X23(%rsp)
2:  mov     S_RECV_PEND(%rbp), %r8
    cmp     $65536, %r8
    jb      3f
    mov     %r13, %rax
    sub     %r12, %rax
    cmp     $12, %rax
    jb      90f
    mov     %r12, %rdi
    mov     $YT_WINDOW, %esi
    xor     %edx, %edx
    mov     X24(%rsp), %rcx
    YAMUX_HEADER_CALL 32
    mov     %rax, %r12
    mov     S_RECV_PEND(%rbp), %rax
    add     %rax, S_RECV_WIN(%rbp)
    movq    $0, S_RECV_PEND(%rbp)
3:  cmpq    $NONE, S_Q_HEAD(%rbp)           /* data */
    je      4f
    mov     S_SEND_WIN(%rbp), %rax
    test    %rax, %rax
    jz      90f
    mov     %r13, %rcx
    sub     %r12, %rcx
    cmp     $13, %rcx
    jb      90f
    sub     $12, %rcx
    mov     %rax, %rdx
    cmp     %rcx, %rdx
    cmova   %rcx, %rdx
    mov     %rbp, %rdi
    lea     12(%r12), %rsi
    TAKE_CHUNK 32
    mov     %rax, X25(%rsp)
    mov     %rax, %r8
    mov     %r12, %rdi
    mov     $YT_DATA, %esi
    xor     %edx, %edx
    mov     X24(%rsp), %rcx
    YAMUX_HEADER_CALL 32
    add     X25(%rsp), %rax
    mov     %rax, %r12
    mov     X25(%rsp), %rax
    sub     %rax, S_SEND_WIN(%rbp)
    jmp     3b
4:  mov     X23(%rsp), %rax                 /* FIN after the queue */
    test    $SF_FIN, %rax
    jz      5f
    test    $SF_FIN_SENT, %rax
    jnz     5f
    mov     %r13, %rcx
    sub     %r12, %rcx
    cmp     $12, %rcx
    jb      90f
    mov     %r12, %rdi
    mov     $YT_WINDOW, %esi
    mov     $YF_FIN, %edx
    mov     X24(%rsp), %rcx
    xor     %r8d, %r8d
    YAMUX_HEADER_CALL 32
    mov     %rax, %r12
    orq     $SF_FIN_SENT, X23(%rsp)
5:  mov     X23(%rsp), %rax
    and     $(SF_FIN_SENT | SF_REMOTE_FIN), %rax
    cmp     $(SF_FIN_SENT | SF_REMOTE_FIN), %rax
    jne     90f
    orq     $SF_DEAD, X23(%rsp)
90: mov     X23(%rsp), %rax
    mov     %rax, S_FLAGS(%rbp)
    sub     X26(%rsp), %r12
    mov     %r12, (%r14)
    xor     %eax, %eax
    LEAVE   64
END_FUNCTION libp2p_yamux_emit

/*
 * libp2p_mplex_emit(state, request, destination, written) -> status.
 * Use the same stream offset, skip and capacity words as yamux_emit.
 * The connection word is reserved. Format the public decimal name in
 * reverse order. Select a payload length before encoding the header so
 * ChunkTake writes directly to its final position in the wire buffer.
 */
LOCAL_FUNCTION libp2p_mplex_emit
    ENTER   112
    mov     %rdi, %r15
    mov     %rcx, %r14
    mov     8(%rsi), %rbp
    add     %r15, %rbp
    mov     16(%rsi), %rbx
    add     %rdx, %rbx
    mov     %rbx, %r12
    mov     24(%rsi), %r13
    add     %rbx, %r13
    mov     S_FLAGS(%rbp), %rax
    mov     %rax, X23(%rsp)
    mov     S_ID(%rbp), %rcx
    mov     %rcx, X24(%rsp)
    test    $SF_RST, %rax
    jz      1f
    mov     %r13, %rcx
    sub     %r12, %rcx
    cmp     $16, %rcx
    jb      90f
    and     $SF_LOCAL, %rax
    add     $MP_RESET_RECEIVER, %rax
    mov     %rax, X25(%rsp)
    movq    $0, X26(%rsp)
    jmp     6f
1:  test    $SF_SYN, %rax
    jz      3f
    mov     %r13, %rcx
    sub     %r12, %rcx
    cmp     $48, %rcx
    jb      90f
    movq    $MP_NEW, X25(%rsp)
    mov     X24(%rsp), %rax
    xor     %r8d, %r8d
    mov     $10, %ecx
2:  xor     %edx, %edx
    div     %rcx
    add     $'0', %edx
    movb    %dl, 32(%rsp,%r8)
    inc     %r8
    test    %rax, %rax
    jnz     2b
    mov     %r8, X26(%rsp)
    jmp     6f
3:  mov     S_Q_HEAD(%rbp), %rax
    cmp     $NONE, %rax
    je      4f
    mov     %r13, %rcx
    sub     %r12, %rcx
    cmp     $17, %rcx
    jb      90f
    sub     $16, %rcx
    add     %r15, %rax
    mov     (CH_LEN - HB_HEADER)(%rax), %rdx
    sub     (CH_DONE - HB_HEADER)(%rax), %rdx
    cmp     %rcx, %rdx
    cmovae  %rcx, %rdx
    mov     %rdx, X26(%rsp)
    mov     X23(%rsp), %rax
    and     $SF_LOCAL, %rax
    add     $MP_MSG_RECEIVER, %rax
    mov     %rax, X25(%rsp)
    jmp     6f
4:  mov     X23(%rsp), %rax
    test    $SF_FIN, %rax
    jz      5f
    test    $SF_FIN_SENT, %rax
    jnz     5f
    mov     %r13, %rcx
    sub     %r12, %rcx
    cmp     $16, %rcx
    jb      90f
    and     $SF_LOCAL, %rax
    add     $MP_CLOSE_RECEIVER, %rax
    mov     %rax, X25(%rsp)
    movq    $0, X26(%rsp)
    jmp     6f
5:  mov     X23(%rsp), %rax
    test    $SF_REMOTE_FIN, %rax
    jz      90f
    test    $SF_FIN_SENT, %rax
    jz      90f
    orq     $SF_DEAD, X23(%rsp)
    jmp     90f
6:  mov     X24(%rsp), %rsi
    shl     $3, %rsi
    or      X25(%rsp), %rsi
    mov     X26(%rsp), %rdx
    mov     %rsi, 64(%rsp)
    mov     %rdx, 72(%rsp)
    lea     64(%rsp), %rdi
    lea     80(%rsp), %rsi
    call    libp2p_mplex_header
    mov     80(%rsp), %rcx
    lea     88(%rsp), %rsi
91: movzbl  (%rsi), %edx
    movb    %dl, (%r12)
    inc     %rsi
    inc     %r12
    dec     %rcx
    jnz     91b
    mov     104(%rsp), %rcx
    lea     112(%rsp), %rsi
92: movzbl  (%rsi), %edx
    movb    %dl, (%r12)
    inc     %rsi
    inc     %r12
    dec     %rcx
    jnz     92b
    mov     X25(%rsp), %rax
    test    %rax, %rax
    jz      7f
    cmp     $MP_CLOSE_RECEIVER, %rax
    jb      8f
    cmp     $MP_RESET_RECEIVER, %rax
    jb      9f
    orq     $SF_DEAD, X23(%rsp)
    jmp     90f
7:  mov     X26(%rsp), %rcx
71: dec     %rcx
    movzbl  32(%rsp,%rcx), %edx
    movb    %dl, (%r12)
    inc     %r12
    test    %rcx, %rcx
    jnz     71b
    andq    $~SF_SYN, X23(%rsp)
    jmp     3b
8:  mov     %rbp, %rdi
    mov     %r12, %rsi
    mov     X26(%rsp), %rdx
    TAKE_CHUNK 64
    add     %rax, %r12
    jmp     3b
9:  orq     $SF_FIN_SENT, X23(%rsp)
    jmp     5b
90: mov     X23(%rsp), %rax
    mov     %rax, S_FLAGS(%rbp)
    sub     %rbx, %r12
    mov     %r12, (%r14)
    xor     %eax, %eax
    LEAVE   112
END_FUNCTION libp2p_mplex_emit
.p2align 4
.space 640

/*
 * libp2p_mux_gather(conn, dst, room) -> bytes written: connection frames
 * (pongs, resets of streams without a slot), then the frames of each
 * stream in turn from the cursor; dead streams are freed.
 * rbx conn, rbp position, r12 end, r13 stream index, X23 streams left,
 * X24 stream, X25 next index. Extra: 32(%rsp) the start.
 */
.macro EMIT_MUX_GATHER
LOCAL_FUNCTION libp2p_mux_gather
    ENTER   160, 80
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (%rsi,%rdx), %r12
    mov     %rsi, 32(%rsp)
    testq   $CF_YAMUX, C_FLAGS(%rbx)
    jz      3f
1:  mov     C_PING_COUNT(%rbx), %rax        /* yamux pongs */
    test    %rax, %rax
    jz      2f
    mov     %r12, %rcx
    sub     %rbp, %rcx
    cmp     $(12), %rcx
    jb      9f
    dec     %rax
    mov     %rax, C_PING_COUNT(%rbx)
    movl    C_PINGS(%rbx,%rax,4), %r8d
    mov     %rbp, %rdi
    mov     $YT_PING, %esi
    mov     $YF_ACK, %edx
    xor     %ecx, %ecx
    YAMUX_HEADER_CALL 48
    mov     %rax, %rbp
    jmp     1b
2:  mov     C_RSTS(%rbx), %rax              /* yamux resets */
    test    %rax, %rax
    jz      5f
    mov     %r12, %rcx
    sub     %rbp, %rcx
    cmp     $(12), %rcx
    jb      9f
    dec     %rax
    mov     %rax, C_RSTS(%rbx)
    movl    C_RST_IDS(%rbx,%rax,4), %ecx
    mov     %rbp, %rdi
    mov     $YT_WINDOW, %esi
    mov     $YF_RST, %edx
    xor     %r8d, %r8d
    YAMUX_HEADER_CALL 48
    mov     %rax, %rbp
    jmp     2b
3:  mov     C_RSTS(%rbx), %rax              /* mplex resets: the header is stored */
    test    %rax, %rax
    jz      5f
    mov     %r12, %rcx
    sub     %rbp, %rcx
    cmp     $(16), %rcx
    jb      9f
    dec     %rax
    mov     %rax, C_RSTS(%rbx)
    movl    C_RST_IDS(%rbx,%rax,4), %esi
    mov     %rbp, %rdi
    xor     %edx, %edx
    MPLEX_HEADER_CALL 40
    mov     %rax, %rbp
    jmp     3b
5:  mov     C_CURSOR(%rbx), %r13            /* the streams, from the cursor */
    cmp     $NONE, %r13
    jne     51f
    mov     C_STREAM_HEAD(%rbx), %r13
51: mov     C_STREAMS(%rbx), %rax
    mov     %rax, X23(%rsp)
6:  cmpq    $(0), X23(%rsp)
    je      8f
    cmp     $NONE, %r13
    jne     61f
    mov     C_STREAM_HEAD(%rbx), %r13
    cmp     $NONE, %r13
    je      8f
61: mov     %r13, %rdi
    STREAM_AT (32 + 80)
    mov     %rax, X24(%rsp)
    mov     S_NEXT(%rax), %rcx
    mov     %rcx, X25(%rsp)
    testq   $SF_DEAD, S_FLAGS(%rax)
    jnz     63f
    mov     %rbx, %rdi
    mov     %rax, %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    sub     %rbp, %rcx
    sub     %r15, %rdi
    sub     %r15, %rsi
    mov     %rdi, 48(%rsp)
    mov     %rsi, 56(%rsp)
    mov     %rdx, %rax
    and     $(7), %rax
    mov     %rax, 64(%rsp)
    mov     %rcx, 72(%rsp)
    mov     %r15, %rdi
    lea     48(%rsp), %rsi
    and     $(-8), %rdx
    lea     80(%rsp), %rcx
    testq   $CF_YAMUX, C_FLAGS(%rbx)
    jz      62f
    call    libp2p_yamux_emit
    jmp     621f
62: call    libp2p_mplex_emit
621:
    mov     80(%rsp), %rax
    add     %rbp, %rax
    mov     %rax, %rbp
    mov     %r12, %rax                      /* out of room: resume here next time */
    sub     %rbp, %rax
    cmp     $(32), %rax
    jae     63f
    mov     %r13, C_CURSOR(%rbx)
    jmp     64f
63: mov     X24(%rsp), %rdi
    testq   $SF_DEAD, S_FLAGS(%rdi)
    jz      64f
    RELEASE_STREAM 112
64: mov     %r12, %rax
    sub     %rbp, %rax
    cmp     $(32), %rax
    jb      9f
    mov     X25(%rsp), %r13
    decq    X23(%rsp)
    jmp     6b
8:  movq    $NONE, C_CURSOR(%rbx)
9:  mov     %rbp, %rax
    sub     32(%rsp), %rax
    LEAVE   160, 80
END_FUNCTION libp2p_mux_gather
.endm
.p2align 4
.space 752

/* ---------------------------------------------------------------- Drain */

/*
 * libp2p_drain(): for each TCP connection, while the action list has room and the
 * connection has send window: pending CLOSE actions; bytes before the
 * transport keys as they are; then Noise transport messages of bytes
 * before the muxer and muxer frames, as many as fit in one SEND action.
 * Room that runs out asks for an immediate wakeup.
 * rbx connection, rbp connections left.
 */
.macro EMIT_DRAIN
LOCAL_FUNCTION libp2p_drain
    ENTER   16
    TABLE   %rbx, ST_CONN_OFF
    mov     ST_CONN_COUNT(%r15), %rbp
1:  test    %rbp, %rbp
    jz      9f
    cmpl    $(0), C_PHASE(%rbx)
    je      3f
    testq   $CF_QUIC, C_FLAGS(%rbx)         /* asm-quic sends for QUIC connections */
    jnz     3f
    testq   $CF_NEED_CLOSE, C_FLAGS(%rbx)
    jz      2f
    ACTION_ROOM 32
    cmp     $(64), %rax
    jb      8f
    mov     %rbx, %rax
    sub     %r15, %rax
    mov     %rax, 32(%rsp)
    mov     %r15, %rdi
    lea     32(%rsp), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_conn_handle
    mov     %rbx, %rdi
    mov     SC_ACTIONS(%r14), %rsi
    lea     40(%rsp), %rdx
    call    libp2p_conn_send_close
    jmp     3f
2:  CONN_LIVE %rbx, 32
    test    %rax, %rax
    jz      3f
21: mov     %rbx, %rdi
    call    libp2p_drain_conn
    cmp     $(2), %rax
    je      8f                              /* the action list is full */
    cmp     $(1), %rax
    je      21b                             /* it sent: try again */
3:  add     $C_SIZE, %rbx
    dec     %rbp
    jmp     1b
8:  WAKE_AT_FIELD %r14, SC_NOW
9:  LEAVE   16
END_FUNCTION libp2p_drain
.endm
.p2align 4

/*
 * libp2p_drain_conn(conn) -> 1 when it wrote one SEND action, 0 when the
 * connection has nothing to send or no send window, 2 when the action list
 * has no room.
 * rbx conn, rbp action, r12 data start, r13 bytes written, X23 capacity,
 * X24 the plaintext of one message, X25 its capacity, X26 the plaintext
 * buffer.
 */
LOCAL_FUNCTION libp2p_drain_conn
    ENTER   176
    mov     %rdi, %rbx
    mov     (ST_CONFIG + LIBP2P_CFG_SEND_WINDOW)(%r15), %rax
    sub     C_INFLIGHT(%rbx), %rax          /* send window left */
    cmp     $4096, %rax
    jb      98f
    mov     $262144, %ecx                   /* at most 256 KiB in one action */
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     %rax, %rbp
    ACTION_ROOM 32
    sub     $(LIBP2P_ACT_SEND_DATA + 64), %rax
    cmp     $4096, %rax
    jl      97f
    cmp     %rax, %rbp
    cmova   %rax, %rbp
    mov     %rbp, X23(%rsp)
    mov     C_OUT_RAW(%rbx), %rax           /* anything to send? */
    or      C_OUT_LEN(%rbx), %rax
    jnz     1f
    cmpl    $PH_OPEN, C_PHASE(%rbx)
    jne     98f
    mov     %r15, %rdi
    mov     %rbx, %rsi
    lea     32(%rsp), %rdx
    call    libp2p_conn_pending
    cmpq    $0, 32(%rsp)
    jz      98f
1:  mov     X23(%rsp), %rsi
    add     $(LIBP2P_ACT_SEND_DATA + 7), %rsi
    and     $-8, %rsi
    mov     $LIBP2P_ACTION_SEND, %edi
    APPEND_ACTION 32
    mov     %rax, %rbp
    test    %rbp, %rbp
    jz      97f
    lea     LIBP2P_ACT_SEND_DATA(%rbp), %r12
    xor     %r13d, %r13d
    mov     C_OUT_RAW(%rbx), %rax           /* bytes that go out as they are */
    mov     %rax, X24(%rsp)
    test    %rax, %rax
    jz      2f
    mov     %r12, %rdi
    lea     C_OUT(%rbx), %rsi
    mov     %rax, %rdx
    COPY_PACKED 40
    mov     X24(%rsp), %r13
    lea     X24(%rsp), %rdi
    lea     C_OUT_LEN(%rbx), %rsi
    call    libp2p_out_drop
    movq    $0, C_OUT_RAW(%rbx)
2:  testq   $CF_TRANSPORT, C_FLAGS(%rbx)
    jz      7f
3:  mov     X23(%rsp), %rax                 /* one Noise message */
    sub     %r13, %rax
    cmp     $(18 + 16), %rax
    jb      7f
    sub     $18, %rax
    mov     $LIBP2P_NOISE_PLAIN, %ecx
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     %rax, X25(%rsp)
    lea     (SC_PLAIN + LIBP2P_BL_FIXED)(%r14), %rax
    mov     %rax, X26(%rsp)
    movq    $0, X24(%rsp)
    mov     C_OUT_LEN(%rbx), %rax           /* bytes before the muxer */
    test    %rax, %rax
    jz      4f
    mov     X25(%rsp), %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    mov     %rax, X24(%rsp)
    mov     X26(%rsp), %rdi
    lea     C_OUT(%rbx), %rsi
    mov     %rax, %rdx
    COPY_PACKED 40
    lea     X24(%rsp), %rdi
    lea     C_OUT_LEN(%rbx), %rsi
    call    libp2p_out_drop
4:  cmpl    $PH_OPEN, C_PHASE(%rbx)
    jne     5f
    mov     %rbx, %rdi
    mov     X26(%rsp), %rsi
    add     X24(%rsp), %rsi
    mov     X25(%rsp), %rdx
    sub     X24(%rsp), %rdx
    call    libp2p_mux_gather
    add     %rax, X24(%rsp)
5:  mov     X24(%rsp), %rdx
    test    %rdx, %rdx
    jz      7f
    mov     %rbx, %rdi
    mov     X26(%rsp), %rsi
    lea     (%r12,%r13), %rcx
    call    libp2p_noise_seal
    add     X24(%rsp), %r13
    add     $18, %r13
    jmp     3b
7:  test    %r13, %r13
    jz      8f
    mov     %r13, LIBP2P_ACT_SEND_COUNT(%rbp)
    CONN_HANDLE %rbx, %rbp, LIBP2P_ACT_CONN, 40
    lea     (LIBP2P_ACT_SEND_DATA + 7)(%r13), %rax
    and     $-8, %rax
    mov     %rax, 40(%rsp)
    lea     40(%rsp), %rdi
    mov     %rbp, %rsi
    mov     SC_ACTIONS(%r14), %rdx
    add     $LIBP2P_BL_COUNT, %rdx
    call    libp2p_action_shrink
    add     %r13, C_INFLIGHT(%rbx)
    mov     $1, %eax
    jmp     99f
8:  movq    $0, 40(%rsp)                    /* nothing after all: drop the action */
    lea     40(%rsp), %rdi
    mov     %rbp, %rsi
    mov     SC_ACTIONS(%r14), %rdx
    add     $LIBP2P_BL_COUNT, %rdx
    call    libp2p_action_shrink
98: xor     %eax, %eax
    jmp     99f
97: mov     $2, %eax
99: LEAVE   176
END_FUNCTION libp2p_drain_conn

/* libp2p_out_drop(count, output): remove a prefix from the output bytes. */
LOCAL_FUNCTION libp2p_out_drop
    mov     (%rdi), %r8
    mov     (%rsi), %r9
    cmp     $C_OUT_CAP, %r9
    ja      1f
    cmp     %r9, %r8
    ja      1f
    sub     $72, %rsp
    sub     %r8, %r9
    mov     %rsi, 56(%rsp)
    mov     %r9, 64(%rsp)
    movq    $1, (%rsp)
    movq    $0, 8(%rsp)
    movq    $C_OUT_CAP, 16(%rsp)
    mov     %r8, 24(%rsp)
    movq    $0, 32(%rsp)
    mov     %r9, 40(%rsp)
    lea     8(%rsi), %rdx
    lea     48(%rsp), %rsi
    mov     %rsp, %rdi
    call    libp2p_copy
    test    %rax, %rax
    jnz     2f
    mov     56(%rsp), %r8
    mov     64(%rsp), %r9
    mov     %r9, (%r8)
2:  add     $72, %rsp
    ret
1:  mov     $1, %eax
    ret
END_FUNCTION libp2p_out_drop

/* Keep checked calls beyond the smaller output-drop wrapper at their reviewed offsets. */
.p2align 4
.space 112

/* libp2p_conn_pending(state, conn, result) writes one when the open
 * connection has a control frame, window update or sendable data. */
LOCAL_FUNCTION libp2p_conn_pending
    UNWIND_END_PROLOGUE
    mov     ST_STREAM_OFF(%rdi), %r8
    mov     C_STREAM_HEAD(%rsi), %rcx
    mov     $1, %r9d
    mov     C_PING_COUNT(%rsi), %r10
    cmp     $0, %r10
    jne     9f
    mov     C_RSTS(%rsi), %r10
    cmp     $0, %r10
    jne     9f
1:  cmp     $NONE, %rcx
    je      8f
    imul    $S_SIZE, %rcx, %rax
    add     %r8, %rax
    mov     S_FLAGS(%rdi,%rax), %r10
    mov     %r10, %r11
    and     $(SF_SYN | SF_ACK | SF_RST | SF_DEAD), %r11
    jne     9f
    and     $(SF_FIN | SF_FIN_SENT), %r10
    cmp     $SF_FIN, %r10
    je      9f
    mov     S_RECV_PEND(%rdi,%rax), %r10
    and     $-65536, %r10
    jne     9f
    mov     S_Q_HEAD(%rdi,%rax), %r10
    cmp     $NONE, %r10
    je      2f
    mov     C_FLAGS(%rsi), %r10
    and     $CF_YAMUX, %r10
    je      9f
    mov     S_SEND_WIN(%rdi,%rax), %r10
    cmp     $0, %r10
    jne     9f
2:  mov     S_NEXT(%rdi,%rax), %rcx
    jmp     1b
8:  mov     $0, %r9d
9:  mov     %r9, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_conn_pending

/* Preserve the reviewed placement of the following gossip section. */
.p2align 4
.space 48
