/*
 * asm-libp2p shell for Linux on x86-64: TCP and UDP sockets, the clock and random
 * bytes, through direct system calls. AT&T syntax.
 * Requirements: docs/reference/shell.md. Layouts: include/libp2p.inc.
 *
 * The functions use the System V AMD64 psABI like the core. System calls:
 * the number in rax, arguments in rdi, rsi, rdx, r10, r8, r9, "syscall";
 * rax holds the result, or minus the error number (-4095 to -1). Each OS
 * macro leaves the same in rax and may change rcx, rdx, rsi, rdi, r8-r11.
 *
 * Constants in macros are written $(n): in a macro without named
 * parameters, the Mach-O assembler reads $0 to $9 as positional arguments.
 */
.set ISA_X86_64, 1
.include "libp2p.inc"
.include "platform.inc"
.include "../asm/core/x86_64/copy.inc"

/* Linux numbers: arch/x86/entry/syscalls/syscall_64.tbl and the uapi headers. */
.set SYS_CLOSE, 3
.set SYS_SOCKET, 41
.set SYS_CONNECT, 42
.set SYS_SENDTO, 44
.set SYS_RECVFROM, 45
.set SYS_BIND, 49
.set SYS_LISTEN, 50
.set SYS_GETSOCKNAME, 51
.set SYS_SETSOCKOPT, 54
.set SYS_GETSOCKOPT, 55
.set SYS_CLOCK_GETTIME, 228
.set SYS_PPOLL, 271
.set SYS_ACCEPT4, 288
.set SYS_GETRANDOM, 318
.set OS_AF_INET, 2
.set OS_AF_INET6, 10
.set OS_SOCK_STREAM, 1
.set OS_SOCK_NONBLOCK, 0x800        /* O_NONBLOCK */
.set OS_SOCK_CLOEXEC, 0x80000       /* O_CLOEXEC */
.set OS_SOL_SOCKET, 1
.set OS_SO_LISTEN, 2                /* the option of a listener: SO_REUSEADDR */
.set OS_SO_ERROR, 4
.set OS_IPPROTO_TCP, 6
.set OS_TCP_NODELAY, 1
.set OS_IPPROTO_IPV6, 41
.set OS_IPV6_V6ONLY, 26
.set OS_MSG_DONTWAIT, 0x40
.set OS_MSG_NOSIGNAL, 0x4000
.set OS_POLLIN, 1
.set OS_POLLOUT, 4
.set OS_POLLERR, 8
.set OS_POLLHUP, 16
.set OS_EAGAIN, 11
.set OS_EINVAL, 22
.set OS_EINPROGRESS, 115
.set OS_CLOCK_MONOTONIC, 1
.set OS_CLOCK_REALTIME, 0
.set OS_SOCK_DGRAM, 2
.set OS_SO_SNDBUF, 7
.set OS_SO_RCVBUF, 8
.set POLL_STRIDE, 16                /* context bytes per poll entry: the largest of every OS (Windows) */
.set NONE_SOCKET, -1

.macro SYSCALL number
    mov     $\number, %eax
    syscall
.endm

/* Branch to label when rax is minus an error number (-4095 to -1). */
.macro IF_ERROR_NEG label
    cmp     $-4095, %rax
    jae     \label
.endm

/* Branch to label when the call would block. */
.macro IF_WOULDBLOCK label
    cmp     $-OS_EAGAIN, %rax
    je      \label
.endm

/* Branch to label when a connect is in progress. */
.macro IF_INPROGRESS label
    cmp     $-OS_EINPROGRESS, %rax
    je      \label
.endm

/* The family of a socket address of len bytes. */
.macro SET_FAMILY family, base, len
    movw    $\family, (\base)
.endm

/* reg = the family of the socket address at base. */
.macro GET_FAMILY reg, base
    movzwl  (\base), \reg
.endm

/* rax = a non-blocking TCP socket of family rdi, or minus the error. */
.macro OS_SOCKET
    mov     $(OS_SOCK_STREAM | OS_SOCK_NONBLOCK | OS_SOCK_CLOEXEC), %esi
    xor     %edx, %edx
    SYSCALL SYS_SOCKET
.endm

/* setsockopt(rdi, rsi, rdx) to the int 1 (at L_ONE). */
.macro OS_SETSOCKOPT_ONE
    movl    $(1), L_ONE(%rsp)
    lea     L_ONE(%rsp), %r10
    mov     $(4), %r8d
    SYSCALL SYS_SETSOCKOPT
.endm

/* rax = a non-blocking UDP socket of family rdi, or minus the error. */
.macro OS_UDP_SOCKET
    mov     $(OS_SOCK_DGRAM | OS_SOCK_NONBLOCK | OS_SOCK_CLOEXEC), %esi
    xor     %edx, %edx
    SYSCALL SYS_SOCKET
.endm

/* setsockopt(rdi, rsi, rdx) to the int value (at L_ONE). */
.macro OS_SETSOCKOPT_INT value
    movl    $(\value), L_ONE(%rsp)
    lea     L_ONE(%rsp), %r10
    mov     $(4), %r8d
    SYSCALL SYS_SETSOCKOPT
.endm

/* sendto(rdi, rsi, rdx, sockaddr r8, its length r9) without SIGPIPE or blocking. */
.macro OS_SENDTO
    mov     $(OS_MSG_NOSIGNAL | OS_MSG_DONTWAIT), %r10d
    SYSCALL SYS_SENDTO
.endm

/* recvfrom(rdi, rsi, rdx, sockaddr r8, its length r9) without blocking. */
.macro OS_RECVFROM
    mov     $OS_MSG_DONTWAIT, %r10d
    SYSCALL SYS_RECVFROM
.endm

.macro OS_BIND
    SYSCALL SYS_BIND
.endm

.macro OS_LISTEN
    SYSCALL SYS_LISTEN
.endm

.macro OS_GETSOCKNAME
    SYSCALL SYS_GETSOCKNAME
.endm

.macro OS_CONNECT
    SYSCALL SYS_CONNECT
.endm

/* sendto(rdi, rsi, rdx) without SIGPIPE or blocking. */
.macro OS_SEND
    mov     $(OS_MSG_NOSIGNAL | OS_MSG_DONTWAIT), %r10d
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    SYSCALL SYS_SENDTO
.endm

/* recvfrom(rdi, rsi, rdx) without blocking. */
.macro OS_RECV
    mov     $OS_MSG_DONTWAIT, %r10d
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    SYSCALL SYS_RECVFROM
.endm

/* accept4(rdi, rsi, rdx): the new socket non-blocking. */
.macro OS_ACCEPT
    mov     $(OS_SOCK_NONBLOCK | OS_SOCK_CLOEXEC), %r10d
    SYSCALL SYS_ACCEPT4
.endm

.macro OS_CLOSE
    SYSCALL SYS_CLOSE
.endm

/* rax = the pending error of socket rdi (SO_ERROR), 0 when none. Uses L_ERRLEN and L_ERRVAL. */
.macro OS_SOCKET_ERROR
    movl    $(0), L_ERRVAL(%rsp)
    movl    $(4), L_ERRLEN(%rsp)
    mov     $OS_SOL_SOCKET, %esi
    mov     $OS_SO_ERROR, %edx
    lea     L_ERRVAL(%rsp), %r10
    lea     L_ERRLEN(%rsp), %r8
    SYSCALL SYS_GETSOCKOPT
    cmp     $-4095, %rax
    jae     1000f
    movl    L_ERRVAL(%rsp), %eax
    jmp     1001f
1000: neg   %rax
1001:
.endm

/* ppoll(rdi, rsi, timeout rdx ms) -> the ready count or minus the error. Uses L_SA for the timespec. */
.macro OS_POLL
    mov     %rdx, %rax
    xor     %edx, %edx
    mov     $(1000), %ecx
    div     %rcx
    imul    $(1000000), %rdx, %rdx
    mov     %rax, L_SA(%rsp)
    mov     %rdx, (L_SA + 8)(%rsp)
    lea     L_SA(%rsp), %rdx
    xor     %r10d, %r10d
    xor     %r8d, %r8d
    SYSCALL SYS_PPOLL
.endm

/* Frame locals, from rsp: room for native stack arguments, then: */
.set LOC, 48
.set L_SA, LOC                      /* a socket address: 128 bytes */
.set L_SALEN, LOC + 128             /* its length */
.set L_ERRLEN, LOC + 136
.set L_ERRVAL, LOC + 144
.set L_ONE, LOC + 152               /* the int 1 of setsockopt */
.set L_S0, LOC + 160                /* four saved values */
.set L_S1, LOC + 168
.set L_S2, LOC + 176
.set L_S3, LOC + 184
.set FRAME_BIG, LOC + 200           /* 8 more than a multiple of 16 */
.set FRAME_SMALL, LOC + 8

/* Frame: rbx, rbp, r12-r15, then bytes of locals at rsp. bytes is 8 more than a multiple of 16. */
.macro SENTER bytes
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %r14
    UNWIND_PUSH %r14
    push    %r15
    UNWIND_PUSH %r15
    sub     $\bytes, %rsp
    UNWIND_ALLOC \bytes
    UNWIND_END_PROLOGUE
.endm

.macro SLEAVE bytes
    UNWIND_BEGIN_EPILOGUE
    add     $\bytes, %rsp
    UNWIND_FREE \bytes
    pop     %r15
    UNWIND_POP %r15
    pop     %r14
    UNWIND_POP %r14
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
.endm

/* ---------------------------------------------------------------- Addresses */

/* libp2p_shell_sockaddr(addr, sockaddr, &length): native address and byte length. */
LOCAL_FUNCTION libp2p_shell_sockaddr
    UNWIND_END_PROLOGUE
    mov     LIBP2P_ADDR_FAMILY(%rdi), %rcx
    mov     LIBP2P_ADDR_PORT(%rdi), %r8
    rolw    $8, %r8w
    xor     %eax, %eax
    mov     %rax, (%rsi)
    mov     %rax, 8(%rsi)
    mov     %rax, 16(%rsi)
    mov     %rax, 24(%rsi)
    cmp     $6, %rcx
    je      1f
    SET_FAMILY OS_AF_INET, %rsi, 16
    movw    %r8w, 2(%rsi)
    movl    LIBP2P_ADDR_IP(%rdi), %eax
    movl    %eax, 4(%rsi)
    movq    $16, (%rdx)
    xor     %eax, %eax
    ret
1:  SET_FAMILY OS_AF_INET6, %rsi, 28
    movw    %r8w, 2(%rsi)
    mov     LIBP2P_ADDR_IP(%rdi), %rax
    mov     %rax, 8(%rsi)
    mov     (LIBP2P_ADDR_IP + 8)(%rdi), %rax
    mov     %rax, 16(%rsi)
    movq    $28, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_shell_sockaddr
.ifdef LIBP2P_TEST_SHELL_SOCKADDR
    .globl libp2p_shell_sockaddr_probe
    .set libp2p_shell_sockaddr_probe, libp2p_shell_sockaddr
.endif

/* Decode one exact native record. Only the trusted extent is read before
   identifying a complete IPv4 or IPv6 record. */
LOCAL_FUNCTION libp2p_shell_address
    UNWIND_END_PROLOGUE
    mov     (%rsi), %eax
    cmp     $16, %eax
    je      1f
    cmp     $28, %eax
    jne     5f
    movzwl  (%rdi), %eax
    cmp     $(OS_AF_INET6), %eax
    jne     5f
    mov     8(%rdi), %rcx
    mov     16(%rdi), %r8
    test    %rcx, %rcx
    jnz     2f
    cmp     $0xffff0000, %r8d
    jne     2f
    mov     %r8, %rcx
    shr     $32, %rcx
    jmp     3f
1:  movzwl  (%rdi), %eax
    cmp     $(OS_AF_INET), %eax
    jne     5f
    mov     4(%rdi), %ecx
3:  xor     %r8d, %r8d
    mov     $4, %eax
    jmp     4f
2:  mov     $6, %eax
4:  movzwl  2(%rdi), %r9d
    rolw    $8, %r9w
    mov     %rax, LIBP2P_ADDR_FAMILY(%rdx)
    mov     %r9, LIBP2P_ADDR_PORT(%rdx)
    mov     %rcx, LIBP2P_ADDR_IP(%rdx)
    mov     %r8, (LIBP2P_ADDR_IP + 8)(%rdx)
    xor     %eax, %eax
    ret
5:  mov     $2, %eax
    ret
END_FUNCTION libp2p_shell_address
.ifdef LIBP2P_TEST_SHELL_ADDRESS
    .globl libp2p_shell_address_probe
    .set libp2p_shell_address_probe, libp2p_shell_address
.endif

/* ---------------------------------------------------------------- Layout */

/* Check params and compute the context layout in volatile registers. */
.macro SHELL_LAYOUT_VALUES
    mov     LIBP2P_SP_CAPACITY(%rdi), %rcx
    mov     LIBP2P_SP_BUFFER(%rdi), %r8
    test    %rcx, %rcx
    jz      8f
    cmp     $(65536), %rcx
    ja      8f
    cmp     $(4096), %r8
    jb      8f
    cmp     $(0x40000000), %r8
    ja      8f
    add     $(7), %r8
    and     $(-8), %r8
    lea     LIBP2P_SE_FIXED(%r8), %r9       /* stride */
    mov     $(LIBP2P_SH_FIXED + 8 * LIBP2P_SHELL_ACCEPTING), %r10  /* poll array */
    lea     (LIBP2P_SH_MAX_LISTEN + LIBP2P_SH_MAX_UDP + LIBP2P_SHELL_ACCEPTING)(%rcx), %r11
    imul    $POLL_STRIDE, %r11, %r11
    add     %r10, %r11                      /* entries */
    mov     %rcx, %rax
    imul    %r9, %rax
    add     %r11, %rax                      /* total */
.endm

/* libp2p_shell_layout(params, layout) -> status. Produce the six layout words before borrowing context. */
LOCAL_FUNCTION libp2p_shell_layout
    UNWIND_END_PROLOGUE
    SHELL_LAYOUT_VALUES
    mov     %rax, (%rsi)
    mov     %rcx, 8(%rsi)
    mov     %r8, 16(%rsi)
    mov     %r9, 24(%rsi)
    mov     %r10, 32(%rsi)
    mov     %r11, 40(%rsi)
    xor     %eax, %eax
    ret
8:  mov     $LIBP2P_INVALID_CONFIG, %eax
    ret
END_FUNCTION libp2p_shell_layout
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_layout_probe
    .set libp2p_shell_layout_probe, libp2p_shell_layout
.endif

/* libp2p_shell_size(params, size) -> status: the bytes of a ShellContext for the params. */
FUNCTION libp2p_shell_size
    UNWIND_END_PROLOGUE
    SHELL_LAYOUT_VALUES
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
8:  mov     $LIBP2P_INVALID_CONFIG, %eax
    ret
END_FUNCTION libp2p_shell_size

/*
 * libp2p_shell_init(params, context) -> status: a context with no sockets.
 * The size field of the context gives its bytes.
 */
FUNCTION libp2p_shell_init
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    mov     %rsi, 48(%rsp)
    mov     %rsp, %rsi
    call    libp2p_shell_layout
    test    %rax, %rax
    jne     9f
    mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    mov     48(%rsp), %rdi
    mov     (%rdi), %rcx
    cmp     (%rsp), %rcx
    jb      9f
    /* Fill all 28 slots, then install the fields between the arrays. */
    mov     $NONE_SOCKET, %rdx
    lea     LIBP2P_SH_LISTEN(%rdi), %rsi
    mov     $28, %ecx
1:  mov     %rdx, (%rsi)
    add     $8, %rsi
    sub     $1, %rcx
    jne     1b
    mov     8(%rsp), %rcx
    mov     16(%rsp), %r8
    mov     24(%rsp), %r9
    mov     32(%rsp), %r10
    mov     40(%rsp), %rsi
    xor     %eax, %eax
    mov     %rcx, LIBP2P_SH_CAPACITY(%rdi)
    mov     %r8, LIBP2P_SH_BUFFER(%rdi)
    mov     %r9, LIBP2P_SH_STRIDE(%rdi)
    mov     %rax, LIBP2P_SH_LISTENERS(%rdi)
    mov     %r10, LIBP2P_SH_POLL(%rdi)
    mov     %rsi, LIBP2P_SH_ENTRIES(%rdi)
    mov     %rax, LIBP2P_SH_UDPS(%rdi)
    add     %rdi, %rsi
2:  mov     %rdx, LIBP2P_SE_SOCKET(%rsi)
    mov     %rax, LIBP2P_SE_STATE(%rsi)
    mov     %rax, LIBP2P_SE_LEN(%rsi)
    add     %r9, %rsi
    sub     $1, %rcx
    jne     2b
    mov     %rax, LIBP2P_SH_STARTED(%rdi)
9:  add     $56, %rsp
    UNWIND_FREE 56
    ret
END_FUNCTION libp2p_shell_init

/* Resolve an aligned handle buffer to a context-relative slot offset, or zero when absent. */
LOCAL_FUNCTION libp2p_shell_entry
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     %ecx, %ecx
    xor     %eax, %eax
    mov     LIBP2P_SH_CAPACITY(%rdi), %r8
    cmp     %r8, %rcx
    jae     8f
    mov     LIBP2P_SH_STRIDE(%rdi), %rax
    imul    %rcx, %rax
    mov     LIBP2P_SH_ENTRIES(%rdi), %rcx
    add     %rcx, %rax
8:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_shell_entry

.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_entry_probe
    .set libp2p_shell_entry_probe, libp2p_shell_entry
.endif

/* ---------------------------------------------------------------- Event list */

/* libp2p_shell_event(events, request) -> status. Request holds size and kind. */
LOCAL_FUNCTION libp2p_shell_event
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     (%rsi), %rcx
    mov     8(%rsi), %r9
    add     %rdx, %r8
    sub     %r8, %rax
    cmp     %rcx, %rax
    jb      8f
    add     %rdi, %r8
    add     %rcx, %rdx
    mov     %rdx, LIBP2P_BL_COUNT(%rdi)
    mov     %rcx, LIBP2P_EV_SIZE(%r8)
    mov     %r9, LIBP2P_EV_KIND(%r8)
    mov     $16, %eax
1:  cmp     %rcx, %rax
    je      2f
    movq    $0, (%r8,%rax)
    add     $8, %rax
    jmp     1b
2:  xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_shell_event
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_event_probe
    .set libp2p_shell_event_probe, libp2p_shell_event
.endif

/* libp2p_shell_room(events, &room): saturating room from the three header words. */
LOCAL_FUNCTION libp2p_shell_room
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
END_FUNCTION libp2p_shell_room

/* libp2p_shell_conn_event(events, request) -> status. Request holds kind, connection handle and value. */
LOCAL_FUNCTION libp2p_shell_conn_event
    UNWIND_END_PROLOGUE
    mov     LIBP2P_BL_SIZE(%rdi), %rax
    mov     LIBP2P_BL_OFFSET(%rdi), %r8
    mov     LIBP2P_BL_COUNT(%rdi), %rdx
    mov     $LIBP2P_EV_CONN_SIZE, %ecx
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
    mov     %rcx, LIBP2P_EV_SIZE(%r8)
    mov     %r9, LIBP2P_EV_KIND(%r8)
    mov     %rax, LIBP2P_EV_CONN(%r8)
    mov     %rsi, LIBP2P_EV_ERROR(%r8)
    xor     %eax, %eax
    ret
8:  mov     $LIBP2P_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION libp2p_shell_conn_event
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_conn_event_probe
    .set libp2p_shell_conn_event_probe, libp2p_shell_conn_event
.endif

/* The callers reuse their private local area after its previous contents are dead. */
.macro EMIT_CONN_EVENT
    mov     %rsi, LOC(%rsp)
    mov     %rdx, (LOC + 8)(%rsp)
    mov     %rcx, (LOC + 16)(%rsp)
    lea     LOC(%rsp), %rsi
    call    libp2p_shell_conn_event
.endm

/* ---------------------------------------------------------------- Sockets */

/* libp2p_shell_drop(entry, events, error) -> status.
 * Reserve the complete CLOSED record before consuming the owned socket.
 * No close or state change on insufficient room. */
LOCAL_FUNCTION libp2p_shell_drop
    mov     LIBP2P_BL_SIZE(%rsi), %rax
    mov     LIBP2P_BL_OFFSET(%rsi), %r8
    mov     LIBP2P_BL_COUNT(%rsi), %r9
    mov     $32, %ecx
    add     %r9, %r8
    sub     %r8, %rax
    cmp     %rcx, %rax
    jb      8f
    mov     LIBP2P_SE_HANDLE(%rdi), %r10
    mov     (%rdx), %rdx
    mov     LIBP2P_SE_SOCKET(%rdi), %r11
    add     %rsi, %r8
    add     %rcx, %r9
    mov     %r9, LIBP2P_BL_COUNT(%rsi)
    mov     %rcx, (%r8)
    mov     $LIBP2P_EVENT_CLOSED, %ecx
    mov     %rcx, 8(%r8)
    mov     %r10, 16(%r8)
    mov     %rdx, 24(%r8)
    movq    $-1, LIBP2P_SE_SOCKET(%rdi)
    xor     %eax, %eax
    mov     %rax, LIBP2P_SE_STATE(%rdi)
    mov     %rax, LIBP2P_SE_LEN(%rdi)
    mov     %r11, %rdi
    OS_CLOSE
    xor     %eax, %eax
    ret
8:  mov     $1, %eax
    ret
END_FUNCTION libp2p_shell_drop
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_drop_probe
    .set libp2p_shell_drop_probe, libp2p_shell_drop
.endif

/* libp2p_shell_flush(entry, events) -> status.
 * Reserve both possible completions before sending any bytes. Zero progress
 * defers the unsent suffix. A send error emits SENT first when needed, then
 * CLOSED. A short event list returns status 1 without touching the socket. */
LOCAL_FUNCTION libp2p_shell_flush
    SENTER  (FRAME_SMALL + 48)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     LIBP2P_SE_LEN(%rbx), %r13
    test    %r13, %r13
    jz      9f
    mov     (%rsi), %rcx
    sub     8(%rsi), %rcx
    sub     16(%rsi), %rcx
    mov     $1, %eax
    cmp     $64, %rcx
    jb      10f
    xor     %r12d, %r12d
    xor     %r14d, %r14d
1:  mov     LIBP2P_SE_SOCKET(%rbx), %rdi
    lea     LIBP2P_SE_DATA(%rbx,%r12), %rsi
    mov     %r13, %rdx
    sub     %r12, %rdx
    OS_SEND
    IF_WOULDBLOCK 3f
    test    %rax, %rax
    jz      3f
    js      8f
    add     %rax, %r12
    cmp     %r13, %r12
    jne     1b
3:  test    %r12, %r12
    jz      9f
    lea     LOC(%rsp), %rdi                 /* in-buffer compaction job */
    movq    $1, (%rdi)
    movq    $0, 8(%rdi)
    mov     %r13, 16(%rdi)
    mov     %r12, 24(%rdi)
    movq    $0, 32(%rdi)
    sub     %r12, %r13
    mov     %r13, 40(%rdi)
    mov     %rdi, %rsi
    lea     LIBP2P_SE_DATA(%rbx), %rdx
    call    libp2p_shell_move
    mov     %r13, LIBP2P_SE_LEN(%rbx)
4:  mov     %rbp, %rdi
    mov     $LIBP2P_EVENT_SENT, %esi
    mov     LIBP2P_SE_HANDLE(%rbx), %rdx
    mov     %r12, %rcx
    EMIT_CONN_EVENT
    test    %r14, %r14
    jz      9f
    jmp     81f
8:  neg     %rax
    mov     %rax, %r14
    test    %r12, %r12
    jnz     4b
81: mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r14, %rdx
    mov     %rdx, LOC(%rsp)
    lea     LOC(%rsp), %rdx
    call    libp2p_shell_drop
9:  xor     %eax, %eax
10: SLEAVE  (FRAME_SMALL + 48)
END_FUNCTION libp2p_shell_flush
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_flush_probe
    .set libp2p_shell_flush_probe, libp2p_shell_flush
.endif

/* libp2p_shell_move(job, empty, state) -> status. Move the unsent suffix to byte zero. */
LOCAL_FUNCTION libp2p_shell_move
    UNWIND_END_PROLOGUE
    COPY_BODY
END_FUNCTION libp2p_shell_move
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_move_probe
    .set libp2p_shell_move_probe, libp2p_shell_move
.endif

/* libp2p_shell_move_any(job, source, state) -> status. Append a disjoint SEND payload. */
LOCAL_FUNCTION libp2p_shell_move_any
    UNWIND_END_PROLOGUE
    COPY_BODY
END_FUNCTION libp2p_shell_move_any
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_move_any_probe
    .set libp2p_shell_move_any_probe, libp2p_shell_move_any
.endif

/*
 * libp2p_shell_listen(context, addr, result) -> status: a listening TCP
 * socket bound to the address (port 0: any); result gets 0 and the bound
 * address, or the OS error.
 * rbx context, rbp addr, r12 result, r13 family, r14 socket, r15 error.
 */
FUNCTION libp2p_shell_listen
    SENTER  FRAME_BIG
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    xor     %eax, %eax
    mov     %rax, (%r12)
    mov     %rax, 8(%r12)
    mov     %rax, 16(%r12)
    mov     %rax, 24(%r12)
    mov     %rax, 32(%r12)
    mov     $OS_EINVAL, %r15d
    cmpq    $LIBP2P_SH_MAX_LISTEN, LIBP2P_SH_LISTENERS(%rbx)
    jae     80f
    mov     $OS_AF_INET, %edi
    cmpq    $6, LIBP2P_ADDR_FAMILY(%rbp)
    jne     1f
    mov     $OS_AF_INET6, %edi
1:  mov     %rdi, %r13
    OS_SOCKET
    test    %rax, %rax
    js      81f
    mov     %rax, %r14
    movq    $1, L_ONE(%rsp)
    mov     %r14, %rdi
    mov     $OS_SOL_SOCKET, %esi
    mov     $OS_SO_LISTEN, %edx
    lea     L_ONE(%rsp), %r10
    mov     $4, %r8d
    SYSCALL SYS_SETSOCKOPT
    cmp     $OS_AF_INET6, %r13
    jne     2f
    movq    $1, L_ONE(%rsp)
    mov     %r14, %rdi
    mov     $OS_IPPROTO_IPV6, %esi
    mov     $OS_IPV6_V6ONLY, %edx
    lea     L_ONE(%rsp), %r10
    mov     $4, %r8d
    SYSCALL SYS_SETSOCKOPT
2:
    mov     %rbp, %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    call    libp2p_shell_sockaddr
    mov     %r14, %rdi
    lea     L_SA(%rsp), %rsi
    mov     L_SALEN(%rsp), %rdx
    SYSCALL SYS_BIND
    test    %rax, %rax
    js      82f
    mov     %r14, %rdi
    mov     $1024, %esi
    SYSCALL SYS_LISTEN
    test    %rax, %rax
    js      82f
    movq    $128, L_SALEN(%rsp)
    mov     %r14, %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    SYSCALL SYS_GETSOCKNAME
    test    %rax, %rax
    js      82f
    lea     L_SA(%rsp), %rdi
    lea     L_SALEN(%rsp), %rsi
    lea     LIBP2P_LR_ADDR(%r12), %rdx
    call    libp2p_shell_address
    mov     LIBP2P_SH_LISTENERS(%rbx), %rax
    mov     %r14, LIBP2P_SH_LISTEN(%rbx,%rax,8)
    add     $1, %rax
    mov     %rax, LIBP2P_SH_LISTENERS(%rbx)
    jmp     90f
81: neg     %rax
    mov     %rax, %r15
    jmp     80f
82:
    neg     %rax
    mov     %rax, %r15
    mov     %r14, %rdi
    SYSCALL SYS_CLOSE
80: mov     %r15, (%r12)
90: xor     %eax, %eax
    SLEAVE  FRAME_BIG
END_FUNCTION libp2p_shell_listen
    /* Preserve the reviewed displacements of following shell calls. */
    .space 16

/*
 * libp2p_shell_bind(context, addr, result) -> status: a non-blocking UDP
 * socket bound to the address (port 0: any), IPv6 only for an IPv6
 * address, with send and receive buffers of LIBP2P_UDP_BUFFER bytes asked
 * for; result gets 0, its socket ID and the bound address, or the OS error.
 * rbx context, rbp addr, r12 result, r13 family, r14 socket, r15 error.
 */
FUNCTION libp2p_shell_bind
    SENTER  FRAME_BIG
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    xor     %eax, %eax
    mov     %rax, (%r12)
    mov     %rax, 8(%r12)
    mov     %rax, 16(%r12)
    mov     %rax, 24(%r12)
    mov     %rax, 32(%r12)
    mov     %rax, 40(%r12)
    mov     $OS_EINVAL, %r15d
    cmpq    $LIBP2P_SH_MAX_UDP, LIBP2P_SH_UDPS(%rbx)
    jae     80f
    mov     $OS_AF_INET, %edi
    cmpq    $6, LIBP2P_ADDR_FAMILY(%rbp)
    jne     1f
    mov     $OS_AF_INET6, %edi
1:  mov     %rdi, %r13
    OS_UDP_SOCKET
    test    %rax, %rax
    js      81f
    mov     %rax, %r14
    cmp     $OS_AF_INET6, %r13
    jne     2f
    movq    $1, L_ONE(%rsp)
    mov     %r14, %rdi
    mov     $OS_IPPROTO_IPV6, %esi
    mov     $OS_IPV6_V6ONLY, %edx
    lea     L_ONE(%rsp), %r10
    mov     $4, %r8d
    SYSCALL SYS_SETSOCKOPT
2:
    movq    $LIBP2P_UDP_BUFFER, L_ONE(%rsp)
    mov     %r14, %rdi
    mov     $OS_SOL_SOCKET, %esi
    mov     $OS_SO_RCVBUF, %edx
    lea     L_ONE(%rsp), %r10
    mov     $4, %r8d
    SYSCALL SYS_SETSOCKOPT
    movq    $LIBP2P_UDP_BUFFER, L_ONE(%rsp)
    mov     %r14, %rdi
    mov     $OS_SOL_SOCKET, %esi
    mov     $OS_SO_SNDBUF, %edx
    lea     L_ONE(%rsp), %r10
    mov     $4, %r8d
    SYSCALL SYS_SETSOCKOPT
    mov     %rbp, %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    call    libp2p_shell_sockaddr
    mov     %r14, %rdi
    lea     L_SA(%rsp), %rsi
    mov     L_SALEN(%rsp), %rdx
    SYSCALL SYS_BIND
    test    %rax, %rax
    js      82f
    movq    $128, L_SALEN(%rsp)
    mov     %r14, %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    SYSCALL SYS_GETSOCKNAME
    test    %rax, %rax
    js      82f
    lea     L_SA(%rsp), %rdi
    lea     L_SALEN(%rsp), %rsi
    lea     LIBP2P_BR_ADDR(%r12), %rdx
    call    libp2p_shell_address
    mov     LIBP2P_SH_UDPS(%rbx), %rax
    mov     %rax, LIBP2P_BR_SOCKET(%r12)
    mov     %r14, LIBP2P_SH_UDP(%rbx,%rax,8)
    add     $1, %rax
    mov     %rax, LIBP2P_SH_UDPS(%rbx)
    jmp     90f
81: neg     %rax
    mov     %rax, %r15
    jmp     80f
82:
    neg     %rax
    mov     %rax, %r15
    mov     %r14, %rdi
    SYSCALL SYS_CLOSE
80: mov     %r15, (%r12)
90: xor     %eax, %eax
    SLEAVE  FRAME_BIG
END_FUNCTION libp2p_shell_bind
    /* Preserve the reviewed displacements of following shell calls. */
    .space 16

/* libp2p_shell_udp_read(context, events, index) -> status.
 * Read the socket number through the index pointer. Reserve a complete
 * datagram before recvfrom. Publish only after converting the sender.
 * A failed receive or an invalid sender stops this drain. */
LOCAL_FUNCTION libp2p_shell_udp_read
    SENTER  FRAME_BIG
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (%rdx), %r12
    mov     LIBP2P_SH_UDP(%rbx,%r12,8), %r13
1:  mov     LIBP2P_BL_SIZE(%rbp), %rax
    sub     LIBP2P_BL_OFFSET(%rbp), %rax
    sub     LIBP2P_BL_COUNT(%rbp), %rax
    cmp     $(LIBP2P_EV_DG_DATA + LIBP2P_UDP_RECEIVE), %rax
    jb      9f
    mov     LIBP2P_BL_OFFSET(%rbp), %r14
    add     LIBP2P_BL_COUNT(%rbp), %r14
    add     %rbp, %r14
    movq    $128, L_SALEN(%rsp)
    mov     %r13, %rdi
    lea     LIBP2P_EV_DG_DATA(%r14), %rsi
    mov     $LIBP2P_UDP_RECEIVE, %edx
    lea     L_SA(%rsp), %r8
    lea     L_SALEN(%rsp), %r9
    OS_RECVFROM
    cmp     $LIBP2P_UDP_RECEIVE, %rax
    ja      9f
    mov     %rax, %r15
    lea     L_SA(%rsp), %rdi
    lea     L_SALEN(%rsp), %rsi
    lea     LIBP2P_EV_DG_ADDR(%r14), %rdx
    call    libp2p_shell_address
    test    %rax, %rax
    jnz     9f
    lea     (LIBP2P_EV_DG_DATA + 7)(%r15), %rax
    and     $-8, %rax
    mov     %rax, LIBP2P_EV_SIZE(%r14)
    movq    $LIBP2P_EVENT_DATAGRAM, LIBP2P_EV_KIND(%r14)
    mov     %r12, LIBP2P_EV_DG_SOCKET(%r14)
    mov     %r15, LIBP2P_EV_DG_COUNT(%r14)
    add     %rax, LIBP2P_BL_COUNT(%rbp)
    jmp     1b
9:  xor     %eax, %eax
    SLEAVE  FRAME_BIG
END_FUNCTION libp2p_shell_udp_read
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_udp_read_probe
    .set libp2p_shell_udp_read_probe, libp2p_shell_udp_read
.endif

/*
 * libp2p_shell_perform(context, actions, events) -> status: does the shell
 * actions of a step in order: DIAL, ADOPT, REFUSE, SEND, CLOSE and
 * SEND_DATAGRAM; results known at once go to events (CONNECTED, DIAL_FAILED,
 * SENT, CLOSED). Other kinds are the application's.
 * rbx context, rbp events, r12 action, r13 end, r14 entry, r15 a socket, a
 * count or an error.
 */
FUNCTION libp2p_shell_perform
    SENTER  FRAME_BIG
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     LIBP2P_BL_OFFSET(%rsi), %r12
    add     %rsi, %r12
    mov     LIBP2P_BL_COUNT(%rsi), %r13
    add     %r12, %r13
1:  cmp     %r13, %r12
    jae     90f
    mov     LIBP2P_ACT_KIND(%r12), %rax
    cmp     $LIBP2P_ACTION_DIAL, %rax
    jne     20f

    /* DIAL */
    mov     %rbx, %rdi
    lea     LIBP2P_ACT_CONN(%r12), %rsi
    lea     L_SA(%rsp), %rdx
    call    libp2p_shell_entry
    mov     L_SA(%rsp), %rax
    test    %rax, %rax
    jz      80f
    lea     (%rbx,%rax), %r14
    cmpq    $0, LIBP2P_SE_STATE(%r14)
    je      11f
    mov     LIBP2P_SE_SOCKET(%r14), %rdi    /* a stale socket in the slot */
    OS_CLOSE
11: mov     LIBP2P_ACT_CONN(%r12), %rax
    mov     %rax, LIBP2P_SE_HANDLE(%r14)
    movq    $0, LIBP2P_SE_LEN(%r14)
    movq    $0, LIBP2P_SE_STATE(%r14)
    movq    $NONE_SOCKET, LIBP2P_SE_SOCKET(%r14)
    mov     $OS_AF_INET, %edi
    mov     $OS_AF_INET6, %eax
    cmpq    $6, (LIBP2P_ACT_DIAL_ADDR + LIBP2P_ADDR_FAMILY)(%r12)
    cmove   %rax, %rdi
    OS_SOCKET
    IF_ERROR_NEG 15f
    mov     %rax, LIBP2P_SE_SOCKET(%r14)
    mov     %rax, %rdi
    mov     $OS_IPPROTO_TCP, %esi
    mov     $OS_TCP_NODELAY, %edx
    OS_SETSOCKOPT_ONE
    lea     LIBP2P_ACT_DIAL_ADDR(%r12), %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    call    libp2p_shell_sockaddr
    mov     L_SALEN(%rsp), %rdx
    mov     LIBP2P_SE_SOCKET(%r14), %rdi
    lea     L_SA(%rsp), %rsi
    OS_CONNECT
    IF_INPROGRESS 13f
    IF_ERROR_NEG 14f
    movq    $2, LIBP2P_SE_STATE(%r14)       /* connected at once */
    mov     %rbp, %rdi
    mov     $LIBP2P_EVENT_CONNECTED, %esi
    mov     LIBP2P_SE_HANDLE(%r14), %rdx
    xor     %ecx, %ecx
    EMIT_CONN_EVENT
    jmp     80f
13: movq    $1, LIBP2P_SE_STATE(%r14)
    jmp     80f
14: mov     %rax, %r15
    mov     LIBP2P_SE_SOCKET(%r14), %rdi
    OS_CLOSE
    movq    $NONE_SOCKET, LIBP2P_SE_SOCKET(%r14)
    mov     %r15, %rax
15: neg     %rax
    mov     %rax, %rcx
    mov     %rbp, %rdi
    mov     $LIBP2P_EVENT_DIAL_FAILED, %esi
    mov     LIBP2P_ACT_CONN(%r12), %rdx
    EMIT_CONN_EVENT
    jmp     80f

    /* ADOPT and REFUSE: the accepted socket of the token. */
20: cmp     $LIBP2P_ACTION_ADOPT, %rax
    je      21f
    cmp     $LIBP2P_ACTION_REFUSE, %rax
    jne     30f
21: mov     LIBP2P_ACT_TOKEN(%r12), %rcx
    lea     LIBP2P_SH_FIXED(%rbx), %rdx
    xor     %r8d, %r8d
22: cmp     $LIBP2P_SHELL_ACCEPTING, %r8
    jae     80f
    cmp     (%rdx,%r8,8), %rcx
    je      23f
    inc     %r8
    jmp     22b
23: movq    $NONE_SOCKET, (%rdx,%r8,8)
    mov     %rcx, %r15
    cmpq    $LIBP2P_ACTION_REFUSE, LIBP2P_ACT_KIND(%r12)
    je      24f
    mov     %rbx, %rdi
    lea     LIBP2P_ACT_ADOPT_CONN(%r12), %rsi
    lea     L_SA(%rsp), %rdx
    call    libp2p_shell_entry
    mov     L_SA(%rsp), %rax
    test    %rax, %rax
    jz      24f
    lea     (%rbx,%rax), %r14
    cmpq    $0, LIBP2P_SE_STATE(%r14)
    je      25f
    mov     LIBP2P_SE_SOCKET(%r14), %rdi
    OS_CLOSE
25: mov     %r15, LIBP2P_SE_SOCKET(%r14)
    mov     LIBP2P_ACT_ADOPT_CONN(%r12), %rax
    mov     %rax, LIBP2P_SE_HANDLE(%r14)
    movq    $2, LIBP2P_SE_STATE(%r14)
    movq    $0, LIBP2P_SE_LEN(%r14)
    jmp     80f
24: mov     %r15, %rdi
    OS_CLOSE
    jmp     80f

    /* SEND: into the send buffer, then write what the socket takes. */
30: cmp     $LIBP2P_ACTION_SEND, %rax
    jne     40f
    mov     %rbx, %rdi
    lea     LIBP2P_ACT_CONN(%r12), %rsi
    lea     L_SA(%rsp), %rdx
    call    libp2p_shell_entry
    mov     L_SA(%rsp), %rax
    test    %rax, %rax
    jz      80f
    lea     (%rbx,%rax), %r14
    cmpq    $2, LIBP2P_SE_STATE(%r14)
    jne     80f
    mov     LIBP2P_SE_HANDLE(%r14), %rax
    cmp     LIBP2P_ACT_CONN(%r12), %rax
    jne     80f
    mov     LIBP2P_ACT_SEND_COUNT(%r12), %r15
    mov     LIBP2P_SH_BUFFER(%rbx), %rax
    sub     LIBP2P_SE_LEN(%r14), %rax
    cmp     %rax, %r15
    jbe     31f
    mov     %r14, %rdi                      /* more than the buffer holds: the connection ends */
    mov     %rbp, %rsi
    mov     $OS_EINVAL, %edx
    mov     %rdx, LOC(%rsp)
    lea     LOC(%rsp), %rdx
    call    libp2p_shell_drop
    jmp     80f
31: lea     LOC(%rsp), %rdi                 /* append job for a SEND action */
    movq    $0, (%rdi)
    mov     %r15, 8(%rdi)
    mov     LIBP2P_SH_BUFFER(%rbx), %rax
    mov     %rax, 16(%rdi)
    movq    $0, 24(%rdi)
    mov     LIBP2P_SE_LEN(%r14), %rax
    mov     %rax, 32(%rdi)
    mov     %r15, 40(%rdi)
    lea     LIBP2P_ACT_SEND_DATA(%r12), %rsi
    lea     LIBP2P_SE_DATA(%r14), %rdx
    call    libp2p_shell_move_any
    add     %r15, LIBP2P_SE_LEN(%r14)
    mov     %r14, %rdi
    mov     %rbp, %rsi
    call    libp2p_shell_flush
    jmp     80f

    /* CLOSE */
40: cmp     $LIBP2P_ACTION_CLOSE, %rax
    jne     50f
    mov     %rbx, %rdi
    lea     LIBP2P_ACT_CONN(%r12), %rsi
    lea     L_SA(%rsp), %rdx
    call    libp2p_shell_entry
    mov     L_SA(%rsp), %rax
    test    %rax, %rax
    jz      80f
    lea     (%rbx,%rax), %r14
    cmpq    $0, LIBP2P_SE_STATE(%r14)
    je      41f
    mov     LIBP2P_SE_HANDLE(%r14), %rax
    cmp     LIBP2P_ACT_CONN(%r12), %rax
    jne     41f
    mov     %r14, %rdi
    mov     %rbp, %rsi
    xor     %edx, %edx
    mov     %rdx, LOC(%rsp)
    lea     LOC(%rsp), %rdx
    call    libp2p_shell_drop
    jmp     80f
41: mov     %rbp, %rdi                      /* no socket: CLOSED all the same */
    mov     $LIBP2P_EVENT_CLOSED, %esi
    mov     LIBP2P_ACT_CONN(%r12), %rdx
    xor     %ecx, %ecx
    EMIT_CONN_EVENT
    jmp     80f

    /* SEND_DATAGRAM: sendto on the UDP socket of its ID; a datagram the OS does not take is lost, as UDP allows. */
50: cmp     $LIBP2P_ACTION_SEND_DATAGRAM, %rax
    jne     80f
    mov     LIBP2P_ACT_DG_SOCKET(%r12), %rax
    cmp     LIBP2P_SH_UDPS(%rbx), %rax
    jae     80f
    mov     LIBP2P_SH_UDP(%rbx,%rax,8), %r15
    lea     LIBP2P_ACT_DG_ADDR(%r12), %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    call    libp2p_shell_sockaddr
    mov     L_SALEN(%rsp), %r9
    mov     %r15, %rdi
    lea     LIBP2P_ACT_DG_DATA(%r12), %rsi
    mov     LIBP2P_ACT_DG_COUNT(%r12), %rdx
    lea     L_SA(%rsp), %r8
    OS_SENDTO
80: add     LIBP2P_ACT_SIZE(%r12), %r12
    jmp     1b
90: xor     %eax, %eax
    SLEAVE  FRAME_BIG
END_FUNCTION libp2p_shell_perform

/*
 * libp2p_shell_wait(context, timeout, events) -> status: waits up to
 * timeout ms (a u64) for socket activity, then gives events: ACCEPTED for
 * new connections (up to 16 waiting for ADOPT), CONNECTED or DIAL_FAILED
 * when a dial ends, SENT as buffered bytes go out, RECEIVED with what a
 * socket holds (at most 65536 bytes, while the event list has room),
 * CLOSED when a socket ends, and DATAGRAM for each datagram of a UDP socket.
 * rbx context, rbp events, r12 poll array, r13 poll count, r14 i, r15
 * entry; L_S0 listeners, L_S1 the timeout then the revents, L_S2 a size or
 * an error, L_S3 the event.
 */
FUNCTION libp2p_shell_wait
    SENTER  FRAME_BIG
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     (%rsi), %rax                    /* timeout */
    mov     %rax, L_S1(%rsp)
    mov     LIBP2P_SH_POLL(%rbx), %r12
    add     %rbx, %r12
    xor     %r13d, %r13d
    xor     %r14d, %r14d                    /* listeners */
1:  cmp     LIBP2P_SH_LISTENERS(%rbx), %r14
    jae     2f
    mov     LIBP2P_SH_LISTEN(%rbx,%r14,8), %rdi
    mov     $OS_POLLIN, %esi
    mov     %rdi, L_SA(%rsp)
    mov     %rsi, (L_SA + 8)(%rsp)
    mov     %r13, (L_SA + 16)(%rsp)
    lea     L_SA(%rsp), %rdi
    lea     (L_SA + 8)(%rsp), %rsi
    lea     (L_SA + 16)(%rsp), %rdx
    mov     %r12, %rcx
    call    libp2p_shell_poll_set
    inc     %r13
    inc     %r14
    jmp     1b
2:  xor     %r14d, %r14d                    /* connections */
3:  cmp     LIBP2P_SH_CAPACITY(%rbx), %r14
    jae     5f
    mov     LIBP2P_SH_STRIDE(%rbx), %r15
    imul    %r14, %r15
    add     LIBP2P_SH_ENTRIES(%rbx), %r15
    add     %rbx, %r15
    mov     LIBP2P_SE_STATE(%r15), %rax
    mov     $NONE_SOCKET, %rdi              /* a free slot polls no socket */
    xor     %esi, %esi
    test    %rax, %rax
    jz      4f
    mov     LIBP2P_SE_SOCKET(%r15), %rdi
    mov     $OS_POLLOUT, %esi
    cmp     $1, %rax
    je      4f
    mov     $OS_POLLIN, %esi
    cmpq    $0, LIBP2P_SE_LEN(%r15)
    je      4f
    or      $OS_POLLOUT, %esi
4:  mov     %rdi, L_SA(%rsp)
    mov     %rsi, (L_SA + 8)(%rsp)
    mov     %r13, (L_SA + 16)(%rsp)
    lea     L_SA(%rsp), %rdi
    lea     (L_SA + 8)(%rsp), %rsi
    lea     (L_SA + 16)(%rsp), %rdx
    mov     %r12, %rcx
    call    libp2p_shell_poll_set
    inc     %r13
    inc     %r14
    jmp     3b
5:  xor     %r14d, %r14d                    /* UDP sockets */
51: cmp     LIBP2P_SH_UDPS(%rbx), %r14
    jae     52f
    mov     LIBP2P_SH_UDP(%rbx,%r14,8), %rdi
    mov     $OS_POLLIN, %esi
    mov     %rdi, L_SA(%rsp)
    mov     %rsi, (L_SA + 8)(%rsp)
    mov     %r13, (L_SA + 16)(%rsp)
    lea     L_SA(%rsp), %rdi
    lea     (L_SA + 8)(%rsp), %rsi
    lea     (L_SA + 16)(%rsp), %rdx
    mov     %r12, %rcx
    call    libp2p_shell_poll_set
    inc     %r13
    inc     %r14
    jmp     51b
52: mov     %r12, %rdi
    mov     %r13, %rsi
    mov     L_S1(%rsp), %rdx
    OS_POLL
    IF_ERROR_NEG 90f
    test    %rax, %rax
    jz      90f

    /* Listeners: accept while there is room. */
    xor     %r14d, %r14d
6:  cmp     LIBP2P_SH_LISTENERS(%rbx), %r14
    jae     7f
    mov     %r14, %rdi
    mov     %r12, %rsi
    mov     %rdi, L_SA(%rsp)
    lea     L_SA(%rsp), %rdi
    lea     (L_SA + 8)(%rsp), %rdx
    call    libp2p_shell_poll_events
    mov     (L_SA + 8)(%rsp), %rax
    test    $OS_POLLIN, %eax
    jz      61f
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     LIBP2P_SH_LISTEN(%rbx,%r14,8), %rdx
    call    libp2p_shell_accept
61: inc     %r14
    jmp     6b

    /* Connections. */
7:  mov     LIBP2P_SH_LISTENERS(%rbx), %rax
    mov     %rax, L_S0(%rsp)
    xor     %r14d, %r14d
8:  cmp     LIBP2P_SH_CAPACITY(%rbx), %r14
    jae     91f
    mov     LIBP2P_SH_STRIDE(%rbx), %r15
    imul    %r14, %r15
    add     LIBP2P_SH_ENTRIES(%rbx), %r15
    add     %rbx, %r15
    mov     L_S0(%rsp), %rdi
    add     %r14, %rdi
    mov     %r12, %rsi
    mov     %rdi, L_SA(%rsp)
    lea     L_SA(%rsp), %rdi
    lea     (L_SA + 8)(%rsp), %rdx
    call    libp2p_shell_poll_events
    mov     (L_SA + 8)(%rsp), %rax
    mov     %rax, L_S1(%rsp)
    test    %rax, %rax
    jz      89f
    mov     LIBP2P_SE_STATE(%r15), %rcx
    test    %rcx, %rcx
    jz      89f
    cmp     $1, %rcx
    jne     81f
    mov     LIBP2P_SE_SOCKET(%r15), %rdi    /* a dial ended */
    OS_SOCKET_ERROR
    test    %rax, %rax
    jnz     80f
    movq    $2, LIBP2P_SE_STATE(%r15)
    mov     %rbp, %rdi
    mov     $LIBP2P_EVENT_CONNECTED, %esi
    mov     LIBP2P_SE_HANDLE(%r15), %rdx
    xor     %ecx, %ecx
    EMIT_CONN_EVENT
    jmp     89f
80: mov     %rax, L_S2(%rsp)
    mov     LIBP2P_SE_SOCKET(%r15), %rdi
    OS_CLOSE
    movq    $NONE_SOCKET, LIBP2P_SE_SOCKET(%r15)
    movq    $0, LIBP2P_SE_STATE(%r15)
    mov     %rbp, %rdi
    mov     $LIBP2P_EVENT_DIAL_FAILED, %esi
    mov     LIBP2P_SE_HANDLE(%r15), %rdx
    mov     L_S2(%rsp), %rcx
    EMIT_CONN_EVENT
    jmp     89f
81: testq   $OS_POLLOUT, L_S1(%rsp)
    jz      82f
    mov     %r15, %rdi
    mov     %rbp, %rsi
    call    libp2p_shell_flush
    cmpq    $0, LIBP2P_SE_STATE(%r15)
    je      89f
82: testq   $(OS_POLLIN | OS_POLLHUP | OS_POLLERR), L_S1(%rsp)
    jz      89f
    mov     %rbp, %rdi                      /* read into a RECEIVED event */
    lea     L_SA(%rsp), %rsi
    call    libp2p_shell_room
    mov     L_SA(%rsp), %rax
    sub     $(LIBP2P_EV_DATA + 8), %rax
    jbe     89f
    mov     $LIBP2P_RECEIVE_MAX, %ecx
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     %rax, L_S2(%rsp)
    mov     LIBP2P_BL_OFFSET(%rbp), %rcx
    add     LIBP2P_BL_COUNT(%rbp), %rcx
    add     %rbp, %rcx                      /* the event, not yet in the list */
    mov     %rcx, L_S3(%rsp)
    mov     LIBP2P_SE_SOCKET(%r15), %rdi
    lea     LIBP2P_EV_DATA(%rcx), %rsi
    mov     %rax, %rdx
    OS_RECV
    IF_WOULDBLOCK 89f
    IF_ERROR_NEG 83f
    test    %rax, %rax
    jz      84f
    mov     L_S3(%rsp), %rcx
    lea     (LIBP2P_EV_DATA + 7)(%rax), %rdx
    and     $-8, %rdx
    mov     %rdx, LIBP2P_EV_SIZE(%rcx)
    movq    $LIBP2P_EVENT_RECEIVED, LIBP2P_EV_KIND(%rcx)
    mov     LIBP2P_SE_HANDLE(%r15), %r8
    mov     %r8, LIBP2P_EV_CONN(%rcx)
    mov     %rax, LIBP2P_EV_COUNT(%rcx)
    add     %rdx, LIBP2P_BL_COUNT(%rbp)
    jmp     89f
83: neg     %rax
    mov     %rax, %rdx
    jmp     85f
84: xor     %edx, %edx                      /* the peer closed */
85: mov     %r15, %rdi
    mov     %rbp, %rsi
    mov     %rdx, LOC(%rsp)
    lea     LOC(%rsp), %rdx
    call    libp2p_shell_drop
89: inc     %r14
    jmp     8b

    /* UDP sockets: their datagrams. */
91: xor     %r14d, %r14d
92: cmp     LIBP2P_SH_UDPS(%rbx), %r14
    jae     90f
    mov     L_S0(%rsp), %rdi
    add     LIBP2P_SH_CAPACITY(%rbx), %rdi
    add     %r14, %rdi
    mov     %r12, %rsi
    mov     %rdi, L_SA(%rsp)
    lea     L_SA(%rsp), %rdi
    lea     (L_SA + 8)(%rsp), %rdx
    call    libp2p_shell_poll_events
    mov     (L_SA + 8)(%rsp), %rax
    test    $(OS_POLLIN | OS_POLLHUP | OS_POLLERR), %eax
    jz      93f
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r14, L_SA(%rsp)
    lea     L_SA(%rsp), %rdx
    call    libp2p_shell_udp_read
93: inc     %r14
    jmp     92b
90: xor     %eax, %eax
    SLEAVE  FRAME_BIG
END_FUNCTION libp2p_shell_wait

/* libp2p_shell_accept(context, events, listener) -> status.
 * The listener pointer names its entry in the context. Reserve the first
 * free pending slot and a complete event before accepting a connection.
 * Clear the address words in case the OS supplies an unknown family. */
LOCAL_FUNCTION libp2p_shell_accept
    SENTER  FRAME_BIG
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (%rdx), %r12
    mov     LIBP2P_BL_SIZE(%rbp), %rax
    sub     LIBP2P_BL_OFFSET(%rbp), %rax
    sub     LIBP2P_BL_COUNT(%rbp), %rax
    cmp     $LIBP2P_EV_ACCEPTED_SIZE, %rax
    jb      9f
    mov     LIBP2P_BL_OFFSET(%rbp), %r14
    add     LIBP2P_BL_COUNT(%rbp), %r14
    add     %rbp, %r14
    lea     LIBP2P_SH_FIXED(%rbx), %r13
    mov     $LIBP2P_SHELL_ACCEPTING, %r15d
1:  mov     (%r13), %rax
    cmp     $NONE_SOCKET, %rax
    je      2f
    add     $8, %r13
    sub     $1, %r15
    jne     1b
    jmp     9f
2:  movq    $128, L_SALEN(%rsp)
    mov     %r12, %rdi
    lea     L_SA(%rsp), %rsi
    lea     L_SALEN(%rsp), %rdx
    OS_ACCEPT
    test    %rax, %rax
    js      9f
    mov     %rax, %r15
    movq    $1, L_ONE(%rsp)
    mov     %r15, %rdi
    mov     $OS_IPPROTO_TCP, %esi
    mov     $OS_TCP_NODELAY, %edx
    mov     $4, %r8d
    lea     L_ONE(%rsp), %r10
    SYSCALL SYS_SETSOCKOPT
    xor     %eax, %eax
    mov     %rax, 24(%r14)
    mov     %rax, 32(%r14)
    mov     %rax, 40(%r14)
    mov     %rax, 48(%r14)
    lea     L_SA(%rsp), %rdi
    lea     L_SALEN(%rsp), %rsi
    lea     LIBP2P_EV_ACCEPTED_ADDR(%r14), %rdx
    call    libp2p_shell_address
    mov     %r15, (%r13)
    movq    $LIBP2P_EV_ACCEPTED_SIZE, LIBP2P_EV_SIZE(%r14)
    movq    $LIBP2P_EVENT_ACCEPTED, LIBP2P_EV_KIND(%r14)
    mov     %r15, LIBP2P_EV_TOKEN(%r14)
    addq    $LIBP2P_EV_ACCEPTED_SIZE, LIBP2P_BL_COUNT(%rbp)
9:  xor     %eax, %eax
    SLEAVE  FRAME_BIG
END_FUNCTION libp2p_shell_accept
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_accept_probe
    .set libp2p_shell_accept_probe, libp2p_shell_accept
.endif

/* libp2p_shell_close(context) -> status: closes every socket. */
FUNCTION libp2p_shell_close
    sub     $72, %rsp
    UNWIND_ALLOC 72
    UNWIND_END_PROLOGUE
    mov     %rdi, 32(%rsp)
    movq    $0, LIBP2P_SH_LISTENERS(%rdi)
    movq    $0, LIBP2P_SH_UDPS(%rdi)
    lea     LIBP2P_SH_LISTEN(%rdi), %rsi
    mov     $24, %ecx
    xor     %edx, %edx
1:  mov     (%rsi), %rdi
    movq    $NONE_SOCKET, (%rsi)
    cmp     $0, %rdx
    jne     3f
    add     $8, %rsi
    cmp     $21, %rcx
    jne     4f
    add     $32, %rsi                      /* skip startup, poll, entries, UDP count */
    jmp     4f
3:  movq    $0, LIBP2P_SE_STATE(%rsi)
    add     %rdx, %rsi
4:  cmp     $NONE_SOCKET, %rdi
    je      5f
    mov     %rsi, 40(%rsp)
    mov     %rcx, 48(%rsp)
    mov     %rdx, 56(%rsp)
    OS_CLOSE
    mov     40(%rsp), %rsi
    mov     48(%rsp), %rcx
    mov     56(%rsp), %rdx
5:  sub     $1, %rcx
    jne     1b
    mov     32(%rsp), %rdi
    cmp     $0, %rdx
    jne     6f
    mov     LIBP2P_SH_ENTRIES(%rdi), %rsi
    add     %rdi, %rsi
    mov     LIBP2P_SH_CAPACITY(%rdi), %rcx
    mov     LIBP2P_SH_STRIDE(%rdi), %rdx
    jmp     1b
6:  xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $72, %rsp
    UNWIND_FREE 72
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_close

/* ---------------------------------------------------------------- Poll entries, clock */

/* libp2p_shell_poll_set(&socket, &events, &index, array) -> status. */
LOCAL_FUNCTION libp2p_shell_poll_set
    UNWIND_END_PROLOGUE
    mov     (%rdx), %rdx
    lea     (%rcx,%rdx,8), %rcx
    mov     (%rdi), %edi
    mov     %edi, (%rcx)
    movzwl  (%rsi), %esi
    movw    %si, 4(%rcx)
    movw    $0, 6(%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_shell_poll_set
.ifdef LIBP2P_TEST_SHELL_ROOM
    .globl libp2p_shell_room_probe
    .set libp2p_shell_room_probe, libp2p_shell_room
.endif

.ifdef LIBP2P_TEST_SHELL_POLL_SET
    .globl libp2p_shell_poll_set_probe
    .set libp2p_shell_poll_set_probe, libp2p_shell_poll_set
.endif

/* libp2p_shell_poll_events(index, array, output) -> status. A leaf. */
LOCAL_FUNCTION libp2p_shell_poll_events
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdi
    movzwl  6(%rsi,%rdi,8), %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_shell_poll_events
.ifdef LIBP2P_TEST_SHELL_POLL_EVENTS
    .globl libp2p_shell_poll_events_probe
    .set libp2p_shell_poll_events_probe, libp2p_shell_poll_events
.endif

/* libp2p_shell_clock(tick) -> status.
 * Read both clocks before requesting entropy. The 32-byte entropy area
 * doubles as temporary clock storage until the final native write.
 * A failed invocation leaves the output invalid. */
FUNCTION libp2p_shell_clock
    mov     %rdi, %r9
    mov     $OS_CLOCK_MONOTONIC, %edi
    lea     LIBP2P_TICK_ENTROPY(%r9), %rsi
    SYSCALL SYS_CLOCK_GETTIME
    test    %rax, %rax
    jnz     8f
    mov     LIBP2P_TICK_ENTROPY(%r9), %rax
    mov     $1000000, %ecx
    mul     %rcx
    mov     %rax, %r8
    mov     (LIBP2P_TICK_ENTROPY + 8)(%r9), %rax
    xor     %edx, %edx
    mov     $1000, %ecx
    div     %rcx
    add     %r8, %rax
    mov     %rax, LIBP2P_TICK_US(%r9)
    xor     %edx, %edx
    div     %rcx
    mov     %rax, LIBP2P_TICK_NOW(%r9)
    xor     %edi, %edi
    lea     LIBP2P_TICK_ENTROPY(%r9), %rsi
    SYSCALL SYS_CLOCK_GETTIME
    test    %rax, %rax
    jnz     8f
    mov     LIBP2P_TICK_ENTROPY(%r9), %rax
    mov     %rax, LIBP2P_TICK_UNIX(%r9)
    lea     LIBP2P_TICK_ENTROPY(%r9), %rdi
    mov     $32, %esi
    xor     %edx, %edx
    SYSCALL SYS_GETRANDOM
    cmp     $32, %rax
    jne     8f
    xor     %eax, %eax
    ret
8:  mov     $LIBP2P_OS_ERROR, %eax
    ret
END_FUNCTION libp2p_shell_clock
