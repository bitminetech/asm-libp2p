/*
 * asm-libp2p shell for Linux on RISC-V: TCP and UDP sockets, the clock and random
 * bytes, through direct system calls. Requirements: docs/reference/shell.md.
 * Layouts: include/libp2p.inc.
 *
 * System calls: the number in a7, arguments in a0 to a5, "ecall"; a0 holds
 * the result, or minus the error number (-4095 to -1). The steps follow the
 * ARM64 shell one for one, with its x19-x28 as s1-s10 and x9-x15 as t0-t6.
 * 8-byte loads and stores only touch 8-byte aligned addresses.
 */
.set ISA_RISCV64, 1
.include "libp2p.inc"
.include "platform.inc"
.include "../asm/core/riscv64/copy.inc"

/* Linux numbers: asm-generic/unistd.h and the uapi headers. */
.set SYS_CLOSE, 57
.set SYS_PPOLL, 73
.set SYS_CLOCK_GETTIME, 113
.set SYS_SOCKET, 198
.set SYS_BIND, 200
.set SYS_LISTEN, 201
.set SYS_CONNECT, 203
.set SYS_GETSOCKNAME, 204
.set SYS_SENDTO, 206
.set SYS_RECVFROM, 207
.set SYS_SETSOCKOPT, 208
.set SYS_GETSOCKOPT, 209
.set SYS_ACCEPT4, 242
.set SYS_GETRANDOM, 278
.set OS_AF_INET, 2
.set OS_AF_INET6, 10
.set OS_SOCK_STREAM, 1
.set OS_SOCK_NONBLOCK, 0x800        /* O_NONBLOCK of asm-generic/fcntl.h */
.set OS_SOCK_CLOEXEC, 0x80000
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
.set POLL_SHIFT, 3                  /* struct pollfd: 8 bytes, fd at 0, events at 4, revents at 6 */

.set NONE_SOCKET, -1
.set FL, 112                        /* ra, s0-s11; locals at sp + FL */

.macro SYSCALL number
    li      a7, \number
    ecall
.endm

/* Branch to label when a0 is minus an error number (-4095 to -1). Uses t6. */
.macro IF_ERROR_NEG label
    li      t6, -4095
    bgeu    a0, t6, \label
.endm

/* Branch to label when the call would block. Uses t6. */
.macro IF_WOULDBLOCK label
    li      t6, -OS_EAGAIN
    beq     a0, t6, \label
.endm

/* Branch to label when a connect is in progress. Uses t6. */
.macro IF_INPROGRESS label
    li      t6, -OS_EINPROGRESS
    beq     a0, t6, \label
.endm

/* The family of a socket address of len bytes. */
.macro SET_FAMILY reg, base, len
    sh      \reg, 0(\base)
.endm

.macro GET_FAMILY reg, base
    lhu     \reg, 0(\base)
.endm

/* a0 = a non-blocking TCP socket of family a0, or minus the error. */
.macro OS_SOCKET
    li      a1, (OS_SOCK_STREAM | OS_SOCK_NONBLOCK | OS_SOCK_CLOEXEC)
    li      a2, 0
    SYSCALL SYS_SOCKET
.endm

/* setsockopt(a0, a1, a2) to the int 1 (at sp + FL + 152). */
.macro OS_SETSOCKOPT_ONE
    li      t0, 1
    sw      t0, (FL + 152)(sp)
    addi    a3, sp, (FL + 152)
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
.endm

/* a0 = a non-blocking UDP socket of family a0, or minus the error. */
.macro OS_UDP_SOCKET
    li      a1, (OS_SOCK_DGRAM | OS_SOCK_NONBLOCK | OS_SOCK_CLOEXEC)
    li      a2, 0
    SYSCALL SYS_SOCKET
.endm

/* setsockopt(a0, a1, a2) to the int value (at sp + FL + 152). */
.macro OS_SETSOCKOPT_INT value
    li      t0, \value
    sw      t0, (FL + 152)(sp)
    addi    a3, sp, (FL + 152)
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
.endm

/* sendto(a0, a1, a2, sockaddr a4, its length a5) without SIGPIPE or blocking. */
.macro OS_SENDTO
    li      a3, (OS_MSG_NOSIGNAL | OS_MSG_DONTWAIT)
    SYSCALL SYS_SENDTO
.endm

/* recvfrom(a0, a1, a2, sockaddr a4, its length a5) without blocking. */
.macro OS_RECVFROM
    li      a3, OS_MSG_DONTWAIT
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

/* sendto(a0, a1, a2) without SIGPIPE or blocking. */
.macro OS_SEND
    li      a3, (OS_MSG_NOSIGNAL | OS_MSG_DONTWAIT)
    li      a4, 0
    li      a5, 0
    SYSCALL SYS_SENDTO
.endm

/* recvfrom(a0, a1, a2) without blocking. */
.macro OS_RECV
    li      a3, OS_MSG_DONTWAIT
    li      a4, 0
    li      a5, 0
    SYSCALL SYS_RECVFROM
.endm

/* accept4(a0, a1, a2): the new socket non-blocking. */
.macro OS_ACCEPT
    li      a3, (OS_SOCK_NONBLOCK | OS_SOCK_CLOEXEC)
    SYSCALL SYS_ACCEPT4
.endm

.macro OS_CLOSE
    SYSCALL SYS_CLOSE
.endm

/* a0 = the pending error of socket a0 (SO_ERROR), 0 when none. Uses sp + FL + 136 and sp + FL + 144. */
.macro OS_SOCKET_ERROR
    sw      zero, (FL + 144)(sp)
    li      t0, 4
    sw      t0, (FL + 136)(sp)
    li      a1, OS_SOL_SOCKET
    li      a2, OS_SO_ERROR
    addi    a3, sp, (FL + 144)
    addi    a4, sp, (FL + 136)
    SYSCALL SYS_GETSOCKOPT
    li      t6, -4095
    bgeu    a0, t6, 1000f
    lwu     a0, (FL + 144)(sp)
    j       1001f
1000: neg   a0, a0
1001:
.endm

/* ppoll(a0, a1, timeout a2 ms) -> ready count or minus the error. Uses sp + FL. */
.macro OS_POLL
    li      t0, 1000
    divu    t1, a2, t0
    remu    t2, a2, t0
    li      t0, 1000000
    mul     t2, t2, t0
    sd      t1, FL(sp)
    sd      t2, (FL + 8)(sp)
    addi    a2, sp, FL
    li      a3, 0
    li      a4, 0
    SYSCALL SYS_PPOLL
.endm

/* Frame: ra, s0-s11, then locals at sp + FL. */
.macro SENTER locals
    addi    sp, sp, -(FL + \locals)
    UNWIND_ALLOC (FL + \locals)
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s0, 8(sp)
    UNWIND_SAVE s0, 8
    sd      s1, 16(sp)
    UNWIND_SAVE s1, 16
    sd      s2, 24(sp)
    UNWIND_SAVE s2, 24
    sd      s3, 32(sp)
    UNWIND_SAVE s3, 32
    sd      s4, 40(sp)
    UNWIND_SAVE s4, 40
    sd      s5, 48(sp)
    UNWIND_SAVE s5, 48
    sd      s6, 56(sp)
    UNWIND_SAVE s6, 56
    sd      s7, 64(sp)
    UNWIND_SAVE s7, 64
    sd      s8, 72(sp)
    UNWIND_SAVE s8, 72
    sd      s9, 80(sp)
    UNWIND_SAVE s9, 80
    sd      s10, 88(sp)
    UNWIND_SAVE s10, 88
    sd      s11, 96(sp)
    UNWIND_SAVE s11, 96
    UNWIND_END_PROLOGUE
.endm

.macro SLEAVE locals
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s0, 8(sp)
    UNWIND_RESTORE s0
    ld      s1, 16(sp)
    UNWIND_RESTORE s1
    ld      s2, 24(sp)
    UNWIND_RESTORE s2
    ld      s3, 32(sp)
    UNWIND_RESTORE s3
    ld      s4, 40(sp)
    UNWIND_RESTORE s4
    ld      s5, 48(sp)
    UNWIND_RESTORE s5
    ld      s6, 56(sp)
    UNWIND_RESTORE s6
    ld      s7, 64(sp)
    UNWIND_RESTORE s7
    ld      s8, 72(sp)
    UNWIND_RESTORE s8
    ld      s9, 80(sp)
    UNWIND_RESTORE s9
    ld      s10, 88(sp)
    UNWIND_RESTORE s10
    ld      s11, 96(sp)
    UNWIND_RESTORE s11
    addi    sp, sp, (FL + \locals)
    UNWIND_FREE (FL + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* rd = the low 16 bits of rs with their two bytes swapped. Uses tmp. */
.macro SWAP16 rd, rs, tmp
    andi    \tmp, \rs, 0xFF
    slli    \tmp, \tmp, 8
    srli    \rd, \rs, 8
    andi    \rd, \rd, 0xFF
    or      \rd, \rd, \tmp
.endm

/* ---------------------------------------------------------------- Addresses */

/* libp2p_shell_sockaddr(addr, sockaddr, &length): native address and byte length. */
LOCAL_FUNCTION libp2p_shell_sockaddr
    UNWIND_END_PROLOGUE
    ld      t0, LIBP2P_ADDR_FAMILY(a0)
    ld      t1, LIBP2P_ADDR_PORT(a0)
    SWAP16  t1, t1, t2
    sd      zero, 0(a1)
    sd      zero, 8(a1)
    sd      zero, 16(a1)
    sd      zero, 24(a1)
    li      t3, 6
    beq     t0, t3, 1f
    li      t2, OS_AF_INET
    SET_FAMILY t2, a1, 16
    sh      t1, 2(a1)
    lwu     t2, LIBP2P_ADDR_IP(a0)
    sw      t2, 4(a1)
    li      t2, 16
    sd      t2, 0(a2)
    li      a0, 0
    ret
1:  li      t2, OS_AF_INET6
    SET_FAMILY t2, a1, 28
    sh      t1, 2(a1)
    ld      t2, LIBP2P_ADDR_IP(a0)
    ld      t3, (LIBP2P_ADDR_IP + 8)(a0)
    sd      t2, 8(a1)
    sd      t3, 16(a1)
    li      t2, 28
    sd      t2, 0(a2)
    li      a0, 0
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
    lwu     t0, 0(a1)
    li      t1, 16
    beq     t0, t1, 1f
    li      t1, 28
    bne     t0, t1, 5f
    lhu     t0, 0(a0)
    li      t1, OS_AF_INET6
    bne     t0, t1, 5f
    ld      t2, 8(a0)
    ld      t3, 16(a0)
    bnez    t2, 2f
    slli    t4, t3, 32
    srli    t4, t4, 32
    li      t5, 0xffff0000
    bne     t4, t5, 2f
    srli    t2, t3, 32
    j       3f
1:  lhu     t0, 0(a0)
    li      t1, OS_AF_INET
    bne     t0, t1, 5f
    lwu     t2, 4(a0)
3:  li      t3, 0
    li      t0, 4
    j       4f
2:  li      t0, 6
4:  lhu     t1, 2(a0)
    SWAP16  t1, t1, t4
    sd      t0, LIBP2P_ADDR_FAMILY(a2)
    sd      t1, LIBP2P_ADDR_PORT(a2)
    sd      t2, LIBP2P_ADDR_IP(a2)
    sd      t3, (LIBP2P_ADDR_IP + 8)(a2)
    li      a0, 0
    ret
5:  li      a0, 2
    ret
END_FUNCTION libp2p_shell_address
.ifdef LIBP2P_TEST_SHELL_ADDRESS
    .globl libp2p_shell_address_probe
    .set libp2p_shell_address_probe, libp2p_shell_address
.endif

/* ---------------------------------------------------------------- Layout */

/* Check params and compute the context layout in volatile registers. */
.macro SHELL_LAYOUT_VALUES
    ld      a2, LIBP2P_SP_CAPACITY(a0)
    ld      a3, LIBP2P_SP_BUFFER(a0)
    beqz    a2, 8f
    li      t0, 65536
    bltu    t0, a2, 8f
    li      t0, 4096
    bltu    a3, t0, 8f
    li      t0, 0x40000000
    bltu    t0, a3, 8f
    addi    a3, a3, 7
    andi    a3, a3, -8
    addi    a4, a3, LIBP2P_SE_FIXED         # stride
    li      a5, (LIBP2P_SH_FIXED + 8 * LIBP2P_SHELL_ACCEPTING)   # poll array
    addi    a6, a2, (LIBP2P_SH_MAX_LISTEN + LIBP2P_SH_MAX_UDP + LIBP2P_SHELL_ACCEPTING)
    li      t0, POLL_STRIDE
    mul     a6, a6, t0
    add     a6, a6, a5                      # entries
    mul     a7, a2, a4
    add     a7, a7, a6                      # total
.endm

/* libp2p_shell_layout(params, layout) -> status. Produce the six layout words before borrowing context. */
LOCAL_FUNCTION libp2p_shell_layout
    UNWIND_END_PROLOGUE
    SHELL_LAYOUT_VALUES
    sd      a7, 0(a1)
    sd      a2, 8(a1)
    sd      a3, 16(a1)
    sd      a4, 24(a1)
    sd      a5, 32(a1)
    sd      a6, 40(a1)
    li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_INVALID_CONFIG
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
    sd      a7, 0(a1)
    li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_INVALID_CONFIG
    ret
END_FUNCTION libp2p_shell_size

/*
 * libp2p_shell_init(params, context) -> status: a context with no sockets.
 * The size field of the context gives its bytes.
 */
FUNCTION libp2p_shell_init
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 56(sp)
    UNWIND_SAVE ra, 56
    UNWIND_END_PROLOGUE
    sd      a1, 48(sp)
    mv      a1, sp
    call    libp2p_shell_layout
    bnez    a0, 9f
    li      a0, LIBP2P_BUFFER_TOO_SMALL
    ld      a1, 48(sp)
    ld      a2, 0(a1)
    ld      a3, 0(sp)
    bltu    a2, a3, 9f
    # Fill all 28 slots, then install the fields between the arrays.
    li      a5, NONE_SOCKET
    addi    a6, a1, LIBP2P_SH_LISTEN
    li      a7, 28
1:  sd      a5, 0(a6)
    addi    a6, a6, 8
    addi    a7, a7, -1
    bnez    a7, 1b
    ld      a7, 8(sp)
    ld      a2, 16(sp)
    ld      a4, 24(sp)
    ld      a3, 32(sp)
    ld      a6, 40(sp)
    sd      a7, LIBP2P_SH_CAPACITY(a1)
    sd      a2, LIBP2P_SH_BUFFER(a1)
    sd      a4, LIBP2P_SH_STRIDE(a1)
    sd      zero, LIBP2P_SH_LISTENERS(a1)
    sd      a3, LIBP2P_SH_POLL(a1)
    sd      a6, LIBP2P_SH_ENTRIES(a1)
    sd      zero, LIBP2P_SH_UDPS(a1)
    add     a6, a1, a6
2:  sd      a5, LIBP2P_SE_SOCKET(a6)
    sd      zero, LIBP2P_SE_STATE(a6)
    sd      zero, LIBP2P_SE_LEN(a6)
    add     a6, a6, a4
    addi    a7, a7, -1
    bnez    a7, 2b
    sd      zero, LIBP2P_SH_STARTED(a1)
    li      a0, LIBP2P_OK
9:  ld      ra, 56(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    ret
    .option pop
END_FUNCTION libp2p_shell_init

/* Resolve an aligned handle buffer to a context-relative slot offset, or zero when absent. */
LOCAL_FUNCTION libp2p_shell_entry
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    slli    a1, a1, 32
    srli    a1, a1, 32
    li      a4, 0
    ld      a3, LIBP2P_SH_CAPACITY(a0)
    bgeu    a1, a3, 8f
    ld      a3, LIBP2P_SH_ENTRIES(a0)
    ld      a5, LIBP2P_SH_STRIDE(a0)
    mul     a4, a1, a5
    add     a4, a4, a3
8:  sd      a4, 0(a2)
    li      a0, LIBP2P_OK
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
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    ld      a5, 0(a1)
    ld      a6, 8(a1)
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, LIBP2P_EV_SIZE(a3)
    sd      a6, LIBP2P_EV_KIND(a3)
    li      a2, 16
1:  beq     a2, a5, 2f
    add     a6, a3, a2
    sd      zero, 0(a6)
    addi    a2, a2, 8
    j       1b
2:  li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_shell_event
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_event_probe
    .set libp2p_shell_event_probe, libp2p_shell_event
.endif

/* libp2p_shell_room(events, &room): saturating room from the three header words. */
LOCAL_FUNCTION libp2p_shell_room
    UNWIND_END_PROLOGUE
    ld      t0, LIBP2P_BL_SIZE(a0)
    ld      t1, LIBP2P_BL_OFFSET(a0)
    ld      t2, LIBP2P_BL_COUNT(a0)
    sltu    t3, t0, t1
    sub     t0, t0, t1
    sltu    t1, t0, t2
    or      t3, t3, t1
    addi    t3, t3, -1
    sub     t0, t0, t2
    and     t0, t0, t3
    sd      t0, 0(a1)
    li      a0, 0
    ret
END_FUNCTION libp2p_shell_room

/* libp2p_shell_conn_event(events, request) -> status. Request holds kind, connection handle and value. */
LOCAL_FUNCTION libp2p_shell_conn_event
    UNWIND_END_PROLOGUE
    ld      a2, LIBP2P_BL_SIZE(a0)
    ld      a3, LIBP2P_BL_OFFSET(a0)
    ld      a4, LIBP2P_BL_COUNT(a0)
    li      a5, LIBP2P_EV_CONN_SIZE
    ld      a6, 0(a1)
    add     a3, a3, a4
    sub     a2, a2, a3
    bltu    a2, a5, 8f
    ld      a2, 8(a1)
    ld      a1, 16(a1)
    add     a3, a3, a0
    add     a4, a4, a5
    sd      a4, LIBP2P_BL_COUNT(a0)
    sd      a5, LIBP2P_EV_SIZE(a3)
    sd      a6, LIBP2P_EV_KIND(a3)
    sd      a2, LIBP2P_EV_CONN(a3)
    sd      a1, LIBP2P_EV_ERROR(a3)
    li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_shell_conn_event
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_conn_event_probe
    .set libp2p_shell_conn_event_probe, libp2p_shell_conn_event
.endif

/* The callers reuse their private local area after its previous contents are dead. */
.macro EMIT_CONN_EVENT
    sd      a1, FL(sp)
    sd      a2, (FL + 8)(sp)
    sd      a3, (FL + 16)(sp)
    addi    a1, sp, FL
    call    libp2p_shell_conn_event
.endm

/* ---------------------------------------------------------------- Sockets */

/* libp2p_shell_drop(entry, events, error) -> status.
 * Reserve the complete CLOSED record before consuming the owned socket.
 * No close or state change on insufficient room. */
LOCAL_FUNCTION libp2p_shell_drop
    .option push
    .option norvc
    ld      a3, LIBP2P_BL_SIZE(a1)
    ld      a4, LIBP2P_BL_OFFSET(a1)
    ld      a5, LIBP2P_BL_COUNT(a1)
    li      a6, 32
    add     a4, a4, a5
    sub     a3, a3, a4
    bltu    a3, a6, 8f
    ld      a7, LIBP2P_SE_HANDLE(a0)
    ld      a2, 0(a2)
    ld      t0, LIBP2P_SE_SOCKET(a0)
    add     a4, a1, a4
    add     a5, a5, a6
    sd      a5, LIBP2P_BL_COUNT(a1)
    sd      a6, 0(a4)
    li      a6, LIBP2P_EVENT_CLOSED
    sd      a6, 8(a4)
    sd      a7, 16(a4)
    sd      a2, 24(a4)
    li      a6, -1
    sd      a6, LIBP2P_SE_SOCKET(a0)
    sd      zero, LIBP2P_SE_STATE(a0)
    sd      zero, LIBP2P_SE_LEN(a0)
    mv      a0, t0
    OS_CLOSE
    li      a0, 0
    ret
8:  li      a0, 1
    ret
    .option pop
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
    .option push
    .option norvc
    addi    sp, sp, -160
    UNWIND_ALLOC 160
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    ld      s4, LIBP2P_SE_LEN(s1)
    beqz    s4, 9f
    ld      t0, 0(s2)
    ld      t1, 8(s2)
    ld      t2, 16(s2)
    sub     t0, t0, t1
    sub     t0, t0, t2
    li      a0, 1
    li      t1, 64
    bltu    t0, t1, 10f
    li      s3, 0
    li      s5, 0
1:  ld      a0, LIBP2P_SE_SOCKET(s1)
    addi    a1, s1, LIBP2P_SE_DATA
    add     a1, a1, s3
    sub     a2, s4, s3
    OS_SEND
    IF_WOULDBLOCK 3f
    beqz    a0, 3f
    bltu    s4, a0, 8f
    add     s3, s3, a0
    bne     s3, s4, 1b
3:  beqz    s3, 9f
    addi    a0, sp, FL                      # in-buffer compaction job
    li      t0, 1
    sd      t0, 0(a0)
    sd      zero, 8(a0)
    sd      s4, 16(a0)
    sd      s3, 24(a0)
    sd      zero, 32(a0)
    sub     s4, s4, s3
    sd      s4, 40(a0)
    mv      a1, a0
    addi    a2, s1, LIBP2P_SE_DATA
    call    libp2p_shell_move
    sd      s4, LIBP2P_SE_LEN(s1)
4:  mv      a0, s2
    li      a1, LIBP2P_EVENT_SENT
    ld      a2, LIBP2P_SE_HANDLE(s1)
    mv      a3, s3
    sd      a1, FL(sp)
    sd      a2, (FL + 8)(sp)
    sd      a3, (FL + 16)(sp)
    addi    a1, sp, FL
    call    libp2p_shell_conn_event
    beqz    s5, 9f
    j       81f
8:  neg     s5, a0
    bnez    s3, 4b
81: mv      a0, s1
    mv      a1, s2
    mv      a2, s5
    sd      a2, FL(sp)
    addi    a2, sp, FL
    call    libp2p_shell_drop
9:  li      a0, 0
10: UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    addi    sp, sp, 160
    UNWIND_FREE 160
    UNWIND_END_EPILOGUE
    ret
    .option pop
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

/*
 * libp2p_shell_listen(context, addr, result) -> status: a listening TCP
 * socket bound to the address (port 0: any); result gets 0 and the bound
 * address, or the OS error.
 * s1 context, s2 addr, s3 result, s4 family, s5 the error, s6 the socket.
 * Locals: the socket address at sp + FL, its length at sp + FL + 128.
 */
FUNCTION libp2p_shell_listen
    .option push
    .option norvc
    addi    sp, sp, -208
    UNWIND_ALLOC 208
    .option rvc
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    sd      zero, 0(s3)
    sd      zero, 8(s3)
    sd      zero, 16(s3)
    sd      zero, 24(s3)
    sd      zero, 32(s3)
    ld      t0, LIBP2P_SH_LISTENERS(s1)
    li      s5, OS_EINVAL
    li      t1, LIBP2P_SH_MAX_LISTEN
    bgeu    t0, t1, 80f
    ld      t0, LIBP2P_ADDR_FAMILY(s2)
    li      a0, OS_AF_INET
    li      t1, 6
    bne     t0, t1, 1f
    li      a0, OS_AF_INET6
1:  mv      s4, a0
    OS_SOCKET
    bltz    a0, 81f
    mv      s6, a0
    mv      a0, s6
    li      a1, OS_SOL_SOCKET
    li      a2, OS_SO_LISTEN
    li      t0, 1
    sd      t0, 200(sp)
    addi    a3, sp, 200
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
    li      t0, OS_AF_INET6
    bne     s4, t0, 2f
    mv      a0, s6
    li      a1, OS_IPPROTO_IPV6
    li      a2, OS_IPV6_V6ONLY
    li      t0, 1
    sd      t0, 200(sp)
    addi    a3, sp, 200
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
2:
    .option norvc
    mv      a0, s2
    addi    a1, sp, 64
    addi    a2, sp, 192
    call    libp2p_shell_sockaddr
    mv      a0, s6
    addi    a1, sp, 64
    ld      a2, 192(sp)
    OS_BIND
    bltz    a0, 82f
    mv      a0, s6
    li      a1, 1024
    OS_LISTEN
    bltz    a0, 82f
    li      t0, 128
    sd      t0, 192(sp)
    mv      a0, s6
    addi    a1, sp, 64
    addi    a2, sp, 192
    OS_GETSOCKNAME
    bltz    a0, 82f
    addi    a0, sp, 64
    addi    a1, sp, 192
    addi    a2, s3, LIBP2P_LR_ADDR
    call    libp2p_shell_address
    ld      t0, LIBP2P_SH_LISTENERS(s1)
    addi    t1, s1, LIBP2P_SH_LISTEN
    slli    t2, t0, 3
    add     t1, t1, t2
    sd      s6, 0(t1)
    addi    t0, t0, 1
    sd      t0, LIBP2P_SH_LISTENERS(s1)
    j       90f
81: neg     s5, a0
    j       80f
82: neg     s5, a0
    mv      a0, s6
    OS_CLOSE
80: sd      s5, 0(s3)
90: li      a0, 0
    .option rvc
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    .option norvc
    addi    sp, sp, 208
    UNWIND_FREE 208
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_shell_listen

/*
 * libp2p_shell_bind(context, addr, result) -> status: a non-blocking UDP
 * socket bound to the address (port 0: any), IPv6 only for an IPv6
 * address, with send and receive buffers of LIBP2P_UDP_BUFFER bytes asked
 * for; result gets 0, its socket ID and the bound address, or the OS error.
 * s1 context, s2 addr, s3 result, s4 family, s5 error, s6 socket.
 * Locals: the socket address at sp + FL, its length at sp + FL + 128.
 */
FUNCTION libp2p_shell_bind
    .option push
    .option norvc
    addi    sp, sp, -208
    UNWIND_ALLOC 208
    .option rvc
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    sd      zero, 0(s3)
    sd      zero, 8(s3)
    sd      zero, 16(s3)
    sd      zero, 24(s3)
    sd      zero, 32(s3)
    sd      zero, 40(s3)
    ld      t0, LIBP2P_SH_UDPS(s1)
    li      s5, OS_EINVAL
    li      t1, LIBP2P_SH_MAX_UDP
    bgeu    t0, t1, 80f
    ld      t0, LIBP2P_ADDR_FAMILY(s2)
    li      a0, OS_AF_INET
    li      t1, 6
    bne     t0, t1, 1f
    li      a0, OS_AF_INET6
1:  mv      s4, a0
    OS_UDP_SOCKET
    bltz    a0, 81f
    mv      s6, a0
    li      t0, OS_AF_INET6
    bne     s4, t0, 2f
    mv      a0, s6
    li      a1, OS_IPPROTO_IPV6
    li      a2, OS_IPV6_V6ONLY
    li      t0, 1
    sd      t0, 200(sp)
    addi    a3, sp, 200
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
2:
    mv      a0, s6
    li      a1, OS_SOL_SOCKET
    li      a2, OS_SO_RCVBUF
    li      t0, LIBP2P_UDP_BUFFER
    sd      t0, 200(sp)
    addi    a3, sp, 200
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
    mv      a0, s6
    li      a1, OS_SOL_SOCKET
    li      a2, OS_SO_SNDBUF
    li      t0, LIBP2P_UDP_BUFFER
    sd      t0, 200(sp)
    addi    a3, sp, 200
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
    .option norvc
    mv      a0, s2
    addi    a1, sp, 64
    addi    a2, sp, 192
    call    libp2p_shell_sockaddr
    mv      a0, s6
    addi    a1, sp, 64
    ld      a2, 192(sp)
    OS_BIND
    bltz    a0, 82f
    li      t0, 128
    sd      t0, 192(sp)
    mv      a0, s6
    addi    a1, sp, 64
    addi    a2, sp, 192
    OS_GETSOCKNAME
    bltz    a0, 82f
    addi    a0, sp, 64
    addi    a1, sp, 192
    addi    a2, s3, LIBP2P_BR_ADDR
    call    libp2p_shell_address
    ld      t0, LIBP2P_SH_UDPS(s1)
    sd      t0, LIBP2P_BR_SOCKET(s3)
    addi    t1, s1, LIBP2P_SH_UDP
    slli    t2, t0, 3
    add     t1, t1, t2
    sd      s6, 0(t1)
    addi    t0, t0, 1
    sd      t0, LIBP2P_SH_UDPS(s1)
    j       90f
81: neg     s5, a0
    j       80f
82: neg     s5, a0
    mv      a0, s6
    OS_CLOSE
80: sd      s5, 0(s3)
90: li      a0, 0
    .option rvc
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    .option norvc
    addi    sp, sp, 208
    UNWIND_FREE 208
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_shell_bind

/* libp2p_shell_udp_read(context, events, index) -> status.
 * Read the socket number through the index pointer. Reserve a complete
 * datagram before recvfrom. Publish only after converting the sender.
 * A failed receive or an invalid sender stops this drain. */
LOCAL_FUNCTION libp2p_shell_udp_read
    .option push
    .option norvc
    addi    sp, sp, -208
    UNWIND_ALLOC 208
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    ld      s3, 0(a2)
    addi    t0, s1, LIBP2P_SH_UDP
    slli    t1, s3, 3
    add     t0, t0, t1
    ld      s4, 0(t0)
1:  ld      t0, LIBP2P_BL_SIZE(s2)
    ld      t1, LIBP2P_BL_OFFSET(s2)
    ld      t2, LIBP2P_BL_COUNT(s2)
    sub     t0, t0, t1
    sub     t0, t0, t2
    li      t3, (LIBP2P_EV_DG_DATA + LIBP2P_UDP_RECEIVE)
    bltu    t0, t3, 9f
    add     s5, s2, t1
    add     s5, s5, t2
    li      t0, 128
    sd      t0, 192(sp)
    mv      a0, s4
    addi    a1, s5, LIBP2P_EV_DG_DATA
    li      a2, LIBP2P_UDP_RECEIVE
    addi    a4, sp, 64
    addi    a5, sp, 192
    OS_RECVFROM
    li      t0, LIBP2P_UDP_RECEIVE
    bltu    t0, a0, 9f
    mv      s6, a0
    addi    a0, sp, 64
    addi    a1, sp, 192
    addi    a2, s5, LIBP2P_EV_DG_ADDR
    call    libp2p_shell_address
    bnez    a0, 9f
    addi    t1, s6, (LIBP2P_EV_DG_DATA + 7)
    andi    t1, t1, -8
    sd      t1, LIBP2P_EV_SIZE(s5)
    li      t2, LIBP2P_EVENT_DATAGRAM
    sd      t2, LIBP2P_EV_KIND(s5)
    sd      s3, LIBP2P_EV_DG_SOCKET(s5)
    sd      s6, LIBP2P_EV_DG_COUNT(s5)
    ld      t2, LIBP2P_BL_COUNT(s2)
    add     t2, t2, t1
    sd      t2, LIBP2P_BL_COUNT(s2)
    j       1b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    addi    sp, sp, 208
    UNWIND_FREE 208
    UNWIND_END_EPILOGUE
    ret
    .option pop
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
 * s1 context, s2 events, s3 action, s4 end, s5 entry, s6 socket or count,
 * s7 kind. Locals: the socket address at sp + FL.
 */
FUNCTION libp2p_shell_perform
    SENTER  160
    mv      s1, a0
    mv      s2, a2
    ld      t0, LIBP2P_BL_OFFSET(a1)
    add     s3, a1, t0
    ld      t0, LIBP2P_BL_COUNT(a1)
    add     s4, s3, t0
1:  bgeu    s3, s4, 90f
    ld      s7, LIBP2P_ACT_KIND(s3)
    li      t0, LIBP2P_ACTION_DIAL
    bne     s7, t0, 20f

    /* DIAL */
    mv      a0, s1
    addi    a1, s3, LIBP2P_ACT_CONN
    addi    a2, sp, FL
    call    libp2p_shell_entry
    ld      a0, FL(sp)
    beqz    a0, 80f
    add     s5, s1, a0
    ld      t0, LIBP2P_SE_STATE(s5)
    beqz    t0, 11f
    ld      a0, LIBP2P_SE_SOCKET(s5)        # a stale socket in the slot
    OS_CLOSE
11: ld      t0, LIBP2P_ACT_CONN(s3)
    sd      t0, LIBP2P_SE_HANDLE(s5)
    sd      zero, LIBP2P_SE_LEN(s5)
    sd      zero, LIBP2P_SE_STATE(s5)
    li      t0, NONE_SOCKET
    sd      t0, LIBP2P_SE_SOCKET(s5)
    ld      t0, (LIBP2P_ACT_DIAL_ADDR + LIBP2P_ADDR_FAMILY)(s3)
    li      a0, OS_AF_INET
    li      t1, 6
    bne     t0, t1, 12f
    li      a0, OS_AF_INET6
12: OS_SOCKET
    IF_ERROR_NEG 15f
    sd      a0, LIBP2P_SE_SOCKET(s5)
    li      a1, OS_IPPROTO_TCP
    li      a2, OS_TCP_NODELAY
    OS_SETSOCKOPT_ONE
    addi    a0, s3, LIBP2P_ACT_DIAL_ADDR
    addi    a1, sp, FL
    addi    a2, sp, (FL + 128)
    call    libp2p_shell_sockaddr
    ld      a2, (FL + 128)(sp)
    ld      a0, LIBP2P_SE_SOCKET(s5)
    addi    a1, sp, FL
    OS_CONNECT
    IF_INPROGRESS 13f
    IF_ERROR_NEG 14f
    li      t0, 2                           # connected at once
    sd      t0, LIBP2P_SE_STATE(s5)
    mv      a0, s2
    li      a1, LIBP2P_EVENT_CONNECTED
    ld      a2, LIBP2P_SE_HANDLE(s5)
    li      a3, 0
    EMIT_CONN_EVENT
    j       80f
13: li      t0, 1
    sd      t0, LIBP2P_SE_STATE(s5)
    j       80f
14: neg     s6, a0
    ld      a0, LIBP2P_SE_SOCKET(s5)
    OS_CLOSE
    li      t0, NONE_SOCKET
    sd      t0, LIBP2P_SE_SOCKET(s5)
    neg     a0, s6
15: neg     a3, a0
    mv      a0, s2
    li      a1, LIBP2P_EVENT_DIAL_FAILED
    ld      a2, LIBP2P_ACT_CONN(s3)
    EMIT_CONN_EVENT
    j       80f

    /* ADOPT and REFUSE: the accepted socket of the token. */
20: li      t0, LIBP2P_ACTION_ADOPT
    beq     s7, t0, 21f
    li      t0, LIBP2P_ACTION_REFUSE
    bne     s7, t0, 30f
21: ld      t1, LIBP2P_ACT_TOKEN(s3)
    addi    t2, s1, LIBP2P_SH_FIXED
    li      t3, 0
22: li      t0, LIBP2P_SHELL_ACCEPTING
    bgeu    t3, t0, 80f
    slli    t4, t3, 3
    add     t4, t2, t4
    ld      t5, 0(t4)
    beq     t5, t1, 23f
    addi    t3, t3, 1
    j       22b
23: li      t0, NONE_SOCKET
    sd      t0, 0(t4)
    mv      s6, t5
    li      t0, LIBP2P_ACTION_REFUSE
    beq     s7, t0, 24f
    mv      a0, s1
    addi    a1, s3, LIBP2P_ACT_ADOPT_CONN
    addi    a2, sp, FL
    call    libp2p_shell_entry
    ld      a0, FL(sp)
    beqz    a0, 24f
    add     s5, s1, a0
    ld      t0, LIBP2P_SE_STATE(s5)
    beqz    t0, 25f
    ld      a0, LIBP2P_SE_SOCKET(s5)
    OS_CLOSE
25: sd      s6, LIBP2P_SE_SOCKET(s5)
    ld      t0, LIBP2P_ACT_ADOPT_CONN(s3)
    sd      t0, LIBP2P_SE_HANDLE(s5)
    li      t0, 2
    sd      t0, LIBP2P_SE_STATE(s5)
    sd      zero, LIBP2P_SE_LEN(s5)
    j       80f
24: mv      a0, s6
    OS_CLOSE
    j       80f

    /* SEND: into the send buffer, then write what the socket takes. */
30: li      t0, LIBP2P_ACTION_SEND
    bne     s7, t0, 40f
    mv      a0, s1
    addi    a1, s3, LIBP2P_ACT_CONN
    addi    a2, sp, FL
    call    libp2p_shell_entry
    ld      a0, FL(sp)
    beqz    a0, 80f
    add     s5, s1, a0
    ld      t0, LIBP2P_SE_STATE(s5)
    li      t1, 2
    bne     t0, t1, 80f
    ld      t0, LIBP2P_SE_HANDLE(s5)
    ld      t1, LIBP2P_ACT_CONN(s3)
    bne     t0, t1, 80f
    ld      s6, LIBP2P_ACT_SEND_COUNT(s3)
    ld      t0, LIBP2P_SE_LEN(s5)
    ld      t1, LIBP2P_SH_BUFFER(s1)
    sub     t1, t1, t0
    bgeu    t1, s6, 31f
    mv      a0, s5                          # more than the buffer holds: the connection ends
    mv      a1, s2
    li      a2, OS_EINVAL
    sd      a2, FL(sp)
    addi    a2, sp, FL
    call    libp2p_shell_drop
    j       80f
31: addi    a0, sp, FL                      # append job for a SEND action
    ld      t1, LIBP2P_SH_BUFFER(s1)
    sd      zero, 0(a0)
    sd      s6, 8(a0)
    sd      t1, 16(a0)
    sd      zero, 24(a0)
    sd      t0, 32(a0)
    sd      s6, 40(a0)
    addi    a1, s3, LIBP2P_ACT_SEND_DATA
    addi    a2, s5, LIBP2P_SE_DATA
    call    libp2p_shell_move_any
    ld      t0, LIBP2P_SE_LEN(s5)
    add     t0, t0, s6
    sd      t0, LIBP2P_SE_LEN(s5)
    mv      a0, s5
    mv      a1, s2
    call    libp2p_shell_flush
    j       80f

    /* CLOSE */
40: li      t0, LIBP2P_ACTION_CLOSE
    bne     s7, t0, 50f
    mv      a0, s1
    addi    a1, s3, LIBP2P_ACT_CONN
    addi    a2, sp, FL
    call    libp2p_shell_entry
    ld      a0, FL(sp)
    beqz    a0, 80f
    add     s5, s1, a0
    ld      t0, LIBP2P_SE_STATE(s5)
    beqz    t0, 41f
    ld      t0, LIBP2P_SE_HANDLE(s5)
    ld      t1, LIBP2P_ACT_CONN(s3)
    bne     t0, t1, 41f
    mv      a0, s5
    mv      a1, s2
    li      a2, 0
    sd      a2, FL(sp)
    addi    a2, sp, FL
    call    libp2p_shell_drop
    j       80f
41: mv      a0, s2                          # no socket: CLOSED all the same
    li      a1, LIBP2P_EVENT_CLOSED
    ld      a2, LIBP2P_ACT_CONN(s3)
    li      a3, 0
    EMIT_CONN_EVENT
    j       80f

    /* SEND_DATAGRAM: sendto on the UDP socket of its ID; a datagram the OS does not take is lost, as UDP allows. */
50: li      t0, LIBP2P_ACTION_SEND_DATAGRAM
    bne     s7, t0, 80f
    ld      t0, LIBP2P_ACT_DG_SOCKET(s3)
    ld      t1, LIBP2P_SH_UDPS(s1)
    bgeu    t0, t1, 80f
    addi    t1, s1, LIBP2P_SH_UDP
    slli    t0, t0, 3
    add     t1, t1, t0
    ld      s6, 0(t1)
    addi    a0, s3, LIBP2P_ACT_DG_ADDR
    addi    a1, sp, FL
    addi    a2, sp, (FL + 128)
    call    libp2p_shell_sockaddr
    ld      a5, (FL + 128)(sp)
    mv      a0, s6
    addi    a1, s3, LIBP2P_ACT_DG_DATA
    ld      a2, LIBP2P_ACT_DG_COUNT(s3)
    addi    a4, sp, FL
    OS_SENDTO
80: ld      t0, LIBP2P_ACT_SIZE(s3)
    add     s3, s3, t0
    j       1b
90: li      a0, LIBP2P_OK
    SLEAVE  160
END_FUNCTION libp2p_shell_perform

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
 * libp2p_shell_wait(context, timeout, events) -> status: waits up to
 * timeout ms (a u64) for socket activity, then gives events: ACCEPTED for
 * new connections (up to 16 waiting for ADOPT), CONNECTED or DIAL_FAILED
 * when a dial ends, SENT as buffered bytes go out, RECEIVED with what a
 * socket holds (at most 65536 bytes, while the event list has room),
 * CLOSED when a socket ends, and DATAGRAM for each datagram of a UDP socket.
 * s1 context, s2 events, s3 poll array, s4 poll count, s5 i, s6 entry,
 * s7 listeners, s8 timeout then revents, s9 bytes or the error, s10 event.
 */
FUNCTION libp2p_shell_wait
    SENTER  160
    mv      s1, a0
    mv      s2, a2
    ld      s8, 0(a1)                       # timeout
    ld      s3, LIBP2P_SH_POLL(s1)
    add     s3, s1, s3
    li      s4, 0
    li      s5, 0                           # listeners
1:  ld      t0, LIBP2P_SH_LISTENERS(s1)
    bgeu    s5, t0, 2f
    addi    t1, s1, LIBP2P_SH_LISTEN
    slli    t2, s5, 3
    add     t1, t1, t2
    ld      a0, 0(t1)
    li      a1, OS_POLLIN
    sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    sd      s4, (FL + 16)(sp)
    addi    a0, sp, FL
    addi    a1, sp, (FL + 8)
    addi    a2, sp, (FL + 16)
    mv      a3, s3
    call    libp2p_shell_poll_set
    addi    s4, s4, 1
    addi    s5, s5, 1
    j       1b
2:  li      s5, 0                           # connections
3:  ld      t0, LIBP2P_SH_CAPACITY(s1)
    bgeu    s5, t0, 5f
    ld      t1, LIBP2P_SH_ENTRIES(s1)
    add     t1, s1, t1
    ld      t2, LIBP2P_SH_STRIDE(s1)
    mul     s6, s5, t2
    add     s6, s6, t1
    ld      t0, LIBP2P_SE_STATE(s6)
    li      a0, NONE_SOCKET                 # a free slot polls no socket
    li      a1, 0
    beqz    t0, 4f
    ld      a0, LIBP2P_SE_SOCKET(s6)
    li      a1, OS_POLLOUT
    li      t1, 1
    beq     t0, t1, 4f
    li      a1, OS_POLLIN
    ld      t1, LIBP2P_SE_LEN(s6)
    beqz    t1, 4f
    ori     a1, a1, OS_POLLOUT
4:  sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    sd      s4, (FL + 16)(sp)
    addi    a0, sp, FL
    addi    a1, sp, (FL + 8)
    addi    a2, sp, (FL + 16)
    mv      a3, s3
    call    libp2p_shell_poll_set
    addi    s4, s4, 1
    addi    s5, s5, 1
    j       3b
5:  li      s5, 0                           # UDP sockets
51: ld      t0, LIBP2P_SH_UDPS(s1)
    bgeu    s5, t0, 52f
    addi    t1, s1, LIBP2P_SH_UDP
    slli    t2, s5, 3
    add     t1, t1, t2
    ld      a0, 0(t1)
    li      a1, OS_POLLIN
    sd      a0, FL(sp)
    sd      a1, (FL + 8)(sp)
    sd      s4, (FL + 16)(sp)
    addi    a0, sp, FL
    addi    a1, sp, (FL + 8)
    addi    a2, sp, (FL + 16)
    mv      a3, s3
    call    libp2p_shell_poll_set
    addi    s4, s4, 1
    addi    s5, s5, 1
    j       51b
52: mv      a0, s3
    mv      a1, s4
    mv      a2, s8
    OS_POLL
    IF_ERROR_NEG 90f
    beqz    a0, 90f

    /* Listeners: accept while there is room. */
    li      s5, 0
6:  ld      t0, LIBP2P_SH_LISTENERS(s1)
    bgeu    s5, t0, 7f
    mv      a0, s5
    mv      a1, s3
    sd      a0, FL(sp)
    addi    a0, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_shell_poll_events
    ld      a0, (FL + 8)(sp)
    andi    a0, a0, OS_POLLIN
    beqz    a0, 61f
    mv      a0, s1
    mv      a1, s2
    addi    t0, s1, LIBP2P_SH_LISTEN
    slli    t1, s5, 3
    add     a2, t0, t1
    call    libp2p_shell_accept
61: addi    s5, s5, 1
    j       6b

    /* Connections. */
7:  ld      s7, LIBP2P_SH_LISTENERS(s1)
    li      s5, 0
8:  ld      t0, LIBP2P_SH_CAPACITY(s1)
    bgeu    s5, t0, 91f
    ld      t1, LIBP2P_SH_ENTRIES(s1)
    add     t1, s1, t1
    ld      t2, LIBP2P_SH_STRIDE(s1)
    mul     s6, s5, t2
    add     s6, s6, t1
    add     a0, s7, s5
    mv      a1, s3
    sd      a0, FL(sp)
    addi    a0, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_shell_poll_events
    ld      a0, (FL + 8)(sp)
    mv      s8, a0
    beqz    s8, 89f
    ld      t0, LIBP2P_SE_STATE(s6)
    beqz    t0, 89f
    li      t1, 1
    bne     t0, t1, 81f
    ld      a0, LIBP2P_SE_SOCKET(s6)        # a dial ended
    OS_SOCKET_ERROR
    bnez    a0, 80f
    li      t0, 2
    sd      t0, LIBP2P_SE_STATE(s6)
    mv      a0, s2
    li      a1, LIBP2P_EVENT_CONNECTED
    ld      a2, LIBP2P_SE_HANDLE(s6)
    li      a3, 0
    EMIT_CONN_EVENT
    j       89f
80: mv      s9, a0
    ld      a0, LIBP2P_SE_SOCKET(s6)
    OS_CLOSE
    li      t0, NONE_SOCKET
    sd      t0, LIBP2P_SE_SOCKET(s6)
    sd      zero, LIBP2P_SE_STATE(s6)
    mv      a0, s2
    li      a1, LIBP2P_EVENT_DIAL_FAILED
    ld      a2, LIBP2P_SE_HANDLE(s6)
    mv      a3, s9
    EMIT_CONN_EVENT
    j       89f
81: andi    t0, s8, OS_POLLOUT
    beqz    t0, 82f
    mv      a0, s6
    mv      a1, s2
    call    libp2p_shell_flush
    ld      t0, LIBP2P_SE_STATE(s6)
    beqz    t0, 89f
82: andi    t0, s8, (OS_POLLIN | OS_POLLHUP | OS_POLLERR)
    beqz    t0, 89f
    mv      a0, s2                          # read into a RECEIVED event
    addi    a1, sp, FL
    call    libp2p_shell_room
    ld      a0, FL(sp)
    li      t0, (LIBP2P_EV_DATA + 8)
    bgeu    t0, a0, 89f
    sub     s9, a0, t0
    li      t0, LIBP2P_RECEIVE_MAX
    bltu    s9, t0, 821f
    mv      s9, t0
821: ld     t0, LIBP2P_BL_OFFSET(s2)
    ld      t1, LIBP2P_BL_COUNT(s2)
    add     s10, s2, t0
    add     s10, s10, t1                    # the event, not yet in the list
    ld      a0, LIBP2P_SE_SOCKET(s6)
    addi    a1, s10, LIBP2P_EV_DATA
    mv      a2, s9
    OS_RECV
    IF_WOULDBLOCK 89f
    IF_ERROR_NEG 83f
    beqz    a0, 84f
    addi    t1, a0, (LIBP2P_EV_DATA + 7)
    andi    t1, t1, -8
    sd      t1, LIBP2P_EV_SIZE(s10)
    li      t2, LIBP2P_EVENT_RECEIVED
    sd      t2, LIBP2P_EV_KIND(s10)
    ld      t2, LIBP2P_SE_HANDLE(s6)
    sd      t2, LIBP2P_EV_CONN(s10)
    sd      a0, LIBP2P_EV_COUNT(s10)
    ld      t2, LIBP2P_BL_COUNT(s2)
    add     t2, t2, t1
    sd      t2, LIBP2P_BL_COUNT(s2)
    j       89f
83: neg     a2, a0
    j       85f
84: li      a2, 0                           # the peer closed
85: mv      a0, s6
    mv      a1, s2
    sd      a2, FL(sp)
    addi    a2, sp, FL
    call    libp2p_shell_drop
89: addi    s5, s5, 1
    j       8b

    /* UDP sockets: their datagrams. */
91: li      s5, 0
92: ld      t0, LIBP2P_SH_UDPS(s1)
    bgeu    s5, t0, 90f
    ld      t0, LIBP2P_SH_CAPACITY(s1)
    add     a0, s7, t0
    add     a0, a0, s5
    mv      a1, s3
    sd      a0, FL(sp)
    addi    a0, sp, FL
    addi    a2, sp, (FL + 8)
    call    libp2p_shell_poll_events
    ld      a0, (FL + 8)(sp)
    andi    a0, a0, (OS_POLLIN | OS_POLLHUP | OS_POLLERR)
    beqz    a0, 93f
    mv      a0, s1
    mv      a1, s2
    sd      s5, FL(sp)
    addi    a2, sp, FL
    call    libp2p_shell_udp_read
93: addi    s5, s5, 1
    j       92b
90: li      a0, LIBP2P_OK
    SLEAVE  160
END_FUNCTION libp2p_shell_wait

/* libp2p_shell_accept(context, events, listener) -> status.
 * The listener pointer names its entry in the context. Reserve the first
 * free pending slot and a complete event before accepting a connection.
 * Clear the address words in case the OS supplies an unknown family. */
LOCAL_FUNCTION libp2p_shell_accept
    .option push
    .option norvc
    addi    sp, sp, -208
    UNWIND_ALLOC 208
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    ld      s3, 0(a2)
    ld      t0, LIBP2P_BL_SIZE(s2)
    ld      t1, LIBP2P_BL_OFFSET(s2)
    ld      t2, LIBP2P_BL_COUNT(s2)
    sub     t0, t0, t1
    sub     t0, t0, t2
    li      t3, LIBP2P_EV_ACCEPTED_SIZE
    bltu    t0, t3, 9f
    add     s5, s2, t1
    add     s5, s5, t2
    addi    s4, s1, LIBP2P_SH_FIXED
    li      s6, LIBP2P_SHELL_ACCEPTING
1:  ld      t0, 0(s4)
    li      t1, NONE_SOCKET
    beq     t0, t1, 2f
    addi    s4, s4, 8
    addi    s6, s6, -1
    bnez    s6, 1b
    j       9f
2:  li      t0, 128
    sd      t0, 192(sp)
    mv      a0, s3
    addi    a1, sp, 64
    addi    a2, sp, 192
    OS_ACCEPT
    bltz    a0, 9f
    mv      s6, a0
    li      a1, OS_IPPROTO_TCP
    li      a2, OS_TCP_NODELAY
    sd      a2, 200(sp)
    addi    a3, sp, 200
    li      a4, 4
    SYSCALL SYS_SETSOCKOPT
    sd      zero, 24(s5)
    sd      zero, 32(s5)
    sd      zero, 40(s5)
    sd      zero, 48(s5)
    addi    a0, sp, 64
    addi    a1, sp, 192
    addi    a2, s5, LIBP2P_EV_ACCEPTED_ADDR
    call    libp2p_shell_address
    sd      s6, 0(s4)
    li      t1, LIBP2P_EV_ACCEPTED_SIZE
    sd      t1, LIBP2P_EV_SIZE(s5)
    li      t2, LIBP2P_EVENT_ACCEPTED
    sd      t2, LIBP2P_EV_KIND(s5)
    sd      s6, LIBP2P_EV_TOKEN(s5)
    ld      t2, LIBP2P_BL_COUNT(s2)
    add     t2, t2, t1
    sd      t2, LIBP2P_BL_COUNT(s2)
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    addi    sp, sp, 208
    UNWIND_FREE 208
    UNWIND_END_EPILOGUE
    ret
    .option pop
END_FUNCTION libp2p_shell_accept
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_accept_probe
    .set libp2p_shell_accept_probe, libp2p_shell_accept
.endif

/* libp2p_shell_close(context) -> status: closes every socket. */
FUNCTION libp2p_shell_close
    .option push
    .option norvc
    addi    sp, sp, -64
    UNWIND_ALLOC 64
    sd      ra, 56(sp)
    UNWIND_SAVE ra, 56
    UNWIND_END_PROLOGUE
    sd      a0, 16(sp)
    sd      zero, LIBP2P_SH_LISTENERS(a0)
    sd      zero, LIBP2P_SH_UDPS(a0)
    addi    a6, a0, LIBP2P_SH_LISTEN
    li      a7, 24
    li      a4, 0
1:  ld      a0, 0(a6)
    li      a5, NONE_SOCKET
    sd      a5, 0(a6)
    bnez    a4, 3f
    addi    a6, a6, 8
    addi    a5, a7, -21
    bnez    a5, 4f
    addi    a6, a6, 32                     # skip startup, poll, entries, UDP count
    j       4f
3:  sd      zero, LIBP2P_SE_STATE(a6)
    add     a6, a6, a4
4:  addi    a5, a0, 1
    beqz    a5, 5f
    sd      a6, 24(sp)
    sd      a7, 32(sp)
    sd      a4, 40(sp)
    OS_CLOSE
    ld      a6, 24(sp)
    ld      a7, 32(sp)
    ld      a4, 40(sp)
5:  addi    a7, a7, -1
    bnez    a7, 1b
    ld      a0, 16(sp)
    bnez    a4, 6f
    ld      a6, LIBP2P_SH_ENTRIES(a0)
    add     a6, a0, a6
    ld      a7, LIBP2P_SH_CAPACITY(a0)
    ld      a4, LIBP2P_SH_STRIDE(a0)
    j       1b
6:  li      a0, LIBP2P_OK
    ld      ra, 56(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 64
    UNWIND_FREE 64
    ret
    .option pop
END_FUNCTION libp2p_shell_close

/* libp2p_shell_poll_set(&socket, &events, &index, array) -> status. */
LOCAL_FUNCTION libp2p_shell_poll_set
    UNWIND_END_PROLOGUE
    ld      a2, 0(a2)
    slli    a2, a2, POLL_SHIFT
    add     a3, a3, a2
    lwu     a0, 0(a0)
    lhu     a1, 0(a1)
    slli    a1, a1, 32
    or      a0, a0, a1
    sd      a0, 0(a3)
    li      a0, 0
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
    ld      a0, 0(a0)
    slli    a0, a0, POLL_SHIFT
    add     a1, a1, a0
    lhu     a0, 6(a1)
    sd      a0, 0(a2)
    li      a0, 0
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
    .option push
    .option norvc
    mv      a6, a0
    li      a0, OS_CLOCK_MONOTONIC
    addi    a1, a6, LIBP2P_TICK_ENTROPY
    SYSCALL SYS_CLOCK_GETTIME
    bnez    a0, 8f
    ld      a3, LIBP2P_TICK_ENTROPY(a6)
    ld      a4, (LIBP2P_TICK_ENTROPY + 8)(a6)
    li      a5, 1000
    mul     a3, a3, a5
    mul     a3, a3, a5
    divu    a4, a4, a5
    add     a3, a3, a4
    sd      a3, LIBP2P_TICK_US(a6)
    divu    a3, a3, a5
    sd      a3, LIBP2P_TICK_NOW(a6)
    li      a0, OS_CLOCK_REALTIME
    addi    a1, a6, LIBP2P_TICK_ENTROPY
    SYSCALL SYS_CLOCK_GETTIME
    bnez    a0, 8f
    ld      a3, LIBP2P_TICK_ENTROPY(a6)
    sd      a3, LIBP2P_TICK_UNIX(a6)
    addi    a0, a6, LIBP2P_TICK_ENTROPY
    li      a1, 32
    li      a2, 0
    SYSCALL SYS_GETRANDOM
    li      a1, 32
    bne     a0, a1, 8f
    li      a0, LIBP2P_OK
    ret
8:  li      a0, LIBP2P_OS_ERROR
    ret
    .option pop
END_FUNCTION libp2p_shell_clock
