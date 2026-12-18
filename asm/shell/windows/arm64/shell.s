/*
 * asm-libp2p shell for Windows on ARM64: TCP and UDP sockets, the clock and random
 * bytes, through Winsock 2, kernel32 and bcrypt.
 * Requirements: docs/reference/shell.md. Layouts: include/libp2p.inc.
 *
 * The functions use AAPCS64 and call the Windows APIs with the same
 * convention. x18 is never used. Each OS macro leaves in x0 the result, or
 * minus the Winsock error (WSAGetLastError).
 */
.set ISA_ARM64, 1
.include "libp2p.inc"
.include "platform.inc"
.include "../asm/core/arm64/copy.inc"

/* Windows numbers: the llvm-mingw headers. */
.set OS_AF_INET, 2                  /* winsock2.h */
.set OS_AF_INET6, 23                /* winsock2.h */
.set OS_SOCK_STREAM, 1              /* winsock2.h */
.set OS_SOL_SOCKET, 0xFFFF          /* winsock2.h */
.set OS_SO_LISTEN, -5               /* the option of a listener: SO_EXCLUSIVEADDRUSE, (int)(~SO_REUSEADDR), winsock2.h */
.set OS_SO_ERROR, 0x1007            /* winsock2.h */
.set OS_IPPROTO_TCP, 6              /* winsock2.h */
.set OS_TCP_NODELAY, 1              /* winsock2.h */
.set OS_IPPROTO_IPV6, 41            /* winsock2.h */
.set OS_IPV6_V6ONLY, 27             /* ws2ipdef.h */
.set OS_POLLIN, 0x0100              /* POLLRDNORM, winsock2.h */
.set OS_POLLOUT, 0x0010             /* POLLWRNORM, winsock2.h */
.set OS_POLLERR, 0x0001             /* winsock2.h */
.set OS_POLLHUP, 0x0002             /* winsock2.h */
.set OS_EWOULDBLOCK, 10035          /* WSAEWOULDBLOCK, winerror.h */
.set OS_EINVAL, 10022               /* WSAEINVAL, winerror.h */
.set OS_FIONBIO, 0x8004667E         /* winsock2.h */
.set OS_RNG_FLAGS, 2                /* bcrypt.h: BCRYPT_USE_SYSTEM_PREFERRED_RNG */
.set OS_SOCK_DGRAM, 2               /* winsock2.h */
.set OS_IPPROTO_UDP, 17             /* winsock2.h */
.set OS_SO_SNDBUF, 0x1001           /* winsock2.h */
.set OS_SO_RCVBUF, 0x1002           /* winsock2.h */
.set OS_SIO_UDP_CONNRESET, 0x9800000C   /* _WSAIOW(IOC_VENDOR, 12), mstcpip.h */
.set OS_WINSOCK_VERSION, 0x0202
.set OS_WSADATA_SIZE, 416           /* sizeof(WSADATA) on 64-bit Windows: 408 */
.set POLL_STRIDE, 16                /* context bytes per poll entry: the largest of every OS (Windows) */
.set POLL_SHIFT, 4                  /* WSAPOLLFD: 16 bytes, fd at 0 (a SOCKET), events at 8, revents at 10 */
.set NONE_SOCKET, -1                /* INVALID_SOCKET */

/* reg = a constant of up to 32 bits. */
.macro MOV32 reg, v
    movz    \reg, #((\v) & 0xFFFF)
    movk    \reg, #(((\v) >> 16) & 0xFFFF), lsl #16
.endm

/* x0 = the int result in w0, or minus WSAGetLastError() when it is SOCKET_ERROR (-1). */
.macro OS_RET_INT
    sxtw    x0, w0
    cmn     x0, #1
    b.ne    1100f
    CALL_GLOBAL WSAGetLastError
    mov     w0, w0
    neg     x0, x0
1100:
.endm

/* x0 = the SOCKET result, or minus WSAGetLastError() when it is INVALID_SOCKET. */
.macro OS_RET_SOCKET
    cmn     x0, #1
    b.ne    1101f
    CALL_GLOBAL WSAGetLastError
    mov     w0, w0
    neg     x0, x0
1101:
.endm

/* Branch to label when x0 is minus an error number (-65536 to -1). */
.macro IF_ERROR_NEG label
    cmn     x0, #16, lsl #12
    b.hs    \label
.endm

/* Branch to label when the call would block. Uses x16. */
.macro IF_WOULDBLOCK label
    mov     x16, #-OS_EWOULDBLOCK
    cmp     x0, x16
    b.eq    \label
.endm

/* Branch to label when a connect is in progress (WSAEWOULDBLOCK). Uses x16. */
.macro IF_INPROGRESS label
    mov     x16, #-OS_EWOULDBLOCK
    cmp     x0, x16
    b.eq    \label
.endm

/* The family of a socket address of len bytes. */
.macro SET_FAMILY reg, base, len
    strh    \reg, [\base]
.endm

.macro GET_FAMILY reg, base
    ldrh    \reg, [\base]
.endm

/* x0 = a non-blocking TCP socket of family x0, or minus the error. */
.macro OS_SOCKET
    str     x0, [sp, #96]
    add     x0, sp, #96
    bl      libp2p_shell_socket
    ldr     x0, [sp, #96]
.endm

/* setsockopt(x0, x1, x2) to the int 1 (at sp + 248). */
.macro OS_SETSOCKOPT_ONE
    mov     w9, #1
    str     w9, [sp, #248]
    add     x3, sp, #248
    mov     w4, #4
    CALL_GLOBAL setsockopt
    OS_RET_INT
.endm

/* x0 = a non-blocking UDP socket of family x0, or minus the error. */
.macro OS_UDP_SOCKET
    str     x0, [sp, #96]
    add     x0, sp, #96
    bl      libp2p_shell_udp_socket
    ldr     x0, [sp, #96]
.endm

/* setsockopt(x0, x1, x2) to the int value (at sp + 248). */
.macro OS_SETSOCKOPT_INT value
    MOV32   x9, \value
    str     w9, [sp, #248]
    add     x3, sp, #248
    mov     w4, #4
    CALL_GLOBAL setsockopt
    OS_RET_INT
.endm

/* sendto(x0, x1, x2, sockaddr x4, its length x5) on a non-blocking socket. */
.macro OS_SENDTO
    mov     w3, #0
    CALL_GLOBAL sendto
    OS_RET_INT
.endm

/* recvfrom(x0, x1, x2, sockaddr x4, its length x5) on a non-blocking socket. */
.macro OS_RECVFROM
    mov     w3, #0
    CALL_GLOBAL recvfrom
    OS_RET_INT
.endm

.macro OS_BIND
    CALL_GLOBAL bind
    OS_RET_INT
.endm

.macro OS_LISTEN
    CALL_GLOBAL listen
    OS_RET_INT
.endm

.macro OS_GETSOCKNAME
    CALL_GLOBAL getsockname
    OS_RET_INT
.endm

.macro OS_CONNECT
    CALL_GLOBAL connect
    OS_RET_INT
.endm

/* send(x0, x1, x2) on a non-blocking socket. */
.macro OS_SEND
    mov     w3, #0
    CALL_GLOBAL send
    OS_RET_INT
.endm

/* recv(x0, x1, x2) on a non-blocking socket. */
.macro OS_RECV
    mov     w3, #0
    CALL_GLOBAL recv
    OS_RET_INT
.endm

/* accept(x0, x1, x2): the new socket non-blocking. */
.macro OS_ACCEPT
    bl      libp2p_shell_accept_one
.endm

.macro OS_CLOSE
    CALL_GLOBAL closesocket
    OS_RET_INT
.endm

/* x0 = the pending error of socket x0 (SO_ERROR), 0 when none. Uses sp + 232 and sp + 240. */
.macro OS_SOCKET_ERROR
    str     wzr, [sp, #240]
    mov     w9, #4
    str     w9, [sp, #232]
    mov     w1, #OS_SOL_SOCKET
    mov     w2, #OS_SO_ERROR
    add     x3, sp, #240
    add     x4, sp, #232
    CALL_GLOBAL getsockopt
    OS_RET_INT
    tbnz    x0, #63, 1000f
    ldr     w0, [sp, #240]
    b       1001f
1000: neg   x0, x0
1001:
.endm

/* Clamp the native timeout, then pass the count, timeout and output by address. */
.macro OS_POLL
    mov     x9, #0x7FFFFFFF
    cmp     x2, x9
    csel    x2, x2, x9, lo
    stp     x22, x2, [sp, #96]
    add     x1, sp, #96
    add     x2, sp, #104
    add     x3, sp, #112
    bl      libp2p_shell_poll
    ldr     x0, [sp, #112]
.endm

/* Frame: x29, x30, x19-x28, then locals. */
.macro SENTER locals
    stp     x29, x30, [sp, #-(96 + \locals)]!
    UNWIND_SAVE_FPLR_X (96 + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, (96 + \locals)
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, (96 + \locals)
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, (96 + \locals)
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 + \locals)
    UNWIND_END_PROLOGUE
.endm

.macro SLEAVE locals
    UNWIND_BEGIN_EPILOGUE
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #(96 + \locals)
    UNWIND_RESTORE_FPLR_X (96 + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* ---------------------------------------------------------------- Winsock */

/*
 * libp2p_shell_wsa_start(context) -> status: WSAStartup 2.2; the context
 * records it. The WSADATA lies at sp, below the frame record.
 */
LOCAL_FUNCTION libp2p_shell_wsa_start
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 32
    sub     sp, sp, #OS_WSADATA_SIZE
    UNWIND_ALLOC OS_WSADATA_SIZE
    UNWIND_END_PROLOGUE
    mov     x19, x0
    mov     w0, #OS_WINSOCK_VERSION
    mov     x1, sp
    CALL_GLOBAL WSAStartup
    mov     x9, #LIBP2P_OS_ERROR
    cbnz    w0, 9f
    mov     x10, #1
    str     x10, [x19, #LIBP2P_SH_STARTED]
    mov     x9, #LIBP2P_OK
9:  mov     x0, x9
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #OS_WSADATA_SIZE
    UNWIND_FREE OS_WSADATA_SIZE
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_wsa_start
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_wsa_start_probe
    .set libp2p_shell_wsa_start_probe, libp2p_shell_wsa_start
.endif

/* Consume a started reference only when native cleanup succeeds.
 * A failed attempt leaves the flag set for a later close. */
LOCAL_FUNCTION libp2p_shell_wsa_end
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 32
    UNWIND_END_PROLOGUE
    mov     x19, x0
    ldr     x9, [x19, #LIBP2P_SH_STARTED]
    cbz     x9, 8f
    CALL_GLOBAL WSACleanup
    mov     x9, #LIBP2P_OS_ERROR
    cbnz    w0, 9f
    str     xzr, [x19, #LIBP2P_SH_STARTED]
8:  mov     x9, #LIBP2P_OK
9:  mov     x0, x9
    UNWIND_BEGIN_EPILOGUE
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_wsa_end
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_wsa_end_probe
    .set libp2p_shell_wsa_end_probe, libp2p_shell_wsa_end
.endif
/* Keep the native import displacements of adjacent checked wrappers stable. */
.space 16

/* libp2p_shell_nonblock(&socket) returns status. The caller reads
 * WSAGetLastError immediately on failure, before releasing the socket. */
LOCAL_FUNCTION libp2p_shell_nonblock
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x0, [x0]
    mov     x9, #1
    str     x9, [sp, #16]
    MOV32   x1, OS_FIONBIO
    add     x2, sp, #16
    CALL_GLOBAL ioctlsocket
    mov     x9, #LIBP2P_OS_ERROR
    cbnz    w0, 9f
    mov     x9, #0
9:  mov     x0, x9
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_nonblock
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_nonblock_probe
    .set libp2p_shell_nonblock_probe, libp2p_shell_nonblock
.endif

/* libp2p_shell_socket(context) -> status.
 * Replace the public family word with the owned socket or the negative
 * native error. Preserve the first error across cleanup. */
LOCAL_FUNCTION libp2p_shell_socket
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x0, [x0]
    mov     x1, #OS_SOCK_STREAM
    mov     x2, #OS_IPPROTO_TCP
    CALL_GLOBAL socket
    ldr     x9, [sp, #16]
    str     x0, [x9]
    add     x10, x0, #1
    cbz     x10, 8f
    mov     x0, x9
    bl      libp2p_shell_nonblock
    cbz     x0, 9f
8:  CALL_GLOBAL WSAGetLastError
    mov     w10, w0
    ldr     x9, [sp, #16]
    ldr     x0, [x9]
    neg     x10, x10
    str     x10, [x9]
    add     x10, x0, #1
    cbz     x10, 9f
    CALL_GLOBAL closesocket
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_socket
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_socket_probe
    .set libp2p_shell_socket_probe, libp2p_shell_socket
.endif
/* Keep checked Winsock import displacements stable. */
.space 48

/* libp2p_shell_accept_one(context, address, length) -> status.
 * Accept at most one connection. The original listener stays open.
 * The peer address is consumable only after successful setup. */
LOCAL_FUNCTION libp2p_shell_accept_one
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x0, [x0]
    CALL_GLOBAL accept
    ldr     x9, [sp, #16]
    str     x0, [x9]
    add     x10, x0, #1
    cbz     x10, 8f
    mov     x0, x9
    bl      libp2p_shell_nonblock
    cbz     x0, 9f
8:  CALL_GLOBAL WSAGetLastError
    mov     w10, w0
    ldr     x9, [sp, #16]
    ldr     x0, [x9]
    neg     x10, x10
    str     x10, [x9]
    add     x10, x0, #1
    cbz     x10, 9f
    CALL_GLOBAL closesocket
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_accept_one
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_accept_one_probe
    .set libp2p_shell_accept_one_probe, libp2p_shell_accept_one
.endif
/* Keep adjacent verified entries at their registered displacements. */
.space 48

/* libp2p_shell_poll(array, count, timeout, ready) -> status.
 * On native failure wait the requested interval and report zero. */
LOCAL_FUNCTION libp2p_shell_poll
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x2, [x2]
    stp     x2, x3, [sp, #16]
    ldr     x1, [x1]
    CALL_GLOBAL WSAPoll
    tbz     w0, #31, 9f
    ldr     x0, [sp, #16]
    CALL_GLOBAL Sleep
    mov     x0, #0
9:  mov     w0, w0
    ldr     x9, [sp, #24]
    str     x0, [x9]
    mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_poll
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_poll_probe
    .set libp2p_shell_poll_probe, libp2p_shell_poll
.endif

/* Preserve the import offsets of neighboring checked wrappers. */
.space 32

/*
 * libp2p_shell_no_connreset(&socket): WSAIoctl SIO_UDP_CONNRESET FALSE, so an
 * ICMP port unreachable gives the UDP socket no WSAECONNRESET. The ninth
 * argument (no completion routine) lies at sp.
 */
LOCAL_FUNCTION libp2p_shell_no_connreset
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    sub     sp, sp, #16
    UNWIND_ALLOC 16
    UNWIND_END_PROLOGUE
    stp     xzr, xzr, [sp]                  /* no callback, FALSE and byte count */
    ldr     x0, [x0]
    MOV32   x1, OS_SIO_UDP_CONNRESET
    add     x2, sp, #8
    mov     x3, #4
    mov     x4, #0
    mov     x5, #0
    add     x6, sp, #12
    mov     x7, #0
    CALL_GLOBAL WSAIoctl
    cmp     w0, #0
    mov     x9, #LIBP2P_OS_ERROR
    csel    x0, xzr, x9, eq
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #16
    UNWIND_FREE 16
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_no_connreset
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_no_connreset_probe
    .set libp2p_shell_no_connreset_probe, libp2p_shell_no_connreset
.endif

/* libp2p_shell_udp_socket(context) -> status.
 * Replace the public family word with the owned socket or the negative
 * native error. Preserve the first error across cleanup. */
LOCAL_FUNCTION libp2p_shell_udp_socket
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    ldr     x0, [x0]
    mov     x1, #OS_SOCK_DGRAM
    mov     x2, #OS_IPPROTO_UDP
    CALL_GLOBAL socket
    ldr     x9, [sp, #16]
    str     x0, [x9]
    add     x10, x0, #1
    cbz     x10, 8f
    mov     x0, x9
    bl      libp2p_shell_nonblock
    cbnz    x0, 8f
    ldr     x0, [sp, #16]
    bl      libp2p_shell_no_connreset
    b       9f
8:  CALL_GLOBAL WSAGetLastError
    mov     w10, w0
    ldr     x9, [sp, #16]
    ldr     x0, [x9]
    neg     x10, x10
    str     x10, [x9]
    add     x10, x0, #1
    cbz     x10, 9f
    CALL_GLOBAL closesocket
9:  mov     x0, #0
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_udp_socket
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_udp_socket_probe
    .set libp2p_shell_udp_socket_probe, libp2p_shell_udp_socket
.endif

/* ---------------------------------------------------------------- Addresses */

/* libp2p_shell_sockaddr(addr, sockaddr, &length): native address and byte length. */
LOCAL_FUNCTION libp2p_shell_sockaddr
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #LIBP2P_ADDR_FAMILY]
    ldr     x10, [x0, #LIBP2P_ADDR_PORT]
    rev16   w10, w10
    stp     xzr, xzr, [x1]
    stp     xzr, xzr, [x1, #16]
    cmp     x9, #6
    b.eq    1f
    mov     w11, #OS_AF_INET
    SET_FAMILY w11, x1, 16
    strh    w10, [x1, #2]
    ldr     w11, [x0, #LIBP2P_ADDR_IP]
    str     w11, [x1, #4]
    mov     x11, #16
    str     x11, [x2]
    mov     x0, #0
    ret
1:  mov     w11, #OS_AF_INET6
    SET_FAMILY w11, x1, 28
    strh    w10, [x1, #2]
    ldp     x11, x12, [x0, #LIBP2P_ADDR_IP]
    stp     x11, x12, [x1, #8]
    mov     x11, #28
    str     x11, [x2]
    mov     x0, #0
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
    ldr     w9, [x1]
    cmp     w9, #16
    b.eq    1f
    cmp     w9, #28
    b.ne    5f
    ldrh    w9, [x0]
    mov     w10, #(OS_AF_INET6)
    cmp     w9, w10
    b.ne    5f
    ldp     x11, x12, [x0, #8]
    cbnz    x11, 2f
    mov     w13, #0xffff0000
    cmp     w12, w13
    b.ne    2f
    lsr     x11, x12, #32
    b       3f
1:  ldrh    w9, [x0]
    mov     w10, #(OS_AF_INET)
    cmp     w9, w10
    b.ne    5f
    ldr     w11, [x0, #4]
3:  mov     x12, #0
    mov     x9, #4
    b       4f
2:  mov     x9, #6
4:  ldrh    w10, [x0, #2]
    rev16   w10, w10
    stp     x9, x10, [x2]
    stp     x11, x12, [x2, #16]
    mov     x0, #0
    ret
5:  mov     x0, #2
    ret
END_FUNCTION libp2p_shell_address
.ifdef LIBP2P_TEST_SHELL_ADDRESS
    .globl libp2p_shell_address_probe
    .set libp2p_shell_address_probe, libp2p_shell_address
.endif

/* ---------------------------------------------------------------- Layout */

/* Check params and compute the context layout in volatile registers. */
.macro SHELL_LAYOUT_VALUES
    ldr     x2, [x0, #LIBP2P_SP_CAPACITY]
    ldr     x3, [x0, #LIBP2P_SP_BUFFER]
    cbz     x2, 8f
    mov     x9, #65536
    cmp     x2, x9
    b.hi    8f
    mov     x9, #4096
    cmp     x3, x9
    b.lo    8f
    mov     x9, #0x40000000
    cmp     x3, x9
    b.hi    8f
    add     x3, x3, #7
    and     x3, x3, #~7
    add     x4, x3, #LIBP2P_SE_FIXED        /* stride */
    mov     x5, #(LIBP2P_SH_FIXED + 8 * LIBP2P_SHELL_ACCEPTING)   /* poll array */
    add     x6, x2, #(LIBP2P_SH_MAX_LISTEN + LIBP2P_SH_MAX_UDP + LIBP2P_SHELL_ACCEPTING)
    mov     x9, #POLL_STRIDE
    madd    x6, x6, x9, x5                  /* entries */
    madd    x7, x2, x4, x6                  /* total */
.endm

/* libp2p_shell_layout(params, layout) -> status. Produce the six layout words before borrowing context. */
LOCAL_FUNCTION libp2p_shell_layout
    UNWIND_END_PROLOGUE
    SHELL_LAYOUT_VALUES
    str     x7, [x1]
    str     x2, [x1, #8]
    str     x3, [x1, #16]
    str     x4, [x1, #24]
    str     x5, [x1, #32]
    str     x6, [x1, #40]
    mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_INVALID_CONFIG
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
    str     x7, [x1]
    mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_INVALID_CONFIG
    ret
END_FUNCTION libp2p_shell_size

/*
 * libp2p_shell_init(params, context) -> status: a context with no sockets.
 * The size field of the context gives its bytes.
 */
FUNCTION libp2p_shell_init
    stp     x29, x30, [sp, #-80]!
    UNWIND_SAVE_FPLR_X 80
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x1, [sp, #16]
    add     x1, sp, #32
    bl      libp2p_shell_layout
    cbnz    x0, 9f
    mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ldr     x1, [sp, #16]
    ldr     x2, [x1]
    ldr     x3, [sp, #32]
    cmp     x2, x3
    b.lo    9f
    /* Fill listener, UDP and pending-accept slots in one pass.
     * The layout words between the arrays are installed below. */
    mov     x5, #NONE_SOCKET
    add     x6, x1, #LIBP2P_SH_LISTEN
    mov     x7, #28
1:  str     x5, [x6]
    add     x6, x6, #8
    sub     x7, x7, #1
    cbnz    x7, 1b
    ldr     x7, [sp, #40]
    ldr     x2, [sp, #48]
    ldr     x4, [sp, #56]
    ldr     x3, [sp, #64]
    ldr     x6, [sp, #72]
    str     x7, [x1, #LIBP2P_SH_CAPACITY]
    str     x2, [x1, #LIBP2P_SH_BUFFER]
    str     x4, [x1, #LIBP2P_SH_STRIDE]
    str     xzr, [x1, #LIBP2P_SH_LISTENERS]
    str     x3, [x1, #LIBP2P_SH_POLL]
    str     x6, [x1, #LIBP2P_SH_ENTRIES]
    str     xzr, [x1, #LIBP2P_SH_UDPS]
    add     x6, x1, x6
2:  str     x5, [x6, #LIBP2P_SE_SOCKET]
    str     xzr, [x6, #LIBP2P_SE_STATE]
    str     xzr, [x6, #LIBP2P_SE_LEN]
    add     x6, x6, x4
    sub     x7, x7, #1
    cbnz    x7, 2b
    str     xzr, [x1, #LIBP2P_SH_STARTED]
    mov     x0, x1
    bl      libp2p_shell_wsa_start
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #80
    UNWIND_RESTORE_FPLR_X 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_init
    /* Preserve the relative positions of the verified Windows import thunks. */
    .space 68

/* Resolve an aligned handle buffer to a context-relative slot offset, or zero when absent. */
LOCAL_FUNCTION libp2p_shell_entry
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    and     x1, x1, #0xffffffff
    mov     x5, #0
    ldr     x3, [x0, #LIBP2P_SH_CAPACITY]
    cmp     x1, x3
    b.hs    8f
    ldr     x3, [x0, #LIBP2P_SH_ENTRIES]
    ldr     x4, [x0, #LIBP2P_SH_STRIDE]
    madd    x5, x1, x4, x3
8:  str     x5, [x2]
    mov     x0, #LIBP2P_OK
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
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    ldr     x5, [x1]
    ldr     x6, [x1, #8]
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #LIBP2P_EV_SIZE]
    str     x6, [x3, #LIBP2P_EV_KIND]
    mov     x2, #16
1:  cmp     x2, x5
    b.eq    2f
    str     xzr, [x3, x2]
    add     x2, x2, #8
    b       1b
2:  mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_shell_event
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_event_probe
    .set libp2p_shell_event_probe, libp2p_shell_event
.endif

/* libp2p_shell_room(events, &room): saturating room from the three header words. */
LOCAL_FUNCTION libp2p_shell_room
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #LIBP2P_BL_SIZE]
    ldr     x10, [x0, #LIBP2P_BL_OFFSET]
    ldr     x11, [x0, #LIBP2P_BL_COUNT]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    subs    x9, x9, x11
    csel    x9, xzr, x9, lo
    str     x9, [x1]
    mov     x0, #0
    ret
END_FUNCTION libp2p_shell_room

/* libp2p_shell_conn_event(events, request) -> status. Request holds kind, connection handle and value. */
LOCAL_FUNCTION libp2p_shell_conn_event
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #LIBP2P_BL_SIZE]
    ldr     x3, [x0, #LIBP2P_BL_OFFSET]
    ldr     x4, [x0, #LIBP2P_BL_COUNT]
    mov     x5, #LIBP2P_EV_CONN_SIZE
    ldr     x6, [x1]
    add     x3, x3, x4
    sub     x2, x2, x3
    cmp     x2, x5
    b.lo    8f
    ldr     x2, [x1, #8]
    ldr     x1, [x1, #16]
    add     x3, x0, x3
    add     x4, x4, x5
    str     x4, [x0, #LIBP2P_BL_COUNT]
    str     x5, [x3, #LIBP2P_EV_SIZE]
    str     x6, [x3, #LIBP2P_EV_KIND]
    str     x2, [x3, #LIBP2P_EV_CONN]
    str     x1, [x3, #LIBP2P_EV_ERROR]
    mov     x0, #LIBP2P_OK
    ret
8:  mov     x0, #LIBP2P_BUFFER_TOO_SMALL
    ret
END_FUNCTION libp2p_shell_conn_event
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_conn_event_probe
    .set libp2p_shell_conn_event_probe, libp2p_shell_conn_event
.endif

/* The callers reuse their private local area after its previous contents are dead. */
.macro EMIT_CONN_EVENT
    stp     x1, x2, [sp, #96]
    str     x3, [sp, #112]
    add     x1, sp, #96
    bl      libp2p_shell_conn_event
.endm

/* ---------------------------------------------------------------- Sockets */

/* libp2p_shell_drop(entry, events, error) -> status.
 * Reserve the complete CLOSED record before consuming the owned socket.
 * No close or state change on insufficient room. */
LOCAL_FUNCTION libp2p_shell_drop
    stp     x29, x30, [sp, #-16]!
    UNWIND_SAVE_FPLR_X 16
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    ldr     x3, [x1, #LIBP2P_BL_SIZE]
    ldr     x4, [x1, #LIBP2P_BL_OFFSET]
    ldr     x5, [x1, #LIBP2P_BL_COUNT]
    mov     x6, #32
    add     x4, x4, x5
    sub     x3, x3, x4
    cmp     x3, x6
    b.lo    8f
    ldr     x7, [x0, #LIBP2P_SE_HANDLE]
    ldr     x2, [x2]
    ldr     x8, [x0, #LIBP2P_SE_SOCKET]
    add     x4, x1, x4
    add     x5, x5, x6
    str     x5, [x1, #LIBP2P_BL_COUNT]
    str     x6, [x4]
    mov     x6, #LIBP2P_EVENT_CLOSED
    str     x6, [x4, #8]
    str     x7, [x4, #16]
    str     x2, [x4, #24]
    mov     x6, #-1
    str     x6, [x0, #LIBP2P_SE_SOCKET]
    str     xzr, [x0, #LIBP2P_SE_STATE]
    str     xzr, [x0, #LIBP2P_SE_LEN]
    mov     x0, x8
    CALL_GLOBAL closesocket
    mov     x0, #0
    b       9f
8:  mov     x0, #1
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #16
    UNWIND_RESTORE_FPLR_X 16
    UNWIND_END_EPILOGUE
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
    stp     x29, x30, [sp, #-144]!
    UNWIND_SAVE_FPLR_X 144
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 144
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 144
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, 144
    UNWIND_END_PROLOGUE
    mov     x19, x0
    mov     x20, x1
    ldr     x22, [x19, #LIBP2P_SE_LEN]
    cbz     x22, 9f
    ldp     x9, x10, [x20]
    ldr     x11, [x20, #16]
    sub     x9, x9, x10
    sub     x9, x9, x11
    mov     x0, #1
    cmp     x9, #64
    b.lo    10f
    mov     x21, #0
    mov     x23, #0
1:  ldr     x0, [x19, #LIBP2P_SE_SOCKET]
    add     x1, x19, #LIBP2P_SE_DATA
    add     x1, x1, x21
    sub     x2, x22, x21
    OS_SEND
    IF_WOULDBLOCK 3f
    cbz     x0, 3f
    cmp     x0, x22
    b.hi    8f
    add     x21, x21, x0
    cmp     x21, x22
    b.ne    1b
3:  cbz     x21, 9f
    add     x0, sp, #96                     /* in-buffer compaction job */
    mov     x9, #1
    stp     x9, xzr, [x0]
    stp     x22, x21, [x0, #16]
    sub     x22, x22, x21
    stp     xzr, x22, [x0, #32]
    mov     x1, x0
    add     x2, x19, #LIBP2P_SE_DATA
    bl      libp2p_shell_move
    str     x22, [x19, #LIBP2P_SE_LEN]
4:  mov     x0, x20
    mov     x1, #LIBP2P_EVENT_SENT
    ldr     x2, [x19, #LIBP2P_SE_HANDLE]
    mov     x3, x21
    EMIT_CONN_EVENT
    cbz     x23, 9f
    b       81f
8:  neg     x23, x0
    cbnz    x21, 4b
81: mov     x0, x19
    mov     x1, x20
    mov     x2, x23
    str     x2, [sp, #96]
    add     x2, sp, #96
    bl      libp2p_shell_drop
9:  mov     x0, #LIBP2P_OK
10:
    UNWIND_BEGIN_EPILOGUE
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #144
    UNWIND_RESTORE_FPLR_X 144
    UNWIND_END_EPILOGUE
    ret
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
 */
FUNCTION libp2p_shell_listen
    stp     x29, x30, [sp, #-208]!
    UNWIND_SAVE_FPLR_X 208
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 208
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 208
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, 208
    UNWIND_END_PROLOGUE
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    stp     xzr, xzr, [x21]
    stp     xzr, xzr, [x21, #16]
    str     xzr, [x21, #32]
    ldr     x9, [x19, #LIBP2P_SH_LISTENERS]
    mov     x23, #OS_EINVAL
    cmp     x9, #LIBP2P_SH_MAX_LISTEN
    b.hs    80f
    ldr     x9, [x20, #LIBP2P_ADDR_FAMILY]
    mov     x0, #OS_AF_INET
    cmp     x9, #6
    b.ne    1f
    mov     x0, #OS_AF_INET6
1:  mov     x22, x0
    OS_SOCKET
    cmp     x0, #0
    b.lt    81f
    mov     x24, x0
    mov     x0, x24
    mov     x1, #OS_SOL_SOCKET
    mov     x2, #OS_SO_LISTEN
    mov     x9, #1
    str     x9, [sp, #200]
    add     x3, sp, #200
    mov     x4, #4
    CALL_GLOBAL setsockopt
    cmp     x22, #OS_AF_INET6
    b.ne    2f
    mov     x0, x24
    mov     x1, #OS_IPPROTO_IPV6
    mov     x2, #OS_IPV6_V6ONLY
    mov     x9, #1
    str     x9, [sp, #200]
    add     x3, sp, #200
    mov     x4, #4
    CALL_GLOBAL setsockopt
2:
    mov     x0, x20
    add     x1, sp, #64
    add     x2, sp, #192
    bl      libp2p_shell_sockaddr
    mov     x0, x24
    add     x1, sp, #64
    ldr     x2, [sp, #192]
    CALL_GLOBAL bind
    cmp     w0, #0
    b.ne    82f
    mov     x0, x24
    mov     x1, #1024
    CALL_GLOBAL listen
    cmp     w0, #0
    b.ne    82f
    mov     x9, #128
    str     x9, [sp, #192]
    mov     x0, x24
    add     x1, sp, #64
    add     x2, sp, #192
    CALL_GLOBAL getsockname
    cmp     w0, #0
    b.ne    82f
    add     x0, sp, #64
    add     x1, sp, #192
    add     x2, x21, #LIBP2P_LR_ADDR
    bl      libp2p_shell_address
    ldr     x9, [x19, #LIBP2P_SH_LISTENERS]
    add     x10, x19, #LIBP2P_SH_LISTEN
    add     x10, x10, x9, lsl #3
    str     x24, [x10]
    add     x9, x9, #1
    str     x9, [x19, #LIBP2P_SH_LISTENERS]
    b       90f
81: sub     x23, xzr, x0
    b       80f
82:
    CALL_GLOBAL WSAGetLastError
    mov     w23, w0
    mov     x0, x24
    CALL_GLOBAL closesocket
80: str     x23, [x21]
90: mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #208
    UNWIND_RESTORE_FPLR_X 208
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_listen
    /* Preserve the reviewed displacements of following shell calls. */
    .space 160

/*
 * libp2p_shell_bind(context, addr, result) -> status: a non-blocking UDP
 * socket bound to the address (port 0: any), IPv6 only for an IPv6
 * address, with send and receive buffers of LIBP2P_UDP_BUFFER bytes asked
 * for; result gets 0, its socket ID and the bound address, or the OS error.
 * x19 context, x20 addr, x21 result, x22 family, x23 error, x24 socket.
 */
FUNCTION libp2p_shell_bind
    stp     x29, x30, [sp, #-208]!
    UNWIND_SAVE_FPLR_X 208
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 208
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 208
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, 208
    UNWIND_END_PROLOGUE
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    stp     xzr, xzr, [x21]
    stp     xzr, xzr, [x21, #16]
    stp     xzr, xzr, [x21, #32]
    ldr     x9, [x19, #LIBP2P_SH_UDPS]
    mov     x23, #OS_EINVAL
    cmp     x9, #LIBP2P_SH_MAX_UDP
    b.hs    80f
    ldr     x9, [x20, #LIBP2P_ADDR_FAMILY]
    mov     x0, #OS_AF_INET
    cmp     x9, #6
    b.ne    1f
    mov     x0, #OS_AF_INET6
1:  mov     x22, x0
    OS_UDP_SOCKET
    cmp     x0, #0
    b.lt    81f
    mov     x24, x0
    cmp     x22, #OS_AF_INET6
    b.ne    2f
    mov     x0, x24
    mov     x1, #OS_IPPROTO_IPV6
    mov     x2, #OS_IPV6_V6ONLY
    mov     x9, #1
    str     x9, [sp, #200]
    add     x3, sp, #200
    mov     x4, #4
    CALL_GLOBAL setsockopt
2:
    mov     x0, x24
    mov     x1, #OS_SOL_SOCKET
    mov     x2, #OS_SO_RCVBUF
    mov     x9, #LIBP2P_UDP_BUFFER
    str     x9, [sp, #200]
    add     x3, sp, #200
    mov     x4, #4
    CALL_GLOBAL setsockopt
    mov     x0, x24
    mov     x1, #OS_SOL_SOCKET
    mov     x2, #OS_SO_SNDBUF
    mov     x9, #LIBP2P_UDP_BUFFER
    str     x9, [sp, #200]
    add     x3, sp, #200
    mov     x4, #4
    CALL_GLOBAL setsockopt
    mov     x0, x20
    add     x1, sp, #64
    add     x2, sp, #192
    bl      libp2p_shell_sockaddr
    mov     x0, x24
    add     x1, sp, #64
    ldr     x2, [sp, #192]
    CALL_GLOBAL bind
    cmp     w0, #0
    b.ne    82f
    mov     x9, #128
    str     x9, [sp, #192]
    mov     x0, x24
    add     x1, sp, #64
    add     x2, sp, #192
    CALL_GLOBAL getsockname
    cmp     w0, #0
    b.ne    82f
    add     x0, sp, #64
    add     x1, sp, #192
    add     x2, x21, #LIBP2P_BR_ADDR
    bl      libp2p_shell_address
    ldr     x9, [x19, #LIBP2P_SH_UDPS]
    str     x9, [x21, #LIBP2P_BR_SOCKET]
    add     x10, x19, #LIBP2P_SH_UDP
    add     x10, x10, x9, lsl #3
    str     x24, [x10]
    add     x9, x9, #1
    str     x9, [x19, #LIBP2P_SH_UDPS]
    b       90f
81: sub     x23, xzr, x0
    b       80f
82:
    CALL_GLOBAL WSAGetLastError
    mov     w23, w0
    mov     x0, x24
    CALL_GLOBAL closesocket
80: str     x23, [x21]
90: mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #208
    UNWIND_RESTORE_FPLR_X 208
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_bind
    /* Preserve the reviewed displacements of following shell calls. */
    .space 160

/* libp2p_shell_udp_read(context, events, index) -> status.
 * Read the socket number through the index pointer. Reserve a complete
 * datagram before recvfrom. Publish only after converting the sender.
 * A failed receive or an invalid sender stops this drain. */
LOCAL_FUNCTION libp2p_shell_udp_read
    stp     x29, x30, [sp, #-208]!
    UNWIND_SAVE_FPLR_X 208
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 208
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 208
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, 208
    UNWIND_END_PROLOGUE
    mov     x19, x0
    mov     x20, x1
    ldr     x21, [x2]
    add     x9, x19, #LIBP2P_SH_UDP
    ldr     x22, [x9, x21, lsl #3]
1:  ldp     x9, x10, [x20]
    ldr     x11, [x20, #LIBP2P_BL_COUNT]
    sub     x9, x9, x10
    sub     x9, x9, x11
    cmp     x9, #(LIBP2P_EV_DG_DATA + LIBP2P_UDP_RECEIVE)
    b.lo    9f
    add     x23, x20, x10
    add     x23, x23, x11
    mov     x9, #128
    str     x9, [sp, #192]
    mov     x0, x22
    add     x1, x23, #LIBP2P_EV_DG_DATA
    mov     x2, #LIBP2P_UDP_RECEIVE
    add     x4, sp, #64
    add     x5, sp, #192
    mov     w3, #0
    CALL_GLOBAL recvfrom
    sxtw    x0, w0
    cmp     x0, #LIBP2P_UDP_RECEIVE
    b.hi    9f
    mov     x24, x0
    add     x0, sp, #64
    add     x1, sp, #192
    add     x2, x23, #LIBP2P_EV_DG_ADDR
    bl      libp2p_shell_address
    cbnz    x0, 9f
    add     x10, x24, #(LIBP2P_EV_DG_DATA + 7)
    and     x10, x10, #~7
    mov     x11, #LIBP2P_EVENT_DATAGRAM
    stp     x10, x11, [x23]
    str     x21, [x23, #LIBP2P_EV_DG_SOCKET]
    str     x24, [x23, #LIBP2P_EV_DG_COUNT]
    ldr     x11, [x20, #LIBP2P_BL_COUNT]
    add     x11, x11, x10
    str     x11, [x20, #LIBP2P_BL_COUNT]
    b       1b
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #208
    UNWIND_RESTORE_FPLR_X 208
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_udp_read
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_udp_read_probe
    .set libp2p_shell_udp_read_probe, libp2p_shell_udp_read
.endif
    /* Keep the offsets to the pinned Winsock thunks stable. */
    .space 64

/*
 * libp2p_shell_perform(context, actions, events) -> status: does the shell
 * actions of a step in order: DIAL, ADOPT, REFUSE, SEND, CLOSE and
 * SEND_DATAGRAM; results known at once go to events (CONNECTED, DIAL_FAILED,
 * SENT, CLOSED). Other kinds are the application's.
 * x19 context, x20 events, x21 action, x22 end.
 */
FUNCTION libp2p_shell_perform
    SENTER  160
    mov     x19, x0
    mov     x20, x2
    ldr     x9, [x1, #LIBP2P_BL_OFFSET]
    add     x21, x1, x9
    ldr     x9, [x1, #LIBP2P_BL_COUNT]
    add     x22, x21, x9
1:  cmp     x21, x22
    b.hs    90f
    ldr     x9, [x21, #LIBP2P_ACT_KIND]
    cmp     x9, #LIBP2P_ACTION_DIAL
    b.ne    20f

    /* DIAL */
    mov     x0, x19
    add     x1, x21, #LIBP2P_ACT_CONN
    add     x2, sp, #96
    bl      libp2p_shell_entry
    ldr     x0, [sp, #96]
    cbz     x0, 80f
    add     x23, x19, x0
    ldr     x9, [x23, #LIBP2P_SE_STATE]
    cbz     x9, 11f
    ldr     x0, [x23, #LIBP2P_SE_SOCKET]    /* a stale socket in the slot */
    OS_CLOSE
11: ldr     x9, [x21, #LIBP2P_ACT_CONN]
    str     x9, [x23, #LIBP2P_SE_HANDLE]
    str     xzr, [x23, #LIBP2P_SE_LEN]
    str     xzr, [x23, #LIBP2P_SE_STATE]
    mov     x9, #NONE_SOCKET
    str     x9, [x23, #LIBP2P_SE_SOCKET]
    ldr     x9, [x21, #(LIBP2P_ACT_DIAL_ADDR + LIBP2P_ADDR_FAMILY)]
    cmp     x9, #6
    mov     x0, #OS_AF_INET
    mov     x10, #OS_AF_INET6
    csel    x0, x10, x0, eq
    OS_SOCKET
    IF_ERROR_NEG 15f
    str     x0, [x23, #LIBP2P_SE_SOCKET]
    mov     x0, x0
    mov     x1, #OS_IPPROTO_TCP
    mov     x2, #OS_TCP_NODELAY
    OS_SETSOCKOPT_ONE
    add     x0, x21, #LIBP2P_ACT_DIAL_ADDR
    add     x1, sp, #96
    add     x2, sp, #224
    bl      libp2p_shell_sockaddr
    ldr     x2, [sp, #224]
    ldr     x0, [x23, #LIBP2P_SE_SOCKET]
    add     x1, sp, #96
    OS_CONNECT
    IF_INPROGRESS 13f
    IF_ERROR_NEG 14f
    mov     x9, #2                          /* connected at once */
    str     x9, [x23, #LIBP2P_SE_STATE]
    mov     x0, x20
    mov     x1, #LIBP2P_EVENT_CONNECTED
    ldr     x2, [x23, #LIBP2P_SE_HANDLE]
    mov     x3, #0
    EMIT_CONN_EVENT
    b       80f
13: mov     x9, #1
    str     x9, [x23, #LIBP2P_SE_STATE]
    b       80f
14: neg     x24, x0
    ldr     x0, [x23, #LIBP2P_SE_SOCKET]
    OS_CLOSE
    mov     x9, #NONE_SOCKET
    str     x9, [x23, #LIBP2P_SE_SOCKET]
    mov     x0, x24
    neg     x0, x0
15: neg     x3, x0
    mov     x0, x20
    mov     x1, #LIBP2P_EVENT_DIAL_FAILED
    ldr     x2, [x21, #LIBP2P_ACT_CONN]
    EMIT_CONN_EVENT
    b       80f

    /* ADOPT and REFUSE: the accepted socket of the token. */
20: cmp     x9, #LIBP2P_ACTION_ADOPT
    b.eq    21f
    cmp     x9, #LIBP2P_ACTION_REFUSE
    b.ne    30f
21: ldr     x10, [x21, #LIBP2P_ACT_TOKEN]
    add     x11, x19, #LIBP2P_SH_FIXED
    mov     x12, #0
22: cmp     x12, #LIBP2P_SHELL_ACCEPTING
    b.hs    80f
    ldr     x13, [x11, x12, lsl #3]
    cmp     x13, x10
    b.eq    23f
    add     x12, x12, #1
    b       22b
23: mov     x14, #NONE_SOCKET
    str     x14, [x11, x12, lsl #3]
    mov     x24, x13
    cmp     x9, #LIBP2P_ACTION_REFUSE
    b.eq    24f
    mov     x0, x19
    add     x1, x21, #LIBP2P_ACT_ADOPT_CONN
    add     x2, sp, #96
    bl      libp2p_shell_entry
    ldr     x0, [sp, #96]
    cbz     x0, 24f
    add     x23, x19, x0
    ldr     x9, [x23, #LIBP2P_SE_STATE]
    cbz     x9, 25f
    ldr     x0, [x23, #LIBP2P_SE_SOCKET]
    OS_CLOSE
25: str     x24, [x23, #LIBP2P_SE_SOCKET]
    ldr     x9, [x21, #LIBP2P_ACT_ADOPT_CONN]
    str     x9, [x23, #LIBP2P_SE_HANDLE]
    mov     x9, #2
    str     x9, [x23, #LIBP2P_SE_STATE]
    str     xzr, [x23, #LIBP2P_SE_LEN]
    b       80f
24: mov     x0, x24
    OS_CLOSE
    b       80f

    /* SEND: into the send buffer, then write what the socket takes. */
30: cmp     x9, #LIBP2P_ACTION_SEND
    b.ne    40f
    mov     x0, x19
    add     x1, x21, #LIBP2P_ACT_CONN
    add     x2, sp, #96
    bl      libp2p_shell_entry
    ldr     x0, [sp, #96]
    cbz     x0, 80f
    add     x23, x19, x0
    ldr     x9, [x23, #LIBP2P_SE_STATE]
    cmp     x9, #2
    b.ne    80f
    ldr     x9, [x23, #LIBP2P_SE_HANDLE]
    ldr     x10, [x21, #LIBP2P_ACT_CONN]
    cmp     x9, x10
    b.ne    80f
    ldr     x24, [x21, #LIBP2P_ACT_SEND_COUNT]
    ldr     x9, [x23, #LIBP2P_SE_LEN]
    ldr     x10, [x19, #LIBP2P_SH_BUFFER]
    sub     x10, x10, x9
    cmp     x24, x10
    b.ls    31f
    mov     x0, x23                         /* more than the buffer holds: the connection ends */
    mov     x1, x20
    mov     x2, #OS_EINVAL
    str     x2, [sp, #96]
    add     x2, sp, #96
    bl      libp2p_shell_drop
    b       80f
31: add     x0, sp, #96                     /* append job for a SEND action */
    ldr     x10, [x19, #LIBP2P_SH_BUFFER]
    stp     xzr, x24, [x0]
    stp     x10, xzr, [x0, #16]
    stp     x9, x24, [x0, #32]
    add     x1, x21, #LIBP2P_ACT_SEND_DATA
    add     x2, x23, #LIBP2P_SE_DATA
    bl      libp2p_shell_move_any
    ldr     x9, [x23, #LIBP2P_SE_LEN]
    add     x9, x9, x24
    str     x9, [x23, #LIBP2P_SE_LEN]
    mov     x0, x23
    mov     x1, x20
    bl      libp2p_shell_flush
    b       80f

    /* CLOSE */
40: cmp     x9, #LIBP2P_ACTION_CLOSE
    b.ne    50f
    mov     x0, x19
    add     x1, x21, #LIBP2P_ACT_CONN
    add     x2, sp, #96
    bl      libp2p_shell_entry
    ldr     x0, [sp, #96]
    cbz     x0, 80f
    add     x23, x19, x0
    ldr     x9, [x23, #LIBP2P_SE_STATE]
    cbz     x9, 41f
    ldr     x9, [x23, #LIBP2P_SE_HANDLE]
    ldr     x10, [x21, #LIBP2P_ACT_CONN]
    cmp     x9, x10
    b.ne    41f
    mov     x0, x23
    mov     x1, x20
    mov     x2, #0
    str     x2, [sp, #96]
    add     x2, sp, #96
    bl      libp2p_shell_drop
    b       80f
41: mov     x0, x20                         /* no socket: CLOSED all the same */
    mov     x1, #LIBP2P_EVENT_CLOSED
    ldr     x2, [x21, #LIBP2P_ACT_CONN]
    mov     x3, #0
    EMIT_CONN_EVENT
    b       80f

    /* SEND_DATAGRAM: sendto on the UDP socket of its ID; a datagram the OS does not take is lost, as UDP allows. */
50: cmp     x9, #LIBP2P_ACTION_SEND_DATAGRAM
    b.ne    80f
    ldr     x9, [x21, #LIBP2P_ACT_DG_SOCKET]
    ldr     x10, [x19, #LIBP2P_SH_UDPS]
    cmp     x9, x10
    b.hs    80f
    add     x10, x19, #LIBP2P_SH_UDP
    ldr     x23, [x10, x9, lsl #3]
    add     x0, x21, #LIBP2P_ACT_DG_ADDR
    add     x1, sp, #96
    add     x2, sp, #224
    bl      libp2p_shell_sockaddr
    ldr     x5, [sp, #224]
    mov     x0, x23
    add     x1, x21, #LIBP2P_ACT_DG_DATA
    ldr     x2, [x21, #LIBP2P_ACT_DG_COUNT]
    add     x4, sp, #96
    OS_SENDTO
80: ldr     x9, [x21, #LIBP2P_ACT_SIZE]
    add     x21, x21, x9
    b       1b
90: mov     x0, #LIBP2P_OK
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
 * x19 context, x20 events, x21 poll array, x22 poll count, x23 i, x24 entry,
 * x25 kind of the poll slot.
 */
FUNCTION libp2p_shell_wait
    SENTER  160
    mov     x19, x0
    mov     x20, x2
    ldr     x26, [x1]                       /* timeout */
    ldr     x21, [x19, #LIBP2P_SH_POLL]
    add     x21, x19, x21
    mov     x22, #0
    mov     x23, #0                         /* listeners */
1:  ldr     x9, [x19, #LIBP2P_SH_LISTENERS]
    cmp     x23, x9
    b.hs    2f
    add     x10, x19, #LIBP2P_SH_LISTEN
    ldr     x0, [x10, x23, lsl #3]
    mov     x1, #OS_POLLIN
    stp     x0, x1, [sp, #96]
    str     x22, [sp, #112]
    add     x0, sp, #96
    add     x1, sp, #104
    add     x2, sp, #112
    mov     x3, x21
    bl      libp2p_shell_poll_set
    add     x22, x22, #1
    add     x23, x23, #1
    b       1b
2:  mov     x23, #0                         /* connections */
3:  ldr     x9, [x19, #LIBP2P_SH_CAPACITY]
    cmp     x23, x9
    b.hs    5f
    ldr     x10, [x19, #LIBP2P_SH_ENTRIES]
    add     x10, x19, x10
    ldr     x11, [x19, #LIBP2P_SH_STRIDE]
    madd    x24, x23, x11, x10
    ldr     x9, [x24, #LIBP2P_SE_STATE]
    mov     x1, #NONE_SOCKET               /* a free slot polls no socket */
    mov     x0, x1
    mov     x1, #0
    cbz     x9, 4f
    ldr     x0, [x24, #LIBP2P_SE_SOCKET]
    mov     x1, #OS_POLLOUT
    cmp     x9, #1
    b.eq    4f
    mov     x1, #OS_POLLIN
    ldr     x10, [x24, #LIBP2P_SE_LEN]
    cbz     x10, 4f
    orr     x1, x1, #OS_POLLOUT
4:  stp     x0, x1, [sp, #96]
    str     x22, [sp, #112]
    add     x0, sp, #96
    add     x1, sp, #104
    add     x2, sp, #112
    mov     x3, x21
    bl      libp2p_shell_poll_set
    add     x22, x22, #1
    add     x23, x23, #1
    b       3b
5:  mov     x23, #0                         /* UDP sockets */
51: ldr     x9, [x19, #LIBP2P_SH_UDPS]
    cmp     x23, x9
    b.hs    52f
    add     x10, x19, #LIBP2P_SH_UDP
    ldr     x0, [x10, x23, lsl #3]
    mov     x1, #OS_POLLIN
    stp     x0, x1, [sp, #96]
    str     x22, [sp, #112]
    add     x0, sp, #96
    add     x1, sp, #104
    add     x2, sp, #112
    mov     x3, x21
    bl      libp2p_shell_poll_set
    add     x22, x22, #1
    add     x23, x23, #1
    b       51b
52: mov     x0, x21
    mov     x2, x26
    OS_POLL
    cbz     x0, 90f

    /* Listeners: accept while there is room. */
    mov     x23, #0
6:  ldr     x9, [x19, #LIBP2P_SH_LISTENERS]
    cmp     x23, x9
    b.hs    7f
    mov     x0, x23
    mov     x1, x21
    str     x0, [sp, #96]
    add     x0, sp, #96
    add     x2, sp, #104
    bl      libp2p_shell_poll_events
    ldr     x0, [sp, #104]
    tst     x0, #OS_POLLIN
    b.eq    61f
    mov     x0, x19
    mov     x1, x20
    add     x9, x19, #LIBP2P_SH_LISTEN
    add     x2, x9, x23, lsl #3
    bl      libp2p_shell_accept
61: add     x23, x23, #1
    b       6b

    /* Connections. */
7:  ldr     x25, [x19, #LIBP2P_SH_LISTENERS]
    mov     x23, #0
8:  ldr     x9, [x19, #LIBP2P_SH_CAPACITY]
    cmp     x23, x9
    b.hs    91f
    ldr     x10, [x19, #LIBP2P_SH_ENTRIES]
    add     x10, x19, x10
    ldr     x11, [x19, #LIBP2P_SH_STRIDE]
    madd    x24, x23, x11, x10
    add     x0, x25, x23
    mov     x1, x21
    str     x0, [sp, #96]
    add     x0, sp, #96
    add     x2, sp, #104
    bl      libp2p_shell_poll_events
    ldr     x0, [sp, #104]
    mov     x26, x0
    cbz     x26, 89f
    ldr     x9, [x24, #LIBP2P_SE_STATE]
    cbz     x9, 89f
    cmp     x9, #1
    b.ne    81f
    ldr     x0, [x24, #LIBP2P_SE_SOCKET]    /* a dial ended */
    OS_SOCKET_ERROR
    cbnz    x0, 80f
    mov     x9, #2
    str     x9, [x24, #LIBP2P_SE_STATE]
    mov     x0, x20
    mov     x1, #LIBP2P_EVENT_CONNECTED
    ldr     x2, [x24, #LIBP2P_SE_HANDLE]
    mov     x3, #0
    EMIT_CONN_EVENT
    b       89f
80: mov     x27, x0
    ldr     x0, [x24, #LIBP2P_SE_SOCKET]
    OS_CLOSE
    mov     x9, #NONE_SOCKET
    str     x9, [x24, #LIBP2P_SE_SOCKET]
    str     xzr, [x24, #LIBP2P_SE_STATE]
    mov     x0, x20
    mov     x1, #LIBP2P_EVENT_DIAL_FAILED
    ldr     x2, [x24, #LIBP2P_SE_HANDLE]
    mov     x3, x27
    EMIT_CONN_EVENT
    b       89f
81: tst     x26, #OS_POLLOUT
    b.eq    82f
    mov     x0, x24
    mov     x1, x20
    bl      libp2p_shell_flush
    ldr     x9, [x24, #LIBP2P_SE_STATE]
    cbz     x9, 89f
82: mov     x9, #(OS_POLLIN | OS_POLLHUP | OS_POLLERR)
    tst     x26, x9
    b.eq    89f
    mov     x0, x20                         /* read into a RECEIVED event */
    add     x1, sp, #96
    bl      libp2p_shell_room
    ldr     x0, [sp, #96]
    subs    x27, x0, #(LIBP2P_EV_DATA + 8)
    b.ls    89f
    mov     x9, #LIBP2P_RECEIVE_MAX
    cmp     x27, x9
    csel    x27, x27, x9, lo
    ldr     x9, [x20, #LIBP2P_BL_OFFSET]
    ldr     x10, [x20, #LIBP2P_BL_COUNT]
    add     x28, x20, x9
    add     x28, x28, x10                   /* the event, not yet in the list */
    ldr     x0, [x24, #LIBP2P_SE_SOCKET]
    add     x1, x28, #LIBP2P_EV_DATA
    mov     x2, x27
    OS_RECV
    IF_WOULDBLOCK 89f
    IF_ERROR_NEG 83f
    cbz     x0, 84f
    mov     x9, x0
    add     x10, x9, #(LIBP2P_EV_DATA + 7)
    and     x10, x10, #~7
    str     x10, [x28, #LIBP2P_EV_SIZE]
    mov     x11, #LIBP2P_EVENT_RECEIVED
    str     x11, [x28, #LIBP2P_EV_KIND]
    ldr     x11, [x24, #LIBP2P_SE_HANDLE]
    str     x11, [x28, #LIBP2P_EV_CONN]
    str     x9, [x28, #LIBP2P_EV_COUNT]
    ldr     x11, [x20, #LIBP2P_BL_COUNT]
    add     x11, x11, x10
    str     x11, [x20, #LIBP2P_BL_COUNT]
    b       89f
83: neg     x2, x0
    b       85f
84: mov     x2, #0                          /* the peer closed */
85: mov     x0, x24
    mov     x1, x20
    str     x2, [sp, #96]
    add     x2, sp, #96
    bl      libp2p_shell_drop
89: add     x23, x23, #1
    b       8b

    /* UDP sockets: their datagrams. */
91: mov     x23, #0
92: ldr     x9, [x19, #LIBP2P_SH_UDPS]
    cmp     x23, x9
    b.hs    90f
    ldr     x9, [x19, #LIBP2P_SH_LISTENERS]
    ldr     x10, [x19, #LIBP2P_SH_CAPACITY]
    add     x0, x9, x10
    add     x0, x0, x23
    mov     x1, x21
    str     x0, [sp, #96]
    add     x0, sp, #96
    add     x2, sp, #104
    bl      libp2p_shell_poll_events
    ldr     x0, [sp, #104]
    mov     x9, #(OS_POLLIN | OS_POLLHUP | OS_POLLERR)
    tst     x0, x9
    b.eq    93f
    mov     x0, x19
    mov     x1, x20
    str     x23, [sp, #96]
    add     x2, sp, #96
    bl      libp2p_shell_udp_read
93: add     x23, x23, #1
    b       92b
90: mov     x0, #LIBP2P_OK
    SLEAVE  160
END_FUNCTION libp2p_shell_wait

/* libp2p_shell_accept(context, events, listener) -> status.
 * The listener pointer names its entry in the context. Reserve the first
 * free pending slot and a complete event before accepting a connection.
 * Clear the address words in case the OS supplies an unknown family. */
LOCAL_FUNCTION libp2p_shell_accept
    stp     x29, x30, [sp, #-208]!
    UNWIND_SAVE_FPLR_X 208
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, 208
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, 208
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, 208
    UNWIND_END_PROLOGUE
    mov     x19, x0
    mov     x20, x1
    ldr     x21, [x2]
    ldp     x9, x10, [x20]
    ldr     x11, [x20, #LIBP2P_BL_COUNT]
    sub     x9, x9, x10
    sub     x9, x9, x11
    cmp     x9, #LIBP2P_EV_ACCEPTED_SIZE
    b.lo    9f
    add     x23, x20, x10
    add     x23, x23, x11
    add     x22, x19, #LIBP2P_SH_FIXED
    mov     x24, #LIBP2P_SHELL_ACCEPTING
1:  ldr     x9, [x22]
    add     x9, x9, #1
    cbz     x9, 2f
    add     x22, x22, #8
    sub     x24, x24, #1
    cbnz    x24, 1b
    b       9f
2:  mov     x9, #128
    str     x9, [sp, #192]
    str     x21, [sp, #200]
    add     x0, sp, #200
    add     x1, sp, #64
    add     x2, sp, #192
    OS_ACCEPT
    ldr     x0, [sp, #200]
    cmp     x0, #0
    b.lt    9f
    mov     x24, x0
    mov     x1, #OS_IPPROTO_TCP
    mov     x2, #OS_TCP_NODELAY
    str     x2, [sp, #200]
    add     x3, sp, #200
    mov     x4, #4
    CALL_GLOBAL setsockopt
    stp     xzr, xzr, [x23, #24]
    stp     xzr, xzr, [x23, #40]
    add     x0, sp, #64
    add     x1, sp, #192
    add     x2, x23, #LIBP2P_EV_ACCEPTED_ADDR
    bl      libp2p_shell_address
    str     x24, [x22]
    mov     x9, #LIBP2P_EV_ACCEPTED_SIZE
    mov     x10, #LIBP2P_EVENT_ACCEPTED
    stp     x9, x10, [x23]
    str     x24, [x23, #LIBP2P_EV_TOKEN]
    ldr     x11, [x20, #LIBP2P_BL_COUNT]
    add     x11, x11, x9
    str     x11, [x20, #LIBP2P_BL_COUNT]
9:  mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #208
    UNWIND_RESTORE_FPLR_X 208
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_accept
.ifdef LIBP2P_TEST_SHELL_ENTRY
    .globl libp2p_shell_accept_probe
    .set libp2p_shell_accept_probe, libp2p_shell_accept
.endif
    /* Keep the reviewed import thunks at their existing offsets. */
    .space 32

/* libp2p_shell_close(context) -> status: closes every socket. */
FUNCTION libp2p_shell_close
    stp     x29, x30, [sp, #-48]!
    UNWIND_SAVE_FPLR_X 48
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    str     xzr, [x0, #LIBP2P_SH_LISTENERS]
    str     xzr, [x0, #LIBP2P_SH_UDPS]
    add     x6, x0, #LIBP2P_SH_LISTEN
    mov     x7, #24
    mov     x4, #0
1:  ldr     x0, [x6]
    mov     x5, #NONE_SOCKET
    str     x5, [x6]
    cbnz    x4, 3f
    add     x6, x6, #8
    sub     x5, x7, #21
    cbnz    x5, 4f
    add     x6, x6, #32                    /* skip startup, poll, entries, UDP count */
    b       4f
3:  str     xzr, [x6, #LIBP2P_SE_STATE]
    add     x6, x6, x4
4:  add     x5, x0, #1
    cbz     x5, 5f
    str     x6, [sp, #24]
    str     x7, [sp, #32]
    str     x4, [sp, #40]
    CALL_GLOBAL closesocket
    ldr     x6, [sp, #24]
    ldr     x7, [sp, #32]
    ldr     x4, [sp, #40]
5:  sub     x7, x7, #1
    cbnz    x7, 1b
    ldr     x0, [sp, #16]
    cbnz    x4, 6f
    ldr     x6, [x0, #LIBP2P_SH_ENTRIES]
    add     x6, x0, x6
    ldr     x7, [x0, #LIBP2P_SH_CAPACITY]
    ldr     x4, [x0, #LIBP2P_SH_STRIDE]
    b       1b
6:  bl      libp2p_shell_wsa_end
    mov     x0, #LIBP2P_OK
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #48
    UNWIND_RESTORE_FPLR_X 48
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_close
    /* Preserve the verified native call displacements. */
    .space 192

/* libp2p_shell_poll_set(&socket, &events, &index, array) -> status. */
LOCAL_FUNCTION libp2p_shell_poll_set
    UNWIND_END_PROLOGUE
    ldr     x2, [x2]
    add     x3, x3, x2, lsl #POLL_SHIFT
    ldr     x4, [x0]
    str     x4, [x3]
    ldrh    w1, [x1]
    strh    w1, [x3, #8]
    strh    wzr, [x3, #10]
    mov     x0, #0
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
    ldr     x0, [x0]
    add     x1, x1, x0, lsl #POLL_SHIFT
    ldrh    w0, [x1, #10]
    str     x0, [x2]
    mov     x0, #0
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
    stp     x29, x30, [sp, #-32]!
    UNWIND_SAVE_FPLR_X 32
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
    str     x0, [sp, #16]
    add     x0, x0, #LIBP2P_TICK_ENTROPY
    CALL_GLOBAL QueryPerformanceCounter
    cbz     w0, 8f
    ldr     x6, [sp, #16]
    add     x0, x6, #(LIBP2P_TICK_ENTROPY + 8)
    CALL_GLOBAL QueryPerformanceFrequency
    cbz     w0, 8f
    ldr     x6, [sp, #16]
    ldr     x9, [x6, #LIBP2P_TICK_ENTROPY]
    ldr     x10, [x6, #(LIBP2P_TICK_ENTROPY + 8)]
    udiv    x11, x9, x10
    msub    x12, x11, x10, x9
    MOV32   x13, 1000000
    mul     x11, x11, x13
    mul     x12, x12, x13
    udiv    x12, x12, x10
    add     x11, x11, x12
    str     x11, [x6, #LIBP2P_TICK_US]
    mov     x13, #1000
    udiv    x11, x11, x13
    str     x11, [x6, #LIBP2P_TICK_NOW]
    add     x0, x6, #LIBP2P_TICK_ENTROPY
    CALL_GLOBAL GetSystemTimeAsFileTime
    ldr     x6, [sp, #16]
    ldr     x9, [x6, #LIBP2P_TICK_ENTROPY]
    movz    x10, #0x8000                    /* 116444736000000000: 1970-01-01 in 100 ns units since 1601 */
    movk    x10, #0xD53E, lsl #16
    movk    x10, #0xB1DE, lsl #32
    movk    x10, #0x019D, lsl #48
    sub     x9, x9, x10
    MOV32   x10, 10000000
    udiv    x9, x9, x10
    str     x9, [x6, #LIBP2P_TICK_UNIX]
    mov     x0, #0
    add     x1, x6, #LIBP2P_TICK_ENTROPY
    mov     w2, #32
    mov     w3, #OS_RNG_FLAGS
    CALL_GLOBAL BCryptGenRandom
    cbnz    w0, 8f
    mov     x0, #LIBP2P_OK
    b       9f
8:  mov     x0, #LIBP2P_OS_ERROR
9:  UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #32
    UNWIND_RESTORE_FPLR_X 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION libp2p_shell_clock
/* Preserve checked Winsock import displacements. */
.space 16
