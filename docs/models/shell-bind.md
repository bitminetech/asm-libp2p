# Binding a UDP socket

The [Lean reference](../../lean/Reference/ShellBind.lean) follows the [shell contract](../reference/shell.md#function-libp2p_shell_bind) and the platform socket interfaces. The caller provides exclusive access to the socket table and result, readable address words and a private stack. All three buffers are eight-byte aligned. Code and return addresses remain separate from writable storage. In the context, the word at byte 96 counts occupied UDP slots. Four handle words start at byte 104.

## Native calls

Linux uses the socket syscall with nonblocking and close-on-exec flags. The other targets call the verified [UDP socket constructor](../../lean/Reference/ShellUdpSocket.lean). The shell expects valid handles with the sign bit clear and positive native error numbers. Each synchronous call preserves the target ABI and releases borrowed pointers on return. The caller provides space for native calls, including the Windows x86-64 home area and the Darwin thread-local error cell where applicable.

The IPv6-only option precedes the receive and send buffer requests. The shell ignores all three option statuses. It passes the [encoded address](../../lean/Reference/ShellSockaddr.lean) and its native length to bind. The subsequent getsockname call may write at most 128 address bytes and the four-byte length. On success the returned length must fit the buffer. The [address decoder](../../lean/Reference/ShellAddress.lean) handles IPv4, IPv6 and mapped IPv4. An unrecognized native address leaves the four cleared address words in place.

## Ownership and observations

The shell clears six result words before checking capacity. A full table or constructor failure leaves the table unchanged. A failed bind or local address lookup closes the new handle exactly once after saving the error. On success the result holds zero, the slot index and the local address. The table gains the handle before the count increases.

Capacity, address family, socket identifiers, addresses and service replies are public. The proof follows the exact instruction and memory traces between native calls and includes both address converters. It bounds option requests by three. Time inside the OS is outside the instruction model. The [binary check](../../verification/shell-bind/check-linked.py) compares linked bytes and checks the call destinations on all seven targets.
