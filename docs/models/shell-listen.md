# Opening a TCP listener

The [Lean reference](../../lean/Reference/ShellListen.lean) follows the [shell contract](../reference/shell.md#function-libp2p_shell_listen) and the platform socket interfaces. The caller provides exclusive access to the socket table and result, readable address words and a private stack. All three buffers are eight-byte aligned. Code and return addresses remain separate from writable storage. In the context, the word at byte 32 counts occupied listener slots. Four handle words start at byte 40.

## Native calls

Linux uses the socket syscall with nonblocking and close-on-exec flags. The other targets call the verified [TCP socket constructor](../../lean/Reference/ShellSocket.lean). The shell expects valid handles with the sign bit clear and positive native error numbers. Each synchronous call preserves the target ABI and releases borrowed pointers on return. The caller provides space for native calls, including the Windows x86-64 home area and the Darwin thread-local error cell where applicable.

The shell requests address reuse on Linux and macOS or exclusive address use on Windows. For IPv6 it also requests IPv6-only mode. Both options are best effort. It passes the [encoded address](../../lean/Reference/ShellSockaddr.lean) and its native length to bind, then calls listen with a backlog of 1024. The subsequent getsockname call may write at most 128 address bytes and the four-byte length. On success the returned length must fit the buffer. The [address decoder](../../lean/Reference/ShellAddress.lean) handles IPv4, IPv6 and mapped IPv4. An unrecognized native address leaves the four cleared address words in place.

## Ownership and observations

The shell clears five result words before checking capacity. A full table or constructor failure leaves the table unchanged. A failure in bind, listen or local address lookup closes the new handle exactly once after saving the error. On success the result holds zero and the local address. The table gains the handle before the count increases.

Capacity, address family, socket identifiers, addresses and service replies are public. The proof follows the exact instruction and memory traces between native calls and includes both address converters. It bounds option requests by two. Time inside the OS is outside the instruction model. The [binary check](../../verification/shell-listen/check-linked.py) compares linked bytes and checks the call destinations on all seven targets.
