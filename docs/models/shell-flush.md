# Flushing a send queue

The [shell interface](https://github.com/bitminetech/asm-libp2p/blob/da87c6d06d1d0b944d95b9f66c1e7b8ef1c4144b/docs/reference/shell.md#function-libp2p_shell_flush) and [platform dependencies](https://github.com/bitminetech/asm-libp2p/blob/da87c6d06d1d0b944d95b9f66c1e7b8ef1c4144b/platform/deps.sh) supply the connection layout and service boundary. The [reference](../../lean/Reference/ShellFlush.lean) takes one service reply per attempted suffix. A count must fit the request. Each positive reply consumes at least one byte, so the initial queue length bounds the number of attempts. A zero reply stops the operation even if the socket remains writable.

The caller owns the socket, entry, queued bytes at offset 32 and the whole event list for the duration of the operation. Use ordinary memory, a separate stack and executable mappings for the linked code. RISC-V peers must respect the disjoint memory conditions. The [event appender](../reference/shell.md#function-libp2p_shell_conn_event) needs 32 bytes per completion. Reserving two slots before the first send allows a partial write followed by an error. In that case the entry retires without compaction. Otherwise a forward move preserves the remaining bytes in order.

## Native services

Linux uses sendto with a null destination and flags 0x4040 for MSG_DONTWAIT and MSG_NOSIGNAL. Error 11 defers the remaining bytes. Darwin sockets have SO_NOSIGPIPE set. The send call uses flag 128 and reads error 35 for would-block through the thread's private errno pointer. Winsock uses signed 32-bit results, reads WSAGetLastError on failure and treats 10035 as would-block. Windows x86-64 calls have a 32-byte home area. Fatal errors use the [socket retirement boundary](shell-drop.md).

Each service returns synchronously, reads only the supplied prefix of the queue within the requested range, retains no pointer and respects the native ABI. The peer may observe the accepted bytes. The OS must preserve caller memory apart from private service storage, including the Darwin error cell. The [linked checker](../../verification/shell-flush/check-linked.py) resolves the send and error boundaries and all three internal calls.

## Observations

Addresses, sizes, handles, queue length, event capacity and service replies are public. With those inputs fixed, payload bytes do not choose the send schedule, compaction range or completion sequence. The model excludes scheduling delays and the time spent inside native services.
