# Receiving UDP datagrams

The [Lean reference](../../lean/Reference/ShellUdpRead.lean) uses the shell event layout and the platform-specific [sender conversion](../../lean/Reference/ShellAddress.lean). The socket, its slot and the event list belong exclusively to the caller. The event list starts with extent, offset 24 and an eight-byte-aligned published count. The index word, context, events, stack, code and return locations must be mapped and separate as specified by the target boundary.

## Native boundary

Linux uses the recvfrom syscall with flag 64. Darwin calls recvfrom with flag 128. Winsock calls recvfrom with flags zero on a nonblocking socket. The service receives a 2,048-byte payload span, a 128-byte sender buffer and a four-byte length initialized to 128. On Windows x86-64 the caller supplies the native home area and both stack arguments.

A synchronous call preserves the native ABI and retains no pointers. Each reply records the bytes copied and, on success, the returned sender fields. A negative or oversized result ends the drain. A malformed sender also stops publication. The service can leave partial data in unused payload space on failure. A datagram larger than the supplied payload span may be truncated or rejected by the OS.

## Publication and observations

The published record contains eight words followed by the copied payload and up to seven padding bytes. The words are the rounded total size, kind 24, slot index, four sender words and payload length. Readers use the payload length and ignore padding. Each successful iteration consumes at least 64 bytes. The [linked checker](../../verification/shell-udp-read/check-linked.py) checks the receive boundary and the address call.

The event layout, socket, slot, reply lengths, sender fields and errors are public. With these fixed, payload values do not choose the sequence of attempts or conversions. Time inside the OS is outside the instruction model.
