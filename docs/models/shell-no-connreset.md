# UDP port unreachable reporting on Windows

## Source

The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/87f61e691467d1b63a2a58216a40cc16d9c11c61/docs/reference/shell.md#function-libp2p_shell_no_connreset), [WSAIoctl](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-wsaioctl) and [Winsock IOCTLs](https://learn.microsoft.com/en-us/windows/win32/winsock/winsock-ioctls) define the interaction. The [reference](../../lean/Reference/ShellNoConnreset.lean) requests SIO_UDP_CONNRESET with a zero BOOL. The caller may continue to use the socket after a rejected request.

## Assumptions

- Windows 10 or later provides Winsock 2.2 and resolves WS2_32!WSAIoctl. The named boundary includes the import thunk and native return. The operation is synchronous with null overlapped and completion arguments. The environment supplies native stack space, retains no pointers and makes no callbacks into borrowed storage.
- The caller stabilizes the handle buffer and owns any live socket exclusively. A successful request disables reporting. A failure leaves the prior policy in place. The native model projects that setting and the thread error on failure.
- The [ARM64 contract](../../lean/Models/ShellNoConnresetARM64Contract.lean) and [x86-64 contract](../../lean/Models/ShellNoConnresetX86_64Contract.lean) allow arbitrary volatile registers and native private storage. The native function can write the private argument slot and x86-64 home space. A zeroed eight-byte slot supplies the four-byte input in its low half and a separate writable byte count in its high half.

## Checks

- The proofs establish call entry, all nine register and stack arguments and the wrapper's response to every permitted native return. They preserve nonvolatile state and caller memory outside the private stack.
- The [linked check](../../verification/shell-no-connreset/check-linked.py) checks the socket caller, preceding nonblocking call and branch, production image and test alias, native destination, thunk and import slot. LLVM object tools, the PE loader, Windows API semantics and pinned ISA models are trusted.
