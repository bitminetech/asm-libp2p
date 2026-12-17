# Nonblocking socket mode on Windows

## Source

The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/fdebdb31929e75c435ed5509eafb1257a4d80406/docs/reference/shell.md#function-libp2p_shell_nonblock) and [ioctlsocket](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-ioctlsocket) define the operation. The [reference](../../lean/Reference/ShellNonblock.lean) requests FIONBIO with a nonzero Windows unsigned long. All 64 socket bits must reach the API.

## Assumptions

- Windows 10 or later supplies Winsock 2.2 and resolves WS2_32!ioctlsocket through the checked import. The native boundary includes the thunk, API and native return. The environment supplies native stack headroom and synchronous completion without retained pointers or callbacks into borrowed storage.
- The caller owns any live socket and stabilizes the input and stack. No other operation changes the socket mode or thread error during the call. The model projects the socket mode and the last error on failure. A rejected request leaves the mode unchanged. The caller can read the thread error before invoking another Winsock operation.
- The [ARM64 contract](../../lean/Models/ShellNonblockARM64Contract.lean) and [x86-64 contract](../../lean/Models/ShellNonblockX86_64Contract.lean) permit arbitrary volatile clobbers, private native storage, writes in the private mode slot and writes in the x86-64 home area. The four-byte mode occupies the low half of an aligned eight-byte slot. The wrapper initializes the full slot.

## Checks

- The proofs establish aligned call entry with the request in the native argument registers and the mode word in readable, writable storage. Every permitted return restores the caller ABI and preserves memory outside the private stack.
- The [binary checker](../../verification/shell-nonblock/check-linked.py) checks all three caller sites and argument setups, the aliased production image, native destination, thunk and import slot. LLVM object tools, the PE loader, native semantics and pinned ISA models are trusted.
