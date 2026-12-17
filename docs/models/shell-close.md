# Closing a shell context

The [shell contract](https://github.com/bitminetech/asm-libp2p/blob/f2530ad9df72abdeaaa1bf5c47a97d2655ee9585/docs/reference/shell.md#function-libp2p_shell_close) assigns every socket to one context. The [reference](../../lean/Reference/ShellClose.lean) enumerates descriptors from the initial table. It skips the four metadata words after the listener array. Connections start at the byte offset in word 11, with a positive, eight-byte aligned stride of at least 32 bytes. The capacity is between 1 and 65536. All entries must fit inside the accessible region without wraparound.

The caller stops users of the context and owns the entire table until return. Each live handle occurs once. The caller supplies ordinary readable and writable memory, valid instruction mappings, a separate writable stack and native call headroom. RISC-V peers may only make the disjoint writes allowed by the memory model. No callback or other thread may observe intermediate retirement. Buffered data survives close and remains private to the owner.

## Service boundary

Each non-sentinel socket passes to the same [synchronous close service](shell-drop.md) used by drop. The Linux syscall, Darwin close veneer or Winsock closesocket import consumes ownership before returning. Diagnostics after consumption are ignored. This excludes interruptions or linger modes that can leave a handle owned by the caller. The service must preserve the native ABI and retain no pointers. The caller keeps the context available for a retry if [Winsock cleanup](shell-wsa-end.md) leaves a reference outstanding. A retry sees only unused sockets. The Windows proof includes the wrapper's equal theorem and the image check resolves its call target.

## Observations

The layout, addresses, socket values, ownership flag, service results and traversal order are public. Branches and instruction addresses may depend on them. Private buffered bytes do not select a branch, address or service argument. The trace includes architectural execution and named service transitions. It excludes scheduling, hardware speculation and time within the OS.
