# Closing a connection

## Sources

The [pinned shell contract](https://github.com/bitminetech/asm-libp2p/blob/bfac85b05eb6414ef202ad724197a104aab57e34/docs/reference/shell.md#function-libp2p_shell_drop), [native dependencies](https://github.com/bitminetech/asm-libp2p/blob/bfac85b05eb6414ef202ad724197a104aab57e34/platform/deps.sh) and [argument requirements](../reference/shell.md#function-libp2p_shell_drop) define the operation. The [reference](../../lean/Reference/ShellDrop.lean) reuses the connection event layout and describes exactly which bytes and ownership token change.

## Assumptions

The caller hands over one initialized, exclusive, quiescent socket with no blocking linger. A completed close consumes that socket. There are no delayed accesses to borrowed storage. The environment preserves ABI state and the caller's memory except for permitted private stack storage. The implementation makes no retry. The transfer assumption excludes a failed native close that leaves a live socket in the caller's ownership.

Linux uses the close syscall at SYSCALL 3 on x86-64 and SVC or ECALL 57 on ARM64 or RISC-V. The boundary begins at the trap and resumes at the following instruction. Darwin uses the libSystem close stub and Winsock uses closesocket, including the reserved x86-64 home area. The [linked checker](../../verification/shell-drop/check-linked.py) resolves the actual import sites, checks the trap encodings and verifies all four internal error-pointer setups. The loader and the pinned ISA and OS models are trusted.

## Observations

The list dimensions, buffer and stack addresses, code and return addresses, resource identity and native operation are public. Only the room check selects a path. Error and handle words are passed through without changing control flow or access addresses. The scalar timing claim excludes the operating system, scheduling, caches and speculative execution. RISC-V permits independently owned peer writes between retired instructions. No caller has access to the borrowed regions until return.
