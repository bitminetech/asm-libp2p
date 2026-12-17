# Accepting a socket

## Sources

The [pinned shell behavior](https://github.com/bitminetech/asm-libp2p/blob/a98a94e133a62ff146acb72b0644264054e4287e/docs/reference/shell.md#function-libp2p_shell_accept_one), [macOS 11.0 and Windows 10 profiles](https://github.com/bitminetech/asm-libp2p/blob/a98a94e133a62ff146acb72b0644264054e4287e/platform/deps.sh#L12-L13) and [current interface](../reference/shell.md#function-libp2p_shell_accept_one) define the [reference](../../lean/Reference/ShellAcceptOne.lean). Accept takes the native listener and two pointers to the peer storage. The length word starts at 128. The low four bytes hold the native length and the high four remain zero.

## Assumptions and ownership

The enclosing operation has committed to taking one connection and has allocated its tracking slot and event capacity. This thread has exclusive access to the listener during the call, uses a non-blocking Internet listener for normal operation and has initialized Winsock on Windows. An invalid listener is allowed as a native rejection case. Native operations complete synchronously under ordinary scheduling with no cancellation, callbacks, retained pointer or outstanding operation. They may clobber volatile registers, use private runtime storage and overwrite the Windows x86-64 home area. Darwin exposes a readable aligned thread errno cell. Winsock reports the low 32 bits of its thread error. Native errors are nonzero. All inputs, addresses, peer data, handles, operation choices and outcomes are public.

The OS either reports the all-ones sentinel or supplies a fresh socket distinct from the listener, a peer address within the supplied storage and a length at most 128. Darwin returns a signed 32-bit descriptor. Winsock supplies a 64-bit handle in the nonnegative signed range. The shell takes the thread error immediately after failure. On [Darwin preparation](shell-prepare.md) or [Winsock setup](shell-nonblock.md) failure the profile assumes a single close releases this private, non-lingering socket with no pending work. The original thread error survives close in the result word. Failure never transfers a socket or publishes peer data.

## Checks

The proofs establish the native arguments and permissions, preserve the peer bytes and length from the native response across all later calls, prove each setup call from its actual entry state and return only the modeled ownership outcome. The execution bounds are 100 modeled steps on Darwin and 80 on Windows. A named response counts as one step and the bound excludes native scheduling time.

The [linked check](../../verification/shell-accept-one/check-linked.py) checks the caller's stack locations, input size, result load, accept entry, helper calls, native thunks and import slots. The ISA models, decoder, LLVM extraction, loader mapping and native contracts are trusted. The [reference cases](../../verification/shell-accept-one/ReferenceVectors.lean) cover rejection, preparation failures and success. The native loop checks a rejected descriptor and exercises a successful loopback accept.
