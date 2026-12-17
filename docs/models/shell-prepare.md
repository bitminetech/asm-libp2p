# Darwin socket preparation

## Source

The [pinned shell requirements](https://github.com/bitminetech/asm-libp2p/blob/c66b0084e315f2f84dab68220a0e691b82911daf/docs/reference/shell.md#function-libp2p_shell_prepare) and the [macOS 11.0 SDK profile](https://github.com/bitminetech/asm-libp2p/blob/c66b0084e315f2f84dab68220a0e691b82911daf/platform/deps.sh#L12) define the [reference](../../lean/Reference/ShellPrepare.lean). Preparation calls the [descriptor wrapper](shell-fcntl.md) twice. After both setters succeed it calls libSystem setsockopt at SOL_SOCKET (65535) with SO_NOSIGPIPE (4130), a pointer to the low four bytes of a little-endian one and length four.

## Assumptions

The socket owner supplies the public descriptor and setter pairs, exclusive access to the socket and its open file description, aligned disjoint storage and private stack space. All argument locations, outcomes, errors and prior option states are public. No secret data influences the request sequence.

The [ARM64](../../lean/Models/ShellPrepareARM64Trace.lean) and [x86-64](../../lean/Models/ShellPrepareX86_64Trace.lean) native boundaries cover synchronous library imports including their linked jump veneers. Native runtime state, errno storage, waiting time, private stack below the call frame and loader resolution are external. The services complete under ordinary scheduling, make no callbacks, retain no pointers, may clobber volatile registers and obey the Darwin ABI. The final operation reads the four-byte option and sets the flag on success. Failure leaves it unchanged and sets the thread error. Previously established options remain in effect. The caller owns cleanup on failure.

## Checks

Each control call establishes the descriptor wrapper's entry requirements, follows the proved instruction segments to the native request, and returns through its checked continuation. The [binding check](../../verification/shell-prepare/check-linked.py) verifies both wrappers, all three callers, the two control edges, the probe aliases and the native stubs and indirect symbols. The ISA models, scoped decoder, LLVM extraction tools and native contracts are trusted. The [reference vectors](../../verification/shell-prepare/ReferenceVectors.lean) check every stopping point and all initial flag combinations. The native loop probe uses both datagram and stream sockets and a rejected descriptor.
