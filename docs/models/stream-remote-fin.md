# Stream remote FIN

## Source

- The [stream contract](../reference/streams.md#function-libp2p_stream_remote_fin) defines the internal flags and EOF action layout. The [reference](../../lean/Reference/StreamRemoteFin.lean) uses the checked [action-list calculation](../../lean/Reference/ShellEvent.lean).
- The [ARM64](../../lean/Models/StreamRemoteFinARM64.lean), [x86-64](../../lean/Models/StreamRemoteFinX86_64.lean) and [RISC-V](../../lean/Models/StreamRemoteFinRISCV64.lean) models execute the leaf through its return. They record instruction fetches and data addresses on each path.
- The [linked checker](../../verification/stream-remote-fin/check-linked.py) checks the modeled bytes in the runner and direct test executable. It also checks the callers in the QUIC and mux paths and their call targets.
- The vectors vary stream kinds, unrelated high flag bits, sent and received FIN bits, visibility, and capacity around the 24-byte boundary.

## Assumptions

- The caller provides the three buffers, including a valid header and the matching handle. The leaf trusts the handle value. Its proof covers one call and leaves enclosing transaction management to the caller.
- The core ABI provides ordinary mapped memory, an aligned stack, stable executable code and an external return target. RISC-V assumes user translation, compressed instructions and physical separation of writable and protected bytes.
- The public request includes stream flags, kind, handle and action-list geometry. The public trace also depends on argument addresses and the x86-64 stack pointer.
- Timing assumes operand-independent latency for the checked instructions at fixed addresses. Physical side channels are outside the model.
- Trust includes the pinned ISA semantics, scoped x86 decoder, Lean kernel, toolchain, binary readers and vector harness.
