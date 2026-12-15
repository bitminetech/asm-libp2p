# Connection close request

## Source

- The [connection contract](../reference/connections.md#function-libp2p_conn_send_close) defines the internal flags and CLOSE action layout. The [reference](../../lean/Reference/ConnSendClose.lean) uses the checked [action-list calculation](../../lean/Reference/ShellEvent.lean).
- The [ARM64](../../lean/Models/ConnSendCloseARM64.lean), [x86-64](../../lean/Models/ConnSendCloseX86_64.lean) and [RISC-V](../../lean/Models/ConnSendCloseRISCV64.lean) models execute the leaf through its return. They record instruction fetches and data addresses on each path.
- The [linked checker](../../verification/conn-send-close/check-linked.py) checks the modeled bytes in the runner and direct test executable. It also checks the callers in the teardown and drain paths and their call targets.
- The vectors vary neighboring words, unrelated high flag bits, transport, pending state, and capacity around the 24-byte boundary.

## Assumptions

- The caller provides the three buffers, including a valid header and the matching handle. The leaf trusts the handle value. Its proof covers one call and leaves enclosing transaction management to the caller.
- The core ABI provides ordinary mapped memory, an aligned stack, stable executable code and an external return target. RISC-V assumes user translation, compressed instructions and physical separation of writable and protected bytes.
- The public request includes connection flags, handle and action-list geometry. The public trace also depends on argument addresses and the x86-64 stack pointer.
- Timing assumes operand-independent latency for the checked instructions at fixed addresses. Physical side channels are outside the model.
- Trust includes the pinned ISA semantics, scoped x86 decoder, Lean kernel, toolchain, binary readers and vector harness.
