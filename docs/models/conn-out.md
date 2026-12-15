# Connection output

## Source

- The [contract](../reference/connections.md#function-libp2p_conn_out) specifies the connection fields, output extent and failure behavior. The [reference](../../lean/Reference/ConnOut.lean) uses the [EthLib encoder](varint-put.md) at `1db5572e8a2fe0b0404741f619511cb9f2a496ef` through the multistream reference and the [output reservation](../../lean/Requirements/NoiseOut.lean).
- [ARM64](../../lean/Models/ConnOutARM64Contract.lean), [x86-64](../../lean/Models/ConnOutX86_64Contract.lean) and [RISC-V](../../lean/Models/ConnOutRISCV64Contract.lean) model the wrapper, the nested encoder and reservation executions and the private staging area.
- The [link checker](../../verification/conn-out/check-linked.py) checks the three code images and both call destinations in production and vector binaries. It checks all nine production calls, their argument and continuation instructions and the length and offset words at each decoded slice address.

## Assumptions

- Callers establish the documented memory extents, alignment, private stack, input and connection invariants, nonaliasing and valid return address. The link checks do not establish the runtime state of the callers.
- The environment supplies ordinary RAM, stable code and access permissions and the core ABI. RISC-V requires stable user-mode translation, executable fetch windows, compressed instructions enabled and landing pads disabled.
- Exclusive ownership excludes concurrent access to the private stack or connection during the call. There are no callbacks or OS operations. Callers protect staged message bytes after return.
- The public inputs listed in the contract determine instruction and data addresses. Timing assumes operand-independent scalar instruction latency. Physical leakage is outside the model.
- Trust includes the pinned ISA semantics, Lean kernel, assembler, linker, object readers and test runner. The link check compares the actual bytes to the exported model images.
