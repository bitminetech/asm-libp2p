# QUIC configuration

## Source

- The [configuration contract](../reference/quic.md#function-libp2p_quic_config) maps fields from the node configuration to the asm-quic configuration. The [reference](../../lean/Reference/QuicConfig.lean) specifies all 24 output words.
- The [ARM64](../../lean/Models/QuicConfigARM64.lean), [x86-64](../../lean/Models/QuicConfigX86_64.lean) and [RISC-V](../../lean/Models/QuicConfigRISCV64.lean) models execute the leaf through its return. They record instruction fetches and data addresses.
- The [linked checker](../../verification/quic-config/check-linked.py) checks the modeled bytes in the runner and direct test executable and the calls from layout and init.
- The vectors vary key type, private bytes, flags and queue size including both window limits. The direct test also checks the complete input and guards on both sides of the output.

## Assumptions

- The caller supplies valid separate buffers and a checked window. It protects both copies of the key and clears them at the end of their lifetimes.
- The core ABI provides ordinary mapped memory, an aligned stack, stable executable code and an external return target. RISC-V assumes user translation, compressed instructions and physical separation of writable and protected bytes.
- The public trace depends on code and buffer addresses and the x86-64 stack pointer. The input values may differ between executions. The output intentionally contains a copy of the private key.
- Timing assumes operand-independent latency for the checked instructions at fixed addresses. Physical side channels are outside the model.
- Trust includes the pinned ISA semantics, scoped x86 decoder, Lean kernel, toolchain, binary readers and vector harness.
