# Dialer muxer proposal

## Source

- The [connection contract](../reference/connections.md#function-libp2p_conn_propose_muxer) defines the queue, flag bits and protocol preference. The [reference](../../lean/Reference/ConnProposeMuxer.lean) frames each message using the EthLib unsigned varint encoder.
- The [ARM64](../../lean/Models/ConnProposeMuxerARM64.lean), [x86-64](../../lean/Models/ConnProposeMuxerX86_64.lean) and [RISC-V](../../lean/Models/ConnProposeMuxerRISCV64.lean) models execute the leaf through its return, recording instruction fetches and data addresses.
- The [linked checker](../../verification/conn-propose-muxer/check-linked.py) checks the modeled bytes in the runner and direct test executable, resolves both proposal literals from the caller and checks the status branch.
- The vectors vary every valid queue occupancy, the supported muxer sets, previous flag bits and unrelated high bits. The direct harness checks the entire slot and both guard words.

## Assumptions

- The caller supplies a valid Noise transport with exclusive access to the connection. The two read-only inputs are the checked literal table and muxer word. The table contains the same fixed strings on every target.
- The core ABI provides ordinary mapped memory, an aligned stack, stable executable code and an external return target. RISC-V assumes user translation and physical separation of writable and protected bytes.
- Public inputs are the argument and code addresses, stack position, queue length, flags and muxer configuration. Private keys, raw bytes and all previously queued bytes may vary independently.
- Timing assumes operand-independent latency for the checked instructions at fixed addresses. Physical side channels are outside the model.
- Trust includes the pinned ISA semantics, scoped x86 decoder, Lean kernel, toolchain, binary readers and vector harness.
