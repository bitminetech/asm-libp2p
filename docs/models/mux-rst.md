# Multiplexer reset queue

Queues a stream reset for yamux or mplex.

## Source

The [reference](https://github.com/bitminetech/asm-libp2p/blob/f083b3b3d9531e4b495c1d2b7c6d064b5fcfd5ae/lean/Reference/MuxRst.lean) implements the internal [reset queue](../reference/muxers.md#function-libp2p_mux_rst). The [pinned layout](https://github.com/bitminetech/asm-libp2p/blob/f083b3b3d9531e4b495c1d2b7c6d064b5fcfd5ae/include/state.inc) places `C_RSTS` at byte 1632 and `C_RST_IDS` at byte 1640. The yamux caller passes the stream ID. The mplex caller encodes the stream ID and reset flag before calling.

The [ARM64](../../lean/Models/MuxRstARM64.lean), [x86-64](../../lean/Models/MuxRstX86_64.lean) and [RISC-V](../../lean/Models/MuxRstRISCV64.lean) models execute the leaf from its first instruction through return. It calls no other function.

## Assumptions

- The loader maps the checked text at the model base with executable permissions. It preserves local branch targets, the caller return address and the ISA profile. The core ABI applies on all supported systems.
- The caller supplies ordinary, aligned and nonwrapping memory, distinct backing bytes for the queue, and an initialized, disjoint input buffer. Translation and permissions remain stable. The stack meets the target ABI and x86-64 has a readable return slot.
- Concurrent writes stay outside protected memory. The public count and addresses determine control flow and access locations. The timing model covers architectural instructions and addresses and assumes operand-independent latency for the listed scalar operations.
- The checker trusts the pinned ISA models, Lean kernel, LLVM disassembly and symbol tools, link maps and byte extraction. It checks the final runner, both caller setups and the direct vector executable. Each caller remains responsible for the complete entry contract.
