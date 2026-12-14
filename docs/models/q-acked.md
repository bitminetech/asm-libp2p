# QUIC stream acknowledgments

The [accounting reference](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/lean/Reference/QAcked.lean) uses the initialized stream map to find the counter and subtracts the acknowledged count with a lower bound of zero. An absent stream leaves State unchanged.

## Source

- The [function requirements](../reference/quic.md#function-libp2p_q_acked) and the pinned [asm-quic action format](https://github.com/bitminetech/asm-quic/blob/d12ea4b467050a694ac9125ed1c2a88d9d97b041/include/quic.inc#L125-L137) specify the local state transition.
- The [ARM64](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/lean/Models/QAckedARM64.lean), [x86-64](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/lean/Models/QAckedX86_64.lean) and [RISC-V](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/lean/Models/QAckedRISCV64.lean) models cover every instruction through return. The placement theorem quantifies over encodable direct calls. The image checker decodes the linked displacement, verifies the destination against the [lookup implementation](https://github.com/bitminetech/asm-libp2p/blob/82a5b70be37beba95f859d452c63b37fa37c1bc1/lean/Reference/QStreamOf.lean) and compares the remaining bytes with the exported program.

## Assumptions

- The caller supplies initialized, aligned regions, private stack and a valid return address. The dispatcher must validate the action before copying the handle and byte count. The image check includes the dispatch edge and vector entry. This proof starts at the acknowledgment function.
- The mapping and loader supply ordinary memory and executable code under the pinned ISA profile. The checks rely on the Lean kernel, reviewed ISA semantics, LLVM binary tools, link maps and image extraction scripts.
- Public inputs include the addresses, table geometry, stream identifiers and lookup metadata. Caller preparation and timing must respect that classification. The updated counter is visible to its owner. Allowed finite peer writes spare protected regions. The timing model covers architectural execution and excludes physical side channels.
