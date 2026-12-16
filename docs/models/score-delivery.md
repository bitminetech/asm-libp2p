# Valid delivery counters

## Source

The [pinned leanp2p scoring model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) and [GossipSub v1.1](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) define the P2 and P3 scoring terms. The [repository rule](https://github.com/bitminetech/asm-libp2p/blob/e1f36ed16df410f2582999fcf35b1060318fffa3/docs/reference/scoring.md#function-libp2p_score_delivery) supplies the independent eligibility tests and caps. The [reference](../../lean/Reference/ScoreDelivery.lean) uses the Params, TopicAt and PeerTopicAt layouts and the [binary64 update](behaviour-penalty.md) with a count of one.

The first counter occupies byte offset 24 and the mesh counter offset 32 of the peer-topic cell. The topic stores their limits at offsets 368 and 400. Negative zero wins a zero tie. For NaNs, ARM64 prioritizes signaling operands, x86-64 prioritizes the first NaN and RISC-V uses the canonical quiet NaN. A signaling NaN raises invalid. Ordered x86-64 comparisons also record denormal operands.

## Assumptions

The [caller](../reference/scoring.md#function-libp2p_score_delivery) provides exclusive State access, disjoint buffers, a private stack, loaded code, a valid return address and the default nearest-even floating-point profile with gradual underflow and masked traps. The public inputs are the addresses, table geometry, indices, enablement and membership fields, first flag, counters and caps. The caller protects any secret data by keeping those inputs and the invocation schedule independent of secrets. The timing model assumes fixed costs at a fixed architectural trace and excludes caches and speculation.

The ARM64 and x86-64 bodies implement both updates directly. RISC-V requires ordinary mapped RAM, initialized registers, user translation and the extension and CSR conditions of the counter model. It saves the link, cell, topic, mesh bit and constant one in private stack space. The proof establishes the operands, call target and continuation of each addition, applies the checked counter theorem, then proves the signed ordering, NaN handling and sticky flags.

The [binding check](../../verification/score-delivery/check-linked.py) checks all three incoming call sites, the routine and the RISC-V counter target. It checks the same routine and callee bytes in the direct-vector executable. Trust includes the Lean kernel, pinned ISA models, scoped x86 decoder, toolchain, binary extraction, loader preserving checked bytes and destinations, and vector harness. The RISC-V image exporter uses encoded words because the runtime cannot compile the CSR constructor. The kernel checks the partition against the Sail sites and the proof checks fetch and decoding at each step.
