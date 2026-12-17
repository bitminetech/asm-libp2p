# GossipSub control extensions

## Scope

The [pinned handler requirements](https://github.com/bitminetech/asm-libp2p/blob/afdd987f30a539917d61478f9ee0bc60f4f3da0a/docs/reference/gossipsub.md#function-libp2p_ctl_extensions) specify the first-message rule and the penalty for a repeat. The [pinned scoring model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) and [GossipSub scoring rules](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) provide the scoring context. The [Lean reference](../../lean/Reference/CtlExtensions.lean) combines the [EthLib-backed field decoder](pb-next.md) and the [binary64 P7 update](behaviour-penalty.md).

## Assumptions

The [interface](../reference/gossipsub.md#function-libp2p_ctl_extensions) declares both buffers and the floating-point environment. The RPC caller supplies a bounded slice, an exclusively owned transfer record and a constant increment of one. It is responsible for looking up the correct peer and publishing both words. The trace can depend on the public message, flags, penalty bits, addresses and lengths. The loader, pinned ISA models, kernel, binary tools and vector harness form part of the trusted base.

## Checks

- The [parser proof](../../lean/Proofs/CtlExtensionsReference.lean) shows that every complete field advances the cursor. It keeps the most recent varint with key 80, including a zero that overrides a previous nonzero value.
- The repeat path uses the same instructions as the verified penalty function. Each ISA proof establishes the state at that boundary and applies the checked theorem to the inlined bytes. The [linked checker](../../verification/ctl-extensions/check-linked.py) covers the whole image, the RPC caller’s staging and writeback, and the direct vector entry.
- The [assembly](../../verification/ctl-extensions/vectors.c) and [reference](../../verification/ctl-extensions/ReferenceVectors.lean) suites use 3,712 cases across all eight slice offsets. They cover both repeat flags, mixed wire types, duplicate values, truncation, overflow, empty messages and binary64 rounding.
