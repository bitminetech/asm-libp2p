# Scoring rejected messages

## Source

The [pinned leanp2p scoring model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) and [GossipSub v1.1](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) describe P4. The [pinned repository rule](https://github.com/bitminetech/asm-libp2p/blob/9e2b51177c1e52ea3516e5aba47852ab4b8c0b7c/docs/reference/scoring.md#function-libp2p_score_rejected) charges the sender and each delivery during validation. The [reference](../../lean/Reference/ScoreRejected.lean) applies the existing [invalid-message counter](score-invalid.md) in that order.

## Assumptions

The caller owns State exclusively, supplies a disjoint readable record and maintains the [bounds and layout](../reference/scoring.md#function-libp2p_score_rejected). Each delivery records its counter value at that point in the reference execution. The entry conditions require the corresponding memory contents, permissions, code and floating-point profile for each call. The proof establishes the call registers, stack values and continuation at each iteration and uses the counter theorem for the resulting state.

The core ABI supplies private stack space, loaded instruction bytes and an executable return address. RISC-V uses initialized registers, ordinary RAM and user translation with the same extension and CSR conditions as the counter. The topic, peer sequence, table geometry, scoring configuration and counters are public. Execution time assumes fixed instruction costs for a fixed architectural trace. Caches and speculation are outside the model.

The [binding check](../../verification/score-rejected/check-linked.py) verifies the validation handler's request setup, the rejection loop and the counter images in both the runner and vector executable. Trust includes the pinned ISA models, Lean kernel, decoder, binary extraction tools, loader preserving the checked bytes and call targets, and vector harness.
