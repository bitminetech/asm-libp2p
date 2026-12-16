# Scoring an accepted message

## Source

The [pinned leanp2p scoring model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) and [GossipSub v1.1](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) define the P2 and P3 scoring terms. The [repository rule](https://github.com/bitminetech/asm-libp2p/blob/1439dc20e03793a2f5ac945aa3afcf530beba894/docs/reference/scoring.md#function-libp2p_score_valid) credits the sender first and then the deliveries recorded during validation. The [reference](../../lean/Reference/ScoreValid.lean) iterates the [delivery model](score-delivery.md) in this order.

## Assumptions

The caller supplies a disjoint, aligned request and exclusively owns State. Each row describes the values read at that iteration, including any changes from earlier rows. The first-credit sequence is one followed by zeros. The caller supplies the layout, memory permissions, floating-point environment and execution conditions of the delivery model at each call. The loop proof establishes the register and stack arguments, call and return sequence, ordered memory updates, and sticky exception flags.

The core ABI provides the private stack and a valid return site. RISC-V uses ordinary user RAM and allows the delivery procedure to spill into the disjoint 64 bytes immediately below the loop frame. The comparison covers every physical byte outside those spills. The request, table geometry, scoring configuration, membership, counters and caps are public. Timing assumes fixed costs for the same architectural observations. It excludes caches and speculative execution.

The [binding check](../../verification/score-valid/check-linked.py) checks the validation caller sequence, the loop, and its direct target in the runner and vector binaries. Trust includes the pinned ISA models, Lean kernel, instruction decoder, binary extraction tools, loader preserving the checked bytes and targets, and vector harness.
