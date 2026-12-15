# Counting invalid messages

## Reference

The [pinned leanp2p scoring model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) and [GossipSub v1.1](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) describe P4. This operation updates the delivery counter. The later score calculation squares it. The [repository contract](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/scoring.md#function-libp2p_score_invalid) supplies the field update and enablement rule. The [Lean reference](../../lean/Reference/ScoreInvalid.lean) uses the existing Params, TopicAt and PeerTopicAt layouts and the [binary64 update](behaviour-penalty.md) with a count of one.

## Code and checks

- Each leaf computes the topic address, checks the public configuration, and either returns zero or computes the P4 address and runs the same instructions as the proved binary64 update. The proofs establish the input registers, memory and program counter at that join. No out-of-line callee remains.
- The [checker](../../verification/score-invalid/check-linked.py) compares the complete image and the direct-vector branch. It verifies the frame, request setup, destination and continuation at five calls from the RPC reader, partial-score handler, duplicate handler and two rejection paths.
- The vectors cover four peer rows, three topic columns, every skip condition, both active flag patterns, arbitrary binary64 encodings and sticky flags. They compare the whole State and the input against their expected bytes.

## Assumptions

The caller establishes the [entry contract](../reference/scoring.md#function-libp2p_score_invalid), including the 24-byte request, disjoint buffers, initialized table geometry, private writable cell and exclusive State access. No callback or concurrent access to these buffers is permitted. Unrelated memory contents may vary. The environment provides the core ABI stack, loaded code, executable return site and default nearest-even floating-point profile with gradual underflow and masked traps. RV64 requires initialized registers, ordinary RAM, physical separation, user translation and the indicated multiplication and floating-point CSR features.

The address layout, indices, scoring switch, used word, flags and prior score are public. The RV64 integer arithmetic may branch on the score. Timing assumes fixed instruction costs at a fixed trace. The result covers architectural effects, including floating-point flags. It makes no claim about caches or speculation. Trust includes the pinned ISA models, the scoped x86 decoder, the Lean kernel, toolchain, binary readers and vector harness.
