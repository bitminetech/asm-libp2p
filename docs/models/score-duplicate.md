# Duplicate message scoring

## Reference

The [pinned leanp2p scoring model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) and [GossipSub v1.1](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) describe the P2, P3 and P4 counters. The [repository rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/scoring.md#function-libp2p_score_duplicate) defines the deliverer limit and verdict handling. The [reference](../../lean/Reference/ScoreDuplicate.lean) uses the [membership](seen-delivered.md), [delivery](score-delivery.md) and [invalid-message](score-invalid.md) definitions.

## Entry and effects

The [entry conditions](../../lean/Requirements/ScoreDuplicate.lean) require the count, peer list and pending membership result to agree. The message ID handler provides the result before the call. Its linked instructions bind the query, conditional probe and request setup. The theorem starts at the two-pointer entry. The caller must provide disjoint code, readable request, private stack and exclusively owned state, mapped memory, a legal return and the selected callee's layout, control state and floating-point conditions. RISC-V requires initialized registers and ordinary RAM.

For a new pending deliverer the reference writes one little-endian halfword and updates the high half of the combined topic and count word. RISC-V writes the halfword as two bytes. The scorer paths use the verified call executions, including their counter operations. The comparison covers status, memory outside stack scratch, preserved registers and sticky arithmetic flags.

The public trace permits disclosure of code, buffer and stack addresses, status, count, membership result, entry and table offsets, topic, the window comparison and the selected scorer's public inputs including counters, caps, flags and mesh membership. The caller must protect other inputs and outputs. Timing assumes equal costs for identical architectural observations and excludes speculative and cache effects.

## Checks

The [linked check](../../verification/score-duplicate/check-linked.py) binds the production caller, handler, both scorers and nested counter images. It also checks the handler and callee images in the vector runner. The [Lean](../../verification/score-duplicate/ReferenceVectors.lean) and [assembly](../../verification/score-duplicate/vectors.c) tests exercise 8,320 cases including all counts, verdicts, membership outcomes and scoring gates. Trust includes the Lean kernel, pinned ISA semantics, decoder and binary extraction tools, loader preservation of the checked code and call destinations, and the vector harness.
