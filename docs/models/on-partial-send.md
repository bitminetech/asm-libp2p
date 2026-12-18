# Partial message transmission

## Source

The [pinned extension](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/partial-messages.md) and [event requirements](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_on_partial_send) specify the selection rule. The [reference](../../lean/Reference/OnPartialSend.lean) uses [peer lookup](peer.md), [topic lookup](topic-find.md) and the [partial sender](gs-send-partial.md), including its EthLib protobuf encoding. The [flag lemmas](../../lean/Proofs/OnPartialSendReference.lean) identify capability bit 6 and request bit 3 with the partial flag model.

The [handler](../reference/gossipsub.md#function-libp2p_on_partial_send) uses the [ARM64](../../lean/Models/OnPartialSendARM64Contract.lean), [x86-64](../../lean/Models/OnPartialSendX86_64Contract.lean) and [RV64](../../lean/Models/OnPartialSendRISCV64Contract.lean) contracts.

## Assumptions

The dispatching caller validates the event, bounds the topic, prepares the hash and descriptors, and supplies the [table and heap conditions](../../lean/Requirements/OnPartialSend.lean). Its packing instructions are bound by the linked check. Its validation and invocation timing remain caller obligations. The handler establishes the selected call, argument addresses, saved slots and memory passed to each callee. The caller provides the mapping, table contents, and entry conditions for those calls. State and dispatch storage are exclusively owned until return. No concurrent access, callbacks or pending OS operations involve these buffers.

The environment provides the core ABI, aligned return and stack, executable images and permissions, and disjoint stack space for the caller and nested calls. RV64 requires ordinary mapped RAM, multiplication, instruction fetch and the control settings in the boundary. The local frame is 80 bytes. The sender uses its own frame and the nested stack allowance in its contract. The pinned instruction semantics and hardware timing classifications, assembler, linker, binary inspection tools and Lean kernel are trusted.

The peer status, extension flags, lengths, table layout, topic comparison trace, addresses and selected public packet with its allocation and queue inputs may be observed. No secret data may be supplied in those fields. The application controls preprocessing and subsequent disclosure. The proof compares instruction and memory observations under the public relation of each target.

For a key of length K including its hash and N entries, the instruction bound is 9,064 plus the lookup bound and eight times the sum of the two possible encoded payload lengths. The lookup bound is (10K + 14)N + 16 on ARM64, (8K + 13)N + 15 on x86-64 and (8K + 11)N + 15 on RV64. The proof includes the actual lookup and sender executions.

The [linked check](../../verification/on-partial-send/check-linked.py) checks the dispatcher, handler and both callee images. [Lean vectors](../../verification/on-partial-send/ReferenceVectors.lean) check selection, offsets and wire bytes. [Direct vectors](../../verification/on-partial-send/vectors.c) compare the full state and guarded dispatch record and verify that the event stays unchanged.
