# IDONTWANT fanout

## Source

The [pinned handler requirements](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_gs_idontwant) define the mesh and sender rules for [GossipSub v1.2](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.2.md) and [partial messages](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/partial-messages.md). The [reference](../../lean/Reference/GSIDontWant.lean) uses the existing [ID sender](gs-send-ids.md) with EthLib protobuf headers. The [word proofs](../../lean/Proofs/GSIDontWantWords.lean) identify the inline checks with stream readiness, capability bit 3, subscription and mesh bits, and the partial-delivery predicate.

The [interface](../reference/gossipsub.md#function-libp2p_gs_idontwant) has [ARM64](../../lean/Models/GSIDontWantARM64Contract.lean), [x86-64](../../lean/Models/GSIDontWantX86_64Contract.lean) and [RV64](../../lean/Models/GSIDontWantRISCV64Contract.lean) contracts.

## Assumptions

The caller validates the pending slot, prepares the record in SC_LIST and supplies the [table bounds](../../lean/Requirements/GSIDontWant.lean). It establishes row contents, permissions, source stability and callee input invariants in the successive reference states. Each proof establishes the actual call address, arguments, link, stack and matching memory, applies the verified sender and restores the cursors. The sender can fail to reserve space or decline a queue insertion. Neither case stops traversal.

State, request and stack are exclusive during the call. There are no concurrent users, callbacks, OS calls or outstanding I/O on these buffers. The loader supplies executable text, return permissions and the declared relative addresses. RV64 requires an ordinary, unaliased RAM mapping, the specified instruction profile and the sender's profile at each call. The local frame occupies 80 bytes including the x86-64 return address. Including nested calls the required stack is 160 bytes on ARM64, 152 on x86-64 and 144 on RV64. Each route sums the lengths of its instruction segments and charges each selected sender at most 1,000,000 plus eight times its payload length in bytes. The payload comprises the ID and four framing bytes.

The message ID, lengths, addresses, mesh and peer metadata, partial configuration, allocator and queue decisions in the request are public. The application must keep secret material out of these fields and control preparation, invocation timing, reuse and disclosure of scratch storage. Only initialized fields are for publication. The model assumes fixed timing for the classified instructions and excludes physical side channels. The pinned semantics, assembler, linker, binary inspection tools and Lean kernel form the trusted environment.

The [linked check](../../verification/gs-idontwant/check-linked.py) binds the dispatch sequence in the message-ID handler, the function image and the sender. [Lean vectors](../../verification/gs-idontwant/ReferenceVectors.lean) exercise selection order, addresses, RPC encoding and exhaustion. [Direct vectors](../../verification/gs-idontwant/vectors.c) compare both full buffers and their guards for the same 9,600 cases.
