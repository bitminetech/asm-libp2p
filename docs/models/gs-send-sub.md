# Gossipsub subscription

## Source

The [original requirement](https://github.com/bitminetech/asm-libp2p/blob/103a8237635186224d4ab9f72e8a8c56c937bdc9/docs/reference/gossipsub.md#function-libp2p_gs_send_sub) requires one SubOpts with subscribe in field 1, topic ID in field 2 and the two partial message flags in fields 3 and 4 when enabled. The [Lean reference](../../lean/Reference/GSSendSub.lean) uses the [EthLib protobuf header](pb-head.md) for the topic and EthLib’s `encodeRecord` for the Boolean fields, then composes the [RPC](gs-rpc.md) and [push](gs-push.md) references. The [interface](../reference/gossipsub.md#function-libp2p_gs_send_sub) defines the ten request words.

## Assumptions

The caller supplies the [input and validity predicates](../../lean/Requirements/GSSendSub.lean), a separate aligned request and exclusive access to the state and heap. The 456-byte topic slot precedes the heap. Its length at offset 16 and its bytes at offset 32 describe the supplied name both initially and after successful reference allocation. The peer, stream, queue and release metadata must describe the reference state after the subscription record has been filled. The caller supplies normalized Boolean words that agree with the subscription and bits 2 and 3 at topic offset 8. Both must be zero on unsubscribe. The execution proofs derive both callee entries from these conditions.

The loader preserves code, call destinations and memory permissions. The core ABI and ISA features required by both callees apply. RISC-V uses ordinary user RAM with physical separation, multiplication, compressed instructions and landing pads disabled. Addresses, topic, length, subscribe and partial flags, allocator and queue metadata and outcomes are public. There are no asynchronous mutations or callbacks. The timing model assumes fixed instruction costs and excludes physical and speculative leakage.

## Execution and binding

The proof tracks the two varints, the flag-dependent size, the optional stores and each copied byte. It establishes separation of output from source and of request from the caller stack. Failure skips publication. On success the push consumes the chunk. The trace includes both callees and has at most 7,000 instructions.

The [linked checker](../../verification/gs-send-sub/check-linked.py) checks the `gs_announce` and `gossip_out_ready` adapters, function image, both call targets, both callee images and the vector entry. The Lean kernel, pinned ISA models, compilers, linkers, extraction tools and disassemblers are trusted. The [reference vectors](../../verification/gs-send-sub/ReferenceVectors.lean) and [direct vectors](../../verification/gs-send-sub/vectors.c) cover lengths from zero through 256 including varint transitions, all eight combinations of subscribe and the two partial flags, allocator orders and exhaustion, queue decisions and existing tails. Direct vectors compare the arena and guarded request.
