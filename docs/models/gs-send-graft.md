# Gossipsub GRAFT

## Source

The [original requirement](https://github.com/bitminetech/asm-libp2p/blob/3d94e7f7d906c0cbc4ac44f26333dc7f50247553/docs/reference/gossipsub.md#function-libp2p_gs_send_graft) requires one ControlGraft with topicID in field 1. The [Lean reference](../../lean/Reference/GSSendGraft.lean) uses the [EthLib protobuf header](pb-head.md) for both nested length-delimited fields, then composes the [RPC](gs-rpc.md) and [push](gs-push.md) references. The [interface](../reference/gossipsub.md#function-libp2p_gs_send_graft) defines the eight request words.

## Assumptions

The caller supplies the [input and validity predicates](../../lean/Requirements/GSSendGraft.lean), a separate aligned request and exclusive access to the state and heap. The 456-byte topic slot precedes the heap. Its length at offset 16 and its bytes at offset 32 describe the supplied name both initially and after successful reference allocation. The peer, stream, queue and release metadata must describe the reference state after the control record has been filled. The execution proofs derive both callee entries from these conditions.

The loader preserves code, call destinations and memory permissions. The core ABI and ISA features required by both callees apply. RISC-V uses ordinary user RAM with physical separation, multiplication, compressed instructions and landing pads disabled. Addresses, topic and length, allocator and queue metadata and outcomes are public. There are no asynchronous mutations or callbacks. The timing model assumes fixed instruction costs and excludes physical and speculative leakage.

## Execution and binding

The proof tracks both unsigned varint lengths, the saved length across reservation and each copied byte. It establishes separation of output from source and of request from the caller stack. Failure skips publication. On success the push consumes the chunk. The trace includes both callees and has at most 7,000 instructions.

The [linked checker](../../verification/gs-send-graft/check-linked.py) checks the mesh adapter, function image, both call targets, both callee images and the vector entry. The Lean kernel, pinned ISA models, compilers, linkers, extraction tools and disassemblers are trusted. The [reference vectors](../../verification/gs-send-graft/ReferenceVectors.lean) and [direct vectors](../../verification/gs-send-graft/vectors.c) cover lengths from zero through 256 including varint transitions, allocator orders and exhaustion, queue decisions and existing tails. Direct vectors compare the arena and guarded request.
