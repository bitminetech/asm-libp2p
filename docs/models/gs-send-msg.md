# Gossipsub publication

## Source

The [original requirement](https://github.com/bitminetech/asm-libp2p/blob/30d8d2a86890547ecff3f7531eb1a177132a3a09/docs/reference/gossipsub.md#function-libp2p_gs_send_msg) requires one StrictNoSign Message containing just the data in field 2 and the topic ID in field 4. The [Lean reference](../../lean/Reference/GSSendMsg.lean) uses the [EthLib protobuf header](pb-head.md) for both length-delimited fields, then composes the [RPC](gs-rpc.md) and [push](gs-push.md) references. The [interface](../reference/gossipsub.md#function-libp2p_gs_send_msg) defines the nine request words.

## Assumptions

The caller supplies the [input and validity predicates](../../lean/Requirements/GSSendMsg.lean), a separate aligned request and exclusive access to the state and heap. The 456-byte topic slot precedes the heap. Its length at offset 16 and its bytes at offset 32 describe the supplied name both initially and after successful reference allocation. The data offset and length identify at most 2^30 bytes in the state. Successful allocation must preserve these bytes and place the output entirely before or after them. The peer, stream, queue and release metadata must describe the reference state after the message has been filled. The execution proofs derive both callee entries from these conditions.

The loader preserves code, call destinations and memory permissions. The core ABI and ISA features required by both callees apply. RISC-V uses ordinary user RAM with physical separation, multiplication, compressed instructions and landing pads disabled. Addresses, topic and data lengths, allocator and queue metadata and outcomes are public. There are no asynchronous mutations or callbacks. The timing model assumes fixed instruction costs and excludes physical and speculative leakage.

## Execution and binding

The proof tracks both unsigned varint lengths and each copied byte of data and topic. It establishes separation of output from source and of request from the caller stack. Failure skips publication. On success the push consumes the chunk. The trace includes both callees and has at most 7,000 instructions plus eight per byte of message data.

The [linked checker](../../verification/gs-send-msg/check-linked.py) checks the `ctl_iwant`, `on_publish` and `on_validation` adapters, function image, both call targets, both callee images and the vector entry. The Lean kernel, pinned ISA models, compilers, linkers, extraction tools and disassemblers are trusted. The [reference vectors](../../verification/gs-send-msg/ReferenceVectors.lean) and [direct vectors](../../verification/gs-send-msg/vectors.c) cover topic lengths up to 256 and data lengths up to 1,024 including varint transitions, allocator orders and exhaustion, queue decisions and existing tails. Direct vectors compare the arena and guarded request.
