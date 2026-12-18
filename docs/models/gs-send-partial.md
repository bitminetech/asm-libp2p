# Gossipsub partial messages

## Source

The [pinned requirement](https://github.com/bitminetech/asm-libp2p/blob/bb3dc90bfff7e59c3fb109881403e9bf86267e03/docs/reference/gossipsub.md#function-libp2p_gs_send_partial) defines RPC field 10 and the four extension fields. The [Lean reference](../../lean/Reference/GSSendPartial.lean) composes [EthLib protobuf headers](pb-head.md), [reservation](gs-rpc.md) and [queue publication](gs-push.md). The [interface](../reference/gossipsub.md#function-libp2p_gs_send_partial) defines the request and event slices.

## Assumptions

The caller establishes the validated field selection, accessible extents and permissions. It exclusively owns the state and request and keeps the read-only event separate from both and from the stack. The caller supplies the allocator and peer metadata, including the queue and release conditions after reservation and encoding. The proof establishes both callee entries. The proof of this function is scoped to the supplied descriptors. The event handler remains responsible for choosing them from the event and subscription flags.

The loader preserves instruction bytes, target addresses and permissions. The core ABI and the CPU and memory profiles of both callees apply. RISC-V uses physically separated ordinary user RAM with compressed instructions and multiplication enabled and landing pads disabled. The public trace includes field selection, addresses, lengths and allocator and queue decisions. There are no callbacks, OS actions or asynchronous mutations. Timing assumes fixed instruction costs and excludes physical and speculative leakage.

## Execution and binding

The first pass counts the bytes of each field and stops at the zero key. The second pass writes each key, varint and exact slice. If allocation fails it skips the second pass and queue call. Otherwise the queue consumes the chunk even on rejection. Including callees, the execution takes at most 9,000 modeled instructions plus eight per encoded extension byte.

The [linked checker](../../verification/gs-send-partial/check-linked.py) binds the call from [the partial-send handler](on-partial-send.md), the function, both call targets and their images, and the direct test entry. The Lean kernel, pinned ISA models, compiler, assembler, linker, extraction tools and disassemblers are trusted. The [Lean vectors](../../verification/gs-send-partial/ReferenceVectors.lean) and [direct vectors](../../verification/gs-send-partial/vectors.c) cover all four field combinations, varint transitions, heap orders, exhaustion, acceptance, rejection and existing queue tails. The direct test compares the full state, guarded request and event.
