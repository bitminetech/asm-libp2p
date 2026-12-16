# Gossipsub extension advertisement

## Source

The [original requirement](https://github.com/bitminetech/asm-libp2p/blob/9b4cfe35e8300196b18397feb29abfc19408cbc3/docs/reference/gossipsub.md#function-libp2p_gs_send_ext) specifies the partialMessages extension. The [Lean reference](../../lean/Reference/GSSendExt.lean) uses the pinned EthLib protobuf key and unsigned varint encodings together with the [RPC header](gs-rpc.md) and [queue](gs-push.md) references. The [interface](../reference/gossipsub.md#function-libp2p_gs_send_ext) describes the request and its ownership.

## Assumptions

The caller supplies the [input and validity predicates](../../lean/Requirements/GSSendExt.lean), a separate 48-byte request and exclusive aligned storage for node state and the heap. The allocator invariants apply to a seven-byte record. For a successful reservation the peer, stream, queue and release metadata must describe the state after the reference allocation and payload writes. The proof derives the actual callee entries from these conditions. Callers cannot use a returned scratch offset to access a consumed chunk.

The loader preserves the linked bytes, call destinations, stack and permission mappings. Execution assumes the core ABI and ISA features of both callees. RISC-V requires ordinary user RAM, physical separation, multiplication, compressed instructions and disabled landing pads. There are no asynchronous mutations or callbacks. The feature flag, addresses, allocator and peer metadata, queue decisions and message are public. The timing model assumes fixed instruction costs and excludes speculative and physical leakage.

## Execution and binding

When enabled the function sets the length and field in the request and calls the verified RPC constructor. A zero payload offset skips all payload writes and queue operations. Otherwise four byte stores initialize the control value and the peer offset replaces the payload offset before the verified push consumes the chunk. The trace includes both callees and is bounded by 4,020 instructions.

The [linked checker](../../verification/gs-send-ext/check-linked.py) checks the caller adapter, exact image, both direct calls, callee images and vector entry. The Lean kernel, pinned ISA models, compilers, linkers, extraction tools and disassemblers are trusted. The [reference vectors](../../verification/gs-send-ext/ReferenceVectors.lean) and [direct tests](../../verification/gs-send-ext/vectors.c) exercise feature settings, allocation sizes and exhaustion, peer readiness, queue limits and existing tails. Direct tests compare the full arena and guarded request.
