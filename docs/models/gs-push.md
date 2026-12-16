# Outbound gossip queue

## Source

The [original queue requirement](https://github.com/bitminetech/asm-libp2p/blob/15ba68328992d6352b9ab1f789e776060cdab9e0/docs/reference/gossipsub.md#function-libp2p_gs_push) and [state layout](../../include/state.inc) define this internal operation. The [Lean reference](../../lean/Reference/GSPush.lean) proves the packed peer test equivalent to [gossip readiness](../../lean/Reference/GsReady.lean), computes the [stream offset](../../lean/Reference/StreamAt.lean) and uses the [heap release reference](../../lean/Reference/HeapFree.lean) for rejected chunks.

## Assumptions

The caller provides the [entry invariants](../../lean/Requirements/GSPush.lean), exclusive state, a separate request, a private stack, executable return code and ordinary memory with stable mappings. State owns a valid heap and the stream table precedes the peer table. A filled chunk has 16 bytes of allocator header followed by a 24-byte chunk header. The caller supplies a valid queue and ensures no counter overflow on insertion. RISC-V assumes user-mode RAM, physical separation, multiplication and compressed instructions with landing pads disabled.

Addresses, peer fields, routing, lengths, queue metadata and allocator metadata are public. The trace hides payload bytes. The queue flag and the ownership change are visible to the caller. Timing assumes operand-independent instruction costs and excludes speculation and physical leakage.

## Execution and binding

The first request word also serves as the input to heap release. The rejection path writes a zero receipt before calling the allocator. The [image checker](../../verification/gs-push/check-linked.py) binds all seven incoming argument conversions and receipt loads, the function image and the allocator call and image. The loader must preserve these offsets. The trusted components include the Lean kernel, pinned ISA models and build and extraction tools.

The [reference cases](../../verification/gs-push/ReferenceVectors.lean) and [direct vectors](../../verification/gs-push/vectors.c) derive expected writes independently from the pinned queue and buddy rules. They exercise all readiness gates, two outbound indices, the inclusive threshold, zero and maximum fitting lengths, empty and occupied tails and releases with and without a free sibling. Direct vectors compare all arena and request bytes including guards.
