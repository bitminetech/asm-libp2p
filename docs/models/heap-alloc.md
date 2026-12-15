# Buddy heap allocation

## Reference and scope

The [allocator contract](../reference/node.md#function-libp2p_heap_alloc) and [state layout](../../include/state.inc) specify this internal operation. The [reference](../../lean/Reference/HeapAlloc.lean) finds a fitting order and an available list, then emits the ordered word updates. The [selection proof](../../lean/Proofs/HeapAllocReference.lean) establishes minimal size, first available order, accounting headroom, failure when no block fits and a bound on the number of decisions.

## Assumptions

The [entry requirements](../../lean/Requirements/HeapAlloc.lean) describe the metadata used by the search. Callers establish the allocator invariants, storage extents, exclusive access, alignment, permissions, disjoint buffers and valid code and return state. The proof describes a single call. It leaves global heap consistency across other operations to their callers.

The environment supplies ordinary memory and baseline ISA features. RISC-V uses stable user-mode mappings, physical separation, compressed instructions and disabled landing pads. The architectural trace exposes the request, free-list metadata and addresses. The timing claim assumes fixed cost for the classified instructions and excludes speculation and physical side channels. A successful allocation leaves old payload bytes in place.

## Execution and binding

The [linked-image check](../../verification/heap-alloc/check-linked.py) compares the complete leaf against the production runner and direct vector executable. It checks the frame, size spill, pointer setup, branch target and offset reload in all seven callers. The adapters use two private stack words. The check trusts the pinned ISA models, Lean kernel, object tools and loader and assumes callers establish valid runtime buffers.

The [reference cases](../../verification/heap-alloc/ReferenceVectors.lean) cover capacity orders 16 through 40 at selected sizes. The [direct vectors](../../verification/heap-alloc/vectors.c) check all state bytes, the input, output and surrounding words on failure, exact fits, link repairs, repeated splits and near-overflow requests.
