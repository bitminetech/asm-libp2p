# Heap release

## Source

- The [internal allocator contract](../reference/node.md#function-libp2p_heap_free) and [state layout](../../include/state.inc) define the heap, block tag, list heads, links and usage. The [reference](../../lean/Reference/HeapFree.lean) computes the maximal sequence of mergeable siblings and an ordered list of word edits.
- The [entry requirements](../../lean/Requirements/HeapFree.lean) describe a valid allocation and the metadata needed on this path. The proofs establish the depth bound, the final order, the stopping condition and the locations and values of writes.
- The [linked-image check](../../verification/heap-free/check-linked.py) compares the exported instruction bytes with each runner and the direct vector executable. It checks the argument setup, destination and continuation of all 13 production calls. The [direct cases](../../verification/heap-free/vectors.c) and [reference cases](../../verification/heap-free/ReferenceVectors.lean) exercise both buddy directions, root blocks, empty and populated lists and link repairs.

## Assumptions

- Trusted callers establish the documented allocation, alignment, extent, separation, accounting and list invariants. A matching call instruction alone cannot certify the runtime heap. The accepted input is a valid internal allocation or zero.
- Callers exclude competing accesses, outstanding users of released storage and callbacks. No OS operations occur. The offset and allocator metadata are public. The caller protects the lifetime and confidentiality of live payloads and stale bytes on reuse and controls invocation timing.
- The environment supplies the core ABI, stable ordinary memory and executable code and return targets. RISC-V uses stable user-mode address translation, compressed instructions, disabled landing pads and a readable fetch window extending two bytes beyond the 208-byte function.
- Instruction timing assumes operand-independent latency for the listed scalar operations. The trace covers architectural branches and addresses. Physical leakage is outside this model.
- Trust includes the pinned ISA semantics, bounded x86 instruction table, toolchain, object readers, Lean kernel and vector harness.
