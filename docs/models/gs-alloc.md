# Send chunk allocation

## Reference

The [internal requirements](../reference/gossipsub.md#function-libp2p_gs_alloc) and [state layout](../../include/state.inc) define the operation. The [reference](../../lean/Reference/GSAlloc.lean) includes both headers in its size calculation and emits the chunk initialization as well as allocator updates. The [selection proof](../../lean/Proofs/GSAllocReference.lean) establishes the order, availability, usage bound and failure behavior. The machine proofs check the complete expansion of the shared allocator body on each ISA.

## Assumptions

Callers provide the [heap invariants](../../lean/Requirements/GSAlloc.lean), aligned nonwrapping buffers, stable code, a valid return path and exclusive access. An initialized chunk has a valid header and may carry stale data until filled. A caller controls invocation timing and protects any retained data. The trace discloses public request length, allocator metadata and addresses. Timing assumes operand-independent costs for classified instructions and excludes speculative effects and physical leakage.

The environment supplies ordinary memory and the core ISA features. RISC-V requires stable user-mode mappings, physical separation, compressed instruction support and disabled landing pads. The checks trust the pinned ISA semantics, Lean kernel, binary tools and loader.

## Binding and cases

The [image check](../../verification/gs-alloc/check-linked.py) binds the complete code in the runner and vector executable. It checks the frame, request setup, call target, failure branch and data address calculation in the RPC and Identify callers and the allocation setup and result test in the stream queue. The [reference cases](../../verification/gs-alloc/ReferenceVectors.lean) and [direct tests](../../verification/gs-alloc/vectors.c) cover exact fits, splits, empty lists, successor repair, overflow and preservation of unrelated bytes.
