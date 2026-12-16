# Stream send queue

## Source

The [stream contract](../reference/streams.md#function-libp2p_stream_queue), [state layout](../../include/state.inc) and [chunk allocation](gs-alloc.md) specify this internal helper. The [reference](../../lean/Reference/StreamQueue.lean) composes allocation, queue updates and the byte copy. The [capacity proof](../../lean/Proofs/StreamQueueReference.lean) characterizes success by free block availability or an empty request and bounds the destination.

## Assumptions

The caller establishes the [queue and heap conditions](../../lean/Requirements/StreamQueue.lean), initial zero result word, separate storage, accessible extents, alignment and exclusive access for the call. This includes a live stream, an existing tail outside free blocks if present, and room for the pending byte count in u64. The model checks the local updates. The enclosing stream protocol owns queue lifetime and synchronization.

The environment supplies executable code, ordinary memory, the declared stack and return state and baseline ISA features. RISC-V assumes stable user-mode mappings, physical separation, compressed instruction support and disabled landing pads. The trace keeps addresses, sizes and metadata public while varying every source byte. Timing assumes operand-independent costs for the classified instructions and excludes speculation and physical leakage.

## Execution and binding

The proofs compose the checked allocator with the queue implementation. The [image check](../../verification/stream-queue/check-linked.py) matches both bodies and their relative placement in the runner and vector executable. It binds the complete incoming adapters for stream writes and both multistream encoders, including relocated calls. The loader preserves this mapping. The trust boundary includes the pinned ISA semantics, Lean kernel and binary tools.

The [reference vectors](../../verification/stream-queue/ReferenceVectors.lean) compare ordered writes. The [direct tests](../../verification/stream-queue/vectors.c) check every state byte, the request, input and guard regions across empty queues, live tails, exhaustion, exact fits, splits, successor repair and different byte counts.
