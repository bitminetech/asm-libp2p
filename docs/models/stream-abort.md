# Stream abort

The [reference](../../lean/Reference/StreamAbort.lean) implements the [pinned abort rule](https://github.com/bitminetech/asm-libp2p/blob/50ba0ec31872db4c2ed6bc54242f7f493400c540/docs/reference/streams.md#function-libp2p_stream_abort). A visible application stream reports a reset with its handle. A pending local application open reports failure with the original tag and the supplied reason. If space is insufficient the action buffer stays unchanged. All paths release the queue through [StreamReset](../../lean/Reference/StreamReset.lean).

## Assumptions and bounds

The [buffer interface](../reference/streams.md#function-libp2p_stream_abort) and [requirements](../../lean/Requirements/StreamAbort.lean) describe the slot, handle and reason, the queue and allocator, and the action cursor. Callers supply a private aligned stack, a readable request, nonoverlapping writable buffers, mapped code and a valid return address. The reset call requires the permissions and queue layout at the point of entry. RISC-V requires ordinary RAM, physically separated regions and the specified processor profile.

The public path depends on stream metadata and available action capacity. Execution takes at most 65 instructions plus 942 per queued allocation on ARM64 and x86-64, and 53 plus 942 per allocation on RISC-V. The linked checks bind each caller's handle construction and abort arguments, the abort image and the call to reset.

## Checks

The [Lean cases](../../verification/stream-abort/ReferenceVectors.lean) check the order of notification and release writes. The [assembly vectors](../../verification/stream-abort/vectors.c) check the request, status, action bytes, guards, stream fields and heap. They cover all eight notification paths, exact and one-byte-short capacities, empty queues, buddy coalescing and chains of up to 1,024 allocations.
