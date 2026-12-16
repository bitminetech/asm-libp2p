# Yamux stream selection

The [reference](../../lean/Reference/YamuxStream.lean) implements the [pinned frame handling rules](https://github.com/bitminetech/asm-libp2p/blob/cc456d7c6616fc7b12a7408e5e2720b39432ae56/docs/reference/muxers.md#function-libp2p_yamux_stream). The [buffer interface](../reference/muxers.md#function-libp2p_yamux_stream) uses state-relative offsets. The frame handler translates SYN to lookup side zero and converts a returned stream offset back to an address.

## Assumptions and bounds

The [requirements](../../lean/Requirements/YamuxStream.lean) relate the input words, connection fields, slot table and ordered stream chain to the request. Each reachable slot must be occupied. The caller supplies aligned, disjoint storage, a private stack, executable code and return path, and the memory and mapping conditions at the nested call sites. RISC-V uses ordinary RAM and the multiplication extension.

The proofs follow both possible lookup calls, stream creation including slot allocation, and reset queuing. They account for the final bytes outside private scratch, including allocation failure, full queues and protocol errors. The public trace includes nested calls. Public information includes code and buffer addresses, stack, connection offset and head, chain layout and matches, first side, ID parity check, backlog saturation, reset count, eligible allocator layout and selected slot.

## Checks

The [linked-image check](../../verification/yamux-stream/check-linked.py) covers the frame caller and the linked lookup, creation, allocator and reset images in both production and vector artifacts. The [Lean vectors](../../verification/yamux-stream/ReferenceVectors.lean) check ordered writes. The [assembly vectors](../../verification/yamux-stream/vectors.c) compare the entire state and guarded buffers. The 756 cases combine seven layouts, both sides, IDs 1, 2 and 4294967295, both connection roles, acknowledgment counts 0, 255 and 256, and reset counts 0, 5 and 6.
