# Stream allocation

The [reference](../../lean/Reference/StreamNew.lean) follows the [pinned stream allocation rule](https://github.com/bitminetech/asm-libp2p/blob/0d36604e45598e53f4cb0c6cb5fd85b923e2864d/docs/reference/streams.md#function-libp2p_stream_new). The [buffer interface](../reference/streams.md#function-libp2p_stream_new) passes the connection offset, muxer ID and local flag explicitly. The output word distinguishes a successful allocation from exhaustion.

## Assumptions and bounds

The [requirements](../../lean/Requirements/StreamNew.lean) place 1,680-byte connection slots before the 368-byte stream table. The old head must be absent or occupied. The caller provides aligned, disjoint buffers, the allocator entry conditions, writable private stack space and executable return addresses. The RISC-V proof uses ordinary RAM with distinct physical addresses and the multiplication extension.

The proofs account for all writes by the slot allocator, the initialization of the new row and the links in both directions. They establish the owner and stream indices from byte offsets and bound execution by 1,350 instructions plus eleven per eligible slot. The observable trace depends on the code and buffer addresses, stack, eligible table layout, selected slot, connection offset and old head. The muxer ID, peer and local flag do not determine the trace.

## Checks

The [linked-image check](../../verification/stream-new/check-linked.py) compares the production and vector images with the reviewed instructions, follows the allocator call in both and checks the request and result handling at all four callers. The [Lean vectors](../../verification/stream-new/ReferenceVectors.lean) check the ordered writes. The [assembly vectors](../../verification/stream-new/vectors.c) compare the complete state and guarded buffers. The 360 cases cover empty and full tables, two competing vacancies, first, middle and last slots, generation rollover, both directions, three owners and live counts of 0, 1, 255 and 256.
