# Stream write

The [reference](../../lean/Reference/OnStreamWrite.lean) follows the [pinned stream write rule](https://github.com/bitminetech/asm-libp2p/blob/f14e7470ec71047c6de63dc8222b3dde3e47f406/docs/reference/streams.md#function-libp2p_on_stream_write). The [buffer interface](../reference/streams.md#function-libp2p_on_stream_write) makes the node and action buffer explicit. A successful lookup supplies the stream offset. The event handle already identifies that live generation and is reused if the handler aborts the write.

## Assumptions and bounds

The [requirements](../../lean/Requirements/OnStreamWrite.lean) tie the state fields, handle, length, stream offset, limit and nested requests together. Each actual call must meet its callee’s entry conditions. The RISC-V proof uses ordinary, nonaliasing RAM and tracks the private lookup frame separately from caller-visible memory.

The bound is 2,800 instructions plus six per input byte and 942 per queued node in the reset request. The public trace includes the stream metadata, addresses, length, allocation decisions and available action space. Varying payload bytes at a fixed length preserves the instruction and data addresses.

## Checks

The [linked check](../../verification/on-stream-write/check-linked.py) binds event dispatch, the handler and all three direct callees in the runner and checks the same handler and callees in the vector executable. The [Lean vectors](../../verification/on-stream-write/ReferenceVectors.lean) check routing and the ordered writes against an independent allocation calculation. The [assembly vectors](../../verification/on-stream-write/vectors.c) compare the full state and action buffers, event, guards and status. They cover missing, stale, inactive and unreported streams, exact limits, heap exhaustion, allocator splits, empty writes, two payload patterns and action capacities around the 24-byte threshold.
