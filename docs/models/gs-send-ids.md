# Gossipsub control messages

## Source

The [pinned Gossipsub requirements](https://github.com/bitminetech/asm-libp2p/blob/2d42269d0d8a7608f71a561430d37564eda84ba2/docs/reference/gossipsub.md#function-libp2p_gs_send_ids) define IHAVE, IWANT and IDONTWANT. The [interface](../reference/gossipsub.md#function-libp2p_gs_send_ids) defines the portable descriptors. The [Lean reference](../../lean/Reference/GSSendIds.lean) combines [EthLib headers](pb-head.md), [RPC reservation](gs-rpc.md) and [queue publication](gs-push.md).

## Assumptions

The caller supplies the inner byte count and ordered descriptors. It establishes state and request extents, source stability across reservation, separation from the destination and the peer and allocator metadata needed to publish. The proofs establish the entries of both callees. The callers retain the obligation to select the IDs and compute the count. The inbound IHAVE handler and [IDONTWANT fanout](gs-idontwant.md) borrow SC_LIST. The heartbeat path reuses idle Noise staging storage. Neither area overlaps SC_IDS.

The loader preserves the verified text and relative call targets. The machine and memory profiles of both callees apply, including physical separation of RISC-V ordinary user RAM, compressed instructions, multiplication and disabled landing pads. Timing assumes fixed instruction costs. The observed addresses, control kind, lengths, allocation and queue decisions are public. The model excludes asynchronous changes, speculative effects and physical side channels.

## Execution and binding

The first descriptor emits the control header. Its zero offset skips the byte copy. Each following descriptor emits its own header and copies its state slice. A zero key ends the field list. The [linked verifier](../../verification/gs-send-ids/check-linked.py) checks all three caller adapters, the direct test entry, the function image, both calls and both callee images. The Lean kernel, ISA models, compiler, assembler, linker and extraction and disassembly tools are trusted.

The [Lean vectors](../../verification/gs-send-ids/ReferenceVectors.lean) and [direct vectors](../../verification/gs-send-ids/vectors.c) cover all three control kinds, topic and ID lengths, varint transitions, maximum descriptor counts, allocation orders and exhaustion, rejection, acceptance and existing queue tails. The direct tests compare the entire state and guarded request.
