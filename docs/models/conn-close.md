# Closing an allocated connection

## Reference and inputs

The [pinned connection requirements](https://github.com/bitminetech/asm-libp2p/blob/81c66ed62bbdc13ff9b8fda4c1e633e4a645a98c/docs/reference/connections.md#function-libp2p_conn_close) define a local phase transition. [ConnClose.reference](../../lean/Reference/ConnClose.lean) uses the existing teardown, handle and close sender specifications. The low 32 bits of the first slot word hold the generation and the high 32 bits hold the phase. The offset is the selected connection record in the initialized table, with stride 1,680 bytes.

The [buffer requirements](../../lean/Requirements/ConnClose.lean) grant exclusive access to state and actions. The two input words are a reason and a state-relative offset. Time occupies a separate word. The phase test subtracts one modulo 2^64 and branches on an unsigned comparison with six. Phase zero, CLOSING and higher values return without modifying any external byte.

## Nested calls

For a live slot the caller supplies a valid [teardown](conn-teardown.md) request matching the offset, time, reason, state extent and action capacity. The caller must establish that the teardown reference preserves the selected header and request, leaves the connection table suitable for handle construction and provides the flags and action header expected at notification. These are obligations on the projected reference state. Each callee also needs its code image, memory permissions, stack separation, return address and entry conditions at the corresponding site. The supplied nested stack must fit below the caller frame.

The new header combines the original generation with phase seven. The handle result goes to a private eight-byte stack slot. The sender receives the connection address, action buffer and address of that slot. A TCP close occupies 24 bytes when space permits. QUIC or a full list leaves a pending close. The reference relates the whole projected state and action buffers to the specified edits.

## Public information and coverage

The request, time, addresses, extents, connection metadata, action capacity, callee inputs, allocation choices and control flow are public. Initial private stack contents may vary. The [trace comparison](../../lean/Requirements/ConnCloseARM64Pairs.lean) pairs the same phase path and nested operations. The timing model assumes fixed latency for approved instructions and excludes speculation and physical side channels. The caller serializes access. Observable effects consist of status and updates to state and actions.

[Reference vectors](../../verification/conn-close/ReferenceVectors.lean) and [executable vectors](../../verification/conn-close/vectors.c) exercise 4,800 cases each, including inactive and closing slots, every live phase, maximum generation, TCP and QUIC, queue limits, stream cleanup, peer handoff and heap release. [Linked image checks](../../verification/conn-close/check-linked.py) bind the local body, all 14 incoming call sites and transitive code on all seven targets.
