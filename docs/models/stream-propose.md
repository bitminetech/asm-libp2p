# Outbound stream proposals

## Source

The [original stream requirement](https://github.com/bitminetech/asm-libp2p/blob/01a42d4e389702bb2d8e8e17b970732b44945992/docs/reference/streams.md#function-libp2p_stream_propose) and [state layout](../../include/state.inc) determine the selection. The [Lean reference](../../lean/Reference/StreamPropose.lean) combines the Gossipsub version choice with [message framing](stream-ms-out.md) or [application ID framing](stream-ms-proto.md). Both encoders use the pinned EthLib unsigned varint.

## Assumptions

The caller establishes the [request and state invariants](../../lean/Requirements/StreamPropose.lean), allocation metadata, independent extents, separation, aligned buffers, exclusive state and a private stack. It must establish the callee entry conditions at the specified argument layouts. The environment provides ordinary memory, executable return addresses and stable mappings. The RISC-V target uses user-mode RAM, physical separation, multiplication and compressed instructions with landing pads disabled.

Addresses, sizes, allocation metadata, version flags, proposal index and choice of protocol list are public. The trace comparison permits different application IDs of the same length. The selected protocol bytes may be disclosed through the send queue. Callers control invocation timing and keep stack storage private. The timing model assumes operand-independent instruction costs and excludes speculation and physical leakage.

## Execution and binding

The selector writes 16 bytes on the stack, including one padding byte. The send request uses only the 15 message bytes. The application path computes a state-relative entry offset. Both paths forward the status of the framing call. The open caller tests for failure and the negotiation retry keeps its existing best-effort behavior.

The [image checker](../../verification/stream-propose/check-linked.py) verifies both incoming adapters, the three direct callees, the proposal table and both encoders, queue and allocator at their linked offsets. The loader preserves those mappings. The trust boundary includes the Lean kernel, pinned ISA models, assemblers, linkers and byte extraction tools. [Reference vectors](../../verification/stream-propose/ReferenceVectors.lean) and [direct vectors](../../verification/stream-propose/vectors.c) exercise all valid flag pairs, index fallback, framing boundaries, existing tails, heap splits and allocation failure.
