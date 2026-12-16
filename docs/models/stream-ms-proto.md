# Stream protocol proposals

## Source

The [stream contract](../reference/streams.md#function-libp2p_stream_ms_proto) and [state layout](../../include/state.inc) specify the private request. The [reference](../../lean/Reference/StreamMsProto.lean) composes the [multistream protocol encoder](../../lean/Reference/MsProtoPut.lean), using the pinned EthLib unsigned varint, with the [send queue](stream-queue.md).

## Assumptions

The caller establishes the [input conditions](../../lean/Requirements/StreamMsProto.lean), aligned accessible extents, exclusive state, disjoint stack and request, and valid metadata for both callees. A live proposal entry is separate from free blocks and queue data. The environment grants ordinary memory, executable code, stable mappings and return state. RISC-V uses user-mode RAM with physical separation, compressed instruction support and landing pads disabled.

Addresses, lengths, stream and allocator metadata are public. The proofs compare traces for arbitrary protocol bytes of equal length and assume operand-independent timing for classified instructions. Speculation and physical leakage are outside the model. Private stack contents remain private after return.

## Execution and binding

The proofs establish the arguments passed to both callees. The [buffer proof](../../lean/Proofs/StreamMsProtoCodec.lean) recovers the count and each encoded byte. The queue request reuses the encoder count slot after reading its value. The implementation preserves all frame bytes through this transition.

The [image checker](../../verification/stream-ms-proto/check-linked.py) binds the incoming proposal adapter, encoder, queue and allocator, including relative calls, in the runner and vector executable. The loader preserves this mapping. The trust boundary includes the pinned ISA models, Lean kernel and binary tools. The [reference cases](../../verification/stream-ms-proto/ReferenceVectors.lean) and [direct tests](../../verification/stream-ms-proto/vectors.c) cover framing widths, queue shapes and allocation outcomes.
