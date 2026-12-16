# Queuing multistream messages

## Source

The [stream contract](../reference/streams.md#function-libp2p_stream_ms_out) and [state layout](../../include/state.inc) specify the request. The [reference](../../lean/Reference/StreamMsOut.lean) composes the [multistream encoder](../../lean/Reference/MsPut.lean), using the pinned EthLib unsigned varint, with the [send queue](stream-queue.md).

## Assumptions

The caller establishes the [input conditions](../../lean/Requirements/StreamMsOut.lean), alignment, independent readable extents, separation, exclusive access to state, private stack space and valid metadata for each callee. The environment provides ordinary memory, stable executable mappings and return state. RISC-V uses user-mode RAM with physical separation, compressed instructions enabled and landing pads disabled.

Addresses, lengths, stream and allocation metadata are public. The proofs compare traces for arbitrary source bytes of equal length. Timing assumes operand-independent costs for classified instructions and excludes speculation and physical leakage. Private stack contents remain private after return.

## Execution and binding

The proofs establish the encoder and queue arguments. The [buffer proof](../../lean/Proofs/StreamMsOutCodec.lean) recovers the count and each byte before the queue request uses the count slot. The caller copies an application echo from state into a separate buffer. Other callers borrow aligned literals or a private proposal buffer.

The [image checker](../../verification/stream-ms-out/check-linked.py) binds the seven caller sites and each linked callee, including the allocator. The loader preserves those mappings. The trust boundary includes the pinned ISA models, Lean kernel and extraction tools. The [reference cases](../../verification/stream-ms-out/ReferenceVectors.lean) and [direct tests](../../verification/stream-ms-out/vectors.c) cover both varint widths, empty messages, live tails, heap splits and allocation failure.
