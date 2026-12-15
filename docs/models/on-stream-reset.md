# Application stream reset

## Source

- The [event contract](../reference/streams.md#function-libp2p_on_stream_reset) uses the [application stream lookup](../../lean/Reference/AppStream.lean) and [stream reset](stream-reset.md). The [reference](../../lean/Reference/OnStreamReset.lean) selects a slot and applies the reset only when that selection succeeds.
- The [input proof](../../lean/Proofs/OnStreamResetInput.lean) establishes the callee's memory predicate from the table, queue and staged offset. Each ISA proof connects the actual call to the stream reset theorem, including all nested heap operations, and proves the saved return address survives the call.
- The [linked check](../../verification/on-stream-reset/check-linked.py) verifies all three images in the runner and direct test executable, the dispatcher and both nested call targets. The [reference](../../verification/on-stream-reset/ReferenceVectors.lean) and [direct](../../verification/on-stream-reset/vectors.c) cases cover 10,845 events including stale handles, the maximum table index and complete queues for block orders 6 through 16 followed by duplicate requests.

## Assumptions

- The caller establishes [table and queue validity](../../lean/Requirements/OnStreamReset.lean), gives the handler exclusive access and protects both scratch bytes and freed payloads. The dispatcher check establishes the argument registers and target. The application supplies the dynamic inputs.
- The environment provides the core ABI, ordinary memory, valid return addresses and the [allocator profile](heap-free.md). RISC-V assumes user translation, compressed instructions, multiplication and no physical alias between protected bytes and writable storage.
- Public metadata includes the event handle, table geometry, visibility checks and queue and allocator metadata. The trace discloses control flow and addresses. Timing assumes operand-independent scalar latency for the checked instructions at fixed addresses and excludes physical side channels.
- Trust includes the pinned ISA semantics, scoped x86 decoder, toolchain, binary readers, Lean kernel and vector harness.
