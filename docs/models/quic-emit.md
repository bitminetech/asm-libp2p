# QUIC stream event emission

## Source and scope

The [pinned stream event rules](https://github.com/bitminetech/asm-libp2p/blob/1ad7ed3c5fbfe96fe7bbaf90898e7348f7ce5212/docs/reference/quic.md#function-libp2p_quic_emit) specify the internal interface to asm-quic. The [reference](../../lean/Reference/QuicEmit.lean) computes the ordered records, final flags and continuation flag. It applies each record to the supplied state, including copied payloads, queue accounting and heap changes. The continuation flag has its own output word. The caller owns the resulting state and must deliver published records before reusing their space. This proof ends at publication and makes no claim about network delivery.

## Entry assumptions

The external caller establishes the [layout and snapshot](../../lean/Requirements/QuicEmitBoundary.lean), the [queue and capacity invariants](../../lean/Requirements/QuicEmitPrefix.lean) and all accessible extents independently of embedded lengths. The stream table and heap precede the event area. The queue has distinct allocated chunks. Metadata for each new head describes the heap after previous removals. The caller provides exclusive state, a stable input, a separate writable receipt and private stack space. No callbacks, racing accesses or pending OS operations may touch those regions. Old receipt bytes, unused stack contents and queued payload bytes are arbitrary.

The loader supplies mapped, executable code and the ABI environment in the [ARM64](../../lean/Models/QuicEmitARM64Contract.lean), [x86-64](../../lean/Models/QuicEmitX86_64Contract.lean) and [RISC-V](../../lean/Models/QuicEmitRISCV64Contract.lean) contracts. For each logical prefix the caller and loader must supply valid child storage, permissions, sizes and separation for the packed arguments. The proofs establish the actual call arguments and apply the checked QReset, StreamHandle, QRoom, QEvent and ChunkTake theorems, including their nested QEvent, Handle and HeapFree calls. The proof does not establish the gather caller's preconditions.

## Bounds and disclosure

With R bytes of event room, the execution uses at most 16 + 4 × (floor(R / 32) + 1) segments. Every successful write uses at least 32 bytes of room. A segment uses at most 28 caller instructions and one direct call. The latter uses at most 64 instructions or, for ChunkTake copying n bytes, 980 + 8n including the heap operation. Local and nested stack requirements appear in the [function contract](../reference/quic.md#function-libp2p_quic_emit).

Pointers, table layout, handles, flags, event sizes, window, in-flight count, heap and queue metadata are public. Payload bytes may be secret. Only the intended consumer may receive the published bytes. The caller protects the private stack, unused event space, padding and released storage and controls preparation, invocation timing and subsequent use. The architectural traces cover instruction choices, calls and addresses under the ISA timing models. They exclude physical side channels.
