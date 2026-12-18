# Yamux stream emission

## Source and scope

The [pinned muxer requirements](https://github.com/bitminetech/asm-libp2p/blob/8615c2e4f99594133d6f756f96ef0cfd45887e95/docs/reference/muxers.md#function-libp2p_yamux_emit) specify frame priority and queue handling. The [reference](../../lean/Reference/YamuxEmit.lean) derives header bytes through [YamuxHeader](../../lean/Reference/YamuxHeader.lean) and EthLib. It uses [ChunkTake](../../lean/Reference/ChunkTake.lean) for queue and heap effects. The [buffer interface](../reference/muxers.md#function-libp2p_yamux_emit) represents the starting position by a skip count and reports progress in a separate word. The caller retains the destination and delivers the reported bytes. Network delivery lies outside this proof.

## Entry assumptions

The caller supplies a coherent [initial snapshot](../../lean/Requirements/YamuxEmitBoundary.lean) with zero bytes written. For each [logical prefix](../../lean/Requirements/YamuxEmitPrefix.lean), the public metadata must describe the current memory. The queue contains distinct allocations. Each head describes the heap at the time it reaches the front. Connection and stream slots are separate and precede the heap. The allocation size of each buffer must be established independently of the request. Keep the input stable and exclude other accesses to the state, stack and output areas, including callbacks and outstanding I/O.

The caller and loader supply executable images, ABI state, storage, permissions and separation as specified for [ARM64](../../lean/Models/YamuxEmitARM64Contract.lean), [x86-64](../../lean/Models/YamuxEmitX86_64Contract.lean) and [RISC-V](../../lean/Models/YamuxEmitRISCV64Contract.lean). These obligations include the child regions for each reachable call. The proofs establish the actual packed arguments and use the YamuxHeader and ChunkTake theorems, including HeapFree. A caller such as mux gather must establish the entry conditions separately.

## Bounds and disclosure

Capacity R allows at most 11 + 3 × (floor(R / 12) + 1) segments. Each segment executes at most 34 caller instructions and at most one child call. A header call takes at most 64 instructions. ChunkTake copying n bytes takes at most 980 + 8n including heap work.

Pointers, offsets, frame headers, flags, counters, window sizes, lengths and queue and heap layout are public. Payload bytes may be secret. The caller must restrict access to the intended recipient and protect the stack, unused output and released storage. Trace equality covers architectural control flow, calls and memory addresses under the ISA timing models. It excludes physical side channels and the caller’s invocation timing.
