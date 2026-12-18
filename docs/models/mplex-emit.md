# Mplex stream emission

## Source and scope

The [pinned muxer requirements](https://github.com/bitminetech/asm-libp2p/blob/d6064933124b6519eceadf6ff84582ea8a5f64ff/docs/reference/muxers.md#function-libp2p_mplex_emit) specify message priority and queue handling. The [reference](../../lean/Reference/MplexEmit.lean) derives header bytes through [MplexHeader](../../lean/Reference/MplexHeader.lean) and EthLib’s mplex and unsigned varint references. It uses [ChunkTake](../../lean/Reference/ChunkTake.lean) for queue and heap effects. The [buffer interface](../reference/muxers.md#function-libp2p_mplex_emit) represents the starting position by a skip count and reports progress in a separate word. The caller retains the destination and delivers the reported bytes. Network delivery lies outside this proof.

## Entry assumptions

The caller supplies a coherent [initial snapshot](../../lean/Requirements/MplexEmitBoundary.lean) with zero bytes written. For each [logical prefix](../../lean/Requirements/MplexEmitPrefix.lean), the public metadata must describe the current memory. The queue contains distinct allocations. Each head describes the heap at the time it reaches the front. Connection and stream slots are separate and precede the heap. The allocation size of each buffer must be established independently of the request. Keep the input stable and exclude other accesses to the state, stack and output areas, including callbacks and outstanding I/O.

The caller and loader supply executable images, ABI state, storage, permissions and separation as specified for [ARM64](../../lean/Models/MplexEmitARM64Contract.lean), [x86-64](../../lean/Models/MplexEmitX86_64Contract.lean) and [RISC-V](../../lean/Models/MplexEmitRISCV64Contract.lean). These obligations include the child regions for each reachable call. The proofs establish the actual packed arguments and use the MplexHeader and ChunkTake theorems, including the placement-specific VarintPut call and HeapFree. A caller such as mux gather must establish the entry conditions separately.

## Bounds and disclosure

Capacity R allows at most 11 + 4 × (floor(R / 2) + 1) segments. Each segment executes at most 288 caller instructions and at most one child call. A header call takes at most 140 instructions on ARM64, 181 on x86-64 and 147 on RISC-V. ChunkTake copying n bytes takes at most 980 + 8n including heap work.

Pointers, offsets, stream IDs, message headers, flags, counters, lengths and queue and heap layout are public. Decimal conversion takes at most 20 iterations. Division and remainder operate on the public stream ID. Payload bytes may be secret. The caller must restrict access to the intended recipient and protect the stack, unused output and released storage. Trace equality covers architectural control flow, calls and memory addresses under the ISA timing models. It excludes physical side channels and the caller’s invocation timing.
