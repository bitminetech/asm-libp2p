# Chunk delivery

## Source

The [queue specification](https://github.com/bitminetech/asm-libp2p/blob/a1623c128dbf73ba1641e1c771a8b1fd3536dc96/docs/reference/muxers.md#function-libp2p_chunk_take) and [state layout](../../include/state.inc) define the byte range and queue fields. The [Lean reference](../../lean/Reference/ChunkTake.lean) copies from the original payload before applying the [allocator edits](../../lean/Reference/HeapFree.lean).

## Assumptions

The caller satisfies the [queue and allocator invariants](../../lean/Requirements/ChunkTake.lean), owns the state and request exclusively and supplies a private stack, stable ordinary memory and executable return code. The transport buffer lies outside the borrowed node state. QUIC borrows event storage beyond the heap. The caller aligns the destination down and passes the byte shift separately. RISC-V requires ordinary user RAM with physically disjoint mappings for protected regions and disabled landing pads.

Addresses, queue links, offsets, counts and allocator metadata are public. Payload bytes are disclosed to the selected transport range. They do not affect instruction addresses or memory access locations. Timing assumes operand-independent instruction costs and excludes speculation and physical leakage.

## Execution and binding

The [image checker](../../verification/chunk-take/check-linked.py) checks the yamux, mplex and QUIC request setup and count loads, the function image and the linked heap release call and image. Loading must preserve the relative offsets and executable bytes. The trust inventory includes the Lean kernel, pinned ISA semantics, assembler, linker, image extraction tools and calling environment.

The reference and direct suites each run 4,608 cases. The direct harness compares the entire state arena, request and output buffer including guards. It checks empty payloads, the largest fitting payload of an order-15 allocation, all eight byte shifts, zero and maximum limits, partial and final sends, a successor and both outcomes of buddy coalescing.
