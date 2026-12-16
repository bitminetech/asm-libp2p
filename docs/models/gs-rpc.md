# Gossipsub RPC header

## Source

The [original requirement](https://github.com/bitminetech/asm-libp2p/blob/2dfc88cb621e0685cea1086bd83d02a68fd5a220/docs/reference/gossipsub.md#function-libp2p_gs_rpc) specifies a single length-delimited field. The [Lean reference](../../lean/Reference/GSRpc.lean) uses the pinned EthLib unsigned varint and protobuf definitions through the local VarintPut, PBHead and PBSize references. The [chunk allocation specification](../../lean/Reference/GSAlloc.lean) determines the heap edits. The [interface](../reference/gossipsub.md#function-libp2p_gs_rpc) defines the request and return convention.

## Assumptions

The trusted caller establishes the [validity and layout predicates](../../lean/Requirements/GSRpc.lean) for the state, separate 40-byte request, stack, code, return address and accessible memory. These include the allocator's free-list and size invariants, eight-byte word alignment, a supported field and a representable total encoded length. The caller supplies exclusive access and retains responsibility for initializing and queueing or releasing each returned chunk. No callbacks or asynchronous accesses occur.

The environment provides stable mappings, the core calling convention and the ISA features in each machine contract. RISC-V requires ordinary user RAM, physical separation, compressed instructions and multiplication, with landing pads disabled. The loader must preserve the linked addresses and direct branches. Public observations include the addresses, field and length, allocation metadata, success and header. Payload contents are private. Timing assumes fixed instruction costs for the admitted instructions and excludes speculation and physical leakage.

## Execution and binding

The two counting loops compute the inner and outer unsigned varint lengths. A direct call to the verified allocator consumes the first two request words. A zero chunk skips the header writes. Otherwise two bounded emission loops surround the field key. The proof bounds the entire trace by 3,000 instructions and establishes that the header and value fit in the new chunk.

The [linked checker](../../verification/gs-rpc/check-linked.py) verifies all seven caller adapters, exact entry bytes, the allocator call and image, and the direct vector entry. The Lean kernel, pinned ISA models, compilers, linkers, image extraction and disassembly tools are trusted. The [reference vectors](../../verification/gs-rpc/ReferenceVectors.lean) and [direct tests](../../verification/gs-rpc/vectors.c) cover four fields, varint and allocation boundaries, free-list links, splitting, exhaustion and large lengths. Direct tests compare the full arena and guarded request.
