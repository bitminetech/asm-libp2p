# Gossipsub IDONTWANT lookup

## Source

The [pinned local requirement](https://github.com/bitminetech/asm-libp2p/blob/6afc4d96aecdf5d83b9a10233d3a1d1f1b78f276/docs/reference/gossipsub.md#function-libp2p_dontwant) specifies the peer and heartbeat membership rule. The [wire protocol](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.2.md) defines IDONTWANT. The [reference](../../lean/Reference/Dontwant.lean) uses `EthLib.Base.readBytes` for the ID prefixes and [DwRing](dw-ring.md) for the layout. The lookup result agrees with an existential test over the complete selected ring, including the zero-slot case.

## Assumptions

The [caller](../reference/gossipsub.md#function-libp2p_dontwant) supplies stable state and ID buffers plus a separate exclusive request. Their spans, alignment, permissions and the loaded image satisfy the target entry predicates. The loader preserves text and call destinations. RISC-V assumes ordinary user RAM, separate physical storage for writable data, multiplication and compressed instructions, and disabled landing pads. No asynchronous mutation of borrowed regions is allowed.

Message IDs, ring records, the queried peer, lengths, TTL, heartbeat count and buffer locations are public. The first differing byte and first matching slot affect the trace. Callers must use public data for this lookup and control their own preparation, timing and disclosure of the result. The model uses fixed instruction costs and excludes physical and speculative leakage.

## Execution and binding

The leaf computes the selected ring offset, checks lengths and ages, and compares at most 32 bytes in each candidate. A decreasing slot count and increasing byte index bound execution. The only store replaces the peer index with the membership result. No helper call is required.

The [linked checker](../../verification/dontwant/check-linked.py) checks the complete image, vector entry and request setup and result use in `ctl_iwant`, `on_publish` and `on_validation`. The Lean kernel, ISA semantics, assembler, linker, extraction tools and disassembler are trusted. The [Lean](../../verification/dontwant/ReferenceVectors.lean) and [direct](../../verification/dontwant/vectors.c) cases span lengths 1 through 32, three peer rows, zero and nonzero ring sizes, expired and wrapping ages, zero TTL, mismatched prefixes and differing padding. The direct tests check the status, the guarded request and both read-only buffers.
