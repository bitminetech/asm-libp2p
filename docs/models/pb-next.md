# Protobuf field reader

## Scope

The [pinned field requirements](https://github.com/bitminetech/asm-libp2p/blob/1def8288198408e4316caf9eacf5614892e34c60/docs/reference/peer-ids.md#function-libp2p_pb_next) define which fields the transport accepts. The [buffer interface](../reference/peer-ids.md#function-libp2p_pb_next) uses relative byte positions. Thirteen call sites in the Noise and GossipSub readers pass an aligned base, offset and trusted available count.

The [reference](../../lean/Reference/PbNext.lean) uses EthLib at `1db5572e8a2fe0b0404741f619511cb9f2a496ef` through the [varint adapter](varint-get.md), `ByteReader.bytes` and `ByteOrder.ofLE`. The transport accepts unknown positive field numbers beyond the usual 29-bit limit, so it splits the key itself. The [shared proof](../../lean/Proofs/PbNextReference.lean) derives the paths for two varints or a key followed by a fixed-width value. It bounds the final cursor and proves that byte slices end there.

## Assumptions

- Both spans are aligned and mapped. The transfer record is exclusively owned and separated from input, code and return storage.
- The loader preserves the checked bytes. Code and return targets are executable. RISC-V runs with the modeled user RAM translation and instruction profile.
- The caller can disclose the source bytes, offsets, lengths and addresses. The timing claim covers the instruction classes and the modeled fetch and data access trace for these public inputs.
- The trusted base includes the Lean kernel, the pinned ISA semantics and decoders, binary inspection tools, loader and vector harness.

## Checks

- The [linked checker](../../verification/pb-next/check-linked.py) compares all leaf bytes in the production and vector binaries. It checks the caller frames, request setup, encoded calls and result handling. The leaf calls no other functions.
- The [assembly vectors](../../verification/pb-next/vectors.c) and [Lean vectors](../../verification/pb-next/ReferenceVectors.lean) run 1,048 cases across eight starting offsets. They cover all wire types, trailing bytes, fixed-width boundaries, large field numbers, nonminimal encodings, missing payloads and overflow.
