# Protobuf byte field search

## Scope

The [pinned search requirements](https://github.com/bitminetech/asm-libp2p/blob/de3cd875c3ee47e47166c867037d707f3b6270ad/docs/reference/gossipsub.md#function-libp2p_field_bytes) select the first matching byte field and stop at malformed input. The [buffer interface](../reference/gossipsub.md#function-libp2p_field_bytes) reports a position relative to the slice. GRAFT and IHAVE request field one and add the position to the original slice pointer after checking for zero.

The [reference](../../lean/Reference/FieldBytes.lean) uses the [field reader](pb-next.md) with EthLib at `1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The [search proof](../../lean/Proofs/FieldBytesReference.lean) combines the field decoder with a strictly advancing cursor. Each execution round either stops or consumes a complete field within the supplied extent.

## Assumptions

- Both spans are aligned and mapped. The transfer record is exclusively owned and separated from input, code and return storage.
- The loader preserves the checked bytes. Code and return targets are executable. RISC-V runs with the modeled user RAM translation and instruction profile.
- The caller can disclose the source bytes, offsets, lengths, requested number and addresses. The timing claim covers the instruction classes and the modeled fetch and data access trace for these public inputs.
- The trusted base includes the Lean kernel, the pinned ISA semantics and decoders, binary inspection tools, loader and vector harness.

## Checks

- The [linked checker](../../verification/field-bytes/check-linked.py) matches the entire production leaf and the vector entry against the reviewed image and checks both caller frames, argument setup and result use. The leaf inlines the shared decoder and calls no other function.
- The [assembly](../../verification/field-bytes/vectors.c) and [Lean](../../verification/field-bytes/ReferenceVectors.lean) tests run 2,200 cases each across eight starting offsets. Fixtures include duplicate numbers, skipped scalars, empty matches, oversized and truncated fields, nonminimal encodings and malformed prefixes.
