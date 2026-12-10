# Varint reader

[`libp2p_varint_get`](../reference/peer-ids.md#function-libp2p_varint_get) decodes a bounded wire prefix. A staged prefix contains the first ten readable bytes at most. The extent record provides both the staged length, which bounds the loads, and the original length, which determines whether an unterminated tenth byte is followed by more input.

The [reference adapter](../../lean/Reference/VarintGet.lean) uses `Protobuf.readVarint` from EthLib commit `1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The [reference proof](../../lean/Proofs/VarintGetReference.lean) uses the original grouping and valuation functions to relate the adapter to a recursive scan. The permitted successful values are below 2^63. Malformation and truncation are distinguished even for non-minimal encodings.

The [word model](../../lean/Models/VarintGet.lean) describes the arithmetic and staged read limit. The [loop proof](../../lean/Proofs/VarintGetLoop.lean) relates modular accumulation and the staged extent to the full reference input. The reference and loop results are checked in Lean 4.29.1. Section 8 equality also requires the ISA execution and exact linked artifact checks.
