# Protobuf length-delimited header model

[`libp2p_pb_head`](../reference/gossipsub.md#function-libp2p_pb_head) names
the same linked entry as `libp2p_mplex_header` and `libp2p_pb_varint`.
The shared model checks the two aligned input words and both calls into
`libp2p_varint_put`. Its [Mplex execution proofs](mplex-header.md)
establish the 48 output bytes, return ABI, exact trace and frame under
finite disjoint peer-write schedules.

The [protobuf reference](../../lean/Reference/PBHead.lean) proves the
caller shift and addition agree with EthLib `encodeKey` for every raw
u64 field, including the original modulo behavior. It proves the two
counted prefixes form the canonical type-2 key and u64 length. When the
length is the payload size, appending the payload gives exactly EthLib
`encodeRecord` and its length-delimited `encodeValue`. The Protobuf module
comes from the existing [unchanged EthLib source pin](../../verification/pb-varint/lean/Imports/PROTOBUF-PIN.md).

The separate equal statements are registered for
[ARM64](../../lean/Requirements/PBHeadARM64Equal.lean),
[x86-64](../../lean/Requirements/PBHeadX86_64Equal.lean) and
[RISC-V](../../lean/Requirements/PBHeadRISCV64Equal.lean).
The [linked verifier](../../verification/pb-head/check-linked.py) verifies
all three entry names and both writer destinations. It also checks the
linked shift, addition, aligned argument preparation and direct call
in each of the four GossipSub callers. The proof receipt records the
exact runner, immutable statement and model revision, strict axiom audit
and fresh kernel replay.
