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
Each `placement_equal` theorem uses the corresponding Mplex proof's
exact branch encoding and mapping conditions. The original `equal`
theorem specializes it at the reviewed fixed placement.
The [linked verifier](../../verification/pb-head/check-linked.py) verifies
all three entry names, the complete relocated wrapper image and both
resolved writer destinations. On macOS the aliases must share the owning
text range in the linker map. COFF validation binds the aliases to the
owner’s unwind entry. The linked verifier also checks the
linked shift, addition, aligned argument preparation and direct call
in the remaining direct GossipSub caller, `libp2p_gs_send_ids`. The proof receipt records the
exact runner, immutable statement and model revision, strict axiom audit
and fresh kernel replay.
