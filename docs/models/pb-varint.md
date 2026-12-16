# Protobuf type-0 writer model

[`libp2p_pb_varint`](../reference/peer-ids.md#function-libp2p_pb_varint) and
`libp2p_mplex_header` name the same linked entry. The
[shared model](../../lean/Models/PBVarint.lean) uses the placement-quantified
[Mplex execution proofs](mplex-header.md) for the aligned two-word input,
both calls to `libp2p_varint_put`, the 48-byte output, the return ABI,
the exact instruction trace and the memory frame under finite disjoint
peer-write schedules.

The [protobuf reference](../../lean/Reference/PBVarint.lean) proves that
a full-width shift of any raw field u64 yields the type-0 key bytes
from pinned EthLib `encodeKey`. This includes modulo behavior for
raw inputs outside the protocol's field range. It also proves that
copying the two counted prefixes gives EthLib `encodeRecord` for
the same field and value.

The separate equal statements are registered for
[ARM64](../../lean/Requirements/PBVarintARM64Equal.lean),
[x86-64](../../lean/Requirements/PBVarintX86_64Equal.lean) and
[RISC-V](../../lean/Requirements/PBVarintRISCV64Equal.lean).
Each `placement_equal` theorem inherits the exact branch encoding and
mapping conditions of the corresponding Mplex proof. The original
`equal` theorem specializes it at the reviewed fixed placement.
The [linked verifier](../../verification/pb-varint/check-linked.py)
checks both names, the complete relocated wrapper image and both resolved
writer destinations. It checks the linked [PRUNE encoder](gs-send-prune.md), which now writes its own backoff varint, and the complete call-free image of
[the inline PublicKey encoder](key-proto.md). Each receipt identifies the linked runner
and the immutable candidate and expected revisions. The macOS linker
reports a zero extent for the alias. The other name supplies the owning
text extent, and both map entries must identify the same archive member.
COFF validation checks that the alias names the start of the owning
unwind record.

The [EthLib source pin](../../verification/pb-varint/lean/Imports/PROTOBUF-PIN.md)
identifies the unchanged Protobuf module. The proof checker inherits the
previously reviewed Mplex semantics and uses a separate checkout for the
protobuf requirements, with exact theorem-type comparison, a strict
axiom audit and fresh kernel replay.
