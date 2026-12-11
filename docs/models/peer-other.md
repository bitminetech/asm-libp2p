# Peer connection search model

The implementation searches the initialized repository State connection table. The
[function requirements](../reference/connections.md#function-libp2p_peer_other)
define the first-match rule and the [State requirements](../reference/node.md#type-state)
define the independently accessible table extent. The exact layouts use
[`include/state.inc`](../../include/state.inc) and [`include/libp2p.inc`](../../include/libp2p.inc).
The search makes no runtime or protocol calls.

[`Reference.PeerOther`](../../lean/Reference/PeerOther.lean) selects the first eligible
indexed record independently. [`Models.PeerOther`](../../lean/Models/PeerOther.lean)
models the decreasing scan and the ordered field observations. It observes only
the public exclusion offset, phase, and peer-index fields, under the stable
borrow and disjoint peer-access requirements. It never observes the rest of a
connection record, including the key material. The entire output is a single u64
and is separate from shared state and the return frame.

The instruction definitions in `lean/Models/PeerOtherARM64.lean`,
`lean/Models/PeerOtherX86_64.lean`, and `lean/Models/PeerOtherRISCV64.lean`
describe the linked leaf images. The linked-image checker also audits each of the
three original call edges, including the allocated frame, disjoint portable query
and output slots, the absence branch, and native pointer reconstruction after the
call.

The proofs establish `Baseline.Equal` for ARM64, x86-64, and RV64. Their public
traces account for each conditional phase and peer-index read. The x86-64
trace includes the return-address read. RV64 uses the exact Sail decoder and
Linux RAM fetch granules. Each finite peer schedule can write outside the
model's granted code, searched fields, result buffer, and return frame. Each
target receipt checks the linked executable and runs both the ordinary
scenarios and the direct search vectors.
