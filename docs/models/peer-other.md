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

The ARM64 proof checks the full `Baseline.Equal` requirements over the linked
leaf instruction model. Its public trace exposes the exact conditional phase and
peer-index reads, and its finite schedule theorem allows writable peer bytes
outside the observed code and data ranges. RV64 target proofs connect exact
Sail decodes and Linux RAM fetch granules to individual retirements. The x86-64
model records the caller stack read at return as well as portable argument
accesses. Each target's final receipt also requires an audit of the exact
linked executable and the direct vectors on its native runtime.
