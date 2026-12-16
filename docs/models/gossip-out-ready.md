# Outbound GossipSub readiness

The [reference](../../lean/Reference/GossipOutReady.lean) implements the [pinned outbound rule](https://github.com/bitminetech/asm-libp2p/blob/c7156f3d9fe01a1db08443adfa0594493bb37674/docs/reference/gossipsub.md#function-libp2p_gossip_out_ready). It marks the peer ready, invokes [GSSendExt](../../lean/Reference/GSSendExt.lean) for meshsub 1.3 and uses [GSSendSub](../../lean/Reference/GSSendSub.lean) for each active subscription. Those senders use EthLib protobuf encoding.

## Assumptions and bounds

The [interface](../reference/gossipsub.md#function-libp2p_gossip_out_ready) and [requirements](../../lean/Requirements/GossipOutReady.lean) specify the buffers, table bounds and protocol flags. The caller supplies a private stack, a disjoint readable request, exclusive access to mutable state, mapped instructions and a valid return site. Nested calls require valid layouts and permissions in the state reached after preceding calls. RISC-V requires the stated processor profile and ordinary RAM mappings with physical separation.

The proofs track the arguments, return links and memory updates for each nested call. The public observations include the extension and subscription decisions, allocation and queue outcomes. The instruction bound is 4,050 plus 7,050 per slot.

## Checks

The [Lean cases](../../verification/gossip-out-ready/ReferenceVectors.lean) check ordered writes. The [assembly vectors](../../verification/gossip-out-ready/vectors.c) check status, request preservation, state and guard bytes. They cover negotiated versions, enabled and disabled advertisements, skipped slots, partial message flags, varint boundaries, allocation failure, queue rejection and delivery.
