# Disconnecting a GossipSub peer

## Source

The [pinned departure rules](https://github.com/bitminetech/asm-libp2p/blob/f35dbc1d6df80b08a0d39ca4b7e4138cf2a7f37d/docs/reference/gossipsub.md#function-libp2p_gossip_peer_down) define the updates. The [reference](../../lean/Reference/GossipPeerDown.lean) composes the promise, mesh removal and topic release specifications. The [state view](../../lean/Requirements/GossipPeerDownView.lean) represents the separate promise array and the topic and peer-topic fields in one address space.

## Assumptions

The [caller](../reference/gossipsub.md#function-libp2p_gossip_peer_down) provides exclusive state, a stable request, consistent counts and independently validated bounds and alignment for all arrays. The loader establishes the code images, executable call targets, private stack and valid continuation. The environment supplies the ISA and floating-point profile and access permissions including RISC-V address translation. Each nested call uses the current register and memory state. The proof establishes the updated inputs, stack and return addresses at the call sites.

The caller treats placement, the request, promise matches, topic flags, counters and scoring fields as public. It must protect any other information when preparing inputs, choosing when to call and consuming the result. With those public inputs fixed, the architectural traces agree, including conditional stores and nested scoring calls. The timing model assumes fixed instruction costs for a given trace and excludes speculation and physical side channels.

The [linked checker](../../verification/gossip-peer-down/check-linked.py) compares the production and vector images and follows the calls through promise removal and scoring. The [assembly vectors](../../verification/gossip-peer-down/vectors.c) and [Lean cases](../../verification/gossip-peer-down/ReferenceVectors.lean) cover 1,056 departures per ISA.
