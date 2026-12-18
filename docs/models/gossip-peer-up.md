# Opening a GossipSub peer

## Source

The [pinned peer-up requirements](https://github.com/bitminetech/asm-libp2p/blob/ead1712e51bed8ea0594d94163bbe1d08d900217/docs/reference/gossipsub.md#function-libp2p_gossip_peer_up) describe ring initialization and stream opening. The [reference](../../lean/Reference/GossipPeerUp.lean) uses the repository's [ring layout](dw-ring.md), [zero operation](zero.md), [stream opening](stream-open.md) and [stream index](stream-index.md). The peer's IDONTWANT storage implements [GossipSub v1.2](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.2.md).

The [interface](../reference/gossipsub.md#function-libp2p_gossip_peer_up) takes a state buffer and a separate aligned index word. Its contracts cover [ARM64](../../lean/Models/GossipPeerUpARM64Contract.lean), [x86-64](../../lean/Models/GossipPeerUpX86_64Contract.lean) and [RISC-V](../../lean/Models/GossipPeerUpRISCV64Contract.lean).

## Assumptions

The caller owns the state and stack exclusively and keeps the index stable for the call. The [layout requirements](../../lean/Requirements/GossipPeerUp.lean) identify a live peer, its primary connection and a ring of 48-byte records. The two counter resets preserve the table inputs, clearing the ring preserves the connection and proposal metadata, and opening a stream preserves the stream table base. These layout facts concern reference snapshots. The proofs derive the corresponding machine memories at each call, including the descriptor and the five-word stream request.

The loader provides the linked code at the specified relative addresses and a valid return site. The selected callees require their own buffer, mapping and ownership conditions. Allow 1,392 bytes below the incoming stack pointer on ARM64 and RISC-V and 1,424 on x86-64, plus the incoming return word on x86-64. RISC-V assumes ordinary RAM, independent physical backing for disjoint writable and protected regions, and support for multiplication.

The caller may observe the modified state and status. The public trace fixes the layout, addresses, lengths, connection and stream metadata, allocation decisions and queue state while allowing equal-length proposal bytes to vary. The timing model counts the local instructions and each invoked callee's bounded path. It excludes physical side channels. The caller controls disclosure and reuse of private stack bytes.

The [linked checks](../../verification/gossip-peer-up/check-linked.py) bind production and vector code, the four callees and both caller sites. The [Lean cases](../../verification/gossip-peer-up/ReferenceVectors.lean) and [direct vectors](../../verification/gossip-peer-up/vectors.c) each cover 6,480 combinations, including empty rings, stream exhaustion and successful publication.
