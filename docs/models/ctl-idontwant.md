# GossipSub IDONTWANT

## Scope

The [pinned handler requirements](https://github.com/bitminetech/asm-libp2p/blob/3c1026d09399b16c758acf3100a600fe4050baa9/docs/reference/gossipsub.md#function-libp2p_ctl_idontwant) define the peer limits and ring behavior. The [previous handler](https://github.com/bitminetech/asm-libp2p/blob/3c1026d09399b16c758acf3100a600fe4050baa9/asm/core/arm64/gossip_in.s) decrements the ID budget before checking length. The [Lean reference](../../lean/Reference/CtlIdontwant.lean) applies that rule to complete bytes fields with key 10. It uses the [EthLib-backed field reader](pb-next.md) and the [ring layout](dw-ring.md).

## Assumptions

The [interface](../reference/gossipsub.md#function-libp2p_ctl_idontwant) specifies the public slice, transfer words and exclusive ring. The RPC caller selects the peer and its ring, supplies the limits and copies the updated head and message count back to the peer. The proof starts at the handler entry and ends on return to that caller. The loader, pinned ISA models, kernel, binary tools and vector harness are part of the trusted base.

## Checks

- The [parser proof](../../lean/Proofs/CtlIdontwantReference.lean) bounds successful field reads by the remaining input. A malformed field ends processing without discarding earlier updates.
- The [storage proof](../../lean/Proofs/CtlIdontwantStorage.lean) bounds each ring entry, proves the head stays in range and tracks which transfer fields survive each store. Each machine proof uses its own word and byte operations. The handler has no callees.
- The [linked checker](../../verification/ctl-idontwant/check-linked.py) checks the entire handler image in the production and vector binaries, its RPC call site, descriptor setup and result copies. Peer and ring lookups in that caller have their own linked checks.
- The [assembly](../../verification/ctl-idontwant/vectors.c) and [reference](../../verification/ctl-idontwant/ReferenceVectors.lean) tests cover 104 payloads, nine limit and head configurations, and all eight starting offsets. The 7,488 cases include malformed inputs, mixed wire types, repeated wraparound, lengths zero through 33 and budget exhaustion.
