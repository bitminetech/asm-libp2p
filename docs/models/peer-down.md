# Disconnecting the last connection of a peer

## Source and caller

The [pinned peer lifecycle](https://github.com/bitminetech/asm-libp2p/blob/18e9271073acaa4bd410fc718ea22e90086e0421/docs/reference/connections.md#function-libp2p_peer_down) defines retention and release. Connection teardown builds the [request](../reference/connections.md#function-libp2p_peer_down) from the peer index saved during connection selection and from state. The caller supplies the action list explicitly.

## Memory and effects

The [layout](../../lean/Requirements/PeerDown.lean) separates the peer slot, the topic row, configuration and other writable fields. Entry requires valid readable and writable ranges, a loaded program, non-wrapping addresses and a private stack. On RISC-V the mapping must preserve the separation of live bytes and the writable ranges. The caller owns the mutable buffers exclusively until return. The request stays read-only.

The [reference](../../lean/Reference/PeerDown.lean) combines the [GossipSub traversal](gossip-peer-down.md), action reservation, a bounded ID copy and the final state change. The execution relation records each intermediate machine state. The value claim connects the actual stack writes and callee results to the next step, including the skipped notification and the 32-bit state store on release. The frame claim preserves all bytes outside the permitted regions.

## Bounds and traces

GossipSub has its own bound for the promise table and the topic traversal. Reservation takes at most 59 instructions. A successful reservation adds at most 38 plus eight times the ID length for the copy. Release adds at most seven plus 48 times the topic count. The local instruction bounds are independent of those calls.

The public inputs include addresses, placement, the request, peer ID and generation, action layout, retention settings and the GossipSub inputs. For fixed public data the local segments and the nested instruction and memory traces agree. Timing assumes fixed instruction costs for a given trace. Speculation, cache state and physical side channels are outside the model.

The [linked checker](../../verification/peer-down/check-linked.py) checks the caller and the nested call targets in both production and vector images. The [assembly vectors](../../verification/peer-down/vectors.c) and [Lean vectors](../../verification/peer-down/ReferenceVectors.lean) exercise 3,136 cases per ISA including short buffers, generation wrap, expiry wrap and both cleanup paths.
