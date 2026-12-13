# Eligibility to send a peer partial messages

Checks whether the peer requests partial messages and the local topic supports sending them.

The [pinned GossipSub Partial Messages specification](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/partial-messages.md#changes-to-subopts-and-interaction-with-the-existing-gossipsub-mesh) defines the request and support flags. The [pinned leanp2p GossipSub package](https://github.com/etheorem/leanp2p/tree/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub) supplies protocol context. EthLib does not define the internal record fields.

The [pinned implementation](https://github.com/bitminetech/asm-libp2p/blob/45ea263e3e3138801e6c75a275e3a27f0bd469eb/asm/core/arm64/gossip_in.s#L1950-L1965) and [state layout](https://github.com/bitminetech/asm-libp2p/blob/45ea263e3e3138801e6c75a275e3a27f0bd469eb/include/state.inc) define the stored flags and their lookup. The [reference](../../lean/Reference/WantsPartial.lean) yields 1 when the extension is enabled, the peer negotiated it, the peer's subscription requests partial messages, and the topic supports sending them. Otherwise it yields 0.

The two eight-byte query indices and the state are read-only. The topic index is always in bounds. The peer index is in bounds when the extension is enabled. The function writes one eight-byte Boolean to the disjoint output and returns status zero. The [PartialFlags model](partial-flags.md) and [TopicAt model](topic-at.md) specify the nested queries.
