# Seen-message deliverer membership

The internal requirements come from [the pinned repository's deliverer scan and validation caller](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/asm/core/arm64/gossip_in.s#L1804-L1858), [its duplicate-scoring caller](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/asm/core/arm64/score.s#L308-L326), and [its cache layout](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/include/state.inc#L313-L322). The cache records a count and reserves room for twelve little-endian unsigned 16-bit peer slots.

The [pinned GossipSub specification](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md) defines duplicate delivery scoring. The [pinned leanp2p GossipSub package](https://github.com/etheorem/leanp2p/tree/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub) supplies protocol context. The repository defines the bounded peer-slot representation and the membership query used by its local callers.

The two read arguments are a 16-byte query and a 24-byte table. The query contains the whole 64-bit peer slot and an active count from zero through twelve. A missing seen entry maps to an empty prefix. The validation caller supplies a disjoint aligned frame region for the unused entries in that case. Duplicate scoring borrows the present entry's array and still reads and checks its count before appending.

The query, count and peer slots in the counted prefix are public inputs to the cache lookup. Execution stops at the first match. The sole result is a 64-bit membership word and the status is zero.
