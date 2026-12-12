# GossipSub cached-message transmission count

The function checks a peer's cached-message transmission count against the configured retransmission limit and increments the count if another transmission is allowed.

[GossipSub v1.1](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#spam-protection-measures) bounds repeated responses to IWANT from a peer for a cached message. The [pinned leanp2p cache](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Cache.lean) describes the corresponding cache behavior. The packed representation comes from the [original assembly and cache layout](https://github.com/bitminetech/asm-libp2p/blob/eb897527ee86c0a17ab9c3b18b8e2212af28f274/asm/core/arm64/gossip.s#L741-L771).

The call borrows a writable cache entry and reads the peer slot and configured limit from two aligned little-endian u64 words. The entry contains an 80-byte header followed by one word per group of up to 32 peers. The selected word is at offset `80 + 8 * (peer / 32)`. The two-bit count starts at bit `2 * (peer % 32)`. The caller supplies a valid peer slot within the allocated entry. The effective limit is the smaller of the configured value and 3.

When the count is below the effective limit, the function increments the selected count, preserves every neighboring count, and writes 1 to the aligned u64 result. Otherwise it preserves the entry and writes 0. Both outcomes return status zero.
