# Oldest message-cache entry

The insertion head points to the next row to write. In a cache with at least one occupied row, the oldest row is `(head + capacity - used) % capacity`. Its byte offset from State is the entries offset plus the row multiplied by the configured stride. The empty cache returns two zero words. The reference checks the row and the whole selected entry against the initialized layout, including the boundary with the cache index. [Pinned cache fields](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/include/state.inc) · [Pinned cache layout and bounds](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/asm/core/arm64/node.s) · [Pinned insertion and eviction requirements](https://github.com/bitminetech/asm-libp2p/blob/f07c7abda5ecada758f18c98cc490d2a9115ecc6/docs/reference/gossipsub.md) · [Portable reference](../../lean/Reference/McTail.lean)

With head below capacity and occupancy at most capacity, the head minus occupancy is between negative capacity and capacity minus one. The reviewed leaf uses one masked addition of capacity to wrap the index, then masks both result words to zero when the cache is empty. The drop caller consumes both words, frees the message data and deletes the saved row from the index. The shift caller uses the offset to check expiry before calling drop.

| ISA | Independent requirements | Checked theorem |
|---|---|---|
| ARM64 | [Requirements](../../lean/Requirements/McTailARM64Equal.lean) | [Libp2p.McTail.ARM64.equal](../../lean/Proofs/McTailARM64Equal.lean) |
| x86-64 | [Requirements](../../lean/Requirements/McTailX86_64Equal.lean) | [Libp2p.McTail.X86_64.equal](../../lean/Proofs/McTailX86_64Equal.lean) |
| RV64 | [Requirements](../../lean/Requirements/McTailRISCV64Equal.lean) | [Libp2p.McTail.RISCV64.equal](../../lean/Proofs/McTailRISCV64Equal.lean) |

The theorem covers the fetched instruction image, exact observations, and arbitrary finite batches of disjoint peer writes between instructions. The independent verifier checks imports and allowed axioms, then replays the theorems in a fresh kernel. The linked verifier checks both production callers and their result slots, and binds the vector entry to the reviewed leaf. The vectors exercise empty, partial, full and wrapped rings, boundary strides and capacity, index removal, and expiry. [Proof verifier](../../verification/mc-tail/check.py) · [Linked image verifier](../../verification/mc-tail/check-linked.py)
