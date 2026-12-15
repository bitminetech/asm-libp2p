# Seen-cache metadata lookup

The initialized state contains a region of 96-byte seen entries immediately followed by twice as many 4-byte index slots. Capacity is between 1 and 16,777,216. The caller establishes the complete state extent independently of the size stored in its header. Each of the four output words is aligned and writable. The output words are disjoint from one another and from the state, code, and callee stack. [Pinned cache layout](https://github.com/bitminetech/asm-libp2p/blob/e8f7c9d4e8f257b7967ed0b34cf3f848180bf584/include/state.inc) · [Pinned input bounds and layout arithmetic](https://github.com/bitminetech/asm-libp2p/blob/e8f7c9d4e8f257b7967ed0b34cf3f848180bf584/asm/core/arm64/node.s)

The portable reference gives the index offset, slot count, entries offset, and stride. Each caller of `libp2p_seen_find` uses those four words as the start of the lookup request. Each caller appends the home slot, length and ID bytes and passes the request with state and a result buffer to `libp2p_seen_find`, which invokes `libp2p_idx_find`. `libp2p_seen_drop_tail` forwards the metadata and the existing wraparound tail index to `libp2p_idx_del`. [Portable reference](../../lean/Reference/SeenArgs.lean)

The proofs bind architectural fetch and data-access observations to the reviewed instruction bytes and cover arbitrary finite batches of disjoint peer writes between instructions. RV64 uses the ordinary Linux user-memory profile with the Sail fetch, decoder, execution, and address translation boundary. Linked checks cover the lookup and eviction paths on all seven targets. Direct vectors exercise nonadjacent outputs, cache-layout boundaries, lookup hits and misses, and wraparound eviction. The ordinary runner is checked and executed on each target.

| ISA | Independent requirements | Checked theorem |
|---|---|---|
| ARM64 | [Requirements](../../lean/Requirements/SeenArgsARM64Equal.lean) | [Libp2p.SeenArgs.ARM64.equal](../../lean/Proofs/SeenArgsARM64Equal.lean) |
| x86-64 | [Requirements](../../lean/Requirements/SeenArgsX86_64Equal.lean) | [Libp2p.SeenArgs.X86_64.equal](../../lean/Proofs/SeenArgsX86_64Equal.lean) |
| RV64 | [Requirements](../../lean/Requirements/SeenArgsRISCV64Equal.lean) | [Libp2p.SeenArgs.RISCV64.equal](../../lean/Proofs/SeenArgsRISCV64Equal.lean) |

The verifier compiles the independently pinned requirements before admitting candidate providers. It audits the three theorem types and their axioms and replays each theorem in a fresh kernel. [Pinned verifier](../../verification/seen-args/check.py)
