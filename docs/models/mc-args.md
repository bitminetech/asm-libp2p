# Message-cache metadata lookup

Initialized node state contains a message-entry part followed by a hash index with two 4-byte slots per entry. Message-cache capacity is 1 through 1,048,576. Each entry starts with 80 fixed bytes and reserves two bits per configured peer, rounded up to whole 64-bit words. For 1 through 65,535 peers the resulting stride is 88 through 16,464 bytes and is always a multiple of eight. The model checks that both parts fit within the state extent. [Pinned cache fields](https://github.com/bitminetech/asm-libp2p/blob/3412b500ae51391be26eda1007011a8f7c33903a/include/state.inc) · [Pinned bounds and layout arithmetic](https://github.com/bitminetech/asm-libp2p/blob/3412b500ae51391be26eda1007011a8f7c33903a/asm/core/arm64/node.s)

The reference returns the index offset, slot count, entries offset and stored stride into four distinct aligned words. The IWANT handler uses those words as the start of its request to `libp2p_mc_find` and appends the home slot, ID length and ID bytes. Tail deletion reconstructs the native addresses and forwards the saved tail index. The insertion caller uses entries and stride to find the insertion row. The gossip caller uses those fields to scan the bounded entries and retains its original window filtering and collection state. [Portable reference](../../lean/Reference/McArgs.lean)

| ISA | Independent requirements | Checked theorem |
|---|---|---|
| ARM64 | [Requirements](../../lean/Requirements/McArgsARM64Equal.lean) | [Libp2p.McArgs.ARM64.equal](../../lean/Proofs/McArgsARM64Equal.lean) |
| x86-64 | [Requirements](../../lean/Requirements/McArgsX86_64Equal.lean) | [Libp2p.McArgs.X86_64.equal](../../lean/Proofs/McArgsX86_64Equal.lean) |
| RV64 | [Requirements](../../lean/Requirements/McArgsRISCV64Equal.lean) | [Libp2p.McArgs.RISCV64.equal](../../lean/Proofs/McArgsRISCV64Equal.lean) |

The proofs bind architectural fetch and data accesses to the reviewed image and quantify over arbitrary finite batches of disjoint peer writes between instructions. The independent verifier audits the expected imports, checks the three axiom sets, and replays each theorem in a fresh kernel. The linked verifier checks the production leaf and all four callers and binds the direct vector runner to the same leaf. Direct vectors exercise aligned nonadjacent outputs, stride boundaries, insertion and wraparound eviction, lookup hits and misses, and gossip window collection. [Proof verifier](../../verification/mc-args/check.py) · [Linked image verifier](../../verification/mc-args/check-linked.py)
