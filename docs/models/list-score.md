# Heartbeat list score lookup

The internal lookup returns the exact eight-byte heartbeat score of the peer named by the selected packed list entry.

## Source

- [Pinned peer layout at 5101e9f](https://github.com/bitminetech/asm-libp2p/blob/5101e9fe51b07d4fb7995ad6cc3147d61a796714/include/state.inc) and [original ARM64 heartbeat lookup](https://github.com/bitminetech/asm-libp2p/blob/5101e9fe51b07d4fb7995ad6cc3147d61a796714/asm/core/arm64/heartbeat.s).
- [Independent Lean reference](../../lean/Reference/ListScore.lean) selects the peer index and looks up its 64-bit score word. It preserves all score encodings, including signed zero, infinities and NaN payloads.
- Used by the three `libp2p_list_score` call sites in the insertion sort and opportunistic grafting median lookup.

## Assumptions

- The caller owns the initialized list region of heartbeat scratch. The candidate scan includes a peer index at most once and only from the existing peer table. Sorting and shifting preserve the validity of the indices in the initialized region. The insertion sort uses its bounded traversal index or the guarded predecessor of the insertion index. The median call follows a count check and uses the count divided by two.
- The portable state has a peer table offset at byte 1328, at most 65,535 slots, 184 bytes per slot and a score word at byte 160 of the selected slot. The list is bounded by 65,536 entries. The entry requirements use independently established storage extents and a separate aligned eight-byte result. Insertion sort keeps the first score in a distinct word while the inner call writes the comparison score.
- List indices and selected addresses are public, and only the selected score word is disclosed through the result. The proof covers the leaf's architectural fetch and data-access traces and arbitrary finite batches of disjoint peer writes between instructions. Platform timing follows the stated ISA abstractions, and ordinary user memory and code loading are trusted at each target profile.
- The link verifier trusts the pinned toolchain and the target's loader to execute the checked bytes. It checks each exact leaf, the resolved caller edges, stack slots, parameter setup and comparison instructions. Native target jobs run each checked ordinary runner and the direct score-bit vectors.

| ISA | Expected statement | Checked theorem |
|---|---|---|
| ARM64 | [ARM64 requirements](../../lean/Requirements/ListScoreARM64Equal.lean) | [Libp2p.ListScore.ARM64.equal](../../lean/Proofs/ListScoreARM64Equal.lean) |
| x86-64 | [x86-64 requirements](../../lean/Requirements/ListScoreX86_64Equal.lean) | [Libp2p.ListScore.X86_64.equal](../../lean/Proofs/ListScoreX86_64Equal.lean) |
| RV64 | [RV64 requirements](../../lean/Requirements/ListScoreRISCV64Equal.lean) | [Libp2p.ListScore.RISCV64.equal](../../lean/Proofs/ListScoreRISCV64Equal.lean) |

The [pinned verifier](../../verification/list-score/check.py) builds the reviewed closure before admitting the candidate proof providers and replays the three theorems in a fresh kernel.
