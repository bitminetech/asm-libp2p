# Peer release

## Source

- The [release requirements](../reference/connections.md#function-libp2p_peer_release) specify the free state, peer layout and topic row.

- The [ARM64](../../lean/Models/PeerReleaseARM64.lean), [x86-64](../../lean/Models/PeerReleaseX86_64.lean) and [RV64](../../lean/Models/PeerReleaseRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/peer-release/check-linked.py) compares the reviewed images to linked code and checks the eviction, disconnection and timer frames, row and count setup, direct calls and following instructions.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller keeps the word count readable, owns the entire peer and row exclusively and computes the matching row using the validated topic capacity. Only the state field and row need write permission. The slot address, row address and topic capacity are public.
- RV64 runs in user mode with the compressed extension, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The listed scalar operations are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
