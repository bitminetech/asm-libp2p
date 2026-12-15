# Identity peer ID encoding

## Source

- The [identity requirements](../reference/peer-ids.md#function-libp2p_peer_id) define the counted key slice and the public fields.
- The [ARM64](../../lean/Models/PeerIdARM64.lean), [x86-64](../../lean/Models/PeerIdX86_64.lean) and [RV64](../../lean/Models/PeerIdRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/peer-id/check-linked.py) compares the reviewed images to linked code and checks the initialization and Noise frames, slice setup, direct calls and following instructions.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller provides a validated key of the correct length for its algorithm, keeps the input bytes readable and stable and owns the result exclusively. The caller controls invocation timing and disclosure of the result.
- RV64 runs in user mode with the compressed extension, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The listed scalar operations are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
