# IWANT promise cleanup

## Source

- The [promise requirements](../reference/gossipsub.md#function-libp2p_promise_keep) specify the fixed table, ID comparison and retirement rule.

- The [ARM64](../../lean/Models/PromiseKeepARM64.lean), [x86-64](../../lean/Models/PromiseKeepX86_64.lean) and [RV64](../../lean/Models/PromiseKeepRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/promise-keep/check-linked.py) compares the reviewed images to linked code and checks the message ID caller frame, argument setup, direct call and following instructions.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller supplies the message ID buffer, owns the table exclusively and keeps the input stable. The address trace may reveal occupancy, message length, length agreement and whole-ID equality for each compared record. The caller controls disclosure of timing and results.
- RV64 runs in user mode with the compressed extension, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The listed scalar operations are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
