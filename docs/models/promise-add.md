# IWANT promise insertion

## Source

- The [promise requirements](../reference/gossipsub.md#function-libp2p_promise_add) specify the fixed table, selection order and deadline.

- The [ARM64](../../lean/Models/PromiseAddARM64.lean), [x86-64](../../lean/Models/PromiseAddX86_64.lean) and [RV64](../../lean/Models/PromiseAddRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/promise-add/check-linked.py) compares the reviewed images to linked code and checks the IHAVE caller frame, request setup, direct call and following instructions.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller supplies a complete request, owns the table exclusively and keeps the input stable. The address trace may reveal which rows are occupied. The caller controls disclosure of timing and results.
- RV64 runs in user mode with the compressed extension, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The listed scalar operations are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
