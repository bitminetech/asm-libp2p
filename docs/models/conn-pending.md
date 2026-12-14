# Connection drain readiness

## Source

- The [readiness check requirements](../reference/muxers.md#function-libp2p_conn_pending) define the ordered stream chain and the public fields.
- The [ARM64](../../lean/Models/ConnPendingARM64.lean), [x86-64](../../lean/Models/ConnPendingX86_64.lean) and [RV64](../../lean/Models/ConnPendingRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/conn-pending/check-linked.py) compares the reviewed images to linked code and checks the drain frame, argument setup, direct call and consumption of the result.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller establishes the chain invariant and keeps its input fields readable throughout the readiness check. The caller controls invocation timing and disclosure of the result.
- RV64 runs in user mode with the M and compressed extensions, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The listed scalar operations, including multiplication, are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
