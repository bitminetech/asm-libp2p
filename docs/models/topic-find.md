# Topic lookup

## Source

- The [lookup requirements](../reference/gossipsub.md#function-libp2p_topic_find) specify the topic layout, exact matching and miss value.

- The [ARM64](../../lean/Models/TopicFindARM64.lean), [x86-64](../../lean/Models/TopicFindX86_64.lean) and [RV64](../../lean/Models/TopicFindRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/topic-find/check-linked.py) compares the reviewed images to linked code and checks argument setup, the call and index conversion at all ten call sites.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller supplies stable key and table data and owns the result exclusively. The address trace may reveal the public table layout, occupancy, lengths, first unequal byte and position of the first match or exhaustion. The caller controls disclosure of timing and results.
- RV64 runs in user mode with the compressed and multiplication extensions, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The modeled scalar operations, including multiplication, are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
