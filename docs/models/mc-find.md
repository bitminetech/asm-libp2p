# Message cache lookup

The [cache layout](mc-args.md) accounts for two bits per peer rounded up to whole words after the 80-byte fixed prefix. The caller stages the layout, hash home, ID length and ID bytes in an aligned 80-byte request. Callers reject IDs longer than 32 bytes before lookup. The [reference](../../lean/Reference/McFind.lean) searches the occupied prefix with list search. The proof relates this search to the index result and proves the returned offset is aligned, nonzero and covers a complete in-bounds record on a hit.

The caller owns a readable and writable eight-byte result throughout the execution, including the intermediate entry number. It also supplies a private stack with space for 32 bytes of saves and nested returns, plus the incoming x86-64 return word. These regions can retain public data and addresses. Shared mutable access is serialized. Each proof checks the exact memory footprint, full call trace, unique final state and preservation of the ABI. The [independent checker](../../verification/mc-find/check.py) loads the pinned requirements before the candidate proofs and audits the theorem types, axioms and fresh kernel replay.

## Source

- The [lookup requirements](../reference/gossipsub.md#function-libp2p_mc_find) specify the index layout, exact matching and miss value.

- The [ARM64](../../lean/Models/McFindARM64.lean), [x86-64](../../lean/Models/McFindX86_64.lean) and [RV64](../../lean/Models/McFindRISCV64.lean) programs model the wrapper through its return, with the full [index lookup](idx-find.md) execution at the nested call boundary.
- The [artifact checker](../../verification/mc-find/check-linked.py) compares the reviewed images to linked code and checks the index call, offset conversion and preparation in the IWANT handler.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller supplies stable key and table data and owns the result exclusively. The address trace may reveal the public table layout, probed slot values, occupancy, lengths, first unequal byte and position of the first match or exhaustion. The caller controls disclosure of timing and results.
- RV64 runs in user mode with the compressed and multiplication extensions, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The modeled scalar operations, including multiplication, are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
