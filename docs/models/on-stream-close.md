# Application stream close

## Source

- The [close requirements](../reference/muxers.md#function-libp2p_on_stream_close) define the stream table and the public fields.
- The [ARM64](../../lean/Models/OnStreamCloseARM64.lean), [x86-64](../../lean/Models/OnStreamCloseX86_64.lean) and [RV64](../../lean/Models/OnStreamCloseRISCV64.lean) programs model the entire leaf through its return.
- The [artifact checker](../../verification/on-stream-close/check-linked.py) compares the reviewed images to linked code and checks the event dispatcher, argument setup, direct call and return path.

## Assumptions

- The loader preserves the checked bytes and relative branch targets at the modeled executable base. The core ABI and a valid return address apply on every target.
- Input and output addresses refer to ordinary mapped memory with stable translation and permissions. The caller establishes the stream geometry and exclusive state ownership and keeps the event readable and stable. The caller controls invocation timing and disclosure of the flags. The RV64 model names the flags address internally for an in-range handle and uses the writable state base for a miss outside the table. Neither address is an extra argument.
- RV64 runs in user mode with the M and compressed extensions, landing pads disabled and the modeled fetch granules readable. The profile covers up to two bytes beyond the last compressed instruction for a word fetch.
- Peer writes obey the disjointness conditions in the corresponding entry and schedule models.
- Timing covers architectural operations and addresses. The listed scalar operations, including multiplication, are assumed to have operand-independent latency on the selected CPU.
- Trust includes the pinned ISA semantics, Lean kernel, LLVM symbol and disassembly tools, link maps and the byte extraction and comparison scripts. Caller obligations beyond the checked call sequences belong to the caller proofs.
