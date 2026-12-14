# Negotiation payload comparison

This model checks a negotiation record against the proposed protocol bytes, including the final newline.

## Source

- The [reference](https://github.com/bitminetech/asm-libp2p/blob/376b8c8542f7d50c0e70d426f38744ed1b751ae5/lean/Reference/MsIs.lean) uses [EthLib.Base.readBytes](https://github.com/bitminetech/ethlib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean) and proves that the descriptor sent to [byte comparison](byte-comparison.md) implements the [record contract](../reference/connections.md#function-libp2p_ms_is).
- The [ARM64](https://github.com/bitminetech/asm-libp2p/blob/376b8c8542f7d50c0e70d426f38744ed1b751ae5/lean/Models/MsIsARM64.lean), [x86-64](https://github.com/bitminetech/asm-libp2p/blob/376b8c8542f7d50c0e70d426f38744ed1b751ae5/lean/Models/MsIsX86_64.lean) and [RISC-V](https://github.com/bitminetech/asm-libp2p/blob/376b8c8542f7d50c0e70d426f38744ed1b751ae5/lean/Models/MsIsRISCV64.lean) models specify the wrapper instructions and relative calls.

## Assumptions

- Callers provide the aligned readable inputs, separate output word, private stack, return address and ownership in the entry predicates. The linked check covers the call sites. It assumes callers meet their remaining obligations.
- Lengths, header geometry and addresses are public. The comparison trace is independent of the bytes being compared. Finite peer schedules must preserve protected regions. Timing covers the architectural model and excludes physical side channels.
- The loader must place the checked instructions and both callees at the modeled addresses in ordinary executable memory. The proof relies on the pinned ISA semantics, Lean kernel and reviewed reference. The binary parsers, LLVM tools, link maps and extraction scripts bind the runner and vector images to all three exported instruction sequences.
