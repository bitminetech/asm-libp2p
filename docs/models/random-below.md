# Bounded DRBG draw

## Source

The [node contract](../reference/node.md#function-libp2p_random_below) specifies one generator step followed by a remainder. The [Lean reference](../../lean/Reference/RandomBelow.lean) reads the low word in little-endian order from the [EthLib SHA-256 block](random.md). The reference covers every positive u64 bound. It makes no uniformity or unpredictability claim.

## Assumptions

The caller establishes the [ARM64](../../lean/Models/RandomBelowARM64Entry.lean), [x86-64](../../lean/Models/RandomBelowX86_64Entry.lean) or [RISC-V](../../lean/Models/RandomBelowRISCV64Entry.lean) entry conditions. These include a valid return address, a positive bound, ordinary memory, 8-byte-aligned state buffers and private stack storage. No alias, other thread or callback may interfere. The stack may initially contain arbitrary bytes. The caller keeps temporary data private, prevents generator reuse and controls when a draw is requested and which use of the result is disclosed.

The bound, key, counter, block and returned index may all be secret. Buffer addresses, code placement, return site, fixed sizes and status are public. The trace covers the scalar instruction paths and data addresses through the generator and SHA-256. The timing model assumes fixed timing for the scalar register operations including shifts by constants and conditional selection. It excludes speculative and physical leakage. The function performs no allocation or OS operation.

## Bounds and call composition

The wrapper saves the selection pointer before drawing a full block into 32 private stack bytes. It reads the low word, then performs exactly 64 iterations. Each shifts in one bit and conditionally subtracts the bound. The [arithmetic proof](../../lean/Proofs/RandomBelowNumber.lean) bounds the intermediate remainder by the processed prefix and establishes equivalence to unsigned remainder. The only loop branch uses the public iteration counter.

| ISA | Wrapper instructions including all rounds | Own stack in bytes | Stack including the generator in bytes |
|---|---:|---:|---:|
| ARM64 | 527 | 64 | 560 |
| x86-64 | 652 | 48 | 640 |
| RISC-V | 654 | 48 | 608 |

Add the [generator instruction bound](random.md#bounds-and-call-composition) once. The x86-64 stack totals include each return address. The entry stack pointer has 632 bytes available below it and eight bytes at it. ARM64 uses imported memory and execution. The x86-64 scalar System V model requires canonical addresses. RISC-V uses the Sail scalar board with ordinary RAM and compressed instructions.

The loader must preserve the checked placement without veneers or interposition. The [artifact checker](../../verification/random-below/check-linked.py) uses link maps, symbol tables, disassembly and text extraction to bind the three caller sites, the full wrapper, the generator, both direct calls and the complete SHA-256 instructions and constants. Each caller must separately establish the entry conditions.

The [Lean vectors](../../verification/random-below/ReferenceVectors.lean) check 580 generator states with 16 bounds each, including the unsigned endpoints and values around 2⁶³. The [assembly harness](../../verification/random-below/vectors.c) checks both buffer orders, status, the full state and adjacent guard bytes.
