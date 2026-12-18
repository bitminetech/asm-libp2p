# DRBG block generation

## Source

The [node contract](../reference/node.md#function-libp2p_random) fixes the key and counter order. The [Lean reference](../../lean/Reference/RandomBlock.lean) hashes the entry bytes with EthLib. The [reference proof](../../lean/Proofs/RandomBlockReference.lean) relates the block and status to the EthLib FIPS specification and the [pinned SHA-256 callee](../../verification/sha256/PROVENANCE.md).

## Assumptions

The [ARM64](../../lean/Models/RandomBlockARM64Entry.lean), [x86-64](../../lean/Models/RandomBlockX86_64Entry.lean) and [RISC-V](../../lean/Models/RandomBlockRISCV64Entry.lean) entries specify buffer extents, permissions, alignment, stack and code placement. The caller prevents interference through aliases, callbacks or other threads. All key and counter patterns are covered, including wraparound. Avoiding generator reuse is the caller’s responsibility. Initialization, step and Noise pass a full block destination. Random-below reserves a full block and reads its first eight bytes. Each caller proof must establish the entry obligations.

The key, counter, block and stack contents are secret. Public observations include code placement, buffer addresses, fixed sizes, return site and status. The instruction and address traces assume scalar execution under the pinned models. Speculation, physical leakage and unpredictability of generator output are outside this result.

The loader preserves the relative placement of the checked code without interposition or veneers. The [artifact checker](../../verification/random/check-linked.py) compares the linked wrapper, call sites, SHA-256 instructions and constants using maps, symbol tools and disassembly. The models use ARM64 imported memory and execution, x86-64 scalar System V with canonical addresses and region permissions, and the RISC-V Sail scalar board with ordinary RAM and compressed instructions. Each target uses its ISA’s core convention.

## Bounds and call composition

The wrapper copies all 40 entry bytes into a private ByteList with size 64, offset 24 and count 40. It advances the counter before calling SHA-256. The proof establishes the callee’s preconditions, follows the direct call and proves the updated counter survives the call. The block and counter are the only changes outside the stack. No allocation or caller scratch is needed.

| ISA | Wrapper instructions | SHA-256 instruction bound | Total stack in bytes |
|---|---:|---|---:|
| ARM64 | 21 | 4,512 | 496 |
| x86-64 | 20 | `Crypto.X86_64.callSteps 40` | 592 |
| RISC-V | 25 | `Crypto.RISCV64.callSteps 40` | 560 |

The [Lean vectors](../../verification/random/ReferenceVectors.lean) check 580 inputs against shared digests. The [native harness](../../verification/random/vectors.c) tests both buffer orders and checks status, complete output, key preservation, counter update and surrounding bytes.
