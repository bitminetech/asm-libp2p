# DRBG key reseeding

## Source

The [node contract](../reference/node.md#function-libp2p_reseed) specifies the original key followed by the entropy. The [Lean reference](../../lean/Reference/Reseed.lean) hashes these bytes with EthLib. The [reference proof](../../lean/Proofs/ReseedReference.lean) connects the digest to the EthLib FIPS specification and checks the linked function’s status. The [SHA-256 sources and pins](../../verification/sha256/PROVENANCE.md) include the callee proofs and their Lean 4.29.1 dependencies.

## Assumptions

The caller supplies the explicit pointers, buffer permissions, alignment and stack listed in the [ARM64](../../lean/Models/ReseedARM64Entry.lean), [x86-64](../../lean/Models/ReseedX86_64Entry.lean) and [RISC-V](../../lean/Models/ReseedRISCV64Entry.lean) entries. The step function passes the key at state offset 24. Its own entry proof must establish these obligations. The buffers have independent extents. Every key and entropy bit pattern is admitted. Freshness and unpredictability are caller responsibilities.

The caller excludes interference with the stack and key, including through aliases, callbacks and pending I/O. It keeps the input and executable images stable throughout the call. Concurrent calls may share read-only memory and must have separate writable footprints. The core makes no OS calls or callbacks. The caller protects the private stack and volatile registers after return and controls when reseeding occurs. Key material, the entropy, temporary storage and the new key are secret. Public observations include code placement, pointers, the return site, fixed lengths and status zero. The instruction and address traces use the scalar timing assumptions of the pinned models. They do not cover speculative execution, power analysis or physical leakage.

The loader maps the checked images at the recorded relative addresses without interposition or veneers. The trusted [artifact checker](../../verification/reseed/check-linked.py) uses the platform maps, symbol tools and disassembler to compare the wrapper, direct call, full SHA-256 code and constants. It checks the production caller and the vector bridge separately. ARM64 uses the imported instruction and memory model, x86-64 uses the scalar System V model with canonical addresses and the declared region grants, and RISC-V uses the pinned Sail scalar board, ordinary RAM and compressed instructions. The Linux, macOS and Windows core builds use the same ISA-specific calling conventions.

## Bounds and call composition

Each wrapper creates an 88-byte ByteList with size 88, offset 24 and count 64. It writes all eleven words before calling SHA-256. The proofs reconstruct the bytes, establish all callee entry conditions, follow the loaded call and restore the caller’s return state. The implementation requires no heap or caller scratch. No error path follows the key update.

| ISA | Wrapper instructions | SHA-256 instruction bound | Total stack in bytes |
|---|---:|---|---:|
| ARM64 | 21 | 8,512 | 528 |
| x86-64 | 24 | `Crypto.X86_64.callSteps 64` | 608 |
| RISC-V | 29 | `Crypto.RISCV64.callSteps 64` | 576 |

The [Lean vectors](../../verification/reseed/ReferenceVectors.lean) check 772 pairs against a shared digest table, including each single-bit change to the concatenation. The [native harness](../../verification/reseed/vectors.c) runs the pairs in both orders and checks the status, key, input and surrounding bytes.
