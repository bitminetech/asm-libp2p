# Noise transcript hashing

## Source

The [MixHash contract](../reference/noise.md#function-libp2p_ns_mixhash) uses the [pinned EthLib Noise implementation](../../verification/noise-nonce/lean/Imports/NOISE-PIN.md). The [Lean reference](../../lean/Reference/NsMixHash.lean) calls `mixHash`. Its [conformance proof](../../lean/Proofs/NsMixHashReference.lean) connects the result to the EthLib FIPS digest. The [SHA-256 import](../../verification/sha256/PROVENANCE.md) supplies the callee proofs.

## Assumptions

The [ARM64](../../lean/Models/NsMixHashARM64Entry.lean), [x86-64](../../lean/Models/NsMixHashX86_64Entry.lean) and [RISC-V](../../lean/Models/NsMixHashRISCV64Entry.lean) entries require the aligned, independent state and stack extents in the contract. The caller prepares a valid list header and supplies exclusive access until return. It must exclude concurrent aliases, callbacks and pending I/O. Independent calls may share immutable code and constants. Callers must establish these conditions in their own proofs.

The models assume ordinary RAM, stable code, no interposition and direct calls to the checked SHA-256 code. ARM64 uses the pinned instruction and permission model. The x86-64 model assumes canonical addresses and the core System V convention. RISC-V uses the pinned scalar Sail board and compressed instructions. The [artifact checker](../../verification/ns-mixhash/check-linked.py) compares the whole wrapper and callee, including constants, at their linked addresses. It checks eight production call sites and the vector entry separately.

The public observations include pointer placement, code, return address, fragment length and status. The hash and payload bytes can vary independently of these observations. Callers protect the transcript, stack and volatile registers after return. Timing claims use the models' scalar instruction assumptions and exclude speculative execution and physical side channels.

## Bounds and call composition

Four eight-byte stores replace the prefix. The proofs preserve the header, payload and unused capacity and reconstruct the hash input before the call. The SHA-256 entry accepts every permitted length. Let `n` be the fragment length plus 32.

| ISA | Wrapper instructions | SHA-256 instruction bound | Total stack in bytes |
|---|---:|---|---:|
| ARM64 | 9 | `512 + 4000 * ((n + 8) / 64 + 1)` with integer division | 432 |
| x86-64 | 12 | `Crypto.X86_64.callSteps n` | 528 |
| RISC-V | 14 | `Crypto.RISCV64.callSteps n` | 496 |

The [Lean vectors](../../verification/ns-mixhash/ReferenceVectors.lean) check 1,040 inputs including every single-bit change in a 64-byte message, fragment lengths 0 through 256, block boundaries and the maximum length. The [assembly harness](../../verification/ns-mixhash/vectors.c) checks both buffer orders and compares all bytes outside the hash with the expected prefix, header, payload, unused room and guards.
