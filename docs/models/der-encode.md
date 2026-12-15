# DER signature encoding

## Source

The [requirements](../reference/peer-ids.md#function-libp2p_der_encode) specify the signature buffer layout. The [reference](../../lean/Reference/DerEncode.lean) uses the unmodified [EthLib modules](../../verification/der-int/lean/Imports/ethlib.lock.json) shared with the [integer encoder](der-int.md).

The local assembly and proof development adapt [asm-quic's signature writer](https://github.com/bitminetech/asm-quic/tree/4867d11d8dc5204e140325bfa05747e41cba87b1) under the shared MIT license. The [local obligations](../../lean/Requirements/DerEncodeBaseline.lean) include the entry conditions for both calls. The [ARM64](../../lean/Models/DerEncodeARM64.lean), [x86-64](../../lean/Models/DerEncodeX86_64.lean) and [RISC-V](../../lean/Models/DerEncodeRISCV64.lean) execution proofs use the corresponding integer encoder theorem. The [artifact checker](../../verification/der-encode/check-linked.py) compares both images, both nested call targets, the signing call site and the vector trampoline.

## Assumptions

- The loader preserves the two checked code images and [relative placements](../../lean/Requirements/DerEncodeLinked.lean) with one slide. The caller establishes the core ABI, accessible stack space, a valid return address and stable executable mappings.
- The caller keeps the source stable, owns the outputs and private stack exclusively and prevents physical aliases with other live regions. Concurrent callers must respect this ownership. All translation and memory permissions remain stable across both calls.
- The [integer encoder assumptions](der-int.md) apply at both call sites. On RISC-V, the linked images include the two bytes immediately after each final return for word fetches.
- Addresses, the two zero-prefix lengths and the sign-padding choices are public. Instructions are assumed to have no further data-dependent timing. The caller controls timing and disclosure of the output.
- The trust inventory includes Lean, the pinned ISA semantics, link maps, LLVM symbol and disassembly tools and byte comparison scripts.
