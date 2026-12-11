# Noise nonce

The model covers the leaf that encodes an eight-byte little-endian Noise counter into a 16-byte output slot.

## Source

- Reference uses EthLib's `cipherNonce` at the vendored source revision recorded in the [EthLib digest manifest](../../verification/noise-nonce/lean/Imports/NOISE-PIN.md). The [Lean adapter](../../lean/Reference/NoiseNonce.lean) adds four zero padding bytes and zero status.
- Machine models cover [ARM64](../../lean/Models/NoiseNonceARM64.lean), [x86-64](../../lean/Models/NoiseNonceX86_64.lean), and [RV64](../../lean/Models/NoiseNonceRISCV64.lean). The independent expected revision in each receipt pins these models and all requirements.
- Used by the [Nonce function](../reference/noise.md#function-libp2p_ns_nonce) and the [independent verifier](../../verification/noise-nonce/check.py).

## Assumptions

- Callers provide aligned, disjoint readable input and writable output spans, a valid return address and ABI stack. The loader provides the executable image. RV64 uses the pinned Linux user-mode RAM profile.
- The instruction model covers first return, exact bytes and status, memory and ABI preservation, public traces and disjoint finite interleavings. Timing concerns the architectural profile and public trace. The caller supplies its invocation and output-disclosure policy.
- Lean and its allowed axioms, pinned ISA models, the assembler and linker, and LLVM symbol and linked byte extraction are trusted. The verifier compiles this EthLib revision in its own Lean module overlay. The shared project keeps the distinct EthLib sources used by other functions.
- CI generates each ISA's proof tick when all its supported OS targets have the exact successful receipt, the reported hashes match the downloaded runners, and the receipt carries the selected candidate and independent expected revisions.
