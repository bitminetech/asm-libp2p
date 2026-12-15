# Low-s normalization

The [scalar requirements](../reference/noise.md#function-libp2p_low_s) cover one in-place normalization of a public signature. The implementation and proofs adapt the [asm-quic routine](https://github.com/bitminetech/asm-quic/tree/4867d11d8dc5204e140325bfa05747e41cba87b1) under the shared MIT license. The status code and RISC-V constant placement are specific to this library.

The [EthLib lock](../../verification/low-s/lean/Imports/ethlib.lock.json) pins the ECDSA module and its dependencies. ByteOrder is shared with the [DER reference](../../verification/der-int/lean/Imports/ethlib.lock.json). The Montgomery module uses proof-script changes for Lean 4.29.1. The lock records both hashes. The scalar definitions and low-s predicate are unchanged.

## Assumptions

- The caller owns 32 aligned bytes exclusively for the call. The [entry conditions](../../lean/Requirements/LowSBaseline.lean) require valid stack and return addresses, no alias with code or constants and stable readable and writable mappings. Concurrent users respect those permissions and physical separation.
- The [artifact checker](../../verification/low-s/check-linked.py) checks the reviewed instruction bytes, direct call and vector entry. The RISC-V image includes the half order and order at byte offsets 196 and 228. The loader preserves the image and call displacement under a common slide.
- Input signature bytes, addresses and control flow are public. Timing assumes instruction charges determined by the modeled trace. The function is unsuitable for secret signing scalars.
- The trusted tooling includes Lean, the pinned ISA semantics, the loader and the symbol, map, disassembly and byte comparison tools.
