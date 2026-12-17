# Stream release

## Scope

- The [pinned stream requirements](https://github.com/bitminetech/asm-libp2p/blob/c55f1386be7f5692bf70d4bde262de2479d0e821/docs/reference/streams.md#function-libp2p_stream_free) define the operation.
- The [reference](../../lean/Reference/StreamFree.lean) composes queue reset and heap release with retirement and list repairs.
- The [three equal claims](../reference/streams.md#function-libp2p_stream_free) cover the core ABI.

## Assumptions

- The caller supplies the [pre-release snapshot](../../lean/Requirements/StreamFree.lean) and preserves exclusive ownership. Each release meets the entry conditions of the corresponding heap operation.
- The environment supplies mapped code and buffers, an aligned private stack and a valid return. RISC-V uses ordinary mapped user RAM.
- The loader preserves the linked instructions and call destinations. The Lean kernel, pinned ISA semantics and decoders, binary tools and test harness are trusted.
- Public control flow includes queue length, heap coalescing, list geometry, peer presence and reference matches.

## Checks

- The [reference lemmas](../../lean/Proofs/StreamFreeReference.lean) support the three ISA proofs.
- The [linked-image check](../../verification/stream-free/check-linked.py) checks the release, reset and heap routines and the three direct snapshot adapters and the forwarding call from StreamKill in the production and test executables.
- The [assembly cases](../../verification/stream-free/vectors.c) and [Lean cases](../../verification/stream-free/ReferenceVectors.lean) cover four list positions, five queue depths, four allocation combinations, eight kind and peer combinations and sixteen reference patterns.
