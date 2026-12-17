# Stream termination

## Scope

- The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/3acb4d4246845ac9e200d54c2d984df75b503dfb/docs/reference/streams.md#function-libp2p_stream_kill) cover resets, failed opens and release.
- The [reference](../../lean/Reference/StreamKill.lean) selects one notice, checks its available space and appends it before [releasing the stream](../../lean/Reference/StreamFree.lean).
- The [three equal claims](../reference/streams.md#function-libp2p_stream_kill) bind the implementation to the core ABI.

## Assumptions

- The caller supplies the [request and action list](../../lean/Requirements/StreamKill.lean) and satisfies the stream release preconditions. The list remains private. The caller owns publication.
- The environment supplies aligned private stack storage, mapped buffers and code and a legal return. RISC-V uses ordinary mapped user RAM.
- The loader preserves all checked instructions and call destinations. The Lean kernel, pinned ISA semantics and decoders, binary tools and vector harness are trusted.
- The trace accounts for stream kind, target, flags, action capacity, buffer and stack addresses and the public release path.

## Checks

- The [reference lemmas](../../lean/Proofs/StreamKillReference.lean) relate the unsigned capacity checks to the remaining byte count.
- The [linked checker](../../verification/stream-kill/check-linked.py) binds the three caller adapters and the termination, release, reset and heap images in the production and vector executables.
- The [assembly](../../verification/stream-kill/vectors.c) and [Lean](../../verification/stream-kill/ReferenceVectors.lean) cases exercise all combinations of local, reported and FIN flags, application and other targets, six capacities including exact fits and one-byte shortages, two initial action counts and five queue lengths.
