# Incremental multistream reader

## Scope

The [pinned connection requirements](https://github.com/bitminetech/asm-libp2p/blob/70116d7bc4b38367c1f073dfd478154e0777d0c9/docs/reference/connections.md#function-libp2p_ms_take) define the message boundary and outcomes. The [buffer interface](../reference/connections.md#function-libp2p_ms_take) carries the count and outcome in the transfer record. All three callers pass the aligned base and a byte offset.

The [reference](../../lean/Reference/MsTake.lean) decodes the accumulated buffer with the [varint adapter](varint-get.md) for EthLib commit `1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The [shared proof](../../lean/Proofs/MsTakeReference.lean) derives a bounded execution path from that decoder. The machine proofs follow the path, including the tenth-byte cases and the final newline check, and account for every store.

## Assumptions

- The record, transfer and input spans are mapped, aligned and separate. The caller holds exclusive access to writable memory through return. The reader retains no pointers and uses no shared resources.
- Code and return addresses are executable. RISC-V uses ordinary user RAM with the stated translation and instruction profile.
- Buffer addresses, input bytes, prior held bytes, lengths and capacities are public. The path fixes the fetch and data addresses. The timing claim concerns the modeled instructions and public trace.
- The trusted base includes the Lean kernel, pinned instruction semantics and decoders, loader, binary tooling and vector harness.

## Checks

- The [linked checker](../../verification/ms-take/check-linked.py) compares the full leaf image in the vector and production binaries. It checks the frames, setup instructions, encoded call targets and continuations in `conn_process`, `conn_plain` and `stream_data`.
- The [assembly vectors](../../verification/ms-take/vectors.c) and [Lean vectors](../../verification/ms-take/ReferenceVectors.lean) cover 416 cases across both capacities and all eight source offsets. Cases include partial and empty input, trailing bytes, overlong prefixes, exact capacity, overflow and invalid final bytes.
