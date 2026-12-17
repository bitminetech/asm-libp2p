# QUIC stream reset

## Scope

- The [pinned handler requirements](https://github.com/bitminetech/asm-libp2p/blob/4d2c1654bab3fd6c40d04320b3a2e36556a92671/docs/reference/quic.md#function-libp2p_q_reset) specify peer reset handling. The new core interface takes a bounded snapshot of the lookup and release data.
- The [reference lemmas](../../lean/Proofs/QuicStreamResetReference.lean) prove that the four checks select exactly the nonzero QUIC lookups and that the writes agree with the fixed-size QUIC reset event. The matched execution composes the [stream termination proof](stream-kill.md).

## Assumptions

- The dispatcher is responsible for [snapshot provenance](../../lean/Requirements/QuicStreamReset.lean). The handler reads the slot index only for an in-range key, the live field only for an in-range index and the id only for a live row. A matching request satisfies the callee boundary after the optional QUIC event write.
- The environment provides mapped, disjoint buffers, private stack space, executable code and a valid return. The QUIC event region follows the heap and map. RISC-V uses ordinary user RAM with the specified address translation.
- The lookup decisions, event and action capacities, buffer addresses, stack position and termination path are public. The caller holds exclusive access and controls publication.
- The trusted base includes the kernel, pinned ISA semantics and decoders, loader, binary tooling and vector harness.

## Checks

- The [linked checker](../../verification/q-reset/check-linked.py) binds the dispatcher setup and continuation and the complete reset, termination, release, stream reset and heap release images. It verifies encoded calls in both executable sets.
- [Assembly vectors](../../verification/q-reset/vectors.c) and [Lean vectors](../../verification/q-reset/ReferenceVectors.lean) cover 15,360 combinations including stale generations, dead and missing rows, event capacities of 0, 31, 32 and 64 bytes, partial action space and live allocations.
