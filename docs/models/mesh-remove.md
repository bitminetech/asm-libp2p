# Removing a mesh member

## Source

The [repository rule for removal](https://github.com/bitminetech/asm-libp2p/blob/1b99172d519e2f970816150f92c6e78cf9d66b24/docs/reference/gossipsub.md#function-libp2p_mesh_remove) requires scoring before the membership change. The [Lean reference](../../lean/Reference/MeshRemove.lean) calls the [mesh failure model](score-mesh-leave.md), clears bit 1 of the cell flags and subtracts one from the topic count.

## Assumptions

The [caller](../reference/gossipsub.md#function-libp2p_mesh_remove) selects a member with a positive mesh count. It provides exclusive access to the cell and topic, stable time and configuration words, aligned disjoint buffers, private stack storage and a valid return site. The loader supplies the checked code and its relative call targets. The wrapper establishes the scoring arguments, stack, saved return address and live inputs. On RISC-V the environment supplies the remaining memory translation, access and CPU profile conditions for the nested score call and its square.

The placement, addresses, count and departure fields are public. The timing claim assumes fixed cost for the modeled instructions at a fixed architectural trace and excludes speculative and physical leakage. The proof includes restoration of the saved registers and return path, preservation outside the write footprint and the scoring exception flags.

The [checker](../../verification/mesh-remove/check-linked.py) verifies six incoming calls in the production executable. It compares the wrapper and scoring images in the production and test binaries and resolves the RISC-V square to the checked Decay image. The [assembly tests](../../verification/mesh-remove/vectors.c) compare the complete buffers, guards, status and flags on 146,663 cases per ISA. The [Lean vectors](../../verification/mesh-remove/ReferenceVectors.lean) check membership and count on each case and the ordered failure-counter digest per profile.
