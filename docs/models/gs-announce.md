# Announcing subscription changes

The [reference](../../lean/Reference/GSAnnounce.lean) follows the [pinned announcement rule](https://github.com/bitminetech/asm-libp2p/blob/648979dbb5a1cd904c1b2aef1593b4f3c1852f35/docs/reference/gossipsub.md#function-libp2p_gs_announce). It scans the table in order, applying [GsReady](../../lean/Reference/GsReady.lean) to each peer. A ready peer receives one send attempt through [GSSendSub](../../lean/Reference/GSSendSub.lean), which uses EthLib protobuf encoding.

## Assumptions and bounds

The [interface](../reference/gossipsub.md#function-libp2p_gs_announce) and [requirements](../../lean/Requirements/GSAnnounce.lean) specify the request, slot bounds and common topic flags. The caller provides a private stack, exclusive access to mutable state, a readable request, mapped instructions and a valid return site. The layout and memory permissions must hold at each nested call in the state reached by the preceding iterations. RISC-V requires the stated processor profile, ordinary RAM mappings and separation of physical regions.

The proofs establish the nested arguments, call targets, return links, memory updates and stack restoration. Public observations include the readiness path, allocation and queue decisions. The instruction limit is 7,050 per peer plus 10 on ARM64 and x86-64 or 11 on RISC-V.

## Checks

The [Lean vectors](../../verification/gs-announce/ReferenceVectors.lean) compare ordered writes. The [C vectors](../../verification/gs-announce/vectors.c) check the status, request, state and surrounding guards. Both exercise empty tables, skipped peers, all subscription and extension bit combinations, varint boundaries, allocation failure, queue rejection and successful delivery.
