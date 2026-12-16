# Extending a GossipSub backoff and sending PRUNE

## Source

The [pinned peer backoff rule](https://github.com/bitminetech/asm-libp2p/blob/37615da8ddace4adb94f611fe769fa6db392655f/docs/reference/gossipsub.md#function-libp2p_prune_to) keeps any later deadline. The [reference](../../lean/Reference/PruneTo.lean) updates the peer-by-topic cell before calling [BackoffSecs](../../lean/Reference/BackoffSecs.lean) and [GSSendPrune](../../lean/Reference/GSSendPrune.lean). The sender uses EthLib protobuf encoding. The wire value depends on the requested duration even when the old deadline wins.

## Assumptions

The [interface](../reference/gossipsub.md#function-libp2p_prune_to) requires exclusive access to the mutable state, readable input, private stack storage, mapped code and a valid return site. The [requirements](../../lean/Requirements/PruneTo.lean) specify the layouts, slot bounds, size of the clock sum and sender inputs. The caller provides the processor and memory conditions of each nested function at its call boundary. The proofs derive the actual arguments, updated memory, call destinations, return links and restoration of the caller's stack. RISC-V also requires the specified ordinary RAM mappings, instruction fetch permissions, extension profile and physical separation.

The instruction bounds including nested calls are 7,050 on ARM64, 7,046 on x86-64 and 7,061 on RISC-V. Scheduling must preserve the code, permissions and data used by the calls. The trace includes the sender's allocation and queue decisions.

## Checks

The [C vectors](../../verification/prune-to/vectors.c) compare the input, state and guard bytes. The [Lean vectors](../../verification/prune-to/ReferenceVectors.lean) compare the ordered writes and encoded message. Both cover shorter, equal and longer existing deadlines, rounding at second boundaries, multi-byte varints, maximum durations, allocation failure, queue rejection and successful delivery to empty and nonempty queues.
