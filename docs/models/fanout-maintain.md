# Maintaining the heartbeat fanout

## Source and effects

The [pinned heartbeat rules](https://github.com/bitminetech/asm-libp2p/blob/23708c6d8f53f529d9947bed2fc077dd38fb283b/docs/reference/gossipsub.md#function-libp2p_fanout_maintain) define expiry and replacement. The [reference](../../lean/Reference/FanoutMaintain.lean) combines [topic release](topic-tidy.md), [candidate selection](candidates.md) and [shuffle](shuffle.md). The heartbeat passes the eight control words on its private stack. The [buffer contract](../../lean/Requirements/FanoutMaintain.lean) lists every writable range. The peer table, topic timestamp and generator key stay unchanged.

Expiry uses a strict comparison, so an elapsed time equal to the configured lifetime preserves eligible members. When the topic expires, a zero goal prevents refilling. The assembly clears the used word only if flags, subscriber count and mesh size are all zero. Otherwise the live path scans for eligible existing members. Clearing the column bit and restoring the retained indices gives the survivor set. A second scan excludes those indices. The function shuffles that pool only when a deficit remains and sets membership bits for the selected prefix. Each scan enumerates a peer at most once.

## Execution and disclosure

The caller owns the stack and buffers throughout the call and supplies the platform permissions, linked image, CPU features and callee environments in the [ARM64](../../lean/Models/FanoutMaintainARM64Entry.lean), [x86-64](../../lean/Models/FanoutMaintainX86_64Entry.lean) and [RISC-V](../../lean/Models/FanoutMaintainRISCV64Entry.lean) entry conditions. The execution proofs establish argument placement, stack layout, the permitted changes at each call and the final status. The RISC-V proof connects both scans and the shuffle to the same running Sail machine.

The [bounds](../reference/gossipsub.md#function-libp2p_fanout_maintain) account for clearing the column, restoring eligible members and adding new ones. Addresses, peer and topic inputs, elapsed time inputs, filter parameters and degree are public. During refill, indexed accesses disclose the permutation of eligible positions. Trace equality requires the same disclosed order and allows different generator keys and counters. Timing assumes fixed latency for the listed scalar instructions, including multiplication. Physical leakage and speculation are outside the model.

The [linked checker](../../verification/fanout-maintain/check-linked.py) binds the heartbeat caller, both scan sites, the shuffle and its nested calls to the image. The [reference vectors](../../verification/fanout-maintain/ReferenceVectors.lean) and [assembly vectors](../../verification/fanout-maintain/vectors.c) exercise 816 cases.
