# Leaving a GossipSub topic

## Reference and storage

The [pinned repository requirements](https://github.com/bitminetech/asm-libp2p/blob/944338c30c5c0a2adb72c2493790f50b6b142ddc/docs/reference/gossipsub.md#function-libp2p_on_unsubscribe) specify the local unsubscribe event. The [reference](../../lean/Reference/OnUnsubscribe.lean) composes [PRUNE and backoff](prune-to.md), [mesh removal](mesh-remove.md), [announcements](gs-announce.md) and the [topic release rule](../../lean/Reference/TopicTidy.lean). The nested senders use EthLib protobuf encoding. The search compares the entire name of a live slot with the requested length, without consulting a cached hash.

The dispatcher supplies the event, the node and the clock word in separate buffers. The [layout](../../lean/Requirements/OnUnsubscribe.lean) describes 184-byte peers, 456-byte topic slots and 64-byte membership cells. The caller owns the tables, heap and queues throughout the operation. A successful queue update remains in the node for later delivery. A full queue can prevent a send without cancelling the local departure.

## Execution and assumptions

The [state projection](../../lean/Models/OnUnsubscribeHistory.lean) compares all bytes of the argument buffers and excludes private stack storage. Each peer consumes the state produced by earlier peers. The callee environments on [ARM64](../../lean/Models/OnUnsubscribeARM64Environment.lean), [x86-64](../../lean/Models/OnUnsubscribeX86_64Environment.lean) and [RISC-V](../../lean/Models/OnUnsubscribeRISCV64Environment.lean) require consistent table, scoring, allocator and queue snapshots at those reference prefixes. They require code mapping, permissions and ownership within the node and nested stack for each call. The proofs establish the concrete arguments, the request words on the stack, the branch and return sites and preservation of saved slots across the calls.

The caller supplies stable mappings and inputs, exclusive access to the node and stack, and the scoring environment required by mesh removal. RISC-V uses ordinary RAM and the specified Sail profile. On x86-64 the caller supplies masked floating-point exceptions, round-to-nearest and gradual underflow. The proof tracks these controls through every removal while allowing sticky flags to change.

## Public information

The event, clock, placement, peer and topic data, scoring inputs, allocation and send decisions are public. The public comparison includes the four retention fields in the reference state after announcement. The caller must not place secrets in these fields or expose sensitive queue contents through delivery. The model permits the status, node updates and queued actions described by the reference. The trace proof covers instruction fetches and data addresses, including calls. Timing assumes fixed latency for the listed scalar instructions and the callee timing models. Speculative execution and physical leakage are outside this claim.

The [linked image check](../../verification/on-unsubscribe/check-linked.py) covers the dispatcher and nested calls. The [Lean vectors](../../verification/on-unsubscribe/ReferenceVectors.lean) and [executable vectors](../../verification/on-unsubscribe/vectors.c) exercise 2,304 cases per profile.
