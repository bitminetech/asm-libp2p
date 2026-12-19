# Selecting the fanout for publication

## Source and effects

The [pinned publication rules](https://github.com/bitminetech/asm-libp2p/blob/cc18cdc9f64e4bff198821d9099838a323774f93/docs/reference/gossipsub.md#function-libp2p_fanout_list) require a timestamp update and random selection for an empty fanout. The [reference](../../lean/Reference/FanoutList.lean) composes the [candidate predicate](candidates.md) and [permutation](shuffle.md). The initial filter rejects an ordered score below the threshold. The final filter uses a floor of negative infinity. Selection order determines which flags change. The final scan determines the order returned to the caller.

The [layout](../../lean/Requirements/FanoutList.lean) describes every accessible range and permitted write. An existing fanout consumes no generator blocks. A new fanout with m eligible peers consumes max(m − 1, 0) blocks, even when the requested degree is zero. The counter advances modulo 2⁶⁴. No code path needs allocation, a callback or an OS operation.

## Entry conditions

The caller establishes the [buffer contract](../reference/gossipsub.md#function-libp2p_fanout_list) and supplies the current time. The mutable ranges, private stack and loaded code must remain separate. Buffer contents outside the input fields may be arbitrary. The caller excludes concurrent writes, re-entry with the same writable storage and generator reuse. It protects temporary data and controls when to publish and who receives the result.

The loader and platform establish the code image, placement, CPU features, direct calls, ordinary memory access and stack and return permissions in the [ARM64](../../lean/Models/FanoutListARM64Entry.lean), [x86-64](../../lean/Models/FanoutListX86_64Entry.lean) and [RISC-V](../../lean/Models/FanoutListRISCV64Entry.lean) entry conditions. These include the environment grants for each call site. The execution proofs establish the argument values and stack layout at each call. RISC-V executes the scans on the same flat, machine-mode Sail board as the shuffle. Its register and byte agreement checks connect the shuffle model to the live machine.

## Bounds and disclosure

The marking loop visits at most the number of peers. The [instruction and stack limits](../reference/gossipsub.md#function-libp2p_fanout_list) include the scans and the separate shuffle bound. Public values include placement, addresses, peer and topic fields, filter inputs, time and degree. When selecting a new fanout, indexed accesses disclose the permutation of eligible positions. The proof compares calls with different keys and counters under that disclosure. The caller must keep the generator private beyond the permitted disclosure. Timing assumes fixed latency for the listed scalar operations, including multiplication. Speculation and physical leakage are outside the claim.

The [linked checker](../../verification/fanout-list/check-linked.py) binds both publishing callers, both candidate sites, shuffle, bounded draw, generator and SHA-256 to the linked images. The [Lean vectors](../../verification/fanout-list/ReferenceVectors.lean) and [assembly harness](../../verification/fanout-list/vectors.c) cover 408 cases including empty tables of eligible peers, counter wrap, several strides, zero degree, more requested peers than eligible peers and existing fanout.
