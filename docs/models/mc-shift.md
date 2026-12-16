# Message cache expiry

The model removes expired entries in ring order and repairs the hash index after each removal. Eviction releases the payload and marks the row unused.

## Source

- The [pinned expiry rule](https://github.com/bitminetech/asm-libp2p/blob/6275a24c3f17a3aeaa70fcf9f444a93d09f67620/docs/reference/gossipsub.md#function-libp2p_mc_shift) defines the stopping condition.
- The [reference](../../lean/Reference/McShift.lean) composes the [ring eviction rule](../../lean/Reference/McDropTail.lean) with a wrapping timestamp comparison.
- The [ARM64](../../lean/Proofs/McShiftARM64Equal.lean), [x86-64](../../lean/Proofs/McShiftX86_64Equal.lean) and [RISC-V](../../lean/Proofs/McShiftRISCV64Equal.lean) proofs apply the eviction theorem at the linked call address and resume the loop at the return address.

## Assumptions

- The [input contract](../../lean/Requirements/McShift.lean) gives the public occupancy and layout. Each row describes the oldest live slot at that point in the reference computation.
- Each expired row supplies a valid heap request and deletion cluster in the index left by earlier removals. The ISA contracts relate these records to memory after the reference prefix.
- The caller supplies ordinary memory, instruction bytes, ABI state, a valid return site, a 64-byte local frame plus the stack required by cache eviction and exclusive access to the borrowed regions. RISC-V uses the registered Linux user address translation profile.
- The trace includes the stopping position and the probes made during index repair. Timing uses the stated architectural cost model. Cache and speculative effects are outside this model.
- The [binding check](../../verification/mc-shift/check-linked.py) relies on the binary extraction tools and the loader preserving the checked code and relative branch targets. It checks the heartbeat argument setup, the expiry body and the linked calls to cache eviction, heap release and index deletion.
