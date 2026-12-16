# Seen ring expiry

The model removes expired entries in ring order and repairs the hash index after each removal.

## Source

- The [pinned expiry rule](https://github.com/bitminetech/asm-libp2p/blob/21cee67afc472ad26ffb78cd742820e89aa5fb13/docs/reference/gossipsub.md#function-libp2p_seen_expire) defines the stopping condition.
- The [reference](../../lean/Reference/SeenExpire.lean) composes the [ring eviction rule](../../lean/Reference/SeenDropTail.lean) with a wrapping timestamp comparison.
- The [ARM64](../../lean/Proofs/SeenExpireARM64Equal.lean), [x86-64](../../lean/Proofs/SeenExpireX86_64Equal.lean) and [RISC-V](../../lean/Proofs/SeenExpireRISCV64Equal.lean) proofs apply the eviction theorem at the linked call address and resume the loop at the return address.

## Assumptions

- The [input contract](../../lean/Requirements/SeenExpire.lean) gives the public occupancy and layout. Each row describes the oldest live slot at that point in the reference computation.
- Each expired row supplies a valid deletion cluster in the index left by earlier removals. The ISA contracts relate these records to memory after the reference prefix.
- The caller supplies ordinary memory, instruction bytes, ABI state, a valid return site, stack space and exclusive access to the borrowed regions. RISC-V uses the registered Linux user address translation profile.
- The trace includes the stopping position and the probes made during index repair. Timing uses the stated architectural cost model. Cache and speculative effects are outside this model.
- The [binding check](../../verification/seen-expire/check-linked.py) relies on the binary extraction tools and the loader preserving the checked code and relative branch targets. It checks the heartbeat argument setup, the expiry body and the eviction image.
