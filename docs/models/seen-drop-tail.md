# Oldest seen-entry eviction

## Source

The [pinned eviction rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_seen_drop_tail) drops the oldest row from the ring and the index unless the ring is empty. The [reference](../../lean/Reference/SeenDropTail.lean) uses the public ring metadata and [index deletion](idx-del.md). The [shared proof](../../lean/Proofs/SeenDropTailReference.lean) shows that the oldest row follows from a single wrap correction.

## Assumptions

The [caller contract](../reference/gossipsub.md#function-libp2p_seen_drop_tail) relates the supplied deletion request to the head and occupancy. The callers pack the request and lend the helper a pointer to the count. The entry state supplies the deletion layout and data for a nonempty ring. The [transfer proof](../../lean/Proofs/SeenDropTailTransport.lean) establishes that storing the new count leaves every input to the inlined body unchanged.

The core proofs assume the loaded bytes, ABI register and return state, baseline ISA features, ordinary memory and stated read, write and execution permissions. RISC-V also requires the registered translation and physical separation conditions. The caller excludes interference for the call. The trace model treats branch choices and access addresses as public and assumes fixed instruction costs under the stated profile. It makes no cache or speculation guarantee.

## Execution and binding

The [ARM64](../../lean/Proofs/SeenDropTailARM64Equal.lean), [x86-64](../../lean/Proofs/SeenDropTailX86_64Equal.lean) and [RISC-V](../../lean/Proofs/SeenDropTailRISCV64Equal.lean) proofs compose the decoded prologue with the checked index-deletion segment at its actual address. The [binding check](../../verification/seen-drop-tail/check-linked.py) compares the complete image to the runner and direct test, compares the inlined bytes to the standalone deletion routine and checks both incoming caller bodies and branch destinations. It relies on the pinned binary extraction and disassembly tools and on the loader preserving those bytes and relative targets. Proofs of the callers remain separate.
