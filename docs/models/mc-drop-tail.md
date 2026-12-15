# Message cache eviction

## Source

The [pinned eviction rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_mc_drop_tail) requires releasing the oldest payload and removing its row from the ring and index. The [reference](../../lean/Reference/McDropTail.lean) composes [heap release](../../lean/Reference/HeapFree.lean), the live and count updates and [index deletion](idx-del.md). It accounts for the stack stores made by each ISA even when the ring is empty.

## Assumptions

The [caller](../reference/gossipsub.md#function-libp2p_mc_drop_tail) supplies a stable request and exclusive state. The [layout and data predicates](../../lean/Requirements/McDropTail.lean) relate the count, victim number, payload and row offset to the ring and the two callee inputs. On the nonempty path the caller provides the callee input conditions on initial memory. The [transfer proof](../../lean/Proofs/McDropTailReference.lean) carries those inputs across the actual writes. Only the first 40 bytes of each probed row hold key data. Clearing byte offset 72 leaves those keys intact.

The proofs require the stated ABI state, stack extent, executable return, loaded code, instruction profiles and ordinary memory with the specified permissions. The RISC-V contract also covers translation, physical contiguity and separation. The public trace includes ring metadata, heap decisions, keys and probe order. The timing claim assumes the registered instruction costs and makes no prediction about speculation or caches.

## Execution and binding

The expected statements for [ARM64](../../lean/Requirements/McDropTailARM64Equal.lean), [x86-64](../../lean/Requirements/McDropTailX86_64Equal.lean) and [RISC-V](../../lean/Requirements/McDropTailRISCV64Equal.lean) cover return state, memory, trace, disclosure and termination. The proofs follow both calls through their returns at the linked offsets. The [binding check](../../verification/mc-drop-tail/check-linked.py) compares the three images in each production and vector binary and checks both incoming adapters, including their branch destinations. It relies on the pinned toolchain and the loader preserving these bytes. Caller verification remains separate.

The [direct tests](../../verification/mc-drop-tail/vectors.c) check guard bytes, the full state and request, coalescing on either side, absent payloads, empty rings, wrapped probes and the surviving keys.
