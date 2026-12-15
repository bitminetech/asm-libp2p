# Cache index deletion

## Source

The [pinned cache rule](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_idx_del) requires backward shifting to preserve the probe paths of retained records. The [reference](../../lean/Reference/IdxDel.lean) uses EthLib byte extraction, the [FNV-1a digest](../../lean/Reference/Hash.lean) and cyclic distance to determine which entries to move. The [arithmetic proof](../../lean/Proofs/IdxDelReference.lean) relates the distance test to both branch orders and proves that a missing target leaves the index unchanged.

## Assumptions

The [contract](../reference/gossipsub.md#function-libp2p_idx_del) assigns the caller exclusive ownership of the index and stable, separately mapped request and record buffers. The caller establishes the table capacity, stride, occupied prefix and first vacancy. The callers of message cache and seen eviction pack the cell count, entry number and stride into a 24-byte request. The [message cache helper](mc-drop-tail.md) forwards the three interior words of its larger request. Both eviction paths supply the base addresses of the cells and records. They retain responsibility for ring bookkeeping and any heap release.

The core proofs assume the loaded bytes, ABI register and return state, baseline ISA features, ordinary memory and stated read, write and execution permissions. RISC-V also requires the registered translation and physical separation conditions. The caller excludes interference for the call. The trace model treats branch choices and access addresses as public and assumes fixed instruction costs under the stated profile. It makes no cache or speculation guarantee.

## Execution and binding

The proof carries the occupied prefix in cyclic order. Every store before the final clear targets a previously visited cell. Distinct probe positions ensure that writes preserve unread cells. Each ID consumes at most 32 bytes and hash reduction uses 64 rounds. The public request includes the records in this probe and the target ID. Unused memory and unobserved machine state can vary.

The [ARM64](../../lean/Proofs/IdxDelARM64Equal.lean), [x86-64](../../lean/Proofs/IdxDelX86_64Equal.lean) and [RISC-V](../../lean/Proofs/IdxDelRISCV64Equal.lean) proofs cover the complete leaf through return. The [binding check](../../verification/idx-del/check-linked.py) checks its bytes in the runner and vector executable, the test adapter, the message cache caller and its call destinations, and the identical inlined body in seen eviction. Caller proof obligations remain separate. The [vectors](../../verification/idx-del/vectors.c) rebuild the affected suffix by reinsertion and check the final index, guard cells, status and untouched inputs.
