# Seen-cache insertion

## Reference

The [pinned ring rule](https://github.com/bitminetech/asm-libp2p/blob/04a889d01599de0362fd5658b742314d0d3084d4/docs/reference/gossipsub.md#function-libp2p_seen_add) defines this internal state transition. The [reference](../../lean/Reference/SeenAdd.lean) uses the existing hash and index models. The deletion model uses EthLib byte reads. The caller stages the ID before borrowing writable state because a pending ID can reside inside that state.

## Conditions and effects

The [interface](../reference/gossipsub.md#function-libp2p_seen_add) specifies the state layout, request fields, output and permissions. The [requirements](../../lean/Requirements/SeenAdd.lean) bind the request to the state, the digest to the ID and the insertion probe to the post-eviction cells. The environment supplies mapped code, readable inputs, writable state and output, an aligned stack, a legal return and the native callee entry conditions at the reference memory states. RISC-V uses ordinary mapped user RAM and integer multiplication.

The [ring lemma](../../lean/Proofs/SeenAddReference.lean) establishes that the oldest slot equals the head when full and that occupancy saturates at capacity. The machine proofs include the conditional deletion call, insertion, all twelve row words, slot result, final header fields, stack writes and return. Their instruction bounds include both callees. Each caller must protect the writable regions until return.

The public trace includes addresses, ring geometry, head, occupancy, the insertion request including its digest, index cells and the deletion descriptor when full. Equal public inputs give matching architectural traces. The timing model assumes equal costs for matching observations and excludes speculation, cache interference and scheduling.

## Checks

The [linked checker](../../verification/seen-add/check-linked.py) checks both production adapters, insertion bytes and call targets. It matches the handler, tail deletion including index repair, and index insertion in production and vector binaries. The [assembly tests](../../verification/seen-add/vectors.c) and [reference cases](../../verification/seen-add/ReferenceVectors.lean) exercise every head and occupancy for capacities one through eight, every legal ID length and colliding keys. The expected index is rebuilt in chronological order.

The trusted base includes the Lean kernel, pinned ISA semantics and decoders, binary extraction, loader preservation of the linked images and the vector harness.

| ISA | Independent requirements | Checked theorem |
|---|---|---|
| ARM64 | [Requirements](../../lean/Requirements/SeenAddARM64Equal.lean) | [Libp2p.SeenAdd.ARM64.equal](../../lean/Proofs/SeenAddARM64Equal.lean) |
| x86-64 | [Requirements](../../lean/Requirements/SeenAddX86_64Equal.lean) | [Libp2p.SeenAdd.X86_64.equal](../../lean/Proofs/SeenAddX86_64Equal.lean) |
| RV64 | [Requirements](../../lean/Requirements/SeenAddRISCV64Equal.lean) | [Libp2p.SeenAdd.RISCV64.equal](../../lean/Proofs/SeenAddRISCV64Equal.lean) |

The verifier compiles the independently pinned requirements before admitting candidate providers. It audits the three theorem types and their axioms and replays each theorem in a fresh kernel. [Pinned verifier](../../verification/seen-add/check.py)
