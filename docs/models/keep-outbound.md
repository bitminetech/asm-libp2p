# GossipSub outbound retention

The GossipSub outbound mesh quota applies when pruning an overfull mesh.
EthLib at the reviewed revision supplies no mesh retention reference. The pinned leanp2p heartbeat
models pruning and peer order. The pinned GossipSub specification adds the
outbound quota requirement. The repository's original requirement supplies
the exact selection order and portable list and peer-table layout.
[Pinned EthLib source](https://github.com/ethereum/EthLib/tree/1db5572e8a2fe0b0404741f619511cb9f2a496ef) · [Pinned leanp2p heartbeat core](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Core.lean#L347-L418) · [Pinned GossipSub v1.1 outbound mesh quotas](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#outbound-mesh-quotas) · [Pinned retention requirement](https://github.com/bitminetech/asm-libp2p/blob/0c1b52d9cd068f3238f0283ff9ab75a8b8a0caa6/docs/reference/gossipsub.md#function-libp2p_keep_outbound) · [Pinned storage layout](https://github.com/bitminetech/asm-libp2p/blob/0c1b52d9cd068f3238f0283ff9ab75a8b8a0caa6/include/state.inc)

The independent [reference](../../lean/Reference/KeepOutbound.lean) selects
positions from the initial candidate order. It pairs inbound prefix
positions in descending order with outbound suffix positions in ascending
order. The plan takes only the pairs needed to bring the retained count to
the quota. Applying the paired exchanges preserves the complete list as a
permutation. Each exchange replaces one inbound prefix entry with an outbound
entry. The number of planned exchanges is bounded by the number of inbound prefix
entries, the number of outbound suffix entries, and the missing quota. The
[reference proof](../../lean/Proofs/KeepOutboundReference.lean) shows that
the final outbound prefix count is the larger of the original count and the
achievable quota. The achievable quota is the minimum of the requested
quota, the prefix size, and the number of outbound entries in the whole list.

The [function contract](../reference/gossipsub.md#function-libp2p_keep_outbound)
describes the aligned list, limits and node buffers. The production caller
uses the full fixed-size scratch list, places the kept count, initialized
count and outbound quota in an aligned stack descriptor, and passes the
borrowed portable node state directly. Each lookup uses the existing
[`libp2p_list_outbound` contract](list-outbound.md), with a private aligned
index word and result word. The forward and reverse scans classify only
positions the exchanges have yet to visit.

## Scope and trust

The [checker](../../verification/keep-outbound/check.py) compiles the
independent expected statements before importing the submitted proofs. It
checks that the three proofs use the corresponding lookup execution theorem.
The [linked-image check](../../tests/verify/keep_outbound_linked_image.py)
compares the exported images of both functions, checks the three call
destinations, and checks the mesh caller's stack descriptor and test entry.
The caller check covers the binding and argument setup. The caller still
needs its own semantic proof.

The entry assumptions require valid mapped code and data and a trusted
loader that preserves the checked bytes, relative placement and call
targets. The Linux RISC-V model additionally requires stable ordinary RAM,
an enabled compressed instruction extension, multiplication and the
translation and alignment grants in the entry statement. The proof
permits disjoint peer stores under each machine's memory model.
The caller must keep private stack contents inaccessible to other users.

The public observations include control flow, instruction addresses and
data access locations. All indices, directions used by the scan, limits,
table geometry and addresses are public. The result exposes their selected
order and status zero. The instruction bounds apply to the scalar machine
models. They exclude physical cycle timing, cache effects and speculation.
Toolchain, object parsing, disassembly, hashing and the Python comparison
scripts are trusted for build binding. Lean checks the independent
requirements and proof terms, including the execution of the modeled
instructions.
