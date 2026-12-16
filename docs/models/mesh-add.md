# Adding a peer to a GossipSub mesh

## Source

The [pinned membership rule](https://github.com/bitminetech/asm-libp2p/blob/8ee1d876fe1b39a145f10b207c5039c35a020824/docs/reference/gossipsub.md#function-libp2p_mesh_add) requires a local join, a timestamp, a count increment and a GRAFT. The [reference](../../lean/Reference/MeshAdd.lean) computes offsets using the peer, topic and peer-by-topic layouts. It passes the resulting memory to the [GRAFT model](gs-send-graft.md), which uses EthLib protobuf encoding.

## Assumptions

The [interface](../reference/gossipsub.md#function-libp2p_mesh_add) requires an absent peer, a mesh count below the peer limit and disjoint storage. The caller supplies the table geometry and initial words, exclusive access, mapped code, data permissions and a valid return site. The sender's entry conditions apply to the memory after the five writes. The proofs derive the actual arguments, memory, call target and return link from the caller instructions. Both sender outcomes preserve the membership update.

Each ISA uses the execution profile of its GRAFT sender. RISC-V uses ordinary user RAM with address separation and multiplication enabled. The layout, public request, table values and sender control data determine the instruction and address trace. The timing model assumes fixed costs for these observations and excludes speculative execution and cache effects.

## Execution and binding

The [checker](../../verification/mesh-add/check-linked.py) compares the exported instructions with the linked core and vector images. It checks the four incoming calls, their argument setup and continuation, and the encoded call to the GRAFT sender. The sender has its own nested binding checks. The loader must preserve those images, mappings and permissions. LLVM symbol and disassembly tools, linker maps, the extraction scripts and the scoped x86-64 decoder are trusted for this comparison.

The [direct vectors](../../verification/mesh-add/vectors.c) compare the full arena, request and guards. The [reference vectors](../../verification/mesh-add/ReferenceVectors.lean) check the write log including allocation failure, rejection, queueing, varying table indices, membership flags and timestamp extremes.
