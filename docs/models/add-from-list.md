# Adding a list of peers to a GossipSub mesh

## Source

The [pinned list rule](https://github.com/bitminetech/asm-libp2p/blob/feae57cd9f1f056e8d814bd6588d619180f724a4/docs/reference/gossipsub.md#function-libp2p_add_from_list) specifies a mesh insertion for each selected peer. The [reference](../../lean/Reference/AddFromList.lean) saves the next cursor and count and prepares a fresh request for each [mesh insertion](mesh-add.md). Its nested GRAFT sender uses EthLib protobuf encoding.

## Assumptions

The [interface](../reference/gossipsub.md#function-libp2p_add_from_list) requires exclusive state access, readable inputs, valid mapped code, a private stack and a valid return site. The [request](../../lean/Requirements/AddFromList.lean) describes the successive table, allocator and queue inputs. Each row must meet the callee's input and layout conditions after the preceding writes. The proofs derive the call arguments, updated memory and return link. For an empty list they establish a return without any peer read.

The processor and memory assumptions of MeshAdd apply to each insertion. The trace treats table layout, list and request data, addresses and allocator and queue decisions as public. The timing model uses the fixed instruction and memory observations for that trace. It excludes cache effects and speculative execution.

## Execution and binding

The [linked checker](../../verification/add-from-list/check-linked.py) compares the exported core and vector images, checks the three call sites in mesh maintenance and verifies the encoded call to MeshAdd. MeshAdd separately binds its GRAFT call. The comparison trusts the extraction scripts, symbol and disassembly tools, linker maps and the scoped x86-64 decoder. The loader must preserve the checked bytes and permissions.

The [C vectors](../../verification/add-from-list/vectors.c) compare state, request, list and guard bytes. The [Lean vectors](../../verification/add-from-list/ReferenceVectors.lean) check the ordered write log. They cover lengths from zero to four, stale peers followed by further insertions, varying topic sizes, allocation failure, queue rejection, queue acceptance and timestamp extremes.
