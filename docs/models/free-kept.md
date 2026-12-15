# Retained RPC list release

## Source

- The [list contract](../reference/node.md#function-libp2p_free_kept) defines ownership and links. The [reference](../../lean/Reference/FreeKept.lean) detaches the head, passes its offset through a stack slot and applies [heap release](heap-free.md) before processing the tail.
- The [input predicate](../../lean/Requirements/FreeKept.lean) checks the initial list and successive allocator metadata against the input buffer with abstract edits applied. The [field proof](../../lean/Proofs/FreeKeptFields.lean) separates the head from allocator reads and writes. The [memory proof](../../lean/Proofs/FreeKeptView.lean) transports the remaining inputs across the concrete writes. Each ISA proof establishes the heap release boundary at every call and uses the callee theorem for that ISA.
- The [linked checker](../../verification/free-kept/check-linked.py) verifies both images in the runner and vector executable and checks the call from step. The [direct cases](../../verification/free-kept/vectors.c) and [reference cases](../../verification/free-kept/ReferenceVectors.lean) exercise the empty list, individual releases, all orders from 6 to 16 and four traversals of each fully allocated heap.

## Assumptions

- The trusted caller establishes the declared extents, list and allocator invariants, excludes interference and callbacks and protects private stack contents and stale payload bytes. Static call checks cover argument setup and control flow. The caller remains responsible for runtime values and invocation timing.
- The environment supplies the core ABI, stable ordinary memory, code and executable return addresses and the [heap release profile](heap-free.md). RISC-V assumes stable user translation and no physical alias of state, stack or protected bytes.
- The timing model assumes operand-independent scalar latency at fixed addresses. The public trace includes all wrapper accesses and allocator paths determined by public links and metadata. It excludes physical side channels.
- Trust includes the pinned ISA semantics, scoped x86 decode table, toolchain, image readers, Lean kernel and vector harness.
