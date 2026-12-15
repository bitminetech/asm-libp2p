# Connection release

## Source

- The [connection release contract](../reference/connections.md#function-libp2p_conn_free) and [Connection layout](../reference/connections.md#type-connection) define the record updates. The [reference](../../lean/Reference/ConnFree.lean) passes the previous receive buffer allocation offset to the [allocator](heap-free.md).
- The [entry conditions](../../lean/Requirements/ConnFree.lean) and [field proof](../../lean/Proofs/ConnFreeFields.lean) establish separation of the live count and connection record from allocator inputs. Each ISA proof follows the actual call and composes the verified heap release with restoration of the caller's stack and return address.
- The [linked checker](../../verification/conn-free/check-linked.py) compares both functions in the production and test images and binds the six callers. [Direct vectors](../../verification/conn-free/vectors.c) compare the full arena. [Reference cases](../../verification/conn-free/ReferenceVectors.lean) compare edit addresses, widths, order and values.

## Assumptions

- The trusted internal caller establishes the recorded extents, ownership, live slot identity and allocation invariants, excludes interference and callbacks and prevents disclosure of private stack contents and stale payload bytes. The call site checks establish static argument setup and control flow. Runtime values are caller obligations.
- The environment supplies the core ABI, stable ordinary memory, code and executable return addresses and the [heap release profile](heap-free.md). RISC-V assumes stable user translation and no physical alias of state, stack or protected bytes.
- The timing model assumes operand-independent scalar latency at fixed addresses. The public trace includes the exact wrapper accesses and the heap path determined by public layout and allocator metadata. It excludes physical side channels.
- Trust includes the pinned ISA semantics, scoped x86 decode table, toolchain, image readers, Lean kernel and vector harness.
